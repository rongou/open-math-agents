import OMAReductions.R_oeis_a110128_R1
import Mathlib

-- Step oeis-a110128.R1.H3: hypothesis H3 of reduction oeis-a110128.R1
-- Credit: @ToshikiShimizu
-- H3 := ∀ n : ℕ, 1 ≤ n → n ≤ 9 → (∑ j ∈ Finset.range 25, coefficient j n * (a (n + j) : ℤ)) = 0

namespace OMA.P_oeis_a110128_R1_H3

open OMA.S_oeis_a110128
open OMA.R_oeis_a110128_R1

/-! ### Part 1: 1D adjacent-edge contraction on `Equiv.Perm (Fin M)` -/

private def insertAt {m : ℕ} (j : Fin (m + 1)) (y : Fin m) : Fin (m + 1) :=
  if y.val < j.val then ⟨y.val, by omega⟩ else ⟨y.val + 1, by omega⟩

private def removeAt {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) : Fin m :=
  if h : x.val < j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private lemma insertAt_ne {m : ℕ} (j : Fin (m + 1)) (y : Fin m) : insertAt j y ≠ j := by
  unfold insertAt
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private lemma removeAt_insertAt {m : ℕ} (j : Fin (m + 1)) (y : Fin m) :
    removeAt j (insertAt j y) (insertAt_ne j y) = y := by
  by_cases hy : y.val < j.val
  · simp [insertAt, removeAt, hy, Fin.ext_iff]
  · simp [insertAt, removeAt, hy, show ¬ y.val + 1 < j.val by omega, Fin.ext_iff]

private lemma insertAt_removeAt {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) :
    insertAt j (removeAt j x hx) = x := by
  unfold insertAt removeAt
  have hne : x.val ≠ j.val := fun h => hx (Fin.ext h)
  split_ifs <;> simp [Fin.ext_iff] at * <;> omega

private def insertPerm {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x = i then j else insertAt j (g (removeAt i x hx))
  invFun y := if hy : y = j then i else insertAt i (g.symm (removeAt j y hy))
  left_inv x := by
    by_cases hx : x = i
    · subst hx; simp
    · simp only [hx, ↓reduceDIte, insertAt_ne, removeAt_insertAt, Equiv.symm_apply_apply,
        insertAt_removeAt]
  right_inv y := by
    by_cases hy : y = j
    · subst hy; simp
    · simp only [hy, ↓reduceDIte, insertAt_ne, removeAt_insertAt, Equiv.apply_symm_apply,
        insertAt_removeAt]

private lemma insertPerm_apply_self {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    insertPerm i j g i = j := by
  simp [insertPerm]

private lemma insertPerm_apply_ne {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m))
    {x : Fin (m + 1)} (hx : x ≠ i) :
    insertPerm i j g x = insertAt j (g (removeAt i x hx)) := by
  simp [insertPerm, hx]

private def deletePerm {m : ℕ} (i : Fin (m + 1)) (f : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin m) where
  toFun x := removeAt (f i) (f (insertAt i x)) (fun h => insertAt_ne i x (f.injective h))
  invFun y := removeAt i (f.symm (insertAt (f i) y))
    (fun h => insertAt_ne (f i) y (by have := congrArg f h; rw [Equiv.apply_symm_apply] at this; exact this))
  left_inv x := by
    simp only [insertAt_removeAt, Equiv.symm_apply_apply, removeAt_insertAt]
  right_inv y := by
    simp only [insertAt_removeAt, Equiv.apply_symm_apply, removeAt_insertAt]

private lemma deletePerm_insertPerm {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    deletePerm i (insertPerm i j g) = g := by
  ext x
  simp only [deletePerm, Equiv.coe_fn_mk, insertPerm_apply_self,
    insertPerm_apply_ne i j g (insertAt_ne i x), removeAt_insertAt]

private lemma insertPerm_deletePerm {m : ℕ} (i : Fin (m + 1)) (f : Equiv.Perm (Fin (m + 1))) :
    insertPerm i (f i) (deletePerm i f) = f := by
  apply Equiv.ext; intro x
  by_cases hx : x = i
  · subst hx; simp [insertPerm_apply_self]
  · rw [insertPerm_apply_ne i (f i) (deletePerm i f) hx]
    dsimp [deletePerm]
    rw [insertAt_removeAt, insertAt_removeAt]

private def Valid1D (M : ℕ) (E : Finset ℕ) (f : Equiv.Perm (Fin M)) : Prop :=
  ∀ e ∈ E, ∀ h : e + 1 < M, Nat.dist (f ⟨e, by omega⟩).val (f ⟨e + 1, h⟩).val = 1

private instance (M : ℕ) (E : Finset ℕ) (f : Equiv.Perm (Fin M)) : Decidable (Valid1D M E f) :=
  inferInstanceAs (Decidable (∀ e ∈ E, ∀ h : e + 1 < M,
    Nat.dist (f ⟨e, by omega⟩).val (f ⟨e + 1, h⟩).val = 1))

private def runs (E : Finset ℕ) : ℕ :=
  (E.filter (fun e => e = 0 ∨ e - 1 ∉ E)).card

private lemma nat_dist_eq_one_iff (a b : ℕ) : Nat.dist a b = 1 ↔ (a + 1 = b ∨ b + 1 = a) := by
  unfold Nat.dist
  omega

private lemma removeAt_dist_one {m : ℕ} (j x y : Fin (m + 1)) (hx : x ≠ j) (hy : y ≠ j)
    (hd : Nat.dist x.val y.val = 1) :
    Nat.dist (removeAt j x hx).val (removeAt j y hy).val = 1 := by
  unfold removeAt
  have hnx : x.val ≠ j.val := fun h => hx (Fin.ext h)
  have hny : y.val ≠ j.val := fun h => hy (Fin.ext h)
  rw [nat_dist_eq_one_iff] at hd ⊢
  split_ifs <;> simp <;> omega

private lemma insertAt_dist_one_of_ne {m : ℕ} (j : Fin (m + 1)) (x y : Fin m)
    (hd : Nat.dist x.val y.val = 1)
    (hnsplit : ¬ ((x.val + 1 = j.val ∧ y.val = j.val) ∨ (y.val + 1 = j.val ∧ x.val = j.val))) :
    Nat.dist (insertAt j x).val (insertAt j y).val = 1 := by
  unfold insertAt
  rw [nat_dist_eq_one_iff] at hd ⊢
  split_ifs <;> simp <;> omega

private lemma runs_erase_max {E : Finset ℕ} (hne : E.Nonempty) :
    let e := E.max' hne
    runs E = runs (E.erase e) + if (e = 0 ∨ e - 1 ∉ E) then 1 else 0 := by
  intro e
  have he : e ∈ E := Finset.max'_mem E hne
  have hmax : ∀ x ∈ E, x ≤ e := fun x hx => Finset.le_max' E x hx
  have hfilt : (E.erase e).filter (fun x => x = 0 ∨ x - 1 ∉ E.erase e) =
      (E.filter (fun x => x = 0 ∨ x - 1 ∉ E)).erase e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne_x, hxE⟩, hcond⟩
      refine ⟨hne_x, hxE, ?_⟩
      rcases hcond with rfl | hnot
      · left; rfl
      · right; intro hmem
        apply hnot
        have hne1 : x - 1 ≠ e := by have := hmax x hxE; omega
        exact ⟨hne1, hmem⟩
    · rintro ⟨hne_x, hxE, hcond⟩
      refine ⟨⟨hne_x, hxE⟩, ?_⟩
      rcases hcond with rfl | hnot
      · left; rfl
      · right; rintro ⟨_, hmem⟩
        exact hnot hmem
  unfold runs
  rw [hfilt]
  split_ifs with hcond
  · have hmem : e ∈ E.filter (fun x => x = 0 ∨ x - 1 ∉ E) := Finset.mem_filter.mpr ⟨he, hcond⟩
    have := Finset.card_erase_add_one hmem
    omega
  · have hnot : e ∉ E.filter (fun x => x = 0 ∨ x - 1 ∉ E) := by
      simp only [Finset.mem_filter, he, true_and]; exact hcond
    rw [Finset.erase_eq_of_notMem hnot, add_zero]

private lemma card_valid1D :
    ∀ (k M : ℕ) (E : Finset ℕ), E.card = k → (∀ e ∈ E, e + 1 < M) →
    (Finset.univ.filter (Valid1D M E)).card = 2 ^ runs E * (M - E.card).factorial
  | 0, M, E, hcard, _ => by
    have hE : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE
    have hf : Finset.univ.filter (Valid1D M ∅) = (Finset.univ : Finset (Equiv.Perm (Fin M))) := by
      ext f; simp [Valid1D]
    rw [hf, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [runs]
  | k + 1, M, E, hcard, hbound => by
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    set e := E.max' hne with he_def
    have heE : e ∈ E := Finset.max'_mem E hne
    have hmax : ∀ x ∈ E, x ≤ e := fun x hx => Finset.le_max' E x hx
    have hltM : e + 1 < M := hbound e heE
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    let E' := E.erase e
    have hE'card : E'.card = k := by
      have := Finset.card_erase_of_mem heE
      dsimp only [E']
      omega
    have hE'bound : ∀ x ∈ E', x + 1 < m := by
      intro x hx
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hne_x : x ≠ e := (Finset.mem_erase.mp hx).1
      have := hmax x hxE
      omega
    have ih := card_valid1D k m E' hE'card hE'bound
    let i : Fin (m + 1) := ⟨e + 1, hltM⟩
    have hdelete_valid : ∀ f : Equiv.Perm (Fin (m + 1)),
        Valid1D (m + 1) E f → Valid1D m E' (deletePerm i f) := by
      intro f hf x hx hxm
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hne_x : x ≠ e := (Finset.mem_erase.mp hx).1
      have hle_e : x ≤ e := hmax x hxE
      have h1 : insertAt i ⟨x, by omega⟩ = ⟨x, by omega⟩ := by
        unfold insertAt; simp [i, show x < e + 1 by omega]
      have h2 : insertAt i ⟨x + 1, hxm⟩ = ⟨x + 1, by omega⟩ := by
        unfold insertAt; simp [i, show x + 1 < e + 1 by omega]
      have hd := hf x hxE (by omega)
      simp only [deletePerm, Equiv.coe_fn_mk, h1, h2]
      exact removeAt_dist_one (f i) (f ⟨x, by omega⟩) (f ⟨x + 1, by omega⟩) _ _ hd
    have hruns := runs_erase_max hne
    dsimp only at hruns
    rw [← he_def] at hruns
    by_cases hiso : e = 0 ∨ e - 1 ∉ E
    · -- Case A: e is an isolated edge -> 2-to-1 bijection with Bool × Valid1D m E'
      rw [if_pos hiso] at hruns
      let S_hi := Finset.univ.filter (Valid1D (m + 1) E)
      let S_lo := (Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter (Valid1D m E'))
      have hbij : S_hi.card = S_lo.card := by
        apply Finset.card_bij
          (fun f hf => (decide ((f ⟨e, by omega⟩).val < (f i).val), deletePerm i f))
        · intro f hf
          simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product] at hf ⊢
          exact hdelete_valid f hf
        · intro f1 hf1 f2 hf2 heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hb, hdel⟩ := heq
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
          have hd1 : Nat.dist (f1 ⟨e, by omega⟩).val (f1 i).val = 1 := hf1 e heE hltM
          have hd2 : Nat.dist (f2 ⟨e, by omega⟩).val (f2 i).val = 1 := hf2 e heE hltM
          have hfe1 : insertAt i ⟨e, by omega⟩ = ⟨e, by omega⟩ := by
            unfold insertAt; simp [i]
          have hfi_eq : f1 i = f2 i := by
            have hge : deletePerm i f1 ⟨e, by omega⟩ = deletePerm i f2 ⟨e, by omega⟩ :=
              congrArg (fun g => g ⟨e, by omega⟩) hdel
            simp only [deletePerm, Equiv.coe_fn_mk, hfe1, removeAt] at hge
            rw [nat_dist_eq_one_iff] at hd1 hd2
            ext
            by_cases h1 : (f1 ⟨e, by omega⟩).val < (f1 i).val
            · have h2 : (f2 ⟨e, by omega⟩).val < (f2 i).val := by
                have := of_decide_eq_true (hb ▸ decide_eq_true h1); exact this
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hge
              omega
            · have h2 : ¬ (f2 ⟨e, by omega⟩).val < (f2 i).val := by
                intro h2
                have := of_decide_eq_true (hb.symm ▸ decide_eq_true h2)
                exact h1 this
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hge
              omega
          rw [← insertPerm_deletePerm i f1, ← insertPerm_deletePerm i f2, hfi_eq, hdel]
        · rintro ⟨b, g⟩ hbg
          simp only [S_lo, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hbg
          let ge := g ⟨e, by omega⟩
          let j : Fin (m + 1) := if b then ⟨ge.val + 1, by omega⟩ else ⟨ge.val, by omega⟩
          let f := insertPerm i j g
          refine ⟨f, ?_, ?_⟩
          · simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
            intro x hx hxlt
            by_cases hxe : x = e
            · subst hxe
              have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
              have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
                unfold removeAt; simp [i]
              change Nat.dist (f ⟨e, by omega⟩).val (f i).val = 1
              rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
              unfold insertAt
              cases b <;> simp [j, ge, nat_dist_eq_one_iff]
            · have hxE' : x ∈ E' := Finset.mem_erase.mpr ⟨hxe, hx⟩
              have hlt_e : x + 1 < e := by
                have hle := hmax x hx
                rcases hiso with he0 | hnot
                · omega
                · have hne1 : x ≠ e - 1 := fun h => hnot (h ▸ hx)
                  omega
              have hne1 : (⟨x, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
              have hne2 : (⟨x + 1, hxlt⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
              have hr1 : removeAt i ⟨x, by omega⟩ hne1 = ⟨x, by omega⟩ := by
                unfold removeAt; simp [i, show x < e + 1 by omega]
              have hr2 : removeAt i ⟨x + 1, hxlt⟩ hne2 = ⟨x + 1, by omega⟩ := by
                unfold removeAt; simp [i, show x + 1 < e + 1 by omega]
              rw [insertPerm_apply_ne i j g hne1, insertPerm_apply_ne i j g hne2, hr1, hr2]
              have hgx : g ⟨x, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have hgx1 : g ⟨x + 1, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              apply insertAt_dist_one_of_ne j _ _ (hbg x hxE' (by omega))
              have h1 : (g ⟨x, by omega⟩).val ≠ ge.val := fun h => hgx (Fin.ext h)
              have h2 : (g ⟨x + 1, by omega⟩).val ≠ ge.val := fun h => hgx1 (Fin.ext h)
              cases b <;> simp [j] <;> omega
          · ext1
            · have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
              have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
                unfold removeAt; simp [i]
              dsimp only
              rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
              unfold insertAt
              cases b <;> simp [j, ge]
            · exact deletePerm_insertPerm i j g
      change S_hi.card = _
      rw [hbij]
      simp only [S_lo, Finset.card_product, Finset.card_univ, Fintype.card_bool, ih]
      rw [hruns, pow_succ', show m + 1 - E.card = m - E'.card by omega]
      ring
    · -- Case B: 0 < e ∧ e - 1 ∈ E -> 1-to-1 bijection with Valid1D m E'
      rw [if_neg hiso, add_zero] at hruns
      push Not at hiso
      obtain ⟨he0, hem1E⟩ := hiso
      have hem1E' : e - 1 ∈ E' := Finset.mem_erase.mpr ⟨by omega, hem1E⟩
      let S_hi := Finset.univ.filter (Valid1D (m + 1) E)
      let S_lo := Finset.univ.filter (Valid1D m E')
      have hbij : S_hi.card = S_lo.card := by
        apply Finset.card_bij (fun f _ => deletePerm i f)
        · intro f hf
          simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact hdelete_valid f hf
        · intro f1 hf1 f2 hf2 hdel
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
          have hfe_ins : insertAt i ⟨e, by omega⟩ = ⟨e, by omega⟩ := by unfold insertAt; simp [i]
          have hfem1_ins : insertAt i ⟨e - 1, by omega⟩ = ⟨e - 1, by omega⟩ := by
            unfold insertAt; simp [i, show e - 1 < e + 1 by omega]
          have hd_e1 : Nat.dist (f1 ⟨e, by omega⟩).val (f1 i).val = 1 := hf1 e heE hltM
          have hd_e2 : Nat.dist (f2 ⟨e, by omega⟩).val (f2 i).val = 1 := hf2 e heE hltM
          have hd_m1 := hf1 (e - 1) hem1E (by omega)
          have hd_m2 := hf2 (e - 1) hem1E (by omega)
          have hne_1 : f1 ⟨e - 1, by omega⟩ ≠ f1 i := fun h => by
            have := congrArg Fin.val (f1.injective h); simp [i] at this
          have hne_2 : f2 ⟨e - 1, by omega⟩ ≠ f2 i := fun h => by
            have := congrArg Fin.val (f2.injective h); simp [i] at this
          have hge : deletePerm i f1 ⟨e, by omega⟩ = deletePerm i f2 ⟨e, by omega⟩ :=
            congrArg (fun g => g ⟨e, by omega⟩) hdel
          have hgm : deletePerm i f1 ⟨e - 1, by omega⟩ = deletePerm i f2 ⟨e - 1, by omega⟩ :=
            congrArg (fun g => g ⟨e - 1, by omega⟩) hdel
          simp only [deletePerm, Equiv.coe_fn_mk, hfe_ins, hfem1_ins, removeAt] at hge hgm
          rw [nat_dist_eq_one_iff] at hd_e1 hd_e2 hd_m1 hd_m2
          have hfi_eq : f1 i = f2 i := by
            have hne1v : (f1 ⟨e - 1, by omega⟩).val ≠ (f1 i).val := fun h => hne_1 (Fin.ext h)
            have hne2v : (f2 ⟨e - 1, by omega⟩).val ≠ (f2 i).val := fun h => hne_2 (Fin.ext h)
            have hidx : e - 1 + 1 = e := by omega
            have hm1' : (f1 ⟨e - 1, by omega⟩).val + 1 = (f1 ⟨e, by omega⟩).val ∨
                (f1 ⟨e, by omega⟩).val + 1 = (f1 ⟨e - 1, by omega⟩).val := by
              simpa [hidx] using hd_m1
            have hm2' : (f2 ⟨e - 1, by omega⟩).val + 1 = (f2 ⟨e, by omega⟩).val ∨
                (f2 ⟨e, by omega⟩).val + 1 = (f2 ⟨e - 1, by omega⟩).val := by
              simpa [hidx] using hd_m2
            ext
            split_ifs at hge hgm <;> simp only [Fin.mk.injEq] at hge hgm <;> omega
          rw [← insertPerm_deletePerm i f1, ← insertPerm_deletePerm i f2, hfi_eq, hdel]
        · intro g hg
          simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          let ge := g ⟨e, by omega⟩
          let gm := g ⟨e - 1, by omega⟩
          let j : Fin (m + 1) := if gm.val < ge.val then ⟨ge.val + 1, by omega⟩ else ⟨ge.val, by omega⟩
          let f := insertPerm i j g
          refine ⟨f, ?_, deletePerm_insertPerm i j g⟩
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdm : Nat.dist gm.val ge.val = 1 := by
            have := hg (e - 1) hem1E' (by omega)
            simpa [gm, ge, show e - 1 + 1 = e by omega] using this
          rw [nat_dist_eq_one_iff] at hdm
          intro x hx hxlt
          by_cases hxe : x = e
          · subst hxe
            have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
            have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
              unfold removeAt; simp [i]
            change Nat.dist (f ⟨e, by omega⟩).val (f i).val = 1
            rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
            by_cases hlt : gm.val < ge.val <;>
              simp [j, ge, hlt, insertAt, nat_dist_eq_one_iff] <;> omega
          · have hxE' : x ∈ E' := Finset.mem_erase.mpr ⟨hxe, hx⟩
            have hle_e : x ≤ e - 1 := by have := hmax x hx; omega
            have hne1 : (⟨x, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
            have hne2 : (⟨x + 1, hxlt⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
            have hr1 : removeAt i ⟨x, by omega⟩ hne1 = ⟨x, by omega⟩ := by
              unfold removeAt; simp [i, show x < e + 1 by omega]
            have hr2 : removeAt i ⟨x + 1, hxlt⟩ hne2 = ⟨x + 1, by omega⟩ := by
              unfold removeAt; simp [i, show x + 1 < e + 1 by omega]
            rw [insertPerm_apply_ne i j g hne1, insertPerm_apply_ne i j g hne2, hr1, hr2]
            apply insertAt_dist_one_of_ne j _ _ (hg x hxE' (by omega))
            by_cases hxm : x = e - 1
            · subst hxm
              have h1 : g ⟨e - 1, by omega⟩ = gm := rfl
              have h2 : g ⟨e - 1 + 1, by omega⟩ = ge := by
                congr 1; ext; dsimp only; omega
              rw [h1, h2]
              dsimp only [j]
              split_ifs <;> simp <;> omega
            · have hlt_m : x + 1 < e := by omega
              have hgx : g ⟨x, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have hgx1 : g ⟨x + 1, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have h1 : (g ⟨x, by omega⟩).val ≠ ge.val := fun h => hgx (Fin.ext h)
              have h2 : (g ⟨x + 1, by omega⟩).val ≠ ge.val := fun h => hgx1 (Fin.ext h)
              dsimp only [j]
              split_ifs <;> simp <;> omega
      change S_hi.card = _
      rw [hbij, ih, hruns, show m + 1 - E.card = m - E'.card by omega]

/-! ### Part 2: Inclusion-exclusion and even/odd path decomposition -/

private def Violates {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin (n - 2)) : Prop :=
  Nat.dist (p ⟨e.val, by omega⟩).val (p ⟨e.val + 2, by omega⟩).val = 2

private instance {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin (n - 2)) :
    Decidable (Violates p e) :=
  inferInstanceAs (Decidable (Nat.dist (p ⟨e.val, by omega⟩).val (p ⟨e.val + 2, by omega⟩).val = 2))

private lemma admissible_iff_not_violates {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Admissible p ↔ ∀ e : Fin (n - 2), ¬ Violates p e := by
  unfold Admissible Violates
  constructor
  · intro h e
    exact h ⟨e.val, by omega⟩ ⟨e.val + 2, by omega⟩ rfl
  · intro h i j hij
    have hi : i.val < n - 2 := by omega
    have hj : j = ⟨i.val + 2, by omega⟩ := Fin.ext hij
    rw [hj]
    exact h ⟨i.val, hi⟩

private lemma a_eq_ie (n : ℕ) :
    (a n : ℤ) = ∑ S : Finset (Fin (n - 2)),
      (-1 : ℤ) ^ S.card * ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) := by
  have h1 : ∀ S : Finset (Fin (n - 2)),
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) =
        ∑ p : Equiv.Perm (Fin n), if (∀ e ∈ S, Violates p e) then (1 : ℤ) else 0 := by
    intro S
    simp [Finset.sum_boole]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold a
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  let B : Finset (Fin (n - 2)) := Finset.univ.filter (fun e => Violates p e)
  have hsub : ∀ S : Finset (Fin (n - 2)), (∀ e ∈ S, Violates p e) ↔ S ∈ B.powerset := by
    intro S
    simp [B, Finset.mem_powerset, Finset.subset_iff]
  simp_rw [hsub, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun S : Finset (Fin (n - 2)) => S ∈ B.powerset)) = B.powerset := by
    ext S; simp
  rw [hfilt]
  have hpow : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = if B = ∅ then 1 else 0 := by
    by_cases hB : B = ∅
    · rw [hB]; simp
    · rw [if_neg hB]
      have hsum : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = ((-1 : ℤ) + 1) ^ B.card := by
        rw [add_pow, Finset.sum_powerset_apply_card (f := fun k => (-1 : ℤ) ^ k)]
        apply Finset.sum_congr rfl
        intro k _
        simp [mul_comm]
      rw [hsum]
      simp [Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB)]
  rw [hpow]
  have hBemp : B = ∅ ↔ ∀ e : Fin (n - 2), ¬ Violates p e := by
    simp [B, Finset.eq_empty_iff_forall_notMem]
  by_cases h : Admissible p
  · have h' := (admissible_iff_not_violates p).mp h
    simp [h, hBemp.mpr h']
  · have h' : ¬ ∀ e : Fin (n - 2), ¬ Violates p e := mt (admissible_iff_not_violates p).mpr h
    simp [h, mt hBemp.mp h']

private def Le (n : ℕ) : ℕ := (n + 1) / 2
private def Lo (n : ℕ) : ℕ := n / 2

private abbrev PathCfg (L : ℕ) : Type :=
  { sc : Finset (Fin (L - 1)) × (Fin L → Bool) //
    ∀ e ∈ sc.1, sc.2 ⟨e.val, by omega⟩ = sc.2 ⟨e.val + 1, by omega⟩ }

private instance (L : ℕ) : Fintype (PathCfg L) :=
  inferInstanceAs (Fintype { sc : Finset (Fin (L - 1)) × (Fin L → Bool) //
    ∀ e ∈ sc.1, sc.2 ⟨e.val, by omega⟩ = sc.2 ⟨e.val + 1, by omega⟩ })

private def cfgVe {L : ℕ} (sc : PathCfg L) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => !sc.1.2 i)).card

private def cfgEdges {L : ℕ} (sc : PathCfg L) (b : Bool) : Finset (Fin (L - 1)) :=
  sc.1.1.filter (fun e => sc.1.2 ⟨e.val, by omega⟩ == b)

private def cfgKe {L : ℕ} (sc : PathCfg L) : ℕ := (cfgEdges sc false).card
private def cfgKo {L : ℕ} (sc : PathCfg L) : ℕ := (cfgEdges sc true).card

private def cfgRuns {L : ℕ} (sc : PathCfg L) (b : Bool) : ℕ :=
  ((cfgEdges sc b).filter (fun e => e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1)).card

private def cfgWeight {L : ℕ} (sc : PathCfg L) : ℤ :=
  (-1 : ℤ) ^ sc.1.1.card * (2 : ℤ) ^ (cfgRuns sc false + cfgRuns sc true)

/-- Compress the indices of `Fin L` where `c i = b` into `Fin M`, and map `cfgEdges sc b` to adjacent edges on `Fin M`. -/
private def compressIdx {L : ℕ} (c : Fin L → Bool) (b : Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j.val < i.val ∧ c j = b)).card

private lemma compressIdx_lt {L : ℕ} (c : Fin L → Bool) (b : Bool) (i : Fin L) (hi : c i = b) :
    compressIdx c b i < (Finset.univ.filter (fun j : Fin L => c j = b)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [hi], by simp⟩
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2

private lemma compressIdx_strictMono {L : ℕ} (c : Fin L → Bool) (b : Bool)
    {i1 i2 : Fin L} (h1 : c i1 = b) (hlt : i1.val < i2.val) :
    compressIdx c b i1 < compressIdx c b i2 := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, h1⟩
    · simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨by omega, hj.2⟩

private lemma compressIdx_succ {L : ℕ} (c : Fin L → Bool) (b : Bool)
    (e : ℕ) (he : e + 1 < L) (h0 : c ⟨e, by omega⟩ = b) :
    compressIdx c b ⟨e + 1, he⟩ = compressIdx c b ⟨e, by omega⟩ + 1 := by
  unfold compressIdx
  have hset : Finset.univ.filter (fun j : Fin L => j.val < e + 1 ∧ c j = b) =
      insert ⟨e, by omega⟩ (Finset.univ.filter (fun j : Fin L => j.val < e ∧ c j = b)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hlt, hcb⟩
      by_cases hje : j.val = e
      · left; exact hje
      · right; exact ⟨by omega, hcb⟩
    · rintro (rfl | ⟨hlt, hcb⟩)
      · exact ⟨by omega, h0⟩
      · exact ⟨by omega, hcb⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

private def compressEdges {L : ℕ} (sc : PathCfg L) (b : Bool) : Finset ℕ :=
  (cfgEdges sc b).image (fun e => compressIdx sc.1.2 b ⟨e.val, by omega⟩)

private lemma compressEdges_card {L : ℕ} (sc : PathCfg L) (b : Bool) :
    (compressEdges sc b).card = (cfgEdges sc b).card := by
  unfold compressEdges
  apply Finset.card_image_of_injOn
  intro e1 he1 e2 he2 heq
  simp only [Finset.mem_coe, cfgEdges, Finset.mem_filter, beq_iff_eq] at he1 he2
  rcases lt_trichotomy e1.val e2.val with hlt | hval | hgt
  · have := compressIdx_strictMono sc.1.2 b he1.2 (i2 := ⟨e2.val, by omega⟩) hlt
    dsimp only at heq; omega
  · exact Fin.ext hval
  · have := compressIdx_strictMono sc.1.2 b he2.2 (i2 := ⟨e1.val, by omega⟩) hgt
    dsimp only at heq; omega

private lemma compressEdges_bound {L : ℕ} (sc : PathCfg L) (b : Bool) :
    ∀ x ∈ compressEdges sc b, x + 1 < (Finset.univ.filter (fun j : Fin L => sc.1.2 j = b)).card := by
  intro x hx
  unfold compressEdges at hx
  rw [Finset.mem_image] at hx
  obtain ⟨e, he, rfl⟩ := hx
  simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he
  have h1 : sc.1.2 ⟨e.val + 1, by omega⟩ = b := by rw [← sc.2 e he.1]; exact he.2
  rw [← compressIdx_succ sc.1.2 b e.val (by omega) he.2]
  exact compressIdx_lt sc.1.2 b ⟨e.val + 1, by omega⟩ h1

private lemma compressEdges_runs {L : ℕ} (sc : PathCfg L) (b : Bool) :
    runs (compressEdges sc b) = cfgRuns sc b := by
  unfold runs cfgRuns compressEdges
  let f : Fin (L - 1) → ℕ := fun e => compressIdx sc.1.2 b ⟨e.val, by omega⟩
  have hinj : Set.InjOn f (cfgEdges sc b) := by
    intro e1 he1 e2 he2 heq
    simp only [Finset.mem_coe, cfgEdges, Finset.mem_filter, beq_iff_eq] at he1 he2
    rcases lt_trichotomy e1.val e2.val with hlt | hval | hgt
    · have := compressIdx_strictMono sc.1.2 b he1.2 (i2 := ⟨e2.val, by omega⟩) hlt
      change compressIdx sc.1.2 b ⟨e1.val, by omega⟩ = compressIdx sc.1.2 b ⟨e2.val, by omega⟩ at heq
      omega
    · exact Fin.ext hval
    · have := compressIdx_strictMono sc.1.2 b he2.2 (i2 := ⟨e1.val, by omega⟩) hgt
      change compressIdx sc.1.2 b ⟨e1.val, by omega⟩ = compressIdx sc.1.2 b ⟨e2.val, by omega⟩ at heq
      omega
  have hiff : ∀ e ∈ cfgEdges sc b,
      (f e = 0 ∨ f e - 1 ∉ (cfgEdges sc b).image f) ↔
      (e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1) := by
    intro e he
    simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he
    constructor
    · intro h
      by_cases he0 : e.val = 0
      · exact Or.inl he0
      · right
        intro hlt hm
        rcases h with hf0 | hnot
        · have hm_b : sc.1.2 ⟨e.val - 1, by omega⟩ = b := by
            have := sc.2 ⟨e.val - 1, hlt⟩ hm
            have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at this
            rw [this]; exact he.2
          have hpos := compressIdx_strictMono sc.1.2 b hm_b (i2 := ⟨e.val, by omega⟩) (by dsimp only; omega)
          change compressIdx sc.1.2 b ⟨e.val, by omega⟩ = 0 at hf0
          omega
        · apply hnot
          rw [Finset.mem_image]
          have hm_b : sc.1.2 ⟨e.val - 1, by omega⟩ = b := by
            have := sc.2 ⟨e.val - 1, hlt⟩ hm
            have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at this
            rw [this]; exact he.2
          refine ⟨⟨e.val - 1, hlt⟩, Finset.mem_filter.mpr ⟨hm, by simp [hm_b]⟩, ?_⟩
          have hsucc := compressIdx_succ sc.1.2 b (e.val - 1) (by omega) hm_b
          have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hsucc
          change compressIdx sc.1.2 b ⟨e.val - 1, by omega⟩ = compressIdx sc.1.2 b ⟨e.val, by omega⟩ - 1
          omega
    · intro h
      by_cases hf0 : f e = 0
      · exact Or.inl hf0
      · right
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨e', he', heq⟩ := hmem
        simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he'
        have hlt : e'.val < e.val := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heqv | hgt
          · have : e' = e := Fin.ext heqv.symm
            rw [this] at heq
            omega
          · have := compressIdx_strictMono sc.1.2 b he.2 (i2 := ⟨e'.val, by omega⟩) hgt
            change f e < f e' at this
            omega
        rcases h with he0 | hnot
        · omega
        · by_cases hstep : e'.val = e.val - 1
          · have he'eq : (⟨e.val - 1, by omega⟩ : Fin (L - 1)) = e' := Fin.ext (by dsimp only; omega)
            exact hnot (by omega) (he'eq ▸ he'.1)
          · -- e'.val + 1 < e.val, and both e'.val and e'.val + 1 have color b!
            have he'1_b : sc.1.2 ⟨e'.val + 1, by omega⟩ = b := by
              rw [← sc.2 e' he'.1]; exact he'.2
            have h1 := compressIdx_succ sc.1.2 b e'.val (by omega) he'.2
            have h2 := compressIdx_strictMono sc.1.2 b he'1_b (i2 := ⟨e.val, by omega⟩) (by dsimp only; omega)
            change compressIdx sc.1.2 b ⟨e'.val, by omega⟩ = compressIdx sc.1.2 b ⟨e.val, by omega⟩ - 1 at heq
            omega
  have hset : ((cfgEdges sc b).image f).filter (fun x => x = 0 ∨ x - 1 ∉ (cfgEdges sc b).image f) =
      ((cfgEdges sc b).filter (fun e => e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1)).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hx⟩
      have hx' : f e = 0 ∨ f e - 1 ∉ (cfgEdges sc b).image f := by
        simpa [Finset.mem_image] using hx
      exact ⟨e, ⟨he, (hiff e he).mp hx'⟩, rfl⟩
    · rintro ⟨e, ⟨he, hcond⟩, rfl⟩
      have hx' := (hiff e he).mpr hcond
      exact ⟨⟨e, he, rfl⟩, by simpa [Finset.mem_image] using hx'⟩
  rw [hset]
  exact Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))

private lemma runs_disjoint_shift (E1 E2 : Finset ℕ) (M1 : ℕ)
    (h1 : ∀ x ∈ E1, x + 1 < M1) :
    runs (E1 ∪ E2.image (· + M1)) = runs E1 + runs E2 := by
  let E2' := E2.image (· + M1)
  have hdisj : Disjoint E1 E2' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, _, rfl⟩ := hx2
    have := h1 _ hx1
    omega
  have hfilt : (E1 ∪ E2').filter (fun x => x = 0 ∨ x - 1 ∉ E1 ∪ E2') =
      E1.filter (fun x => x = 0 ∨ x - 1 ∉ E1) ∪
      (E2.filter (fun y => y = 0 ∨ y - 1 ∉ E2)).image (· + M1) := by
    ext x
    simp only [E2', Finset.mem_filter, Finset.mem_union, Finset.mem_image, not_or]
    constructor
    · rintro ⟨hx1 | ⟨y, hy, rfl⟩, hcond⟩
      · left
        refine ⟨hx1, ?_⟩
        rcases hcond with rfl | ⟨hnot1, _⟩
        · left; rfl
        · right; exact hnot1
      · right
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        rcases hcond with h0 | ⟨_, hnot2⟩
        · left; omega
        · by_cases hy0 : y = 0
          · left; exact hy0
          · right; intro hym
            apply hnot2
            exact ⟨y - 1, hym, by omega⟩
    · rintro (⟨hx1, hcond⟩ | ⟨y, ⟨hy, hcond⟩, rfl⟩)
      · refine ⟨Or.inl hx1, ?_⟩
        rcases hcond with rfl | hnot1
        · left; rfl
        · right
          refine ⟨hnot1, ?_⟩
          rintro ⟨y, _, hyq⟩
          have := h1 x hx1
          omega
      · refine ⟨Or.inr ⟨y, hy, rfl⟩, ?_⟩
        rcases hcond with rfl | hnot2
        · by_cases hM1 : M1 = 0
          · left; omega
          · right
            refine ⟨?_, ?_⟩
            · intro hm1; have := h1 _ hm1; omega
            · rintro ⟨z, _, hz⟩; omega
        · right
          refine ⟨?_, ?_⟩
          · intro hm1; have := h1 _ hm1; omega
          · rintro ⟨z, hz, hzeq⟩
            apply hnot2
            have : z = y - 1 := by omega
            rwa [← this]
  unfold runs
  change ((E1 ∪ E2').filter (fun x => x = 0 ∨ x - 1 ∉ E1 ∪ E2')).card = _
  rw [hfilt, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1)]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_filter] at hx1
  rw [Finset.mem_image] at hx2
  obtain ⟨y, _, rfl⟩ := hx2
  have := h1 _ hx1.1
  omega

/-- Equivalence between `Fin n` and `Fin (Le n) ⊕ Fin (Lo n)` via parity. -/
private def splitParity (n : ℕ) : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n) where
  toFun i :=
    if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by unfold Le; omega⟩
    else Sum.inr ⟨i.val / 2, by unfold Lo; omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have := j.isLt; unfold Lo at this; omega⟩
  left_inv i := by
    by_cases h : i.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega
  right_inv s := by
    cases s with
    | inl j => simp [Fin.ext_iff]
    | inr j => simp [Fin.ext_iff]; omega

private lemma splitParity_two_mul {n k : ℕ} (hk : 2 * k < n) :
    splitParity n ⟨2 * k, hk⟩ = Sum.inl ⟨k, by unfold Le; omega⟩ := by
  simp [splitParity, Fin.ext_iff]

private lemma splitParity_two_mul_add_one {n k : ℕ} (hk : 2 * k + 1 < n) :
    splitParity n ⟨2 * k + 1, hk⟩ = Sum.inr ⟨k, by unfold Lo; omega⟩ := by
  have hne : (2 * k + 1) % 2 ≠ 0 := by omega
  simp [splitParity, hne, Fin.ext_iff]; omega

/-- Equivalence between `Fin (n - 2)` and `Fin (Le n - 1) ⊕ Fin (Lo n - 1)`. -/
private def splitEdgeParity (n : ℕ) : Fin (n - 2) ≃ Fin (Le n - 1) ⊕ Fin (Lo n - 1) where
  toFun e :=
    if h : e.val % 2 = 0 then Sum.inl ⟨e.val / 2, by unfold Le; omega⟩
    else Sum.inr ⟨e.val / 2, by unfold Lo; omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have := j.isLt; unfold Lo at this; omega⟩
  left_inv e := by
    by_cases h : e.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega
  right_inv s := by
    cases s with
    | inl j => simp [Fin.ext_iff]
    | inr j => simp [Fin.ext_iff]; omega

private def profileOf {n : ℕ} (p : Equiv.Perm (Fin n)) : (Fin (Le n) → Bool) × (Fin (Lo n) → Bool) :=
  (fun i => decide ((p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1),
   fun i => decide ((p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1))

private lemma card_perm_with_profile_and_edges {n : ℕ}
    (sce : PathCfg (Le n)) (sco : PathCfg (Lo n))
    (hve : cfgVe sce + cfgVe sco = Le n) :
    let S : Finset (Fin (n - 2)) :=
      sce.1.1.image (fun e => (splitEdgeParity n).symm (Sum.inl e)) ∪
      sco.1.1.image (fun e => (splitEdgeParity n).symm (Sum.inr e))
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      profileOf p = (sce.1.2, sco.1.2) ∧ ∀ e ∈ S, Violates p e)).card =
      2 ^ (cfgRuns sce false + cfgRuns sco false + cfgRuns sce true + cfgRuns sco true) *
      (Le n - (cfgKe sce + cfgKe sco)).factorial *
      (Lo n - (cfgKo sce + cfgKo sco)).factorial := by
  intro S
  set M1f := (Finset.univ.filter (fun i : Fin (Le n) => sce.1.2 i = false)).card
  set M2f := (Finset.univ.filter (fun i : Fin (Lo n) => sco.1.2 i = false)).card
  set M1t := (Finset.univ.filter (fun i : Fin (Le n) => sce.1.2 i = true)).card
  set M2t := (Finset.univ.filter (fun i : Fin (Lo n) => sco.1.2 i = true)).card
  have hM1f : M1f = cfgVe sce := by unfold M1f cfgVe; congr 1; ext i; simp
  have hM2f : M2f = cfgVe sco := by unfold M2f cfgVe; congr 1; ext i; simp
  have hMf : M1f + M2f = Le n := by rw [hM1f, hM2f]; exact hve
  have h1tot : M1f + M1t = Le n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Le n))))
      (p := fun i => sce.1.2 i = false)
    simpa [M1f, M1t] using this
  have h2tot : M2f + M2t = Lo n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Lo n))))
      (p := fun i => sco.1.2 i = false)
    simpa [M2f, M2t] using this
  have hMt : M1t + M2t = Lo n := by omega
  -- Combined compressed edge sets on Fin (Le n) and Fin (Lo n)
  let Ef : Finset ℕ := compressEdges sce false ∪ (compressEdges sco false).image (· + M1f)
  let Et : Finset ℕ := compressEdges sce true ∪ (compressEdges sco true).image (· + M1t)
  have hEf_bound : ∀ x ∈ Ef, x + 1 < Le n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · have := compressEdges_bound sce false x h1; omega
    · rw [Finset.mem_image] at h2; obtain ⟨y, hy, rfl⟩ := h2
      have := compressEdges_bound sco false y hy; omega
  have hEt_bound : ∀ x ∈ Et, x + 1 < Lo n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · have := compressEdges_bound sce true x h1; omega
    · rw [Finset.mem_image] at h2; obtain ⟨y, hy, rfl⟩ := h2
      have := compressEdges_bound sco true y hy; omega
  have hEf_card : Ef.card = cfgKe sce + cfgKe sco := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1f),
      compressEdges_card, compressEdges_card]
    · rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2; obtain ⟨y, _, rfl⟩ := hx2
      have := compressEdges_bound sce false (y + M1f) hx1; omega
  have hEt_card : Et.card = cfgKo sce + cfgKo sco := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1t),
      compressEdges_card, compressEdges_card]
    · rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2; obtain ⟨y, _, rfl⟩ := hx2
      have := compressEdges_bound sce true (y + M1t) hx1; omega
  have hEf_runs : runs Ef = cfgRuns sce false + cfgRuns sco false := by
    rw [runs_disjoint_shift _ _ M1f (compressEdges_bound sce false),
      compressEdges_runs, compressEdges_runs]
  have hEt_runs : runs Et = cfgRuns sce true + cfgRuns sco true := by
    rw [runs_disjoint_shift _ _ M1t (compressEdges_bound sce true),
      compressEdges_runs, compressEdges_runs]
  -- Build equivalence `posEquiv : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n)` mapping false-positions to inl and true-positions to inr
  let toSlot : Fin n → Fin (Le n) ⊕ Fin (Lo n) := fun x =>
    match splitParity n x with
    | Sum.inl i =>
      if h : sce.1.2 i = false then Sum.inl ⟨compressIdx sce.1.2 false i, by have := compressIdx_lt sce.1.2 false i h; omega⟩
      else Sum.inr ⟨compressIdx sce.1.2 true i, by have := compressIdx_lt sce.1.2 true i (by cases h' : sce.1.2 i <;> simp_all); omega⟩
    | Sum.inr i =>
      if h : sco.1.2 i = false then Sum.inl ⟨M1f + compressIdx sco.1.2 false i, by have := compressIdx_lt sco.1.2 false i h; omega⟩
      else Sum.inr ⟨M1t + compressIdx sco.1.2 true i, by have := compressIdx_lt sco.1.2 true i (by cases h' : sco.1.2 i <;> simp_all); omega⟩
  have htoSlot_inj : Function.Injective toSlot := by
    intro x1 x2 heq
    apply (splitParity n).injective
    dsimp only [toSlot] at heq
    cases h1 : splitParity n x1 with
    | inl i1 =>
      cases h2 : splitParity n x2 with
      | inl i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sce.1.2 i1 = false <;> by_cases c2 : sce.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sce.1.2 false c1 hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sce.1.2 false c2 hgt; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sce.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have c2' : sce.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sce.1.2 true c1' hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sce.1.2 true c2' hgt; omega
      | inr i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sce.1.2 i1 = false <;> by_cases c2 : sco.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          have := compressIdx_lt sce.1.2 false i1 c1; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sce.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have := compressIdx_lt sce.1.2 true i1 c1'; omega
    | inr i1 =>
      cases h2 : splitParity n x2 with
      | inl i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sco.1.2 i1 = false <;> by_cases c2 : sce.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          have := compressIdx_lt sce.1.2 false i2 c2; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c2' : sce.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          have := compressIdx_lt sce.1.2 true i2 c2'; omega
      | inr i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sco.1.2 i1 = false <;> by_cases c2 : sco.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sco.1.2 false c1 hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sco.1.2 false c2 hgt; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sco.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have c2' : sco.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sco.1.2 true c1' hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sco.1.2 true c2' hgt; omega
  have hcard_eq : Fintype.card (Fin n) = Fintype.card (Fin (Le n) ⊕ Fin (Lo n)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold Le Lo; omega
  let posEquiv : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n) :=
    Equiv.ofBijective toSlot ((Fintype.bijective_iff_injective_and_card toSlot).mpr ⟨htoSlot_inj, hcard_eq⟩)
  -- Now biject `Valid1D (Le n) Ef × Valid1D (Lo n) Et` with our filtered permutations!
  let buildPerm : Equiv.Perm (Fin (Le n)) × Equiv.Perm (Fin (Lo n)) → Equiv.Perm (Fin n) :=
    fun ⟨fe, fo⟩ => posEquiv.trans ((Equiv.sumCongr fe fo).trans (splitParity n).symm)
  have hbuild_inj : Function.Injective buildPerm := by
    rintro ⟨fe1, fo1⟩ ⟨fe2, fo2⟩ heq
    have hsum : Equiv.sumCongr fe1 fo1 = Equiv.sumCongr fe2 fo2 := by
      ext s
      have := congrArg (fun p => splitParity n (p (posEquiv.symm s))) heq
      simpa [buildPerm] using this
    apply Prod.ext
    · apply Equiv.ext; intro x
      have h := congrArg (fun e => e (Sum.inl x)) hsum
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h
      exact h
    · apply Equiv.ext; intro x
      have h := congrArg (fun e => e (Sum.inr x)) hsum
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h
      exact h
  have hcard_bij :
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
        profileOf p = (sce.1.2, sco.1.2) ∧ ∀ e ∈ S, Violates p e)).card =
      ((Finset.univ.filter (Valid1D (Le n) Ef)) ×ˢ (Finset.univ.filter (Valid1D (Lo n) Et))).card := by
    symm
    apply Finset.card_bij (fun fg _ => buildPerm fg)
    · rintro ⟨fe, fo⟩ hfg
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
      obtain ⟨hfe, hfo⟩ := hfg
      constructor
      · -- profileOf (buildPerm (fe, fo)) = (sce.1.2, sco.1.2)
        ext i
        · simp only [profileOf, buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot,
            splitParity_two_mul]
          by_cases hc : sce.1.2 i = false
          · simp [dif_pos hc, hc, splitParity]
          · have hc' : sce.1.2 i = true := Bool.eq_true_of_not_eq_false hc
            simp [dif_neg hc, hc', splitParity]
        · simp only [profileOf, buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot,
            splitParity_two_mul_add_one]
          by_cases hc : sco.1.2 i = false
          · simp [dif_pos hc, hc, splitParity]
          · have hc' : sco.1.2 i = true := Bool.eq_true_of_not_eq_false hc
            simp [dif_neg hc, hc', splitParity]
      · -- ∀ e ∈ S, Violates (buildPerm (fe, fo)) e
        intro e heS
        simp only [S, Finset.mem_union, Finset.mem_image] at heS
        rcases heS with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
        · unfold Violates
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hce : sce.1.2 ⟨e'.val, by omega⟩ = sce.1.2 ⟨e'.val + 1, by omega⟩ := sce.2 e' he'
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2]
          by_cases hc : sce.1.2 ⟨e'.val, by omega⟩ = false
          · have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hce, hc]
            simp only [dif_pos hc, dif_pos hc2, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
              Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sce.1.2 false e'.val (by omega) hc
            have hmemEf : compressIdx sce.1.2 false ⟨e'.val, by omega⟩ ∈ Ef := by
              apply Finset.mem_union_left
              unfold compressEdges
              exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc]⟩, rfl⟩
            have hd := hfe _ hmemEf (hEf_bound _ hmemEf)
            have hfin : (⟨compressIdx sce.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sce.1.2 false ⟨e'.val, by omega⟩ + 1, hEf_bound _ hmemEf⟩ := by
              ext; exact hidx
            rw [hfin]
            unfold Nat.dist at hd ⊢; omega
          · have hc' : sce.1.2 ⟨e'.val, by omega⟩ = true := Bool.eq_true_of_not_eq_false hc
            have hc2 : ¬ sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hce]; exact hc
            have hc2' : sce.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← hce, hc']
            simp only [dif_neg hc, dif_neg hc2, Equiv.sumCongr_apply, Sum.map_inr,
              splitParity, Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sce.1.2 true e'.val (by omega) hc'
            have hmemEt : compressIdx sce.1.2 true ⟨e'.val, by omega⟩ ∈ Et := by
              apply Finset.mem_union_left
              unfold compressEdges
              exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc']⟩, rfl⟩
            have hd := hfo _ hmemEt (hEt_bound _ hmemEt)
            have hfin : (⟨compressIdx sce.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 true ⟨e'.val + 1, by omega⟩ hc2'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sce.1.2 true ⟨e'.val, by omega⟩ + 1, hEt_bound _ hmemEt⟩ := by
              ext; exact hidx
            rw [hfin]
            unfold Nat.dist at hd ⊢; omega
        · unfold Violates
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hco : sco.1.2 ⟨e'.val, by omega⟩ = sco.1.2 ⟨e'.val + 1, by omega⟩ := sco.2 e' he'
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2]
          by_cases hc : sco.1.2 ⟨e'.val, by omega⟩ = false
          · have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hco, hc]
            simp only [dif_pos hc, dif_pos hc2, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
              Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sco.1.2 false e'.val (by omega) hc
            have hmemEf : compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f ∈ Ef := by
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              exact ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩,
                Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc]⟩, rfl⟩, rfl⟩
            have hd := hfe _ hmemEf (hEf_bound _ hmemEf)
            have hfin1 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f, by have := hEf_bound _ hmemEf; omega⟩ := by
              ext; dsimp; omega
            have hfin2 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f + 1, hEf_bound _ hmemEf⟩ := by
              ext; dsimp; omega
            rw [hfin1, hfin2]
            unfold Nat.dist at hd ⊢; omega
          · have hc' : sco.1.2 ⟨e'.val, by omega⟩ = true := Bool.eq_true_of_not_eq_false hc
            have hc2 : ¬ sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hco]; exact hc
            have hc2' : sco.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← hco, hc']
            simp only [dif_neg hc, dif_neg hc2, Equiv.sumCongr_apply, Sum.map_inr,
              splitParity, Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sco.1.2 true e'.val (by omega) hc'
            have hmemEt : compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t ∈ Et := by
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              exact ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩,
                Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc']⟩, rfl⟩, rfl⟩
            have hd := hfo _ hmemEt (hEt_bound _ hmemEt)
            have hfin1 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val, by omega⟩ hc'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t, by have := hEt_bound _ hmemEt; omega⟩ := by
              ext; dsimp; omega
            have hfin2 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val + 1, by omega⟩ hc2'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t + 1, hEt_bound _ hmemEt⟩ := by
              ext; dsimp; omega
            rw [hfin1, hfin2]
            unfold Nat.dist at hd ⊢; omega
    · intro fg1 _ fg2 _ h; exact hbuild_inj h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hprof, hviol⟩ := hp
      -- Extract fe and fo from `q := posEquiv.symm.trans (p.trans (splitParity n))`
      let q : Equiv.Perm (Fin (Le n) ⊕ Fin (Lo n)) := posEquiv.symm.trans (p.trans (splitParity n))
      have hq_pres : ∀ x : Fin n, (posEquiv x).isLeft = (splitParity n (p x)).isLeft := by
        intro x
        have hpe : ∀ i : Fin (Le n), decide ((p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1) = sce.1.2 i :=
          congrFun (congrArg Prod.fst hprof)
        have hpo : ∀ i : Fin (Lo n), decide ((p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1) = sco.1.2 i :=
          congrFun (congrArg Prod.snd hprof)
        simp only [posEquiv, Equiv.ofBijective_apply, toSlot]
        cases hsp : splitParity n x with
        | inl i =>
          have hx : x = ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩ := by
            have := congrArg (splitParity n).symm hsp
            rw [Equiv.symm_apply_apply] at this
            exact this
          subst hx
          have hci := hpe i
          cases hc : sce.1.2 i
          · simp only [hc, ↓reduceDIte, Sum.isLeft_inl]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 0 := by
              have := of_decide_eq_false hci; omega
            simp [splitParity, hmod]
          · simp only [hc, Bool.true_eq_false, ↓reduceDIte, Sum.isLeft_inr]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1 := of_decide_eq_true hci
            simp [splitParity, show (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 ≠ 0 by omega]
        | inr i =>
          have hx : x = ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩ := by
            have := congrArg (splitParity n).symm hsp
            rw [Equiv.symm_apply_apply] at this
            exact this
          subst hx
          have hci := hpo i
          cases hc : sco.1.2 i
          · simp only [hc, ↓reduceDIte, Sum.isLeft_inl]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 0 := by
              have := of_decide_eq_false hci; omega
            simp [splitParity, hmod]
          · simp only [hc, Bool.true_eq_false, ↓reduceDIte, Sum.isLeft_inr]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := of_decide_eq_true hci
            simp [splitParity, show (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 ≠ 0 by omega]
      have hq_inl : ∀ a : Fin (Le n), ∃ b : Fin (Le n), q (Sum.inl a) = Sum.inl b := by
        intro a
        have h := hq_pres (posEquiv.symm (Sum.inl a))
        simp only [Equiv.apply_symm_apply, Sum.isLeft_inl] at h
        cases hq : q (Sum.inl a) with
        | inl b => exact ⟨b, rfl⟩
        | inr b =>
          have : (q (Sum.inl a)).isLeft = false := by simp [hq]
          rw [show splitParity n (p (posEquiv.symm (Sum.inl a))) = q (Sum.inl a) from rfl] at h
          rw [this] at h; cases h
      have hq_inr : ∀ a : Fin (Lo n), ∃ b : Fin (Lo n), q (Sum.inr a) = Sum.inr b := by
        intro a
        have h := hq_pres (posEquiv.symm (Sum.inr a))
        simp only [Equiv.apply_symm_apply, Sum.isLeft_inr] at h
        cases hq : q (Sum.inr a) with
        | inl b =>
          have : (q (Sum.inr a)).isLeft = true := by simp [hq]
          rw [show splitParity n (p (posEquiv.symm (Sum.inr a))) = q (Sum.inr a) from rfl] at h
          rw [this] at h; cases h
        | inr b => exact ⟨b, rfl⟩
      choose fe_fn hfe_fn using hq_inl
      choose fo_fn hfo_fn using hq_inr
      have hfe_inj : Function.Injective fe_fn := by
        intro a1 a2 h
        have : q (Sum.inl a1) = q (Sum.inl a2) := by rw [hfe_fn, hfe_fn, h]
        exact Sum.inl.inj (q.injective this)
      have hfo_inj : Function.Injective fo_fn := by
        intro a1 a2 h
        have : q (Sum.inr a1) = q (Sum.inr a2) := by rw [hfo_fn, hfo_fn, h]
        exact Sum.inr.inj (q.injective this)
      let fe : Equiv.Perm (Fin (Le n)) := Equiv.ofBijective fe_fn (Finite.injective_iff_bijective.mp hfe_inj)
      let fo : Equiv.Perm (Fin (Lo n)) := Equiv.ofBijective fo_fn (Finite.injective_iff_bijective.mp hfo_inj)
      have hbuild_eq : buildPerm (fe, fo) = p := by
        apply Equiv.ext; intro x
        have hq_eq : Equiv.sumCongr fe fo (posEquiv x) = q (posEquiv x) := by
          cases hpx : posEquiv x with
          | inl a => simp [fe, hfe_fn a]
          | inr a => simp [fo, hfo_fn a]
        have := congrArg (splitParity n).symm hq_eq
        simpa [buildPerm, q] using this
      refine ⟨(fe, fo), ?_, hbuild_eq⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · -- Valid1D (Le n) Ef fe
        intro x hx hxlt
        simp only [Ef, Finset.mem_union, Finset.mem_image, compressEdges, cfgEdges,
          Finset.mem_filter, beq_iff_eq] at hx
        rcases hx with ⟨e', ⟨he', hc⟩, rfl⟩ | ⟨y, ⟨e', ⟨he', hc⟩, rfl⟩, rfl⟩
        · have heS : (splitEdgeParity n).symm (Sum.inl e') ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← sce.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
            Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sce.1.2 false e'.val (by omega) hc
          have hfin : (⟨compressIdx sce.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sce.1.2 false ⟨e'.val, by omega⟩ + 1, hxlt⟩ := by ext; exact hidx
          rw [hfin] at hv
          unfold Nat.dist at hv ⊢; omega
        · have heS : (splitEdgeParity n).symm (Sum.inr e') ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← sco.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
            Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sco.1.2 false e'.val (by omega) hc
          have hfin1 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f, by omega⟩ := by ext; dsimp; omega
          have hfin2 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f + 1, hxlt⟩ := by ext; dsimp; omega
          rw [hfin1, hfin2] at hv
          unfold Nat.dist at hv ⊢; omega
      · -- Valid1D (Lo n) Et fo
        intro x hx hxlt
        simp only [Et, Finset.mem_union, Finset.mem_image, compressEdges, cfgEdges,
          Finset.mem_filter, beq_iff_eq] at hx
        rcases hx with ⟨e', ⟨he', hc⟩, rfl⟩ | ⟨y, ⟨e', ⟨he', hc⟩, rfl⟩, rfl⟩
        · have heS : (splitEdgeParity n).symm (Sum.inl e') ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← sce.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, Bool.true_eq_false, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
            splitParity, Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sce.1.2 true e'.val (by omega) hc
          have hfin : (⟨compressIdx sce.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 true ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sce.1.2 true ⟨e'.val, by omega⟩ + 1, hxlt⟩ := by ext; exact hidx
          rw [hfin] at hv
          unfold Nat.dist at hv ⊢; omega
        · have heS : (splitEdgeParity n).symm (Sum.inr e') ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← sco.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, Bool.true_eq_false, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
            splitParity, Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sco.1.2 true e'.val (by omega) hc
          have hfin1 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t, by omega⟩ := by ext; dsimp; omega
          have hfin2 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t + 1, hxlt⟩ := by ext; dsimp; omega
          rw [hfin1, hfin2] at hv
          unfold Nat.dist at hv ⊢; omega
  rw [hcard_bij, Finset.card_product, card_valid1D Ef.card (Le n) Ef rfl hEf_bound,
    card_valid1D Et.card (Lo n) Et rfl hEt_bound, hEf_runs, hEt_runs, hEf_card, hEt_card]
  ring

private lemma a_eq_path_sum (n : ℕ) :
    (a n : ℤ) = ∑ sce : PathCfg (Le n), ∑ sco : PathCfg (Lo n),
      if cfgVe sce + cfgVe sco = Le n then
        cfgWeight sce * cfgWeight sco *
          ((Le n - (cfgKe sce + cfgKe sco)).factorial : ℤ) *
          ((Lo n - (cfgKo sce + cfgKo sco)).factorial : ℤ)
      else 0 := by
  rw [a_eq_ie]
  -- Partition each `S` by `profileOf p`, then re-index `S` via `splitEdgeParity n`
  have hpart : ∀ S : Finset (Fin (n - 2)),
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) =
        ∑ ce : Fin (Le n) → Bool, ∑ co : Fin (Lo n) → Bool,
          ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            profileOf p = (ce, co) ∧ ∀ e ∈ S, Violates p e)).card : ℤ) := by
    intro S
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e))
      (t := (Finset.univ : Finset ((Fin (Le n) → Bool) × (Fin (Lo n) → Bool))))
      (f := profileOf) (fun _ _ => Finset.mem_univ _)
    rw [hcard, Nat.cast_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ce _
    apply Finset.sum_congr rfl; intro co _
    congr 2; ext p; simp [and_comm]
  simp_rw [hpart]
  -- Re-index S : Finset (Fin (n - 2)) as (Se, So) : Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1))
  let toS : Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1)) → Finset (Fin (n - 2)) :=
    fun ⟨Se, So⟩ =>
      Se.image (fun e => (splitEdgeParity n).symm (Sum.inl e)) ∪
      So.image (fun e => (splitEdgeParity n).symm (Sum.inr e))
  have htoS_bij : Function.Bijective toS := by
    let invS : Finset (Fin (n - 2)) → Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1)) :=
      fun S =>
        (Finset.univ.filter (fun e => (splitEdgeParity n).symm (Sum.inl e) ∈ S),
         Finset.univ.filter (fun e => (splitEdgeParity n).symm (Sum.inr e) ∈ S))
    refine Function.bijective_iff_has_inverse.mpr ⟨invS, ?_, ?_⟩
    · rintro ⟨Se, So⟩
      ext e
      · simp only [invS, toS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inl.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, or_false]
      · simp only [invS, toS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inr.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, false_or]
    · intro S
      ext e
      simp only [toS, invS, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases h : splitEdgeParity n e with
      | inl e' =>
        have he : e = (splitEdgeParity n).symm (Sum.inl e') := by rw [← h, Equiv.symm_apply_apply]
        rw [he]
        simp
      | inr e' =>
        have he : e = (splitEdgeParity n).symm (Sum.inr e') := by rw [← h, Equiv.symm_apply_apply]
        rw [he]
        simp
  rw [← Fintype.sum_equiv (Equiv.ofBijective toS htoS_bij) _ _ (fun _ => rfl)]
  simp only [Equiv.ofBijective_apply]
  rw [Fintype.sum_prod_type]
  -- Pull ∑ ce, ∑ co inside and match with PathCfg
  have hcard_toS : ∀ Se So, (toS (Se, So)).card = Se.card + So.card := by
    intro Se So
    unfold toS
    have hinj1 : Function.Injective (fun e => (splitEdgeParity n).symm (Sum.inl e)) :=
      (splitEdgeParity n).symm.injective.comp Sum.inl_injective
    have hinj2 : Function.Injective (fun e => (splitEdgeParity n).symm (Sum.inr e)) :=
      (splitEdgeParity n).symm.injective.comp Sum.inr_injective
    rw [Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨e1, _, rfl⟩ := hx1
    obtain ⟨e2, _, h2⟩ := hx2
    have := (splitEdgeParity n).symm.injective h2
    cases this
  -- Swap sums to ∑ (Se, ce), ∑ (So, co)
  have hzero_bad : ∀ Se So ce co,
      (¬ (∀ e ∈ Se, ce ⟨e.val, by omega⟩ = ce ⟨e.val + 1, by omega⟩) ∨
       ¬ (∀ e ∈ So, co ⟨e.val, by omega⟩ = co ⟨e.val + 1, by omega⟩) ∨
       (Finset.univ.filter (fun i : Fin (Le n) => !ce i)).card +
       (Finset.univ.filter (fun i : Fin (Lo n) => !co i)).card ≠ Le n) →
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
        profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card = 0 := by
    intro Se So ce co hbad
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hprof, hviol⟩
    rcases hbad with hbe | hbo | hbv
    · apply hbe
      intro e he
      have hv := hviol _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      unfold Violates at hv
      have h1 : ce ⟨e.val, by omega⟩ = decide ((p ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1) :=
        (congrFun (congrArg Prod.fst hprof) ⟨e.val, by omega⟩).symm
      have h2 : ce ⟨e.val + 1, by omega⟩ = decide ((p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1) := by
        have ht := (congrFun (congrArg Prod.fst hprof) ⟨e.val + 1, by omega⟩).symm
        dsimp only [profileOf] at ht
        have hfin : (⟨2 * (e.val + 1), by have := e.isLt; unfold Le at this; omega⟩ : Fin n) =
            ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at ht; exact ht
      rw [h1, h2]
      have hval : ((splitEdgeParity n).symm (Sum.inl e)).val = 2 * e.val := rfl
      have hfin1 : (⟨((splitEdgeParity n).symm (Sum.inl e)).val, by omega⟩ : Fin n) =
          ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext hval
      have hfin2 : (⟨((splitEdgeParity n).symm (Sum.inl e)).val + 2, by omega⟩ : Fin n) =
          ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext (by dsimp; rw [hval])
      rw [hfin1, hfin2] at hv
      unfold Nat.dist at hv
      by_cases hp1 : (p ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1
      · have hp2 : (p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1 := by omega
        simp [hp1, hp2]
      · have hp2 : (p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 ≠ 1 := by omega
        simp [hp1, hp2]
    · apply hbo
      intro e he
      have hv := hviol _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      unfold Violates at hv
      have h1 : co ⟨e.val, by omega⟩ = decide ((p ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1) :=
        (congrFun (congrArg Prod.snd hprof) ⟨e.val, by omega⟩).symm
      have h2 : co ⟨e.val + 1, by omega⟩ = decide ((p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1) := by
        have ht := (congrFun (congrArg Prod.snd hprof) ⟨e.val + 1, by omega⟩).symm
        dsimp only [profileOf] at ht
        have hfin : (⟨2 * (e.val + 1) + 1, by have := e.isLt; unfold Lo at this; omega⟩ : Fin n) =
            ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at ht; exact ht
      rw [h1, h2]
      have hval : ((splitEdgeParity n).symm (Sum.inr e)).val = 2 * e.val + 1 := rfl
      have hfin1 : (⟨((splitEdgeParity n).symm (Sum.inr e)).val, by omega⟩ : Fin n) =
          ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext hval
      have hfin2 : (⟨((splitEdgeParity n).symm (Sum.inr e)).val + 2, by omega⟩ : Fin n) =
          ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext (by dsimp; rw [hval])
      rw [hfin1, hfin2] at hv
      unfold Nat.dist at hv
      by_cases hp1 : (p ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1
      · have hp2 : (p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := by omega
        simp [hp1, hp2]
      · have hp2 : (p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 ≠ 1 := by omega
        simp [hp1, hp2]
    · apply hbv
      -- Number of positions with even output value equals number of even values in Fin n, which is Le n!
      have htot : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card = Le n := by
        have hbij : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card =
            (Finset.univ.filter (fun y : Fin n => y.val % 2 = 0)).card := by
          apply Finset.card_bij (fun x _ => p x)
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
          · intro x1 _ x2 _ h; exact p.injective h
          · intro y hy; exact ⟨p.symm y, by simpa using hy, by simp⟩
        rw [hbij]
        have hbij2 : (Finset.univ.filter (fun y : Fin n => y.val % 2 = 0)).card = (Finset.univ : Finset (Fin (Le n))).card := by
          apply Finset.card_bij (fun y hy => ⟨y.val / 2, by unfold Le; omega⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro y1 hy1 y2 hy2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
            simp only [Fin.mk.injEq] at h
            ext; omega
          · intro j _
            exact ⟨⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩, by simp, by ext; simp⟩
        rw [hbij2, Finset.card_univ, Fintype.card_fin]
      have hsplit : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card =
          (Finset.univ.filter (fun i : Fin (Le n) => !ce i)).card +
          (Finset.univ.filter (fun i : Fin (Lo n) => !co i)).card := by
        rw [← Finset.card_disjSum]
        apply Finset.card_bij (fun x _ => splitParity n x)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          cases hsp : splitParity n x with
          | inl i =>
            have hx' : x = ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩ := by
              have := congrArg (splitParity n).symm hsp; rw [Equiv.symm_apply_apply] at this; exact this
            rw [hx'] at hx
            have h1 := congrFun (congrArg Prod.fst hprof) i
            dsimp only [profileOf] at h1
            simp only [Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← h1]; simp [hx]
          | inr i =>
            have hx' : x = ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩ := by
              have := congrArg (splitParity n).symm hsp; rw [Equiv.symm_apply_apply] at this; exact this
            rw [hx'] at hx
            have h1 := congrFun (congrArg Prod.snd hprof) i
            dsimp only [profileOf] at h1
            simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← h1]; simp [hx]
        · intro x1 _ x2 _ h; exact (splitParity n).injective h
        · intro s hs
          cases s with
          | inl i =>
            simp only [Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have h1 := congrFun (congrArg Prod.fst hprof) i
            dsimp only [profileOf] at h1
            rw [← h1] at hs
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 0 := by
              have : ¬ (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1 := by simpa using hs
              omega
            exact ⟨⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩, by simp [hmod], splitParity_two_mul _⟩
          | inr i =>
            simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have h1 := congrFun (congrArg Prod.snd hprof) i
            dsimp only [profileOf] at h1
            rw [← h1] at hs
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 0 := by
              have : ¬ (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := by simpa using hs
              omega
            exact ⟨⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩, by simp [hmod], splitParity_two_mul_add_one _⟩
      rw [hsplit] at htot; exact htot
  -- Rewrite LHS as sum over PathCfg (Le n) × PathCfg (Lo n)
  let F : (Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool)) →
          (Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool)) → ℤ :=
    fun ⟨Se, ce⟩ ⟨So, co⟩ =>
      (-1 : ℤ) ^ (Se.card + So.card) *
        ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
          profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card : ℤ)
  have hlhs : ∑ Se : Finset (Fin (Le n - 1)), ∑ So : Finset (Fin (Lo n - 1)),
      (-1 : ℤ) ^ (toS (Se, So)).card *
        ∑ ce : Fin (Le n) → Bool, ∑ co : Fin (Lo n) → Bool,
          ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card : ℤ) =
      ∑ pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool),
        ∑ po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool), F pe po := by
    simp_rw [hcard_toS, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro Se _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ce _
    rw [Fintype.sum_prod_type]
  rw [hlhs]
  -- Restrict to PathCfg (Le n) and PathCfg (Lo n) since invalid terms vanish
  have hsub1 : ∀ pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool),
      ∑ po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool), F pe po =
        ∑ sco : PathCfg (Lo n), F pe sco.1 := by
    intro pe
    rw [← Fintype.sum_subtype_add_sum_subtype
      (p := fun po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool) =>
        ∀ e ∈ po.1, po.2 ⟨e.val, by omega⟩ = po.2 ⟨e.val + 1, by omega⟩)]
    have h0 : ∑ x : {po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool) //
        ¬ ∀ e ∈ po.1, po.2 ⟨e.val, by omega⟩ = po.2 ⟨e.val + 1, by omega⟩}, F pe x.1 = 0 := by
      apply Finset.sum_eq_zero; intro x _
      dsimp only [F]
      rw [hzero_bad pe.1 x.1.1 pe.2 x.1.2 (Or.inr (Or.inl x.2))]
      simp
    rw [h0, add_zero]
  simp_rw [hsub1]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool) =>
      ∀ e ∈ pe.1, pe.2 ⟨e.val, by omega⟩ = pe.2 ⟨e.val + 1, by omega⟩)]
  have h0e : ∑ x : {pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool) //
      ¬ ∀ e ∈ pe.1, pe.2 ⟨e.val, by omega⟩ = pe.2 ⟨e.val + 1, by omega⟩},
      ∑ sco : PathCfg (Lo n), F x.1 sco.1 = 0 := by
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro sco _
    dsimp only [F]
    rw [hzero_bad x.1.1 sco.1.1 x.1.2 sco.1.2 (Or.inl x.2)]
    simp
  rw [h0e, add_zero]
  apply Finset.sum_congr rfl; intro sce _
  apply Finset.sum_congr rfl; intro sco _
  dsimp only [F]
  split_ifs with hve
  · rw [card_perm_with_profile_and_edges sce sco hve]
    unfold cfgWeight
    push_cast
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  · rw [hzero_bad sce.1.1 sco.1.1 sce.1.2 sco.1.2 (Or.inr (Or.inr hve))]
    simp

/-! ### Part 3: Fast computable 3D path-DP and correctness proof -/

private def zipAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys

private def zipAdd2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zipAdd x y :: zipAdd2 xs ys

private def zipAdd3 : List (List (List ℤ)) → List (List (List ℤ)) → List (List (List ℤ))
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zipAdd2 x y :: zipAdd3 xs ys

private def scale3 (c : ℤ) : List (List (List ℤ)) → List (List (List ℤ)) :=
  List.map (List.map (List.map (fun x => c * x)))

private def shiftVe (t : List (List (List ℤ))) : List (List (List ℤ)) := [] :: t
private def shiftKe (t : List (List (List ℤ))) : List (List (List ℤ)) := t.map (fun m => [] :: m)
private def shiftKo (t : List (List (List ℤ))) : List (List (List ℤ)) := t.map (fun m => m.map (fun r => 0 :: r))

private def get1 (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0
private def get2 (l : List (List ℤ)) (i j : ℕ) : ℤ := get1 (l.getD i []) j
private def get3 (l : List (List (List ℤ))) (i j k : ℕ) : ℤ := get2 (l.getD i []) j k

private lemma get1_zipAdd : ∀ (xs ys : List ℤ) (i : ℕ),
    get1 (zipAdd xs ys) i = get1 xs i + get1 ys i
  | [], ys, i => by simp [zipAdd, get1]
  | x :: xs, [], i => by simp [zipAdd, get1]
  | x :: xs, y :: ys, 0 => by simp [zipAdd, get1]
  | x :: xs, y :: ys, i + 1 => by simp only [zipAdd, get1, List.getD_cons_succ]; exact get1_zipAdd xs ys i

private lemma get2_zipAdd2 : ∀ (xs ys : List (List ℤ)) (i j : ℕ),
    get2 (zipAdd2 xs ys) i j = get2 xs i j + get2 ys i j
  | [], ys, i, j => by simp [zipAdd2, get2, get1]
  | x :: xs, [], i, j => by simp [zipAdd2, get2, get1]
  | x :: xs, y :: ys, 0, j => by simp [zipAdd2, get2, get1_zipAdd]
  | x :: xs, y :: ys, i + 1, j => by simp only [zipAdd2, get2, List.getD_cons_succ]; exact get2_zipAdd2 xs ys i j

private lemma get3_zipAdd3 : ∀ (xs ys : List (List (List ℤ))) (i j k : ℕ),
    get3 (zipAdd3 xs ys) i j k = get3 xs i j k + get3 ys i j k
  | [], ys, i, j, k => by simp [zipAdd3, get3, get2, get1]
  | x :: xs, [], i, j, k => by simp [zipAdd3, get3, get2, get1]
  | x :: xs, y :: ys, 0, j, k => by simp [zipAdd3, get3, get2_zipAdd2]
  | x :: xs, y :: ys, i + 1, j, k => by simp only [zipAdd3, get3, List.getD_cons_succ]; exact get3_zipAdd3 xs ys i j k

private lemma get1_map_mul (c : ℤ) : ∀ (xs : List ℤ) (i : ℕ),
    get1 (xs.map (c * ·)) i = c * get1 xs i
  | [], i => by simp [get1]
  | x :: xs, 0 => by simp [get1]
  | x :: xs, i + 1 => by simp only [List.map_cons, get1, List.getD_cons_succ]; exact get1_map_mul c xs i

private lemma get2_map_mul (c : ℤ) : ∀ (m : List (List ℤ)) (j k : ℕ),
    get2 (m.map (·.map (c * ·))) j k = c * get2 m j k
  | [], _, _ => by simp [get2, get1]
  | _ :: _, 0, _ => by simp [get2, get1_map_mul]
  | _ :: xs, j + 1, k => by simp only [List.map_cons, get2, List.getD_cons_succ]; exact get2_map_mul c xs j k

private lemma get3_scale3 (c : ℤ) (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (scale3 c t) i j k = c * get3 t i j k := by
  unfold scale3 get3
  induction t generalizing i with
  | nil => simp [get2, get1]
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]; exact get2_map_mul c x j k
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private lemma get3_shiftVe (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (shiftVe t) i j k = if i = 0 then 0 else get3 t (i - 1) j k := by
  cases i <;> simp [shiftVe, get3, get2, get1]

private lemma get3_shiftKe (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (shiftKe t) i j k = if j = 0 then 0 else get3 t i (j - 1) k := by
  unfold shiftKe get3 get2
  induction t generalizing i with
  | nil => cases j <;> simp [get1]
  | cons x xs ih =>
    cases i with
    | zero => cases j <;> simp [get1]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private lemma get2_shiftKo : ∀ (m : List (List ℤ)) (j k : ℕ),
    get2 (m.map (fun r => 0 :: r)) j k = if k = 0 then 0 else get2 m j (k - 1)
  | [], _, k => by cases k <;> simp [get2, get1]
  | _ :: _, 0, k => by cases k <;> simp [get2, get1]
  | _ :: xs, j + 1, k => by simp only [List.map_cons, get2, List.getD_cons_succ]; exact get2_shiftKo xs j k

private lemma get3_shiftKo (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (shiftKo t) i j k = if k = 0 then 0 else get3 t i j (k - 1) := by
  unfold shiftKo get3
  induction t generalizing i with
  | nil => cases k <;> simp [get2, get1]
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]; exact get2_shiftKo x j k
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private structure DPState where
  w00 : List (List (List ℤ))
  w01 : List (List (List ℤ))
  w10 : List (List (List ℤ))
  w11 : List (List (List ℤ))
  deriving DecidableEq

private def dpStep (s : DPState) : DPState :=
  let tot := zipAdd3 (zipAdd3 s.w00 s.w01) (zipAdd3 s.w10 s.w11)
  let e0 := zipAdd3 (scale3 (-2) s.w00) (scale3 (-1) s.w01)
  let e1 := zipAdd3 (scale3 (-2) s.w10) (scale3 (-1) s.w11)
  { w00 := shiftVe tot
    w01 := shiftVe (shiftKe e0)
    w10 := tot
    w11 := shiftKo e1 }

private def dpInit : DPState :=
  { w00 := [[], [[1]]]
    w01 := []
    w10 := [[[1]]]
    w11 := [] }

private def dpRun : ℕ → DPState
  | 0 => dpInit
  | k + 1 => dpStep (dpRun k)

private def dpTotal : ℕ → List (List (List ℤ))
  | 0 => [[[1]]]
  | k + 1 =>
    let s := dpRun k
    zipAdd3 (zipAdd3 s.w00 s.w01) (zipAdd3 s.w10 s.w11)

private abbrev lastColor {k : ℕ} (sc : PathCfg (k + 1)) : Bool :=
  sc.1.2 ⟨k, Nat.lt_succ_self k⟩

private def lastEdge {k : ℕ} (sc : PathCfg (k + 1)) : Bool :=
  if h : 0 < k then decide (⟨k - 1, by omega⟩ ∈ sc.1.1) else false

private def exactBucket (k : ℕ) (lc le_ : Bool) (ve ke ko : ℕ) : ℤ :=
  ∑ sc : PathCfg (k + 1),
    if lastColor sc = lc ∧ lastEdge sc = le_ ∧ cfgVe sc = ve ∧ cfgKe sc = ke ∧ cfgKo sc = ko
    then cfgWeight sc else 0

private def exactTotal (L ve ke ko : ℕ) : ℤ :=
  ∑ sc : PathCfg L,
    if cfgVe sc = ve ∧ cfgKe sc = ke ∧ cfgKo sc = ko then cfgWeight sc else 0

private lemma exactTotal_succ (k ve ke ko : ℕ) :
    exactTotal (k + 1) ve ke ko =
      exactBucket k false false ve ke ko + exactBucket k false true ve ke ko +
      exactBucket k true false ve ke ko + exactBucket k true true ve ke ko := by
  unfold exactTotal exactBucket
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro sc _
  cases hlc : lastColor sc <;> cases hle : lastEdge sc <;> simp

private lemma dpRun_correct : ∀ (k ve ke ko : ℕ),
    get3 (dpRun k).w00 ve ke ko = exactBucket k false false ve ke ko ∧
    get3 (dpRun k).w01 ve ke ko = exactBucket k false true ve ke ko ∧
    get3 (dpRun k).w10 ve ke ko = exactBucket k true false ve ke ko ∧
    get3 (dpRun k).w11 ve ke ko = exactBucket k true true ve ke ko
  | 0, ve, ke, ko => by
    classical
    -- PathCfg 1 has exactly 2 elements: c 0 = false and c 0 = true, with S = ∅
    let sc0 : PathCfg 1 := ⟨(∅, fun _ => false), by simp⟩
    let sc1 : PathCfg 1 := ⟨(∅, fun _ => true), by simp⟩
    have huniv : (Finset.univ : Finset (PathCfg 1)) = {sc0, sc1} := by
      ext sc
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hS : sc.1.1 = ∅ := by ext e; exact Fin.elim0 e
      cases hc : sc.1.2 0
      · left; apply Subtype.ext; apply Prod.ext hS; ext i; fin_cases i; exact hc
      · right; apply Subtype.ext; apply Prod.ext hS; ext i; fin_cases i; exact hc
    have hne : sc0 ≠ sc1 := by
      intro h; have := congrFun (congrArg (fun x => x.1.2) h) 0; simp [sc0, sc1] at this
    have hve0 : cfgVe sc0 = 1 := by decide
    have hve1 : cfgVe sc1 = 0 := by decide
    have hke0 : cfgKe sc0 = 0 := by simp [cfgKe, cfgEdges, sc0]
    have hke1 : cfgKe sc1 = 0 := by simp [cfgKe, cfgEdges, sc1]
    have hko0 : cfgKo sc0 = 0 := by simp [cfgKo, cfgEdges, sc0]
    have hko1 : cfgKo sc1 = 0 := by simp [cfgKo, cfgEdges, sc1]
    have hw0 : cfgWeight sc0 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc0]
    have hw1 : cfgWeight sc1 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc1]
    have hlc0 : lastColor sc0 = false := rfl
    have hlc1 : lastColor sc1 = true := rfl
    have hle0 : lastEdge sc0 = false := rfl
    have hle1 : lastEdge sc1 = false := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp only [hlc0, hlc1, hle0, hle1, hve0, hve1, hke0, hke1, hko0, hko1, hw0, hw1,
        Bool.true_eq_false, false_and, ↓reduceIte, add_zero, true_and]
      rcases ve with _ | _ | ve <;> rcases ke with _ | ke <;> rcases ko with _ | ko <;>
        simp [dpRun, dpInit, get3, get2, get1]
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp [hlc0, hlc1, hle0, hle1, dpRun, dpInit, get3, get2, get1]
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp only [hlc0, hlc1, hle0, hle1, hve0, hve1, hke0, hke1, hko0, hko1, hw0, hw1,
        Bool.false_eq_true, false_and, ↓reduceIte, zero_add, true_and]
      rcases ve with _ | ve <;> rcases ke with _ | ke <;> rcases ko with _ | ko <;>
        simp [dpRun, dpInit, get3, get2, get1]
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp [hlc0, hlc1, hle0, hle1, dpRun, dpInit, get3, get2, get1]
  | k + 1, ve, ke, ko => by
    -- Biject PathCfg (k + 2) with {(sc, cNew, eNew) : PathCfg (k + 1) × Bool × Bool | eNew → cNew = lastColor sc}
    let prefixOf : PathCfg (k + 2) → PathCfg (k + 1) := fun sc =>
      ⟨(Finset.univ.filter (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1)) ∈ sc.1.1),
        fun i : Fin (k + 1) => sc.1.2 ⟨i.val, by omega⟩), by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact sc.2 ⟨e.val, by omega⟩ he⟩
    let extendCfg : PathCfg (k + 1) → Bool → Bool → Option (PathCfg (k + 2)) :=
      fun sc cNew eNew =>
        if hok : eNew = true → cNew = lastColor sc then
          some ⟨(sc.1.1.image (fun e => ⟨e.val, by omega⟩) ∪
                  (if eNew then {⟨k, Nat.lt_succ_self k⟩} else ∅),
                 fun i : Fin (k + 2) => if h : i.val < k + 1 then sc.1.2 ⟨i.val, h⟩ else cNew), by
            intro e he
            simp only [Finset.mem_union, Finset.mem_image] at he
            rcases he with ⟨e', he', rfl⟩ | he_last
            · simp only [show e'.val < k + 1 by omega, show e'.val + 1 < k + 1 by omega, ↓reduceDIte]
              exact sc.2 e' he'
            · split_ifs at he_last with heN
              · rw [Finset.mem_singleton] at he_last
                subst he_last
                simp only [Nat.lt_succ_self, ↓reduceDIte, lt_irrefl]
                have h := (hok heN).symm
                unfold lastColor at h
                exact h
              · simp at he_last⟩
        else none
    -- Key stats of `sc' = extendCfg sc cNew eNew`
    have hstep_stats : ∀ (sc : PathCfg (k + 1)) (cNew eNew : Bool) (sc' : PathCfg (k + 2)),
        extendCfg sc cNew eNew = some sc' →
        lastColor sc' = cNew ∧
        lastEdge sc' = eNew ∧
        cfgVe sc' = cfgVe sc + (if cNew = false then 1 else 0) ∧
        cfgKe sc' = cfgKe sc + (if eNew = true ∧ cNew = false then 1 else 0) ∧
        cfgKo sc' = cfgKo sc + (if eNew = true ∧ cNew = true then 1 else 0) ∧
        cfgWeight sc' = cfgWeight sc *
          (if eNew = false then 1 else if lastEdge sc = false then -2 else -1) := by
      intro sc cNew eNew sc' hext
      unfold extendCfg at hext
      by_cases hok : eNew = true → cNew = lastColor sc
      swap
      · rw [dif_neg hok] at hext; cases hext
      rw [dif_pos hok] at hext
      injection hext with hsc'
      have hlc' : lastColor sc' = cNew := by rw [← hsc']; simp [lastColor]
      have hle' : lastEdge sc' = eNew := by
        rw [← hsc']
        unfold lastEdge
        simp only [Nat.succ_pos, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
        cases eNew
        · simp; intro x _; have := x.isLt; omega
        · simp
      have hve' : cfgVe sc' = cfgVe sc + (if cNew = false then 1 else 0) := by
        rw [← hsc']
        unfold cfgVe
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
        · simp [Fin.last]
      have hdisj : Disjoint (sc.1.1.image (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))))
          (if eNew = true then {⟨k, Nat.lt_succ_self k⟩} else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1; obtain ⟨a, _, rfl⟩ := hx1
        split_ifs at hx2
        · rw [Finset.mem_singleton] at hx2; simp [Fin.ext_iff] at hx2; omega
        · simp at hx2
      have hcedges : ∀ b : Bool,
          cfgEdges sc' b =
          (cfgEdges sc b).image (fun e => ⟨e.val, by omega⟩) ∪
            (if eNew = true ∧ cNew = b then {⟨k, Nat.lt_succ_self k⟩} else ∅) := by
        intro b
        rw [← hsc']
        ext e
        simp only [cfgEdges, Finset.mem_filter, Finset.mem_union, Finset.mem_image, beq_iff_eq]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩ | hlast, hcb⟩
          · left
            simp only [show a.val < k + 1 by omega, ↓reduceDIte] at hcb
            exact ⟨a, ⟨ha, hcb⟩, rfl⟩
          · right
            split_ifs at hlast with heN
            · rw [Finset.mem_singleton] at hlast; subst hlast
              simp only [Nat.lt_succ_self, ↓reduceDIte] at hcb
              have hcb' : cNew = b := by rw [hok heN]; exact hcb
              simp [heN, hcb']
            · simp at hlast
        · rintro (⟨a, ⟨ha, hcb⟩, rfl⟩ | hlast)
          · exact ⟨Or.inl ⟨a, ha, rfl⟩, by simp [show a.val < k + 1 by omega, hcb]⟩
          · split_ifs at hlast with hcond
            · rw [Finset.mem_singleton] at hlast; subst hlast
              refine ⟨Or.inr (by simp [hcond.1]), ?_⟩
              dsimp only
              simp only [Nat.lt_succ_self, ↓reduceDIte]
              have hcb : lastColor sc = b := by rw [← hok hcond.1, hcond.2]
              exact hcb
            · simp at hlast
      have hke' : cfgKe sc' = cfgKe sc + (if eNew = true ∧ cNew = false then 1 else 0) := by
        unfold cfgKe
        rw [hcedges false, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
        · split_ifs <;> simp
        · exact hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
            (by split_ifs <;> simp_all)
      have hko' : cfgKo sc' = cfgKo sc + (if eNew = true ∧ cNew = true then 1 else 0) := by
        unfold cfgKo
        rw [hcedges true, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
        · split_ifs <;> simp
        · exact hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
            (by split_ifs <;> simp_all)
      have hruns_b : ∀ b : Bool,
          cfgRuns sc' b =
          cfgRuns sc b + (if eNew = true ∧ cNew = b ∧ lastEdge sc = false then 1 else 0) := by
        intro b
        unfold cfgRuns
        rw [hcedges b, ← hsc']
        dsimp only
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        · congr 1
          · rw [← Finset.card_image_of_injective
              (f := fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))) _
              (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
            apply congrArg Finset.card
            ext x
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, not_or]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hcond⟩
              refine ⟨a, ⟨ha, ?_⟩, rfl⟩
              rcases hcond with h0 | hnot
              · exact Or.inl h0
              · right; intro hlt hm
                exact (hnot (by omega)).1 ⟨⟨a.val - 1, hlt⟩, hm, rfl⟩
            · rintro ⟨a, ⟨ha, hcond⟩, rfl⟩
              refine ⟨⟨a, ha, rfl⟩, ?_⟩
              rcases hcond with h0 | hnot
              · exact Or.inl h0
              · right; intro hlt
                refine ⟨?_, ?_⟩
                · rintro ⟨a', ha', haeq⟩
                  have : a' = ⟨a.val - 1, by omega⟩ := Fin.ext (by simpa [Fin.ext_iff] using haeq)
                  exact hnot (by omega) (this ▸ ha')
                · split_ifs
                  · rw [Finset.mem_singleton]; intro heq; simp [Fin.ext_iff] at heq; omega
                  · simp
          · by_cases hcond : eNew = true ∧ cNew = b
            · simp only [hcond, and_self, ↓reduceIte, true_and, Finset.filter_singleton]
              have hle_iff : (k = 0 ∨ ∀ h : k - 1 < k + 2 - 1,
                  (⟨k - 1, h⟩ : Fin (k + 2 - 1)) ∉ sc.1.1.image (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))) ∪
                    {⟨k, Nat.lt_succ_self k⟩}) ↔ lastEdge sc = false := by
                unfold lastEdge
                by_cases hk0 : k = 0
                · subst hk0; simp
                · simp only [hk0, false_or, show 0 < k by omega, ↓reduceDIte, decide_eq_false_iff_not,
                    Finset.mem_union, Finset.mem_image, not_or]
                  constructor
                  · intro h hm
                    exact (h (by omega)).1 ⟨⟨k - 1, by omega⟩, hm, rfl⟩
                  · intro hnot _
                    refine ⟨?_, ?_⟩
                    · rintro ⟨a', ha', haeq⟩
                      have : a' = ⟨k - 1, by omega⟩ := Fin.ext (by simpa [Fin.ext_iff] using haeq)
                      exact hnot (this ▸ ha')
                    · rw [Finset.mem_singleton]; intro heq; simp [Fin.ext_iff] at heq; omega
              split_ifs with hp hl hl
              · simp
              · exact absurd (hle_iff.mp hp) hl
              · exact absurd (hle_iff.mpr hl) hp
              · simp
            · have hcond' : ¬ (eNew = true ∧ cNew = b ∧ lastEdge sc = false) := fun h => hcond ⟨h.1, h.2.1⟩
              simp [hcond, hcond']
        · exact (hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
            (by split_ifs <;> simp_all)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hw' : cfgWeight sc' = cfgWeight sc *
          (if eNew = false then 1 else if lastEdge sc = false then -2 else -1) := by
        have hcard_u : sc'.1.1.card = sc.1.1.card + (if eNew = true then 1 else 0) := by
          rw [← hsc']
          dsimp only
          rw [Finset.card_union_of_disjoint,
            Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
          · split_ifs <;> simp
          · exact hdisj
        unfold cfgWeight
        rw [hruns_b false, hruns_b true, hcard_u]
        cases eNew <;> cases cNew <;> cases hle : lastEdge sc <;> simp [pow_add] <;> ring
      exact ⟨hlc', hle', hve', hke', hko', hw'⟩
    -- Express each bucket at k+1 as a sum over PathCfg (k+1) using extendCfg!
    have hbucket_eq : ∀ (lc le_ : Bool),
        exactBucket (k + 1) lc le_ ve ke ko =
          ∑ sc : PathCfg (k + 1),
            match extendCfg sc lc le_ with
            | some sc' => if cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko then cfgWeight sc' else 0
            | none => 0 := by
      intro lc le_
      unfold exactBucket
      rw [← Finset.sum_filter]
      have hfilt_eq : ∑ sc : PathCfg (k + 1),
          (match extendCfg sc lc le_ with
          | some sc' => if cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko then cfgWeight sc' else 0
          | none => 0) =
          ∑ sc ∈ Finset.univ.filter (fun sc : PathCfg (k + 1) =>
            ∃ sc', extendCfg sc lc le_ = some sc' ∧ cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko),
            match extendCfg sc lc le_ with
            | some sc' => cfgWeight sc'
            | none => 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro sc _
        cases hext : extendCfg sc lc le_ with
        | none => simp
        | some sc' => by_cases h : cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko <;> simp [h]
      rw [hfilt_eq]
      symm
      apply Finset.sum_bij (fun sc hsc =>
        (extendCfg sc lc le_).get (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc
          obtain ⟨sc', hsc', _⟩ := hsc; simp [hsc']))
      · intro sc hsc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc ⊢
        obtain ⟨sc', hsc', hve', hke', hko'⟩ := hsc
        have hget : (extendCfg sc lc le_).get (by rw [hsc']; rfl) = sc' := by simp [hsc']
        rw [hget]
        have hs := hstep_stats sc lc le_ sc' hsc'
        exact ⟨hs.1, hs.2.1, hve', hke', hko'⟩
      · intro sc1 hsc1 sc2 hsc2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc1 hsc2
        obtain ⟨sc1', h1, _⟩ := hsc1
        obtain ⟨sc2', h2, _⟩ := hsc2
        have hsc_eq : sc1' = sc2' := by simpa [h1, h2] using heq
        subst hsc_eq
        -- prefixOf recovers sc from sc'
        have hpre : ∀ sc, extendCfg sc lc le_ = some sc1' → prefixOf sc1' = sc := by
          intro sc hext
          unfold extendCfg at hext
          by_cases hok : le_ = true → lc = lastColor sc
          · rw [dif_pos hok] at hext; injection hext with hsc'; subst hsc'
            apply Subtype.ext; apply Prod.ext
            · ext e
              simp only [prefixOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image]
              constructor
              · rintro (⟨a, ha, haeq⟩ | hlast)
                · have : a = e := Fin.ext (by simpa [Fin.ext_iff] using haeq); rwa [← this]
                · split_ifs at hlast
                  · rw [Finset.mem_singleton] at hlast; simp [Fin.ext_iff] at hlast; omega
                  · simp at hlast
              · intro he; exact Or.inl ⟨e, he, rfl⟩
            · ext i; simp [prefixOf, i.isLt]
          · rw [dif_neg hok] at hext; cases hext
        rw [← hpre sc1 h1, hpre sc2 h2]
      · intro sc' hsc'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc'
        obtain ⟨hlc', hle', hve', hke', hko'⟩ := hsc'
        let sc := prefixOf sc'
        have hok : le_ = true → lc = lastColor sc := by
          intro hleT
          rw [← hle'] at hleT
          unfold lastEdge at hleT
          simp only [Nat.succ_pos, ↓reduceDIte, decide_eq_true_eq] at hleT
          have := sc'.2 ⟨k, Nat.lt_succ_self k⟩ hleT
          rw [← hlc']; exact this.symm
        have hext : extendCfg sc lc le_ = some sc' := by
          unfold extendCfg
          rw [dif_pos hok]
          congr 1; apply Subtype.ext; apply Prod.ext
          · ext e
            simp only [Finset.mem_union, Finset.mem_image, sc, prefixOf, Finset.mem_filter,
              Finset.mem_univ, true_and]
            by_cases hek : e.val < k
            · constructor
              · rintro (⟨a, ha, haeq⟩ | hlast)
                · rw [← haeq]; exact ha
                · split_ifs at hlast
                  · rw [Finset.mem_singleton] at hlast; simp [Fin.ext_iff] at hlast; omega
                  · simp at hlast
              · intro he
                exact Or.inl ⟨⟨e.val, hek⟩, he, Fin.ext rfl⟩
            · have he_eq : e = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := e.isLt; omega)
              subst he_eq
              constructor
              · rintro (⟨a, _, ha⟩ | hlast)
                · simp [Fin.ext_iff] at ha; omega
                · split_ifs at hlast with hleT
                  · rw [← hle'] at hleT
                    unfold lastEdge at hleT
                    simpa [Nat.succ_pos] using hleT
                  · simp at hlast
              · intro hm
                right
                have hleT : le_ = true := by
                  rw [← hle']; unfold lastEdge; simpa [Nat.succ_pos] using hm
                simp [hleT]
          · ext i
            by_cases hi : i.val < k + 1
            · dsimp only [prefixOf]; rw [dif_pos hi]
            · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
              subst hi_eq; simp [← hlc', lastColor]
        refine ⟨sc, ?_, by simp [hext]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨sc', hext, hve', hke', hko'⟩
      · intro sc hsc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc
        obtain ⟨sc', hsc', _⟩ := hsc
        simp [hsc']
    -- Now verify all 4 components of dpStep!
    have ih := dpRun_correct k
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- w00
      simp only [dpRun, dpStep, get3_shiftVe, get3_zipAdd3]
      rw [hbucket_eq false false]
      by_cases hve0 : ve = 0
      · subst hve0
        simp only [↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro sc _
        have hok : false = true → false = lastColor sc := by simp
        obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc false false = some sc' :=
          ⟨_, by unfold extendCfg; rw [dif_pos hok]⟩
        rw [hsc']
        have hs := hstep_stats sc false false sc' hsc'
        simp [hs.2.2.1]
      · simp only [hve0, ↓reduceIte]
        rw [(ih (ve - 1) ke ko).1, (ih (ve - 1) ke ko).2.1, (ih (ve - 1) ke ko).2.2.1,
          (ih (ve - 1) ke ko).2.2.2, ← add_assoc, ← exactTotal_succ]
        unfold exactTotal
        apply Finset.sum_congr rfl; intro sc _
        have hok : false = true → false = lastColor sc := by simp
        obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc false false = some sc' :=
          ⟨_, by unfold extendCfg; rw [dif_pos hok]⟩
        rw [hsc']
        have hs := hstep_stats sc false false sc' hsc'
        simp only [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ↓reduceIte,
          Bool.false_eq_true, false_and, add_zero, mul_one]
        have hiff : cfgVe sc + 1 = ve ↔ cfgVe sc = ve - 1 := by omega
        simp [hiff]
    · -- w01
      simp only [dpRun, dpStep, get3_shiftVe, get3_shiftKe, get3_zipAdd3, get3_scale3]
      rw [hbucket_eq false true]
      by_cases hve0 : ve = 0
      · subst hve0; simp only [↓reduceIte]; symm; apply Finset.sum_eq_zero; intro sc _
        cases hsc' : extendCfg sc false true with
        | none => rfl
        | some sc' =>
          have hs := hstep_stats sc false true sc' hsc'
          simp [hs.2.2.1]
      · simp only [hve0, ↓reduceIte]
        by_cases hke0 : ke = 0
        · subst hke0; simp only [↓reduceIte]; symm; apply Finset.sum_eq_zero; intro sc _
          cases hsc' : extendCfg sc false true with
          | none => rfl
          | some sc' =>
            have hs := hstep_stats sc false true sc' hsc'
            simp [hs.2.2.2.1]
        · simp only [hke0, ↓reduceIte]
          rw [(ih (ve - 1) (ke - 1) ko).1, (ih (ve - 1) (ke - 1) ko).2.1]
          unfold exactBucket
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro sc _
          by_cases hlc : lastColor sc = false
          · obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc false true = some sc' :=
              ⟨_, by unfold extendCfg; rw [dif_pos (fun _ => hlc.symm)]⟩
            rw [hsc']
            have hs := hstep_stats sc false true sc' hsc'
            simp only [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ↓reduceIte,
              Bool.true_eq_false, and_false, add_zero, hlc, true_and]
            have h1 : cfgVe sc + 1 = ve ↔ cfgVe sc = ve - 1 := by omega
            have h2 : cfgKe sc + 1 = ke ↔ cfgKe sc = ke - 1 := by omega
            simp only [h1, h2]
            cases hle : lastEdge sc <;>
              by_cases h1' : cfgVe sc = ve - 1 <;> by_cases h2' : cfgKe sc = ke - 1 <;> by_cases h3' : cfgKo sc = ko <;>
              simp [h1', h2', h3', hle] <;> ring
          · have hnone : extendCfg sc false true = none := by
              unfold extendCfg; rw [dif_neg (fun h => hlc (h rfl).symm)]
            rw [hnone]
            simp [hlc]
    · -- w10
      simp only [dpRun, dpStep, get3_zipAdd3]
      rw [hbucket_eq true false]
      rw [(ih ve ke ko).1, (ih ve ke ko).2.1, (ih ve ke ko).2.2.1,
        (ih ve ke ko).2.2.2, ← add_assoc, ← exactTotal_succ]
      unfold exactTotal
      apply Finset.sum_congr rfl; intro sc _
      have hok : false = true → true = lastColor sc := by simp
      obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc true false = some sc' :=
        ⟨_, by unfold extendCfg; rw [dif_pos hok]⟩
      rw [hsc']
      have hs := hstep_stats sc true false sc' hsc'
      simp [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
    · -- w11
      simp only [dpRun, dpStep, get3_shiftKo, get3_zipAdd3, get3_scale3]
      rw [hbucket_eq true true]
      by_cases hko0 : ko = 0
      · subst hko0; simp only [↓reduceIte]; symm; apply Finset.sum_eq_zero; intro sc _
        cases hsc' : extendCfg sc true true with
        | none => rfl
        | some sc' =>
          have hs := hstep_stats sc true true sc' hsc'
          simp [hs.2.2.2.2.1]
      · simp only [hko0, ↓reduceIte]
        rw [(ih ve ke (ko - 1)).2.2.1, (ih ve ke (ko - 1)).2.2.2]
        unfold exactBucket
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro sc _
        by_cases hlc : lastColor sc = true
        · obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc true true = some sc' :=
            ⟨_, by unfold extendCfg; rw [dif_pos (fun _ => hlc.symm)]⟩
          rw [hsc']
          have hs := hstep_stats sc true true sc' hsc'
          simp only [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ↓reduceIte,
            Bool.true_eq_false, and_false, add_zero, hlc, true_and]
          have h3 : cfgKo sc + 1 = ko ↔ cfgKo sc = ko - 1 := by omega
          simp only [h3]
          cases hle : lastEdge sc <;>
            by_cases h1' : cfgVe sc = ve <;> by_cases h2' : cfgKe sc = ke <;> by_cases h3' : cfgKo sc = ko - 1 <;>
            simp [h1', h2', h3', hle] <;> ring
        · have hnone : extendCfg sc true true = none := by
            unfold extendCfg; rw [dif_neg (fun h => hlc (h rfl).symm)]
          rw [hnone]
          simp [hlc]

private lemma dpTotal_correct (L ve ke ko : ℕ) :
    get3 (dpTotal L) ve ke ko = exactTotal L ve ke ko := by
  cases L with
  | zero =>
    let sc0 : PathCfg 0 := ⟨(∅, Fin.elim0), by simp⟩
    have huniv : (Finset.univ : Finset (PathCfg 0)) = {sc0} := by
      ext sc; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext; apply Prod.ext
      · ext e; exact Fin.elim0 e
      · ext i; exact Fin.elim0 i
    unfold exactTotal; rw [huniv, Finset.sum_singleton]
    have hve : cfgVe sc0 = 0 := by simp [cfgVe, sc0]
    have hke : cfgKe sc0 = 0 := by simp [cfgKe, cfgEdges, sc0]
    have hko : cfgKo sc0 = 0 := by simp [cfgKo, cfgEdges, sc0]
    have hw : cfgWeight sc0 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc0]
    rw [hve, hke, hko, hw]
    rcases ve with _ | ve <;> rcases ke with _ | ke <;> rcases ko with _ | ko <;>
      simp [dpTotal, get3, get2, get1]
  | succ k =>
    unfold dpTotal
    simp only [get3_zipAdd3]
    have h := dpRun_correct k ve ke ko
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2, exactTotal_succ]
    ring

/-! ### Part 4: Fast 2D convolution and verification of all 9 recurrences -/

private def sum1 (le lo ke ko : ℕ) : List ℤ → ℤ
  | [] => 0
  | w :: ws => w * ((le - ke).factorial : ℤ) * ((lo - ko).factorial : ℤ) + sum1 le lo ke (ko + 1) ws

private def sum2 (le lo ke : ℕ) : List (List ℤ) → ℤ
  | [] => 0
  | row :: rows => sum1 le lo ke 0 row + sum2 le lo (ke + 1) rows

private def mulRow (rowA rowB : List ℤ) : List ℤ :=
  rowA.foldr (fun x acc => zipAdd (rowB.map (x * ·)) (0 :: acc)) []

private def mul2 (a b : List (List ℤ)) : List (List ℤ) :=
  a.foldr (fun rowA acc => zipAdd2 (b.map (mulRow rowA)) ([] :: acc)) []

private def computeA (n : ℕ) : ℤ :=
  let le := Le n
  let lo := Lo n
  let te := dpTotal le
  let to_ := dpTotal lo
  let conv := (List.range (le + 1)).foldl (fun acc v1 =>
    zipAdd2 acc (mul2 (te.getD v1 []) (to_.getD (le - v1) []))) []
  sum2 le lo 0 conv

private lemma sum1_zipAdd (le lo ke : ℕ) : ∀ (ko : ℕ) (xs ys : List ℤ),
    sum1 le lo ke ko (zipAdd xs ys) = sum1 le lo ke ko xs + sum1 le lo ke ko ys
  | _, [], ys => by simp [zipAdd, sum1]
  | _, x :: xs, [] => by simp [zipAdd, sum1]
  | ko, x :: xs, y :: ys => by
    simp only [zipAdd, sum1, sum1_zipAdd le lo ke (ko + 1) xs ys]; ring

private lemma sum2_zipAdd2 (le lo : ℕ) : ∀ (ke : ℕ) (xs ys : List (List ℤ)),
    sum2 le lo ke (zipAdd2 xs ys) = sum2 le lo ke xs + sum2 le lo ke ys
  | _, [], ys => by simp [zipAdd2, sum2]
  | _, x :: xs, [] => by simp [zipAdd2, sum2]
  | ke, x :: xs, y :: ys => by
    simp only [zipAdd2, sum2, sum1_zipAdd, sum2_zipAdd2 le lo (ke + 1) xs ys]; ring

private lemma sum1_map_mul (le lo ke : ℕ) (c : ℤ) : ∀ (ko : ℕ) (xs : List ℤ),
    sum1 le lo ke ko (xs.map (c * ·)) = c * sum1 le lo ke ko xs
  | _, [] => by simp [sum1]
  | ko, x :: xs => by
    simp only [List.map_cons, sum1, sum1_map_mul le lo ke c (ko + 1) xs]; ring

private lemma sum1_eq_finset (le lo ke : ℕ) : ∀ (ko N : ℕ) (xs : List ℤ),
    xs.length ≤ N →
    sum1 le lo ke ko xs = ∑ j ∈ Finset.range N, get1 xs j * ((le - ke).factorial : ℤ) * ((lo - (ko + j)).factorial : ℤ)
  | ko, N, [], _ => by simp [sum1, get1]
  | ko, 0, x :: xs, hlen => by simp at hlen
  | ko, N + 1, x :: xs, hlen => by
    rw [Finset.sum_range_succ', sum1, sum1_eq_finset le lo ke (ko + 1) N xs (by simpa using hlen)]
    simp only [get1, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [show ko + (j + 1) = ko + 1 + j by omega]

private lemma sum1_mulRow (le lo ke : ℕ) : ∀ (ko : ℕ) (rowA rowB : List ℤ),
    sum1 le lo ke ko (mulRow rowA rowB) =
      ∑ j ∈ Finset.range rowA.length, get1 rowA j * sum1 le lo ke (ko + j) rowB
  | ko, [], rowB => by simp [mulRow, sum1]
  | ko, x :: xs, rowB => by
    unfold mulRow
    simp only [List.foldr_cons, sum1_zipAdd, sum1_map_mul, sum1, zero_mul, zero_add,
      List.length_cons, Finset.sum_range_succ']
    change x * sum1 le lo ke ko rowB + sum1 le lo ke (ko + 1) (mulRow xs rowB) = _
    rw [sum1_mulRow le lo ke (ko + 1) xs rowB]
    simp only [get1, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [show ko + (j + 1) = ko + 1 + j by omega]

private lemma sum2_map_mulRow (le lo : ℕ) (rowA : List ℤ) : ∀ (ke : ℕ) (b : List (List ℤ)),
    sum2 le lo ke (b.map (mulRow rowA)) =
      ∑ ko1 ∈ Finset.range rowA.length, get1 rowA ko1 *
        ∑ ke2 ∈ Finset.range b.length,
          sum1 le lo (ke + ke2) ko1 (b.getD ke2 [])
  | ke, [] => by simp [sum2]
  | ke, rowB :: bs => by
    simp only [List.map_cons, sum2, sum1_mulRow, sum2_map_mulRow le lo rowA (ke + 1) bs,
      List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_zero, Nat.zero_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ko1 _
    rw [mul_add, add_comm (get1 rowA ko1 * sum1 le lo ke ko1 rowB)]
    congr 1
    congr 1
    apply Finset.sum_congr rfl; intro ke2 _
    rw [show ke + (ke2 + 1) = ke + 1 + ke2 by omega]

private lemma sum2_mul2 (le lo : ℕ) : ∀ (ke : ℕ) (a b : List (List ℤ)),
    sum2 le lo ke (mul2 a b) =
      ∑ ke1 ∈ Finset.range a.length, ∑ ko1 ∈ Finset.range (a.getD ke1 []).length,
        get2 a ke1 ko1 *
          ∑ ke2 ∈ Finset.range b.length, ∑ ko2 ∈ Finset.range (b.getD ke2 []).length,
            get2 b ke2 ko2 * ((le - (ke + ke1 + ke2)).factorial : ℤ) * ((lo - (ko1 + ko2)).factorial : ℤ)
  | ke, [], b => by simp [mul2, sum2]
  | ke, rowA :: as, b => by
    unfold mul2
    simp only [List.foldr_cons, sum2_zipAdd2, sum2_map_mulRow, sum2, sum1, zero_add,
      List.length_cons, Finset.sum_range_succ']
    change _ + sum2 le lo (ke + 1) (mul2 as b) = _
    rw [sum2_mul2 le lo (ke + 1) as b]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro ke1 _
      simp only [List.getD_cons_succ, get2]
      apply Finset.sum_congr rfl; intro ko1 _
      congr 1; apply Finset.sum_congr rfl; intro ke2 _
      apply Finset.sum_congr rfl; intro ko2 _
      rw [show ke + (ke1 + 1) + ke2 = ke + 1 + ke1 + ke2 by omega]
    · simp only [List.getD_cons_zero, get2, Nat.add_zero]
      apply Finset.sum_congr rfl; intro ko1 _
      congr 1; apply Finset.sum_congr rfl; intro ke2 _
      rw [sum1_eq_finset le lo (ke + ke2) ko1 (b.getD ke2 []).length (b.getD ke2 []) le_rfl]

private lemma dpTotal_get3_eq_zero_of_gt (L ve ke ko : ℕ)
    (h : L < ve ∨ L < ke ∨ L < ko) : get3 (dpTotal L) ve ke ko = 0 := by
  rw [dpTotal_correct]
  unfold exactTotal
  apply Finset.sum_eq_zero; intro sc _
  split_ifs with hm
  · exfalso
    obtain ⟨hve, hke, hko⟩ := hm
    have h1 : cfgVe sc ≤ L := by
      unfold cfgVe
      calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
        _ = L := by simp
    have h2 : cfgKe sc ≤ L := by
      unfold cfgKe cfgEdges
      calc _ ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
        _ = L - 1 := by simp
        _ ≤ L := by omega
    have h3 : cfgKo sc ≤ L := by
      unfold cfgKo cfgEdges
      calc _ ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
        _ = L - 1 := by simp
        _ ≤ L := by omega
    omega
  · rfl

private lemma sum_get2_ext (a : List (List ℤ)) (N M : ℕ)
    (hzero : ∀ i j, (N ≤ i ∨ M ≤ j) → get2 a i j = 0)
    (f : ℕ → ℕ → ℤ) :
    ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range (a.getD i []).length, get2 a i j * f i j =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, get2 a i j * f i j := by
  let P := max a.length N
  have h1 : ∀ i, ∑ j ∈ Finset.range (a.getD i []).length, get2 a i j * f i j =
      ∑ j ∈ Finset.range M, get2 a i j * f i j := by
    intro i
    let Q := max (a.getD i []).length M
    have hL : ∑ j ∈ Finset.range (a.getD i []).length, get2 a i j * f i j =
        ∑ j ∈ Finset.range Q, get2 a i j * f i j := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro j _ hnot
      rw [Finset.mem_range] at hnot
      have h0 : get2 a i j = 0 := by
        unfold get2 get1
        rw [List.getD_eq_default _ _ (by omega)]
      simp [h0]
    have hR : ∑ j ∈ Finset.range M, get2 a i j * f i j =
        ∑ j ∈ Finset.range Q, get2 a i j * f i j := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro j _ hnot
      rw [Finset.mem_range] at hnot
      simp [hzero i j (Or.inr (by omega))]
    rw [hL, hR]
  simp_rw [h1]
  have hL : ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range M, get2 a i j * f i j =
      ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range M, get2 a i j * f i j := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro i _ hnot
    rw [Finset.mem_range] at hnot
    apply Finset.sum_eq_zero; intro j _
    have h0 : get2 a i j = 0 := by
      unfold get2 get1
      rw [List.getD_eq_default a _ (by omega)]
      simp
    simp [h0]
  have hR : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, get2 a i j * f i j =
      ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range M, get2 a i j * f i j := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro i _ hnot
    rw [Finset.mem_range] at hnot
    apply Finset.sum_eq_zero; intro j _
    simp [hzero i j (Or.inl (by omega))]
  rw [hL, hR]

private lemma sum2_foldl_zipAdd2 (le lo : ℕ) (g : ℕ → List (List ℤ)) :
    ∀ (l : List ℕ) (acc : List (List ℤ)),
      sum2 le lo 0 (l.foldl (fun a x => zipAdd2 a (g x)) acc) =
        sum2 le lo 0 acc + (l.map (fun x => sum2 le lo 0 (g x))).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons,
      sum2_foldl_zipAdd2 le lo g xs, sum2_zipAdd2]
    ring

private lemma a_eq_computeA (n : ℕ) : (a n : ℤ) = computeA n := by
  rw [a_eq_path_sum]
  unfold computeA
  rw [sum2_foldl_zipAdd2, sum2, zero_add]
  have hlist_sum : ((List.range (Le n + 1)).map (fun v1 =>
      sum2 (Le n) (Lo n) 0 (mul2 ((dpTotal (Le n)).getD v1 []) ((dpTotal (Lo n)).getD (Le n - v1) [])))).sum =
      ∑ v1 ∈ Finset.range (Le n + 1),
        sum2 (Le n) (Lo n) 0 (mul2 ((dpTotal (Le n)).getD v1 []) ((dpTotal (Lo n)).getD (Le n - v1) [])) := by
    rw [← List.sum_toFinset _ List.nodup_range]
    simp [List.toFinset_range]
  rw [hlist_sum]
  have hterm : ∀ v1 ∈ Finset.range (Le n + 1),
      sum2 (Le n) (Lo n) 0 (mul2 ((dpTotal (Le n)).getD v1 []) ((dpTotal (Lo n)).getD (Le n - v1) [])) =
        ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
          ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
            exactTotal (Le n) v1 ke1 ko1 * exactTotal (Lo n) (Le n - v1) ke2 ko2 *
              ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) := by
    intro v1 _
    rw [sum2_mul2]
    have hinner : ∀ ke1 ko1,
        ∑ ke2 ∈ Finset.range ((dpTotal (Lo n)).getD (Le n - v1) []).length,
          ∑ ko2 ∈ Finset.range (((dpTotal (Lo n)).getD (Le n - v1) []).getD ke2 []).length,
            get2 ((dpTotal (Lo n)).getD (Le n - v1) []) ke2 ko2 *
              ((Le n - (0 + ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) =
        ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
          exactTotal (Lo n) (Le n - v1) ke2 ko2 *
            ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) := by
      intro ke1 ko1
      have h := sum_get2_ext ((dpTotal (Lo n)).getD (Le n - v1) []) (Lo n + 1) (Lo n + 1)
        (fun i j hij => by
          change get3 (dpTotal (Lo n)) (Le n - v1) i j = 0
          exact dpTotal_get3_eq_zero_of_gt (Lo n) (Le n - v1) i j (by omega))
        (fun ke2 ko2 => ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ))
      simp only [Nat.zero_add, ← mul_assoc] at h ⊢
      rw [h]
      apply Finset.sum_congr rfl; intro ke2 _
      apply Finset.sum_congr rfl; intro ko2 _
      change get3 (dpTotal (Lo n)) (Le n - v1) ke2 ko2 * _ * _ = _
      rw [dpTotal_correct]
    simp_rw [hinner]
    have houter := sum_get2_ext ((dpTotal (Le n)).getD v1 []) (Le n + 1) (Le n + 1)
      (fun i j hij => by
        change get3 (dpTotal (Le n)) v1 i j = 0
        exact dpTotal_get3_eq_zero_of_gt (Le n) v1 i j (by omega))
      (fun ke1 ko1 => ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
        exactTotal (Lo n) (Le n - v1) ke2 ko2 *
          ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ))
    rw [houter]
    apply Finset.sum_congr rfl; intro ke1 _
    apply Finset.sum_congr rfl; intro ko1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ke2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ko2 _
    change get3 (dpTotal (Le n)) v1 ke1 ko1 * _ = _
    rw [dpTotal_correct]
    ring
  rw [Finset.sum_congr rfl hterm]
  -- Expand exactTotal and swap sums back to ∑ sce, ∑ sco
  have hfib : ∀ (sce : PathCfg (Le n)) (sco : PathCfg (Lo n)),
      (if cfgVe sce + cfgVe sco = Le n then
        cfgWeight sce * cfgWeight sco *
          ((Le n - (cfgKe sce + cfgKe sco)).factorial : ℤ) *
          ((Lo n - (cfgKo sce + cfgKo sco)).factorial : ℤ)
      else 0) =
      ∑ v1 ∈ Finset.range (Le n + 1),
        ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
          ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
            (if cfgVe sce = v1 ∧ cfgKe sce = ke1 ∧ cfgKo sce = ko1 then cfgWeight sce else 0) *
            (if cfgVe sco = Le n - v1 ∧ cfgKe sco = ke2 ∧ cfgKo sco = ko2 then cfgWeight sco else 0) *
            ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) := by
    intro sce sco
    have hve1_lt : cfgVe sce < Le n + 1 := by
      unfold cfgVe; have := Finset.card_filter_le (Finset.univ : Finset (Fin (Le n))) (fun i => !sce.1.2 i)
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    have hke1_lt : cfgKe sce < Le n + 1 := by
      unfold cfgKe cfgEdges; have := Finset.card_le_univ (sce.1.1.filter (fun e => sce.1.2 ⟨e.val, by omega⟩ == false))
      simp only [Fintype.card_fin] at this; omega
    have hko1_lt : cfgKo sce < Le n + 1 := by
      unfold cfgKo cfgEdges; have := Finset.card_le_univ (sce.1.1.filter (fun e => sce.1.2 ⟨e.val, by omega⟩ == true))
      simp only [Fintype.card_fin] at this; omega
    have hke2_lt : cfgKe sco < Lo n + 1 := by
      unfold cfgKe cfgEdges; have := Finset.card_le_univ (sco.1.1.filter (fun e => sco.1.2 ⟨e.val, by omega⟩ == false))
      simp only [Fintype.card_fin] at this; omega
    have hko2_lt : cfgKo sco < Lo n + 1 := by
      unfold cfgKo cfgEdges; have := Finset.card_le_univ (sco.1.1.filter (fun e => sco.1.2 ⟨e.val, by omega⟩ == true))
      simp only [Fintype.card_fin] at this; omega
    rw [Finset.sum_eq_single (cfgVe sce), Finset.sum_eq_single (cfgKe sce),
      Finset.sum_eq_single (cfgKo sce), Finset.sum_eq_single (cfgKe sco),
      Finset.sum_eq_single (cfgKo sco)]
    · simp only [eq_self_iff_true, true_and, and_true, ↓reduceIte]
      have hiff : cfgVe sco = Le n - cfgVe sce ↔ cfgVe sce + cfgVe sco = Le n := by omega
      by_cases hv : cfgVe sce + cfgVe sco = Le n
      · rw [if_pos hv, if_pos (hiff.mpr hv)]
      · rw [if_neg hv, if_neg (mt hiff.mp hv)]; ring
    · intro ko2 _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hko2_lt) hnot
    · intro ke2 _ hne; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hke2_lt) hnot
    · intro ko1 _ hne; apply Finset.sum_eq_zero; intro ke2 _; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hko1_lt) hnot
    · intro ke1 _ hne; apply Finset.sum_eq_zero; intro ko1 _; apply Finset.sum_eq_zero; intro ke2 _; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hke1_lt) hnot
    · intro v1 _ hne; apply Finset.sum_eq_zero; intro ke1 _; apply Finset.sum_eq_zero; intro ko1 _; apply Finset.sum_eq_zero; intro ke2 _; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hve1_lt) hnot
  simp_rw [hfib]
  -- Swap the 5 outer sums past ∑ sce, ∑ sco
  trans ∑ v1 ∈ Finset.range (Le n + 1),
    ∑ sce : PathCfg (Le n), ∑ sco : PathCfg (Lo n),
      ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
        ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
          (if cfgVe sce = v1 ∧ cfgKe sce = ke1 ∧ cfgKo sce = ko1 then cfgWeight sce else 0) *
          (if cfgVe sco = Le n - v1 ∧ cfgKe sco = ke2 ∧ cfgKo sco = ko2 then cfgWeight sco else 0) *
          ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ)
  · trans ∑ sce : PathCfg (Le n), ∑ v1 ∈ Finset.range (Le n + 1), ∑ sco : PathCfg (Lo n),
        ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
          ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
            (if cfgVe sce = v1 ∧ cfgKe sce = ke1 ∧ cfgKo sce = ko1 then cfgWeight sce else 0) *
            (if cfgVe sco = Le n - v1 ∧ cfgKe sco = ke2 ∧ cfgKo sco = ko2 then cfgWeight sco else 0) *
            ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ)
    · apply Finset.sum_congr rfl; intro sce _; exact Finset.sum_comm
    · exact Finset.sum_comm
  apply Finset.sum_congr rfl; intro v1 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ke1 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ko1 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ke2 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ko2 _
  unfold exactTotal
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro sce _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

private def aTable : List ℤ := (List.range 34).map computeA

private lemma aTable_getD {m : ℕ} (hm : m < 34) : aTable.getD m 0 = (a m : ℤ) := by
  unfold aTable
  rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_map, List.getElem_range]
  exact (a_eq_computeA m).symm

private def recSum (n : ℕ) : ℤ :=
  ((List.range 25).map (fun j => coefficient j n * aTable.getD (n + j) 0)).sum

private lemma recSum_eq (n : ℕ) (hn : n ≤ 9) :
    recSum n = ∑ j ∈ Finset.range 25, coefficient j n * (a (n + j) : ℤ) := by
  unfold recSum
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  apply Finset.sum_congr rfl; intro j hj
  rw [Finset.mem_range] at hj
  rw [aTable_getD (by omega)]

private def dpRunVal_4 : DPState :=
  { w00 := [[],[[1,-6,8,-2]],[[4,-12,4]],[[6,-6],[-6,8]],[[4],[-12],[4]],[[1],[-6],[8],[-2]]], w01 := [[],[[]],[[],[-2,8,-4]],[[],[-6,8],[2,-4]],[[],[-6],[12],[-2]],[[],[-2],[10],[-10],[2]]], w10 := [[[1,-6,8,-2]],[[4,-12,4]],[[6,-6],[-6,8]],[[4],[-12],[4]],[[1],[-6],[8],[-2]]], w11 := [[[0,-2,10,-10,2]],[[0,-6,12,-2]],[[0,-6,2],[0,8,-4]],[[0,-2],[0,8],[0,-4]]] }

private lemma dpRun_4_eq : dpRun 4 = dpRunVal_4 := by decide

private def dpRunVal_7 : DPState :=
  { w00 := [[],[[1,-12,50,-88,66,-20,2]],[[7,-60,160,-152,48,-4]],[[21,-120,180,-72,6],[-12,80,-144,72,-8]],[[35,-120,80,-8],[-60,240,-192,24],[10,-48,48,-8]],[[35,-60,10],[-120,240,-48],[80,-192,48],[-8,24,-8]],[[21,-12],[-120,80],[180,-144],[-72,72],[6,-8]],[[7],[-60],[160],[-152],[48],[-4]],[[1],[-12],[50],[-88],[66],[-20],[2]]], w01 := [[],[[]],[[],[-2,20,-64,76,-32,4]],[[],[-12,80,-144,72,-8],[2,-16,36,-24,4]],[[],[-30,120,-96,12],[30,-144,144,-24],[-2,12,-16,4]],[[],[-40,80,-16],[100,-240,60],[-40,120,-40],[2,-8,4]],[[],[-30,20],[140,-112],[-156,156],[42,-56],[-2,4]],[[],[-12],[90],[-200],[150],[-36],[2]],[[],[-2],[22],[-82],[126],[-82],[22],[-2]]], w10 := [[[1,-12,50,-88,66,-20,2]],[[7,-60,160,-152,48,-4]],[[21,-120,180,-72,6],[-12,80,-144,72,-8]],[[35,-120,80,-8],[-60,240,-192,24],[10,-48,48,-8]],[[35,-60,10],[-120,240,-48],[80,-192,48],[-8,24,-8]],[[21,-12],[-120,80],[180,-144],[-72,72],[6,-8]],[[7],[-60],[160],[-152],[48],[-4]],[[1],[-12],[50],[-88],[66],[-20],[2]]], w11 := [[[0,-2,22,-82,126,-82,22,-2]],[[0,-12,90,-200,150,-36,2]],[[0,-30,140,-156,42,-2],[0,20,-112,156,-56,4]],[[0,-40,100,-40,2],[0,80,-240,120,-8],[0,-16,60,-40,4]],[[0,-30,30,-2],[0,120,-144,12],[0,-96,144,-16],[0,12,-24,4]],[[0,-12,2],[0,80,-16],[0,-144,36],[0,72,-24],[0,-8,4]],[[0,-2],[0,20],[0,-64],[0,76],[0,-32],[0,4]]] }

private lemma dpRun_7_eq : dpRun 7 = dpRunVal_7 := by
  change dpStep (dpStep (dpStep (dpRun 4))) = _
  rw [dpRun_4_eq]; decide

private def dpRunVal_10 : DPState :=
  { w00 := [[],[[1,-18,128,-462,912,-1002,608,-198,32,-2]],[[10,-144,784,-2044,2700,-1800,584,-84,4]],[[45,-504,2016,-3570,2880,-1020,144,-6],[-18,224,-1008,2040,-1920,816,-144,8]],[[120,-1008,2800,-3080,1320,-200,8],[-144,1344,-4200,5280,-2640,480,-24],[16,-168,600,-880,528,-120,8]],[[210,-1260,2240,-1330,240,-10],[-504,3360,-6720,4560,-960,48],[224,-1680,3840,-3040,768,-48],[-14,120,-320,304,-96,8]],[[252,-1008,1008,-252,12],[-1008,4480,-5040,1440,-80],[1008,-5040,6480,-2160,144],[-252,1440,-2160,864,-72],[12,-80,144,-72,8]],[[210,-504,224,-14],[-1260,3360,-1680,120],[2240,-6720,3840,-320],[-1330,4560,-3040,304],[240,-960,768,-96],[-10,48,-48,8]],[[120,-144,16],[-1008,1344,-168],[2800,-4200,600],[-3080,5280,-880],[1320,-2640,528],[-200,480,-120],[8,-24,8]],[[45,-18],[-504,224],[2016,-1008],[-3570,2040],[2880,-1920],[-1020,816],[144,-144],[-6,8]],[[10],[-144],[784],[-2044],[2700],[-1800],[584],[-84],[4]],[[1],[-18],[128],[-462],[912],[-1002],[608],[-198],[32],[-2]]], w01 := [[],[[]],[[],[-2,32,-196,584,-900,720,-292,56,-4]],[[],[-18,224,-1008,2040,-1920,816,-144,8],[2,-28,144,-340,384,-204,48,-4]],[[],[-72,672,-2100,2640,-1320,240,-12],[48,-504,1800,-2640,1584,-360,24],[-2,24,-100,176,-132,40,-4]],[[],[-168,1120,-2240,1520,-320,16],[280,-2100,4800,-3800,960,-60],[-70,600,-1600,1520,-480,40],[2,-20,64,-76,32,-4]],[[],[-252,1120,-1260,360,-20],[784,-3920,5040,-1680,112],[-546,3120,-4680,1872,-156],[84,-560,1008,-504,56],[-2,16,-36,24,-4]],[[],[-252,672,-336,24],[1260,-3780,2160,-180],[-1750,6000,-4000,400],[750,-3000,2400,-300],[-90,432,-432,72],[2,-12,16,-4]],[[],[-168,224,-28],[1232,-1848,264],[-2870,4920,-820],[2520,-5040,1008],[-820,1968,-492],[88,-264,88],[-2,8,-4]],[[],[-72,32],[728,-364],[-2562,1464],[3870,-2580],[-2580,2064],[732,-732],[-78,104],[2,-4]],[[],[-18],[240],[-1190],[2772],[-3210],[1848],[-510],[60],[-2]],[[],[-2],[34],[-226],[754],[-1362],[1362],[-754],[226],[-34],[2]]], w10 := [[[1,-18,128,-462,912,-1002,608,-198,32,-2]],[[10,-144,784,-2044,2700,-1800,584,-84,4]],[[45,-504,2016,-3570,2880,-1020,144,-6],[-18,224,-1008,2040,-1920,816,-144,8]],[[120,-1008,2800,-3080,1320,-200,8],[-144,1344,-4200,5280,-2640,480,-24],[16,-168,600,-880,528,-120,8]],[[210,-1260,2240,-1330,240,-10],[-504,3360,-6720,4560,-960,48],[224,-1680,3840,-3040,768,-48],[-14,120,-320,304,-96,8]],[[252,-1008,1008,-252,12],[-1008,4480,-5040,1440,-80],[1008,-5040,6480,-2160,144],[-252,1440,-2160,864,-72],[12,-80,144,-72,8]],[[210,-504,224,-14],[-1260,3360,-1680,120],[2240,-6720,3840,-320],[-1330,4560,-3040,304],[240,-960,768,-96],[-10,48,-48,8]],[[120,-144,16],[-1008,1344,-168],[2800,-4200,600],[-3080,5280,-880],[1320,-2640,528],[-200,480,-120],[8,-24,8]],[[45,-18],[-504,224],[2016,-1008],[-3570,2040],[2880,-1920],[-1020,816],[144,-144],[-6,8]],[[10],[-144],[784],[-2044],[2700],[-1800],[584],[-84],[4]],[[1],[-18],[128],[-462],[912],[-1002],[608],[-198],[32],[-2]]], w11 := [[[0,-2,34,-226,754,-1362,1362,-754,226,-34,2]],[[0,-18,240,-1190,2772,-3210,1848,-510,60,-2]],[[0,-72,728,-2562,3870,-2580,732,-78,2],[0,32,-364,1464,-2580,2064,-732,104,-4]],[[0,-168,1232,-2870,2520,-820,88,-2],[0,224,-1848,4920,-5040,1968,-264,8],[0,-28,264,-820,1008,-492,88,-4]],[[0,-252,1260,-1750,750,-90,2],[0,672,-3780,6000,-3000,432,-12],[0,-336,2160,-4000,2400,-432,16],[0,24,-180,400,-300,72,-4]],[[0,-252,784,-546,84,-2],[0,1120,-3920,3120,-560,16],[0,-1260,5040,-4680,1008,-36],[0,360,-1680,1872,-504,24],[0,-20,112,-156,56,-4]],[[0,-168,280,-70,2],[0,1120,-2100,600,-20],[0,-2240,4800,-1600,64],[0,1520,-3800,1520,-76],[0,-320,960,-480,32],[0,16,-60,40,-4]],[[0,-72,48,-2],[0,672,-504,24],[0,-2100,1800,-100],[0,2640,-2640,176],[0,-1320,1584,-132],[0,240,-360,40],[0,-12,24,-4]],[[0,-18,2],[0,224,-28],[0,-1008,144],[0,2040,-340],[0,-1920,384],[0,816,-204],[0,-144,48],[0,8,-4]],[[0,-2],[0,32],[0,-196],[0,584],[0,-900],[0,720],[0,-292],[0,56],[0,-4]]] }

private lemma dpRun_10_eq : dpRun 10 = dpRunVal_10 := by
  change dpStep (dpStep (dpStep (dpRun 7))) = _
  rw [dpRun_7_eq]; decide

private def dpRunVal_13 : DPState :=
  { w00 := [[],[[1,-24,242,-1340,4482,-9424,12642,-10836,5890,-1992,402,-44,2]],[[13,-264,2200,-9780,25344,-39536,37352,-21180,7040,-1304,120,-4]],[[78,-1320,8910,-30960,59976,-66192,41370,-14280,2580,-216,6],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8]],[[286,-3960,21120,-55440,76608,-56112,21280,-3960,320,-8],[-264,3960,-23040,66528,-102144,84168,-36480,7920,-768,24],[22,-360,2304,-7392,12768,-12024,6080,-1584,192,-8]],[[715,-7920,32340,-61320,56700,-25200,5110,-420,10],[-1320,15840,-70560,147168,-151200,75600,-17520,1680,-48],[440,-5760,28224,-65408,75600,-43200,11680,-1344,48],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[1287,-11088,33264,-42840,24192,-5712,504,-12],[-3960,36960,-120960,171360,-107520,28560,-2880,80],[2970,-30240,108864,-171360,120960,-36720,4320,-144],[-540,6048,-24192,42840,-34560,12240,-1728,72],[18,-224,1008,-2040,1920,-816,144,-8]],[[1716,-11088,23100,-18480,5544,-560,14],[-7920,55440,-126000,110880,-36960,4200,-120],[10560,-80640,201600,-197120,73920,-9600,320],[-4560,38304,-106400,117040,-50160,7600,-304],[576,-5376,16800,-21120,10560,-1920,96],[-16,168,-600,880,-528,120,-8]],[[1716,-7920,10560,-4560,576,-16],[-11088,55440,-80640,38304,-5376,168],[23100,-126000,201600,-106400,16800,-600],[-18480,110880,-197120,117040,-21120,880],[5544,-36960,73920,-50160,10560,-528],[-560,4200,-9600,7600,-1920,120],[14,-120,320,-304,96,-8]],[[1287,-3960,2970,-540,18],[-11088,36960,-30240,6048,-224],[33264,-120960,108864,-24192,1008],[-42840,171360,-171360,42840,-2040],[24192,-107520,120960,-34560,1920],[-5712,28560,-36720,12240,-816],[504,-2880,4320,-1728,144],[-12,80,-144,72,-8]],[[715,-1320,440,-20],[-7920,15840,-5760,288],[32340,-70560,28224,-1568],[-61320,147168,-65408,4088],[56700,-151200,75600,-5400],[-25200,75600,-43200,3600],[5110,-17520,11680,-1168],[-420,1680,-1344,168],[10,-48,48,-8]],[[286,-264,22],[-3960,3960,-360],[21120,-23040,2304],[-55440,66528,-7392],[76608,-102144,12768],[-56112,84168,-12024],[21280,-36480,6080],[-3960,7920,-1584],[320,-768,192],[-8,24,-8]],[[78,-24],[-1320,440],[8910,-3240],[-30960,12384],[59976,-26656],[-66192,33096],[41370,-23640],[-14280,9520],[2580,-2064],[-216,216],[6,-8]],[[13],[-264],[2200],[-9780],[25344],[-39536],[37352],[-21180],[7040],[-1304],[120],[-4]],[[1],[-24],[242],[-1340],[4482],[-9424],[12642],[-10836],[5890],[-1992],[402],[-44],[2]]], w01 := [[],[[]],[[],[-2,44,-400,1956,-5632,9884,-10672,7060,-2816,652,-80,4]],[[],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8],[2,-40,324,-1376,3332,-4728,3940,-1904,516,-72,4]],[[],[-132,1980,-11520,33264,-51072,42084,-18240,3960,-384,12],[66,-1080,6912,-22176,38304,-36072,18240,-4752,576,-24],[-2,36,-256,924,-1824,2004,-1216,396,-64,4]],[[],[-440,5280,-23520,49056,-50400,25200,-5840,560,-16],[550,-7200,35280,-81760,94500,-54000,14600,-1680,60],[-100,1440,-7840,20440,-27000,18000,-5840,840,-40],[2,-32,196,-584,900,-720,292,-56,4]],[[],[-990,9240,-30240,42840,-26880,7140,-720,20],[2310,-23520,84672,-133280,94080,-28560,3360,-112],[-1170,13104,-52416,92820,-74880,26520,-3744,156],[126,-1568,7056,-14280,13440,-5712,1008,-56],[-2,28,-144,340,-384,204,-48,4]],[[],[-1584,11088,-25200,22176,-7392,840,-24],[5940,-45360,113400,-110880,41580,-5400,180],[-6000,50400,-140000,154000,-66000,10000,-400],[1800,-16800,52500,-66000,33000,-6000,300],[-144,1512,-5400,7920,-4752,1080,-72],[2,-24,100,-176,132,-40,4]],[[],[-1848,9240,-13440,6384,-896,28],[10164,-55440,88704,-46816,7392,-264],[-17220,103320,-183680,109060,-19680,820],[10584,-70560,141120,-95760,20160,-1008],[-2296,17220,-39360,31160,-7872,492],[154,-1320,3520,-3344,1056,-88],[-2,20,-64,76,-32,4]],[[],[-1584,5280,-4320,864,-32],[12012,-43680,39312,-8736,364],[-30744,122976,-122976,30744,-1464],[32508,-144480,162540,-46440,2580],[-14448,72240,-92880,30960,-2064],[2562,-14640,21960,-8784,732],[-156,1040,-1872,936,-104],[2,-16,36,-24,4]],[[],[-990,1980,-720,36],[9900,-21600,8640,-480],[-35700,85680,-38080,2380],[58212,-155232,77616,-5544],[-44940,134820,-77040,6420],[16170,-55440,36960,-3696],[-2550,10200,-8160,1020],[150,-720,720,-120],[-2,12,-16,4]],[[],[-440,440,-40],[5610,-6120,612],[-27120,32544,-3616],[63336,-84448,10556],[-76272,114408,-16344],[47670,-81720,13620],[-15080,30160,-6032],[2260,-5424,1356],[-136,408,-136],[2,-8,4]],[[],[-132,44],[2090,-760],[-13050,5220],[41400,-18400],[-72184,36092],[70686,-40392],[-38670,25780],[11500,-9200],[-1740,1740],[114,-152],[-2,4]],[[],[-24],[462],[-3620],[14994],[-35856],[51142],[-43836],[22410],[-6664],[1086],[-84],[2]],[[],[-2],[46],[-442],[2318],[-7298],[14366],[-17978],[14366],[-7298],[2318],[-442],[46],[-2]]], w10 := [[[1,-24,242,-1340,4482,-9424,12642,-10836,5890,-1992,402,-44,2]],[[13,-264,2200,-9780,25344,-39536,37352,-21180,7040,-1304,120,-4]],[[78,-1320,8910,-30960,59976,-66192,41370,-14280,2580,-216,6],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8]],[[286,-3960,21120,-55440,76608,-56112,21280,-3960,320,-8],[-264,3960,-23040,66528,-102144,84168,-36480,7920,-768,24],[22,-360,2304,-7392,12768,-12024,6080,-1584,192,-8]],[[715,-7920,32340,-61320,56700,-25200,5110,-420,10],[-1320,15840,-70560,147168,-151200,75600,-17520,1680,-48],[440,-5760,28224,-65408,75600,-43200,11680,-1344,48],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[1287,-11088,33264,-42840,24192,-5712,504,-12],[-3960,36960,-120960,171360,-107520,28560,-2880,80],[2970,-30240,108864,-171360,120960,-36720,4320,-144],[-540,6048,-24192,42840,-34560,12240,-1728,72],[18,-224,1008,-2040,1920,-816,144,-8]],[[1716,-11088,23100,-18480,5544,-560,14],[-7920,55440,-126000,110880,-36960,4200,-120],[10560,-80640,201600,-197120,73920,-9600,320],[-4560,38304,-106400,117040,-50160,7600,-304],[576,-5376,16800,-21120,10560,-1920,96],[-16,168,-600,880,-528,120,-8]],[[1716,-7920,10560,-4560,576,-16],[-11088,55440,-80640,38304,-5376,168],[23100,-126000,201600,-106400,16800,-600],[-18480,110880,-197120,117040,-21120,880],[5544,-36960,73920,-50160,10560,-528],[-560,4200,-9600,7600,-1920,120],[14,-120,320,-304,96,-8]],[[1287,-3960,2970,-540,18],[-11088,36960,-30240,6048,-224],[33264,-120960,108864,-24192,1008],[-42840,171360,-171360,42840,-2040],[24192,-107520,120960,-34560,1920],[-5712,28560,-36720,12240,-816],[504,-2880,4320,-1728,144],[-12,80,-144,72,-8]],[[715,-1320,440,-20],[-7920,15840,-5760,288],[32340,-70560,28224,-1568],[-61320,147168,-65408,4088],[56700,-151200,75600,-5400],[-25200,75600,-43200,3600],[5110,-17520,11680,-1168],[-420,1680,-1344,168],[10,-48,48,-8]],[[286,-264,22],[-3960,3960,-360],[21120,-23040,2304],[-55440,66528,-7392],[76608,-102144,12768],[-56112,84168,-12024],[21280,-36480,6080],[-3960,7920,-1584],[320,-768,192],[-8,24,-8]],[[78,-24],[-1320,440],[8910,-3240],[-30960,12384],[59976,-26656],[-66192,33096],[41370,-23640],[-14280,9520],[2580,-2064],[-216,216],[6,-8]],[[13],[-264],[2200],[-9780],[25344],[-39536],[37352],[-21180],[7040],[-1304],[120],[-4]],[[1],[-24],[242],[-1340],[4482],[-9424],[12642],[-10836],[5890],[-1992],[402],[-44],[2]]], w11 := [[[0,-2,46,-442,2318,-7298,14366,-17978,14366,-7298,2318,-442,46,-2]],[[0,-24,462,-3620,14994,-35856,51142,-43836,22410,-6664,1086,-84,2]],[[0,-132,2090,-13050,41400,-72184,70686,-38670,11500,-1740,114,-2],[0,44,-760,5220,-18400,36092,-40392,25780,-9200,1740,-152,4]],[[0,-440,5610,-27120,63336,-76272,47670,-15080,2260,-136,2],[0,440,-6120,32544,-84448,114408,-81720,30160,-5424,408,-8],[0,-40,612,-3616,10556,-16344,13620,-6032,1356,-136,4]],[[0,-990,9900,-35700,58212,-44940,16170,-2550,150,-2],[0,1980,-21600,85680,-155232,134820,-55440,10200,-720,12],[0,-720,8640,-38080,77616,-77040,36960,-8160,720,-16],[0,36,-480,2380,-5544,6420,-3696,1020,-120,4]],[[0,-1584,12012,-30744,32508,-14448,2562,-156,2],[0,5280,-43680,122976,-144480,72240,-14640,1040,-16],[0,-4320,39312,-122976,162540,-92880,21960,-1872,36],[0,864,-8736,30744,-46440,30960,-8784,936,-24],[0,-32,364,-1464,2580,-2064,732,-104,4]],[[0,-1848,10164,-17220,10584,-2296,154,-2],[0,9240,-55440,103320,-70560,17220,-1320,20],[0,-13440,88704,-183680,141120,-39360,3520,-64],[0,6384,-46816,109060,-95760,31160,-3344,76],[0,-896,7392,-19680,20160,-7872,1056,-32],[0,28,-264,820,-1008,492,-88,4]],[[0,-1584,5940,-6000,1800,-144,2],[0,11088,-45360,50400,-16800,1512,-24],[0,-25200,113400,-140000,52500,-5400,100],[0,22176,-110880,154000,-66000,7920,-176],[0,-7392,41580,-66000,33000,-4752,132],[0,840,-5400,10000,-6000,1080,-40],[0,-24,180,-400,300,-72,4]],[[0,-990,2310,-1170,126,-2],[0,9240,-23520,13104,-1568,28],[0,-30240,84672,-52416,7056,-144],[0,42840,-133280,92820,-14280,340],[0,-26880,94080,-74880,13440,-384],[0,7140,-28560,26520,-5712,204],[0,-720,3360,-3744,1008,-48],[0,20,-112,156,-56,4]],[[0,-440,550,-100,2],[0,5280,-7200,1440,-32],[0,-23520,35280,-7840,196],[0,49056,-81760,20440,-584],[0,-50400,94500,-27000,900],[0,25200,-54000,18000,-720],[0,-5840,14600,-5840,292],[0,560,-1680,840,-56],[0,-16,60,-40,4]],[[0,-132,66,-2],[0,1980,-1080,36],[0,-11520,6912,-256],[0,33264,-22176,924],[0,-51072,38304,-1824],[0,42084,-36072,2004],[0,-18240,18240,-1216],[0,3960,-4752,396],[0,-384,576,-64],[0,12,-24,4]],[[0,-24,2],[0,440,-40],[0,-3240,324],[0,12384,-1376],[0,-26656,3332],[0,33096,-4728],[0,-23640,3940],[0,9520,-1904],[0,-2064,516],[0,216,-72],[0,-8,4]],[[0,-2],[0,44],[0,-400],[0,1956],[0,-5632],[0,9884],[0,-10672],[0,7060],[0,-2816],[0,652],[0,-80],[0,4]]] }

private lemma dpRun_13_eq : dpRun 13 = dpRunVal_13 := by
  change dpStep (dpStep (dpStep (dpRun 10))) = _
  rw [dpRun_10_eq]; decide

private def dpRunVal_15 : DPState :=
  { w00 := [[],[[1,-28,338,-2312,9922,-28004,53154,-68464,59906,-35436,14002,-3608,578,-52,2]],[[15,-364,3744,-21384,74800,-167220,243072,-230512,141792,-55740,13600,-1944,144,-4]],[[105,-2184,18876,-88440,246510,-424080,455112,-303408,123690,-29880,4020,-264,6],[-28,624,-5808,29480,-89640,169632,-202272,151704,-70680,19920,-3216,264,-8]],[[455,-8008,57200,-215160,464640,-593040,448224,-197680,49280,-6520,400,-8],[-364,6864,-52800,215160,-506880,711648,-597632,296520,-84480,13040,-960,24],[26,-528,4400,-19560,50688,-79072,74704,-42360,14080,-2608,240,-8]],[[1365,-20020,115830,-340560,549780,-496440,248220,-66640,9030,-540,10],[-2184,34320,-213840,681120,-1199520,1191456,-661920,199920,-30960,2160,-48],[624,-10560,71280,-247680,479808,-529536,330960,-114240,20640,-1728,48],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8]],[[3003,-36036,164736,-365904,421344,-252504,76608,-11088,672,-12],[-8008,102960,-506880,1219680,-1532160,1010016,-340480,55440,-3840,80],[5148,-71280,380160,-997920,1378944,-1010016,383040,-71280,5760,-144],[-792,11880,-69120,199584,-306432,252504,-109440,23760,-2304,72],[22,-360,2304,-7392,12768,-12024,6080,-1584,192,-8]],[[5005,-48048,168168,-269808,207900,-75600,12264,-784,14],[-20020,205920,-776160,1349040,-1134000,453600,-81760,5880,-120],[22880,-253440,1034880,-1962240,1814400,-806400,163520,-13440,320],[-8360,100320,-446880,932064,-957600,478800,-110960,10640,-304],[880,-11520,56448,-130816,151200,-86400,23360,-2688,96],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[6435,-48048,123552,-134640,63360,-12240,864,-16],[-36036,288288,-798336,942480,-483840,102816,-8064,168],[64350,-554400,1663200,-2142000,1209600,-285600,25200,-600],[-43560,406560,-1330560,1884960,-1182720,314160,-31680,880],[10890,-110880,399168,-628320,443520,-134640,15840,-528],[-900,10080,-40320,71400,-57600,20400,-2880,120],[18,-224,1008,-2040,1920,-816,144,-8]],[[6435,-36036,64350,-43560,10890,-900,18],[-48048,288288,-554400,406560,-110880,10080,-224],[123552,-798336,1663200,-1330560,399168,-40320,1008],[-134640,942480,-2142000,1884960,-628320,71400,-2040],[63360,-483840,1209600,-1182720,443520,-57600,1920],[-12240,102816,-285600,314160,-134640,20400,-816],[864,-8064,25200,-31680,15840,-2880,144],[-16,168,-600,880,-528,120,-8]],[[5005,-20020,22880,-8360,880,-20],[-48048,205920,-253440,100320,-11520,288],[168168,-776160,1034880,-446880,56448,-1568],[-269808,1349040,-1962240,932064,-130816,4088],[207900,-1134000,1814400,-957600,151200,-5400],[-75600,453600,-806400,478800,-86400,3600],[12264,-81760,163520,-110960,23360,-1168],[-784,5880,-13440,10640,-2688,168],[14,-120,320,-304,96,-8]],[[3003,-8008,5148,-792,22],[-36036,102960,-71280,11880,-360],[164736,-506880,380160,-69120,2304],[-365904,1219680,-997920,199584,-7392],[421344,-1532160,1378944,-306432,12768],[-252504,1010016,-1010016,252504,-12024],[76608,-340480,383040,-109440,6080],[-11088,55440,-71280,23760,-1584],[672,-3840,5760,-2304,192],[-12,80,-144,72,-8]],[[1365,-2184,624,-24],[-20020,34320,-10560,440],[115830,-213840,71280,-3240],[-340560,681120,-247680,12384],[549780,-1199520,479808,-26656],[-496440,1191456,-529536,33096],[248220,-661920,330960,-23640],[-66640,199920,-114240,9520],[9030,-30960,20640,-2064],[-540,2160,-1728,216],[10,-48,48,-8]],[[455,-364,26],[-8008,6864,-528],[57200,-52800,4400],[-215160,215160,-19560],[464640,-506880,50688],[-593040,711648,-79072],[448224,-597632,74704],[-197680,296520,-42360],[49280,-84480,14080],[-6520,13040,-2608],[400,-960,240],[-8,24,-8]],[[105,-28],[-2184,624],[18876,-5808],[-88440,29480],[246510,-89640],[-424080,169632],[455112,-202272],[-303408,151704],[123690,-70680],[-29880,19920],[4020,-3216],[-264,264],[6,-8]],[[15],[-364],[3744],[-21384],[74800],[-167220],[243072],[-230512],[141792],[-55740],[13600],[-1944],[144],[-4]],[[1],[-28],[338],[-2312],[9922],[-28004],[53154],[-68464],[59906],[-35436],[14002],[-3608],[578],[-52],[2]]], w01 := [[],[[]],[[],[-2,52,-576,3564,-13600,33444,-54016,57628,-40512,18580,-5440,972,-96,4]],[[],[-28,624,-5808,29480,-89640,169632,-202272,151704,-70680,19920,-3216,264,-8],[2,-48,484,-2680,8964,-18848,25284,-21672,11780,-3984,804,-88,4]],[[],[-182,3432,-26400,107580,-253440,355824,-298816,148260,-42240,6520,-480,12],[78,-1584,13200,-58680,152064,-237216,224112,-127080,42240,-7824,720,-24],[-2,44,-400,1956,-5632,9884,-10672,7060,-2816,652,-80,4]],[[],[-728,11440,-71280,227040,-399840,397152,-220640,66640,-10320,720,-16],[780,-13200,89100,-309600,599760,-661920,413700,-142800,25800,-2160,60],[-120,2200,-16200,61920,-133280,165480,-118200,47600,-10320,1080,-40],[2,-40,324,-1376,3332,-4728,3940,-1904,516,-72,4]],[[],[-2002,25740,-126720,304920,-383040,252504,-85120,13860,-960,20],[4004,-55440,295680,-776160,1072512,-785568,297920,-55440,4480,-112],[-1716,25740,-149760,432432,-663936,547092,-237120,51480,-4992,156],[154,-2520,16128,-51744,89376,-84168,42560,-11088,1344,-56],[-2,36,-256,924,-1824,2004,-1216,396,-64,4]],[[],[-4004,41184,-155232,269808,-226800,90720,-16352,1176,-24],[12870,-142560,582120,-1103760,1020600,-453600,91980,-7560,180],[-11000,132000,-588000,1226400,-1260000,630000,-146000,14000,-400],[2750,-36000,176400,-408800,472500,-270000,73000,-8400,300],[-180,2592,-14112,36792,-48600,32400,-10512,1512,-72],[2,-32,196,-584,900,-720,292,-56,4]],[[],[-6006,48048,-133056,157080,-80640,17136,-1344,28],[28314,-243936,731808,-942480,532224,-125664,11088,-264],[-40590,378840,-1239840,1756440,-1102080,292740,-29520,820],[20790,-211680,762048,-1199520,846720,-257040,30240,-1008],[-3690,41328,-165312,292740,-236160,83640,-11808,492],[198,-2464,11088,-22440,21120,-8976,1584,-88],[-2,28,-144,340,-384,204,-48,4]],[[],[-6864,41184,-79200,58080,-15840,1440,-32],[44616,-288288,600600,-480480,144144,-14560,364],[-96624,676368,-1537200,1352736,-450912,51240,-1464],[85140,-650160,1625400,-1589280,595980,-77400,2580],[-30960,260064,-722400,794640,-340560,51600,-2064],[4392,-40992,128100,-161040,80520,-14640,732],[-208,2184,-7800,11440,-6864,1560,-104],[2,-24,100,-176,132,-40,4]],[[],[-6006,25740,-31680,12540,-1440,36],[51480,-237600,316800,-136800,17280,-480],[-157080,785400,-1142400,542640,-76160,2380],[213444,-1164240,1862784,-983136,155232,-5544],[-134820,808920,-1438080,853860,-154080,6420],[38808,-258720,517440,-351120,73920,-3696],[-4760,35700,-81600,64600,-16320,1020],[210,-1800,4800,-4560,1440,-120],[-2,20,-64,76,-32,4]],[[],[-4004,11440,-7920,1320,-40],[43758,-134640,100980,-18360,612],[-178992,596640,-488160,97632,-3616],[348348,-1266720,1140048,-253344,10556],[-343224,1372896,-1372896,343224,-16344],[171612,-762720,858060,-245160,13620],[-42224,211120,-271440,90480,-6032],[4746,-27120,40680,-16272,1356],[-204,1360,-2448,1224,-136],[2,-16,36,-24,4]],[[],[-2002,3432,-1056,44],[27170,-50160,16720,-760],[-143550,287100,-104400,5220],[379500,-828000,331200,-18400],[-541380,1299312,-577472,36092],[424116,-1130976,565488,-40392],[-180460,541380,-309360,25780],[40250,-138000,92000,-9200],[-4350,17400,-13920,1740],[190,-912,912,-152],[-2,12,-16,4]],[[],[-728,624,-48],[12012,-11088,924],[-79640,79640,-7240],[274890,-299880,29988],[-537840,645408,-71712],[613704,-818272,102284],[-409136,613704,-87672],[156870,-268920,44820],[-33320,66640,-13328],[3620,-8688,2172],[-168,504,-168],[2,-8,4]],[[],[-182,52],[3588,-1104],[-29172,9724],[127490,-46360],[-328410,131364],[517176,-229856],[-503384,251692],[301686,-172392],[-109470,72980],[23180,-18544],[-2652,2652],[138,-184],[-2,4]],[[],[-28],[650],[-6360],[34342],[-112820],[235314],[-317200],[277550],[-156876],[56410],[-12488],[1590],[-100],[2]],[[],[-2],[54],[-626],[4094],[-16722],[44726],[-80162],[97278],[-80162],[44726],[-16722],[4094],[-626],[54],[-2]]], w10 := [[[1,-28,338,-2312,9922,-28004,53154,-68464,59906,-35436,14002,-3608,578,-52,2]],[[15,-364,3744,-21384,74800,-167220,243072,-230512,141792,-55740,13600,-1944,144,-4]],[[105,-2184,18876,-88440,246510,-424080,455112,-303408,123690,-29880,4020,-264,6],[-28,624,-5808,29480,-89640,169632,-202272,151704,-70680,19920,-3216,264,-8]],[[455,-8008,57200,-215160,464640,-593040,448224,-197680,49280,-6520,400,-8],[-364,6864,-52800,215160,-506880,711648,-597632,296520,-84480,13040,-960,24],[26,-528,4400,-19560,50688,-79072,74704,-42360,14080,-2608,240,-8]],[[1365,-20020,115830,-340560,549780,-496440,248220,-66640,9030,-540,10],[-2184,34320,-213840,681120,-1199520,1191456,-661920,199920,-30960,2160,-48],[624,-10560,71280,-247680,479808,-529536,330960,-114240,20640,-1728,48],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8]],[[3003,-36036,164736,-365904,421344,-252504,76608,-11088,672,-12],[-8008,102960,-506880,1219680,-1532160,1010016,-340480,55440,-3840,80],[5148,-71280,380160,-997920,1378944,-1010016,383040,-71280,5760,-144],[-792,11880,-69120,199584,-306432,252504,-109440,23760,-2304,72],[22,-360,2304,-7392,12768,-12024,6080,-1584,192,-8]],[[5005,-48048,168168,-269808,207900,-75600,12264,-784,14],[-20020,205920,-776160,1349040,-1134000,453600,-81760,5880,-120],[22880,-253440,1034880,-1962240,1814400,-806400,163520,-13440,320],[-8360,100320,-446880,932064,-957600,478800,-110960,10640,-304],[880,-11520,56448,-130816,151200,-86400,23360,-2688,96],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[6435,-48048,123552,-134640,63360,-12240,864,-16],[-36036,288288,-798336,942480,-483840,102816,-8064,168],[64350,-554400,1663200,-2142000,1209600,-285600,25200,-600],[-43560,406560,-1330560,1884960,-1182720,314160,-31680,880],[10890,-110880,399168,-628320,443520,-134640,15840,-528],[-900,10080,-40320,71400,-57600,20400,-2880,120],[18,-224,1008,-2040,1920,-816,144,-8]],[[6435,-36036,64350,-43560,10890,-900,18],[-48048,288288,-554400,406560,-110880,10080,-224],[123552,-798336,1663200,-1330560,399168,-40320,1008],[-134640,942480,-2142000,1884960,-628320,71400,-2040],[63360,-483840,1209600,-1182720,443520,-57600,1920],[-12240,102816,-285600,314160,-134640,20400,-816],[864,-8064,25200,-31680,15840,-2880,144],[-16,168,-600,880,-528,120,-8]],[[5005,-20020,22880,-8360,880,-20],[-48048,205920,-253440,100320,-11520,288],[168168,-776160,1034880,-446880,56448,-1568],[-269808,1349040,-1962240,932064,-130816,4088],[207900,-1134000,1814400,-957600,151200,-5400],[-75600,453600,-806400,478800,-86400,3600],[12264,-81760,163520,-110960,23360,-1168],[-784,5880,-13440,10640,-2688,168],[14,-120,320,-304,96,-8]],[[3003,-8008,5148,-792,22],[-36036,102960,-71280,11880,-360],[164736,-506880,380160,-69120,2304],[-365904,1219680,-997920,199584,-7392],[421344,-1532160,1378944,-306432,12768],[-252504,1010016,-1010016,252504,-12024],[76608,-340480,383040,-109440,6080],[-11088,55440,-71280,23760,-1584],[672,-3840,5760,-2304,192],[-12,80,-144,72,-8]],[[1365,-2184,624,-24],[-20020,34320,-10560,440],[115830,-213840,71280,-3240],[-340560,681120,-247680,12384],[549780,-1199520,479808,-26656],[-496440,1191456,-529536,33096],[248220,-661920,330960,-23640],[-66640,199920,-114240,9520],[9030,-30960,20640,-2064],[-540,2160,-1728,216],[10,-48,48,-8]],[[455,-364,26],[-8008,6864,-528],[57200,-52800,4400],[-215160,215160,-19560],[464640,-506880,50688],[-593040,711648,-79072],[448224,-597632,74704],[-197680,296520,-42360],[49280,-84480,14080],[-6520,13040,-2608],[400,-960,240],[-8,24,-8]],[[105,-28],[-2184,624],[18876,-5808],[-88440,29480],[246510,-89640],[-424080,169632],[455112,-202272],[-303408,151704],[123690,-70680],[-29880,19920],[4020,-3216],[-264,264],[6,-8]],[[15],[-364],[3744],[-21384],[74800],[-167220],[243072],[-230512],[141792],[-55740],[13600],[-1944],[144],[-4]],[[1],[-28],[338],[-2312],[9922],[-28004],[53154],[-68464],[59906],[-35436],[14002],[-3608],[578],[-52],[2]]], w11 := [[[0,-2,54,-626,4094,-16722,44726,-80162,97278,-80162,44726,-16722,4094,-626,54,-2]],[[0,-28,650,-6360,34342,-112820,235314,-317200,277550,-156876,56410,-12488,1590,-100,2]],[[0,-182,3588,-29172,127490,-328410,517176,-503384,301686,-109470,23180,-2652,138,-2],[0,52,-1104,9724,-46360,131364,-229856,251692,-172392,72980,-18544,2652,-184,4]],[[0,-728,12012,-79640,274890,-537840,613704,-409136,156870,-33320,3620,-168,2],[0,624,-11088,79640,-299880,645408,-818272,613704,-268920,66640,-8688,504,-8],[0,-48,924,-7240,29988,-71712,102284,-87672,44820,-13328,2172,-168,4]],[[0,-2002,27170,-143550,379500,-541380,424116,-180460,40250,-4350,190,-2],[0,3432,-50160,287100,-828000,1299312,-1130976,541380,-138000,17400,-912,12],[0,-1056,16720,-104400,331200,-577472,565488,-309360,92000,-13920,912,-16],[0,44,-760,5220,-18400,36092,-40392,25780,-9200,1740,-152,4]],[[0,-4004,43758,-178992,348348,-343224,171612,-42224,4746,-204,2],[0,11440,-134640,596640,-1266720,1372896,-762720,211120,-27120,1360,-16],[0,-7920,100980,-488160,1140048,-1372896,858060,-271440,40680,-2448,36],[0,1320,-18360,97632,-253344,343224,-245160,90480,-16272,1224,-24],[0,-40,612,-3616,10556,-16344,13620,-6032,1356,-136,4]],[[0,-6006,51480,-157080,213444,-134820,38808,-4760,210,-2],[0,25740,-237600,785400,-1164240,808920,-258720,35700,-1800,20],[0,-31680,316800,-1142400,1862784,-1438080,517440,-81600,4800,-64],[0,12540,-136800,542640,-983136,853860,-351120,64600,-4560,76],[0,-1440,17280,-76160,155232,-154080,73920,-16320,1440,-32],[0,36,-480,2380,-5544,6420,-3696,1020,-120,4]],[[0,-6864,44616,-96624,85140,-30960,4392,-208,2],[0,41184,-288288,676368,-650160,260064,-40992,2184,-24],[0,-79200,600600,-1537200,1625400,-722400,128100,-7800,100],[0,58080,-480480,1352736,-1589280,794640,-161040,11440,-176],[0,-15840,144144,-450912,595980,-340560,80520,-6864,132],[0,1440,-14560,51240,-77400,51600,-14640,1560,-40],[0,-32,364,-1464,2580,-2064,732,-104,4]],[[0,-6006,28314,-40590,20790,-3690,198,-2],[0,48048,-243936,378840,-211680,41328,-2464,28],[0,-133056,731808,-1239840,762048,-165312,11088,-144],[0,157080,-942480,1756440,-1199520,292740,-22440,340],[0,-80640,532224,-1102080,846720,-236160,21120,-384],[0,17136,-125664,292740,-257040,83640,-8976,204],[0,-1344,11088,-29520,30240,-11808,1584,-48],[0,28,-264,820,-1008,492,-88,4]],[[0,-4004,12870,-11000,2750,-180,2],[0,41184,-142560,132000,-36000,2592,-32],[0,-155232,582120,-588000,176400,-14112,196],[0,269808,-1103760,1226400,-408800,36792,-584],[0,-226800,1020600,-1260000,472500,-48600,900],[0,90720,-453600,630000,-270000,32400,-720],[0,-16352,91980,-146000,73000,-10512,292],[0,1176,-7560,14000,-8400,1512,-56],[0,-24,180,-400,300,-72,4]],[[0,-2002,4004,-1716,154,-2],[0,25740,-55440,25740,-2520,36],[0,-126720,295680,-149760,16128,-256],[0,304920,-776160,432432,-51744,924],[0,-383040,1072512,-663936,89376,-1824],[0,252504,-785568,547092,-84168,2004],[0,-85120,297920,-237120,42560,-1216],[0,13860,-55440,51480,-11088,396],[0,-960,4480,-4992,1344,-64],[0,20,-112,156,-56,4]],[[0,-728,780,-120,2],[0,11440,-13200,2200,-40],[0,-71280,89100,-16200,324],[0,227040,-309600,61920,-1376],[0,-399840,599760,-133280,3332],[0,397152,-661920,165480,-4728],[0,-220640,413700,-118200,3940],[0,66640,-142800,47600,-1904],[0,-10320,25800,-10320,516],[0,720,-2160,1080,-72],[0,-16,60,-40,4]],[[0,-182,78,-2],[0,3432,-1584,44],[0,-26400,13200,-400],[0,107580,-58680,1956],[0,-253440,152064,-5632],[0,355824,-237216,9884],[0,-298816,224112,-10672],[0,148260,-127080,7060],[0,-42240,42240,-2816],[0,6520,-7824,652],[0,-480,720,-80],[0,12,-24,4]],[[0,-28,2],[0,624,-48],[0,-5808,484],[0,29480,-2680],[0,-89640,8964],[0,169632,-18848],[0,-202272,25284],[0,151704,-21672],[0,-70680,11780],[0,19920,-3984],[0,-3216,804],[0,264,-88],[0,-8,4]],[[0,-2],[0,52],[0,-576],[0,3564],[0,-13600],[0,33444],[0,-54016],[0,57628],[0,-40512],[0,18580],[0,-5440],[0,972],[0,-96],[0,4]]] }

private lemma dpRun_15_eq : dpRun 15 = dpRunVal_15 := by
  change dpStep (dpStep (dpRun 13)) = _
  rw [dpRun_13_eq]; decide

private def dpRunVal_16 : DPState :=
  { w00 := [[],[[1,-30,392,-2938,14016,-44726,97880,-148626,157184,-115598,58728,-20330,4672,-678,56,-2]],[[16,-420,4732,-30056,119064,-308044,531540,-616176,479248,-248052,84012,-18040,2312,-156,4]],[[120,-2730,26208,-138996,448800,-919710,1215360,-1037304,567168,-195090,40800,-4860,288,-6],[-30,728,-7488,42768,-149600,334440,-486144,461024,-283584,111480,-27200,3888,-288,8]],[[560,-10920,88088,-383240,986040,-1554960,1517040,-910224,329840,-69720,8040,-440,8],[-420,8736,-75504,353760,-986040,1696320,-1820448,1213632,-494760,119520,-16080,1056,-24],[28,-624,5808,-29480,89640,-169632,202272,-151704,70680,-19920,3216,-264,8]],[[1820,-30030,200200,-699270,1393920,-1630860,1120560,-444780,98560,-11410,600,-10],[-2730,48048,-343200,1290960,-2787840,3558240,-2689344,1186080,-295680,39120,-2400,48],[728,-13728,105600,-430320,1013760,-1423296,1195264,-593040,168960,-26080,1920,-48],[-26,528,-4400,19560,-50688,79072,-74704,42360,-14080,2608,-240,8]],[[4368,-60060,324324,-885456,1319472,-1092168,496440,-119952,14448,-756,12],[-10920,160160,-926640,2724480,-4398240,3971520,-1985760,533120,-72240,4320,-80],[6552,-102960,641520,-2043360,3598560,-3574368,1985760,-599760,92880,-6480,144],[-936,15840,-106920,371520,-719712,794304,-496440,171360,-30960,2592,-72],[24,-440,3240,-12384,26656,-33096,23640,-9520,2064,-216,8]],[[8008,-90090,384384,-792792,842688,-462924,127680,-16632,896,-14],[-30030,360360,-1647360,3659040,-4213440,2525040,-766080,110880,-6720,120],[32032,-411840,2027520,-4878720,6128640,-4040064,1361920,-221760,15360,-320],[-10868,150480,-802560,2106720,-2911104,2132256,-808640,150480,-12160,304],[1056,-15840,92160,-266112,408576,-336672,145920,-31680,3072,-96],[-22,360,-2304,7392,-12768,12024,-6080,1584,-192,8]],[[11440,-102960,336336,-501072,356400,-118800,17520,-1008,16],[-60060,576576,-2018016,3237696,-2494800,907200,-147168,9408,-168],[100100,-1029600,3880800,-6745200,5670000,-2268000,408800,-29400,600],[-62920,696960,-2845920,5396160,-4989600,2217600,-449680,36960,-880],[14520,-174240,776160,-1618848,1663200,-831600,192720,-18480,528],[-1100,14400,-70560,163520,-189000,108000,-29200,3360,-120],[20,-288,1568,-4088,5400,-3600,1168,-168,8]],[[12870,-90090,216216,-218790,95040,-16830,1080,-18],[-90090,672672,-1729728,1884960,-887040,171360,-12096,224],[216216,-1729728,4790016,-5654880,2903040,-616896,48384,-1008],[-218790,1884960,-5654880,7282800,-4112640,971040,-85680,2040],[95040,-887040,2903040,-4112640,2580480,-685440,69120,-1920],[-16830,171360,-616896,971040,-685440,208080,-24480,816],[1080,-12096,48384,-85680,69120,-24480,3456,-144],[-18,224,-1008,2040,-1920,816,-144,8]],[[11440,-60060,100100,-62920,14520,-1100,20],[-102960,576576,-1029600,696960,-174240,14400,-288],[336336,-2018016,3880800,-2845920,776160,-70560,1568],[-501072,3237696,-6745200,5396160,-1618848,163520,-4088],[356400,-2494800,5670000,-4989600,1663200,-189000,5400],[-118800,907200,-2268000,2217600,-831600,108000,-3600],[17520,-147168,408800,-449680,192720,-29200,1168],[-1008,9408,-29400,36960,-18480,3360,-168],[16,-168,600,-880,528,-120,8]],[[8008,-30030,32032,-10868,1056,-22],[-90090,360360,-411840,150480,-15840,360],[384384,-1647360,2027520,-802560,92160,-2304],[-792792,3659040,-4878720,2106720,-266112,7392],[842688,-4213440,6128640,-2911104,408576,-12768],[-462924,2525040,-4040064,2132256,-336672,12024],[127680,-766080,1361920,-808640,145920,-6080],[-16632,110880,-221760,150480,-31680,1584],[896,-6720,15360,-12160,3072,-192],[-14,120,-320,304,-96,8]],[[4368,-10920,6552,-936,24],[-60060,160160,-102960,15840,-440],[324324,-926640,641520,-106920,3240],[-885456,2724480,-2043360,371520,-12384],[1319472,-4398240,3598560,-719712,26656],[-1092168,3971520,-3574368,794304,-33096],[496440,-1985760,1985760,-496440,23640],[-119952,533120,-599760,171360,-9520],[14448,-72240,92880,-30960,2064],[-756,4320,-6480,2592,-216],[12,-80,144,-72,8]],[[1820,-2730,728,-26],[-30030,48048,-13728,528],[200200,-343200,105600,-4400],[-699270,1290960,-430320,19560],[1393920,-2787840,1013760,-50688],[-1630860,3558240,-1423296,79072],[1120560,-2689344,1195264,-74704],[-444780,1186080,-593040,42360],[98560,-295680,168960,-14080],[-11410,39120,-26080,2608],[600,-2400,1920,-240],[-10,48,-48,8]],[[560,-420,28],[-10920,8736,-624],[88088,-75504,5808],[-383240,353760,-29480],[986040,-986040,89640],[-1554960,1696320,-169632],[1517040,-1820448,202272],[-910224,1213632,-151704],[329840,-494760,70680],[-69720,119520,-19920],[8040,-16080,3216],[-440,1056,-264],[8,-24,8]],[[120,-30],[-2730,728],[26208,-7488],[-138996,42768],[448800,-149600],[-919710,334440],[1215360,-486144],[-1037304,461024],[567168,-283584],[-195090,111480],[40800,-27200],[-4860,3888],[288,-288],[-6,8]],[[16],[-420],[4732],[-30056],[119064],[-308044],[531540],[-616176],[479248],[-248052],[84012],[-18040],[2312],[-156],[4]],[[1],[-30],[392],[-2938],[14016],[-44726],[97880],[-148626],[157184],[-115598],[58728],[-20330],[4672],[-678],[56],[-2]]], w01 := [[],[[]],[[],[-2,56,-676,4624,-19844,56008,-106308,136928,-119812,70872,-28004,7216,-1156,104,-4]],[[],[-30,728,-7488,42768,-149600,334440,-486144,461024,-283584,111480,-27200,3888,-288,8],[2,-52,576,-3564,13600,-33444,54016,-57628,40512,-18580,5440,-972,96,-4]],[[],[-210,4368,-37752,176880,-493020,848160,-910224,606816,-247380,59760,-8040,528,-12],[84,-1872,17424,-88440,268920,-508896,606816,-455112,212040,-59760,9648,-792,24],[-2,48,-484,2680,-8964,18848,-25284,21672,-11780,3984,-804,88,-4]],[[],[-910,16016,-114400,430320,-929280,1186080,-896448,395360,-98560,13040,-800,16],[910,-17160,132000,-537900,1267200,-1779120,1494080,-741300,211200,-32600,2400,-60],[-130,2640,-22000,97800,-253440,395360,-373520,211800,-70400,13040,-1200,40],[2,-44,400,-1956,5632,-9884,10672,-7060,2816,-652,80,-4]],[[],[-2730,40040,-231660,681120,-1099560,992880,-496440,133280,-18060,1080,-20],[5096,-80080,498960,-1589280,2798880,-2780064,1544480,-466480,72240,-5040,112],[-2028,34320,-231660,804960,-1559376,1720992,-1075620,371280,-67080,5616,-156],[168,-3080,22680,-86688,186592,-231672,165480,-66640,14448,-1512,56],[-2,40,-324,1376,-3332,4728,-3940,1904,-516,72,-4]],[[],[-6006,72072,-329472,731808,-842688,505008,-153216,22176,-1344,24],[18018,-231660,1140480,-2744280,3447360,-2272536,766080,-124740,8640,-180],[-14300,198000,-1056000,2772000,-3830400,2805600,-1064000,198000,-16000,400],[3300,-49500,288000,-831600,1276800,-1052100,456000,-99000,9600,-300],[-198,3240,-20736,66528,-114912,108216,-54720,14256,-1728,72],[2,-36,256,-924,1824,-2004,1216,-396,64,-4]],[[],[-10010,96096,-336336,539616,-415800,151200,-24528,1568,-28],[44044,-453024,1707552,-2967888,2494800,-997920,179872,-12936,264],[-58630,649440,-2651880,5028240,-4649400,2066400,-419020,34440,-820],[27720,-332640,1481760,-3090528,3175200,-1587600,367920,-35280,1008],[-4510,59040,-289296,670432,-774900,442800,-119720,13776,-492],[220,-3168,17248,-44968,59400,-39600,12848,-1848,88],[-2,32,-196,584,-900,720,-292,56,-4]],[[],[-12870,96096,-247104,269280,-126720,24480,-1728,32],[78078,-624624,1729728,-2042040,1048320,-222768,17472,-364],[-157014,1352736,-4058208,5226480,-2951424,696864,-61488,1464],[127710,-1191960,3900960,-5526360,3467520,-921060,92880,-2580],[-42570,433440,-1560384,2456160,-1733760,526320,-61920,2064],[5490,-61488,245952,-435540,351360,-124440,17568,-732],[-234,2912,-13104,26520,-24960,10608,-1872,104],[2,-28,144,-340,384,-204,48,-4]],[[],[-12870,72072,-128700,87120,-21780,1800,-36],[102960,-617760,1188000,-871200,237600,-21600,480],[-291720,1884960,-3927000,3141600,-942480,95200,-2380],[365904,-2561328,5821200,-5122656,1707552,-194040,5544],[-211860,1617840,-4044600,3954720,-1483020,192600,-6420],[55440,-465696,1293600,-1422960,609840,-92400,3696],[-6120,57120,-178500,224400,-112200,20400,-1020],[240,-2520,9000,-13200,7920,-1800,120],[-2,24,-100,176,-132,40,-4]],[[],[-10010,40040,-45760,16720,-1760,40],[102102,-437580,538560,-213180,24480,-612],[-387816,1789920,-2386560,1030560,-130176,3616],[696696,-3483480,5066880,-2406768,337792,-10556],[-629244,3432240,-5491584,2898336,-457632,16344],[286020,-1716120,3050880,-1811460,326880,-13620],[-63336,422240,-844480,573040,-120640,6032],[6328,-47460,108480,-85880,21696,-1356],[-238,2040,-5440,5168,-1632,136],[2,-20,64,-76,32,-4]],[[],[-6006,16016,-10296,1584,-44],[76076,-217360,150480,-25080,760],[-373230,1148400,-861300,156600,-5220],[910800,-3036000,2484000,-496800,18400],[-1191036,4331040,-3897936,866208,-36092],[848232,-3392928,3392928,-848232,40392],[-324828,1443680,-1624140,464040,-25780],[64400,-322000,414000,-138000,9200],[-6090,34800,-52200,20880,-1740],[228,-1520,2736,-1368,152],[-2,16,-36,24,-4]],[[],[-2730,4368,-1248,48],[42042,-72072,22176,-924],[-258830,477840,-159280,7240],[824670,-1649340,599760,-29988],[-1479060,3227040,-1290816,71712],[1534260,-3682224,1636544,-102284],[-920556,2454816,-1227408,87672],[313740,-941220,537840,-44820],[-58310,199920,-133280,13328],[5430,-21720,17376,-2172],[-210,1008,-1008,168],[2,-12,16,-4]],[[],[-910,728,-52],[16744,-14352,1104],[-126412,116688,-9724],[509960,-509960,46360],[-1204170,1313640,-131364],[1723920,-2068704,229856],[-1510152,2013536,-251692],[804496,-1206744,172392],[-255430,437880,-72980],[46360,-92720,18544],[-4420,10608,-2652],[184,-552,184],[-2,8,-4]],[[],[-210,56],[4550,-1300],[-41340,12720],[206052,-68684],[-620510,225640],[1176570,-470628],[-1427400,634400],[1110200,-555100],[-549066,313752],[169230,-112820],[-31220,24976],[3180,-3180],[-150,200],[2,-4]],[[],[-30],[756],[-8138],[49128],[-183942],[447260],[-721458],[778224],[-561134],[268356],[-83610],[16376],[-1878],[108],[-2]],[[],[-2],[58],[-730],[5250],[-23938],[72730],[-151034],[217090],[-217090],[151034],[-72730],[23938],[-5250],[730],[-58],[2]]], w10 := [[[1,-30,392,-2938,14016,-44726,97880,-148626,157184,-115598,58728,-20330,4672,-678,56,-2]],[[16,-420,4732,-30056,119064,-308044,531540,-616176,479248,-248052,84012,-18040,2312,-156,4]],[[120,-2730,26208,-138996,448800,-919710,1215360,-1037304,567168,-195090,40800,-4860,288,-6],[-30,728,-7488,42768,-149600,334440,-486144,461024,-283584,111480,-27200,3888,-288,8]],[[560,-10920,88088,-383240,986040,-1554960,1517040,-910224,329840,-69720,8040,-440,8],[-420,8736,-75504,353760,-986040,1696320,-1820448,1213632,-494760,119520,-16080,1056,-24],[28,-624,5808,-29480,89640,-169632,202272,-151704,70680,-19920,3216,-264,8]],[[1820,-30030,200200,-699270,1393920,-1630860,1120560,-444780,98560,-11410,600,-10],[-2730,48048,-343200,1290960,-2787840,3558240,-2689344,1186080,-295680,39120,-2400,48],[728,-13728,105600,-430320,1013760,-1423296,1195264,-593040,168960,-26080,1920,-48],[-26,528,-4400,19560,-50688,79072,-74704,42360,-14080,2608,-240,8]],[[4368,-60060,324324,-885456,1319472,-1092168,496440,-119952,14448,-756,12],[-10920,160160,-926640,2724480,-4398240,3971520,-1985760,533120,-72240,4320,-80],[6552,-102960,641520,-2043360,3598560,-3574368,1985760,-599760,92880,-6480,144],[-936,15840,-106920,371520,-719712,794304,-496440,171360,-30960,2592,-72],[24,-440,3240,-12384,26656,-33096,23640,-9520,2064,-216,8]],[[8008,-90090,384384,-792792,842688,-462924,127680,-16632,896,-14],[-30030,360360,-1647360,3659040,-4213440,2525040,-766080,110880,-6720,120],[32032,-411840,2027520,-4878720,6128640,-4040064,1361920,-221760,15360,-320],[-10868,150480,-802560,2106720,-2911104,2132256,-808640,150480,-12160,304],[1056,-15840,92160,-266112,408576,-336672,145920,-31680,3072,-96],[-22,360,-2304,7392,-12768,12024,-6080,1584,-192,8]],[[11440,-102960,336336,-501072,356400,-118800,17520,-1008,16],[-60060,576576,-2018016,3237696,-2494800,907200,-147168,9408,-168],[100100,-1029600,3880800,-6745200,5670000,-2268000,408800,-29400,600],[-62920,696960,-2845920,5396160,-4989600,2217600,-449680,36960,-880],[14520,-174240,776160,-1618848,1663200,-831600,192720,-18480,528],[-1100,14400,-70560,163520,-189000,108000,-29200,3360,-120],[20,-288,1568,-4088,5400,-3600,1168,-168,8]],[[12870,-90090,216216,-218790,95040,-16830,1080,-18],[-90090,672672,-1729728,1884960,-887040,171360,-12096,224],[216216,-1729728,4790016,-5654880,2903040,-616896,48384,-1008],[-218790,1884960,-5654880,7282800,-4112640,971040,-85680,2040],[95040,-887040,2903040,-4112640,2580480,-685440,69120,-1920],[-16830,171360,-616896,971040,-685440,208080,-24480,816],[1080,-12096,48384,-85680,69120,-24480,3456,-144],[-18,224,-1008,2040,-1920,816,-144,8]],[[11440,-60060,100100,-62920,14520,-1100,20],[-102960,576576,-1029600,696960,-174240,14400,-288],[336336,-2018016,3880800,-2845920,776160,-70560,1568],[-501072,3237696,-6745200,5396160,-1618848,163520,-4088],[356400,-2494800,5670000,-4989600,1663200,-189000,5400],[-118800,907200,-2268000,2217600,-831600,108000,-3600],[17520,-147168,408800,-449680,192720,-29200,1168],[-1008,9408,-29400,36960,-18480,3360,-168],[16,-168,600,-880,528,-120,8]],[[8008,-30030,32032,-10868,1056,-22],[-90090,360360,-411840,150480,-15840,360],[384384,-1647360,2027520,-802560,92160,-2304],[-792792,3659040,-4878720,2106720,-266112,7392],[842688,-4213440,6128640,-2911104,408576,-12768],[-462924,2525040,-4040064,2132256,-336672,12024],[127680,-766080,1361920,-808640,145920,-6080],[-16632,110880,-221760,150480,-31680,1584],[896,-6720,15360,-12160,3072,-192],[-14,120,-320,304,-96,8]],[[4368,-10920,6552,-936,24],[-60060,160160,-102960,15840,-440],[324324,-926640,641520,-106920,3240],[-885456,2724480,-2043360,371520,-12384],[1319472,-4398240,3598560,-719712,26656],[-1092168,3971520,-3574368,794304,-33096],[496440,-1985760,1985760,-496440,23640],[-119952,533120,-599760,171360,-9520],[14448,-72240,92880,-30960,2064],[-756,4320,-6480,2592,-216],[12,-80,144,-72,8]],[[1820,-2730,728,-26],[-30030,48048,-13728,528],[200200,-343200,105600,-4400],[-699270,1290960,-430320,19560],[1393920,-2787840,1013760,-50688],[-1630860,3558240,-1423296,79072],[1120560,-2689344,1195264,-74704],[-444780,1186080,-593040,42360],[98560,-295680,168960,-14080],[-11410,39120,-26080,2608],[600,-2400,1920,-240],[-10,48,-48,8]],[[560,-420,28],[-10920,8736,-624],[88088,-75504,5808],[-383240,353760,-29480],[986040,-986040,89640],[-1554960,1696320,-169632],[1517040,-1820448,202272],[-910224,1213632,-151704],[329840,-494760,70680],[-69720,119520,-19920],[8040,-16080,3216],[-440,1056,-264],[8,-24,8]],[[120,-30],[-2730,728],[26208,-7488],[-138996,42768],[448800,-149600],[-919710,334440],[1215360,-486144],[-1037304,461024],[567168,-283584],[-195090,111480],[40800,-27200],[-4860,3888],[288,-288],[-6,8]],[[16],[-420],[4732],[-30056],[119064],[-308044],[531540],[-616176],[479248],[-248052],[84012],[-18040],[2312],[-156],[4]],[[1],[-30],[392],[-2938],[14016],[-44726],[97880],[-148626],[157184],[-115598],[58728],[-20330],[4672],[-678],[56],[-2]]], w11 := [[[0,-2,58,-730,5250,-23938,72730,-151034,217090,-217090,151034,-72730,23938,-5250,730,-58,2]],[[0,-30,756,-8138,49128,-183942,447260,-721458,778224,-561134,268356,-83610,16376,-1878,108,-2]],[[0,-210,4550,-41340,206052,-620510,1176570,-1427400,1110200,-549066,169230,-31220,3180,-150,2],[0,56,-1300,12720,-68684,225640,-470628,634400,-555100,313752,-112820,24976,-3180,200,-4]],[[0,-910,16744,-126412,509960,-1204170,1723920,-1510152,804496,-255430,46360,-4420,184,-2],[0,728,-14352,116688,-509960,1313640,-2068704,2013536,-1206744,437880,-92720,10608,-552,8],[0,-52,1104,-9724,46360,-131364,229856,-251692,172392,-72980,18544,-2652,184,-4]],[[0,-2730,42042,-258830,824670,-1479060,1534260,-920556,313740,-58310,5430,-210,2],[0,4368,-72072,477840,-1649340,3227040,-3682224,2454816,-941220,199920,-21720,1008,-12],[0,-1248,22176,-159280,599760,-1290816,1636544,-1227408,537840,-133280,17376,-1008,16],[0,48,-924,7240,-29988,71712,-102284,87672,-44820,13328,-2172,168,-4]],[[0,-6006,76076,-373230,910800,-1191036,848232,-324828,64400,-6090,228,-2],[0,16016,-217360,1148400,-3036000,4331040,-3392928,1443680,-322000,34800,-1520,16],[0,-10296,150480,-861300,2484000,-3897936,3392928,-1624140,414000,-52200,2736,-36],[0,1584,-25080,156600,-496800,866208,-848232,464040,-138000,20880,-1368,24],[0,-44,760,-5220,18400,-36092,40392,-25780,9200,-1740,152,-4]],[[0,-10010,102102,-387816,696696,-629244,286020,-63336,6328,-238,2],[0,40040,-437580,1789920,-3483480,3432240,-1716120,422240,-47460,2040,-20],[0,-45760,538560,-2386560,5066880,-5491584,3050880,-844480,108480,-5440,64],[0,16720,-213180,1030560,-2406768,2898336,-1811460,573040,-85880,5168,-76],[0,-1760,24480,-130176,337792,-457632,326880,-120640,21696,-1632,32],[0,40,-612,3616,-10556,16344,-13620,6032,-1356,136,-4]],[[0,-12870,102960,-291720,365904,-211860,55440,-6120,240,-2],[0,72072,-617760,1884960,-2561328,1617840,-465696,57120,-2520,24],[0,-128700,1188000,-3927000,5821200,-4044600,1293600,-178500,9000,-100],[0,87120,-871200,3141600,-5122656,3954720,-1422960,224400,-13200,176],[0,-21780,237600,-942480,1707552,-1483020,609840,-112200,7920,-132],[0,1800,-21600,95200,-194040,192600,-92400,20400,-1800,40],[0,-36,480,-2380,5544,-6420,3696,-1020,120,-4]],[[0,-12870,78078,-157014,127710,-42570,5490,-234,2],[0,96096,-624624,1352736,-1191960,433440,-61488,2912,-28],[0,-247104,1729728,-4058208,3900960,-1560384,245952,-13104,144],[0,269280,-2042040,5226480,-5526360,2456160,-435540,26520,-340],[0,-126720,1048320,-2951424,3467520,-1733760,351360,-24960,384],[0,24480,-222768,696864,-921060,526320,-124440,10608,-204],[0,-1728,17472,-61488,92880,-61920,17568,-1872,48],[0,32,-364,1464,-2580,2064,-732,104,-4]],[[0,-10010,44044,-58630,27720,-4510,220,-2],[0,96096,-453024,649440,-332640,59040,-3168,32],[0,-336336,1707552,-2651880,1481760,-289296,17248,-196],[0,539616,-2967888,5028240,-3090528,670432,-44968,584],[0,-415800,2494800,-4649400,3175200,-774900,59400,-900],[0,151200,-997920,2066400,-1587600,442800,-39600,720],[0,-24528,179872,-419020,367920,-119720,12848,-292],[0,1568,-12936,34440,-35280,13776,-1848,56],[0,-28,264,-820,1008,-492,88,-4]],[[0,-6006,18018,-14300,3300,-198,2],[0,72072,-231660,198000,-49500,3240,-36],[0,-329472,1140480,-1056000,288000,-20736,256],[0,731808,-2744280,2772000,-831600,66528,-924],[0,-842688,3447360,-3830400,1276800,-114912,1824],[0,505008,-2272536,2805600,-1052100,108216,-2004],[0,-153216,766080,-1064000,456000,-54720,1216],[0,22176,-124740,198000,-99000,14256,-396],[0,-1344,8640,-16000,9600,-1728,64],[0,24,-180,400,-300,72,-4]],[[0,-2730,5096,-2028,168,-2],[0,40040,-80080,34320,-3080,40],[0,-231660,498960,-231660,22680,-324],[0,681120,-1589280,804960,-86688,1376],[0,-1099560,2798880,-1559376,186592,-3332],[0,992880,-2780064,1720992,-231672,4728],[0,-496440,1544480,-1075620,165480,-3940],[0,133280,-466480,371280,-66640,1904],[0,-18060,72240,-67080,14448,-516],[0,1080,-5040,5616,-1512,72],[0,-20,112,-156,56,-4]],[[0,-910,910,-130,2],[0,16016,-17160,2640,-44],[0,-114400,132000,-22000,400],[0,430320,-537900,97800,-1956],[0,-929280,1267200,-253440,5632],[0,1186080,-1779120,395360,-9884],[0,-896448,1494080,-373520,10672],[0,395360,-741300,211800,-7060],[0,-98560,211200,-70400,2816],[0,13040,-32600,13040,-652],[0,-800,2400,-1200,80],[0,16,-60,40,-4]],[[0,-210,84,-2],[0,4368,-1872,48],[0,-37752,17424,-484],[0,176880,-88440,2680],[0,-493020,268920,-8964],[0,848160,-508896,18848],[0,-910224,606816,-25284],[0,606816,-455112,21672],[0,-247380,212040,-11780],[0,59760,-59760,3984],[0,-8040,9648,-804],[0,528,-792,88],[0,-12,24,-4]],[[0,-30,2],[0,728,-52],[0,-7488,576],[0,42768,-3564],[0,-149600,13600],[0,334440,-33444],[0,-486144,54016],[0,461024,-57628],[0,-283584,40512],[0,111480,-18580],[0,-27200,5440],[0,3888,-972],[0,-288,96],[0,8,-4]],[[0,-2],[0,56],[0,-676],[0,4624],[0,-19844],[0,56008],[0,-106308],[0,136928],[0,-119812],[0,70872],[0,-28004],[0,7216],[0,-1156],[0,104],[0,-4]]] }

private lemma dpRun_16_eq : dpRun 16 = dpRunVal_16 := by
  change dpStep (dpRun 15) = _
  rw [dpRun_15_eq]; decide

private def dpTotalVal_0 : List (List (List ℤ)) :=
  [[[1]]]

private lemma dpTotal_0_eq : dpTotal 0 = dpTotalVal_0 := by decide

private def dpTotalVal_1 : List (List (List ℤ)) :=
  [[[1]],[[1]]]

private lemma dpTotal_1_eq : dpTotal 1 = dpTotalVal_1 := by decide

private def dpTotalVal_2 : List (List (List ℤ)) :=
  [[[1,-2]],[[2]],[[1],[-2]]]

private lemma dpTotal_2_eq : dpTotal 2 = dpTotalVal_2 := by decide

private def dpTotalVal_3 : List (List (List ℤ)) :=
  [[[1,-4,2]],[[3,-4]],[[3],[-4]],[[1],[-4],[2]]]

private lemma dpTotal_3_eq : dpTotal 3 = dpTotalVal_3 := by decide

private def dpTotalVal_4 : List (List (List ℤ)) :=
  [[[1,-6,8,-2]],[[4,-12,4]],[[6,-6],[-6,8]],[[4],[-12],[4]],[[1],[-6],[8],[-2]]]

private lemma dpTotal_4_eq : dpTotal 4 = dpTotalVal_4 := by decide

private def dpTotalVal_5 : List (List (List ℤ)) :=
  [[[1,-8,18,-12,2]],[[5,-24,24,-4]],[[10,-24,6],[-8,24,-8]],[[10,-8],[-24,24],[6,-8]],[[5],[-24],[24],[-4]],[[1],[-8],[18],[-12],[2]]]

private lemma dpTotal_5_eq : dpTotal 5 = dpTotalVal_5 := by
  dsimp only [dpTotal]; rw [dpRun_4_eq]; decide

private def dpTotalVal_6 : List (List (List ℤ)) :=
  [[[1,-10,32,-38,16,-2]],[[6,-40,72,-36,4]],[[15,-60,48,-6],[-10,48,-48,8]],[[20,-40,8],[-40,96,-24],[8,-24,8]],[[15,-10],[-60,48],[48,-48],[-6,8]],[[6],[-40],[72],[-36],[4]],[[1],[-10],[32],[-38],[16],[-2]]]

private lemma dpTotal_6_eq : dpTotal 6 = dpTotalVal_6 := by
  have h : dpRun 5 = dpStep (dpRunVal_4) := by
    change dpStep (dpRun 4) = _; rw [dpRun_4_eq]
  dsimp only [dpTotal]; rw [h]; decide

private def dpTotalVal_7 : List (List (List ℤ)) :=
  [[[1,-12,50,-88,66,-20,2]],[[7,-60,160,-152,48,-4]],[[21,-120,180,-72,6],[-12,80,-144,72,-8]],[[35,-120,80,-8],[-60,240,-192,24],[10,-48,48,-8]],[[35,-60,10],[-120,240,-48],[80,-192,48],[-8,24,-8]],[[21,-12],[-120,80],[180,-144],[-72,72],[6,-8]],[[7],[-60],[160],[-152],[48],[-4]],[[1],[-12],[50],[-88],[66],[-20],[2]]]

private lemma dpTotal_7_eq : dpTotal 7 = dpTotalVal_7 := by
  have h : dpRun 6 = dpStep (dpStep (dpRunVal_4)) := by
    change dpStep (dpStep (dpRun 4)) = _; rw [dpRun_4_eq]
  dsimp only [dpTotal]; rw [h]; decide

private def dpTotalVal_8 : List (List (List ℤ)) :=
  [[[1,-14,72,-170,192,-102,24,-2]],[[8,-84,300,-440,264,-60,4]],[[28,-210,480,-380,96,-6],[-14,120,-320,304,-96,8]],[[56,-280,360,-120,8],[-84,480,-720,288,-24],[12,-80,144,-72,8]],[[70,-210,120,-10],[-210,720,-480,48],[120,-480,384,-48],[-10,48,-48,8]],[[56,-84,12],[-280,480,-80],[360,-720,144],[-120,288,-72],[8,-24,8]],[[28,-14],[-210,120],[480,-320],[-380,304],[96,-96],[-6,8]],[[8],[-84],[300],[-440],[264],[-60],[4]],[[1],[-14],[72],[-170],[192],[-102],[24],[-2]]]

private lemma dpTotal_8_eq : dpTotal 8 = dpTotalVal_8 := by
  dsimp only [dpTotal]; rw [dpRun_7_eq]; decide

private def dpTotalVal_9 : List (List (List ℤ)) :=
  [[[1,-16,98,-292,450,-360,146,-28,2]],[[9,-112,504,-1020,960,-408,72,-4]],[[36,-336,1050,-1320,660,-120,6],[-16,168,-600,880,-528,120,-8]],[[84,-560,1120,-760,160,-8],[-112,840,-1920,1520,-384,24],[14,-120,320,-304,96,-8]],[[126,-560,630,-180,10],[-336,1680,-2160,720,-48],[168,-960,1440,-576,48],[-12,80,-144,72,-8]],[[126,-336,168,-12],[-560,1680,-960,80],[630,-2160,1440,-144],[-180,720,-576,72],[10,-48,48,-8]],[[84,-112,14],[-560,840,-120],[1120,-1920,320],[-760,1520,-304],[160,-384,96],[-8,24,-8]],[[36,-16],[-336,168],[1050,-600],[-1320,880],[660,-528],[-120,120],[6,-8]],[[9],[-112],[504],[-1020],[960],[-408],[72],[-4]],[[1],[-16],[98],[-292],[450],[-360],[146],[-28],[2]]]

private lemma dpTotal_9_eq : dpTotal 9 = dpTotalVal_9 := by
  have h : dpRun 8 = dpStep (dpRunVal_7) := by
    change dpStep (dpRun 7) = _; rw [dpRun_7_eq]
  dsimp only [dpTotal]; rw [h]; decide

private def dpTotalVal_10 : List (List (List ℤ)) :=
  [[[1,-18,128,-462,912,-1002,608,-198,32,-2]],[[10,-144,784,-2044,2700,-1800,584,-84,4]],[[45,-504,2016,-3570,2880,-1020,144,-6],[-18,224,-1008,2040,-1920,816,-144,8]],[[120,-1008,2800,-3080,1320,-200,8],[-144,1344,-4200,5280,-2640,480,-24],[16,-168,600,-880,528,-120,8]],[[210,-1260,2240,-1330,240,-10],[-504,3360,-6720,4560,-960,48],[224,-1680,3840,-3040,768,-48],[-14,120,-320,304,-96,8]],[[252,-1008,1008,-252,12],[-1008,4480,-5040,1440,-80],[1008,-5040,6480,-2160,144],[-252,1440,-2160,864,-72],[12,-80,144,-72,8]],[[210,-504,224,-14],[-1260,3360,-1680,120],[2240,-6720,3840,-320],[-1330,4560,-3040,304],[240,-960,768,-96],[-10,48,-48,8]],[[120,-144,16],[-1008,1344,-168],[2800,-4200,600],[-3080,5280,-880],[1320,-2640,528],[-200,480,-120],[8,-24,8]],[[45,-18],[-504,224],[2016,-1008],[-3570,2040],[2880,-1920],[-1020,816],[144,-144],[-6,8]],[[10],[-144],[784],[-2044],[2700],[-1800],[584],[-84],[4]],[[1],[-18],[128],[-462],[912],[-1002],[608],[-198],[32],[-2]]]

private lemma dpTotal_10_eq : dpTotal 10 = dpTotalVal_10 := by
  have h : dpRun 9 = dpStep (dpStep (dpRunVal_7)) := by
    change dpStep (dpStep (dpRun 7)) = _; rw [dpRun_7_eq]
  dsimp only [dpTotal]; rw [h]; decide

private def dpTotalVal_11 : List (List (List ℤ)) :=
  [[[1,-20,162,-688,1666,-2364,1970,-952,258,-36,2]],[[11,-180,1152,-3696,6384,-6012,3040,-792,96,-4]],[[55,-720,3528,-8176,9450,-5400,1460,-168,6],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[165,-1680,6048,-9520,6720,-2040,240,-8],[-180,2016,-8064,14280,-11520,4080,-576,24],[18,-224,1008,-2040,1920,-816,144,-8]],[[330,-2520,6300,-6160,2310,-300,10],[-720,6048,-16800,18480,-7920,1200,-48],[288,-2688,8400,-10560,5280,-960,48],[-16,168,-600,880,-528,120,-8]],[[462,-2520,4032,-2128,336,-12],[-1680,10080,-17920,10640,-1920,80],[1512,-10080,20160,-13680,2880,-144],[-336,2520,-5760,4560,-1152,72],[14,-120,320,-304,96,-8]],[[462,-1680,1512,-336,14],[-2520,10080,-10080,2520,-120],[4032,-17920,20160,-5760,320],[-2128,10640,-13680,4560,-304],[336,-1920,2880,-1152,96],[-12,80,-144,72,-8]],[[330,-720,288,-16],[-2520,6048,-2688,168],[6300,-16800,8400,-600],[-6160,18480,-10560,880],[2310,-7920,5280,-528],[-300,1200,-960,120],[10,-48,48,-8]],[[165,-180,18],[-1680,2016,-224],[6048,-8064,1008],[-9520,14280,-2040],[6720,-11520,1920],[-2040,4080,-816],[240,-576,144],[-8,24,-8]],[[55,-20],[-720,288],[3528,-1568],[-8176,4088],[9450,-5400],[-5400,3600],[1460,-1168],[-168,168],[6,-8]],[[11],[-180],[1152],[-3696],[6384],[-6012],[3040],[-792],[96],[-4]],[[1],[-20],[162],[-688],[1666],[-2364],[1970],[-952],[258],[-36],[2]]]

private lemma dpTotal_11_eq : dpTotal 11 = dpTotalVal_11 := by
  dsimp only [dpTotal]; rw [dpRun_10_eq]; decide

private def dpTotalVal_12 : List (List (List ℤ)) :=
  [[[1,-22,200,-978,2816,-4942,5336,-3530,1408,-326,40,-2]],[[12,-220,1620,-6192,13328,-16548,11820,-4760,1032,-108,4]],[[66,-990,5760,-16632,25536,-21042,9120,-1980,192,-6],[-22,360,-2304,7392,-12768,12024,-6080,1584,-192,8]],[[220,-2640,11760,-24528,25200,-12600,2920,-280,8],[-220,2880,-14112,32704,-37800,21600,-5840,672,-24],[20,-288,1568,-4088,5400,-3600,1168,-168,8]],[[495,-4620,15120,-21420,13440,-3570,360,-10],[-990,10080,-36288,57120,-40320,12240,-1440,48],[360,-4032,16128,-28560,23040,-8160,1152,-48],[-18,224,-1008,2040,-1920,816,-144,8]],[[792,-5544,12600,-11088,3696,-420,12],[-2640,20160,-50400,49280,-18480,2400,-80],[2160,-18144,50400,-55440,23760,-3600,144],[-432,4032,-12600,15840,-7920,1440,-72],[16,-168,600,-880,528,-120,8]],[[924,-4620,6720,-3192,448,-14],[-4620,25200,-40320,21280,-3360,120],[6720,-40320,71680,-42560,7680,-320],[-3192,21280,-42560,28880,-6080,304],[448,-3360,7680,-6080,1536,-96],[-14,120,-320,304,-96,8]],[[792,-2640,2160,-432,16],[-5544,20160,-18144,4032,-168],[12600,-50400,50400,-12600,600],[-11088,49280,-55440,15840,-880],[3696,-18480,23760,-7920,528],[-420,2400,-3600,1440,-120],[12,-80,144,-72,8]],[[495,-990,360,-18],[-4620,10080,-4032,224],[15120,-36288,16128,-1008],[-21420,57120,-28560,2040],[13440,-40320,23040,-1920],[-3570,12240,-8160,816],[360,-1440,1152,-144],[-10,48,-48,8]],[[220,-220,20],[-2640,2880,-288],[11760,-14112,1568],[-24528,32704,-4088],[25200,-37800,5400],[-12600,21600,-3600],[2920,-5840,1168],[-280,672,-168],[8,-24,8]],[[66,-22],[-990,360],[5760,-2304],[-16632,7392],[25536,-12768],[-21042,12024],[9120,-6080],[-1980,1584],[192,-192],[-6,8]],[[12],[-220],[1620],[-6192],[13328],[-16548],[11820],[-4760],[1032],[-108],[4]],[[1],[-22],[200],[-978],[2816],[-4942],[5336],[-3530],[1408],[-326],[40],[-2]]]

private lemma dpTotal_12_eq : dpTotal 12 = dpTotalVal_12 := by
  have h : dpRun 11 = dpStep (dpRunVal_10) := by
    change dpStep (dpRun 10) = _; rw [dpRun_10_eq]
  dsimp only [dpTotal]; rw [h]; decide

private def dpTotalVal_13 : List (List (List ℤ)) :=
  [[[1,-24,242,-1340,4482,-9424,12642,-10836,5890,-1992,402,-44,2]],[[13,-264,2200,-9780,25344,-39536,37352,-21180,7040,-1304,120,-4]],[[78,-1320,8910,-30960,59976,-66192,41370,-14280,2580,-216,6],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8]],[[286,-3960,21120,-55440,76608,-56112,21280,-3960,320,-8],[-264,3960,-23040,66528,-102144,84168,-36480,7920,-768,24],[22,-360,2304,-7392,12768,-12024,6080,-1584,192,-8]],[[715,-7920,32340,-61320,56700,-25200,5110,-420,10],[-1320,15840,-70560,147168,-151200,75600,-17520,1680,-48],[440,-5760,28224,-65408,75600,-43200,11680,-1344,48],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[1287,-11088,33264,-42840,24192,-5712,504,-12],[-3960,36960,-120960,171360,-107520,28560,-2880,80],[2970,-30240,108864,-171360,120960,-36720,4320,-144],[-540,6048,-24192,42840,-34560,12240,-1728,72],[18,-224,1008,-2040,1920,-816,144,-8]],[[1716,-11088,23100,-18480,5544,-560,14],[-7920,55440,-126000,110880,-36960,4200,-120],[10560,-80640,201600,-197120,73920,-9600,320],[-4560,38304,-106400,117040,-50160,7600,-304],[576,-5376,16800,-21120,10560,-1920,96],[-16,168,-600,880,-528,120,-8]],[[1716,-7920,10560,-4560,576,-16],[-11088,55440,-80640,38304,-5376,168],[23100,-126000,201600,-106400,16800,-600],[-18480,110880,-197120,117040,-21120,880],[5544,-36960,73920,-50160,10560,-528],[-560,4200,-9600,7600,-1920,120],[14,-120,320,-304,96,-8]],[[1287,-3960,2970,-540,18],[-11088,36960,-30240,6048,-224],[33264,-120960,108864,-24192,1008],[-42840,171360,-171360,42840,-2040],[24192,-107520,120960,-34560,1920],[-5712,28560,-36720,12240,-816],[504,-2880,4320,-1728,144],[-12,80,-144,72,-8]],[[715,-1320,440,-20],[-7920,15840,-5760,288],[32340,-70560,28224,-1568],[-61320,147168,-65408,4088],[56700,-151200,75600,-5400],[-25200,75600,-43200,3600],[5110,-17520,11680,-1168],[-420,1680,-1344,168],[10,-48,48,-8]],[[286,-264,22],[-3960,3960,-360],[21120,-23040,2304],[-55440,66528,-7392],[76608,-102144,12768],[-56112,84168,-12024],[21280,-36480,6080],[-3960,7920,-1584],[320,-768,192],[-8,24,-8]],[[78,-24],[-1320,440],[8910,-3240],[-30960,12384],[59976,-26656],[-66192,33096],[41370,-23640],[-14280,9520],[2580,-2064],[-216,216],[6,-8]],[[13],[-264],[2200],[-9780],[25344],[-39536],[37352],[-21180],[7040],[-1304],[120],[-4]],[[1],[-24],[242],[-1340],[4482],[-9424],[12642],[-10836],[5890],[-1992],[402],[-44],[2]]]

private lemma dpTotal_13_eq : dpTotal 13 = dpTotalVal_13 := by
  have h : dpRun 12 = dpStep (dpStep (dpRunVal_10)) := by
    change dpStep (dpStep (dpRun 10)) = _; rw [dpRun_10_eq]
  dsimp only [dpTotal]; rw [h]; decide

private def dpTotalVal_14 : List (List (List ℤ)) :=
  [[[1,-26,288,-1782,6800,-16722,27008,-28814,20256,-9290,2720,-486,48,-2]],[[14,-312,2904,-14740,44820,-84816,101136,-75852,35340,-9960,1608,-132,4]],[[91,-1716,13200,-53790,126720,-177912,149408,-74130,21120,-3260,240,-6],[-26,528,-4400,19560,-50688,79072,-74704,42360,-14080,2608,-240,8]],[[364,-5720,35640,-113520,199920,-198576,110320,-33320,5160,-360,8],[-312,5280,-35640,123840,-239904,264768,-165480,57120,-10320,864,-24],[24,-440,3240,-12384,26656,-33096,23640,-9520,2064,-216,8]],[[1001,-12870,63360,-152460,191520,-126252,42560,-6930,480,-10],[-1716,23760,-126720,332640,-459648,336672,-127680,23760,-1920,48],[528,-7920,46080,-133056,204288,-168336,72960,-15840,1536,-48],[-22,360,-2304,7392,-12768,12024,-6080,1584,-192,8]],[[2002,-20592,77616,-134904,113400,-45360,8176,-588,12],[-5720,63360,-258720,490560,-453600,201600,-40880,3360,-80],[3960,-47520,211680,-441504,453600,-226800,52560,-5040,144],[-660,8640,-42336,98112,-113400,64800,-17520,2016,-72],[20,-288,1568,-4088,5400,-3600,1168,-168,8]],[[3003,-24024,66528,-78540,40320,-8568,672,-14],[-12870,110880,-332640,428400,-241920,57120,-5040,120],[15840,-147840,483840,-685440,430080,-114240,11520,-320],[-6270,63840,-229824,361760,-255360,77520,-9120,304],[720,-8064,32256,-57120,46080,-16320,2304,-96],[-18,224,-1008,2040,-1920,816,-144,8]],[[3432,-20592,39600,-29040,7920,-720,16],[-20592,133056,-277200,221760,-66528,6720,-168],[39600,-277200,630000,-554400,184800,-21000,600],[-29040,221760,-554400,542080,-203280,26400,-880],[7920,-66528,184800,-203280,87120,-13200,528],[-720,6720,-21000,26400,-13200,2400,-120],[16,-168,600,-880,528,-120,8]],[[3003,-12870,15840,-6270,720,-18],[-24024,110880,-147840,63840,-8064,224],[66528,-332640,483840,-229824,32256,-1008],[-78540,428400,-685440,361760,-57120,2040],[40320,-241920,430080,-255360,46080,-1920],[-8568,57120,-114240,77520,-16320,816],[672,-5040,11520,-9120,2304,-144],[-14,120,-320,304,-96,8]],[[2002,-5720,3960,-660,20],[-20592,63360,-47520,8640,-288],[77616,-258720,211680,-42336,1568],[-134904,490560,-441504,98112,-4088],[113400,-453600,453600,-113400,5400],[-45360,201600,-226800,64800,-3600],[8176,-40880,52560,-17520,1168],[-588,3360,-5040,2016,-168],[12,-80,144,-72,8]],[[1001,-1716,528,-22],[-12870,23760,-7920,360],[63360,-126720,46080,-2304],[-152460,332640,-133056,7392],[191520,-459648,204288,-12768],[-126252,336672,-168336,12024],[42560,-127680,72960,-6080],[-6930,23760,-15840,1584],[480,-1920,1536,-192],[-10,48,-48,8]],[[364,-312,24],[-5720,5280,-440],[35640,-35640,3240],[-113520,123840,-12384],[199920,-239904,26656],[-198576,264768,-33096],[110320,-165480,23640],[-33320,57120,-9520],[5160,-10320,2064],[-360,864,-216],[8,-24,8]],[[91,-26],[-1716,528],[13200,-4400],[-53790,19560],[126720,-50688],[-177912,79072],[149408,-74704],[-74130,42360],[21120,-14080],[-3260,2608],[240,-240],[-6,8]],[[14],[-312],[2904],[-14740],[44820],[-84816],[101136],[-75852],[35340],[-9960],[1608],[-132],[4]],[[1],[-26],[288],[-1782],[6800],[-16722],[27008],[-28814],[20256],[-9290],[2720],[-486],[48],[-2]]]

private lemma dpTotal_14_eq : dpTotal 14 = dpTotalVal_14 := by
  dsimp only [dpTotal]; rw [dpRun_13_eq]; decide

private def dpTotalVal_15 : List (List (List ℤ)) :=
  [[[1,-28,338,-2312,9922,-28004,53154,-68464,59906,-35436,14002,-3608,578,-52,2]],[[15,-364,3744,-21384,74800,-167220,243072,-230512,141792,-55740,13600,-1944,144,-4]],[[105,-2184,18876,-88440,246510,-424080,455112,-303408,123690,-29880,4020,-264,6],[-28,624,-5808,29480,-89640,169632,-202272,151704,-70680,19920,-3216,264,-8]],[[455,-8008,57200,-215160,464640,-593040,448224,-197680,49280,-6520,400,-8],[-364,6864,-52800,215160,-506880,711648,-597632,296520,-84480,13040,-960,24],[26,-528,4400,-19560,50688,-79072,74704,-42360,14080,-2608,240,-8]],[[1365,-20020,115830,-340560,549780,-496440,248220,-66640,9030,-540,10],[-2184,34320,-213840,681120,-1199520,1191456,-661920,199920,-30960,2160,-48],[624,-10560,71280,-247680,479808,-529536,330960,-114240,20640,-1728,48],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8]],[[3003,-36036,164736,-365904,421344,-252504,76608,-11088,672,-12],[-8008,102960,-506880,1219680,-1532160,1010016,-340480,55440,-3840,80],[5148,-71280,380160,-997920,1378944,-1010016,383040,-71280,5760,-144],[-792,11880,-69120,199584,-306432,252504,-109440,23760,-2304,72],[22,-360,2304,-7392,12768,-12024,6080,-1584,192,-8]],[[5005,-48048,168168,-269808,207900,-75600,12264,-784,14],[-20020,205920,-776160,1349040,-1134000,453600,-81760,5880,-120],[22880,-253440,1034880,-1962240,1814400,-806400,163520,-13440,320],[-8360,100320,-446880,932064,-957600,478800,-110960,10640,-304],[880,-11520,56448,-130816,151200,-86400,23360,-2688,96],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[6435,-48048,123552,-134640,63360,-12240,864,-16],[-36036,288288,-798336,942480,-483840,102816,-8064,168],[64350,-554400,1663200,-2142000,1209600,-285600,25200,-600],[-43560,406560,-1330560,1884960,-1182720,314160,-31680,880],[10890,-110880,399168,-628320,443520,-134640,15840,-528],[-900,10080,-40320,71400,-57600,20400,-2880,120],[18,-224,1008,-2040,1920,-816,144,-8]],[[6435,-36036,64350,-43560,10890,-900,18],[-48048,288288,-554400,406560,-110880,10080,-224],[123552,-798336,1663200,-1330560,399168,-40320,1008],[-134640,942480,-2142000,1884960,-628320,71400,-2040],[63360,-483840,1209600,-1182720,443520,-57600,1920],[-12240,102816,-285600,314160,-134640,20400,-816],[864,-8064,25200,-31680,15840,-2880,144],[-16,168,-600,880,-528,120,-8]],[[5005,-20020,22880,-8360,880,-20],[-48048,205920,-253440,100320,-11520,288],[168168,-776160,1034880,-446880,56448,-1568],[-269808,1349040,-1962240,932064,-130816,4088],[207900,-1134000,1814400,-957600,151200,-5400],[-75600,453600,-806400,478800,-86400,3600],[12264,-81760,163520,-110960,23360,-1168],[-784,5880,-13440,10640,-2688,168],[14,-120,320,-304,96,-8]],[[3003,-8008,5148,-792,22],[-36036,102960,-71280,11880,-360],[164736,-506880,380160,-69120,2304],[-365904,1219680,-997920,199584,-7392],[421344,-1532160,1378944,-306432,12768],[-252504,1010016,-1010016,252504,-12024],[76608,-340480,383040,-109440,6080],[-11088,55440,-71280,23760,-1584],[672,-3840,5760,-2304,192],[-12,80,-144,72,-8]],[[1365,-2184,624,-24],[-20020,34320,-10560,440],[115830,-213840,71280,-3240],[-340560,681120,-247680,12384],[549780,-1199520,479808,-26656],[-496440,1191456,-529536,33096],[248220,-661920,330960,-23640],[-66640,199920,-114240,9520],[9030,-30960,20640,-2064],[-540,2160,-1728,216],[10,-48,48,-8]],[[455,-364,26],[-8008,6864,-528],[57200,-52800,4400],[-215160,215160,-19560],[464640,-506880,50688],[-593040,711648,-79072],[448224,-597632,74704],[-197680,296520,-42360],[49280,-84480,14080],[-6520,13040,-2608],[400,-960,240],[-8,24,-8]],[[105,-28],[-2184,624],[18876,-5808],[-88440,29480],[246510,-89640],[-424080,169632],[455112,-202272],[-303408,151704],[123690,-70680],[-29880,19920],[4020,-3216],[-264,264],[6,-8]],[[15],[-364],[3744],[-21384],[74800],[-167220],[243072],[-230512],[141792],[-55740],[13600],[-1944],[144],[-4]],[[1],[-28],[338],[-2312],[9922],[-28004],[53154],[-68464],[59906],[-35436],[14002],[-3608],[578],[-52],[2]]]

private lemma dpTotal_15_eq : dpTotal 15 = dpTotalVal_15 := by
  have h : dpRun 14 = dpStep (dpRunVal_13) := by
    change dpStep (dpRun 13) = _; rw [dpRun_13_eq]
  dsimp only [dpTotal]; rw [h]; decide

private def dpTotalVal_16 : List (List (List ℤ)) :=
  [[[1,-30,392,-2938,14016,-44726,97880,-148626,157184,-115598,58728,-20330,4672,-678,56,-2]],[[16,-420,4732,-30056,119064,-308044,531540,-616176,479248,-248052,84012,-18040,2312,-156,4]],[[120,-2730,26208,-138996,448800,-919710,1215360,-1037304,567168,-195090,40800,-4860,288,-6],[-30,728,-7488,42768,-149600,334440,-486144,461024,-283584,111480,-27200,3888,-288,8]],[[560,-10920,88088,-383240,986040,-1554960,1517040,-910224,329840,-69720,8040,-440,8],[-420,8736,-75504,353760,-986040,1696320,-1820448,1213632,-494760,119520,-16080,1056,-24],[28,-624,5808,-29480,89640,-169632,202272,-151704,70680,-19920,3216,-264,8]],[[1820,-30030,200200,-699270,1393920,-1630860,1120560,-444780,98560,-11410,600,-10],[-2730,48048,-343200,1290960,-2787840,3558240,-2689344,1186080,-295680,39120,-2400,48],[728,-13728,105600,-430320,1013760,-1423296,1195264,-593040,168960,-26080,1920,-48],[-26,528,-4400,19560,-50688,79072,-74704,42360,-14080,2608,-240,8]],[[4368,-60060,324324,-885456,1319472,-1092168,496440,-119952,14448,-756,12],[-10920,160160,-926640,2724480,-4398240,3971520,-1985760,533120,-72240,4320,-80],[6552,-102960,641520,-2043360,3598560,-3574368,1985760,-599760,92880,-6480,144],[-936,15840,-106920,371520,-719712,794304,-496440,171360,-30960,2592,-72],[24,-440,3240,-12384,26656,-33096,23640,-9520,2064,-216,8]],[[8008,-90090,384384,-792792,842688,-462924,127680,-16632,896,-14],[-30030,360360,-1647360,3659040,-4213440,2525040,-766080,110880,-6720,120],[32032,-411840,2027520,-4878720,6128640,-4040064,1361920,-221760,15360,-320],[-10868,150480,-802560,2106720,-2911104,2132256,-808640,150480,-12160,304],[1056,-15840,92160,-266112,408576,-336672,145920,-31680,3072,-96],[-22,360,-2304,7392,-12768,12024,-6080,1584,-192,8]],[[11440,-102960,336336,-501072,356400,-118800,17520,-1008,16],[-60060,576576,-2018016,3237696,-2494800,907200,-147168,9408,-168],[100100,-1029600,3880800,-6745200,5670000,-2268000,408800,-29400,600],[-62920,696960,-2845920,5396160,-4989600,2217600,-449680,36960,-880],[14520,-174240,776160,-1618848,1663200,-831600,192720,-18480,528],[-1100,14400,-70560,163520,-189000,108000,-29200,3360,-120],[20,-288,1568,-4088,5400,-3600,1168,-168,8]],[[12870,-90090,216216,-218790,95040,-16830,1080,-18],[-90090,672672,-1729728,1884960,-887040,171360,-12096,224],[216216,-1729728,4790016,-5654880,2903040,-616896,48384,-1008],[-218790,1884960,-5654880,7282800,-4112640,971040,-85680,2040],[95040,-887040,2903040,-4112640,2580480,-685440,69120,-1920],[-16830,171360,-616896,971040,-685440,208080,-24480,816],[1080,-12096,48384,-85680,69120,-24480,3456,-144],[-18,224,-1008,2040,-1920,816,-144,8]],[[11440,-60060,100100,-62920,14520,-1100,20],[-102960,576576,-1029600,696960,-174240,14400,-288],[336336,-2018016,3880800,-2845920,776160,-70560,1568],[-501072,3237696,-6745200,5396160,-1618848,163520,-4088],[356400,-2494800,5670000,-4989600,1663200,-189000,5400],[-118800,907200,-2268000,2217600,-831600,108000,-3600],[17520,-147168,408800,-449680,192720,-29200,1168],[-1008,9408,-29400,36960,-18480,3360,-168],[16,-168,600,-880,528,-120,8]],[[8008,-30030,32032,-10868,1056,-22],[-90090,360360,-411840,150480,-15840,360],[384384,-1647360,2027520,-802560,92160,-2304],[-792792,3659040,-4878720,2106720,-266112,7392],[842688,-4213440,6128640,-2911104,408576,-12768],[-462924,2525040,-4040064,2132256,-336672,12024],[127680,-766080,1361920,-808640,145920,-6080],[-16632,110880,-221760,150480,-31680,1584],[896,-6720,15360,-12160,3072,-192],[-14,120,-320,304,-96,8]],[[4368,-10920,6552,-936,24],[-60060,160160,-102960,15840,-440],[324324,-926640,641520,-106920,3240],[-885456,2724480,-2043360,371520,-12384],[1319472,-4398240,3598560,-719712,26656],[-1092168,3971520,-3574368,794304,-33096],[496440,-1985760,1985760,-496440,23640],[-119952,533120,-599760,171360,-9520],[14448,-72240,92880,-30960,2064],[-756,4320,-6480,2592,-216],[12,-80,144,-72,8]],[[1820,-2730,728,-26],[-30030,48048,-13728,528],[200200,-343200,105600,-4400],[-699270,1290960,-430320,19560],[1393920,-2787840,1013760,-50688],[-1630860,3558240,-1423296,79072],[1120560,-2689344,1195264,-74704],[-444780,1186080,-593040,42360],[98560,-295680,168960,-14080],[-11410,39120,-26080,2608],[600,-2400,1920,-240],[-10,48,-48,8]],[[560,-420,28],[-10920,8736,-624],[88088,-75504,5808],[-383240,353760,-29480],[986040,-986040,89640],[-1554960,1696320,-169632],[1517040,-1820448,202272],[-910224,1213632,-151704],[329840,-494760,70680],[-69720,119520,-19920],[8040,-16080,3216],[-440,1056,-264],[8,-24,8]],[[120,-30],[-2730,728],[26208,-7488],[-138996,42768],[448800,-149600],[-919710,334440],[1215360,-486144],[-1037304,461024],[567168,-283584],[-195090,111480],[40800,-27200],[-4860,3888],[288,-288],[-6,8]],[[16],[-420],[4732],[-30056],[119064],[-308044],[531540],[-616176],[479248],[-248052],[84012],[-18040],[2312],[-156],[4]],[[1],[-30],[392],[-2938],[14016],[-44726],[97880],[-148626],[157184],[-115598],[58728],[-20330],[4672],[-678],[56],[-2]]]

private lemma dpTotal_16_eq : dpTotal 16 = dpTotalVal_16 := by
  dsimp only [dpTotal]; rw [dpRun_15_eq]; decide

private def dpTotalVal_17 : List (List (List ℤ)) :=
  [[[1,-32,450,-3668,19266,-68664,170610,-299660,374274,-332688,209762,-93060,28610,-5928,786,-60,2]],[[17,-480,5880,-41132,182208,-536712,1076680,-1486260,1414656,-924784,411096,-121980,23360,-2712,168,-4]],[[136,-3360,35490,-210392,773916,-1848264,2923470,-3080880,2156616,-992208,294042,-54120,5780,-312,6],[-32,840,-9464,60112,-238128,616088,-1063080,1232352,-958496,496104,-168024,36080,-4624,312,-8]],[[680,-14560,131040,-648648,1944800,-3678840,4456320,-3457680,1701504,-520240,95200,-9720,480,-8],[-480,10920,-104832,555984,-1795200,3678840,-4861440,4149216,-2268672,780360,-163200,19440,-1152,24],[30,-728,7488,-42768,149600,-334440,486144,-461024,283584,-111480,27200,-3888,288,-8]],[[2380,-43680,330330,-1341340,3204630,-4664880,4171860,-2275560,742140,-139440,14070,-660,10],[-3360,65520,-528528,2299440,-5916240,9329760,-9102240,5461344,-1979040,418320,-48240,2640,-48],[840,-17472,151008,-707520,1972080,-3392640,3640896,-2427264,989520,-239040,32160,-2112,48],[-28,624,-5808,29480,-89640,169632,-202272,151704,-70680,19920,-3216,264,-8]],[[6188,-96096,600600,-1957956,3624192,-3914064,2465232,-889560,177408,-18256,840,-12],[-14560,240240,-1601600,5594160,-11151360,13046880,-8964480,3558240,-788480,91280,-4800,80],[8190,-144144,1029600,-3872880,8363520,-10674720,8068032,-3558240,887040,-117360,7200,-144],[-1092,20592,-158400,645480,-1520640,2134944,-1792896,889560,-253440,39120,-2880,72],[26,-528,4400,-19560,50688,-79072,74704,-42360,14080,-2608,240,-8]],[[12376,-160160,810810,-2066064,2858856,-2184336,910140,-199920,21672,-1008,14],[-43680,600600,-3243240,8854560,-13194720,10921680,-4964400,1199520,-144480,7560,-120],[43680,-640640,3706560,-10897920,17592960,-15886080,7943040,-2132480,288960,-17280,320],[-13832,217360,-1354320,4313760,-7596960,7545888,-4192160,1266160,-196080,13680,-304],[1248,-21120,142560,-495360,959616,-1059072,661920,-228480,41280,-3456,96],[-24,440,-3240,12384,-26656,33096,-23640,9520,-2064,216,-8]],[[19448,-205920,823680,-1585584,1564992,-793584,200640,-23760,1152,-16],[-96096,1081080,-4612608,9513504,-10112256,5555088,-1532160,199584,-10752,168],[150150,-1801800,8236800,-18295200,21067200,-12625200,3830400,-554400,33600,-600],[-88088,1132560,-5575680,13416480,-16853760,11110176,-3745280,609840,-42240,880],[18876,-261360,1393920,-3659040,5056128,-3703392,1404480,-261360,21120,-528],[-1320,19800,-115200,332640,-510720,420840,-182400,39600,-3840,120],[22,-360,2304,-7392,12768,-12024,6080,-1584,192,-8]],[[24310,-205920,630630,-876876,579150,-178200,24090,-1260,18],[-160160,1441440,-4708704,7015008,-4989600,1663200,-245280,14112,-224],[360360,-3459456,12108096,-19426176,14968800,-5443200,883008,-56448,1008],[-340340,3500640,-13194720,22933680,-19278000,7711200,-1389920,99960,-2040],[137280,-1520640,6209280,-11773440,10886400,-4838400,981120,-80640,1920],[-22440,269280,-1199520,2501856,-2570400,1285200,-297840,28560,-816],[1320,-17280,84672,-196224,226800,-129600,35040,-4032,144],[-20,288,-1568,4088,-5400,3600,-1168,168,-8]],[[24310,-160160,360360,-340340,137280,-22440,1320,-20],[-205920,1441440,-3459456,3500640,-1520640,269280,-17280,288],[630630,-4708704,12108096,-13194720,6209280,-1199520,84672,-1568],[-876876,7015008,-19426176,22933680,-11773440,2501856,-196224,4088],[579150,-4989600,14968800,-19278000,10886400,-2570400,226800,-5400],[-178200,1663200,-5443200,7711200,-4838400,1285200,-129600,3600],[24090,-245280,883008,-1389920,981120,-297840,35040,-1168],[-1260,14112,-56448,99960,-80640,28560,-4032,168],[18,-224,1008,-2040,1920,-816,144,-8]],[[19448,-96096,150150,-88088,18876,-1320,22],[-205920,1081080,-1801800,1132560,-261360,19800,-360],[823680,-4612608,8236800,-5575680,1393920,-115200,2304],[-1585584,9513504,-18295200,13416480,-3659040,332640,-7392],[1564992,-10112256,21067200,-16853760,5056128,-510720,12768],[-793584,5555088,-12625200,11110176,-3703392,420840,-12024],[200640,-1532160,3830400,-3745280,1404480,-182400,6080],[-23760,199584,-554400,609840,-261360,39600,-1584],[1152,-10752,33600,-42240,21120,-3840,192],[-16,168,-600,880,-528,120,-8]],[[12376,-43680,43680,-13832,1248,-24],[-160160,600600,-640640,217360,-21120,440],[810810,-3243240,3706560,-1354320,142560,-3240],[-2066064,8854560,-10897920,4313760,-495360,12384],[2858856,-13194720,17592960,-7596960,959616,-26656],[-2184336,10921680,-15886080,7545888,-1059072,33096],[910140,-4964400,7943040,-4192160,661920,-23640],[-199920,1199520,-2132480,1266160,-228480,9520],[21672,-144480,288960,-196080,41280,-2064],[-1008,7560,-17280,13680,-3456,216],[14,-120,320,-304,96,-8]],[[6188,-14560,8190,-1092,26],[-96096,240240,-144144,20592,-528],[600600,-1601600,1029600,-158400,4400],[-1957956,5594160,-3872880,645480,-19560],[3624192,-11151360,8363520,-1520640,50688],[-3914064,13046880,-10674720,2134944,-79072],[2465232,-8964480,8068032,-1792896,74704],[-889560,3558240,-3558240,889560,-42360],[177408,-788480,887040,-253440,14080],[-18256,91280,-117360,39120,-2608],[840,-4800,7200,-2880,240],[-12,80,-144,72,-8]],[[2380,-3360,840,-28],[-43680,65520,-17472,624],[330330,-528528,151008,-5808],[-1341340,2299440,-707520,29480],[3204630,-5916240,1972080,-89640],[-4664880,9329760,-3392640,169632],[4171860,-9102240,3640896,-202272],[-2275560,5461344,-2427264,151704],[742140,-1979040,989520,-70680],[-139440,418320,-239040,19920],[14070,-48240,32160,-3216],[-660,2640,-2112,264],[10,-48,48,-8]],[[680,-480,30],[-14560,10920,-728],[131040,-104832,7488],[-648648,555984,-42768],[1944800,-1795200,149600],[-3678840,3678840,-334440],[4456320,-4861440,486144],[-3457680,4149216,-461024],[1701504,-2268672,283584],[-520240,780360,-111480],[95200,-163200,27200],[-9720,19440,-3888],[480,-1152,288],[-8,24,-8]],[[136,-32],[-3360,840],[35490,-9464],[-210392,60112],[773916,-238128],[-1848264,616088],[2923470,-1063080],[-3080880,1232352],[2156616,-958496],[-992208,496104],[294042,-168024],[-54120,36080],[5780,-4624],[-312,312],[6,-8]],[[17],[-480],[5880],[-41132],[182208],[-536712],[1076680],[-1486260],[1414656],[-924784],[411096],[-121980],[23360],[-2712],[168],[-4]],[[1],[-32],[450],[-3668],[19266],[-68664],[170610],[-299660],[374274],[-332688],[209762],[-93060],[28610],[-5928],[786],[-60],[2]]]

private lemma dpTotal_17_eq : dpTotal 17 = dpTotalVal_17 := by
  dsimp only [dpTotal]; rw [dpRun_16_eq]; decide

private lemma computeA_0_eq : computeA 0 = 1 := by
  dsimp only [computeA]
  rw [show Le 0 = 0 from rfl, show Lo 0 = 0 from rfl, dpTotal_0_eq]
  decide

private lemma computeA_1_eq : computeA 1 = 1 := by
  dsimp only [computeA]
  rw [show Le 1 = 1 from rfl, show Lo 1 = 0 from rfl, dpTotal_1_eq, dpTotal_0_eq]
  decide

private lemma computeA_2_eq : computeA 2 = 2 := by
  dsimp only [computeA]
  rw [show Le 2 = 1 from rfl, show Lo 2 = 1 from rfl, dpTotal_1_eq]
  decide

private lemma computeA_3_eq : computeA 3 = 4 := by
  dsimp only [computeA]
  rw [show Le 3 = 2 from rfl, show Lo 3 = 1 from rfl, dpTotal_2_eq, dpTotal_1_eq]
  decide

private lemma computeA_4_eq : computeA 4 = 16 := by
  dsimp only [computeA]
  rw [show Le 4 = 2 from rfl, show Lo 4 = 2 from rfl, dpTotal_2_eq]
  decide

private lemma computeA_5_eq : computeA 5 = 44 := by
  dsimp only [computeA]
  rw [show Le 5 = 3 from rfl, show Lo 5 = 2 from rfl, dpTotal_3_eq, dpTotal_2_eq]
  decide

private lemma computeA_6_eq : computeA 6 = 200 := by
  dsimp only [computeA]
  rw [show Le 6 = 3 from rfl, show Lo 6 = 3 from rfl, dpTotal_3_eq]
  decide

private lemma computeA_7_eq : computeA 7 = 1288 := by
  dsimp only [computeA]
  rw [show Le 7 = 4 from rfl, show Lo 7 = 3 from rfl, dpTotal_4_eq, dpTotal_3_eq]
  decide

private lemma computeA_8_eq : computeA 8 = 9512 := by
  dsimp only [computeA]
  rw [show Le 8 = 4 from rfl, show Lo 8 = 4 from rfl, dpTotal_4_eq]
  decide

private lemma computeA_9_eq : computeA 9 = 78652 := by
  dsimp only [computeA]
  rw [show Le 9 = 5 from rfl, show Lo 9 = 4 from rfl, dpTotal_5_eq, dpTotal_4_eq]
  decide

private lemma computeA_10_eq : computeA 10 = 744360 := by
  dsimp only [computeA]
  rw [show Le 10 = 5 from rfl, show Lo 10 = 5 from rfl, dpTotal_5_eq]
  decide

private lemma computeA_11_eq : computeA 11 = 7867148 := by
  dsimp only [computeA]
  rw [show Le 11 = 6 from rfl, show Lo 11 = 5 from rfl, dpTotal_6_eq, dpTotal_5_eq]
  decide

private lemma computeA_12_eq : computeA 12 = 91310696 := by
  dsimp only [computeA]
  rw [show Le 12 = 6 from rfl, show Lo 12 = 6 from rfl, dpTotal_6_eq]
  decide

private lemma computeA_13_eq : computeA 13 = 1154292796 := by
  dsimp only [computeA]
  rw [show Le 13 = 7 from rfl, show Lo 13 = 6 from rfl, dpTotal_7_eq, dpTotal_6_eq]
  decide

private lemma computeA_14_eq : computeA 14 = 15784573160 := by
  dsimp only [computeA]
  rw [show Le 14 = 7 from rfl, show Lo 14 = 7 from rfl, dpTotal_7_eq]
  decide

private lemma computeA_15_eq : computeA 15 = 232050062524 := by
  dsimp only [computeA]
  rw [show Le 15 = 8 from rfl, show Lo 15 = 7 from rfl, dpTotal_8_eq, dpTotal_7_eq]
  decide

private lemma computeA_16_eq : computeA 16 = 3648471927912 := by
  dsimp only [computeA]
  rw [show Le 16 = 8 from rfl, show Lo 16 = 8 from rfl, dpTotal_8_eq]
  decide

private lemma computeA_17_eq : computeA 17 = 61080818510972 := by
  dsimp only [computeA]
  rw [show Le 17 = 9 from rfl, show Lo 17 = 8 from rfl, dpTotal_9_eq, dpTotal_8_eq]
  decide

private lemma computeA_18_eq : computeA 18 = 1084657970877416 := by
  dsimp only [computeA]
  rw [show Le 18 = 9 from rfl, show Lo 18 = 9 from rfl, dpTotal_9_eq]
  decide

private lemma computeA_19_eq : computeA 19 = 20361216987032284 := by
  dsimp only [computeA]
  rw [show Le 19 = 10 from rfl, show Lo 19 = 9 from rfl, dpTotal_10_eq, dpTotal_9_eq]
  decide

private lemma computeA_20_eq : computeA 20 = 402839381030339816 := by
  dsimp only [computeA]
  rw [show Le 20 = 10 from rfl, show Lo 20 = 10 from rfl, dpTotal_10_eq]
  decide

private lemma computeA_21_eq : computeA 21 = 8377409956454452732 := by
  dsimp only [computeA]
  rw [show Le 21 = 11 from rfl, show Lo 21 = 10 from rfl, dpTotal_11_eq, dpTotal_10_eq]
  decide

private lemma computeA_22_eq : computeA 22 = 182678001773062774632 := by
  dsimp only [computeA]
  rw [show Le 22 = 11 from rfl, show Lo 22 = 11 from rfl, dpTotal_11_eq]
  decide

private lemma computeA_23_eq : computeA 23 = 4167828820253946799580 := by
  dsimp only [computeA]
  rw [show Le 23 = 12 from rfl, show Lo 23 = 11 from rfl, dpTotal_12_eq, dpTotal_11_eq]
  decide

private lemma computeA_24_eq : computeA 24 = 99292137525499869150056 := by
  dsimp only [computeA]
  rw [show Le 24 = 12 from rfl, show Lo 24 = 12 from rfl, dpTotal_12_eq]
  decide

private lemma computeA_25_eq : computeA 25 = 2465527529988321926145148 := by
  dsimp only [computeA]
  rw [show Le 25 = 13 from rfl, show Lo 25 = 12 from rfl, dpTotal_13_eq, dpTotal_12_eq]
  decide

private lemma computeA_26_eq : computeA 26 = 63704271555280621107183848 := by
  dsimp only [computeA]
  rw [show Le 26 = 13 from rfl, show Lo 26 = 13 from rfl, dpTotal_13_eq]
  decide

private lemma computeA_27_eq : computeA 27 = 1710101405270323112159517916 := by
  dsimp only [computeA]
  rw [show Le 27 = 14 from rfl, show Lo 27 = 13 from rfl, dpTotal_14_eq, dpTotal_13_eq]
  decide

private lemma computeA_28_eq : computeA 28 = 47626790016894277708127056872 := by
  dsimp only [computeA]
  rw [show Le 28 = 14 from rfl, show Lo 28 = 14 from rfl, dpTotal_14_eq]
  decide

private lemma computeA_29_eq : computeA 29 = 1374305956375642411982698417148 := by
  dsimp only [computeA]
  rw [show Le 29 = 15 from rfl, show Lo 29 = 14 from rfl, dpTotal_15_eq, dpTotal_14_eq]
  decide

private lemma computeA_30_eq : computeA 30 = 41037883377351622121202567287912 := by
  dsimp only [computeA]
  rw [show Le 30 = 15 from rfl, show Lo 30 = 15 from rfl, dpTotal_15_eq]
  decide

private lemma computeA_31_eq : computeA 31 = 1266656031681902255259486481952476 := by
  dsimp only [computeA]
  rw [show Le 31 = 16 from rfl, show Lo 31 = 15 from rfl, dpTotal_16_eq, dpTotal_15_eq]
  decide

private lemma computeA_32_eq : computeA 32 = 40368253747693813222893788235646568 := by
  dsimp only [computeA]
  rw [show Le 32 = 16 from rfl, show Lo 32 = 16 from rfl, dpTotal_16_eq]
  decide

private lemma computeA_33_eq : computeA 33 = 1327068809196576138131488816314347644 := by
  dsimp only [computeA]
  rw [show Le 33 = 17 from rfl, show Lo 33 = 16 from rfl, dpTotal_17_eq, dpTotal_16_eq]
  decide

private def aTableExplicit : List ℤ :=
  [1, 1, 2, 4, 16, 44, 200, 1288, 9512, 78652, 744360, 7867148, 91310696, 1154292796, 15784573160, 232050062524, 3648471927912, 61080818510972, 1084657970877416, 20361216987032284, 402839381030339816, 8377409956454452732, 182678001773062774632, 4167828820253946799580, 99292137525499869150056, 2465527529988321926145148, 63704271555280621107183848, 1710101405270323112159517916, 47626790016894277708127056872, 1374305956375642411982698417148, 41037883377351622121202567287912, 1266656031681902255259486481952476, 40368253747693813222893788235646568, 1327068809196576138131488816314347644]

private lemma aTable_eq_explicit : aTable = aTableExplicit := by
  change [computeA 0, computeA 1, computeA 2, computeA 3, computeA 4, computeA 5, computeA 6, computeA 7, computeA 8, computeA 9, computeA 10, computeA 11, computeA 12, computeA 13, computeA 14, computeA 15, computeA 16, computeA 17, computeA 18, computeA 19, computeA 20, computeA 21, computeA 22, computeA 23, computeA 24, computeA 25, computeA 26, computeA 27, computeA 28, computeA 29, computeA 30, computeA 31, computeA 32, computeA 33] = aTableExplicit
  rw [computeA_0_eq, computeA_1_eq, computeA_2_eq, computeA_3_eq, computeA_4_eq, computeA_5_eq, computeA_6_eq, computeA_7_eq, computeA_8_eq, computeA_9_eq, computeA_10_eq, computeA_11_eq, computeA_12_eq, computeA_13_eq, computeA_14_eq, computeA_15_eq, computeA_16_eq, computeA_17_eq, computeA_18_eq, computeA_19_eq, computeA_20_eq, computeA_21_eq, computeA_22_eq, computeA_23_eq, computeA_24_eq, computeA_25_eq, computeA_26_eq, computeA_27_eq, computeA_28_eq, computeA_29_eq, computeA_30_eq, computeA_31_eq, computeA_32_eq, computeA_33_eq]
  rfl

set_option maxRecDepth 4096 in
private theorem all_nine_ok :
    (List.range 9).all (fun idx => recSum (idx + 1) == 0) = true := by
  unfold recSum; rw [aTable_eq_explicit]; decide


end OMA.P_oeis_a110128_R1_H3

theorem OMA.solution : OMA.R_oeis_a110128_R1.H3 := by
  intro n hn1 hn9
  rw [← OMA.P_oeis_a110128_R1_H3.recSum_eq n hn9]
  have hall := OMA.P_oeis_a110128_R1_H3.all_nine_ok
  rw [List.all_eq_true] at hall
  have h := hall (n - 1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq, show n - 1 + 1 = n by omega] at h
  exact h
