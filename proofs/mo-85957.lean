import OMAStatements.S_mo_85957
import Mathlib

open OMA.S_mo_85957

namespace MO85957

lemma accept_spec {G : Type} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (K : Fin t → Finset G) (d : Fin t → ℕ) (n : ℕ) (H : Finset G) (B : ℕ) :
    tableAccept K d n H B = true ↔
      ∃ l : List (Fin t), l.length ≤ n ∧ (l.map d).sum ≤ B ∧
        ∀ g ∈ H, (∀ i ∈ l, g ∈ K i) → g = 1 := by
  induction n generalizing H B with
  | zero =>
    simp [tableAccept, Finset.subset_iff]
  | succ n ih =>
    simp only [tableAccept, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨[], by simp, by simp, fun g hg _ => Finset.mem_singleton.mp (h hg)⟩
      · obtain ⟨l, hl, hc, hp⟩ := (ih _ _).mp h
        refine ⟨i :: l, by simpa using hl, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]
          omega
        · intro g hg hk
          exact hp g (Finset.mem_inter.mpr ⟨hg, hk i (by simp)⟩)
            (fun j hj => hk j (by simp [hj]))
    · rintro ⟨l, hl, hc, hp⟩
      cases l with
      | nil =>
        exact Or.inl (fun g hg => Finset.mem_singleton.mpr (hp g hg (by simp)))
      | cons i l =>
        simp only [List.length_cons] at hl
        simp only [List.map_cons, List.sum_cons] at hc
        refine Or.inr ⟨i, by omega, (ih _ _).mpr ⟨l, by omega, by omega, ?_⟩⟩
        intro g hg hk
        obtain ⟨hH, hK⟩ := Finset.mem_inter.mp hg
        apply hp g hH
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hK
        · exact hk j hj

lemma blocks_degree {G : Type} [Group G] {t : ℕ} (R : Fin t → Action G)
    (d : Fin t → ℕ) (hd : ∀ i, d i = (R i).degree) (l : List (Fin t)) :
    (Action.blocks R l).degree = (l.map d).sum := by
  induction l with
  | nil => exact Module.finrank_fin_fun ℂ
  | cons i l ih =>
    change Module.finrank ℂ ((R i).V × (Action.blocks R l).V) = d i + (l.map d).sum
    rw [Module.finrank_prod, hd i, ← ih]
    rfl

lemma blocks_kernel {G : Type} [Group G] {t : ℕ} (R : Fin t → Action G)
    (l : List (Fin t)) (g : G) :
    (Action.blocks R l).act g = 1 ↔ ∀ i ∈ l, (R i).act g = 1 := by
  induction l with
  | nil =>
    change (1 : G →* ((Action.empty (G := G)).V ≃ₗ[ℂ] (Action.empty (G := G)).V)) g = 1 ↔ _
    simp
  | cons i l ih =>
    change ((R i).act g).prodCongr ((Action.blocks R l).act g) = 1 ↔ _
    rw [List.forall_mem_cons, ← ih]
    constructor
    · intro h
      constructor
      · ext v
        exact congrArg (fun e : _ ≃ₗ[ℂ] _ => (e (v, 0)).1) h
      · ext v
        exact congrArg (fun e : _ ≃ₗ[ℂ] _ => (e (0, v)).2) h
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
      ext v <;> rfl

lemma equivalent_kernel {G : Type} [Group G] {A B : Action G}
    (e : A.V ≃ₗ[ℂ] B.V) (he : ∀ g v, e (A.act g v) = B.act g (e v)) (g : G) :
    A.act g = 1 ↔ B.act g = 1 := by
  constructor
  · intro h
    ext v
    obtain ⟨w, rfl⟩ := e.surjective v
    simpa [h] using (he g w).symm
  · intro h
    ext v
    apply e.injective
    simpa [h] using he g v

lemma faithful_criterion {G M : Type} [Group G] [Monoid M] (f : G →* M)
    (h : ∀ x, f x = 1 → x = 1) : Function.Injective f := by
  intro x y he
  have hh : f (x * y⁻¹) = 1 := by
    rw [map_mul, he, ← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.mp (h _ hh)

lemma cayley (G : Type) [Group G] (B : ℕ) :
    CayleyFeasible G B ↔ HasFaithfulAtMost G B := by
  classical
  constructor
  · rintro ⟨d, hd, M, h1, hm, hk⟩
    let m : G →* Matrix (Fin d) (Fin d) ℂ := { toFun := M, map_one' := h1, map_mul' := hm }
    let f : G →* Module.End ℂ (Fin d → ℂ) :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp m
    let e := LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin d → ℂ)
    let A : Action G :=
      { V := Fin d → ℂ
        add := inferInstance
        mod := inferInstance
        fd := inferInstance
        act := e.toMonoidHom.comp f.toHomUnits }
    refine ⟨A, ?_, ?_⟩
    · change Module.finrank ℂ (Fin d → ℂ) ≤ B
      rwa [Module.finrank_fin_fun]
    · apply faithful_criterion
      intro x hx
      apply hk x
      have hu : f.toHomUnits x = 1 := e.injective (hx.trans e.map_one.symm)
      have hf : f x = 1 := congrArg Units.val hu
      let E : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin d → ℂ) :=
        Matrix.toLinAlgEquiv'
      change E (M x) = 1 at hf
      exact E.injective (hf.trans E.map_one.symm)
  · rintro ⟨A, hA, hf⟩
    let m : G →* Module.End ℂ A.V :=
      { toFun := fun g => (A.act g).toLinearMap
        map_one' := by rw [map_one]; rfl
        map_mul' := by intro x y; rw [map_mul]; rfl }
    let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ A.V)
    let f := e.toMonoidHom.comp m
    refine ⟨A.degree, hA, f, f.map_one, f.map_mul, ?_⟩
    intro x hx
    apply hf
    apply LinearEquiv.toLinearMap_injective
    have hh : m x = m 1 := e.injective (hx.trans f.map_one.symm)
    exact hh

lemma card_half {G : Type} [Group G] [Fintype G] {J H : Subgroup G}
    (h : J ≤ H) (hne : J ≠ H) : 2 * Nat.card J ≤ Nat.card H := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let : Fintype H := Fintype.ofFinite H
  have hlt : Nat.card J < Nat.card H := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion h)
    · intro a b hab
      exact Subtype.ext (congrArg (fun z : H => (z : G)) hab)
    · intro hs
      apply hne
      refine le_antisymm h (fun x hx => ?_)
      obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
      have hh : (y : G) = x := congrArg Subtype.val hy
      exact hh ▸ y.property
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le h
  have h2 : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp_all
  rw [hk, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

lemma prune {G : Type} [Group G] [Fintype G] {t : ℕ}
    (R : Fin t → Action G) (d : Fin t → ℕ) (l : List (Fin t))
    (H : Subgroup G)
    (hf : ∀ g ∈ H, (∀ i ∈ l, (R i).act g = 1) → g = 1) :
    ∃ s : List (Fin t), 2 ^ s.length ≤ Nat.card H ∧ (s.map d).sum ≤ (l.map d).sum ∧
      ∀ g ∈ H, (∀ i ∈ s, (R i).act g = 1) → g = 1 := by
  classical
  induction l generalizing H with
  | nil =>
    exact ⟨[], by
      change 1 ≤ Nat.card H
      exact Nat.card_pos (α := H), le_rfl, hf⟩
  | cons i l ih =>
    let J := H ⊓ (R i).act.ker
    have hj : J ≤ H := inf_le_left
    have hh : ∀ g ∈ J, (∀ j ∈ l, (R j).act g = 1) → g = 1 := by
      intro g hg hg'
      apply hf g (hj hg)
      rw [List.forall_mem_cons]
      exact ⟨hg.2, hg'⟩
    obtain ⟨s, hs, hc, hp⟩ := ih J hh
    by_cases h : J = H
    · rw [h] at hs hp
      exact ⟨s, hs, by simp only [List.map_cons, List.sum_cons]; omega, hp⟩
    · refine ⟨i :: s, ?_, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        calc
          2 ^ s.length * 2 ≤ Nat.card J * 2 := Nat.mul_le_mul_right _ hs
          _ ≤ Nat.card H := by rw [mul_comm]; exact card_half hj h
      · simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add_left hc (d i)
      · intro g hg hg'
        rw [List.forall_mem_cons] at hg'
        exact hp g ⟨hg, hg'.1⟩ hg'.2

lemma certificates (t h : ℕ) : Nat.card (Certificate t h) ≤ (t+1)^h := by
  let f : Certificate t h → (Fin h → Option (Fin t)) := fun l i => l.val[i.val]?
  have hf : Function.Injective f := by
    intro l m he
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < h
    · exact congrFun he ⟨i, hi⟩
    · have h₁ : l.val.length ≤ i := by have := l.property; omega
      have h₂ : m.val.length ≤ i := by have := m.property; omega
      rw [List.getElem?_eq_none h₁, List.getElem?_eq_none h₂]
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective f hf

lemma unitary_trace (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hu : U.conjTranspose * U = 1) : U.trace = (d : ℂ) ↔ U = 1 := by
  constructor
  · intro ht
    have hc (i : Fin d) : ∑ k, Complex.normSq (U k i) = 1 := by
      have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i i) hu
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hh
      have aux (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
        rw [mul_comm]
        exact Complex.mul_conj z
      simp only [aux] at hh
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hh
    have hn (i : Fin d) : Complex.normSq (U i i) ≤ 1 := by
      rw [← hc i]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (U j i)) (Finset.mem_univ i)
    have hle (i : Fin d) : (U i i).re ≤ 1 := by
      have h := hn i
      rw [Complex.normSq_apply] at h
      by_contra! hh
      nlinarith [sq_nonneg (U i i).im, sq_nonneg ((U i i).re - 1)]
    have hs : ∑ i, (U i i).re = ∑ _i : Fin d, (1 : ℝ) := by
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re ht
    have hre (i : Fin d) : (U i i).re = 1 := by
      by_contra h
      have hl := lt_of_le_of_ne (hle i) h
      have hh : ∑ i, (U i i).re < ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hl⟩
      exact (ne_of_lt hh) hs
    have hdiag (i : Fin d) : U i i = 1 := by
      apply Complex.ext
      · simpa using hre i
      · have h := hn i
        rw [Complex.normSq_apply, hre i] at h
        simp only [Complex.one_im]
        nlinarith [sq_nonneg (U i i).im]
    ext i j
    by_cases hij : i = j
    · subst j
      simpa using hdiag i
    · rw [Matrix.one_apply_ne hij]
      have h := Finset.sum_erase_add Finset.univ (fun k => Complex.normSq (U k j))
        (Finset.mem_univ j)
      rw [hc j, hdiag j, Complex.normSq_one] at h
      have hz : ∑ k ∈ Finset.univ.erase j, Complex.normSq (U k j) = 0 := by linarith
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (U k j))).mp
          hz i (by simp [hij]))
  · rintro rfl
    simp

lemma faithful_lists (G : Type) [Group G] [Fintype G] [DecidableEq G] (t : ℕ)
    (R : Fin t → Action G) (hR : Decomposes R)
    (K : Fin t → Finset G) (d : Fin t → ℕ)
    (hK : ∀ i g, g ∈ K i ↔ (R i).act g = 1)
    (hd : ∀ i, d i = (R i).degree) (B : ℕ) :
    HasFaithfulAtMost G B ↔ ∃ l : List (Fin t), l.length ≤ (Fintype.card G).log2 ∧
        (l.map d).sum ≤ B ∧ ∀ g, (∀ i ∈ l, g ∈ K i) → g = 1 := by
  constructor
  · rintro ⟨A, hA, hf⟩
    obtain ⟨l, e, he⟩ := hR A
    have hc : (l.map d).sum ≤ B := by
      rw [← blocks_degree R d hd]
      change Module.finrank ℂ (Action.blocks R l).V ≤ B
      rw [← e.finrank_eq]
      exact hA
    have hk : ∀ g ∈ (⊤ : Subgroup G), (∀ i ∈ l, (R i).act g = 1) → g = 1 := by
      intro g _ hg
      apply hf
      rw [map_one]
      exact (equivalent_kernel e he g).mpr ((blocks_kernel R l g).mpr hg)
    obtain ⟨s, hs, hc', hp⟩ := prune R d l ⊤ hk
    have hs' : 2 ^ s.length ≤ Fintype.card G := by
      exact hs.trans (by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    refine ⟨s, (Nat.le_log2 (Fintype.card_ne_zero)).mpr hs', hc'.trans hc, ?_⟩
    exact fun g hg => hp g (Subgroup.mem_top g) (fun i hi => (hK i g).mp (hg i hi))
  · rintro ⟨l, _, hl, hk⟩
    refine ⟨Action.blocks R l, (blocks_degree R d hd l).le.trans hl, ?_⟩
    apply faithful_criterion
    intro g hg
    exact hk g (fun i hi => (hK i g).mpr ((blocks_kernel R l g).mp hg i hi))

end MO85957

theorem OMA.solution : type_of% @OMA.S_mo_85957.main := by
  refine ⟨fun G _ _ B => MO85957.cayley G B, ?_, MO85957.certificates, MO85957.unitary_trace⟩
  intro G _ _ _ t R hR K d hK hd B
  have h := MO85957.faithful_lists G t R hR K d hK hd B
  refine ⟨?_, h⟩
  rw [MO85957.accept_spec, h]
  simp
