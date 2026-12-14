import OMAStatements.S_oeis_a348567
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap

open OMA.S_oeis_a348567
open Module

namespace OMA.P_oeis_a348567

section GridAndLaplacian

lemma adjacent_symm {n : ℕ} {c d : Cell n} (h : Adjacent c d) : Adjacent d c := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma adjacent_ne {n : ℕ} {c d : Cell n} (h : Adjacent c d) : c ≠ d := by
  intro heq
  subst heq
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

lemma adjacent_quarterTurn {n : ℕ} (c d : Cell n) :
    Adjacent (quarterTurn c) (quarterTurn d) ↔ Adjacent c d := by
  rcases c with ⟨ci, cj⟩
  rcases d with ⟨di, dj⟩
  simp only [Adjacent, quarterTurn, Fin.val_rev, Fin.rev_inj]
  have hci : ci.val < n := ci.isLt
  have hdi : di.val < n := di.isLt
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact Or.inr ⟨h1, Or.inr (by omega)⟩
    · exact Or.inr ⟨h1, Or.inl (by omega)⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inl ⟨h1, Or.inr (by omega)⟩
    · exact Or.inl ⟨h1, Or.inl (by omega)⟩

lemma adjacent_reflect {n : ℕ} (c d : Cell n) :
    Adjacent (reflect c) (reflect d) ↔ Adjacent c d := by
  rcases c with ⟨ci, cj⟩
  rcases d with ⟨di, dj⟩
  simp only [Adjacent, reflect]
  tauto

def quarterTurnEquiv (n : ℕ) : Cell n ≃ Cell n where
  toFun := quarterTurn
  invFun c := (c.2.rev, c.1)
  left_inv c := by ext <;> simp [quarterTurn]
  right_inv c := by ext <;> simp [quarterTurn]

def reflectEquiv (n : ℕ) : Cell n ≃ Cell n where
  toFun := reflect
  invFun := reflect
  left_inv c := rfl
  right_inv c := rfl

def deg {n : ℕ} (c : Cell n) : ℕ :=
  (Finset.univ.filter (Adjacent c)).card

def degIn {n : ℕ} (T : Finset (Cell n)) (c : Cell n) : ℕ :=
  (T.filter (Adjacent c)).card

lemma degIn_le_deg {n : ℕ} (T : Finset (Cell n)) (c : Cell n) : degIn T c ≤ deg c :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))

lemma deg_le_four {n : ℕ} (c : Cell n) : deg c ≤ 4 := by
  classical
  let s : Finset (Cell n) :=
    ([ if h : 0 < c.1.val then some (⟨c.1.val - 1, by omega⟩, c.2) else none,
       if h : c.1.val + 1 < n then some (⟨c.1.val + 1, h⟩, c.2) else none,
       if h : 0 < c.2.val then some (c.1, ⟨c.2.val - 1, by omega⟩) else none,
       if h : c.2.val + 1 < n then some (c.1, ⟨c.2.val + 1, h⟩) else none ].filterMap id).toFinset
  have hsub : Finset.univ.filter (Adjacent c) ⊆ s := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rcases hd.2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have hc : c.2.val + 1 < n := by omega
      have hd_eq : d = (c.1, ⟨c.2.val + 1, hc⟩) := Prod.ext h1.symm (Fin.ext h2.symm)
      rw [hd_eq]
      simp [s, hc]
    · have hc : 0 < c.2.val := by omega
      have hd_eq : d = (c.1, ⟨c.2.val - 1, by omega⟩) :=
        Prod.ext h1.symm (Fin.ext (by dsimp; omega))
      rw [hd_eq]
      simp [s, hc]
    · have hc : c.1.val + 1 < n := by omega
      have hd_eq : d = (⟨c.1.val + 1, hc⟩, c.2) := Prod.ext (Fin.ext h2.symm) h1.symm
      rw [hd_eq]
      simp [s, hc]
    · have hc : 0 < c.1.val := by omega
      have hd_eq : d = (⟨c.1.val - 1, by omega⟩, c.2) :=
        Prod.ext (Fin.ext (by dsimp; omega)) h1.symm
      rw [hd_eq]
      simp [s, hc]
  calc deg c ≤ s.card := Finset.card_le_card hsub
    _ ≤ ([ if h : 0 < c.1.val then some (⟨c.1.val - 1, by omega⟩, c.2) else none,
           if h : c.1.val + 1 < n then some (⟨c.1.val + 1, h⟩, c.2) else none,
           if h : 0 < c.2.val then some (c.1, ⟨c.2.val - 1, by omega⟩) else none,
           if h : c.2.val + 1 < n then some (c.1, ⟨c.2.val + 1, h⟩) else none ].filterMap id).length :=
        List.toFinset_card_le _
    _ ≤ 4 := by
        refine le_trans (List.length_filterMap_le _ _) ?_
        simp

lemma degIn_le_four {n : ℕ} (T : Finset (Cell n)) (c : Cell n) : degIn T c ≤ 4 :=
  (degIn_le_deg T c).trans (deg_le_four c)

lemma degIn_erase_mem {n : ℕ} {T : Finset (Cell n)} {x c : Cell n} (hxT : x ∈ T) :
    degIn T c = degIn (T.erase x) c + if Adjacent c x then 1 else 0 := by
  classical
  unfold degIn
  by_cases hAdj : Adjacent c x
  · have hxmem : x ∈ T.filter (Adjacent c) := Finset.mem_filter.mpr ⟨hxT, hAdj⟩
    rw [Finset.filter_erase, if_pos hAdj, Finset.card_erase_add_one hxmem]
  · have hxnot : x ∉ T.filter (Adjacent c) := by simp [hAdj]
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hxnot, if_neg hAdj, add_zero]

lemma sum_adjacent_eq {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Cell n → R) (c : Cell n) :
    (∑ d : Cell n, if Adjacent c d then f d else 0) =
      (if h : 0 < c.1.val then f (⟨c.1.val - 1, by omega⟩, c.2) else 0) +
      (if h : c.1.val + 1 < n then f (⟨c.1.val + 1, h⟩, c.2) else 0) +
      (if h : 0 < c.2.val then f (c.1, ⟨c.2.val - 1, by omega⟩) else 0) +
      (if h : c.2.val + 1 < n then f (c.1, ⟨c.2.val + 1, h⟩) else 0) := by
  classical
  have h1 : (∑ d : Cell n, if Adjacent c d then f d else 0) =
      (∑ d : Cell n, if c.1 = d.1 ∧ c.2.val + 1 = d.2.val then f d else 0) +
      (∑ d : Cell n, if c.1 = d.1 ∧ d.2.val + 1 = c.2.val then f d else 0) +
      (∑ d : Cell n, if c.2 = d.2 ∧ c.1.val + 1 = d.1.val then f d else 0) +
      (∑ d : Cell n, if c.2 = d.2 ∧ d.1.val + 1 = c.1.val then f d else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases c with ⟨ci, cj⟩
    rcases d with ⟨di, dj⟩
    simp only [Adjacent]
    by_cases hci : ci = di <;> by_cases hcj : cj = dj <;>
      by_cases h1 : cj.val + 1 = dj.val <;> by_cases h2 : dj.val + 1 = cj.val <;>
      by_cases h3 : ci.val + 1 = di.val <;> by_cases h4 : di.val + 1 = ci.val
    all_goals simp only [h1, h2, h3, h4]
    all_goals simp only [hci, hcj, true_and, false_and, true_or, false_or,
      ite_true, ite_false, add_zero, zero_add]
    all_goals (try rw [Fin.ext_iff] at hci; try rw [Fin.ext_iff] at hcj; omega)
  rw [h1]
  have s1 : (∑ d : Cell n, if c.1 = d.1 ∧ c.2.val + 1 = d.2.val then f d else 0) =
      if h : c.2.val + 1 < n then f (c.1, ⟨c.2.val + 1, h⟩) else 0 := by
    by_cases h : c.2.val + 1 < n
    · rw [dif_pos h, Finset.sum_eq_single (c.1, ⟨c.2.val + 1, h⟩)]
      · simp
      · intro d _ hd
        rw [if_neg]
        intro ⟨ha, hb⟩
        exact hd (Prod.ext ha.symm (Fin.ext hb.symm))
      · simp
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg]
      intro ⟨_, hb⟩
      omega
  have s2 : (∑ d : Cell n, if c.1 = d.1 ∧ d.2.val + 1 = c.2.val then f d else 0) =
      if h : 0 < c.2.val then f (c.1, ⟨c.2.val - 1, by omega⟩) else 0 := by
    by_cases h : 0 < c.2.val
    · rw [dif_pos h, Finset.sum_eq_single (c.1, ⟨c.2.val - 1, by omega⟩)]
      · simp [Nat.sub_add_cancel h]
      · intro d _ hd
        rw [if_neg]
        intro ⟨ha, hb⟩
        exact hd (Prod.ext ha.symm (Fin.ext (by dsimp; omega)))
      · simp
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg]
      intro ⟨_, hb⟩
      omega
  have s3 : (∑ d : Cell n, if c.2 = d.2 ∧ c.1.val + 1 = d.1.val then f d else 0) =
      if h : c.1.val + 1 < n then f (⟨c.1.val + 1, h⟩, c.2) else 0 := by
    by_cases h : c.1.val + 1 < n
    · rw [dif_pos h, Finset.sum_eq_single (⟨c.1.val + 1, h⟩, c.2)]
      · simp
      · intro d _ hd
        rw [if_neg]
        intro ⟨ha, hb⟩
        exact hd (Prod.ext (Fin.ext hb.symm) ha.symm)
      · simp
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg]
      intro ⟨_, hb⟩
      omega
  have s4 : (∑ d : Cell n, if c.2 = d.2 ∧ d.1.val + 1 = c.1.val then f d else 0) =
      if h : 0 < c.1.val then f (⟨c.1.val - 1, by omega⟩, c.2) else 0 := by
    by_cases h : 0 < c.1.val
    · rw [dif_pos h, Finset.sum_eq_single (⟨c.1.val - 1, by omega⟩, c.2)]
      · simp [Nat.sub_add_cancel h]
      · intro d _ hd
        rw [if_neg]
        intro ⟨ha, hb⟩
        exact hd (Prod.ext (Fin.ext (by dsimp; omega)) ha.symm)
      · simp
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg]
      intro ⟨_, hb⟩
      omega
  rw [s1, s2, s3, s4]
  ac_rfl

def laplacian (R : Type*) [CommRing R] (n : ℕ) : (Cell n → R) →ₗ[R] (Cell n → R) where
  toFun f c := 4 * f c - ∑ d : Cell n, if Adjacent c d then f d else 0
  map_add' f g := by
    ext c
    simp only [Pi.add_apply]
    have hsum : (∑ d : Cell n, if Adjacent c d then f d + g d else 0) =
        (∑ d : Cell n, if Adjacent c d then f d else 0) +
        (∑ d : Cell n, if Adjacent c d then g d else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    rw [hsum]
    ring
  map_smul' r f := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ d : Cell n, if Adjacent c d then r * f d else 0) =
        r * (∑ d : Cell n, if Adjacent c d then f d else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    rw [hsum]
    ring

lemma laplacian_apply {R : Type*} [CommRing R] {n : ℕ} (f : Cell n → R) (c : Cell n) :
    laplacian R n f c = 4 * f c - ∑ d : Cell n, if Adjacent c d then f d else 0 :=
  rfl

lemma laplacian_comp_quarterTurn {R : Type*} [CommRing R] {n : ℕ} (f : Cell n → R) :
    laplacian R n (f ∘ quarterTurn) = (laplacian R n f) ∘ quarterTurn := by
  ext c
  simp only [Function.comp_apply, laplacian_apply]
  congr 1
  rw [← (quarterTurnEquiv n).sum_comp (fun d => if Adjacent (quarterTurn c) d then f d else 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (if Adjacent c d then f (quarterTurn d) else 0) =
    if Adjacent (quarterTurn c) (quarterTurn d) then f (quarterTurn d) else 0
  by_cases h : Adjacent c d
  · rw [if_pos h, if_pos ((adjacent_quarterTurn c d).mpr h)]
  · rw [if_neg h, if_neg (mt (adjacent_quarterTurn c d).mp h)]

lemma laplacian_comp_reflect {R : Type*} [CommRing R] {n : ℕ} (f : Cell n → R) :
    laplacian R n (f ∘ reflect) = (laplacian R n f) ∘ reflect := by
  ext c
  simp only [Function.comp_apply, laplacian_apply]
  congr 1
  rw [← (reflectEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (if Adjacent c (reflect d) then f (reflect (reflect d)) else 0) =
    if Adjacent (reflect c) d then f d else 0
  have href : ∀ x : Cell n, reflect (reflect x) = x := fun _ => rfl
  rw [href]
  by_cases h : Adjacent c (reflect d)
  · have h' : Adjacent (reflect c) d := by
      have := (adjacent_reflect c (reflect d)).mpr h
      rwa [href] at this
    rw [if_pos h, if_pos h']
  · have h' : ¬ Adjacent (reflect c) d := by
      intro h''
      apply h
      have hmp := (adjacent_reflect c (reflect d)).mp
      rw [href] at hmp
      exact hmp h''
    rw [if_neg h, if_neg h']

lemma laplacian_symm {R : Type*} [CommRing R] {n : ℕ} (f g : Cell n → R) :
    (∑ c : Cell n, f c * laplacian R n g c) = ∑ c : Cell n, laplacian R n f c * g c := by
  simp only [laplacian_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    ring
  · simp only [Finset.mul_sum, Finset.sum_mul, apply_ite, mul_zero, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h : Adjacent c d
    · have h' : Adjacent d c := adjacent_symm h
      simp [h, h', mul_comm]
    · have h' : ¬ Adjacent d c := fun hdc => h (adjacent_symm hdc)
      simp [h, h']

def weight (n : ℕ) (c : Cell n) : ℤ :=
  ((c.1.val : ℤ) + 1) * ((n : ℤ) - c.1.val) + ((c.2.val : ℤ) + 1) * ((n : ℤ) - c.2.val)

lemma weight_pos {n : ℕ} (c : Cell n) : 0 < weight n c := by
  have h1 : (0 : ℤ) ≤ c.1.val := Int.natCast_nonneg _
  have h2 : (c.1.val : ℤ) < n := Int.ofNat_lt.mpr c.1.isLt
  have h3 : (0 : ℤ) ≤ c.2.val := Int.natCast_nonneg _
  have h4 : (c.2.val : ℤ) < n := Int.ofNat_lt.mpr c.2.isLt
  unfold weight
  positivity

lemma four_le_laplacian_weight {n : ℕ} (c : Cell n) :
    4 ≤ laplacian ℤ n (weight n) c := by
  rw [laplacian_apply, sum_adjacent_eq]
  let g : ℤ → ℤ := fun k => (k + 1) * ((n : ℤ) - k)
  have hw : ∀ a b : Fin n, weight n (a, b) = g a.val + g b.val := fun _ _ => rfl
  have hg_nonneg : ∀ a : Fin n, 0 ≤ g a.val := by
    intro a
    have ha : (a.val : ℤ) < n := Int.ofNat_lt.mpr a.isLt
    dsimp [g]
    nlinarith
  have h1m : (if h : 0 < c.1.val then weight n (⟨c.1.val - 1, by omega⟩, c.2) else 0) ≤
      g ((c.1.val : ℤ) - 1) + g c.2.val := by
    split_ifs with h
    · rw [hw, show ((⟨c.1.val - 1, by omega⟩ : Fin n).val : ℤ) = (c.1.val : ℤ) - 1 by
        dsimp; omega]
    · have hc0 : (c.1.val : ℤ) = 0 := by omega
      rw [hc0]
      have hg1 : g ((0 : ℤ) - 1) = 0 := by simp [g]
      rw [hg1, zero_add]
      exact hg_nonneg c.2
  have h1p : (if h : c.1.val + 1 < n then weight n (⟨c.1.val + 1, h⟩, c.2) else 0) ≤
      g ((c.1.val : ℤ) + 1) + g c.2.val := by
    split_ifs with h
    · rw [hw]; dsimp; push_cast; exact le_refl _
    · have hcn : (c.1.val : ℤ) + 1 = n := by have := c.1.isLt; omega
      rw [hcn]
      have hgn : g (n : ℤ) = 0 := by simp [g]
      rw [hgn, zero_add]
      exact hg_nonneg c.2
  have h2m : (if h : 0 < c.2.val then weight n (c.1, ⟨c.2.val - 1, by omega⟩) else 0) ≤
      g c.1.val + g ((c.2.val : ℤ) - 1) := by
    split_ifs with h
    · rw [hw, show ((⟨c.2.val - 1, by omega⟩ : Fin n).val : ℤ) = (c.2.val : ℤ) - 1 by
        dsimp; omega]
    · have hc0 : (c.2.val : ℤ) = 0 := by omega
      rw [hc0]
      have hg1 : g ((0 : ℤ) - 1) = 0 := by simp [g]
      rw [hg1, add_zero]
      exact hg_nonneg c.1
  have h2p : (if h : c.2.val + 1 < n then weight n (c.1, ⟨c.2.val + 1, h⟩) else 0) ≤
      g c.1.val + g ((c.2.val : ℤ) + 1) := by
    split_ifs with h
    · rw [hw]; dsimp; push_cast; exact le_refl _
    · have hcn : (c.2.val : ℤ) + 1 = n := by have := c.2.isLt; omega
      rw [hcn]
      have hgn : g (n : ℤ) = 0 := by simp [g]
      rw [hgn, add_zero]
      exact hg_nonneg c.1
  have hw_c : weight n c = g c.1.val + g c.2.val := rfl
  have hid : 4 * (g c.1.val + g c.2.val) -
      ((g ((c.1.val : ℤ) - 1) + g c.2.val) + (g ((c.1.val : ℤ) + 1) + g c.2.val) +
       (g c.1.val + g ((c.2.val : ℤ) - 1)) + (g c.1.val + g ((c.2.val : ℤ) + 1))) = 4 := by
    dsimp [g]; ring
  rw [hw_c]
  linarith

def beta (n : ℕ) (c : Cell n) : ℕ :=
  (laplacian ℤ n (weight n) c).toNat

lemma four_le_beta {n : ℕ} (c : Cell n) : 4 ≤ beta n c := by
  have h := four_le_laplacian_weight c
  dsimp [beta]
  omega

lemma beta_cast {n : ℕ} (c : Cell n) : (beta n c : ℤ) = laplacian ℤ n (weight n) c := by
  have h := four_le_laplacian_weight c
  exact Int.toNat_of_nonneg (by omega)

lemma weight_quarterTurn {n : ℕ} (c : Cell n) : weight n (quarterTurn c) = weight n c := by
  simp only [weight, quarterTurn, Fin.val_rev]
  have hci : c.1.val + 1 ≤ n := c.1.isLt
  have hcast : ((n - (c.1.val + 1) : ℕ) : ℤ) = (n : ℤ) - ((c.1.val : ℤ) + 1) := by
    rw [Nat.cast_sub hci]
    push_cast
    ring
  rw [hcast]
  ring

lemma weight_reflect {n : ℕ} (c : Cell n) : weight n (reflect c) = weight n c := by
  simp only [weight, reflect]
  ring

lemma beta_quarterTurn {n : ℕ} (c : Cell n) : beta n (quarterTurn c) = beta n c := by
  apply Int.natCast_inj.mp
  rw [beta_cast, beta_cast]
  change (laplacian ℤ n (weight n) ∘ quarterTurn) c = laplacian ℤ n (weight n) c
  rw [← laplacian_comp_quarterTurn, show weight n ∘ quarterTurn = weight n from funext weight_quarterTurn]

lemma beta_reflect {n : ℕ} (c : Cell n) : beta n (reflect c) = beta n c := by
  apply Int.natCast_inj.mp
  rw [beta_cast, beta_cast]
  change (laplacian ℤ n (weight n) ∘ reflect) c = laplacian ℤ n (weight n) c
  rw [← laplacian_comp_reflect, show weight n ∘ reflect = weight n from funext weight_reflect]

lemma laplacian_argmax_lower_bound {n : ℕ} (hn : 0 < n) {γ : Cell n → ℤ}
    (hnot : ∃ c, 0 < γ c) :
    ∃ M : ℤ, 1 ≤ M ∧
      let T : Finset (Cell n) := Finset.univ.filter (fun c => γ c = M)
      T.Nonempty ∧ ∀ c ∈ T, (4 : ℤ) - (degIn T c : ℤ) ≤ laplacian ℤ n γ c := by
  haveI : Nonempty (Cell n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let M : ℤ := Finset.univ.sup' Finset.univ_nonempty γ
  have hM_pos : 0 < M := by
    rcases hnot with ⟨c₀, hc₀⟩
    exact lt_of_lt_of_le hc₀ (Finset.le_sup' γ (Finset.mem_univ c₀))
  let T : Finset (Cell n) := Finset.univ.filter (fun c => γ c = M)
  have hT : T.Nonempty := by
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty γ
    exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀.symm⟩⟩
  refine ⟨M, Int.add_one_le_iff.mpr hM_pos, hT, fun c hcT => ?_⟩
  have hcM : γ c = M := (Finset.mem_filter.mp hcT).2
  have hsum_le : (∑ d : Cell n, if Adjacent c d then γ d else 0) ≤
      (degIn T c : ℤ) * M + ((deg c - degIn T c : ℕ) : ℤ) * (M - 1) := by
    have hpt : ∀ d : Cell n, (if Adjacent c d then γ d else 0) ≤
        (if Adjacent c d then if d ∈ T then M else M - 1 else 0) := by
      intro d
      split_ifs with hAdj hdT
      · exact le_of_eq (Finset.mem_filter.mp hdT).2
      · have hdle : γ d ≤ M := Finset.le_sup' γ (Finset.mem_univ d)
        have hdne : γ d ≠ M := fun heq => hdT (Finset.mem_filter.mpr ⟨Finset.mem_univ d, heq⟩)
        omega
      · exact le_refl 0
    refine le_trans (Finset.sum_le_sum fun d _ => hpt d) ?_
    have hsplit : (∑ d : Cell n, if Adjacent c d then if d ∈ T then M else M - 1 else 0) =
        (∑ d ∈ Finset.univ.filter (Adjacent c), if d ∈ T then M else M - 1) := by
      rw [Finset.sum_filter]
    rw [hsplit, Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard1 : ((Finset.univ.filter (Adjacent c)).filter (· ∈ T)).card = degIn T c := by
      congr 1; ext d; simp [Finset.mem_filter, and_comm]
    have hcard2 : ((Finset.univ.filter (Adjacent c)).filter (· ∉ T)).card = deg c - degIn T c := by
      have hsub : ((Finset.univ.filter (Adjacent c)).filter (· ∈ T)) ⊆
          Finset.univ.filter (Adjacent c) :=
        Finset.filter_subset _ _
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      have hsdiff : Finset.univ.filter (Adjacent c) \
          (Finset.univ.filter (Adjacent c)).filter (· ∈ T) =
          (Finset.univ.filter (Adjacent c)).filter (· ∉ T) := by
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [hsdiff, hcard1] at hadd
      exact Nat.eq_sub_of_add_eq hadd
    rw [hcard1, hcard2]
  have hdeg_le := deg_le_four c
  have hdegIn_le := degIn_le_deg T c
  rw [laplacian_apply, hcM]
  have h1 : (4 : ℤ) - (deg c : ℤ) ≤ 4 * M - (deg c : ℤ) * M := by
    have h0 : 0 ≤ (4 - (deg c : ℤ)) * (M - 1) := by nlinarith
    have h0' : (4 - (deg c : ℤ)) * (M - 1) = (4 * M - (deg c : ℤ) * M) - (4 - (deg c : ℤ)) := by ring
    linarith
  have h2 : ((deg c - degIn T c : ℕ) : ℤ) = (deg c : ℤ) - (degIn T c : ℤ) := by omega
  have h3 : (degIn T c : ℤ) * M + ((deg c - degIn T c : ℕ) : ℤ) * (M - 1) =
      (deg c : ℤ) * M - (deg c : ℤ) + (degIn T c : ℤ) := by
    rw [h2]; ring
  linarith

lemma laplacian_nonpos_of_le_zero {n : ℕ} (hn : 0 < n) {γ : Cell n → ℤ}
    (h : ∀ c, laplacian ℤ n γ c ≤ 0) : ∀ c, γ c ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨M, _, hT, hbound⟩ := laplacian_argmax_lower_bound hn hnot
  let T : Finset (Cell n) := Finset.univ.filter (fun c => γ c = M)
  obtain ⟨c, hcT, hcmin⟩ := Finset.exists_min_image T (fun x => x.1.val) hT
  have hstrict : degIn T c < 4 := by
    by_cases h0 : c.1.val = 0
    · have hsum_adj := sum_adjacent_eq (n := n) (fun d => if d ∈ T then (1 : ℕ) else 0) c
      have hdegIn_eq : degIn T c = ∑ d : Cell n, if Adjacent c d then if d ∈ T then 1 else 0 else 0 := by
        rw [degIn, Finset.card_filter]
        rw [show (∑ d ∈ T, if Adjacent c d then 1 else 0) =
            ∑ d ∈ Finset.univ, if d ∈ T then (if Adjacent c d then 1 else 0) else 0 from by
          rw [Finset.sum_ite_mem, Finset.univ_inter]]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> rfl
      rw [hdegIn_eq, hsum_adj, dif_neg (by omega)]
      simp only [zero_add]
      have hle : ∀ (p : Prop) [Decidable p] (q : p → Prop) [∀ h, Decidable (q h)],
          (if h : p then (if q h then 1 else 0) else 0) ≤ 1 := by
        intro p _ q _; split_ifs <;> omega
      have hb1 := hle (c.1.val + 1 < n) (fun h => (⟨c.1.val + 1, h⟩, c.2) ∈ T)
      have hb2 := hle (0 < c.2.val) (fun h => (c.1, ⟨c.2.val - 1, by omega⟩) ∈ T)
      have hb3 := hle (c.2.val + 1 < n) (fun h => (c.1, ⟨c.2.val + 1, h⟩) ∈ T)
      omega
    · have hpos : 0 < c.1.val := Nat.pos_of_ne_zero h0
      let d₀ : Cell n := (⟨c.1.val - 1, by omega⟩, c.2)
      have hd₀_adj : Adjacent c d₀ := by
        right; refine ⟨rfl, Or.inr ?_⟩; dsimp [d₀]; omega
      have hd₀_notT : d₀ ∉ T := by
        intro hd₀T
        have := hcmin d₀ hd₀T
        dsimp [d₀] at this
        omega
      have hsub : T.filter (Adjacent c) ⊆ (Finset.univ.filter (Adjacent c)).erase d₀ := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2⟩⟩
        intro hxeq
        subst hxeq
        exact hd₀_notT hx.1
      have hd₀_mem : d₀ ∈ Finset.univ.filter (Adjacent c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀_adj⟩
      have hlt : degIn T c < deg c := by
        calc degIn T c ≤ ((Finset.univ.filter (Adjacent c)).erase d₀).card := Finset.card_le_card hsub
          _ < deg c := Finset.card_erase_lt_of_mem hd₀_mem
      exact hlt.trans_le (deg_le_four c)
  have hlap : (4 : ℤ) - (degIn T c : ℤ) ≤ laplacian ℤ n γ c := hbound c hcT
  have : 0 < laplacian ℤ n γ c := by omega
  exact absurd (h c) (not_le.mpr this)

lemma laplacian_injective {n : ℕ} (hn : 0 < n) : Function.Injective (laplacian ℤ n) := by
  rw [injective_iff_map_eq_zero]
  intro γ hγ
  have h1 : ∀ c, γ c ≤ 0 := laplacian_nonpos_of_le_zero hn fun c => by rw [hγ]; simp
  have h2 : ∀ c, -γ c ≤ 0 := laplacian_nonpos_of_le_zero hn fun c => by
    change laplacian ℤ n (-γ) c ≤ 0
    rw [map_neg, Pi.neg_apply, hγ]; simp
  ext c
  have := h1 c
  have := h2 c
  simp only [Pi.zero_apply]
  omega

end GridAndLaplacian

section SandpileTheory

def Allowed {n : ℕ} (s : Config n) : Prop :=
  ∀ T : Finset (Cell n), T.Nonempty → ∃ c ∈ T, degIn T c ≤ s c

lemma allowed_of_ge_four {n : ℕ} {u : Config n} (h : ∀ c, 4 ≤ u c) : Allowed u := by
  intro T hT
  obtain ⟨c, hc⟩ := hT
  exact ⟨c, hc, (degIn_le_four T c).trans (h c)⟩

lemma topple_preserves_allowed {n : ℕ} {u v : Config n} (hstep : ToppleStep u v)
    (hu : Allowed u) : Allowed v := by
  rcases hstep with ⟨x, hx, rfl⟩
  intro T hT
  by_cases hxT : x ∈ T
  · by_cases hTe : (T.erase x).Nonempty
    · obtain ⟨c, hcTe, hcle⟩ := hu (T.erase x) hTe
      have hxc : c ≠ x := (Finset.mem_erase.mp hcTe).1
      have hcT : c ∈ T := (Finset.mem_erase.mp hcTe).2
      refine ⟨c, hcT, ?_⟩
      rw [degIn_erase_mem hxT]
      unfold topple
      rw [if_neg hxc, Nat.sub_zero]
      by_cases hAdj : Adjacent c x
      · rw [if_pos hAdj, if_pos (adjacent_symm hAdj)]
        omega
      · rw [if_neg hAdj, if_neg (fun hxc' => hAdj (adjacent_symm hxc'))]
        exact hcle
    · rw [Finset.not_nonempty_iff_eq_empty] at hTe
      refine ⟨x, hxT, ?_⟩
      have hdeg : degIn T x = 0 := by
        rw [degIn_erase_mem hxT, hTe]
        have hAdj : ¬ Adjacent x x := fun h => adjacent_ne h rfl
        simp [degIn, hAdj]
      omega
  · obtain ⟨c, hcT, hcle⟩ := hu T hT
    have hxc : c ≠ x := fun heq => hxT (heq ▸ hcT)
    refine ⟨c, hcT, ?_⟩
    unfold topple
    rw [if_neg hxc, Nat.sub_zero]
    omega

lemma reach_preserves_allowed {n : ℕ} {u v : Config n} (h : Reach u v) (hu : Allowed u) :
    Allowed v := by
  induction h with
  | refl => exact hu
  | tail _ hstep ih => exact topple_preserves_allowed hstep ih

lemma topple_laplacian {n : ℕ} {c : Cell n} {s : Config n} (hs : 4 ≤ s c) (d : Cell n) :
    (topple c s d : ℤ) = (s d : ℤ) - laplacian ℤ n (Pi.single c 1) d := by
  classical
  unfold topple
  rw [laplacian_apply]
  have hsum : (∑ e : Cell n, if Adjacent d e then (Pi.single c (1 : ℤ) : Cell n → ℤ) e else 0) =
      if Adjacent c d then 1 else 0 := by
    rw [Finset.sum_eq_single c]
    · simp only [Pi.single_eq_same]
      by_cases h : Adjacent d c
      · rw [if_pos h, if_pos (adjacent_symm h)]
      · rw [if_neg h, if_neg (fun hcd => h (adjacent_symm hcd))]
    · intro e _ hec
      simp [Pi.single_eq_of_ne hec]
    · simp
  rw [hsum]
  by_cases hdc : d = c
  · subst hdc
    have hAdj : ¬ Adjacent d d := fun h => adjacent_ne h rfl
    simp only [ite_true, Pi.single_eq_same, mul_one, hAdj, ite_false, add_zero]
    omega
  · simp only [hdc, ite_false, Nat.sub_zero, Pi.single_eq_of_ne hdc, mul_zero, zero_sub]
    push_cast
    ring

lemma reach_sub_mem_range {n : ℕ} {u v : Config n} (h : Reach u v) :
    ∃ σ : Cell n → ℤ, (fun c => (u c : ℤ) - (v c : ℤ)) = laplacian ℤ n σ := by
  induction h with
  | refl =>
    exact ⟨0, by ext c; simp⟩
  | @tail b w _ hstep ih =>
    rcases ih with ⟨σ, hσ⟩
    rcases hstep with ⟨c, hc, rfl⟩
    refine ⟨σ + Pi.single c 1, ?_⟩
    rw [map_add]
    ext d
    simp only [Pi.add_apply]
    have h1 : (u d : ℤ) - (b d : ℤ) = laplacian ℤ n σ d := congr_fun hσ d
    have h2 := topple_laplacian hc d
    linarith

lemma nonpos_of_laplacian_eq_sub {n : ℕ} (hn : 0 < n) {s t : Config n}
    (hs : Stable s) (ht : Allowed t) {γ : Cell n → ℤ}
    (hγ : ∀ c, (s c : ℤ) - (t c : ℤ) = laplacian ℤ n γ c) : ∀ c, γ c ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨M, _, hT, hbound⟩ := laplacian_argmax_lower_bound hn hnot
  let T : Finset (Cell n) := Finset.univ.filter (fun c => γ c = M)
  obtain ⟨c, hcT, hcle⟩ := ht T hT
  have hlap := hbound c hcT
  have hs_lt : s c < 4 := hs c
  have hsub_lt : (s c : ℤ) - (t c : ℤ) < (4 : ℤ) - (degIn T c : ℤ) := by omega
  linarith [hγ c]

lemma eq_of_stable_allowed_sub_mem_range {n : ℕ} (hn : 0 < n) {s t : Config n}
    (hs : Stable s) (has : Allowed s) (ht : Stable t) (hat : Allowed t)
    {γ : Cell n → ℤ} (hγ : ∀ c, (s c : ℤ) - (t c : ℤ) = laplacian ℤ n γ c) : s = t := by
  have h1 : ∀ c, γ c ≤ 0 := nonpos_of_laplacian_eq_sub hn hs hat hγ
  have h2 : ∀ c, -γ c ≤ 0 := nonpos_of_laplacian_eq_sub hn ht has fun c => by
    change _ = laplacian ℤ n (-γ) c
    rw [map_neg, Pi.neg_apply, ← hγ c]; ring
  have hγ0 : γ = 0 := by
    ext c
    have := h1 c
    have := h2 c
    simp only [Pi.zero_apply]
    omega
  ext c
  have hc := hγ c
  rw [hγ0, map_zero, Pi.zero_apply] at hc
  omega

lemma exists_reach_stable_aux {n : ℕ} (k : ℕ) :
    ∀ u : Config n, (∑ c : Cell n, (weight n c).toNat * u c) ≤ k →
      ∃ s : Config n, Reach u s ∧ Stable s := by
  induction k with
  | zero =>
    intro u hu
    by_cases hst : Stable u
    · exact ⟨u, Relation.ReflTransGen.refl, hst⟩
    · simp only [Stable, not_forall, not_lt] at hst
      rcases hst with ⟨c, hc⟩
      have hw : 0 < (weight n c).toNat := Int.lt_toNat.mpr (weight_pos c)
      have hterm : (weight n c).toNat * u c ≤ ∑ d : Cell n, (weight n d).toNat * u d :=
        Finset.single_le_sum (fun (d : Cell n) _ => Nat.zero_le ((weight n d).toNat * u d))
          (Finset.mem_univ c)
      nlinarith
  | succ k ih =>
    intro u hu
    by_cases hst : Stable u
    · exact ⟨u, Relation.ReflTransGen.refl, hst⟩
    · simp only [Stable, not_forall, not_lt] at hst
      rcases hst with ⟨c, hc⟩
      let u' := topple c u
      have hstep : ToppleStep u u' := ⟨c, hc, rfl⟩
      have hdiff : (∑ d : Cell n, weight n d * (u' d : ℤ)) ≤
          (∑ d : Cell n, weight n d * (u d : ℤ)) - 4 := by
        have hpt : ∀ d, weight n d * (u' d : ℤ) =
            weight n d * (u d : ℤ) - weight n d * laplacian ℤ n (Pi.single c 1) d := by
          intro d
          rw [topple_laplacian hc d]
          ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        have hlap_eq : (∑ d : Cell n, weight n d * laplacian ℤ n (Pi.single c 1) d) =
            laplacian ℤ n (weight n) c := by
          rw [laplacian_symm, Finset.sum_eq_single c]
          · simp
          · intro d _ hdc
            simp [Pi.single_eq_of_ne hdc]
          · simp
        rw [hlap_eq]
        have hw4 := four_le_laplacian_weight c
        linarith
      have hcast : ∀ v : Config n, ((∑ d : Cell n, (weight n d).toNat * v d : ℕ) : ℤ) =
          ∑ d : Cell n, weight n d * (v d : ℤ) := by
        intro v
        push_cast
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Int.toNat_of_nonneg (le_of_lt (weight_pos d))]
      have hlt : ∑ d : Cell n, (weight n d).toNat * u' d ≤ k := by
        have h1 := hcast u
        have h2 := hcast u'
        omega
      obtain ⟨s, hreach, hstab⟩ := ih u' hlt
      exact ⟨s, Relation.ReflTransGen.head hstep hreach, hstab⟩

lemma exists_reach_stable {n : ℕ} (u : Config n) :
    ∃ s : Config n, Reach u s ∧ Stable s :=
  exists_reach_stable_aux _ u (le_refl _)

lemma topple_add {n : ℕ} {u v : Config n} (a : Config n) (h : ToppleStep u v) :
    ToppleStep (fun c => u c + a c) (fun c => v c + a c) := by
  rcases h with ⟨x, hx, rfl⟩
  refine ⟨x, le_trans hx (Nat.le_add_right _ _), ?_⟩
  ext d
  unfold topple
  by_cases hdx : d = x
  · subst hdx
    rw [if_pos rfl]
    dsimp
    omega
  · rw [if_neg hdx]
    dsimp
    omega

lemma reach_add {n : ℕ} {u v : Config n} (a : Config n) (h : Reach u v) :
    Reach (fun c => u c + a c) (fun c => v c + a c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (topple_add a hstep)

lemma reach_add_beta_mul {n : ℕ} (hn : 0 < n) {s : Config n} (hs : Stable s) (ha : Allowed s) :
    ∀ k : ℕ, Reach (fun c => s c + k * beta n c) s := by
  have h1 : Reach (fun c => s c + beta n c) s := by
    let u : Config n := fun c => s c + beta n c
    obtain ⟨t, hreach, ht⟩ := exists_reach_stable u
    have hau : Allowed u := allowed_of_ge_four fun c => by
      have := four_le_beta c
      dsimp [u]
      omega
    have hat : Allowed t := reach_preserves_allowed hreach hau
    obtain ⟨σ, hσ⟩ := reach_sub_mem_range hreach
    have hst : s = t := by
      refine eq_of_stable_allowed_sub_mem_range hn hs ha ht hat (γ := σ - weight n) fun c => ?_
      rw [map_sub, Pi.sub_apply, ← beta_cast]
      have := congr_fun hσ c
      simp only [u, Nat.cast_add] at this
      linarith
    have hreach' : Reach (fun c => s c + beta n c) t := hreach
    exact hst.symm ▸ hreach'
  intro k
  induction k with
  | zero =>
    simpa [Reach] using Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : Reach (fun c => s c + (k + 1) * beta n c) (fun c => s c + k * beta n c) := by
      have h0 := reach_add (fun c : Cell n => k * beta n c) h1
      have heq : (fun c => s c + beta n c + k * beta n c) = fun c => s c + (k + 1) * beta n c := by
        ext c; ring
      rwa [heq] at h0
    exact Relation.ReflTransGen.trans hstep ih

lemma recurrent_iff_stable_and_allowed {n : ℕ} (hn : 0 < n) {s : Config n} :
    Recurrent s ↔ Stable s ∧ Allowed s := by
  constructor
  · intro ⟨hs, hrec⟩
    refine ⟨hs, ?_⟩
    obtain ⟨e, he⟩ := hrec (fun _ => 4)
    exact reach_preserves_allowed he (allowed_of_ge_four fun c => by simp)
  · rintro ⟨hs, ha⟩
    refine ⟨hs, fun d => ?_⟩
    let k : ℕ := ∑ c : Cell n, d c
    refine ⟨fun c => s c + k * beta n c - d c, ?_⟩
    have hle : ∀ c : Cell n, d c ≤ k * beta n c := fun c =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
        (Nat.le_mul_of_pos_right k (by have := four_le_beta c; omega))
    have heq : (fun c => d c + (s c + k * beta n c - d c)) = fun c => s c + k * beta n c := by
      ext c
      have := hle c
      omega
    rw [heq]
    exact reach_add_beta_mul hn hs ha k

lemma topple_comp_quarterTurn {n : ℕ} {u v : Config n} (h : ToppleStep u v) :
    ToppleStep (u ∘ quarterTurn) (v ∘ quarterTurn) := by
  rcases h with ⟨x, hx, rfl⟩
  let x' := (quarterTurnEquiv n).symm x
  have hx' : quarterTurn x' = x := (quarterTurnEquiv n).apply_symm_apply x
  refine ⟨x', ?_, ?_⟩
  · simp only [Function.comp_apply, hx']; exact hx
  · ext d
    simp only [Function.comp_apply, topple]
    have hd : d = x' ↔ quarterTurn d = x := by
      rw [← hx']
      exact ⟨fun h => by rw [h], fun h => (quarterTurnEquiv n).injective h⟩
    have hadj : Adjacent x' d ↔ Adjacent x (quarterTurn d) := by
      rw [← hx', adjacent_quarterTurn]
    simp only [hd, hadj]

lemma reach_comp_quarterTurn {n : ℕ} {u v : Config n} (h : Reach u v) :
    Reach (u ∘ quarterTurn) (v ∘ quarterTurn) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (topple_comp_quarterTurn hstep)

lemma topple_comp_reflect {n : ℕ} {u v : Config n} (h : ToppleStep u v) :
    ToppleStep (u ∘ reflect) (v ∘ reflect) := by
  rcases h with ⟨x, hx, rfl⟩
  refine ⟨reflect x, ?_, ?_⟩
  · simp only [Function.comp_apply, reflect]; exact hx
  · ext d
    simp only [Function.comp_apply, topple]
    have hd : d = reflect x ↔ reflect d = x := by
      rcases d with ⟨di, dj⟩; rcases x with ⟨xi, xj⟩; simp [reflect, Prod.ext_iff, and_comm]
    have hadj : Adjacent (reflect x) d ↔ Adjacent x (reflect d) := by
      have := adjacent_reflect (reflect x) d
      rw [← this]
      rfl
    simp only [hd, hadj]

lemma reach_comp_reflect {n : ℕ} {u v : Config n} (h : Reach u v) :
    Reach (u ∘ reflect) (v ∘ reflect) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (topple_comp_reflect hstep)

end SandpileTheory

section SymSubmoduleAndQuotient

def FullySymmetricMap (R : Type*) (n : ℕ) (f : Cell n → R) : Prop :=
  (∀ c, f (quarterTurn c) = f c) ∧ ∀ c, f (reflect c) = f c

def SymSubmodule (R : Type*) [Semiring R] (n : ℕ) : Submodule R (Cell n → R) where
  carrier := {f | FullySymmetricMap R n f}
  add_mem' ha hb := ⟨fun c => by simp [ha.1 c, hb.1 c], fun c => by simp [ha.2 c, hb.2 c]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' r _ ha := ⟨fun c => by simp [ha.1 c], fun c => by simp [ha.2 c]⟩

lemma laplacian_mem_sym {R : Type*} [CommRing R] {n : ℕ} {f : Cell n → R}
    (hf : f ∈ SymSubmodule R n) : laplacian R n f ∈ SymSubmodule R n := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · change (laplacian R n f ∘ quarterTurn) c = laplacian R n f c
    rw [← laplacian_comp_quarterTurn]
    have hcomp : f ∘ quarterTurn = f := funext hf.1
    rw [hcomp]
  · change (laplacian R n f ∘ reflect) c = laplacian R n f c
    rw [← laplacian_comp_reflect]
    have hcomp : f ∘ reflect = f := funext hf.2
    rw [hcomp]

def laplacianSym (R : Type*) [CommRing R] (n : ℕ) : SymSubmodule R n →ₗ[R] SymSubmodule R n :=
  (laplacian R n).restrict fun _ hf => laplacian_mem_sym hf

lemma laplacianSym_injective {n : ℕ} (hn : 0 < n) : Function.Injective (laplacianSym ℤ n) := by
  intro x y hxy
  ext c
  have h : laplacian ℤ n x.1 = laplacian ℤ n y.1 := congr_arg Subtype.val hxy
  exact congr_fun (laplacian_injective hn h) c

def SymStep {n : ℕ} (c d : Cell n) : Prop :=
  d = quarterTurn c ∨ d = reflect c

def sameOrbitSetoid (n : ℕ) : Setoid (Cell n) where
  r := Relation.EqvGen SymStep
  iseqv := Relation.EqvGen.is_equivalence SymStep

abbrev OrbitType (n : ℕ) : Type := Quotient (sameOrbitSetoid n)

lemma eq_of_sameOrbit {R : Type*} {n : ℕ} {f : Cell n → R} (hf : FullySymmetricMap R n f)
    {c d : Cell n} (h : (sameOrbitSetoid n).r c d) : f c = f d := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with rfl | rfl
    · exact (hf.1 _).symm
    · exact (hf.2 _).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma fullySymmetricMap_of_orbit_const {R : Type*} {n : ℕ} (g : OrbitType n → R) :
    FullySymmetricMap R n (fun c => g (Quotient.mk (sameOrbitSetoid n) c)) := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have h : (sameOrbitSetoid n).r c (quarterTurn c) :=
      Relation.EqvGen.rel c (quarterTurn c) (Or.inl rfl)
    exact congr_arg g (Quotient.sound h).symm
  · have h : (sameOrbitSetoid n).r c (reflect c) :=
      Relation.EqvGen.rel c (reflect c) (Or.inr rfl)
    exact congr_arg g (Quotient.sound h).symm

noncomputable def symEquivOrbitFun (R : Type*) [Semiring R] (n : ℕ) :
    SymSubmodule R n ≃ₗ[R] (OrbitType n → R) where
  toFun f o := Quotient.liftOn o f.1 fun _ _ h => eq_of_sameOrbit f.2 h
  invFun g := ⟨fun c => g (Quotient.mk (sameOrbitSetoid n) c), fullySymmetricMap_of_orbit_const g⟩
  left_inv f := rfl
  right_inv g := funext fun o => Quotient.inductionOn o fun _ => rfl
  map_add' _ _ := funext fun o => Quotient.inductionOn o fun _ => rfl
  map_smul' _ _ := funext fun o => Quotient.inductionOn o fun _ => rfl

noncomputable def orbitBasis (R : Type*) [Semiring R] (n : ℕ) :
    Basis (OrbitType n) R (SymSubmodule R n) :=
  Basis.ofEquivFun (symEquivOrbitFun R n)

noncomputable def recurrentSymEquivQuotient {n : ℕ} (hn : 0 < n) :
    {s : Config n | Recurrent s ∧ FullySymmetric s} ≃
      (SymSubmodule ℤ n ⧸ LinearMap.range (laplacianSym ℤ n)) := by
  refine Equiv.ofBijective
    (fun s => Submodule.Quotient.mk ⟨fun c => (s.1 c : ℤ),
      ⟨fun c => congr_arg Nat.cast (s.2.2.1 c), fun c => congr_arg Nat.cast (s.2.2.2 c)⟩⟩)
    ⟨?_, ?_⟩
  · intro s t hst
    rw [Submodule.Quotient.eq, LinearMap.mem_range] at hst
    rcases hst with ⟨γ, hγ⟩
    have hs := (recurrent_iff_stable_and_allowed hn).mp s.2.1
    have ht := (recurrent_iff_stable_and_allowed hn).mp t.2.1
    have heq : s.1 = t.1 := by
      refine eq_of_stable_allowed_sub_mem_range hn hs.1 hs.2 ht.1 ht.2 (γ := γ.1) fun c => ?_
      have hc : laplacian ℤ n γ.1 c = (s.1 c : ℤ) - (t.1 c : ℤ) :=
        congr_fun (congr_arg Subtype.val hγ) c
      exact hc.symm
    exact Subtype.ext heq
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    haveI : Nonempty (Cell n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    let k : ℕ := (Finset.univ.sup' Finset.univ_nonempty fun c => (-x.1 c).toNat) + 1
    let u : Config n := fun c => (x.1 c + (k : ℤ) * (beta n c : ℤ)).toNat
    have hu_cast : ∀ c, (u c : ℤ) = x.1 c + (k : ℤ) * (beta n c : ℤ) := by
      intro c
      have hk : (-x.1 c).toNat < k :=
        Nat.lt_succ_of_le (Finset.le_sup' (fun d : Cell n => (-x.1 d).toNat) (Finset.mem_univ c))
      have hb : (4 : ℤ) ≤ beta n c := by exact_mod_cast four_le_beta c
      have hk1 : (1 : ℤ) ≤ k := by omega
      have hmul : (k : ℤ) * 4 ≤ (k : ℤ) * (beta n c : ℤ) := by nlinarith
      have hnonneg : 0 ≤ x.1 c + (k : ℤ) * (beta n c : ℤ) := by omega
      exact Int.toNat_of_nonneg hnonneg
    have hu_ge4 : ∀ c, 4 ≤ u c := by
      intro c
      have hk : (-x.1 c).toNat < k :=
        Nat.lt_succ_of_le (Finset.le_sup' (fun d : Cell n => (-x.1 d).toNat) (Finset.mem_univ c))
      have hb : (4 : ℤ) ≤ beta n c := by exact_mod_cast four_le_beta c
      have hk1 : (1 : ℤ) ≤ k := by omega
      have hmul : (k : ℤ) * 4 ≤ (k : ℤ) * (beta n c : ℤ) := by nlinarith
      rw [← Int.ofNat_le, hu_cast]
      omega
    have hu_sym : FullySymmetric u := by
      refine ⟨fun c => ?_, fun c => ?_⟩
      · exact Int.natCast_inj.mp (by rw [hu_cast, hu_cast, x.2.1 c, beta_quarterTurn])
      · exact Int.natCast_inj.mp (by rw [hu_cast, hu_cast, x.2.2 c, beta_reflect])
    obtain ⟨s, hreach, hs_stab⟩ := exists_reach_stable u
    have hau : Allowed u := allowed_of_ge_four hu_ge4
    have has : Allowed s := reach_preserves_allowed hreach hau
    have hs_rec : Recurrent s := (recurrent_iff_stable_and_allowed hn).mpr ⟨hs_stab, has⟩
    obtain ⟨σ, hσ⟩ := reach_sub_mem_range hreach
    have hs_sym : FullySymmetric s := by
      refine ⟨fun c => ?_, fun c => ?_⟩
      · have hreach_qt : Reach u (s ∘ quarterTurn) := by
          have := reach_comp_quarterTurn hreach
          rwa [show u ∘ quarterTurn = u from funext hu_sym.1] at this
        obtain ⟨σ', hσ'⟩ := reach_sub_mem_range hreach_qt
        have has' : Allowed (s ∘ quarterTurn) := reach_preserves_allowed hreach_qt hau
        have hstab' : Stable (s ∘ quarterTurn) := fun d => hs_stab (quarterTurn d)
        have hdiff : ∀ d, ((s ∘ quarterTurn) d : ℤ) - (s d : ℤ) = laplacian ℤ n (σ - σ') d := by
          intro d
          rw [map_sub, Pi.sub_apply]
          have h1 := congr_fun hσ d
          have h2 := congr_fun hσ' d
          linarith
        exact congr_fun (eq_of_stable_allowed_sub_mem_range hn hstab' has' hs_stab has hdiff) c
      · have hreach_ref : Reach u (s ∘ reflect) := by
          have := reach_comp_reflect hreach
          rwa [show u ∘ reflect = u from funext hu_sym.2] at this
        obtain ⟨σ', hσ'⟩ := reach_sub_mem_range hreach_ref
        have has' : Allowed (s ∘ reflect) := reach_preserves_allowed hreach_ref hau
        have hstab' : Stable (s ∘ reflect) := fun d => hs_stab (reflect d)
        have hdiff : ∀ d, ((s ∘ reflect) d : ℤ) - (s d : ℤ) = laplacian ℤ n (σ - σ') d := by
          intro d
          rw [map_sub, Pi.sub_apply]
          have h1 := congr_fun hσ d
          have h2 := congr_fun hσ' d
          linarith
        exact congr_fun (eq_of_stable_allowed_sub_mem_range hn hstab' has' hs_stab has hdiff) c
    refine ⟨⟨s, hs_rec, hs_sym⟩, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq, LinearMap.mem_range]
    let γ : Cell n → ℤ := fun c => (k : ℤ) * weight n c - σ c
    have hlap_γ : ∀ c, laplacian ℤ n γ c = (s c : ℤ) - x.1 c := by
      intro c
      have hw : laplacian ℤ n (fun d => (k : ℤ) * weight n d) c = (k : ℤ) * (beta n c : ℤ) := by
        change laplacian ℤ n ((k : ℤ) • weight n) c = _
        rw [map_smul, Pi.smul_apply, ← beta_cast, smul_eq_mul]
      have hγ_def : γ = (fun d => (k : ℤ) * weight n d) - σ := rfl
      rw [hγ_def, map_sub, Pi.sub_apply, hw]
      have h1 := congr_fun hσ c
      have h2 := hu_cast c
      linarith
    have hγ_sym : γ ∈ SymSubmodule ℤ n := by
      refine ⟨fun c => ?_, fun c => ?_⟩
      · change (γ ∘ quarterTurn) c = γ c
        refine congr_fun (laplacian_injective hn ?_) c
        rw [laplacian_comp_quarterTurn]
        ext d
        simp only [Function.comp_apply, hlap_γ, hs_sym.1 d, x.2.1 d]
      · change (γ ∘ reflect) c = γ c
        refine congr_fun (laplacian_injective hn ?_) c
        rw [laplacian_comp_reflect]
        ext d
        simp only [Function.comp_apply, hlap_γ, hs_sym.2 d, x.2.2 d]
    refine ⟨⟨γ, hγ_sym⟩, ?_⟩
    ext c
    exact hlap_γ c

lemma a_eq_natAbs_det {n : ℕ} (hn : 0 < n) :
    a n = Int.natAbs (LinearMap.det (laplacianSym ℤ n)) := by
  classical
  letI : Fintype (OrbitType n) := Fintype.ofFinite (OrbitType n)
  let b := orbitBasis ℤ n
  haveI : Module.Free ℤ (SymSubmodule ℤ n) := Module.Free.of_basis b
  haveI : Module.Finite ℤ (SymSubmodule ℤ n) := Module.Finite.of_basis b
  let e := LinearEquiv.ofInjective (laplacianSym ℤ n) (laplacianSym_injective hn)
  let bN : Basis (OrbitType n) ℤ (LinearMap.range (laplacianSym ℤ n)) := b.map e
  have hdet := Submodule.natAbs_det_basis_change b (LinearMap.range (laplacianSym ℤ n)) bN
  have h1 : b.det ((↑) ∘ bN) = LinearMap.det (laplacianSym ℤ n) := by
    rw [Basis.det_apply, ← LinearMap.det_toMatrix b]
    refine congr_arg Matrix.det ?_
    ext o' o
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [a, ← Nat.card_coe_set_eq, Nat.card_congr (recurrentSymEquivQuotient hn), ← hdet]
  exact congr_arg Int.natAbs h1

end SymSubmoduleAndQuotient

section FourierBasis

noncomputable def f1D (n a : ℕ) (i : Fin n) : ℝ :=
  Real.sin ((a : ℝ) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

noncomputable def lap1D (n : ℕ) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * f i - (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) -
    (if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0)

lemma lap1D_symm {n : ℕ} (hn : 0 < n) (f g : Fin n → ℝ) :
    (∑ i : Fin n, lap1D n f i * g i) = ∑ i : Fin n, f i * lap1D n g i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [lap1D, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have h2 : (∑ i : Fin (m + 1), 2 * f i * g i) = ∑ i : Fin (m + 1), f i * (2 * g i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hleft : (∑ i : Fin (m + 1), (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) * g i) =
      ∑ k : Fin m, f k.castSucc * g k.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
      Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
    rfl
  have hright : (∑ i : Fin (m + 1), (if h : i.val + 1 < m + 1 then f ⟨i.val + 1, h⟩ else 0) * g i) =
      ∑ k : Fin m, f k.succ * g k.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, Nat.add_lt_add_iff_right, ↓reduceDIte,
      Fin.val_last, lt_self_iff_false, zero_mul, add_zero]
    rfl
  have hleft' : (∑ i : Fin (m + 1), f i * (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0)) =
      ∑ k : Fin m, f k.succ * g k.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
      Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
    rfl
  have hright' : (∑ i : Fin (m + 1), f i * (if h : i.val + 1 < m + 1 then g ⟨i.val + 1, h⟩ else 0)) =
      ∑ k : Fin m, f k.castSucc * g k.succ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, Nat.add_lt_add_iff_right, ↓reduceDIte,
      Fin.val_last, lt_self_iff_false, mul_zero, add_zero]
    rfl
  rw [h2, hleft, hright, hleft', hright']
  ring

lemma lap1D_f1D (n a : ℕ) (i : Fin n) :
    lap1D n (f1D n a) i =
      (2 - 2 * Real.cos ((a : ℝ) * Real.pi / ((n : ℝ) + 1))) * f1D n a i := by
  let δ : ℝ := (a : ℝ) * Real.pi / ((n : ℝ) + 1)
  let g : ℤ → ℝ := fun k => Real.sin (δ * k)
  have hg_step : ∀ k : ℤ, g (k - 1) + g (k + 1) = 2 * Real.cos δ * g k := by
    intro k
    simp only [g]
    have hsub : δ * ((k - 1 : ℤ) : ℝ) = δ * (k : ℝ) - δ := by push_cast; ring
    have hadd : δ * ((k + 1 : ℤ) : ℝ) = δ * (k : ℝ) + δ := by push_cast; ring
    rw [hsub, hadd, Real.sin_sub, Real.sin_add]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hgn : g ((n : ℤ) + 1) = 0 := by
    simp only [g, δ]
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have harg : (a : ℝ) * Real.pi / ((n : ℝ) + 1) * (((n : ℤ) + 1 : ℤ) : ℝ) = (a : ℝ) * Real.pi := by
      push_cast
      field_simp [hn0]
    rw [harg, Real.sin_nat_mul_pi]
  have hf_eq : ∀ j : Fin n, f1D n a j = g ((j.val : ℤ) + 1) := by
    intro j
    simp only [f1D, g, δ]
    congr 1
    push_cast
    ring
  have hm : (if h : 0 < i.val then f1D n a ⟨i.val - 1, by omega⟩ else 0) = g (i.val : ℤ) := by
    split_ifs with h
    · rw [hf_eq, show ((⟨i.val - 1, by omega⟩ : Fin n).val : ℤ) + 1 = (i.val : ℤ) by dsimp; omega]
    · have hi0 : (i.val : ℤ) = 0 := by omega
      rw [hi0, hg0]
  have hp : (if h : i.val + 1 < n then f1D n a ⟨i.val + 1, h⟩ else 0) = g ((i.val : ℤ) + 2) := by
    split_ifs with h
    · rw [hf_eq, show ((⟨i.val + 1, h⟩ : Fin n).val : ℤ) + 1 = (i.val : ℤ) + 2 by dsimp; ring]
    · have hin : (i.val : ℤ) + 2 = (n : ℤ) + 1 := by have := i.isLt; omega
      rw [hin, hgn]
  rw [lap1D, hm, hp, hf_eq i]
  have hstep := hg_step ((i.val : ℤ) + 1)
  have heq1 : ((i.val : ℤ) + 1) - 1 = (i.val : ℤ) := by ring
  have heq2 : ((i.val : ℤ) + 1) + 1 = (i.val : ℤ) + 2 := by ring
  rw [heq1, heq2] at hstep
  linarith

lemma f1D_ortho {n a b : ℕ} (hn : 0 < n) (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hab : a ≠ b) : ∑ i : Fin n, f1D n a i * f1D n b i = 0 := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  let μ : ℕ → ℝ := fun k => 2 - 2 * Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1))
  have hmul : (μ a - μ b) * ∑ i : Fin n, f1D n a i * f1D n b i = 0 := by
    have h1 : (∑ i : Fin n, lap1D n (f1D n a) i * f1D n b i) =
        μ a * ∑ i : Fin n, f1D n a i * f1D n b i := by
      simp_rw [lap1D_f1D, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [μ]; ring
    have h2 : (∑ i : Fin n, f1D n a i * lap1D n (f1D n b) i) =
        μ b * ∑ i : Fin n, f1D n a i * f1D n b i := by
      simp_rw [lap1D_f1D, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [μ]; ring
    have hsym := lap1D_symm hn (f1D n a) (f1D n b)
    linarith
  have hne : μ a - μ b ≠ 0 := by
    have hpi := Real.pi_pos
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ha_mem : (a : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn1]
      have : (a : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : a ≤ n + 1)
      nlinarith
    have hb_mem : (b : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn1]
      have : (b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : b ≤ n + 1)
      nlinarith
    have harg_ne : (a : ℝ) * Real.pi / ((n : ℝ) + 1) ≠ (b : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      intro heq
      have heq' : (a : ℝ) = (b : ℝ) := by
        have h1 := congr_arg (· * ((n : ℝ) + 1) / Real.pi) heq
        field_simp [hn1.ne', hpi.ne'] at h1
        exact h1
      exact hab (Nat.cast_injective heq')
    have hcos_ne := Real.strictAntiOn_cos.injOn ha_mem hb_mem |>.mt harg_ne
    intro h0
    apply hcos_ne
    dsimp [μ] at h0
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma f1D_norm_sq_pos {n a : ℕ} (hn : 0 < n) (ha : a ∈ Finset.Icc 1 n) :
    0 < ∑ i : Fin n, f1D n a i * f1D n a i := by
  have ha' := Finset.mem_Icc.mp ha
  let i0 : Fin n := ⟨0, hn⟩
  have h0 : 0 < f1D n a i0 := by
    simp only [f1D, i0, Nat.cast_zero, zero_add, mul_one]
    apply Real.sin_pos_of_pos_of_lt_pi
    · have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      positivity
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have : (a : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : a < n + 1)
      nlinarith [Real.pi_pos]
  have hsq : 0 < f1D n a i0 * f1D n a i0 := mul_pos h0 h0
  have hle : f1D n a i0 * f1D n a i0 ≤ ∑ i : Fin n, f1D n a i * f1D n a i :=
    Finset.single_le_sum (fun i _ => mul_self_nonneg (f1D n a i)) (Finset.mem_univ i0)
  linarith

noncomputable def psi (n a b : ℕ) (c : Cell n) : ℝ :=
  f1D n a c.1 * f1D n b c.2

lemma laplacian_psi (n a b : ℕ) :
    laplacian ℝ n (psi n a b) =
      (4 - 2 * Real.cos ((a : ℝ) * Real.pi / ((n : ℝ) + 1)) -
        2 * Real.cos ((b : ℝ) * Real.pi / ((n : ℝ) + 1))) • psi n a b := by
  ext c
  rw [laplacian_apply, sum_adjacent_eq, Pi.smul_apply, smul_eq_mul]
  have h1 := lap1D_f1D n a c.1
  have h2 := lap1D_f1D n b c.2
  simp only [lap1D] at h1 h2
  have hleft : (if h : 0 < c.1.val then psi n a b (⟨c.1.val - 1, by omega⟩, c.2) else 0) +
      (if h : c.1.val + 1 < n then psi n a b (⟨c.1.val + 1, h⟩, c.2) else 0) =
      ((if h : 0 < c.1.val then f1D n a ⟨c.1.val - 1, by omega⟩ else 0) +
      (if h : c.1.val + 1 < n then f1D n a ⟨c.1.val + 1, h⟩ else 0)) * f1D n b c.2 := by
    simp only [psi]; split_ifs <;> ring
  have hright : (if h : 0 < c.2.val then psi n a b (c.1, ⟨c.2.val - 1, by omega⟩) else 0) +
      (if h : c.2.val + 1 < n then psi n a b (c.1, ⟨c.2.val + 1, h⟩) else 0) =
      f1D n a c.1 * ((if h : 0 < c.2.val then f1D n b ⟨c.2.val - 1, by omega⟩ else 0) +
      (if h : c.2.val + 1 < n then f1D n b ⟨c.2.val + 1, h⟩ else 0)) := by
    simp only [psi]; split_ifs <;> ring
  have hassoc : (if h : 0 < c.1.val then psi n a b (⟨c.1.val - 1, by omega⟩, c.2) else 0) +
      (if h : c.1.val + 1 < n then psi n a b (⟨c.1.val + 1, h⟩, c.2) else 0) +
      (if h : 0 < c.2.val then psi n a b (c.1, ⟨c.2.val - 1, by omega⟩) else 0) +
      (if h : c.2.val + 1 < n then psi n a b (c.1, ⟨c.2.val + 1, h⟩) else 0) =
      ((if h : 0 < c.1.val then f1D n a ⟨c.1.val - 1, by omega⟩ else 0) +
      (if h : c.1.val + 1 < n then f1D n a ⟨c.1.val + 1, h⟩ else 0)) * f1D n b c.2 +
      f1D n a c.1 * ((if h : 0 < c.2.val then f1D n b ⟨c.2.val - 1, by omega⟩ else 0) +
      (if h : c.2.val + 1 < n then f1D n b ⟨c.2.val + 1, h⟩ else 0)) := by
    rw [← hleft, ← hright]; ring
  rw [hassoc]
  simp only [psi]
  linear_combination f1D n b c.2 * h1 + f1D n a c.1 * h2

lemma psi_sum_mul (n a b a' b' : ℕ) :
    (∑ c : Cell n, psi n a b c * psi n a' b' c) =
      (∑ i : Fin n, f1D n a i * f1D n a' i) * (∑ j : Fin n, f1D n b j * f1D n b' j) := by
  rw [Fintype.sum_prod_type]
  simp only [psi]
  simp_rw [show ∀ i j : Fin n, f1D n a i * f1D n b j * (f1D n a' i * f1D n b' j) =
      (f1D n a i * f1D n a' i) * (f1D n b j * f1D n b' j) from fun _ _ => by ring]
  rw [← Finset.sum_mul_sum]

lemma psi_linearIndependent {n : ℕ} (hn : 0 < n) :
    LinearIndependent ℝ (fun p : Finset.Icc 1 n × Finset.Icc 1 n => psi n p.1.1 p.2.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have hsum : (∑ c : Cell n, (∑ p : Finset.Icc 1 n × Finset.Icc 1 n, g p • psi n p.1.1 p.2.1) c *
      psi n q.1.1 q.2.1 c) = 0 := by
    rw [hg]
    simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hsum
  rw [Finset.sum_comm] at hsum
  have hterm : ∀ p : Finset.Icc 1 n × Finset.Icc 1 n,
      (∑ c : Cell n, g p * psi n p.1.1 p.2.1 c * psi n q.1.1 q.2.1 c) =
      if p = q then g q * (∑ c : Cell n, psi n q.1.1 q.2.1 c * psi n q.1.1 q.2.1 c) else 0 := by
    intro p
    simp_rw [mul_assoc, ← Finset.mul_sum, psi_sum_mul]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      by_cases hp1 : p.1.1 = q.1.1
      · have hp2 : p.2.1 ≠ q.2.1 := fun h => hpq (Prod.ext (Subtype.ext hp1) (Subtype.ext h))
        rw [f1D_ortho hn p.2.2 q.2.2 hp2, mul_zero, mul_zero]
      · rw [f1D_ortho hn p.1.2 q.1.2 hp1, zero_mul, mul_zero]
  simp_rw [hterm] at hsum
  rw [Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have hnorm : 0 < ∑ c : Cell n, psi n q.1.1 q.2.1 c * psi n q.1.1 q.2.1 c := by
    rw [psi_sum_mul]
    exact mul_pos (f1D_norm_sq_pos hn q.1.2) (f1D_norm_sq_pos hn q.2.2)
  exact (mul_eq_zero.mp hsum).resolve_right hnorm.ne'

noncomputable def basisPsi {n : ℕ} (hn : 0 < n) :
    Basis (Finset.Icc 1 n × Finset.Icc 1 n) ℝ (Cell n → ℝ) :=
  haveI : Nonempty (Finset.Icc 1 n × Finset.Icc 1 n) :=
    ⟨(⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩, ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩)⟩
  basisOfLinearIndependentOfCardEqFinrank (psi_linearIndependent hn) (by
    rw [Fintype.card_prod, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel,
      Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_prod, Fintype.card_fin])

lemma psi_reflect (n a b : ℕ) (c : Cell n) : psi n a b (reflect c) = psi n b a c := by
  simp [psi, reflect, mul_comm]

lemma f1D_rev (n a : ℕ) (i : Fin n) :
    f1D n a i.rev = (-1 : ℝ) ^ (a + 1) * f1D n a i := by
  simp only [f1D, Fin.val_rev]
  have hi : i.val < n := i.isLt
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have harg : (a : ℝ) * (((n - (i.val + 1) : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
      (a : ℝ) * Real.pi - (a : ℝ) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    have hcast : ((n - (i.val + 1) : ℕ) : ℝ) + 1 = (n : ℝ) - (i.val : ℝ) := by
      rw [Nat.cast_sub (by omega : i.val + 1 ≤ n)]
      push_cast
      ring
    rw [hcast]
    field_simp [hn1]
    ring
  rw [harg, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

lemma psi_quarterTurn (n a b : ℕ) (c : Cell n) :
    psi n a b (quarterTurn c) = (-1 : ℝ) ^ (b + 1) * psi n b a c := by
  simp only [psi, quarterTurn, f1D_rev]
  ring

abbrev SymMode (n : ℕ) : Type :=
  Σ h : Finset.Icc 1 ((n + 1) / 2), Finset.Icc h.1 ((n + 1) / 2)

def oddIcc {n : ℕ} (h : Finset.Icc 1 ((n + 1) / 2)) : Finset.Icc 1 n :=
  ⟨2 * h.1 - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h.2).1; omega,
    by have := (Finset.mem_Icc.mp h.2).2; omega⟩⟩

noncomputable def eigval {n : ℕ} (p : SymMode n) : ℝ :=
  4 - 2 * Real.cos ((2 * (p.1.1 : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
    2 * Real.cos ((2 * (p.2.1 : ℝ) - 1) * Real.pi / ((n : ℝ) + 1))

noncomputable def phi {n : ℕ} (p : SymMode n) : SymSubmodule ℝ n :=
  let a := 2 * p.1.1 - 1
  let b := 2 * p.2.1 - 1
  ⟨psi n a b + psi n b a, by
    refine ⟨fun c => ?_, fun c => ?_⟩
    · simp only [Pi.add_apply, psi_quarterTurn]
      have hp1 : 1 ≤ p.1.1 := (Finset.mem_Icc.mp p.1.2).1
      have hp2 : 1 ≤ p.2.1 := hp1.trans (Finset.mem_Icc.mp p.2.2).1
      have ha : (-1 : ℝ) ^ (a + 1) = 1 := by
        have heven : a + 1 = 2 * p.1.1 := by dsimp [a]; omega
        rw [heven, pow_mul]
        norm_num
      have hb : (-1 : ℝ) ^ (b + 1) = 1 := by
        have heven : b + 1 = 2 * p.2.1 := by dsimp [b]; omega
        rw [heven, pow_mul]
        norm_num
      rw [ha, hb, one_mul, one_mul, add_comm]
    · simp only [Pi.add_apply, psi_reflect, add_comm]⟩

lemma laplacianSym_phi {n : ℕ} (p : SymMode n) :
    laplacianSym ℝ n (phi p) = eigval p • phi p := by
  ext c
  change laplacian ℝ n (phi p).1 c = eigval p * (phi p).1 c
  dsimp [phi]
  rw [map_add, laplacian_psi, laplacian_psi]
  have hp1 : 1 ≤ p.1.1 := (Finset.mem_Icc.mp p.1.2).1
  have hp2 : 1 ≤ p.2.1 := hp1.trans (Finset.mem_Icc.mp p.2.2).1
  have hcast1 : ((2 * p.1.1 - 1 : ℕ) : ℝ) = 2 * (p.1.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * p.1.1)]; push_cast; ring
  have hcast2 : ((2 * p.2.1 - 1 : ℕ) : ℝ) = 2 * (p.2.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * p.2.1)]; push_cast; ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcast1, hcast2, eigval]
  ring

lemma phi_repr_apply {n : ℕ} (hn : 0 < n) (p : SymMode n) (x y : Finset.Icc 1 n) :
    (basisPsi hn).repr (phi p).1 (x, y) =
      (if 2 * p.1.1 - 1 = x.1 ∧ 2 * p.2.1 - 1 = y.1 then 1 else 0) +
      (if 2 * p.2.1 - 1 = x.1 ∧ 2 * p.1.1 - 1 = y.1 then 1 else 0) := by
  let a : Finset.Icc 1 n := oddIcc p.1
  let b' : Finset.Icc 1 n := oddIcc ⟨p.2.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp p.1.2).1.trans (Finset.mem_Icc.mp p.2.2).1,
     (Finset.mem_Icc.mp p.2.2).2⟩⟩
  have hphi_eq : (phi p).1 = basisPsi hn (a, b') + basisPsi hn (b', a) := by
    simp [phi, basisPsi, a, b', oddIcc]
  rw [hphi_eq, map_add, Basis.repr_self, Basis.repr_self, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  have h1 : ((a, b') = (x, y)) ↔ (2 * p.1.1 - 1 = x.1 ∧ 2 * p.2.1 - 1 = y.1) := by
    simp [a, b', oddIcc, Prod.ext_iff, Subtype.ext_iff]
  have h2 : ((b', a) = (x, y)) ↔ (2 * p.2.1 - 1 = x.1 ∧ 2 * p.1.1 - 1 = y.1) := by
    simp [a, b', oddIcc, Prod.ext_iff, Subtype.ext_iff]
  simp [h1, h2, eq_comm]

lemma phi_linearIndependent {n : ℕ} (hn : 0 < n) :
    LinearIndependent ℝ (phi (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p₀
  have hval : (∑ p : SymMode n, g p • (phi p).1) = 0 := by
    have hsub := congr_arg Subtype.val hg
    simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hsub
  let x₀ : Finset.Icc 1 n := oddIcc p₀.1
  let y₀ : Finset.Icc 1 n := oddIcc ⟨p₀.2.1,
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp p₀.1.2).1.trans (Finset.mem_Icc.mp p₀.2.2).1,
      (Finset.mem_Icc.mp p₀.2.2).2⟩⟩
  have hrepr : (basisPsi hn).repr (∑ p : SymMode n, g p • (phi p).1) (x₀, y₀) = 0 := by
    rw [hval, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [map_sum] at hrepr
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hrepr
  have h01 := (Finset.mem_Icc.mp p₀.1.2).1
  have h02 := h01.trans (Finset.mem_Icc.mp p₀.2.2).1
  have hx₀ : x₀.1 = 2 * p₀.1.1 - 1 := rfl
  have hy₀ : y₀.1 = 2 * p₀.2.1 - 1 := rfl
  have hterm : ∀ p : SymMode n,
      (basisPsi hn).repr (phi p).1 (x₀, y₀) =
        if p = p₀ then (if p₀.1.1 = p₀.2.1 then (2 : ℝ) else 1) else 0 := by
    intro p
    rw [phi_repr_apply, hx₀, hy₀]
    have hp1 := (Finset.mem_Icc.mp p.1.2).1
    have hp2 := hp1.trans (Finset.mem_Icc.mp p.2.2).1
    have hp12 := (Finset.mem_Icc.mp p.2.2).1
    have h012 := (Finset.mem_Icc.mp p₀.2.2).1
    by_cases hp : p = p₀
    · subst hp
      have h1 : 2 * p.1.1 - 1 = 2 * p.1.1 - 1 ∧ 2 * p.2.1 - 1 = 2 * p.2.1 - 1 := ⟨rfl, rfl⟩
      have h2 : (2 * p.2.1 - 1 = 2 * p.1.1 - 1 ∧ 2 * p.1.1 - 1 = 2 * p.2.1 - 1) ↔
          p.1.1 = p.2.1 := by omega
      rw [if_pos rfl, if_pos h1]
      by_cases heq : p.1.1 = p.2.1
      · rw [if_pos (h2.mpr heq), if_pos heq]; norm_num
      · rw [if_neg (mt h2.mp heq), if_neg heq, add_zero]
    · rw [if_neg hp]
      have h1 : ¬ (2 * p.1.1 - 1 = 2 * p₀.1.1 - 1 ∧ 2 * p.2.1 - 1 = 2 * p₀.2.1 - 1) := by
        intro ⟨e1, e2⟩
        apply hp
        have ep1 : p.1.1 = p₀.1.1 := by omega
        have ep2 : p.2.1 = p₀.2.1 := by omega
        rcases p with ⟨⟨p1, hp1'⟩, ⟨p2, hp2'⟩⟩
        rcases p₀ with ⟨⟨p01, hp01'⟩, ⟨p02, hp02'⟩⟩
        dsimp at ep1 ep2
        subst ep1; subst ep2; rfl
      have h2 : ¬ (2 * p.2.1 - 1 = 2 * p₀.1.1 - 1 ∧ 2 * p.1.1 - 1 = 2 * p₀.2.1 - 1) := by
        intro ⟨e1, e2⟩
        apply hp
        have ep1 : p.1.1 = p₀.1.1 := by omega
        have ep2 : p.2.1 = p₀.2.1 := by omega
        rcases p with ⟨⟨p1, hp1'⟩, ⟨p2, hp2'⟩⟩
        rcases p₀ with ⟨⟨p01, hp01'⟩, ⟨p02, hp02'⟩⟩
        dsimp at ep1 ep2
        subst ep1; subst ep2; rfl
      rw [if_neg h1, if_neg h2, add_zero]
  simp_rw [hterm, mul_ite, mul_zero] at hrepr
  rw [Finset.sum_ite_eq'] at hrepr
  simp only [Finset.mem_univ, ↓reduceIte] at hrepr
  split_ifs at hrepr with heq
  · linarith
  · linarith

lemma phi_span_top {n : ℕ} (hn : 0 < n) :
    ⊤ ≤ Submodule.span ℝ (Set.range (phi (n := n))) := by
  intro v _
  let b := basisPsi hn
  let c : Finset.Icc 1 n → Finset.Icc 1 n → ℝ := fun x y => b.repr v.1 (x, y)
  have hv_expand : v.1 = ∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 • psi n q.1.1 q.2.1 := by
    have h := (b.sum_repr v.1).symm
    simpa [b, basisPsi, c] using h
  have hc_reflect : ∀ x y : Finset.Icc 1 n, c x y = c y x := by
    intro x y
    have hcomp : v.1 ∘ reflect = v.1 := funext v.2.2
    have h1 : (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 • psi n q.1.1 q.2.1) =
        ∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 • psi n q.2.1 q.1.1 := by
      conv_lhs => rw [← hv_expand, ← hcomp]
      rw [hv_expand]
      ext d
      simp [psi_reflect]
    have h2 : b.repr (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 • psi n q.1.1 q.2.1) (x, y) =
        b.repr (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 • psi n q.2.1 q.1.1) (x, y) := by
      rw [h1]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h2
    have hL : (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 * b.repr (psi n q.1.1 q.2.1) (x, y)) =
        c x y := by
      rw [Finset.sum_eq_single (x, y)]
      · have hpsi : psi n x.1 y.1 = b (x, y) := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_same, mul_one]
      · intro q _ hq
        have hpsi : psi n q.1.1 q.2.1 = b q := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hq), mul_zero]
      · simp
    have hR : (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 * b.repr (psi n q.2.1 q.1.1) (x, y)) =
        c y x := by
      rw [Finset.sum_eq_single (y, x)]
      · have hpsi : psi n x.1 y.1 = b (x, y) := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_same, mul_one]
      · intro q _ hq
        have hpsi : psi n q.2.1 q.1.1 = b (q.2, q.1) := by simp [b, basisPsi]
        have hne : (q.2, q.1) ≠ (x, y) := fun h => hq (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
        rw [hpsi, b.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · simp
    rw [hL, hR] at h2
    exact h2
  have hc_qt : ∀ x y : Finset.Icc 1 n, c x y = (-1 : ℝ) ^ (x.1 + 1) * c y x := by
    intro x y
    have hcomp : v.1 ∘ quarterTurn = v.1 := funext v.2.1
    have h1 : (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 • psi n q.1.1 q.2.1) =
        ∑ q : Finset.Icc 1 n × Finset.Icc 1 n,
          (c q.1 q.2 * (-1 : ℝ) ^ (q.2.1 + 1)) • psi n q.2.1 q.1.1 := by
      conv_lhs => rw [← hv_expand, ← hcomp]
      rw [hv_expand]
      ext d
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, psi_quarterTurn]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 : b.repr (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 • psi n q.1.1 q.2.1) (x, y) =
        b.repr (∑ q : Finset.Icc 1 n × Finset.Icc 1 n,
          (c q.1 q.2 * (-1 : ℝ) ^ (q.2.1 + 1)) • psi n q.2.1 q.1.1) (x, y) := by
      rw [h1]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h2
    have hL : (∑ q : Finset.Icc 1 n × Finset.Icc 1 n, c q.1 q.2 * b.repr (psi n q.1.1 q.2.1) (x, y)) =
        c x y := by
      rw [Finset.sum_eq_single (x, y)]
      · have hpsi : psi n x.1 y.1 = b (x, y) := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_same, mul_one]
      · intro q _ hq
        have hpsi : psi n q.1.1 q.2.1 = b q := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hq), mul_zero]
      · simp
    have hR : (∑ q : Finset.Icc 1 n × Finset.Icc 1 n,
        c q.1 q.2 * (-1 : ℝ) ^ (q.2.1 + 1) * b.repr (psi n q.2.1 q.1.1) (x, y)) =
        (-1 : ℝ) ^ (x.1 + 1) * c y x := by
      rw [Finset.sum_eq_single (y, x)]
      · have hpsi : psi n x.1 y.1 = b (x, y) := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_same, mul_one, mul_comm]
      · intro q _ hq
        have hpsi : psi n q.2.1 q.1.1 = b (q.2, q.1) := by simp [b, basisPsi]
        have hne : (q.2, q.1) ≠ (x, y) := fun h => hq (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
        rw [hpsi, b.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · simp
    rw [hL, hR] at h2
    exact h2
  have hc_even_left : ∀ x y : Finset.Icc 1 n, x.1 % 2 = 0 → c x y = 0 := by
    intro x y hx
    have h1 := hc_qt x y
    have h2 := hc_reflect x y
    have hpow : (-1 : ℝ) ^ (x.1 + 1) = -1 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hx
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [hpow, ← h2] at h1
    linarith
  have hc_even_right : ∀ x y : Finset.Icc 1 n, y.1 % 2 = 0 → c x y = 0 := by
    intro x y hy
    rw [hc_reflect]
    exact hc_even_left y x hy
  let coeff : SymMode n → ℝ := fun p =>
    let a := oddIcc p.1
    let b' := oddIcc ⟨p.2.1, Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp p.1.2).1.trans (Finset.mem_Icc.mp p.2.2).1,
       (Finset.mem_Icc.mp p.2.2).2⟩⟩
    if p.1.1 = p.2.1 then c a b' / 2 else c a b'
  have hv_eq : v = ∑ p : SymMode n, coeff p • phi p := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    apply b.repr.injective
    ext q
    rw [hv_expand, map_sum, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have hL : (∑ x : Finset.Icc 1 n × Finset.Icc 1 n, c x.1 x.2 * b.repr (psi n x.1.1 x.2.1) q) =
        c q.1 q.2 := by
      rw [Finset.sum_eq_single q]
      · have hpsi : psi n q.1.1 q.2.1 = b q := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_same, mul_one]
      · intro x _ hx
        have hpsi : psi n x.1.1 x.2.1 = b x := by simp [b, basisPsi]
        rw [hpsi, b.repr_self, Finsupp.single_eq_of_ne hx.symm, mul_zero]
      · simp
    rw [hL]
    rcases q with ⟨x, y⟩
    by_cases hx_even : x.1 % 2 = 0
    · rw [hc_even_left x y hx_even]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      have hrep : b.repr (phi p).1 (x, y) = 0 := by
        rw [show b = basisPsi hn from rfl, phi_repr_apply]
        have hp1 := (Finset.mem_Icc.mp p.1.2).1
        have hp2 := (Finset.mem_Icc.mp p.2.2).1
        have h1 : ¬ (2 * p.1.1 - 1 = x.1 ∧ 2 * p.2.1 - 1 = y.1) := fun ⟨h, _⟩ => by omega
        have h2 : ¬ (2 * p.2.1 - 1 = x.1 ∧ 2 * p.1.1 - 1 = y.1) := fun ⟨h, _⟩ => by omega
        rw [if_neg h1, if_neg h2, add_zero]
      rw [hrep, mul_zero]
    · by_cases hy_even : y.1 % 2 = 0
      · rw [hc_even_right x y hy_even]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        have hrep : b.repr (phi p).1 (x, y) = 0 := by
          rw [show b = basisPsi hn from rfl, phi_repr_apply]
          have hp1 := (Finset.mem_Icc.mp p.1.2).1
          have hp2 := (Finset.mem_Icc.mp p.2.2).1
          have h1 : ¬ (2 * p.1.1 - 1 = x.1 ∧ 2 * p.2.1 - 1 = y.1) := fun ⟨_, h⟩ => by omega
          have h2 : ¬ (2 * p.2.1 - 1 = x.1 ∧ 2 * p.1.1 - 1 = y.1) := fun ⟨_, h⟩ => by omega
          rw [if_neg h1, if_neg h2, add_zero]
        rw [hrep, mul_zero]
      · have hx_odd : x.1 % 2 = 1 := by omega
        have hy_odd : y.1 % 2 = 1 := by omega
        have hx1 := (Finset.mem_Icc.mp x.2).1
        have hx2 := (Finset.mem_Icc.mp x.2).2
        have hy1 := (Finset.mem_Icc.mp y.2).1
        have hy2 := (Finset.mem_Icc.mp y.2).2
        let h : ℕ := (x.1 + 1) / 2
        let k : ℕ := (y.1 + 1) / 2
        have hh : h ∈ Finset.Icc 1 ((n + 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk : k ∈ Finset.Icc 1 ((n + 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        symm
        by_cases hle : h ≤ k
        · let p₀ : SymMode n := ⟨⟨h, hh⟩, ⟨k, Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hk).2⟩⟩⟩
          rw [Finset.sum_eq_single p₀]
          · have hrep : b.repr (phi p₀).1 (x, y) = if h = k then 2 else 1 := by
              rw [show b = basisPsi hn from rfl, phi_repr_apply]
              have h1 : 2 * p₀.1.1 - 1 = x.1 ∧ 2 * p₀.2.1 - 1 = y.1 := by
                dsimp [p₀, h, k]; omega
              have h2 : (2 * p₀.2.1 - 1 = x.1 ∧ 2 * p₀.1.1 - 1 = y.1) ↔ h = k := by
                dsimp [p₀, h, k]; omega
              rw [if_pos h1]
              by_cases hhk : h = k
              · rw [if_pos (h2.mpr hhk), if_pos hhk]; norm_num
              · rw [if_neg (mt h2.mp hhk), if_neg hhk, add_zero]
            have hax : oddIcc p₀.1 = x := by ext; dsimp [p₀, oddIcc, h]; omega
            have hby : oddIcc ⟨p₀.2.1, Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp p₀.1.2).1.trans (Finset.mem_Icc.mp p₀.2.2).1,
                 (Finset.mem_Icc.mp p₀.2.2).2⟩⟩ = y := by
              ext; dsimp [p₀, oddIcc, k]; omega
            rw [hrep]
            dsimp [coeff]
            rw [hax, hby]
            change (if h = k then c x y / 2 else c x y) * (if h = k then 2 else 1) = c x y
            split_ifs <;> ring
          · intro p _ hp
            have hrep : b.repr (phi p).1 (x, y) = 0 := by
              rw [show b = basisPsi hn from rfl, phi_repr_apply]
              have hp12 := (Finset.mem_Icc.mp p.2.2).1
              have h1 : ¬ (2 * p.1.1 - 1 = x.1 ∧ 2 * p.2.1 - 1 = y.1) := by
                intro ⟨e1, e2⟩
                apply hp
                have ep1 : p.1.1 = h := by dsimp [h] at *; omega
                have ep2 : p.2.1 = k := by dsimp [k] at *; omega
                rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
                dsimp at ep1 ep2
                subst ep1; subst ep2; rfl
              have h2 : ¬ (2 * p.2.1 - 1 = x.1 ∧ 2 * p.1.1 - 1 = y.1) := by
                intro ⟨e1, e2⟩
                apply hp
                have ep1 : p.1.1 = h := by dsimp [h, k] at *; omega
                have ep2 : p.2.1 = k := by dsimp [h, k] at *; omega
                rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
                dsimp at ep1 ep2
                subst ep1; subst ep2; rfl
              rw [if_neg h1, if_neg h2, add_zero]
            rw [hrep, mul_zero]
          · simp
        · have hklt : k < h := Nat.lt_of_not_le hle
          let p₀ : SymMode n := ⟨⟨k, hk⟩, ⟨h, Finset.mem_Icc.mpr ⟨hklt.le, (Finset.mem_Icc.mp hh).2⟩⟩⟩
          rw [Finset.sum_eq_single p₀]
          · have hrep : b.repr (phi p₀).1 (x, y) = 1 := by
              rw [show b = basisPsi hn from rfl, phi_repr_apply]
              have h1 : ¬ (2 * p₀.1.1 - 1 = x.1 ∧ 2 * p₀.2.1 - 1 = y.1) := by
                dsimp [p₀, h, k]; omega
              have h2 : 2 * p₀.2.1 - 1 = x.1 ∧ 2 * p₀.1.1 - 1 = y.1 := by
                dsimp [p₀, h, k]; omega
              rw [if_neg h1, if_pos h2, zero_add]
            have hay : oddIcc p₀.1 = y := by ext; dsimp [p₀, oddIcc, k]; omega
            have hbx : oddIcc ⟨p₀.2.1, Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp p₀.1.2).1.trans (Finset.mem_Icc.mp p₀.2.2).1,
                 (Finset.mem_Icc.mp p₀.2.2).2⟩⟩ = x := by
              ext; dsimp [p₀, oddIcc, h]; omega
            have hne : p₀.1.1 ≠ p₀.2.1 := by dsimp [p₀]; omega
            rw [hrep]
            dsimp [coeff]
            rw [hay, hbx, if_neg hne, hc_reflect y x, mul_one]
          · intro p _ hp
            have hrep : b.repr (phi p).1 (x, y) = 0 := by
              rw [show b = basisPsi hn from rfl, phi_repr_apply]
              have hp12 := (Finset.mem_Icc.mp p.2.2).1
              have h1 : ¬ (2 * p.1.1 - 1 = x.1 ∧ 2 * p.2.1 - 1 = y.1) := by
                intro ⟨e1, e2⟩
                dsimp [h, k] at *
                omega
              have h2 : ¬ (2 * p.2.1 - 1 = x.1 ∧ 2 * p.1.1 - 1 = y.1) := by
                intro ⟨e1, e2⟩
                apply hp
                have ep1 : p.1.1 = k := by dsimp [k] at *; omega
                have ep2 : p.2.1 = h := by dsimp [h] at *; omega
                rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
                dsimp at ep1 ep2
                subst ep1; subst ep2; rfl
              rw [if_neg h1, if_neg h2, add_zero]
            rw [hrep, mul_zero]
          · simp
  rw [hv_eq]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

lemma det_laplacianSym_real {n : ℕ} (hn : 0 < n) :
    LinearMap.det (laplacianSym ℝ n) =
      ∏ h ∈ Finset.Icc 1 ((n + 1) / 2), ∏ k ∈ Finset.Icc h ((n + 1) / 2),
        (4 - 2 * Real.cos ((2 * (h : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
          2 * Real.cos ((2 * (k : ℝ) - 1) * Real.pi / ((n : ℝ) + 1))) := by
  let bPhi : Basis (SymMode n) ℝ (SymSubmodule ℝ n) :=
    Basis.mk (phi_linearIndependent hn) (phi_span_top hn)
  rw [← LinearMap.det_toMatrix bPhi]
  have hmat : LinearMap.toMatrix bPhi bPhi (laplacianSym ℝ n) = Matrix.diagonal eigval := by
    ext p q
    have hb : ∀ r : SymMode n, bPhi r = phi r := fun r => Basis.mk_apply _ _ r
    rw [LinearMap.toMatrix_apply, hb q, laplacianSym_phi, map_smul, ← hb q, bPhi.repr_self,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : q = p
    · subst h; simp
    · have h' : p ≠ q := Ne.symm h
      simp [h, h']
  rw [hmat, Matrix.det_diagonal, Fintype.prod_sigma]
  simp only [eigval, Finset.prod_coe_sort_eq_attach]
  have h_inner : ∀ h : ℕ,
      (∏ k ∈ (Finset.Icc h ((n + 1) / 2)).attach,
        (4 - 2 * Real.cos ((2 * (h : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
          2 * Real.cos ((2 * (k.1 : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)))) =
      ∏ k ∈ Finset.Icc h ((n + 1) / 2),
        (4 - 2 * Real.cos ((2 * (h : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
          2 * Real.cos ((2 * (k : ℝ) - 1) * Real.pi / ((n : ℝ) + 1))) :=
    fun h => Finset.prod_attach (Finset.Icc h ((n + 1) / 2)) fun k =>
      (4 - 2 * Real.cos ((2 * (h : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
        2 * Real.cos ((2 * (k : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)))
  simp_rw [h_inner]
  exact Finset.prod_attach (Finset.Icc 1 ((n + 1) / 2)) fun h =>
    ∏ k ∈ Finset.Icc h ((n + 1) / 2),
      (4 - 2 * Real.cos ((2 * (h : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
        2 * Real.cos ((2 * (k : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)))

lemma eigval_pos {n : ℕ} (hn : 0 < n) (p : SymMode n) : 0 < eigval p := by
  have hh := Finset.mem_Icc.mp p.1.2
  have hk := Finset.mem_Icc.mp p.2.2
  have hpi := Real.pi_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcos_lt : ∀ m : ℕ, 1 ≤ m → m ≤ (n + 1) / 2 →
      Real.cos ((2 * (m : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) < 1 := by
    intro m hm1 hm2
    have hlt_pi : (2 * (m : ℝ) - 1) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ hn1]
      have hmn : (2 * m - 1 : ℕ) < n + 1 := by omega
      have hcast : 2 * (m : ℝ) - 1 = ((2 * m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      have : ((2 * m - 1 : ℕ) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hmn
      nlinarith
    have hpos : 0 < (2 * (m : ℝ) - 1) * Real.pi / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      positivity
    calc Real.cos ((2 * (m : ℝ) - 1) * Real.pi / ((n : ℝ) + 1))
        < Real.cos 0 := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hlt_pi.le⟩ hpos
      _ = 1 := Real.cos_zero
  have hc1 := hcos_lt p.1.1 hh.1 hh.2
  have hc2 := hcos_lt p.2.1 (hh.1.trans hk.1) hk.2
  unfold eigval
  linarith

end FourierBasis

lemma orbitBasis_repr_apply {R : Type*} [Semiring R] {n : ℕ} (f : SymSubmodule R n) (c : Cell n) :
    (orbitBasis R n).repr f (Quotient.mk (sameOrbitSetoid n) c) = f.1 c := rfl

lemma orbitBasis_apply_int_cast {n : ℕ} (o : OrbitType n) (c : Cell n) :
    (orbitBasis ℝ n o).1 c = ((orbitBasis ℤ n o).1 c : ℝ) := by
  classical
  rw [← orbitBasis_repr_apply (orbitBasis ℝ n o) c,
      ← orbitBasis_repr_apply (orbitBasis ℤ n o) c,
      Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

lemma det_laplacianSym_int_cast {n : ℕ} :
    ((LinearMap.det (laplacianSym ℤ n) : ℤ) : ℝ) = LinearMap.det (laplacianSym ℝ n) := by
  classical
  letI : Fintype (OrbitType n) := Fintype.ofFinite (OrbitType n)
  let bℤ := orbitBasis ℤ n
  let bℝ := orbitBasis ℝ n
  rw [← LinearMap.det_toMatrix bℤ, ← LinearMap.det_toMatrix bℝ, Int.cast_det]
  refine congr_arg Matrix.det ?_
  ext o' o
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
  have hval : ∀ c : Cell n, (bℝ o).1 c = ((bℤ o).1 c : ℝ) :=
    fun c => orbitBasis_apply_int_cast o c
  have hlap : ∀ c : Cell n, (laplacianSym ℝ n (bℝ o)).1 c =
      ((laplacianSym ℤ n (bℤ o)).1 c : ℝ) := by
    intro c
    change laplacian ℝ n (bℝ o).1 c = ((laplacian ℤ n (bℤ o).1 c : ℤ) : ℝ)
    simp only [laplacian_apply, hval]
    push_cast
    rfl
  refine Quotient.inductionOn o' fun c => ?_
  change ((bℤ.repr (laplacianSym ℤ n (bℤ o)) (Quotient.mk (sameOrbitSetoid n) c) : ℤ) : ℝ) =
    bℝ.repr (laplacianSym ℝ n (bℝ o)) (Quotient.mk (sameOrbitSetoid n) c)
  rw [orbitBasis_repr_apply, orbitBasis_repr_apply]
  exact (hlap c).symm

end OMA.P_oeis_a348567

theorem OMA.solution : type_of% @OMA.S_oeis_a348567.main := by
  intro n
  by_cases hn : n = 0
  · subst hn
    have ha0 : a 0 = 1 := by
      unfold a
      have huniv : {s : Config 0 | Recurrent s ∧ FullySymmetric s} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine ⟨⟨fun ⟨i, _⟩ => i.elim0, fun d => ⟨fun ⟨i, _⟩ => i.elim0, ?_⟩⟩,
          ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨i, _⟩ => i.elim0⟩⟩
        rw [show (fun c : Cell 0 => d c + (fun (x : Cell 0) => x.1.elim0) c) = s from ?_]
        · exact Relation.ReflTransGen.refl
        · ext ⟨i, _⟩; exact i.elim0
      haveI : Unique (Config 0) :=
        ⟨⟨fun ⟨i, _⟩ => i.elim0⟩, fun f => funext fun ⟨i, _⟩ => i.elim0⟩
      rw [huniv, Set.ncard_univ, Nat.card_unique]
    rw [ha0]
    norm_num
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [OMA.P_oeis_a348567.a_eq_natAbs_det hn_pos]
    have hprod_pos : 0 ≤ LinearMap.det (OMA.P_oeis_a348567.laplacianSym ℝ n) := by
      rw [OMA.P_oeis_a348567.det_laplacianSym_real hn_pos]
      refine Finset.prod_nonneg fun h hh => Finset.prod_nonneg fun k hk => ?_
      exact le_of_lt (OMA.P_oeis_a348567.eigval_pos hn_pos ⟨⟨h, hh⟩, ⟨k, hk⟩⟩)
    rw [← OMA.P_oeis_a348567.det_laplacianSym_int_cast] at hprod_pos
    have hdet_nonneg : 0 ≤ LinearMap.det (OMA.P_oeis_a348567.laplacianSym ℤ n) := by
      exact_mod_cast hprod_pos
    have hcast_eq : ((Int.natAbs (LinearMap.det (OMA.P_oeis_a348567.laplacianSym ℤ n)) : ℕ) : ℝ) =
        ((LinearMap.det (OMA.P_oeis_a348567.laplacianSym ℤ n) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg hdet_nonneg]
    rw [hcast_eq,
      OMA.P_oeis_a348567.det_laplacianSym_int_cast,
      OMA.P_oeis_a348567.det_laplacianSym_real hn_pos]
