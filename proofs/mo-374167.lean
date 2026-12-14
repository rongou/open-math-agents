import OMAStatements.S_mo_374167
import Mathlib
-- Problem: Existence of a strong antichain in P(omega)/fin (mo-374167).
-- Credit: @mjkang-estrella
-- Adapted under Apache-2.0 from OpenAI's Lean formalization of
-- "A Counterexample to the Infinite Matroid Packing/Covering Conjecture":
-- https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/InfiniteMatroid
-- The block-density, probe-limit, reservation and transfinite basis constructions
-- are combined and adapted to this Mathlib version. Matroid and rank-descent
-- arguments are omitted. The final selection of representatives modulo finite
-- differences and transfer to the natural numbers are added here.
-- Compatibility lemmas (names differ in this Mathlib version).
lemma ite_eq_left {c : Prop} {inst : Decidable c} {α : Sort*} {a b : α} (h : c) :
    (@ite α c inst a b) = a := if_pos h
lemma dite_eq_left {c : Prop} {inst : Decidable c} {α : Sort*} {a : c → α} {b : ¬c → α} (h : c) :
    @dite α c inst a b = a h := dif_pos h

-- ===== adapted from Basic.lean =====

namespace OAI

open Set Matroid

namespace InfiniteMatroidCounterexample

abbrev D := (m : ℕ) × ((Fin m → Bool) → Bool)
abbrev E0 := D × Bool
abbrev E := ℤ × D

def contractOnto {α : Type*} (M : Matroid α) (C : Set α) : Matroid α :=
  (M.dual ↾ C).dual

def HasPackingCovering {α : Type*} (M₀ M₁ : Matroid α) : Prop :=
  ∃ P C S₀ S₁ I₀ I₁ : Set α,
    Disjoint P C ∧ P ∪ C = M₀.E ∧ M₁.E = M₀.E ∧
    S₀ ⊆ P ∧ S₁ ⊆ P ∧ Disjoint S₀ S₁ ∧
    (M₀ ↾ P).Spanning S₀ ∧ (M₁ ↾ P).Spanning S₁ ∧
    I₀ ⊆ C ∧ I₁ ⊆ C ∧
    (contractOnto M₀ C).Indep I₀ ∧
    (contractOnto M₁ C).Indep I₁ ∧ I₀ ∪ I₁ = C

end InfiniteMatroidCounterexample

end OAI

-- ===== adapted from Cardinality.lean =====

namespace OAI

section

open Set Cardinal

namespace InfiniteMatroidCounterexample

abbrev CIndex := Cardinal.continuum.{0}.ord.ToType

lemma cindex_card : Cardinal.mk CIndex = Cardinal.continuum := Cardinal.mk_ord_toType _

lemma cindex_initial : (Cardinal.mk CIndex).ord = Ordinal.type ((· < ·) : CIndex → CIndex → Prop) := by
  rw [cindex_card, Ordinal.type_toType]

lemma cindex_predecessors (i : CIndex) : Cardinal.mk (Iio i) < Cardinal.continuum := by
  simpa only [cindex_card] using Cardinal.mk_Iio_lt i cindex_initial

lemma cindex_initial_segment (i : CIndex) : Cardinal.mk (Iic i) < Cardinal.continuum := by
  have h : Iic i = insert i (Iio i) := by ext x; simp [le_iff_lt_or_eq, eq_comm, or_comm]
  rw [h]
  apply lt_of_le_of_lt Cardinal.mk_insert_le
  have h0 := cindex_predecessors i
  have hc : ℵ₀ < Cardinal.continuum := Cardinal.aleph0_lt_continuum
  calc
    _ ≤ max (Cardinal.mk (Iio i)) ℵ₀ + max (Cardinal.mk (Iio i)) ℵ₀ :=
      add_le_add (le_max_left _ _) (le_trans Cardinal.one_le_aleph0 (le_max_right _ _))
    _ = max (Cardinal.mk (Iio i)) ℵ₀ := Cardinal.add_eq_self (le_max_right _ _)
    _ < Cardinal.continuum := max_lt h0 hc

/-- Cardinal arithmetic used at each stage; it does not assert regularity of the continuum. -/
lemma finite_union_small {α ι : Type} (hι : Cardinal.mk ι < Cardinal.continuum)
    (F : ι → Set α) (hF : ∀ i, (F i).Finite) :
    Cardinal.mk (⋃ i, F i) < Cardinal.continuum := by
  calc
    Cardinal.mk (⋃ i, F i) ≤ Cardinal.mk ι * ⨆ i, Cardinal.mk (F i) := Cardinal.mk_iUnion_le F
    _ ≤ max (Cardinal.mk ι) ℵ₀ * max (Cardinal.mk ι) ℵ₀ := by
      apply mul_le_mul' (le_max_left _ _)
      apply ciSup_le'
      intro i
      let := (hF i).fintype
      exact (Cardinal.lt_aleph0_of_finite (F i)).le.trans (le_max_right _ _)
    _ = max (Cardinal.mk ι) ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)
    _ < Cardinal.continuum := max_lt hι Cardinal.aleph0_lt_continuum

lemma exists_avoid_finite_family {ι : Type} (hι : Cardinal.mk ι < Cardinal.continuum)
    (F : ι → Set CIndex) (hF : ∀ i, (F i).Finite) :
    ∃ t : CIndex, ∀ i, t ∉ F i := by
  have hcard := finite_union_small hι F hF
  have hn : (⋃ i, F i) ≠ Set.univ := by
    intro heq
    rw [heq, Cardinal.mk_univ, cindex_card] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).mp hn
  exact ⟨t, fun i hi ↦ ht (mem_iUnion.mpr ⟨i, hi⟩)⟩

lemma binary_card : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.mk_fintype, Fintype.card_bool, Cardinal.mk_nat, Cardinal.lift_id, Nat.cast_ofNat]
  exact Cardinal.two_power_aleph0

noncomputable def cindexBinaryEquiv : CIndex ≃ (ℕ → Bool) :=
  Classical.choice (Cardinal.eq.mp (cindex_card.trans binary_card.symm))

/-- Enumeration of all subsets of any countably infinite type, on the initial continuum ordinal. -/
lemma exists_set_enumeration (α : Type) [Countable α] [Infinite α] :
    ∃ f : CIndex → Set α, Function.Surjective f := by
  have hc : Cardinal.mk (Set α) = Cardinal.continuum := by
    rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0]
    rfl
  obtain ⟨e⟩ := Cardinal.eq.mp (cindex_card.trans hc.symm)
  exact ⟨e, e.surjective⟩

lemma cardinal_prod_bool_lt {ι : Type} (hι : Cardinal.mk ι < Cardinal.continuum) :
    Cardinal.mk (ι × Bool) < Cardinal.continuum := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  have hb : Cardinal.mk Bool ≤ ℵ₀ := (Cardinal.lt_aleph0_of_finite Bool).le
  calc
    _ ≤ max (Cardinal.mk ι) ℵ₀ * max (Cardinal.mk ι) ℵ₀ :=
      mul_le_mul' (le_max_left _ _) (hb.trans (le_max_right _ _))
    _ = max (Cardinal.mk ι) ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)
    _ < Cardinal.continuum := max_lt hι Cardinal.aleph0_lt_continuum
end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Ideals.lean =====

namespace OAI

section

open Set Filter
open scoped symmDiff

namespace InfiniteMatroidCounterexample

structure SubsetIdeal (α : Type*) where
  small : Set α → Prop
  empty : small ∅
  mono : ∀ ⦃X Y⦄, small Y → X ⊆ Y → small X
  union : ∀ ⦃X Y⦄, small X → small Y → small (X ∪ Y)
  proper : ¬ small univ

namespace SubsetIdeal
variable {α : Type*} (K : SubsetIdeal α)

lemma finite_sUnion {S : Set (Set α)} (hS : S.Finite) (h : ∀ X ∈ S, K.small X) :
    K.small (⋃₀ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using K.empty
  | @insert X S hn hS ih =>
    rw [sUnion_insert]
    exact K.union (h X (mem_insert _ _)) (ih (fun Y hY ↦ h Y (mem_insert_of_mem _ hY)))

lemma positive_nonempty {X : Set α} (h : ¬ K.small X) : X.Nonempty := by
  by_contra hn
  exact h ((not_nonempty_iff_eq_empty.mp hn).symm ▸ K.empty)

lemma remove_small {X N : Set α} (hX : ¬ K.small X) (hN : K.small N) :
    ¬ K.small (X \ N) := by
  intro h
  apply hX
  exact K.mono (K.union hN h) (by intro x hx; by_cases hn : x ∈ N; exact Or.inl hn; exact Or.inr ⟨hx, hn⟩)

def ModSubset (X Y : Set α) : Prop := K.small (X \ Y)

lemma modSubset_refl (X : Set α) : K.ModSubset X X := by
  simpa [ModSubset] using K.empty

lemma modSubset_of_subset {X Y : Set α} (h : X ⊆ Y) : K.ModSubset X Y := by
  simpa [ModSubset, sdiff_eq_empty.mpr h] using K.empty

lemma modSubset_trans {X Y Z : Set α} (hXY : K.ModSubset X Y) (hYZ : K.ModSubset Y Z) :
    K.ModSubset X Z := by
  exact K.mono (K.union hXY hYZ) (by intro x; simp only [Set.mem_sdiff, mem_union]; tauto)

lemma modSubset_congr {X X' Y Y' : Set α} (hX : K.small (X ∆ X'))
    (hY : K.small (Y ∆ Y')) : K.ModSubset X Y ↔ K.ModSubset X' Y' := by
  have hXX' : K.ModSubset X X' := K.mono hX (by simp [symmDiff_def])
  have hX'X : K.ModSubset X' X := K.mono hX (by simp [symmDiff_def])
  have hYY' : K.ModSubset Y Y' := K.mono hY (by simp [symmDiff_def])
  have hY'Y : K.ModSubset Y' Y := K.mono hY (by simp [symmDiff_def])
  exact ⟨fun h ↦ K.modSubset_trans (K.modSubset_trans hX'X h) hYY',
    fun h ↦ K.modSubset_trans (K.modSubset_trans hXX' h) hY'Y⟩

end SubsetIdeal

/-- A finite signed column pattern. -/
def columnPattern {α ι : Type*} (G : ι → Set α) (F H : Finset ι) : Set α :=
  {x | (∀ t ∈ F, x ∈ G t) ∧ ∀ t ∈ H, x ∉ G t}

def Forbidden {α ι : Type*} (K : SubsetIdeal α) (G : ι → Set α) (Z : Set α) : Prop :=
  {t | K.ModSubset Z (G t)}.Infinite

lemma forbidden_finite_avoidance {α ι : Type*} (K : SubsetIdeal α) (G : ι → Set α)
    (hpattern : ∀ F H : Finset ι, Disjoint F H → ¬ K.small (columnPattern G F H))
    {N : Set α} (hN : K.small N) (F : Finset ι) {Z : Set (Set α)}
    (hZ : Z.Finite) (hforbid : ∀ z ∈ Z, Forbidden K G z) :
    ({x | (∀ t ∈ F, x ∈ G t)} \ (N ∪ ⋃₀ Z)).Nonempty := by
  classical
  have hchoose : ∀ z : Z, ∃ t, t ∉ F ∧ K.ModSubset z.val (G t) := by
    intro z
    obtain ⟨t, ht, hnot⟩ := (hforbid z.val z.property).exists_notMem_finset F
    exact ⟨t, hnot, ht⟩
  choose t htF htK using hchoose
  let H : Finset ι := hZ.toFinset.attach.image (fun z ↦ t ⟨z.val, hZ.mem_toFinset.mp z.property⟩)
  have hH : ∀ z : Z, t z ∈ H := by
    intro z
    apply Finset.mem_image.mpr
    exact ⟨⟨z.val, hZ.mem_toFinset.mpr z.property⟩, by simp, rfl⟩
  have hdisj : Disjoint F H := by
    apply Finset.disjoint_left.mpr
    intro i hiF hiH
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hiH
    exact htF ⟨z.val, hZ.mem_toFinset.mp z.property⟩ hiF
  let P := columnPattern G F H
  have hp : ¬ K.small P := hpattern F H hdisj
  have hpz : ∀ z ∈ Z, K.small (P ∩ z) := by
    intro z hz
    apply K.mono (htK ⟨z, hz⟩)
    intro x hx
    exact ⟨hx.2, hx.1.2 _ (hH ⟨z, hz⟩)⟩
  have hsmall : K.small (N ∪ ⋃₀ ((fun z ↦ P ∩ z) '' Z)) :=
    K.union hN (K.finite_sUnion (hZ.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hpz z hz))
  obtain ⟨x, hxP, hxnot⟩ := K.positive_nonempty (K.remove_small hp hsmall)
  refine ⟨x, hxP.1, ?_⟩
  rintro (hxN | hxZ)
  · exact hxnot (Or.inl hxN)
  · obtain ⟨z, hz, hxz⟩ := mem_sUnion.mp hxZ
    exact hxnot (Or.inr (mem_sUnion.mpr ⟨P ∩ z, mem_image_of_mem _ hz, hxP, hxz⟩))

/-- The finite-intersection argument produces the required ultrafilter;
no countable completeness or continuum regularity is used. -/
lemma exists_rank_ultrafilter {α ι : Type*} (K : SubsetIdeal α) (G : ι → Set α)
    (hpattern : ∀ F H : Finset ι, Disjoint F H → ¬ K.small (columnPattern G F H)) :
    ∃ U : Ultrafilter α,
      (∀ N, K.small N → N ∉ U) ∧ (∀ t, G t ∈ U) ∧
      (∀ X, X ∈ U → {t | K.ModSubset X (G t)}.Finite) := by
  classical
  let S : Set (Set α) := {s | (∃ N, K.small N ∧ s = Nᶜ) ∨
    (∃ t, s = G t) ∨ (∃ Z, Forbidden K G Z ∧ s = Zᶜ)}
  have hFIP : ∀ T : Finset (Set α), (↑T : Set (Set α)) ⊆ S → (⋂₀ (↑T : Set (Set α))).Nonempty := by
    intro T hTS
    let Ns := {s ∈ T | ∃ N, K.small N ∧ s = Nᶜ}
    let Gs := {s ∈ T | ∃ t, s = G t}
    let Zs := {s ∈ T | ∃ Z, Forbidden K G Z ∧ s = Zᶜ}
    have hNs : ∀ s ∈ Ns, K.small sᶜ := by
      intro s hs
      obtain ⟨N, hN, rfl⟩ := (Finset.mem_filter.mp hs).2
      simpa using hN
    have hGs : ∀ s : {s // s ∈ Gs}, ∃ t, s.val = G t := fun s ↦ (Finset.mem_filter.mp s.property).2
    choose g hg using hGs
    let F : Finset ι := Gs.attach.image g
    let N : Set α := ⋃₀ ((fun s : Set α ↦ sᶜ) '' (↑Ns : Set (Set α)))
    let Z : Set (Set α) := (fun s : Set α ↦ sᶜ) '' (↑Zs : Set (Set α))
    have hN : K.small N := K.finite_sUnion (Ns.finite_toSet.image _)
      (by rintro _ ⟨s, hs, rfl⟩; exact hNs s hs)
    have hZ : Z.Finite := Zs.finite_toSet.image _
    have hforbid : ∀ z ∈ Z, Forbidden K G z := by
      rintro z ⟨s, hs, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (Finset.mem_filter.mp hs).2
      simpa using hz
    obtain ⟨x, hxG, hxNZ⟩ := forbidden_finite_avoidance K G hpattern hN F hZ hforbid
    refine ⟨x, mem_sInter.mpr ?_⟩
    intro s hs
    rcases hTS hs with hsmall | hcol | hforb
    · have hNs' : s ∈ Ns := Finset.mem_filter.mpr ⟨hs, hsmall⟩
      by_contra hxs
      exact hxNZ (Or.inl (mem_sUnion.mpr ⟨sᶜ, mem_image_of_mem _ hNs', hxs⟩))
    · have hGs' : s ∈ Gs := Finset.mem_filter.mpr ⟨hs, hcol⟩
      have heq : s = G (g ⟨s, hGs'⟩) := hg ⟨s, hGs'⟩
      rw [heq]
      exact hxG _ (Finset.mem_image.mpr ⟨⟨s, hGs'⟩, by simp, rfl⟩)
    · have hZs' : s ∈ Zs := Finset.mem_filter.mpr ⟨hs, hforb⟩
      by_contra hxs
      exact hxNZ (Or.inr (mem_sUnion.mpr ⟨sᶜ, mem_image_of_mem _ hZs', hxs⟩))
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hFIP
  refine ⟨U, ?_, ?_, ?_⟩
  · intro N hN
    exact Ultrafilter.compl_mem_iff_notMem.mp (hU (Or.inl ⟨N, hN, rfl⟩))
  · intro t
    exact hU (Or.inr (Or.inl ⟨t, rfl⟩))
  · intro X hX
    by_contra hfin
    have hc : Xᶜ ∈ U := hU (Or.inr (Or.inr ⟨X, hfin, rfl⟩))
    exact (Ultrafilter.compl_mem_iff_notMem.mp hc) hX

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from FiniteCounting.lean =====

namespace OAI

section
open Set
namespace InfiniteMatroidCounterexample

noncomputable def splitFunction {A B V : Type*} (e : A ↪ B) :
    (B → V) ≃ (A → V) × ({b : B // b ∉ Set.range e} → V) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ ↦ V)).trans
    (Equiv.prodCongr ((Equiv.ofInjective e e.injective).arrowCongr (Equiv.refl V)).symm (Equiv.refl _))

@[simp] lemma splitFunction_fst {A B V : Type*} (e : A ↪ B) (f : B → V) :
    (splitFunction e f).1 = fun a ↦ f (e a) := rfl

lemma card_restriction {A B V : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype V]
    (e : A ↪ B) (P : (A → V) → Prop) [DecidablePred P] :
    Fintype.card {f : B → V // P (fun a ↦ f (e a))} =
      Fintype.card {g : A → V // P g} * Fintype.card V ^ (Fintype.card B - Fintype.card A) := by
  classical
  let fs := splitFunction (V := V) e
  have he := (fs.subtypeEquiv (p := fun f ↦ P (fun a ↦ f (e a)))
      (q := fun f ↦ P f.1) (fun f ↦ by simp [fs])).trans Equiv.prodSubtypeFstEquivSubtypeProd
  have hc : Fintype.card {b : B // b ∈ Set.range e} = Fintype.card A :=
    (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm
  rw [Fintype.card_congr he, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_subtype_compl, hc]

lemma function_density_restriction {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (P : (A → Bool) → Prop) [DecidablePred P] :
    (Fintype.card {f : B → Bool // P (fun a ↦ f (e a))} : ℝ) / Fintype.card (B → Bool) =
      (Fintype.card {g : A → Bool // P g} : ℝ) / Fintype.card (A → Bool) := by
  rw [card_restriction]
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hle : Fintype.card A ≤ Fintype.card B := Fintype.card_le_of_injective e e.injective
  have heq : (2:ℝ) ^ Fintype.card B = 2 ^ Fintype.card A * 2 ^ (Fintype.card B - Fintype.card A) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [heq]
  field_simp

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from BlockDensity.lean =====

namespace OAI

section

open Set Filter Finset
open scoped Topology symmDiff

namespace InfiniteMatroidCounterexample

noncomputable def dBlock (m : ℕ) : Finset D :=
  Finset.univ.map ⟨fun f ↦ ⟨m, f⟩, fun _ _ h ↦ by simpa using h⟩

noncomputable def wBlock (m : ℕ) : Finset E0 := (dBlock m).product Finset.univ

@[simp] lemma mem_dBlock (x : D) (m : ℕ) : x ∈ dBlock m ↔ x.1 = m := by
  classical
  rcases x with ⟨k, f⟩
  simp only [dBlock, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, h⟩
    exact congrArg Sigma.fst h.symm
  · intro h
    subst k
    exact ⟨f, rfl⟩

@[simp] lemma mem_wBlock (x : E0) (m : ℕ) : x ∈ wBlock m ↔ x.1.1 = m := by
  simp [wBlock]

@[simp] lemma card_dBlock (m : ℕ) : (dBlock m).card = 2 ^ (2 ^ m) := by
  simp [dBlock]

@[simp] lemma card_wBlock (m : ℕ) : (wBlock m).card = 2 * 2 ^ (2 ^ m) := by
  simp [wBlock, mul_comm]

lemma dBlock_disjoint : Pairwise (fun i j ↦ Disjoint (dBlock i) (dBlock j)) := by
  intro i j hij
  classical
  exact Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ((mem_dBlock x i).mp hxi |>.symm.trans ((mem_dBlock x j).mp hxj))

lemma wBlock_disjoint : Pairwise (fun i j ↦ Disjoint (wBlock i) (wBlock j)) := by
  intro i j hij
  classical
  exact Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ((mem_wBlock x i).mp hxi |>.symm.trans ((mem_wBlock x j).mp hxj))

noncomputable def blockPrefix (n : ℕ) : Finset E0 :=
  (Finset.range n).biUnion wBlock

@[simp] lemma mem_prefix (x : E0) (n : ℕ) : x ∈ blockPrefix n ↔ x.1.1 < n := by
  classical
  simp [blockPrefix]

lemma prefix_mono {n k : ℕ} (hnk : n ≤ k) : blockPrefix n ⊆ blockPrefix k := by
  intro x hx
  exact (mem_prefix x k).mpr ((mem_prefix x n).mp hx |>.trans_le hnk)

lemma card_prefix (n : ℕ) : (blockPrefix n).card = ∑ m ∈ Finset.range n, (wBlock m).card := by
  classical
  exact Finset.card_biUnion (fun i _ j _ hij ↦ wBlock_disjoint hij)

lemma block_growth (m : ℕ) : 2 * ∑ j ∈ Finset.range m, 2 ^ (2 ^ j) ≤ 2 ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ, pow_mul]
    by_cases hm : m = 0
    · subst m
      norm_num
    · have h4 : 4 ≤ 2 ^ (2 ^ m) := by
        calc
          4 = 2 ^ (2 ^ 1) := by norm_num
          _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
      nlinarith

lemma block_prefix_growth {n k : ℕ} (hnk : n ≤ k) :
    2 * (blockPrefix n).card ≤ (wBlock k).card := by
  rw [card_prefix, card_wBlock]
  simp only [card_wBlock, ← Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range n, 2 ^ (2 ^ j) ≤ ∑ j ∈ Finset.range k, 2 ^ (2 ^ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk) (by intros; positivity)
  have hg := block_growth k
  nlinarith

noncomputable def traceFinset {α : Type*} (s : Finset α) (X : Set α) : Finset α := by
  classical
  exact s.filter (· ∈ X)

@[simp] lemma mem_traceFinset {α : Type*} (s : Finset α) (X : Set α) (x : α) :
    x ∈ traceFinset s X ↔ x ∈ s ∧ x ∈ X := by
  classical
  exact Finset.mem_filter

lemma traceFinset_subset {α : Type*} (s : Finset α) (X : Set α) : traceFinset s X ⊆ s := by
  intro x hx
  exact (mem_traceFinset s X x).mp hx |>.1

lemma traceFinset_mono {α : Type*} (s : Finset α) {X Y : Set α} (h : X ⊆ Y) :
    traceFinset s X ⊆ traceFinset s Y := by
  intro x hx
  obtain ⟨hxs, hxX⟩ := (mem_traceFinset s X x).mp hx
  exact (mem_traceFinset s Y x).mpr ⟨hxs, h hxX⟩

@[simp] lemma traceFinset_empty {α : Type*} (s : Finset α) : traceFinset s ∅ = ∅ := by
  ext x
  simp

@[simp] lemma traceFinset_univ {α : Type*} (s : Finset α) : traceFinset s univ = s := by
  ext x
  simp

lemma traceFinset_union {α : Type*} [DecidableEq α] (s : Finset α) (X Y : Set α) :
    traceFinset s (X ∪ Y) = traceFinset s X ∪ traceFinset s Y := by
  ext x
  simp only [mem_traceFinset, Set.mem_union, Finset.mem_union]
  tauto

lemma traceFinset_disjoint {α : Type*} (s : Finset α) {X Y : Set α} (h : Disjoint X Y) :
    Disjoint (traceFinset s X) (traceFinset s Y) := by
  exact Finset.disjoint_left.mpr fun x hx hy ↦
    Set.disjoint_left.mp h ((mem_traceFinset s X x).mp hx).2 ((mem_traceFinset s Y x).mp hy).2

/-- Counting density inside a finite block. -/
noncomputable def finiteDensity {α : Type*} (s : Finset α) (X : Set α) : ℝ :=
  ((traceFinset s X).card : ℝ) / s.card

lemma finiteDensity_nonneg {α : Type*} (s : Finset α) (X : Set α) :
    0 ≤ finiteDensity s X := by
  unfold finiteDensity
  positivity

lemma finiteDensity_le_one {α : Type*} (s : Finset α) (X : Set α) :
    finiteDensity s X ≤ 1 := by
  unfold finiteDensity
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card (traceFinset_subset s X)) (by positivity)

lemma finiteDensity_mono {α : Type*} (s : Finset α) {X Y : Set α} (h : X ⊆ Y) :
    finiteDensity s X ≤ finiteDensity s Y := by
  unfold finiteDensity
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (traceFinset_mono s h)

lemma finiteDensity_union_le {α : Type*} (s : Finset α) (X Y : Set α) :
    finiteDensity s (X ∪ Y) ≤ finiteDensity s X + finiteDensity s Y := by
  classical
  unfold finiteDensity
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [traceFinset_union]
  exact_mod_cast Finset.card_union_le (traceFinset s X) (traceFinset s Y)

lemma finiteDensity_compl {α : Type*} (s : Finset α) (X : Set α) (hs : s.Nonempty) :
    finiteDensity s Xᶜ = 1 - finiteDensity s X := by
  classical
  have hc : (traceFinset s X).card + (traceFinset s Xᶜ).card = s.card := by
    rw [← Finset.card_union_of_disjoint (traceFinset_disjoint s disjoint_compl_right),
      ← traceFinset_union, union_compl_self, traceFinset_univ]
  have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold finiteDensity
  have hc' : ((traceFinset s X).card : ℝ) + ((traceFinset s Xᶜ).card : ℝ) = s.card :=
    by exact_mod_cast hc
  field_simp
  linarith

lemma finiteDensity_union {α : Type*} (s : Finset α) {X Y : Set α} (h : Disjoint X Y) :
    finiteDensity s (X ∪ Y) = finiteDensity s X + finiteDensity s Y := by
  classical
  simp only [finiteDensity, traceFinset_union,
    Finset.card_union_of_disjoint (traceFinset_disjoint s h), Nat.cast_add, add_div]

noncomputable def density (X : Set E0) (m : ℕ) : ℝ := finiteDensity (wBlock m) X

def Small (X : Set E0) : Prop := Tendsto (density X) atTop (𝓝 0)

lemma small_empty : Small ∅ := by
  have heq : density ∅ = fun _ ↦ 0 := by ext m; simp [density, finiteDensity]
  rw [Small, heq]
  exact tendsto_const_nhds

lemma small_subset {X Y : Set E0} (hY : Small Y) (hXY : X ⊆ Y) : Small X := by
  exact squeeze_zero (fun m ↦ finiteDensity_nonneg _ _) (fun m ↦ finiteDensity_mono _ hXY) hY

lemma small_union {X Y : Set E0} (hX : Small X) (hY : Small Y) : Small (X ∪ Y) := by
  have ht : Tendsto (fun m ↦ density X m + density Y m) atTop (𝓝 0) := by
    simpa using hX.add hY
  exact squeeze_zero (fun m ↦ finiteDensity_nonneg _ _) (fun m ↦ finiteDensity_union_le _ _ _) ht

lemma finite_subset_prefix {X : Set E0} (hX : X.Finite) : ∃ n, X ⊆ ↑(blockPrefix n) := by
  induction X, hX using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x X hx hX ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (x.1.1+1), Set.insert_subset ?_ (hn.trans (prefix_mono (le_max_left _ _)))⟩
    exact (mem_prefix _ _).mpr (by omega)

lemma small_finite {X : Set E0} (hX : X.Finite) : Small X := by
  classical
  obtain ⟨N, hN⟩ := finite_subset_prefix hX
  have heq : density X =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have hempty : traceFinset (wBlock m) X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h1 := (mem_prefix x N).mp (hN ((mem_traceFinset (wBlock m) X x).mp hx).2)
      have h2 := (mem_wBlock x m).mp ((mem_traceFinset (wBlock m) X x).mp hx).1
      omega
    simp [density, finiteDensity, hempty]
  exact (tendsto_congr' heq).mpr tendsto_const_nhds

lemma small_univ_false : ¬ Small (univ : Set E0) := by
  have h1 : density univ = fun _ ↦ 1 := by
    ext m
    have hc : ((wBlock m).card : ℝ) ≠ 0 := by simp
    simp only [density, finiteDensity, traceFinset_univ, div_self hc]
  intro h
  rw [Small, h1] at h
  have : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at this

def SameClass (T X : Set E0) : Prop := Small (X ∆ T)

lemma sameClass_refl (T : Set E0) : SameClass T T := by
  simpa [SameClass] using small_empty

lemma sameClass_symm {T X : Set E0} (h : SameClass T X) : SameClass X T := by
  simpa [SameClass, symmDiff_comm] using h

lemma sameClass_trans {T X Y : Set E0} (hX : SameClass T X) (hY : SameClass X Y) : SameClass T Y := by
  exact small_subset (small_union hX hY) (by intro x; simp only [mem_symmDiff, mem_union]; tauto)

lemma sameClass_interval {T I X Y : Set E0} (hI : SameClass T I) (hY : SameClass T Y)
    (hIX : I ⊆ X) (hXY : X ⊆ Y) : SameClass T X := by
  apply small_subset (small_union hI hY)
  intro x hx
  simp only [mem_symmDiff, mem_union] at hx ⊢
  have hi := @hIX x
  have hy := @hXY x
  tauto

noncomputable def tailSup (u : ℕ → ℝ) (n : ℕ) : ℝ := sSup (u '' Ici n)
noncomputable def tailInf (u : ℕ → ℝ) (n : ℕ) : ℝ := sInf (u '' Ici n)

lemma tail_nonempty (u : ℕ → ℝ) (n : ℕ) : (u '' Ici n).Nonempty :=
  ⟨u n, mem_image_of_mem u (mem_Ici.mpr le_rfl)⟩

lemma le_tailSup {u : ℕ → ℝ} (hu : BddAbove (Set.range u)) {n m : ℕ} (hnm : n ≤ m) :
    u m ≤ tailSup u n :=
  le_csSup (hu.mono (image_subset_range _ _)) (mem_image_of_mem u hnm)

lemma tailInf_le {u : ℕ → ℝ} (hu : BddBelow (Set.range u)) {n m : ℕ} (hnm : n ≤ m) :
    tailInf u n ≤ u m :=
  csInf_le (hu.mono (image_subset_range _ _)) (mem_image_of_mem u hnm)

lemma tailSup_le_add {u v : ℕ → ℝ} {n : ℕ} {δ : ℝ}
    (hv : BddAbove (Set.range v)) (h : ∀ m ≥ n, u m ≤ v m + δ) :
    tailSup u n ≤ tailSup v n + δ := by
  apply csSup_le (tail_nonempty u n)
  rintro x ⟨m, hm, rfl⟩
  have hh := le_tailSup hv hm
  linarith [h m hm]

lemma tailInf_le_add {u v : ℕ → ℝ} {n : ℕ} {δ : ℝ}
    (hu : BddBelow (Set.range u)) (h : ∀ m ≥ n, u m ≤ v m + δ) :
    tailInf u n ≤ tailInf v n + δ := by
  have hh : tailInf u n - δ ≤ tailInf v n := by
    apply le_csInf (tail_nonempty v n)
    rintro x ⟨m, hm, rfl⟩
    have h1 := tailInf_le hu hm
    have h2 := h m hm
    linarith
  linarith

lemma tailSup_mono {u v : ℕ → ℝ} {n : ℕ}
    (hv : BddAbove (Set.range v)) (h : ∀ m ≥ n, u m ≤ v m) :
    tailSup u n ≤ tailSup v n := by
  simpa using tailSup_le_add hv (δ := 0) (by simpa using h)

lemma tailInf_mono {u v : ℕ → ℝ} {n : ℕ}
    (hu : BddBelow (Set.range u)) (h : ∀ m ≥ n, u m ≤ v m) :
    tailInf u n ≤ tailInf v n := by
  simpa using tailInf_le_add hu (δ := 0) (by simpa using h)

lemma tailSup_lipschitz {u v : ℕ → ℝ} {n : ℕ} {δ : ℝ}
    (hu : BddAbove (Set.range u)) (hv : BddAbove (Set.range v))
    (h : ∀ m ≥ n, |u m - v m| ≤ δ) : |tailSup u n - tailSup v n| ≤ δ := by
  have hle : ∀ m ≥ n, u m ≤ v m + δ := by
    intro m hm
    have hh := (abs_le.mp (h m hm)).2
    linarith
  have hge : ∀ m ≥ n, v m ≤ u m + δ := by
    intro m hm
    have hh := (abs_le.mp (h m hm)).1
    linarith
  have h1 := tailSup_le_add hv hle
  have h2 := tailSup_le_add hu hge
  rw [abs_le]
  constructor <;> linarith

lemma tailInf_lipschitz {u v : ℕ → ℝ} {n : ℕ} {δ : ℝ}
    (hu : BddBelow (Set.range u)) (hv : BddBelow (Set.range v))
    (h : ∀ m ≥ n, |u m - v m| ≤ δ) : |tailInf u n - tailInf v n| ≤ δ := by
  have hle : ∀ m ≥ n, u m ≤ v m + δ := by
    intro m hm
    have hh := (abs_le.mp (h m hm)).2
    linarith
  have hge : ∀ m ≥ n, v m ≤ u m + δ := by
    intro m hm
    have hh := (abs_le.mp (h m hm)).1
    linarith
  have h1 := tailInf_le_add hu hle
  have h2 := tailInf_le_add hv hge
  rw [abs_le]
  constructor <;> linarith

lemma tailSup_neg (u : ℕ → ℝ) (n : ℕ) : tailSup (-u) n = -tailInf u n := by
  open scoped Pointwise in
    have heq : (-u) '' Ici n = -(u '' Ici n) := by
      ext x
      simp [neg_eq_iff_eq_neg]
  unfold tailSup tailInf
  rw [heq, Real.sSup_neg]

lemma tailInf_neg (u : ℕ → ℝ) (n : ℕ) : tailInf (-u) n = -tailSup u n := by
  open scoped Pointwise in
    have heq : (-u) '' Ici n = -(u '' Ici n) := by
      ext x
      simp [neg_eq_iff_eq_neg]
  unfold tailSup tailInf
  rw [heq, Real.sInf_neg]

/-- The block-density difference d_m^T(X). -/
noncomputable def dProbe (T X : Set E0) (m : ℕ) : ℝ := density X m - density T m

/-- The finite-prefix count difference p_n^T(X). -/
noncomputable def pProbe (T X : Set E0) (n : ℕ) : ℝ :=
  (traceFinset (blockPrefix n) X).card - ((traceFinset (blockPrefix n) T).card : ℝ)

noncomputable def fProbe (T : Set E0) (n : ℕ) (X : Set E0) : ℝ :=
  pProbe T X n + (blockPrefix n).card * (tailSup (dProbe T X) n + tailInf (dProbe T X) n)

lemma dProbe_bounds (T X : Set E0) (m : ℕ) : -1 ≤ dProbe T X m ∧ dProbe T X m ≤ 1 := by
  have hX0 := finiteDensity_nonneg (wBlock m) X
  have hX1 := finiteDensity_le_one (wBlock m) X
  have hT0 := finiteDensity_nonneg (wBlock m) T
  have hT1 := finiteDensity_le_one (wBlock m) T
  dsimp [dProbe, density]
  constructor <;> linarith

lemma dProbe_bddAbove (T X : Set E0) : BddAbove (Set.range (dProbe T X)) := by
  refine ⟨1, ?_⟩
  rintro x ⟨m, rfl⟩
  exact (dProbe_bounds T X m).2

lemma dProbe_bddBelow (T X : Set E0) : BddBelow (Set.range (dProbe T X)) := by
  refine ⟨-1, ?_⟩
  rintro x ⟨m, rfl⟩
  exact (dProbe_bounds T X m).1

lemma dProbe_mono (T : Set E0) {X Y : Set E0} (h : X ⊆ Y) (m : ℕ) :
    dProbe T X m ≤ dProbe T Y m := sub_le_sub_right (finiteDensity_mono _ h) _

lemma pProbe_mono (T : Set E0) {X Y : Set E0} (h : X ⊆ Y) (n : ℕ) :
    pProbe T X n ≤ pProbe T Y n := by
  classical
  apply sub_le_sub_right
  exact_mod_cast Finset.card_le_card (traceFinset_mono (blockPrefix n) h)

lemma fProbe_mono (T : Set E0) {X Y : Set E0} (h : X ⊆ Y) (n : ℕ) :
    fProbe T n X ≤ fProbe T n Y := by
  apply add_le_add (pProbe_mono T h n)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (tailSup_mono (dProbe_bddAbove T Y) (fun m _ ↦ dProbe_mono T h m))
    (tailInf_mono (dProbe_bddBelow T X) (fun m _ ↦ dProbe_mono T h m))

lemma traceFinset_insert {α : Type*} [DecidableEq α] (s : Finset α) (X : Set α)
    (e : α) (he : e ∈ s) : traceFinset s (insert e X) = insert e (traceFinset s X) := by
  ext x
  simp only [mem_traceFinset, Set.mem_insert_iff, Finset.mem_insert]
  constructor
  · rintro ⟨hxs, rfl | hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxs, hx⟩
  · rintro (rfl | ⟨hxs, hx⟩)
    · exact ⟨he, Or.inl rfl⟩
    · exact ⟨hxs, Or.inr hx⟩

lemma traceFinset_insert_of_notMem {α : Type*} (s : Finset α) (X : Set α)
    (e : α) (he : e ∉ s) : traceFinset s (insert e X) = traceFinset s X := by
  ext x
  simp only [mem_traceFinset, Set.mem_insert_iff]
  constructor
  · rintro ⟨hxs, rfl | hx⟩
    · exact (he hxs).elim
    · exact ⟨hxs, hx⟩
  · rintro ⟨hxs, hx⟩
    exact ⟨hxs, Or.inr hx⟩

lemma traceFinset_of_agree {α : Type*} (s : Finset α) {X Y : Set α}
    (h : ∀ x ∈ s, (x ∈ X ↔ x ∈ Y)) : traceFinset s X = traceFinset s Y := by
  ext x
  simp only [mem_traceFinset]
  exact and_congr_right (h x)

lemma trace_card_insert_le {α : Type*} (s : Finset α) (X : Set α) (e : α) :
    (traceFinset s (insert e X)).card ≤ (traceFinset s X).card + 1 := by
  classical
  by_cases he : e ∈ s
  · rw [traceFinset_insert s X e he]
    exact Finset.card_insert_le _ _
  · rw [traceFinset_insert_of_notMem s X e he]
    omega

lemma finiteDensity_insert_le {α : Type*} (s : Finset α) (X : Set α) (e : α) :
    finiteDensity s (insert e X) ≤ finiteDensity s X + 1 / s.card := by
  rw [finiteDensity, finiteDensity, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast trace_card_insert_le s X e

lemma fProbe_insert_le (T X : Set E0) (e : E0) (n : ℕ) :
    fProbe T n (insert e X) ≤ fProbe T n X + 1 := by
  classical
  by_cases hen : e.1.1 < n
  · have ht : dProbe T (insert e X) '' Ici n = dProbe T X '' Ici n := by
      apply Set.image_congr
      intro m hm
      change n ≤ m at hm
      have he : e ∉ wBlock m := by simp only [mem_wBlock]; omega
      simp [dProbe, density, finiteDensity, traceFinset_insert_of_notMem _ _ _ he]
    have hp : pProbe T (insert e X) n ≤ pProbe T X n + 1 := by
      dsimp [pProbe]
      have hc : ((traceFinset (blockPrefix n) (insert e X)).card : ℝ) ≤
          (traceFinset (blockPrefix n) X).card + 1 := by
        exact_mod_cast trace_card_insert_le (blockPrefix n) X e
      linarith
    dsimp [fProbe, tailSup, tailInf]
    rw [ht]
    linarith
  · have hp : pProbe T (insert e X) n = pProbe T X n := by
      simp [pProbe, traceFinset_insert_of_notMem _ _ _ ((mem_prefix e n).not.mpr hen)]
    have hd : ∀ m ≥ n, dProbe T (insert e X) m ≤
        dProbe T X m + 1 / (wBlock e.1.1).card := by
      intro m hm
      by_cases hem : e.1.1 = m
      · subst m
        dsimp [dProbe, density]
        linarith [finiteDensity_insert_le (wBlock e.1.1) X e]
      · have he : e ∉ wBlock m := (mem_wBlock e m).not.mpr hem
        dsimp [dProbe, density, finiteDensity]
        rw [traceFinset_insert_of_notMem _ _ _ he]
        have : (0 : ℝ) ≤ 1 / (wBlock e.1.1).card := by positivity
        linarith
    have hs := tailSup_le_add (dProbe_bddAbove T X) hd
    have hi := tailInf_le_add (dProbe_bddBelow T (insert e X)) hd
    have hg : 2 * ((blockPrefix n).card : ℝ) ≤ (wBlock e.1.1).card := by
      exact_mod_cast block_prefix_growth (Nat.le_of_not_gt hen)
    have hc : (0 : ℝ) < (wBlock e.1.1).card := by simp
    have hm : (blockPrefix n).card * (2 / ((wBlock e.1.1).card : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hc]
      linarith
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hs hi)
      (show (0 : ℝ) ≤ (blockPrefix n).card by positivity)
    dsimp [fProbe]
    rw [hp]
    simp only [div_eq_mul_inv] at hm hmul
    nlinarith

lemma finite_change_eventually {T X Y : Set E0} (hXY : X ⊆ Y)
    (hfin : (Y \ X).Finite) : ∀ᶠ n in atTop,
      fProbe T n Y = fProbe T n X + (Y \ X).ncard := by
  classical
  obtain ⟨N, hN⟩ := finite_subset_prefix hfin
  filter_upwards [eventually_ge_atTop N] with n hn
  have hd : ∀ m ≥ n, dProbe T Y m = dProbe T X m := by
    intro m hm
    suffices htrace : traceFinset (wBlock m) Y = traceFinset (wBlock m) X by
      simp [dProbe, density, finiteDensity, htrace]
    apply traceFinset_of_agree
    intro x hxm
    refine ⟨fun hxY ↦ ?_, fun hxX ↦ hXY hxX⟩
    by_contra hxX
    have hp := (mem_prefix x N).mp (hN ⟨hxY, hxX⟩)
    have hb := (mem_wBlock x m).mp hxm
    omega
  have ht : dProbe T Y '' Ici n = dProbe T X '' Ici n :=
    Set.image_congr (fun m hm ↦ hd m hm)
  have heq : traceFinset (blockPrefix n) (Y \ X) = hfin.toFinset := by
    ext x
    simp only [mem_traceFinset, Set.Finite.mem_toFinset]
    exact ⟨And.right, fun hx ↦ ⟨prefix_mono hn (hN hx), hx⟩⟩
  have hcard : (traceFinset (blockPrefix n) Y).card =
      (traceFinset (blockPrefix n) X).card + (Y \ X).ncard := by
    have hy : Y = X ∪ (Y \ X) := by ext x; simp only [Set.mem_union, Set.mem_sdiff]; have := @hXY x; tauto
    conv_lhs => rw [hy]
    rw [traceFinset_union, Finset.card_union_of_disjoint
      (traceFinset_disjoint _ Set.disjoint_sdiff_right), heq, ← Set.ncard_eq_toFinset_card (Y \ X) hfin]
  dsimp [fProbe, pProbe, tailSup, tailInf]
  rw [ht, hcard]
  push_cast
  ring

lemma dProbe_compl (T X : Set E0) : dProbe Tᶜ Xᶜ = -dProbe T X := by
  ext m
  have hn : (wBlock m).Nonempty := Finset.card_pos.mp (by simp)
  simp only [dProbe, density, finiteDensity_compl _ _ hn, Pi.neg_apply]
  ring

lemma pProbe_compl (T X : Set E0) (n : ℕ) : pProbe Tᶜ Xᶜ n = -pProbe T X n := by
  classical
  have hc (Z : Set E0) : ((traceFinset (blockPrefix n) Z).card : ℝ) +
      (traceFinset (blockPrefix n) Zᶜ).card = (blockPrefix n).card := by
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint
      (traceFinset_disjoint _ disjoint_compl_right), ← traceFinset_union,
      union_compl_self, traceFinset_univ]
  dsimp [pProbe]
  linarith [hc X, hc T]

lemma fProbe_compl (T X : Set E0) (n : ℕ) : fProbe Tᶜ n Xᶜ = -fProbe T n X := by
  simp only [fProbe, pProbe_compl, dProbe_compl, tailSup_neg, tailInf_neg]
  ring

lemma finiteDensity_interval {α : Type*} (s : Finset α) {I X Z Y : Set α}
    (hIX : I ⊆ X) (hXY : X ⊆ Y) (hIZ : I ⊆ Z) (hZY : Z ⊆ Y) :
    |finiteDensity s X - finiteDensity s Z| ≤ finiteDensity s (Y \ I) := by
  have hIY := hIX.trans hXY
  have hy : Y = I ∪ (Y \ I) := by ext x; simp only [Set.mem_union, Set.mem_sdiff]; have := @hIY x; tauto
  have heq : finiteDensity s Y = finiteDensity s I + finiteDensity s (Y \ I) := by
    conv_lhs => rw [hy]
    exact finiteDensity_union s Set.disjoint_sdiff_right
  rw [abs_le]
  have hiX := finiteDensity_mono s hIX
  have hXy := finiteDensity_mono s hXY
  have hiZ := finiteDensity_mono s hIZ
  have hZy := finiteDensity_mono s hZY
  constructor <;> linarith

lemma sameClass_gap {T I Y : Set E0} (hI : SameClass T I) (hY : SameClass T Y) :
    Small (Y \ I) := by
  apply small_subset (small_union hI hY)
  intro x hx
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_symmDiff] at hx ⊢
  tauto

lemma fProbe_variation (T : Set E0) {X Z : Set E0} {n : ℕ} {δ : ℝ}
    (hp : traceFinset (blockPrefix n) X = traceFinset (blockPrefix n) Z)
    (hd : ∀ m ≥ n, |dProbe T X m - dProbe T Z m| ≤ δ) :
    |fProbe T n X - fProbe T n Z| ≤ 2 * (blockPrefix n).card * δ := by
  have hs := tailSup_lipschitz (dProbe_bddAbove T X) (dProbe_bddAbove T Z) hd
  have hi := tailInf_lipschitz (dProbe_bddBelow T X) (dProbe_bddBelow T Z) hd
  have hsum : |(tailSup (dProbe T X) n + tailInf (dProbe T X) n) -
      (tailSup (dProbe T Z) n + tailInf (dProbe T Z) n)| ≤ 2 * δ := by
    calc
      _ = |(tailSup (dProbe T X) n - tailSup (dProbe T Z) n) +
        (tailInf (dProbe T X) n - tailInf (dProbe T Z) n)| := by congr 1; ring
      _ ≤ |tailSup (dProbe T X) n - tailSup (dProbe T Z) n| +
        |tailInf (dProbe T X) n - tailInf (dProbe T Z) n| := abs_add_le _ _
      _ ≤ 2 * δ := by linarith
  have hf : fProbe T n X - fProbe T n Z = (blockPrefix n).card *
      ((tailSup (dProbe T X) n + tailInf (dProbe T X) n) -
      (tailSup (dProbe T Z) n + tailInf (dProbe T Z) n)) := by
    simp only [fProbe, pProbe, hp]
    ring
  rw [hf, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ (blockPrefix n).card by positivity)
  linarith

lemma fProbe_block_continuity {T I Y : Set E0} (hI : SameClass T I) (hY : SameClass T Y)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, j ≤ N ∧ ∀ X Z, I ⊆ X → X ⊆ Y → I ⊆ Z → Z ⊆ Y →
      (∀ x, x.1.1 < N → (x ∈ X ↔ x ∈ Z)) →
      ∀ n ≤ j, |fProbe T n X - fProbe T n Z| < ε := by
  let δ := ε / (2 * ((blockPrefix j).card : ℝ) + 1)
  have hden : (0 : ℝ) < 2 * ((blockPrefix j).card : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have ht := (sameClass_gap hI hY).eventually (gt_mem_nhds hδ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ht
  refine ⟨max j N₀, le_max_left _ _, ?_⟩
  intro X Z hIX hXY hIZ hZY hagree n hnj
  have hnjN : n ≤ max j N₀ := hnj.trans (le_max_left _ _)
  have hp : traceFinset (blockPrefix n) X = traceFinset (blockPrefix n) Z := by
    apply traceFinset_of_agree
    intro x hx
    exact hagree x (((mem_prefix x n).mp hx).trans_le hnjN)
  have hd : ∀ m ≥ n, |dProbe T X m - dProbe T Z m| ≤ δ := by
    intro m hm
    by_cases hmN : m < max j N₀
    · have htr : traceFinset (wBlock m) X = traceFinset (wBlock m) Z := by
        apply traceFinset_of_agree
        intro x hx
        exact hagree x (by simpa only [(mem_wBlock x m).mp hx] using hmN)
      simp [dProbe, density, finiteDensity, htr, hδ.le]
    · have hle : |dProbe T X m - dProbe T Z m| ≤ density (Y \ I) m := by
        dsimp [dProbe, density]
        rw [sub_sub_sub_cancel_right]
        exact finiteDensity_interval (wBlock m) hIX hXY hIZ hZY
      exact hle.trans (hN₀ m (by omega)).le
  have hv := fProbe_variation T hp hd
  have hc : ((blockPrefix n).card : ℝ) ≤ (blockPrefix j).card := by
    exact_mod_cast Finset.card_le_card (prefix_mono hnj)
  have hδeq : δ * (2 * ((blockPrefix j).card : ℝ) + 1) = ε := by
    exact div_mul_cancel₀ ε hden.ne'
  nlinarith

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Cesaro.lean =====

namespace OAI

section
open Filter Finset
open scoped Topology

namespace InfiniteMatroidCounterexample

/-- An elementary weighted Cesàro estimate. -/
lemma weighted_mean_zero (w d : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hc : Tendsto (fun n ↦ ∑ m ∈ range n, w m) atTop atTop)
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∑ m ∈ range n, w m * d m) / (∑ m ∈ range n, w m)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd (ε/2) (by linarith)
  let C := ∑ m ∈ range N, |w m * d m|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hdiv : Tendsto (fun n ↦ C / (∑ m ∈ range n, w m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdiv (ε/2) (by linarith)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hc.eventually (eventually_gt_atTop (0:ℝ)))
  refine ⟨max N (max M L), ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnL : L ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hpos := hL n hnL
  have hb : (∑ m ∈ range n, |w m * d m|) ≤ C + ε/2 * (∑ m ∈ range n, w m) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
    rw [Finset.sum_range_add]
    change C + _ ≤ _
    apply add_le_add_right
    calc
      ∑ m ∈ range k, |w (N+m) * d (N+m)| ≤ ∑ m ∈ range k, ε/2 * w (N+m) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [abs_mul, abs_of_nonneg (hw _), mul_comm]
        apply mul_le_mul_of_nonneg_right _ (hw _)
        have h := hN (N+m) (by omega)
        simpa only [Real.dist_eq, sub_zero] using h.le
      _ = ε/2 * (∑ m ∈ range k, w (N+m)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ε/2 * (∑ m ∈ range (N+k), w m) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [Finset.sum_range_add]
        have := Finset.sum_nonneg (s := range N) (fun m _ ↦ hw m)
        linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos]
  calc
    |∑ m ∈ range n, w m * d m| / (∑ m ∈ range n, w m) ≤
        (C + ε/2 * (∑ m ∈ range n, w m)) / (∑ m ∈ range n, w m) := by
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hb) hpos.le
    _ = C / (∑ m ∈ range n, w m) + ε/2 := by field_simp
    _ < ε := by
      have h := hM n hnM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC hpos.le)] at h
      linarith

/-- A tail supremum of absolute values of a null sequence is again null. -/
lemma tail_absSup_zero (d : ℕ → ℝ) (hb : BddAbove (Set.range (fun n ↦ |d n|)))
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ sSup ((fun m ↦ |d m|) '' Set.Ici n)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd (ε/2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hne : ((fun m ↦ |d m|) '' Set.Ici n).Nonempty := ⟨|d n|, Set.mem_image_of_mem _ (show n ∈ Set.Ici n from (by simp))⟩
  have hb' : BddAbove ((fun m ↦ |d m|) '' Set.Ici n) := hb.mono (Set.image_subset_range ..)
  have hlo : 0 ≤ sSup ((fun m ↦ |d m|) '' Set.Ici n) :=
    (abs_nonneg (d n)).trans (le_csSup hb' (Set.mem_image_of_mem _ (show n ∈ Set.Ici n from (by simp))))
  have hhi : sSup ((fun m ↦ |d m|) '' Set.Ici n) ≤ ε/2 := by
    apply csSup_le hne
    rintro _ ⟨m, hm, rfl⟩
    have h := hN m (hn.trans hm)
    simpa only [Real.dist_eq, sub_zero] using h.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
  linarith

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from ProbeLimits.lean =====

namespace OAI

section
open Set Filter Finset
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

lemma finiteDensity_abs_sub {α : Type*} (s : Finset α) (X Y : Set α) :
    |finiteDensity s X - finiteDensity s Y| ≤ finiteDensity s (X ∆ Y) := by
  apply abs_le.mpr
  constructor
  · have h := (finiteDensity_mono s (show Y ⊆ X ∪ (X ∆ Y) by
      intro x hy; by_cases hx : x ∈ X; exact Or.inl hx
      exact Or.inr (by simp [symmDiff_def, hy, hx]))).trans (finiteDensity_union_le s X (X ∆ Y))
    linarith
  · have h := (finiteDensity_mono s (show X ⊆ Y ∪ (X ∆ Y) by
      intro x hx; by_cases hy : x ∈ Y; exact Or.inl hy
      exact Or.inr (by simp [symmDiff_def, hy, hx]))).trans (finiteDensity_union_le s Y (X ∆ Y))
    linarith

lemma dProbe_zero {T X : Set E0} (hX : SameClass T X) :
    Tendsto (dProbe T X) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ finiteDensity_abs_sub (wBlock m) X T) hX

lemma trace_prefix_card (X : Set E0) (n : ℕ) :
    (traceFinset (blockPrefix n) X).card = ∑ m ∈ range n, (traceFinset (wBlock m) X).card := by
  classical
  have he : traceFinset (blockPrefix n) X = (range n).biUnion (fun m ↦ traceFinset (wBlock m) X) := by
    ext x
    simp [mem_prefix]
  rw [he]
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact (wBlock_disjoint hij).mono (traceFinset_subset _ _) (traceFinset_subset _ _)

lemma prefix_card_atTop : Tendsto (fun n ↦ ((blockPrefix n).card : ℝ)) atTop atTop := by
  have h : ∀ n, n ≤ (blockPrefix n).card := by
    intro n
    rw [card_prefix]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : 1 ≤ (wBlock n).card := by apply Nat.succ_le_of_lt; rw [card_wBlock]; positivity
      omega
  apply tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast h n

lemma pProbe_sum (T X : Set E0) (n : ℕ) :
    pProbe T X n = ∑ m ∈ range n, ((wBlock m).card : ℝ) * dProbe T X m := by
  rw [pProbe, trace_prefix_card, trace_prefix_card]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hc : ((wBlock m).card : ℝ) ≠ 0 := by simp
  simp only [dProbe, density, finiteDensity]
  field_simp

lemma pProbe_normalized_zero {T X : Set E0} (hX : SameClass T X) :
    Tendsto (fun n ↦ pProbe T X n / (blockPrefix n).card) atTop (𝓝 0) := by
  have hc : Tendsto (fun n ↦ ∑ m ∈ range n, ((wBlock m).card : ℝ)) atTop atTop := by
    simpa only [card_prefix, Nat.cast_sum] using prefix_card_atTop
  simpa only [pProbe_sum, card_prefix, Nat.cast_sum] using
    weighted_mean_zero (fun m ↦ ((wBlock m).card : ℝ)) (dProbe T X)
      (fun _ ↦ Nat.cast_nonneg _) hc (dProbe_zero hX)

noncomputable def errorTail (T X : Set E0) (n : ℕ) : ℝ := tailSup (fun m ↦ |dProbe T X m|) n

lemma dProbe_abs_bdd (T X : Set E0) : BddAbove (Set.range (fun m ↦ |dProbe T X m|)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact abs_le.mpr (dProbe_bounds T X m)

lemma errorTail_nonneg (T X : Set E0) (n : ℕ) : 0 ≤ errorTail T X n :=
  (abs_nonneg _).trans (le_tailSup (dProbe_abs_bdd T X) le_rfl)

lemma abs_dProbe_le_errorTail (T X : Set E0) {n m : ℕ} (hnm : n ≤ m) :
    |dProbe T X m| ≤ errorTail T X n := le_tailSup (dProbe_abs_bdd T X) hnm

lemma errorTail_zero {T X : Set E0} (hX : SameClass T X) :
    Tendsto (errorTail T X) atTop (𝓝 0) :=
  tail_absSup_zero _ (dProbe_abs_bdd T X) (dProbe_zero hX)

lemma small_iff_density {G : Set E0} (hG : ¬ Small G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ m, N ≤ m ∧ δ ≤ density G m := by
  by_contra! hn
  apply hG
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hn ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ density G m from finiteDensity_nonneg _ _)]
  exact hN m hm

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from SparsePerturbation.lean =====

namespace OAI

section
open Set Filter Finset
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

lemma exists_strictMono_choice (P : ℕ → ℕ → Prop)
    (hP : ∀ j M, ∃ m, M ≤ m ∧ P j m) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ j, P j (m j) := by
  classical
  choose pick hpick using hP
  let m : ℕ → ℕ := Nat.rec (pick 0 0) (fun j prev ↦ pick (j+1) (prev+1))
  have he0 : m 0 = pick 0 0 := rfl
  have hes (j : ℕ) : m (j+1) = pick (j+1) (m j+1) := rfl
  refine ⟨m, strictMono_nat_of_lt_succ (fun j ↦ ?_), ?_⟩
  · rw [hes]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hpick (j+1) (m j+1)).1
  · intro j
    cases j with
    | zero => exact (hpick 0 0).2
    | succ j => exact (hpick (j+1) (m j+1)).2

lemma block_card_atTop : Tendsto (fun m ↦ ((wBlock m).card : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun m ↦ ?_) prefix_card_atTop
  have h := block_prefix_growth (le_refl m)
  exact_mod_cast (show (blockPrefix m).card ≤ (wBlock m).card by omega)

/-- A sparse collection of finite block selections with prescribed lower spikes. -/
lemma exists_small_spikes {G : Set E0} {δ : ℝ} (_hδ : 0 < δ)
    (hG : ∀ N, ∃ m, N ≤ m ∧ δ ≤ density G m)
    (b : ℕ → ℝ) (hbpos : ∀ j, 0 < b j) (hble : ∀ j, b j ≤ δ)
    (hbzero : Tendsto b atTop (𝓝 0)) (N : ℕ → ℕ) :
    ∃ P : Set E0, P ⊆ G ∧ Small P ∧ ∀ j, ∃ m, N j ≤ m ∧ b j ≤ density P m := by
  classical
  have hwzero : Tendsto (fun m ↦ (1:ℝ)/(wBlock m).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop block_card_atTop
  have hchoose : ∀ j M, ∃ m, M ≤ m ∧ N j ≤ m ∧ δ ≤ density G m ∧
      (1:ℝ)/(wBlock m).card ≤ b j := by
    intro j M
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hwzero.eventually (gt_mem_nhds (hbpos j)))
    obtain ⟨m,hm,hGm⟩ := hG (max M (max (N j) L))
    refine ⟨m,(le_max_left _ _).trans hm,(le_max_left _ _).trans ((le_max_right _ _).trans hm),hGm,?_⟩
    exact (hL m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))).le
  obtain ⟨m,hm,hmp⟩ := exists_strictMono_choice
    (fun j m ↦ N j ≤ m ∧ δ ≤ density G m ∧ (1:ℝ)/(wBlock m).card ≤ b j) hchoose
  have hwpos (j : ℕ) : (0:ℝ) < (wBlock (m j)).card := by rw [card_wBlock]; positivity
  have hselect (j : ℕ) : ∃ s : Finset E0, s ⊆ traceFinset (wBlock (m j)) G ∧
      s.card = ⌈b j * (wBlock (m j)).card⌉₊ := by
    apply Finset.exists_subset_card_eq
    apply Nat.ceil_le.mpr
    have hd := (hmp j).2.1
    change δ ≤ ((traceFinset (wBlock (m j)) G).card : ℝ) / (wBlock (m j)).card at hd
    exact (mul_le_mul_of_nonneg_right (hble j) (hwpos j).le).trans ((le_div_iff₀ (hwpos j)).mp hd)
  choose s hs hcard using hselect
  let P : Set E0 := ⋃ j, (s j : Set E0)
  have hP : P ⊆ G := by
    rintro x ⟨_,⟨j,rfl⟩,hx⟩
    exact ((mem_traceFinset _ _ _).mp (hs j hx)).2
  have hsm (j : ℕ) {x : E0} (hx : x ∈ s j) : x.1.1 = m j :=
    (mem_wBlock _ _).mp (((mem_traceFinset _ _ _).mp (hs j hx)).1)
  have htrace (j : ℕ) : traceFinset (wBlock (m j)) P = s j := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxw,hxP⟩ := mem_traceFinset _ _ _ |>.mp hx
      obtain ⟨i,hxi⟩ := mem_iUnion.mp hxP
      have he : i = j := hm.injective ((hsm i hxi).symm.trans ((mem_wBlock _ _).mp hxw))
      exact he ▸ hxi
    · intro hx
      exact (mem_traceFinset _ _ _).mpr ⟨(mem_wBlock _ _).mpr (hsm j hx), mem_iUnion.mpr ⟨j,hx⟩⟩
  have htrace0 (k : ℕ) (hk : k ∉ Set.range m) : traceFinset (wBlock k) P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxw,hxP⟩ := mem_traceFinset _ _ _ |>.mp hx
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hxP
    exact hk ⟨j,(hsm j hxj).symm.trans ((mem_wBlock _ _).mp hxw)⟩
  have hden (j : ℕ) : b j ≤ density P (m j) ∧ density P (m j) ≤ 2 * b j := by
    change b j ≤ ((traceFinset (wBlock (m j)) P).card : ℝ)/(wBlock (m j)).card ∧
      ((traceFinset (wBlock (m j)) P).card : ℝ)/(wBlock (m j)).card ≤ 2 * b j
    rw [htrace, hcard]
    constructor
    · exact (le_div_iff₀ (hwpos j)).mpr (Nat.le_ceil _)
    · have hc := Nat.ceil_lt_add_one (mul_nonneg (hbpos j).le (hwpos j).le)
      have hi := (div_le_iff₀ (hwpos j)).mp (hmp j).2.2
      apply (div_le_iff₀ (hwpos j)).mpr
      nlinarith
  have hsmall : Small P := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hb2 : Tendsto (fun j ↦ 2 * b j) atTop (𝓝 0) := by simpa using hbzero.const_mul 2
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (hb2.eventually (gt_mem_nhds hε))
    refine ⟨m J,fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ density P k from finiteDensity_nonneg _ _)]
    by_cases hkr : k ∈ Set.range m
    · obtain ⟨j,rfl⟩ := hkr
      exact (hden j).2.trans_lt (hJ j (hm.le_iff_le.mp hk))
    · have hz : density P k = 0 := by simp [density,finiteDensity,htrace0 k hkr]
      rwa [hz]
  exact ⟨P,hP,hsmall,fun j ↦ ⟨m j,(hmp j).1,(hden j).1⟩⟩

lemma strictMono_intervals {N : ℕ → ℕ} (hN : StrictMono N) {n : ℕ} (hn : N 0 ≤ n) :
    ∃ j, N j ≤ n ∧ n < N (j+1) := by
  classical
  let j := Nat.findGreatest (fun j ↦ N j ≤ n) n
  refine ⟨j,Nat.findGreatest_spec (P := fun j ↦ N j ≤ n) (n := n) (Nat.zero_le n) hn,?_⟩
  by_contra! h
  exact Nat.findGreatest_is_greatest (show j < j+1 by omega)
    ((hN.id_le (j+1)).trans h) h

lemma spike_probe_bound {T X P : Set E0} (hXP : Disjoint X P) {n m : ℕ} (hnm : n ≤ m) :
    pProbe T X n + (blockPrefix n).card * (density P m - 2 * errorTail T X n) ≤
      fProbe T n (X ∪ P) := by
  have hsup := le_tailSup (dProbe_bddAbove T (X ∪ P)) hnm
  have heq : dProbe T (X ∪ P) m = dProbe T X m + density P m := by
    rw [dProbe, density, finiteDensity_union _ hXP]
    unfold dProbe density
    ring
  rw [heq] at hsup
  have hlow := (abs_le.mp ((abs_dProbe_le_errorTail T X hnm))).1
  have hinf : -errorTail T X n ≤ tailInf (dProbe T (X ∪ P)) n := by
    change -errorTail T X n ≤ sInf (dProbe T (X ∪ P) '' Ici n)
    apply le_csInf (tail_nonempty (dProbe T (X ∪ P)) n)
    rintro _ ⟨k,hk,rfl⟩
    exact ((abs_le.mp (abs_dProbe_le_errorTail T X hk)).1).trans
      (dProbe_mono T (Set.subset_union_left (s := X) (t := P)) k)
  have hp := pProbe_mono T (show X ⊆ X ∪ P from subset_union_left) n
  have ht : density P m - 2 * errorTail T X n ≤
      tailSup (dProbe T (X ∪ P)) n + tailInf (dProbe T (X ∪ P)) n := by linarith
  exact add_le_add hp (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

lemma positive_pool_add {T X G : Set E0} (hX : SameClass T X)
    (hG : ¬ Small G) (hGX : G ⊆ Xᶜ) :
    ∃ P, P ⊆ G ∧ Small P ∧ Tendsto (fun n ↦ fProbe T n (X ∪ P)) atTop atTop := by
  classical
  obtain ⟨δ,hδ,hδG⟩ := small_iff_density hG
  let b (j : ℕ) : ℝ := δ / (j+1:ℕ)
  have hbpos : ∀ j, 0 < b j := by intro j; dsimp [b]; positivity
  have hble : ∀ j, b j ≤ δ := by
    intro j
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (j+1:ℕ))).mpr
    have : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
    nlinarith
  have hbzero : Tendsto b atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let c (n : ℕ) : ℝ := (blockPrefix n).card
  let err (n : ℕ) : ℝ := |pProbe T X n| / c n + 2 * errorTail T X n + 1 / Real.sqrt (c n)
  have hE : Tendsto err atTop (𝓝 0) := by
    have hab : Tendsto (fun n ↦ |pProbe T X n| / c n) atTop (𝓝 0) := by
      simpa [c, abs_div] using (pProbe_normalized_zero hX).abs
    have hi : Tendsto (fun n ↦ (1:ℝ)/Real.sqrt (c n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp prefix_card_atTop)
    simpa only [zero_add,mul_zero,add_zero] using (hab.add ((errorTail_zero hX).const_mul 2)).add hi
  have hcut : ∀ j M, ∃ N, M ≤ N ∧ 1 ≤ N ∧ ∀ n, N ≤ n → err n ≤ b j := by
    intro j M
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hE.eventually (gt_mem_nhds (hbpos j)))
    refine ⟨max M (max 1 L),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),?_⟩
    exact fun n hn ↦ (hL n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))).le
  obtain ⟨N,hN,hNcut⟩ := exists_strictMono_choice
    (fun j N ↦ 1 ≤ N ∧ ∀ n, N ≤ n → err n ≤ b j) hcut
  obtain ⟨P,hPG,hP,hspike⟩ := exists_small_spikes hδ hδG b hbpos hble hbzero (fun j ↦ N (j+1))
  refine ⟨P,hPG,hP,?_⟩
  have hXP : Disjoint X P := Set.disjoint_left.mpr (fun _ hx hp ↦ hGX (hPG hp) hx)
  have hbound : ∀ᶠ n in atTop, Real.sqrt (c n) ≤ fProbe T n (X ∪ P) := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    obtain ⟨j,hjn,hnj⟩ := strictMono_intervals hN hn
    obtain ⟨m,hm,hbm⟩ := hspike j
    have hs := spike_probe_bound (T := T) hXP (hnj.le.trans hm)
    have hcn : 0 < c n := by
      have hn1 : 1 ≤ n := (hNcut 0).1.trans hn
      have hprefix : 1 ≤ (blockPrefix n).card := by
        have hx : (⟨⟨0,fun _ ↦ false⟩,false⟩ : E0) ∈ blockPrefix n := (mem_prefix _ _).mpr (by change 0 < n; omega)
        exact Finset.card_pos.mpr ⟨_,hx⟩
      change (0:ℝ) < ((blockPrefix n).card : ℝ)
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hprefix)
    have he := (hNcut j).2 n hjn
    change |pProbe T X n| / c n + 2 * errorTail T X n + 1 / Real.sqrt (c n) ≤ b j at he
    have hsqrt : 0 < Real.sqrt (c n) := Real.sqrt_pos.2 hcn
    have hid : c n / Real.sqrt (c n) = Real.sqrt (c n) := by
      apply (div_eq_iff hsqrt.ne').mpr
      simpa only [pow_two] using (Real.sq_sqrt hcn.le).symm
    have hem := mul_le_mul_of_nonneg_right he hcn.le
    have hcne := hcn.ne'
    change pProbe T X n + c n * (density P m - 2 * errorTail T X n) ≤ _ at hs
    have hpabs := neg_abs_le (pProbe T X n)
    have hbmult := mul_le_mul_of_nonneg_left hbm hcn.le
    rw [add_mul, add_mul, div_mul_cancel₀ _ hcne] at hem
    have hm2 : (1 / Real.sqrt (c n)) * c n = Real.sqrt (c n) := by
      rw [one_div, inv_mul_eq_div, hid]
    rw [hm2] at hem
    nlinarith
  exact tendsto_atTop_mono' atTop hbound (Real.tendsto_sqrt_atTop.comp prefix_card_atTop)

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Interpolation.lean =====

namespace OAI

section

open Set Filter
open scoped Topology

namespace InfiniteMatroidCounterexample

/-- Two subsets of ℕ agree on the first `m` labels. -/
def AgreeBelow (X Y : Set ℕ) (m : ℕ) : Prop :=
  ∀ x < m, (x ∈ X ↔ x ∈ Y)

def CylinderContinuous (f : ℕ → Set ℕ → ℝ) (I Y : Set ℕ) : Prop :=
  ∀ j ε, 0 < ε → ∃ m, ∀ X Z,
    I ⊆ X → X ⊆ Y → I ⊆ Z → Z ⊆ Y → AgreeBelow X Z m →
    ∀ n < j, |f n X - f n Z| < ε

/-- Delete, in the usual order of ℕ, the labels not reserved by the
lower endpoint or by the finite prefix. -/
def deletePrefix (I X : Set ℕ) (m k : ℕ) : Set ℕ :=
  {x | x ∈ X ∧ (x ∈ I ∨ x < m ∨ k ≤ x)}

lemma deletePrefix_zero (I X : Set ℕ) (m : ℕ) : deletePrefix I X m 0 = X := by
  ext x
  simp [deletePrefix]

lemma subset_deletePrefix {I X : Set ℕ} (hIX : I ⊆ X) (m k : ℕ) :
    I ⊆ deletePrefix I X m k := by
  intro x hx
  exact ⟨hIX hx, Or.inl hx⟩

lemma deletePrefix_subset (I X : Set ℕ) (m k : ℕ) :
    deletePrefix I X m k ⊆ X := fun _ h ↦ h.1

lemma deletePrefix_antitone (I X : Set ℕ) (m : ℕ) :
    Antitone (deletePrefix I X m) := by
  intro a b hab x hx
  rcases hx with ⟨hx, hi | hm | hb⟩
  · exact ⟨hx, Or.inl hi⟩
  · exact ⟨hx, Or.inr (Or.inl hm)⟩
  · exact ⟨hx, Or.inr (Or.inr (hab.trans hb))⟩

lemma deletePrefix_agree (I X : Set ℕ) (m k : ℕ) :
    AgreeBelow X (deletePrefix I X m k) m := by
  intro x hx
  exact ⟨fun h ↦ ⟨h, Or.inr (Or.inl hx)⟩, fun h ↦ h.1⟩

lemma deletePrefix_step (I X : Set ℕ) (m k : ℕ) :
    deletePrefix I X m k ⊆ insert k (deletePrefix I X m (k+1)) := by
  intro x hx
  by_cases h : x = k
  · exact Or.inl h
  · right
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with hi | hm | hk
    · exact Or.inl hi
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (by omega))

lemma deletePrefix_finite (I X : Set ℕ) (m k : ℕ) :
    (X \ deletePrefix I X m k).Finite := by
  apply (finite_Iio k).subset
  intro x hx
  simp only [mem_Iio]
  by_contra hn
  exact hx.2 ⟨hx.1, Or.inr (Or.inr (by omega))⟩

/-- The limit after every eligible label has been deleted. -/
def deleteTail (I X : Set ℕ) (m : ℕ) : Set ℕ :=
  {x | x ∈ X ∧ (x ∈ I ∨ x < m)}

lemma subset_deleteTail {I X : Set ℕ} (hIX : I ⊆ X) (m : ℕ) :
    I ⊆ deleteTail I X m := fun _ hx ↦ ⟨hIX hx, Or.inl hx⟩

lemma deleteTail_subset (I X : Set ℕ) (m : ℕ) :
    deleteTail I X m ⊆ X := fun _ h ↦ h.1

lemma deleteTail_finite (I X : Set ℕ) (m : ℕ) :
    (deleteTail I X m \ I).Finite := by
  apply (finite_Iio m).subset
  intro x hx
  exact hx.1.2.resolve_left hx.2

lemma deletePrefix_agree_tail (I X : Set ℕ) (m k : ℕ) :
    AgreeBelow (deletePrefix I X m k) (deleteTail I X m) k := by
  intro x hx
  constructor
  · rintro ⟨hX, hi | hm | hk⟩
    · exact ⟨hX, Or.inl hi⟩
    · exact ⟨hX, Or.inr hm⟩
    · omega
  · rintro ⟨hX, hi | hm⟩
    · exact ⟨hX, Or.inl hi⟩
    · exact ⟨hX, Or.inr (Or.inl hm)⟩

/-- One stage of the infinite-endpoint interpolation: the stopping time
is finite, all late probes are reset above -1, and earlier probes lose
less than the prescribed tolerance. -/
lemma deletion_stage
    {f : ℕ → Set ℕ → ℝ} {I Y X : Set ℕ}
    (hcc : CylinderContinuous f I Y)
    (hone : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y →
      (∃ e, B ⊆ insert e A) → f n B ≤ f n A + 1)
    (hlow : ∀ Z, I ⊆ Z → Z ⊆ Y → (Z \ I).Finite →
      ∀ j, ∃ n ≥ j, f n Z < 0)
    (hIX : I ⊆ X) (hXY : X ⊆ Y) (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z, I ⊆ Z ∧ Z ⊆ X ∧ (X \ Z).Finite ∧
      (∃ n ≥ j, f n Z ≤ 0) ∧
      (∀ n < j, |f n X - f n Z| < ε) ∧
      (Z = X ∨ ∀ n ≥ j, -1 ≤ f n Z) := by
  classical
  by_cases hex : ∃ n ≥ j, f n X ≤ 0
  · refine ⟨X, hIX, Subset.rfl, ?_, hex, ?_, Or.inl rfl⟩
    · simp
    · intro n hn
      simpa using hε
  have hpos : ∀ n ≥ j, 0 < f n X := by
    intro n hn
    exact lt_of_not_ge (fun h ↦ hex ⟨n, hn, h⟩)
  obtain ⟨m, hm⟩ := hcc j ε hε
  let T := deleteTail I X m
  have hIT : I ⊆ T := subset_deleteTail hIX m
  have hTY : T ⊆ Y := (deleteTail_subset I X m).trans hXY
  obtain ⟨n, hnj, hn⟩ := hlow T hIT hTY (deleteTail_finite I X m) j
  obtain ⟨k, hk⟩ := hcc (n+1) (-f n T) (neg_pos.mpr hn)
  have happrox := hk (deletePrefix I X m k) T (subset_deletePrefix hIX m k)
    ((deletePrefix_subset I X m k).trans hXY) hIT hTY
    (deletePrefix_agree_tail I X m k) n (Nat.lt_succ_self n)
  have hstop : ∃ k, ∃ n ≥ j, f n (deletePrefix I X m k) ≤ 0 := by
    refine ⟨k, n, hnj, ?_⟩
    have := (abs_lt.mp happrox).2
    linarith
  let k := Nat.find hstop
  have hkstop : ∃ n ≥ j, f n (deletePrefix I X m k) ≤ 0 := Nat.find_spec hstop
  have hk0 : k ≠ 0 := by
    intro hk0
    obtain ⟨n, hnj, hn⟩ := hkstop
    rw [hk0, deletePrefix_zero] at hn
    exact (hpos n hnj).not_ge hn
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev : ∀ n ≥ j, 0 < f n (deletePrefix I X m r) := by
    intro n hnj
    apply lt_of_not_ge
    intro hn
    have hrk : r < k := by omega
    exact Nat.find_min hstop hrk ⟨n, hnj, hn⟩
  refine ⟨deletePrefix I X m k, subset_deletePrefix hIX m k,
    deletePrefix_subset I X m k, deletePrefix_finite I X m k, hkstop, ?_, Or.inr ?_⟩
  · exact hm X (deletePrefix I X m k) hIX hXY (subset_deletePrefix hIX m k)
      ((deletePrefix_subset I X m k).trans hXY) (deletePrefix_agree I X m k)
  · intro n hnj
    have h1 := hone n (deletePrefix I X m (r+1)) (deletePrefix I X m r)
      (subset_deletePrefix hIX m (r+1))
      (deletePrefix_antitone I X m (Nat.le_succ r))
      ((deletePrefix_subset I X m r).trans hXY)
      ⟨r, deletePrefix_step I X m r⟩
    rw [hr]
    have := hprev n hnj
    linarith

lemma antitone_agree_iInter {X : ℕ → Set ℕ} (hX : Antitone X) (m : ℕ) :
    ∃ k, ∀ l ≥ k, AgreeBelow (X l) (⋂ j, X j) m := by
  classical
  induction m with
  | zero => exact ⟨0, fun _ _ _ hx ↦ by omega⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hm : m ∈ ⋂ j, X j
    · refine ⟨k, fun l hl x hx ↦ ?_⟩
      by_cases hxm : x < m
      · exact hk l hl x hxm
      · have hxm : x = m := by omega
        subst x
        exact ⟨fun _ ↦ hm, fun _ ↦ mem_iInter.mp hm l⟩
    · simp only [mem_iInter, not_forall] at hm
      obtain ⟨k', hk'⟩ := hm
      refine ⟨max k k', fun l hl x hx ↦ ?_⟩
      by_cases hxm : x < m
      · exact hk l ((le_max_left _ _).trans hl) x hxm
      · have hxm : x = m := by omega
        subst x
        have hml : m ∉ X l := fun h ↦ hk' (hX ((le_max_right _ _).trans hl) h)
        exact ⟨fun h ↦ (hml h).elim, fun h ↦ mem_iInter.mp h l⟩

lemma CylinderContinuous.tendsto_iInter {f : ℕ → Set ℕ → ℝ} {I Y : Set ℕ}
    (hcc : CylinderContinuous f I Y) {X : ℕ → Set ℕ}
    (hX : Antitone X) (hIX : ∀ j, I ⊆ X j) (hXY : ∀ j, X j ⊆ Y) (n : ℕ) :
    Tendsto (fun j ↦ f n (X j)) atTop (𝓝 (f n (⋂ j, X j))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := hcc (n+1) ε hε
  obtain ⟨k, hk⟩ := antitone_agree_iInter hX m
  refine ⟨k, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  exact hm (X j) (⋂ l, X l) (hIX j) (hXY j)
    (subset_iInter hIX) ((iInter_subset X 0).trans (hXY 0)) (hk j hj)
    n (Nat.lt_succ_self n)

lemma infinite_endpoint_interpolation
    {f : ℕ → Set ℕ → ℝ} {I Y : Set ℕ} (hIY : I ⊆ Y)
    (hcc : CylinderContinuous f I Y)
    (hmono : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y → f n A ≤ f n B)
    (hone : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y →
      (∃ e, B ⊆ insert e A) → f n B ≤ f n A + 1)
    (hlow : ∀ Z, I ⊆ Z → Z ⊆ Y → (Z \ I).Finite →
      ∀ j, ∃ n ≥ j, f n Z < 0)
    (hhigh : ∃ j, ∀ n ≥ j, 0 < f n Y) :
    ∃ Z, I ⊆ Z ∧ Z ⊆ Y ∧
      (∀ j, ∃ n ≥ j, f n Z ≤ 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ j, ∀ n ≥ j, -1 - ε ≤ f n Z) := by
  classical
  let S := {X : Set ℕ // I ⊆ X ∧ X ⊆ Y}
  have hchoose : ∀ j (X : S), ∃ Z : S,
      Z.1 ⊆ X.1 ∧ (X.1 \ Z.1).Finite ∧
      (∃ n ≥ j, f n Z.1 ≤ 0) ∧
      (∀ n < j, |f n X.1 - f n Z.1| < (1/2:ℝ)^j) ∧
      (Z.1 = X.1 ∨ ∀ n ≥ j, -1 ≤ f n Z.1) := by
    intro j X
    obtain ⟨Z, hIZ, hZX, hfin, hneg, hclose, hreset⟩ :=
      deletion_stage hcc hone hlow X.2.1 X.2.2 j ((1/2:ℝ)^j) (by positivity)
    exact ⟨⟨Z, hIZ, hZX.trans X.2.2⟩, hZX, hfin, hneg, hclose, hreset⟩
  choose step hstep using hchoose
  let seq : ℕ → S := Nat.rec ⟨Y, hIY, Subset.rfl⟩ (fun j X ↦ step (j+1) X)
  let X : ℕ → Set ℕ := fun j ↦ (seq j).1
  have hX0 : X 0 = Y := rfl
  have hIX : ∀ j, I ⊆ X j := fun j ↦ (seq j).2.1
  have hXY : ∀ j, X j ⊆ Y := fun j ↦ (seq j).2.2
  have hstage : ∀ j,
      X (j+1) ⊆ X j ∧ (X j \ X (j+1)).Finite ∧
      (∃ n ≥ j+1, f n (X (j+1)) ≤ 0) ∧
      (∀ n < j+1, |f n (X j) - f n (X (j+1))| < (1/2:ℝ)^(j+1)) ∧
      (X (j+1) = X j ∨ ∀ n ≥ j+1, -1 ≤ f n (X (j+1))) := by
    intro j
    exact hstep (j+1) (seq j)
  have hanti : Antitone X := antitone_nat_of_succ_le fun j ↦ (hstage j).1
  let Z := ⋂ j, X j
  have hIZ : I ⊆ Z := subset_iInter hIX
  have hZY : Z ⊆ Y := (iInter_subset X 0).trans (hXY 0)
  have hneg : ∀ j, ∃ n ≥ j, f n Z ≤ 0 := by
    intro j
    obtain ⟨n, hn, hfn⟩ := (hstage j).2.2.1
    exact ⟨n, by omega,
      (hmono n Z (X (j+1)) hIZ (iInter_subset X (j+1)) (hXY (j+1))).trans hfn⟩
  have hreset : ∃ j, ∀ n ≥ j+1, -1 ≤ f n (X (j+1)) := by
    by_contra hn
    push Not at hn
    have heq : ∀ j, X (j+1) = X j := by
      intro j
      rcases (hstage j).2.2.2.2 with h | h
      · exact h
      · obtain ⟨n, hnj, hlt⟩ := hn j
        exact (hlt.not_ge (h n hnj)).elim
    have hconst : ∀ j, X j = Y := by
      intro j
      induction j with
      | zero => exact hX0
      | succ j ih => exact (heq j).trans ih
    obtain ⟨j, hj⟩ := hhigh
    obtain ⟨n, hn, hfn⟩ := (hstage j).2.2.1
    rw [hconst (j+1)] at hfn
    exact (hj n (by omega)).not_ge hfn
  obtain ⟨j₀, hj₀⟩ := hreset
  have hreset_range : ∀ k, j₀+1 ≤ k → ∀ n ≥ k, -1 ≤ f n (X k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hj₀
    | succ k hk ih =>
      intro n hn
      rcases (hstage k).2.2.2.2 with h | h
      · rw [h]
        exact ih n (by omega)
      · exact h n hn
  have hlower : ∀ n, j₀+1 ≤ n → ∀ k ≥ n,
      -1 - (1/2:ℝ)^n + (1/2:ℝ)^k ≤ f n (X k) := by
    intro n hn k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hreset_range n hn n le_rfl
    | succ k hk ih =>
      have hloss := (abs_lt.mp ((hstage k).2.2.2.1 n (by omega))).2
      have hpower : (1/2:ℝ)^(k+1) = (1/2:ℝ)^k / 2 := by rw [pow_succ]; ring
      rw [hpower] at hloss ⊢
      linarith
  have hlower_Z : ∀ n, j₀+1 ≤ n → -1 - (1/2:ℝ)^n ≤ f n Z := by
    intro n hn
    apply ge_of_tendsto (hcc.tendsto_iInter hanti hIX hXY n)
    filter_upwards [eventually_ge_atTop n] with k hk
    have hpow : 0 ≤ (1/2:ℝ)^k := by positivity
    exact (le_add_of_nonneg_right hpow).trans (hlower n hn k hk)
  refine ⟨Z, hIZ, hZY, hneg, ?_⟩
  intro ε hε
  have hpowlim : Tendsto (fun n : ℕ ↦ (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpowlim).2 ε hε)
  refine ⟨max (j₀+1) N, fun n hn ↦ ?_⟩
  have h1 := hlower_Z n ((le_max_left _ _).trans hn)
  have h2 := hN n ((le_max_right _ _).trans hn)
  linarith

/-- Extended lower limiting value of the real probes. -/
noncomputable def probeLiminf {α : Type*} (f : ℕ → Set α → ℝ) (X : Set α) : EReal :=
  liminf (fun n ↦ (f n X : EReal)) atTop

lemma ereal_liminf_add_real (u : ℕ → EReal) (b : ℝ) :
    liminf (fun n ↦ u n + (b : EReal)) atTop = liminf u atTop + (b : EReal) := by
  apply le_antisymm
  · have h := EReal.liminf_add_le (u := fun _ : ℕ ↦ (b : EReal)) (v := u)
      (f := atTop) (Or.inl (by simp)) (Or.inl (by simp))
    simpa [Pi.add_def, add_comm] using h
  · simpa [Pi.add_def] using
      EReal.le_liminf_add (u := u) (v := fun _ : ℕ ↦ (b : EReal)) (f := atTop)

lemma probeLiminf_finite_change {α : Type*} {f : ℕ → Set α → ℝ}
    {X Y : Set α} {b : ℝ} (h : ∀ᶠ n in atTop, f n Y = f n X + b) :
    probeLiminf f Y = probeLiminf f X + (b : EReal) := by
  unfold probeLiminf
  rw [← ereal_liminf_add_real]
  exact liminf_congr (h.mono fun n hn ↦ by simp [hn, EReal.coe_add])

lemma probeLiminf_mono {α : Type*} {f : ℕ → Set α → ℝ}
    {X Y : Set α} (h : ∀ n, f n X ≤ f n Y) :
    probeLiminf f X ≤ probeLiminf f Y := by
  exact liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (h n))

lemma probeLiminf_le_zero {α : Type*} {f : ℕ → Set α → ℝ} {X : Set α}
    (h : ∀ j, ∃ n ≥ j, f n X ≤ 0) : probeLiminf f X ≤ 0 := by
  apply liminf_le_of_frequently_le'
  rw [frequently_atTop]
  simpa using h

lemma probeLiminf_ge_neg_one {α : Type*} {f : ℕ → Set α → ℝ} {X : Set α}
    (h : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ n ≥ j, -1 - ε ≤ f n X) :
    -1 ≤ probeLiminf f X := by
  by_contra hbad
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real (lt_of_not_ge hbad)
  have hr : r < -1 := EReal.coe_lt_coe_iff.mp (by simpa using hr2)
  let ε : ℝ := (-1-r)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨j, hj⟩ := h ε hε
  have hbound : ((-1-ε : ℝ) : EReal) ≤ probeLiminf f X := by
    apply le_liminf_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop j] with n hn
    exact EReal.coe_le_coe_iff.mpr (hj n hn)
  have hstrict : (r : EReal) < ((-1-ε : ℝ) : EReal) := by
    apply EReal.coe_lt_coe_iff.mpr
    dsimp [ε]
    linarith
  exact (hstrict.trans_le hbound).not_ge hr1.le

/-- The half-closed interval used by the lower-limit rule. -/
def LowerBasis {α : Type*} (f : ℕ → Set α → ℝ) (X : Set α) : Prop :=
  -1 < probeLiminf f X ∧ probeLiminf f X ≤ 0

lemma infinite_endpoint_liminf_interpolation
    {f : ℕ → Set ℕ → ℝ} {I Y : Set ℕ} (hIY : I ⊆ Y)
    (hcc : CylinderContinuous f I Y)
    (hmono : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y → f n A ≤ f n B)
    (hone : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y →
      (∃ e, B ⊆ insert e A) → f n B ≤ f n A + 1)
    (hlow : ∀ Z, I ⊆ Z → Z ⊆ Y → (Z \ I).Finite → probeLiminf f Z = ⊥)
    (hhigh : 0 < probeLiminf f Y) :
    ∃ Z, I ⊆ Z ∧ Z ⊆ Y ∧ -1 ≤ probeLiminf f Z ∧ probeLiminf f Z ≤ 0 := by
  have hlow' : ∀ Z, I ⊆ Z → Z ⊆ Y → (Z \ I).Finite →
      ∀ j, ∃ n ≥ j, f n Z < 0 := by
    intro Z hIZ hZY hfin
    have hlim : probeLiminf f Z < 0 := by rw [hlow Z hIZ hZY hfin]; exact EReal.bot_lt_coe 0
    have hh := frequently_lt_of_liminf_lt (u := fun n ↦ (f n Z : EReal)) (h := hlim)
    simpa [frequently_atTop] using hh
  have hhigh' : ∃ j, ∀ n ≥ j, 0 < f n Y := by
    have hh := eventually_lt_of_lt_liminf hhigh
    simpa [eventually_atTop] using hh
  obtain ⟨Z, hIZ, hZY, hneg, hbd⟩ :=
    infinite_endpoint_interpolation hIY hcc hmono hone hlow' hhigh'
  exact ⟨Z, hIZ, hZY, probeLiminf_ge_neg_one hbd, probeLiminf_le_zero hneg⟩

/-- Exact finite-cardinality translation on a fixed interval. -/
def IntervalFiniteShift {α : Type*} (f : ℕ → Set α → ℝ) (I Y : Set α) : Prop :=
  ∀ A B, I ⊆ A → A ⊆ B → B ⊆ Y → (B \ A).Finite →
    probeLiminf f B = probeLiminf f A + ((B \ A).ncard : EReal)

lemma finite_lower_interpolation {α : Type*} {f : ℕ → Set α → ℝ} {I Y : Set α}
    (hIY : I ⊆ Y) (hshift : IntervalFiniteShift f I Y)
    (hlow : probeLiminf f I ≤ -1) (hhigh : 0 < probeLiminf f Y)
    (hbot : probeLiminf f I ≠ ⊥) :
    ∃ B, I ⊆ B ∧ B ⊆ Y ∧ LowerBasis f B := by
  classical
  have htop : probeLiminf f I ≠ ⊤ := ne_top_of_le_ne_top (by simpa only [EReal.coe_neg, EReal.coe_one] using EReal.coe_ne_top (-1)) hlow
  let a := (probeLiminf f I).toReal
  have ha : (a : EReal) = probeLiminf f I := EReal.coe_toReal htop hbot
  have halow : a ≤ -1 := EReal.coe_le_coe_iff.mp (by simpa [ha] using hlow)
  let k : ℕ := ⌊-a⌋₊
  have hk_le : (k : ℝ) ≤ -a := Nat.floor_le (by linarith)
  have hk_gt : -a < (k : ℝ) + 1 := Nat.lt_floor_add_one (-a)
  have hk : -1 < a + k ∧ a + k ≤ 0 := by constructor <;> linarith
  have hchoose : ∃ H : Finset α, (H : Set α) ⊆ Y \ I ∧ H.card = k := by
    by_cases hfin : (Y \ I).Finite
    · have hgap : k ≤ (Y \ I).ncard := by
        by_contra hn
        have hn' : ((Y \ I).ncard : ℝ) < k := by exact_mod_cast lt_of_not_ge hn
        have hy := hshift I Y Subset.rfl hIY Subset.rfl hfin
        have hval : probeLiminf f Y = ((a + (Y \ I).ncard : ℝ) : EReal) := by
          rw [hy, ← ha, EReal.coe_add, EReal.coe_natCast]
        have hpos : 0 < a + (Y \ I).ncard := EReal.coe_lt_coe_iff.mp (by simpa [hval] using hhigh)
        linarith
      have hc : k ≤ hfin.toFinset.card := by simpa only [Set.ncard_eq_toFinset_card _ hfin] using hgap
      obtain ⟨H, hH, hcH⟩ := Finset.exists_subset_card_eq hc
      exact ⟨H, fun x hx ↦ by simpa using hH hx, hcH⟩
    · exact Set.Infinite.exists_subset_card_eq hfin k
  obtain ⟨H, hH, hcard⟩ := hchoose
  let B := I ∪ (H : Set α)
  have hIB : I ⊆ B := subset_union_left
  have hBY : B ⊆ Y := union_subset hIY (hH.trans sdiff_subset)
  have hdiff : B \ I = (H : Set α) := by
    ext x
    have hx := @hH x
    simp only [B, Set.mem_sdiff, mem_union] at hx ⊢
    tauto
  have hval := hshift I B Subset.rfl hIB hBY (by rw [hdiff]; exact H.finite_toSet)
  have hval' : probeLiminf f B = ((a+k : ℝ) : EReal) := by
    simpa [hdiff, hcard, ← ha, EReal.coe_add] using hval
  refine ⟨B, hIB, hBY, ?_⟩
  rw [LowerBasis, hval']
  constructor
  · exact EReal.coe_lt_coe_iff.mpr hk.1
  · exact EReal.coe_le_coe_iff.mpr hk.2

lemma finite_upper_interpolation {α : Type*} {f : ℕ → Set α → ℝ} {I Y : Set α}
    (hIY : I ⊆ Y) (hshift : IntervalFiniteShift f I Y)
    (hlow : probeLiminf f I = ⊥) (hhigh : 0 < probeLiminf f Y)
    (htop : probeLiminf f Y ≠ ⊤) :
    ∃ B, I ⊆ B ∧ B ⊆ Y ∧ LowerBasis f B := by
  classical
  have hbot : probeLiminf f Y ≠ ⊥ := ne_bot_of_gt hhigh
  let b := (probeLiminf f Y).toReal
  have hb : (b : EReal) = probeLiminf f Y := EReal.coe_toReal htop hbot
  have hbpos : 0 < b := EReal.coe_lt_coe_iff.mp (by simpa [hb] using hhigh)
  let k : ℕ := ⌈b⌉₊
  have hk_le : b ≤ (k : ℝ) := Nat.le_ceil b
  have hk_gt : (k : ℝ) < b + 1 := Nat.ceil_lt_add_one hbpos.le
  have hk : -1 < b - k ∧ b - k ≤ 0 := by constructor <;> linarith
  have hgap : (Y \ I).Infinite := by
    intro hfin
    have hh := hshift I Y Subset.rfl hIY Subset.rfl hfin
    rw [hlow, EReal.bot_add] at hh
    exact hbot hh
  obtain ⟨H, hH, hcard⟩ := hgap.exists_subset_card_eq k
  let B := Y \ (H : Set α)
  have hIB : I ⊆ B := by
    intro x hx
    exact ⟨hIY hx, fun h ↦ (hH h).2 hx⟩
  have hBY : B ⊆ Y := sdiff_subset
  have hdiff : Y \ B = (H : Set α) := by
    ext x
    have hx := @hH x
    simp only [B, Set.mem_sdiff] at hx ⊢
    tauto
  have hval := hshift B Y hIB hBY Subset.rfl (by rw [hdiff]; exact H.finite_toSet)
  have hval' : probeLiminf f B = ((b-k : ℝ) : EReal) := by
    have hh := congrArg (fun x : EReal ↦ x - ((k : ℝ) : EReal)) hval
    simpa [hdiff, hcard, ← hb, ← EReal.coe_natCast, EReal.add_sub_cancel_right,
      ← EReal.coe_sub] using hh.symm
  refine ⟨B, hIB, hBY, ?_⟩
  rw [LowerBasis, hval']
  exact ⟨EReal.coe_lt_coe_iff.mpr hk.1, EReal.coe_le_coe_iff.mpr hk.2⟩

/-- The complete local interpolation argument, including both finite
rounding cases and the opposite-infinite-endpoint case. -/
lemma local_interpolation
    {f : ℕ → Set ℕ → ℝ} {I Y : Set ℕ} (hIY : I ⊆ Y)
    (hcc : CylinderContinuous f I Y)
    (hmono : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y → f n A ≤ f n B)
    (hone : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y →
      (∃ e, B ⊆ insert e A) → f n B ≤ f n A + 1)
    (hshift : IntervalFiniteShift f I Y)
    (hlow : probeLiminf f I ≤ -1) (hhigh : 0 < probeLiminf f Y) :
    ∃ B, I ⊆ B ∧ B ⊆ Y ∧ LowerBasis f B := by
  classical
  by_cases hbot : probeLiminf f I = ⊥
  · by_cases htop : probeLiminf f Y = ⊤
    · have hlow' : ∀ Z, I ⊆ Z → Z ⊆ Y → (Z \ I).Finite → probeLiminf f Z = ⊥ := by
        intro Z hIZ hZY hfin
        rw [hshift I Z Subset.rfl hIZ hZY hfin, hbot, EReal.bot_add]
      obtain ⟨Z, hIZ, hZY, hZlo, hZhi⟩ :=
        infinite_endpoint_liminf_interpolation hIY hcc hmono hone hlow' hhigh
      rcases lt_or_eq_of_le hZlo with hZlo | hZeq
      · exact ⟨Z, hIZ, hZY, hZlo, hZhi⟩
      · have hgap : (Y \ Z).Nonempty := by
          by_contra hn
          have hyz : Y ⊆ Z := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hn)
          have hZYeq : Z = Y := Subset.antisymm hZY hyz
          rw [hZYeq, htop] at hZhi
          exact (EReal.coe_lt_top 0).not_ge hZhi
        obtain ⟨e, heY, heZ⟩ := hgap
        have hIBe : I ⊆ insert e Z := hIZ.trans (subset_insert _ _)
        have hBeY : insert e Z ⊆ Y := insert_subset heY hZY
        have hdiff : insert e Z \ Z = {e} := by ext x; simp [heZ]
        have hval := hshift Z (insert e Z) hIZ (subset_insert _ _) hBeY
          (by rw [hdiff]; exact finite_singleton e)
        have hzero : probeLiminf f (insert e Z) = 0 := by
          rw [hdiff, ncard_singleton, ← hZeq] at hval
          have hc : (-1 : EReal) + 1 = 0 := by
            have hh := congrArg (fun r : ℝ ↦ (r : EReal)) (show (-1 : ℝ) + 1 = 0 by ring)
            simpa only [EReal.coe_add, EReal.coe_neg, EReal.coe_one, EReal.coe_zero] using hh
          simpa only [Nat.cast_one, hc] using hval
        refine ⟨insert e Z, hIBe, hBeY, ?_⟩
        simp [LowerBasis, hzero]
    · exact finite_upper_interpolation hIY hshift hbot hhigh htop
  · exact finite_lower_interpolation hIY hshift hlow hhigh hbot

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from LocalBases.lean =====

namespace OAI

section

open Set Filter
open scoped Topology symmDiff

namespace InfiniteMatroidCounterexample

instance d_infinite : Infinite D :=
  Infinite.of_injective (fun m : ℕ ↦ (⟨m, fun _ ↦ false⟩ : D))
    (fun _ _ h ↦ congrArg Sigma.fst h)

instance e0_infinite : Infinite E0 := inferInstance
instance d_countable : Countable D := inferInstance
instance e0_countable : Countable E0 := inferInstance

noncomputable def labelEquiv : E0 ≃ ℕ := by
  letI := Classical.choice (nonempty_denumerable E0)
  exact Denumerable.eqv E0

noncomputable def natProbe (T : Set E0) (n : ℕ) (A : Set ℕ) : ℝ :=
  fProbe T n (labelEquiv ⁻¹' A)

lemma natProbe_cylinder {T I Y : Set E0} (hI : SameClass T I) (hY : SameClass T Y) :
    CylinderContinuous (natProbe T) (labelEquiv.symm ⁻¹' I) (labelEquiv.symm ⁻¹' Y) := by
  classical
  intro j ε hε
  obtain ⟨N, _, hN⟩ := fProbe_block_continuity hI hY j hε
  refine ⟨(blockPrefix N).sup labelEquiv + 1, ?_⟩
  intro X Z hIX hXY hIZ hZY hagree n hnj
  apply hN (labelEquiv ⁻¹' X) (labelEquiv ⁻¹' Z)
  · intro x hx
    exact hIX (by simpa using hx)
  · intro x hx
    simpa using hXY hx
  · intro x hx
    exact hIZ (by simpa using hx)
  · intro x hx
    simpa using hZY hx
  · intro x hx
    apply hagree (labelEquiv x)
    have hle := Finset.le_sup (f := labelEquiv) ((mem_prefix x N).mpr hx)
    omega
  · exact hnj.le

lemma natProbe_shift (T : Set E0) (I Y : Set ℕ) :
    IntervalFiniteShift (natProbe T) I Y := by
  intro A B _ hAB _ hfin
  have hf : (labelEquiv ⁻¹' B \ labelEquiv ⁻¹' A).Finite := by
    rw [← Set.preimage_sdiff]
    exact Set.Finite.preimage labelEquiv.injective.injOn hfin
  have he := finite_change_eventually (T := T) (Set.preimage_mono hAB) hf
  have hc : (labelEquiv ⁻¹' B \ labelEquiv ⁻¹' A).ncard = (B \ A).ncard := by
    rw [← Set.preimage_sdiff]
    exact Set.ncard_preimage_of_injective_subset_range labelEquiv.injective
      (by rw [labelEquiv.surjective.range_eq]; exact subset_univ _)
  rw [hc] at he
  simpa only [probeLiminf, natProbe, EReal.coe_natCast] using probeLiminf_finite_change he

lemma fProbe_interpolation {T I Y : Set E0} (hI : SameClass T I) (hY : SameClass T Y)
    (hIY : I ⊆ Y) (hlow : probeLiminf (fProbe T) I ≤ -1)
    (hhigh : 0 < probeLiminf (fProbe T) Y) :
    ∃ B, I ⊆ B ∧ B ⊆ Y ∧ SameClass T B ∧ LowerBasis (fProbe T) B := by
  have hpre (X : Set E0) : labelEquiv ⁻¹' (labelEquiv.symm ⁻¹' X) = X := by
    ext x
    simp
  have hlim (X : Set E0) : probeLiminf (natProbe T) (labelEquiv.symm ⁻¹' X) =
      probeLiminf (fProbe T) X := by
    simp only [probeLiminf, natProbe, hpre]
  obtain ⟨B, hIB, hBY, hB⟩ := local_interpolation (Set.preimage_mono (f := labelEquiv.symm) hIY)
    (natProbe_cylinder hI hY)
    (fun n A B _ hAB _ ↦ fProbe_mono T (Set.preimage_mono hAB) n)
    (fun n A B _ _ _ h ↦ by
      obtain ⟨e, he⟩ := h
      calc
        natProbe T n B ≤ fProbe T n (insert (labelEquiv.symm e) (labelEquiv ⁻¹' A)) := by
          apply fProbe_mono
          intro x hx
          rcases he hx with heq | hxA
          · left
            exact labelEquiv.injective (by simpa using heq)
          · exact Or.inr hxA
        _ ≤ natProbe T n A + 1 := fProbe_insert_le _ _ _ _)
    (natProbe_shift T _ _) (by rw [hlim]; exact hlow) (by rw [hlim]; exact hhigh)
  have hi : I ⊆ labelEquiv ⁻¹' B := by
    intro x hx
    exact hIB (by simpa using hx)
  have hy : labelEquiv ⁻¹' B ⊆ Y := by
    intro x hx
    simpa using hBY hx
  exact ⟨labelEquiv ⁻¹' B, hi, hy, sameClass_interval hI hY hi hy, hB⟩

def LocalLower (T : Set E0) : Set (Set E0) :=
  {X | SameClass T X ∧ LowerBasis (fProbe T) X}

lemma localLower_antichain (T : Set E0) :
    ∀ ⦃X Y⦄, X ∈ LocalLower T → Y ∈ LocalLower T → X ⊆ Y → X = Y := by
  intro X Y hX hY hXY
  by_contra hne
  obtain ⟨e, heY, heX⟩ := Set.not_subset.mp (fun hYX ↦ hne (Subset.antisymm hXY hYX))
  have hs : probeLiminf (fProbe T) (insert e X) = probeLiminf (fProbe T) X + 1 := by
    have heq : insert e X \ X = {e} := by ext x; simp [heX]
    have he := finite_change_eventually (T := T) (subset_insert e X)
      (show (insert e X \ X).Finite by rw [heq]; exact finite_singleton e)
    simp only [heq, ncard_singleton, Nat.cast_one] at he
    simpa using probeLiminf_finite_change he
  have hm := probeLiminf_mono (fun n ↦ fProbe_mono T (Set.insert_subset heY hXY) n)
  rw [hs] at hm
  have : (0 : EReal) < probeLiminf (fProbe T) X + 1 := by
    have hh := EReal.add_lt_add_right_coe hX.2.1 1
    have hz : (-1 : EReal) + 1 = 0 := by
      change ((-1 : ℝ) : EReal) + ((1 : ℝ) : EReal) = 0
      rw [← EReal.coe_add]
      norm_num
    simpa only [EReal.coe_one, hz] using hh
  exact (this.trans_le hm).not_ge hY.2.2

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from BasisExtension.lean =====

namespace OAI

section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

lemma sameClass_compl {T X : Set E0} (h : SameClass T X) : SameClass Tᶜ Xᶜ := by
  have he : Xᶜ ∆ Tᶜ = X ∆ T := by ext x; simp only [mem_symmDiff, mem_compl_iff]; tauto
  simpa only [SameClass, he] using h

lemma sameClass_add {T X P : Set E0} (h : SameClass T X) (hP : Small P) : SameClass T (X ∪ P) := by
  apply sameClass_trans h
  apply small_subset hP
  intro x hx
  simp only [mem_symmDiff, Set.mem_union] at hx
  tauto

lemma sameClass_delete {T X P : Set E0} (h : SameClass T X) (hP : Small P) : SameClass T (X \ P) := by
  apply sameClass_trans h
  apply small_subset hP
  intro x hx
  simp only [mem_symmDiff, Set.mem_sdiff] at hx
  tauto

lemma positive_sameClass {T X : Set E0} (hT : ¬ Small T) (h : SameClass T X) : ¬ Small X := by
  intro hX
  apply hT
  apply small_subset (small_union hX h)
  intro x hx
  simp only [Set.mem_union, mem_symmDiff]
  tauto

lemma positive_pool_delete {T X G : Set E0} (hX : SameClass T X)
    (hG : ¬ Small G) (hGX : G ⊆ X) :
    ∃ P, P ⊆ G ∧ Small P ∧ Tendsto (fun n ↦ fProbe T n (X \ P)) atTop atBot := by
  obtain ⟨P,hPG,hP,ht⟩ := positive_pool_add (sameClass_compl hX) hG (by simpa using hGX)
  refine ⟨P,hPG,hP,?_⟩
  have he (n : ℕ) : fProbe T n (X \ P) = -fProbe Tᶜ n (Xᶜ ∪ P) := by
    have hc : (X \ P)ᶜ = Xᶜ ∪ P := by ext x; simp only [mem_compl_iff, Set.mem_sdiff, Set.mem_union]; tauto
    rw [← hc, fProbe_compl, neg_neg]
  simpa only [he, Function.comp_def] using (tendsto_neg_atTop_atBot.comp ht)

lemma localLower_self (T : Set E0) : T ∈ LocalLower T := by
  refine ⟨sameClass_refl _,?_⟩
  have hz (n : ℕ) : fProbe T n T = 0 := by
    have hd : dProbe T T = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    have ht (n : ℕ) : tailSup (fun _ ↦ (0:ℝ)) n = 0 ∧ tailInf (fun _ ↦ (0:ℝ)) n = 0 := by
      simp [tailSup, tailInf, (nonempty_Ici (a := n)).image_const]
    simp [fProbe, pProbe, hd, (ht n).1, (ht n).2]
  simp [LowerBasis, probeLiminf, hz]

lemma localLower_swap {T B : Set E0} (hB : B ∈ LocalLower T)
    (e : E0) (he : e ∈ B) (f : E0) (hf : f ∉ B) : insert f (B \ {e}) ∈ LocalLower T := by
  have heq : B \ (B \ {e}) = {e} := by ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; aesop
  have hfq : insert f (B \ {e}) \ (B \ {e}) = {f} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have : f ∉ B \ {e} := fun h ↦ hf h.1
    aesop
  have h1 := finite_change_eventually (T := T) (Set.sdiff_subset : B \ {e} ⊆ B)
    (show (B \ (B \ {e})).Finite by rw [heq]; exact finite_singleton e)
  have h2 := finite_change_eventually (T := T) (subset_insert f (B \ {e}))
    (show (insert f (B \ {e}) \ (B \ {e})).Finite by rw [hfq]; exact finite_singleton f)
  simp only [heq, hfq, ncard_singleton, Nat.cast_one] at h1 h2
  have hevent : ∀ᶠ n in atTop, fProbe T n (insert f (B \ {e})) = fProbe T n B + 0 := by
    filter_upwards [h1,h2] with n hn1 hn2
    rw [hn2, hn1, add_zero]
  have hlim := probeLiminf_finite_change hevent
  simp only [EReal.coe_zero, add_zero] at hlim
  refine ⟨?_,by simpa only [LowerBasis,hlim] using hB.2⟩
  have hclass := sameClass_add (sameClass_delete hB.1 (small_finite (finite_singleton e)))
    (small_finite (finite_singleton f))
  simpa only [Set.union_singleton] using hclass

lemma localLower_correct_up {T X G : Set E0} (hX : SameClass T X)
    (hG : ¬ Small G) (hGX : G ⊆ Xᶜ) (hlo : probeLiminf (fProbe T) X ≤ -1) :
    ∃ B ∈ LocalLower T, X ⊆ B ∧ B ⊆ X ∪ G := by
  obtain ⟨P,hPG,hP,ht⟩ := positive_pool_add hX hG hGX
  have hlim : probeLiminf (fProbe T) (X ∪ P) = ⊤ := (EReal.tendsto_coe_atTop.comp ht).liminf_eq
  obtain ⟨B,hXB,hBP,hBT,hB⟩ := fProbe_interpolation hX (sameClass_add hX hP)
    (Set.subset_union_left) hlo (by rw [hlim]; exact EReal.coe_lt_top 0)
  exact ⟨B,⟨hBT,hB⟩,hXB,hBP.trans (union_subset_union_right X hPG)⟩

lemma localLower_correct_down {T X G : Set E0} (hX : SameClass T X)
    (hG : ¬ Small G) (hGX : G ⊆ X) (hhi : 0 < probeLiminf (fProbe T) X) :
    ∃ B ∈ LocalLower T, X \ G ⊆ B ∧ B ⊆ X := by
  obtain ⟨P,hPG,hP,ht⟩ := positive_pool_delete hX hG hGX
  have hlim : probeLiminf (fProbe T) (X \ P) = ⊥ := (EReal.tendsto_coe_atBot.comp ht).liminf_eq
  obtain ⟨B,hPB,hBX,hBT,hB⟩ := fProbe_interpolation (sameClass_delete hX hP) hX
    sdiff_subset (by rw [hlim]; exact bot_le) hhi
  exact ⟨B,⟨hBT,hB⟩,(Set.sdiff_subset_sdiff_right hPG).trans hPB,hBX⟩

/-- Upper rule with its complement identity built into the definition. -/
def LocalUpper (T : Set E0) : Set (Set E0) := {X | Xᶜ ∈ LocalLower Tᶜ}

lemma localUpper_iff (T X : Set E0) : X ∈ LocalUpper T ↔
    SameClass T X ∧ 0 ≤ limsup (fun n ↦ (fProbe T n X : EReal)) atTop ∧
      limsup (fun n ↦ (fProbe T n X : EReal)) atTop < 1 := by
  have hc : SameClass Tᶜ Xᶜ ↔ SameClass T X :=
    ⟨fun h ↦ by simpa using sameClass_compl h, sameClass_compl⟩
  have he : probeLiminf (fProbe Tᶜ) Xᶜ = -limsup (fun n ↦ (fProbe T n X : EReal)) atTop := by
    simp only [probeLiminf, fProbe_compl, EReal.coe_neg]
    exact EReal.liminf_neg
  simp only [LocalUpper, Set.mem_ofPred_eq, LocalLower, LowerBasis, hc, he]
  simp only [EReal.neg_le_zero, EReal.lt_neg_comm, neg_neg]
  tauto

def LocalRule (upper : Bool) (T : Set E0) : Set (Set E0) :=
  if upper then LocalUpper T else LocalLower T

lemma localRule_class {s : Bool} {T X : Set E0} (h : X ∈ LocalRule s T) : SameClass T X := by
  cases s with
  | false => exact h.1
  | true =>
    change Xᶜ ∈ LocalLower Tᶜ at h
    simpa using sameClass_compl h.1

lemma localRule_self (s : Bool) (T : Set E0) : T ∈ LocalRule s T := by
  cases s with
  | false => exact localLower_self _
  | true =>
    change Tᶜ ∈ LocalLower Tᶜ
    exact localLower_self Tᶜ

lemma localRule_compl {s : Bool} {T X : Set E0} (h : X ∈ LocalRule s T) :
    Xᶜ ∈ LocalRule (!s) Tᶜ := by
  cases s with
  | false => simpa [LocalRule,LocalUpper] using h
  | true => exact h

lemma localRule_antichain (s : Bool) (T : Set E0) :
    ∀ ⦃X Y⦄, X ∈ LocalRule s T → Y ∈ LocalRule s T → X ⊆ Y → X = Y := by
  cases s with
  | false => exact localLower_antichain T
  | true =>
    intro X Y hX hY hXY
    have he := localLower_antichain Tᶜ hY hX (compl_subset_compl.mpr hXY)
    exact compl_injective he.symm

lemma localRule_swap {s : Bool} {T B : Set E0} (hB : B ∈ LocalRule s T)
    (e : E0) (he : e ∈ B) (f : E0) (hf : f ∉ B) : insert f (B \ {e}) ∈ LocalRule s T := by
  cases s with
  | false => exact localLower_swap hB e he f hf
  | true =>
    have hc : (insert f (B \ {e}))ᶜ = insert e (Bᶜ \ {f}) := by
      ext x
      simp only [mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hx1 : x = e → x ∈ B := fun h ↦ h ▸ he
      have hx2 : x = f → x ∉ B := fun h ↦ h ▸ hf
      tauto
    change (insert f (B \ {e}))ᶜ ∈ LocalLower Tᶜ
    rw [hc]
    change Bᶜ ∈ LocalLower Tᶜ at hB
    exact localLower_swap hB f hf e (by simpa using he)

lemma localLower_interval {T I Y : Set E0} (hT : ¬ Small T) (hTc : ¬ Small Tᶜ)
    (hIY : I ⊆ Y) (hI : SameClass T I) (hY : SameClass T Y) :
    ∃ B ∈ LocalLower T, B ⊆ I ∨ (I ⊆ B ∧ B ⊆ Y) ∨ Y ⊆ B := by
  by_cases hlo : -1 < probeLiminf (fProbe T) I
  · by_cases hhi : probeLiminf (fProbe T) I ≤ 0
    · exact ⟨I,⟨hI,hlo,hhi⟩,Or.inl Subset.rfl⟩
    · obtain ⟨B,hB,_,hBI⟩ := localLower_correct_down hI (positive_sameClass hT hI)
        Subset.rfl (lt_of_not_ge hhi)
      exact ⟨B,hB,Or.inl hBI⟩
  · by_cases hhi : 0 < probeLiminf (fProbe T) Y
    · obtain ⟨B,hIB,hBY,hBT,hB⟩ := fProbe_interpolation hI hY hIY (le_of_not_gt hlo) hhi
      exact ⟨B,⟨hBT,hB⟩,Or.inr (Or.inl ⟨hIB,hBY⟩)⟩
    · by_cases hyl : -1 < probeLiminf (fProbe T) Y
      · exact ⟨Y,⟨hY,hyl,le_of_not_gt hhi⟩,Or.inr (Or.inr Subset.rfl)⟩
      · obtain ⟨B,hB,hYB,_⟩ := localLower_correct_up hY
          (positive_sameClass hTc (sameClass_compl hY)) Subset.rfl (le_of_not_gt hyl)
        exact ⟨B,hB,Or.inr (Or.inr hYB)⟩

lemma localLower_lower_endpoint {T I Y : Set E0} (hT : ¬ Small T)
    (hIY : I ⊆ Y) (hI : SameClass T I) (hgap : ¬ Small (Y \ I)) :
    ∃ B ∈ LocalLower T, B ⊆ I ∨ (I ⊆ B ∧ B ⊆ Y) := by
  by_cases hlo : -1 < probeLiminf (fProbe T) I
  · by_cases hhi : probeLiminf (fProbe T) I ≤ 0
    · exact ⟨I,⟨hI,hlo,hhi⟩,Or.inl Subset.rfl⟩
    · obtain ⟨B,hB,_,hBI⟩ := localLower_correct_down hI (positive_sameClass hT hI)
        Subset.rfl (lt_of_not_ge hhi)
      exact ⟨B,hB,Or.inl hBI⟩
  · obtain ⟨B,hB,hIB,hBY⟩ := localLower_correct_up hI hgap (fun _ hx ↦ hx.2) (le_of_not_gt hlo)
    exact ⟨B,hB,Or.inr ⟨hIB,hBY.trans (union_subset hIY sdiff_subset)⟩⟩

lemma localLower_upper_endpoint {T I Y : Set E0} (hTc : ¬ Small Tᶜ)
    (hIY : I ⊆ Y) (hY : SameClass T Y) (hgap : ¬ Small (Y \ I)) :
    ∃ B ∈ LocalLower T, (I ⊆ B ∧ B ⊆ Y) ∨ Y ⊆ B := by
  by_cases hhi : 0 < probeLiminf (fProbe T) Y
  · obtain ⟨B,hB,hIB,hBY⟩ := localLower_correct_down hY hgap sdiff_subset hhi
    exact ⟨B,hB,Or.inl ⟨(by intro x hx; exact hIB ⟨hIY hx,fun h ↦ h.2 hx⟩),hBY⟩⟩
  · by_cases hlo : -1 < probeLiminf (fProbe T) Y
    · exact ⟨Y,⟨hY,hlo,le_of_not_gt hhi⟩,Or.inr Subset.rfl⟩
    · obtain ⟨B,hB,hYB,_⟩ := localLower_correct_up hY
        (positive_sameClass hTc (sameClass_compl hY)) Subset.rfl (le_of_not_gt hlo)
      exact ⟨B,hB,Or.inr hYB⟩

lemma localRule_interval (s : Bool) {T I Y : Set E0} (hT : ¬ Small T) (hTc : ¬ Small Tᶜ)
    (hIY : I ⊆ Y) (hI : SameClass T I) (hY : SameClass T Y) :
    ∃ B ∈ LocalRule s T, B ⊆ I ∨ (I ⊆ B ∧ B ⊆ Y) ∨ Y ⊆ B := by
  cases s with
  | false => exact localLower_interval hT hTc hIY hI hY
  | true =>
    obtain ⟨B,hB,hBI | ⟨hIB,hBY⟩ | hYB⟩ := localLower_interval hTc (by simpa using hT)
      (compl_subset_compl.mpr hIY) (sameClass_compl hY) (sameClass_compl hI)
    · refine ⟨Bᶜ,?_,Or.inr (Or.inr ?_)⟩
      · simpa [LocalRule,LocalUpper] using hB
      · simpa using compl_subset_compl.mpr hBI
    · refine ⟨Bᶜ,?_,Or.inr (Or.inl ⟨?_,?_⟩)⟩
      · simpa [LocalRule,LocalUpper] using hB
      · simpa using compl_subset_compl.mpr hBY
      · simpa using compl_subset_compl.mpr hIB
    · refine ⟨Bᶜ,?_,Or.inl ?_⟩
      · simpa [LocalRule,LocalUpper] using hB
      · simpa using compl_subset_compl.mpr hYB

lemma localRule_lower_endpoint (s : Bool) {T I Y : Set E0} (hT : ¬ Small T) (_hTc : ¬ Small Tᶜ)
    (hIY : I ⊆ Y) (hI : SameClass T I) (hgap : ¬ Small (Y \ I)) :
    ∃ B ∈ LocalRule s T, B ⊆ I ∨ (I ⊆ B ∧ B ⊆ Y) := by
  cases s with
  | false => exact localLower_lower_endpoint hT hIY hI hgap
  | true =>
    have hg : ¬ Small (Iᶜ \ Yᶜ) := by
      have he : Iᶜ \ Yᶜ = Y \ I := by ext x; simp only [Set.mem_sdiff,mem_compl_iff]; tauto
      rwa [he]
    obtain ⟨B,hB,⟨hIB,hBY⟩ | hYB⟩ := localLower_upper_endpoint (T := Tᶜ) (I := Yᶜ) (Y := Iᶜ)
      (by simpa only [compl_compl] using hT)
      (compl_subset_compl.mpr hIY) (sameClass_compl hI) hg
    · refine ⟨Bᶜ,?_,Or.inr ⟨?_,?_⟩⟩
      · simpa [LocalRule,LocalUpper] using hB
      · simpa using compl_subset_compl.mpr hBY
      · simpa using compl_subset_compl.mpr hIB
    · refine ⟨Bᶜ,?_,Or.inl ?_⟩
      · simpa [LocalRule,LocalUpper] using hB
      · simpa using compl_subset_compl.mpr hYB

lemma localRule_upper_endpoint (s : Bool) {T I Y : Set E0} (_hT : ¬ Small T) (hTc : ¬ Small Tᶜ)
    (hIY : I ⊆ Y) (hY : SameClass T Y) (hgap : ¬ Small (Y \ I)) :
    ∃ B ∈ LocalRule s T, (I ⊆ B ∧ B ⊆ Y) ∨ Y ⊆ B := by
  cases s with
  | false => exact localLower_upper_endpoint hTc hIY hY hgap
  | true =>
    have hg : ¬ Small (Iᶜ \ Yᶜ) := by
      have he : Iᶜ \ Yᶜ = Y \ I := by ext x; simp only [Set.mem_sdiff,mem_compl_iff]; tauto
      rwa [he]
    obtain ⟨B,hB,hBI | ⟨hIB,hBY⟩⟩ := localLower_lower_endpoint hTc
      (compl_subset_compl.mpr hIY) (sameClass_compl hY) hg
    · refine ⟨Bᶜ,?_,Or.inr ?_⟩
      · simpa [LocalRule,LocalUpper] using hB
      · simpa using compl_subset_compl.mpr hBI
    · refine ⟨Bᶜ,?_,Or.inl ⟨?_,?_⟩⟩
      · simpa [LocalRule,LocalUpper] using hB
      · simpa using compl_subset_compl.mpr hBY
      · simpa using compl_subset_compl.mpr hIB

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Columns.lean =====

namespace OAI

section
open Set Filter Finset
open scoped Topology
namespace InfiniteMatroidCounterexample

abbrev ColumnTag := CIndex × Fin 3

noncomputable def columnString (t : ColumnTag) (n : ℕ) : Bool :=
  if n < 2 then decide (t.2.val = n) else cindexBinaryEquiv t.1 (n-2)

lemma columnString_injective : Function.Injective columnString := by
  intro t s h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hk : t.2 = s.2 := by
    rcases t with ⟨t,k⟩
    rcases s with ⟨s,l⟩
    fin_cases k <;> fin_cases l <;> simp_all [columnString]
  have ht : t.1 = s.1 := by
    apply cindexBinaryEquiv.injective
    funext n
    have hn := congrFun h (n+2)
    simpa [columnString] using hn
  exact Prod.ext ht hk

def prefixString (h : ℕ → Bool) (m : ℕ) : Fin m → Bool := fun i ↦ h i

lemma eventually_prefix_injective {A : Type} [Finite A] (h : A → (ℕ → Bool))
    (hh : Function.Injective h) :
    ∀ᶠ m : ℕ in atTop, Function.Injective (fun a ↦ prefixString (h a) m) := by
  have he : ∀ a b : A, ∀ᶠ m : ℕ in atTop,
      prefixString (h a) m = prefixString (h b) m → a = b := by
    intro a b
    by_cases hab : a = b
    · exact Eventually.of_forall (fun _ _ ↦ hab)
    have hn : h a ≠ h b := fun he ↦ hab (hh he)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
    filter_upwards [eventually_ge_atTop (k+1)] with m hm heq
    exact (hk (congrFun heq ⟨k, by omega⟩)).elim
  exact eventually_all.mpr (fun a ↦ eventually_all.mpr (fun b ↦ he a b))

def column (t : ColumnTag) : Set D := {x | x.2 (prefixString (columnString t) x.1) = true}

noncomputable def dDensity (X : Set D) (m : ℕ) : ℝ := finiteDensity (dBlock m) X

def DSmall (X : Set D) : Prop := Tendsto (dDensity X) atTop (𝓝 0)

lemma dBlock_trace_card (X : Set D) (m : ℕ) :
    (traceFinset (dBlock m) X).card =
      @Fintype.card {f : (Fin m → Bool) → Bool // (⟨m,f⟩ : D) ∈ X}
        (by classical exact inferInstance) := by
  classical
  let e : ((Fin m → Bool) → Bool) ↪ D := ⟨fun f ↦ ⟨m,f⟩, fun _ _ h ↦ by simpa using h⟩
  have he : traceFinset (dBlock m) X = (univ.filter (fun f ↦ (⟨m,f⟩ : D) ∈ X)).map e := by
    ext x
    rcases x with ⟨k,f⟩
    simp only [mem_traceFinset, mem_dBlock, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl,hf⟩
      exact ⟨f,hf,rfl⟩
    · rintro ⟨g,hg,heq⟩
      change (⟨m,g⟩ : D) = ⟨k,f⟩ at heq
      cases heq
      exact ⟨rfl,hg⟩
  rw [he, card_map]
  exact (Fintype.card_subtype _).symm

lemma dDensity_formula (X : Set D) (m : ℕ) :
    dDensity X m =
      (@Fintype.card {f : (Fin m → Bool) → Bool // (⟨m,f⟩ : D) ∈ X}
        (by classical exact inferInstance) : ℝ) / Fintype.card ((Fin m → Bool) → Bool) := by
  simp only [dDensity, finiteDensity, dBlock_trace_card, card_dBlock, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- All finite marginals are uniform once the chosen prefixes separate. -/
lemma columns_uniform {A : Type} [Fintype A] [DecidableEq A] (e : A ↪ ColumnTag)
    (P : (A → Bool) → Prop) :
    ∀ᶠ m in atTop,
      dDensity {x : D | P (fun a ↦ x.2 (prefixString (columnString (e a)) x.1))} m =
        (Nat.card {v : A → Bool // P v} : ℝ) /
          Fintype.card (A → Bool) := by
  classical
  filter_upwards [eventually_prefix_injective (fun a ↦ columnString (e a))
    (columnString_injective.comp e.injective)] with m hm
  rw [dDensity_formula]
  rw [Nat.card_eq_fintype_card]
  exact function_density_restriction ⟨fun a ↦ prefixString (columnString (e a)) m, hm⟩ P

lemma columns_pattern (F : Finset ColumnTag) (v : F → Bool) :
    ∀ᶠ m in atTop,
      dDensity {x : D | ∀ t : F, x.2 (prefixString (columnString t) x.1) = v t} m =
        1 / (2 : ℝ)^F.card := by
  classical
  have h := columns_uniform (A := F) ⟨Subtype.val, Subtype.val_injective⟩ (fun w ↦ w = v)
  have hc : Nat.card {w : F → Bool // w = v} = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨v,rfl⟩, fun w ↦ Subtype.ext w.property⟩
  rw [hc] at h
  simpa [funext_iff] using h

lemma dSmall_empty : DSmall ∅ := by
  have he : dDensity ∅ = fun _ ↦ 0 := by ext m; simp [dDensity, finiteDensity]
  rw [DSmall, he]
  exact tendsto_const_nhds

lemma dSmall_mono {X Y : Set D} (hY : DSmall Y) (hXY : X ⊆ Y) : DSmall X :=
  squeeze_zero (fun _ ↦ finiteDensity_nonneg _ _) (fun _ ↦ finiteDensity_mono _ hXY) hY

lemma dSmall_union {X Y : Set D} (hX : DSmall X) (hY : DSmall Y) : DSmall (X ∪ Y) := by
  have ht : Tendsto (fun m ↦ dDensity X m + dDensity Y m) atTop (𝓝 0) := by simpa using hX.add hY
  exact squeeze_zero (fun m ↦ finiteDensity_nonneg _ _) (fun m ↦ finiteDensity_union_le _ _ _) ht

lemma dSmall_false_of_eventual {X : Set D} {c : ℝ} (hc : 0 < c)
    (h : dDensity X =ᶠ[atTop] fun _ ↦ c) : ¬ DSmall X := by
  intro hX
  have he := tendsto_nhds_unique ((tendsto_congr' h).mp hX) tendsto_const_nhds
  exact hc.ne he

lemma pattern_positive (F : Finset ColumnTag) (v : F → Bool) :
    ¬ DSmall {x : D | ∀ t : F, x.2 (prefixString (columnString t) x.1) = v t} :=
  dSmall_false_of_eventual (by positivity) (columns_pattern F v)

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from OrdinalRank.lean =====

namespace OAI

section

open Set Filter
open scoped symmDiff

namespace InfiniteMatroidCounterexample

namespace SubsetIdeal
variable {α : Type} (K : SubsetIdeal α) (U : Ultrafilter α)
  (hUK : ∀ N, K.small N → N ∉ U)

include hUK in
lemma large_of_modSubset {X Y : Set α} (hX : X ∈ U) (hXY : K.ModSubset X Y) : Y ∈ U := by
  have hc : (X \ Y)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hUK _ hXY)
  exact Filter.mem_of_superset (inter_mem hX hc) (by intro x hx; by_contra hy; exact hx.2 ⟨hx.1, hy⟩)

include hUK in
lemma large_iff_symmDiff {X Y : Set α} (h : K.small (X ∆ Y)) : X ∈ U ↔ Y ∈ U := by
  exact ⟨fun hX ↦ K.large_of_modSubset U hUK hX (K.mono h (by simp [symmDiff_def])),
    fun hY ↦ K.large_of_modSubset U hUK hY (K.mono h (by simp [symmDiff_def]))⟩

end SubsetIdeal

/-- The properties of the ordinal rank which are used by the global assembly. -/
structure RankModel (α : Type) where
  ideal : SubsetIdeal α
  ultra : Ultrafilter α
  avoids : ∀ N, ideal.small N → N ∉ ultra
  rank : Set α → CIndex
  antitone : ∀ ⦃X Y⦄, X ∈ ultra → Y ∈ ultra → ideal.ModSubset X Y → rank Y ≤ rank X
  thinning : ∀ s X, s ⊆ X → s ∉ ultra → X ∈ ultra → ∀ γ : CIndex,
    ∃ u, s ⊆ u ∧ u ⊆ X ∧ u ∈ ultra ∧ γ < rank u

namespace RankModel
variable {α : Type} (R : RankModel α)
lemma invariant {X Y : Set α} (h : R.ideal.small (X ∆ Y)) :
    (X ∈ R.ultra ↔ Y ∈ R.ultra) ∧ (X ∈ R.ultra → R.rank X = R.rank Y) := by
  have he := R.ideal.large_iff_symmDiff R.ultra R.avoids h
  refine ⟨he, fun hX ↦ le_antisymm ?_ ?_⟩
  · exact R.antitone (he.mp hX) hX (R.ideal.mono h (by simp [symmDiff_def]))
  · exact R.antitone hX (he.mp hX) (R.ideal.mono h (by simp [symmDiff_def]))
end RankModel

section Construction
variable {α : Type}
variable (K : SubsetIdeal α) (G : CIndex → Set α) (U : Ultrafilter α)
  (hUK : ∀ N, K.small N → N ∉ U) (hG : ∀ t, G t ∈ U)
  (hfinite : ∀ X, X ∈ U → {t | K.ModSubset X (G t)}.Finite)

lemma exists_large_enumeration [Countable α] [Infinite α] : ∃ F : CIndex → Set α,
    (∀ i, F i ∈ U) ∧ ∀ X, X ∈ U → ∃ i, F i = X := by
  classical
  obtain ⟨e, he⟩ := exists_set_enumeration α
  refine ⟨fun i ↦ if e i ∈ U then e i else univ, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact h
    · exact univ_mem
  · intro X hX
    obtain ⟨i, hi⟩ := he X
    exact ⟨i, by simp [hi, hX]⟩

variable (F : CIndex → Set α) (hF : ∀ i, F i ∈ U)
  (hFs : ∀ X, X ∈ U → ∃ i, F i = X)

include hFs in
lemma rank_candidates_nonempty {X : Set α} (hX : X ∈ U) :
    {i | K.ModSubset (F i) X}.Nonempty := by
  obtain ⟨i, rfl⟩ := hFs X hX
  exact ⟨i, K.modSubset_refl _⟩

noncomputable def ordinalRank (X : Set α) : CIndex := by
  classical
  exact if hX : X ∈ U then wellFounded_lt.min {i | K.ModSubset (F i) X}
    (rank_candidates_nonempty K U F hFs hX)
  else cindexBinaryEquiv.symm (fun _ ↦ false)

lemma ordinalRank_spec {X : Set α} (hX : X ∈ U) :
    K.ModSubset (F (ordinalRank K U F hFs X)) X := by
  rw [ordinalRank, dite_eq_left hX]
  exact (wellFounded_lt (α := CIndex)).min_mem {i | K.ModSubset (F i) X}
    (rank_candidates_nonempty K U F hFs hX)

lemma ordinalRank_le {X : Set α} (hX : X ∈ U) {i : CIndex} (hi : K.ModSubset (F i) X) :
    ordinalRank K U F hFs X ≤ i := by
  rw [ordinalRank, dite_eq_left hX]
  exact WellFounded.min_le (wellFounded_lt (α := CIndex)) (s := {i | K.ModSubset (F i) X}) hi

lemma ordinalRank_antitone {X Y : Set α} (hX : X ∈ U) (hY : Y ∈ U)
    (hXY : K.ModSubset X Y) : ordinalRank K U F hFs Y ≤ ordinalRank K U F hFs X :=
  ordinalRank_le K U F hFs hY (K.modSubset_trans (ordinalRank_spec K U F hFs hX) hXY)

include hG hfinite hF in
lemma ordinalRank_thinning (s X : Set α) (hsX : s ⊆ X) (hs : s ∉ U) (hX : X ∈ U)
    (γ : CIndex) : ∃ u, s ⊆ u ∧ u ⊆ X ∧ u ∈ U ∧ γ < ordinalRank K U F hFs u := by
  classical
  let Y (i : Iic γ) := F i ∩ (X \ s)
  have hY : ∀ i, Y i ∈ U := fun i ↦
    inter_mem (hF i) (inter_mem hX (Ultrafilter.compl_mem_iff_notMem.mpr hs))
  obtain ⟨t, ht⟩ := exists_avoid_finite_family (cindex_initial_segment γ)
    (fun i : Iic γ ↦ {t | K.ModSubset (Y i) (G t)}) (fun i ↦ hfinite _ (hY i))
  let u := s ∪ (X ∩ G t)
  have hu : u ∈ U := Filter.mem_of_superset (inter_mem hX (hG t)) subset_union_right
  refine ⟨u, subset_union_left, union_subset hsX inter_subset_left, hu, ?_⟩
  apply lt_of_not_ge
  intro hr
  let i : Iic γ := ⟨ordinalRank K U F hFs u, hr⟩
  apply ht i
  apply K.mono (ordinalRank_spec K U F hFs hu)
  intro x hx
  refine ⟨hx.1.1, ?_⟩
  rintro (hxs | hxG)
  · exact hx.1.2.2 hxs
  · exact hx.2 hxG.2

include hUK hG hfinite in

lemma exists_rankModel [Countable α] [Infinite α] : ∃ R : RankModel α, R.ideal = K ∧ R.ultra = U := by
  classical
  obtain ⟨F, hF, hFs⟩ := exists_large_enumeration U
  refine ⟨⟨K, U, hUK, ordinalRank K U F hFs,
    ?_, ?_⟩, rfl, rfl⟩
  · exact fun _ _ hX hY hXY ↦ ordinalRank_antitone K U F hFs hX hY hXY
  · exact ordinalRank_thinning K G U hG hfinite F hF hFs

end Construction
end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from DensityIdeal.lean =====

namespace OAI

section
open Set Filter Finset
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

lemma signed_columns_positive (P N : Finset ColumnTag) (hPN : Disjoint P N) :
    ¬ DSmall (columnPattern column P N) := by
  classical
  let F := P ∪ N
  let v (t : F) : Bool := decide (t.val ∈ P)
  apply mt (fun h ↦ dSmall_mono h ?_) (pattern_positive F v)
  intro x hx
  constructor
  · intro t ht
    have he := hx ⟨t, Finset.mem_union_left _ ht⟩
    simpa [v, ht, column] using he
  · intro t ht hc
    have hn : t ∉ P := fun hp ↦ Finset.disjoint_left.mp hPN hp ht
    have he := hx ⟨t, Finset.mem_union_right _ ht⟩
    have hf : x.2 (prefixString (columnString t) x.1) = false := by simpa [v, hn] using he
    exact Bool.false_ne_true (hf.symm.trans hc)

def tagA (t : CIndex) : ColumnTag := (t,0)
def tagB (t : CIndex) : ColumnTag := (t,1)
def tagG (t : CIndex) : ColumnTag := (t,2)
def AColumn (t : CIndex) : Set D := column (tagA t)
def BColumn (t : CIndex) : Set D := column (tagB t)
def GColumn (t : CIndex) : Set D := column (tagG t)

def Ameet (F : Finset CIndex) : Set D := {x | ∀ t ∈ F, x ∈ AColumn t}
def KSmall (X : Set D) : Prop := ∃ F : Finset CIndex, DSmall (X ∩ Ameet F)

lemma Ameet_union (F H : Finset CIndex) : Ameet (F ∪ H) = Ameet F ∩ Ameet H := by
  ext x
  simp only [Ameet, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_union]
  constructor
  · exact fun h ↦ ⟨fun t ht ↦ h t (Or.inl ht), fun t ht ↦ h t (Or.inr ht)⟩
  · rintro ⟨hF,hH⟩ t (ht|ht)
    · exact hF t ht
    · exact hH t ht

lemma dSmall_kSmall {X : Set D} (h : DSmall X) : KSmall X := by
  refine ⟨∅, ?_⟩
  simpa [Ameet] using h

lemma kSmall_mono {X Y : Set D} (hY : KSmall Y) (hXY : X ⊆ Y) : KSmall X := by
  obtain ⟨F,hF⟩ := hY
  exact ⟨F,dSmall_mono hF (inter_subset_inter_left _ hXY)⟩

lemma kSmall_union {X Y : Set D} (hX : KSmall X) (hY : KSmall Y) : KSmall (X ∪ Y) := by
  classical
  obtain ⟨F,hF⟩ := hX
  obtain ⟨H,hH⟩ := hY
  refine ⟨F ∪ H, dSmall_mono (dSmall_union hF hH) ?_⟩
  rw [Ameet_union]
  intro x hx
  rcases hx.1 with hxX|hxY
  · exact Or.inl ⟨hxX,hx.2.1⟩
  · exact Or.inr ⟨hxY,hx.2.2⟩

lemma Ameet_positive (F : Finset CIndex) : ¬ DSmall (Ameet F) := by
  classical
  apply mt (fun h ↦ dSmall_mono h ?_) (signed_columns_positive (F.image tagA) ∅ (by simp))
  intro x hx t ht
  exact hx.1 _ (mem_image.mpr ⟨t,ht,rfl⟩)

lemma kSmall_proper : ¬ KSmall univ := by
  rintro ⟨F,hF⟩
  exact Ameet_positive F (by simpa using hF)

noncomputable def KIdeal : SubsetIdeal D :=
  ⟨KSmall,dSmall_kSmall dSmall_empty, fun _ _ h hs ↦ kSmall_mono h hs,
    fun _ _ hX hY ↦ kSmall_union hX hY, kSmall_proper⟩

lemma AColumn_compl_kSmall (t : CIndex) : KSmall (AColumn t)ᶜ := by
  classical
  refine ⟨{t}, ?_⟩
  have he : (AColumn t)ᶜ ∩ Ameet {t} = ∅ := by ext x; simp [Ameet]
  rw [he]
  exact dSmall_empty

lemma Gpattern_kPositive (P N : Finset CIndex) (hPN : Disjoint P N) :
    ¬ KIdeal.small (columnPattern GColumn P N) := by
  classical
  rintro ⟨F,hF⟩
  let P' := F.image tagA ∪ P.image tagG
  let N' := N.image tagG
  have hd : Disjoint P' N' := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v,hvN,rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hu
      have : (0 : Fin 3) = 2 := congrArg Prod.snd he
      have hv : (0 : ℕ) = 2 := congrArg Fin.val this
      omega
    · obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hu
      have htv : t = v := congrArg Prod.fst he
      exact Finset.disjoint_left.mp hPN (htv ▸ ht) hvN
  apply signed_columns_positive P' N' hd
  apply dSmall_mono hF
  intro x hx
  refine ⟨⟨?_,?_⟩, ?_⟩
  · intro t ht
    exact hx.1 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩))
  · intro t ht
    exact hx.2 _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  · intro t ht
    exact hx.1 _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩))

lemma exists_concrete_rank : ∃ R : RankModel D, R.ideal = KIdeal := by
  obtain ⟨U,hUK,hG,hfinite⟩ := exists_rank_ultrafilter KIdeal GColumn Gpattern_kPositive
  obtain ⟨R,hK,_⟩ := exists_rankModel KIdeal GColumn U hUK hG hfinite
  exact ⟨R,hK⟩

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Reservations.lean =====

namespace OAI

section
open Set Filter Finset
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

def liftD (X : Set D) : Set E0 := Prod.fst ⁻¹' X

lemma density_liftD (X : Set D) (m : ℕ) : density (liftD X) m = dDensity X m := by
  classical
  have he : traceFinset (wBlock m) (liftD X) = (traceFinset (dBlock m) X).product univ := by
    ext x
    simp [wBlock, liftD]
  rw [density, finiteDensity, he]
  simp [dDensity, finiteDensity, wBlock]
  ring

lemma small_liftD_iff (X : Set D) : Small (liftD X) ↔ DSmall X := by
  have he : density (liftD X) = dDensity X := funext (density_liftD X)
  rw [Small, DSmall, he]

def DCell (t : CIndex) (k : Bool) : Set D :=
  {x | x.2 (prefixString (columnString (tagA t)) x.1) = false ∧
    x.2 (prefixString (columnString (tagB t)) x.1) = k}
def HCell (t : CIndex) (k : Bool) : Set E0 := liftD (DCell t k)

lemma dCell_subset_Acompl (t : CIndex) (k : Bool) : DCell t k ⊆ (AColumn t)ᶜ := by
  intro x hx ha
  exact Bool.false_ne_true (hx.1.symm.trans ha)

lemma hCell_disjoint (t : CIndex) : Disjoint (HCell t false) (HCell t true) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Bool.false_ne_true (hx.2.symm.trans hy.2)

lemma card_avoid_cells {A : Type} [Fintype A] (k : A → Bool) :
    Nat.card {v : A × Bool → Bool // ∀ t, ¬ (v (t,false) = false ∧ v (t,true) = k t)} =
      3 ^ Fintype.card A := by
  classical
  let e := ((Equiv.curry A Bool Bool).subtypeEquiv
    (p := fun v ↦ ∀ t, ¬(v (t,false) = false ∧ v (t,true) = k t))
    (q := fun v ↦ ∀ t, ¬(v t false = false ∧ v t true = k t)) (fun _ ↦ Iff.rfl)).trans
      (Equiv.subtypePiEquivPi (α := A) (β := fun _ ↦ Bool → Bool)
        (p := fun t v ↦ ¬(v false = false ∧ v true = k t)))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hc (b : Bool) : Fintype.card {v : Bool → Bool // ¬(v false = false ∧ v true = b)} = 3 := by
    cases b <;> decide
  simp only [hc, Finset.prod_const, Finset.card_univ]

def avoidCells (F : Finset CIndex) (k : F → Bool) : Set D :=
  {x | ∀ t : F, x ∉ DCell t (k t)}

lemma eventually_avoidCells (F : Finset CIndex) (k : F → Bool) :
    ∀ᶠ m in atTop, dDensity (avoidCells F k) m = (3/4 : ℝ)^F.card := by
  classical
  let e : F × Bool ↪ ColumnTag := ⟨fun p ↦ if p.2 then tagB p.1 else tagA p.1, by
    rintro ⟨t,b⟩ ⟨s,c⟩ he
    have ht : t = s := by
      apply Subtype.ext
      cases b <;> cases c <;> exact congrArg Prod.fst he
    subst s
    congr 1
    cases b <;> cases c <;> simp_all [tagA,tagB]⟩
  have h := columns_uniform e (fun v ↦ ∀ t : F, ¬(v (t,false) = false ∧ v (t,true) = k t))
  rw [card_avoid_cells] at h
  filter_upwards [h] with m hm
  have he : {x : D | ∀ t : F, ¬(x.2 (prefixString (columnString (e (t,false))) x.1) = false ∧
      x.2 (prefixString (columnString (e (t,true))) x.1) = k t)} = avoidCells F k := rfl
  rw [he] at hm
  rw [hm]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm F.card 2, pow_mul, div_pow]
  norm_num

lemma eventually_avoidHCells (F : Finset CIndex) (k : F → Bool) :
    ∀ᶠ m in atTop, density {x | ∀ t : F, x ∉ HCell t (k t)} m = (3/4 : ℝ)^F.card := by
  have h := eventually_avoidCells F k
  filter_upwards [h] with m hm
  change density (liftD (avoidCells F k)) m = _
  rwa [density_liftD]

lemma small_biUnion {ι : Type} (F : Finset ι) (X : ι → Set E0) (hX : ∀ t ∈ F, Small (X t)) :
    Small (⋃ t ∈ F, X t) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using small_empty
  | @insert t F ht ih =>
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left] using
      small_union (hX t (Finset.mem_insert_self _ _))
        (ih (fun s hs ↦ hX s (Finset.mem_insert_of_mem hs)))

lemma bad_cells_finite {S : Set E0} (hS : ¬ Small S) :
    {t | ∃ k : Bool, Small (S ∩ HCell t k)}.Finite := by
  classical
  by_contra hinf
  apply hS
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun m ↦ ha.trans_le (finiteDensity_nonneg _ _)
  · intro ε hε
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) < 1)).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨q,hq⟩ := hp.exists
    obtain ⟨F,hF,hFfin,hFcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf q
    let Q := hFfin.toFinset
    have hchoose : ∀ t : Q, ∃ k : Bool, Small (S ∩ HCell t k) := by
      intro t
      exact hF (hFfin.mem_toFinset.mp t.property)
    choose k hk using hchoose
    let N := ⋃ t : Q, S ∩ HCell t (k t)
    have hN : Small N := by
      have := small_biUnion (Finset.univ : Finset Q) (fun t ↦ S ∩ HCell t (k t)) (fun t _ ↦ hk t)
      simpa only [Finset.mem_univ, iUnion_true] using this
    have hsub : S ⊆ N ∪ {x | ∀ t : Q, x ∉ HCell t (k t)} := by
      intro x hx
      by_cases hn : x ∈ N
      · exact Or.inl hn
      · right
        intro t ht
        exact hn (mem_iUnion.mpr ⟨t,hx,ht⟩)
    have hQ : Q.card = q := (Set.ncard_eq_toFinset_card F hFfin).symm.trans hFcard
    filter_upwards [eventually_avoidHCells Q k, hN.eventually (gt_mem_nhds (half_pos hε))] with m hm hn
    have hle := (finiteDensity_mono (wBlock m) hsub).trans
      (finiteDensity_union_le (wBlock m) N {x | ∀ t : Q, x ∉ HCell t (k t)})
    change density S m ≤ density N m + density _ m at hle
    rw [hm, hQ] at hle
    linarith

lemma simultaneous_reservations {ι : Type} (hι : Cardinal.mk ι < Cardinal.continuum)
    (S : ι → Set E0) (hS : ∀ i, ¬ Small (S i)) :
    ∃ t : CIndex, ∀ i k, ¬ Small (S i ∩ HCell t k) := by
  obtain ⟨t,ht⟩ := exists_avoid_finite_family hι
    (fun i ↦ {t | ∃ k : Bool, Small (S i ∩ HCell t k)}) (fun i ↦ bad_cells_finite (hS i))
  exact ⟨t,fun i k h ↦ ht i ⟨k,h⟩⟩

end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Zones.lean =====

namespace OAI

section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

def slice (X : Set E0) (b : Bool) : Set D := {d | (d,b) ∈ X}
@[simp] lemma slice_compl (X : Set E0) (b : Bool) : slice Xᶜ b = (slice X b)ᶜ := rfl
@[simp] lemma slice_symmDiff (X Y : Set E0) (b : Bool) : slice (X ∆ Y) b = slice X b ∆ slice Y b := rfl
@[simp] lemma slice_empty (b : Bool) : slice ∅ b = ∅ := rfl
@[simp] lemma slice_univ (b : Bool) : slice univ b = univ := rfl
lemma slice_mono {X Y : Set E0} (h : X ⊆ Y) (b : Bool) : slice X b ⊆ slice Y b := fun _ hx ↦ h hx
lemma subset_iff_slice {X Y : Set E0} : X ⊆ Y ↔ ∀ b, slice X b ⊆ slice Y b := by
  constructor
  · exact slice_mono
  · intro h x hx; exact h x.2 hx

def joinSlices (u v : Set D) : Set E0 := {x | if x.2 then x.1 ∈ v else x.1 ∈ u}
@[simp] lemma slice_join_false (u v : Set D) : slice (joinSlices u v) false = u := by ext; simp [slice,joinSlices]
@[simp] lemma slice_join_true (u v : Set D) : slice (joinSlices u v) true = v := by ext; simp [slice,joinSlices]

lemma density_slice_le (X : Set E0) (b : Bool) (m : ℕ) : dDensity (slice X b) m ≤ 2 * density X m := by
  classical
  have hi : Function.Injective (fun d : D ↦ (d,b)) := fun _ _ h ↦ congrArg Prod.fst h
  have hs : (traceFinset (dBlock m) (slice X b)).image (fun d ↦ (d,b)) ⊆ traceFinset (wBlock m) X := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdm,hdX⟩ := (mem_traceFinset _ _ _).mp hd
    exact (mem_traceFinset _ _ _).mpr ⟨Finset.mem_product.mpr ⟨hdm,Finset.mem_univ _⟩,hdX⟩
  have hc : ((traceFinset (dBlock m) (slice X b)).card : ℝ) ≤ (traceFinset (wBlock m) X).card := by
    exact_mod_cast ((Finset.card_image_of_injective _ hi) ▸ Finset.card_le_card hs)
  have hw : (0:ℝ) < 2 ^ (2 ^ m) := by positivity
  unfold dDensity density finiteDensity
  rw [card_dBlock,card_wBlock]
  push_cast
  have he (a : ℝ) : 2 * (a / (2 * 2 ^ (2 ^ m))) = a / 2 ^ (2 ^ m) := by ring
  rw [he]
  exact div_le_div_of_nonneg_right hc hw.le

lemma small_slice {X : Set E0} (h : Small X) (b : Bool) : DSmall (slice X b) := by
  have ht : Tendsto (fun m ↦ 2 * density X m) atTop (𝓝 0) := by simpa using h.const_mul 2
  exact squeeze_zero (fun m ↦ finiteDensity_nonneg _ _) (density_slice_le X b) ht

def KSmall0 (X : Set E0) : Prop := ∀ b, KSmall (slice X b)
lemma small_kSmall0 {X : Set E0} (h : Small X) : KSmall0 X := fun b ↦ dSmall_kSmall (small_slice h b)
lemma kSmall0_mono {X Y : Set E0} (hY : KSmall0 Y) (hXY : X ⊆ Y) : KSmall0 X :=
  fun b ↦ kSmall_mono (hY b) (slice_mono hXY b)
lemma kSmall0_union {X Y : Set E0} (hX : KSmall0 X) (hY : KSmall0 Y) : KSmall0 (X ∪ Y) :=
  fun b ↦ kSmall_union (hX b) (hY b)
lemma hCell_kSmall0 (t : CIndex) (k : Bool) : KSmall0 (HCell t k) := by
  intro b
  exact kSmall_mono (AColumn_compl_kSmall t) (dCell_subset_Acompl t k)

namespace RankModel
variable (R : RankModel D)

def Admissible (X : Set E0) : Prop :=
  (slice X false ∈ R.ultra ∧ (slice X true)ᶜ ∈ R.ultra ∧
    R.rank (slice X true)ᶜ < R.rank (slice X false)) ∨
  (slice X false ∉ R.ultra ∧ (slice X true)ᶜ ∉ R.ultra ∧
    R.rank (slice X true) < R.rank (slice X false)ᶜ)
def Upper (X : Set E0) : Prop :=
  slice X false ∈ R.ultra ∧ ((slice X true)ᶜ ∉ R.ultra ∨
    ((slice X true)ᶜ ∈ R.ultra ∧ R.rank (slice X false) ≤ R.rank (slice X true)ᶜ))
def Lower (X : Set E0) : Prop := R.Upper Xᶜ

lemma admissible_iff (X : Set E0) : R.Admissible X ↔ ¬ R.Upper X ∧ ¬ R.Lower X := by
  by_cases hu : slice X false ∈ R.ultra <;> by_cases hy : (slice X true)ᶜ ∈ R.ultra <;>
    simp_all [Admissible,Upper,Lower,Ultrafilter.compl_mem_iff_notMem,not_le]

lemma admissible_compl {X : Set E0} (h : R.Admissible X) : R.Admissible Xᶜ := by
  rw [R.admissible_iff] at h ⊢
  simpa only [Lower,compl_compl,and_comm] using h

lemma upper_mono {X Y : Set E0} (hX : R.Upper X) (hXY : X ⊆ Y) : R.Upper Y := by
  have hu : slice Y false ∈ R.ultra := mem_of_superset hX.1 (slice_mono hXY false)
  refine ⟨hu,?_⟩
  by_cases hy : (slice Y true)ᶜ ∈ R.ultra
  · have hyX : (slice X true)ᶜ ∈ R.ultra := mem_of_superset hy (compl_subset_compl.mpr (slice_mono hXY true))
    have hr := hX.2.resolve_left (not_not.mpr hyX)
    refine Or.inr ⟨hy,?_⟩
    exact (R.antitone hX.1 hu (R.ideal.modSubset_of_subset (slice_mono hXY false))).trans
      ((hr.2).trans (R.antitone hy hyX (R.ideal.modSubset_of_subset (compl_subset_compl.mpr (slice_mono hXY true)))))
  · exact Or.inl hy

lemma lower_mono {X Y : Set E0} (hY : R.Lower Y) (hXY : X ⊆ Y) : R.Lower X :=
  R.upper_mono hY (compl_subset_compl.mpr hXY)

lemma upper_univ : R.Upper univ := by
  simpa [Upper] using (show (Set.univ : Set D) ∈ R.ultra from Filter.univ_mem)
lemma lower_empty : R.Lower ∅ := by simpa [Lower] using R.upper_univ
lemma upper_not_lower {X : Set E0} (hX : R.Upper X) : ¬ R.Lower X := by
  intro hL
  have hu : (slice X false)ᶜ ∈ R.ultra := hL.1
  exact (Ultrafilter.compl_mem_iff_notMem.mp hu) hX.1
lemma not_upper_empty : ¬ R.Upper ∅ := by simp [Upper]
lemma not_lower_univ : ¬ R.Lower univ := by simpa [Lower] using R.not_upper_empty

variable (hK : R.ideal = KIdeal)
include hK
lemma status_invariant {X Y : Set E0} (h : KSmall0 (X ∆ Y)) :
    (R.Upper X ↔ R.Upper Y) ∧ (R.Lower X ↔ R.Lower Y) ∧
      (R.Admissible X ↔ R.Admissible Y) := by
  have hu : R.ideal.small (slice X false ∆ slice Y false) := by rw [hK]; exact h false
  have hv : R.ideal.small (slice X true ∆ slice Y true) := by rw [hK]; exact h true
  have huc : R.ideal.small ((slice X false)ᶜ ∆ (slice Y false)ᶜ) := by
    convert hu using 1
    ext x; simp only [Set.mem_symmDiff,Set.mem_compl_iff]; tauto
  have hvc : R.ideal.small ((slice X true)ᶜ ∆ (slice Y true)ᶜ) := by
    convert hv using 1
    ext x; simp only [Set.mem_symmDiff,Set.mem_compl_iff]; tauto
  obtain ⟨heu,hru⟩ := R.invariant hu
  obtain ⟨hev,hrv⟩ := R.invariant hv
  obtain ⟨heuc,hruc⟩ := R.invariant huc
  obtain ⟨hevc,hrvc⟩ := R.invariant hvc
  have hUp : R.Upper X ↔ R.Upper Y := by
    constructor
    · rintro ⟨hu,hv | ⟨hv,hr⟩⟩
      · exact ⟨heu.mp hu,Or.inl (fun hy ↦ hv (hevc.mpr hy))⟩
      · exact ⟨heu.mp hu,Or.inr ⟨hevc.mp hv,by rwa [← hru hu,← hrvc hv]⟩⟩
    · rintro ⟨hu,hv | ⟨hv,hr⟩⟩
      · exact ⟨heu.mpr hu,Or.inl (fun hx ↦ hv (hevc.mp hx))⟩
      · exact ⟨heu.mpr hu,Or.inr ⟨hevc.mpr hv,by rwa [hru (heu.mpr hu),hrvc (hevc.mpr hv)]⟩⟩
  have hLo : R.Lower X ↔ R.Lower Y := by
    simp only [Lower,Upper,slice_compl,compl_compl]
    constructor
    · rintro ⟨hu,hv | ⟨hv,hr⟩⟩
      · exact ⟨heuc.mp hu,Or.inl (fun hy ↦ hv (hev.mpr hy))⟩
      · exact ⟨heuc.mp hu,Or.inr ⟨hev.mp hv,by rwa [← hruc hu,← hrv hv]⟩⟩
    · rintro ⟨hu,hv | ⟨hv,hr⟩⟩
      · exact ⟨heuc.mpr hu,Or.inl (fun hx ↦ hv (hev.mp hx))⟩
      · exact ⟨heuc.mpr hu,Or.inr ⟨hev.mpr hv,by rwa [hruc (heuc.mpr hu),hrv (hev.mpr hv)]⟩⟩
  exact ⟨hUp,hLo,by rw [R.admissible_iff,R.admissible_iff,hUp,hLo]⟩

lemma admissible_positive {X : Set E0} (hX : R.Admissible X) : ¬ Small X := by
  intro hs
  have hl (b : Bool) : slice X b ∉ R.ultra := R.avoids _ (by rw [hK]; exact small_kSmall0 hs b)
  rcases hX with ⟨hu,_,_⟩ | ⟨_,hy,_⟩
  · exact hl false hu
  · exact hy (Ultrafilter.compl_mem_iff_notMem.mpr (hl true))

lemma admissible_sameClass {T X : Set E0} (hT : R.Admissible T) (hX : SameClass T X) : R.Admissible X :=
  ((R.status_invariant hK (small_kSmall0 hX)).2.2).mpr hT

end RankModel
namespace RankModel
variable (R : RankModel D)

lemma zone_crossing {A Z : Set E0} (hAZ : A ⊆ Z) (hA : R.Lower A) (hZ : R.Upper Z) :
    ∃ B, A ⊆ B ∧ B ⊆ Z ∧ R.Admissible B := by
  have hs : slice A false ∉ R.ultra := Ultrafilter.compl_mem_iff_notMem.mp hA.1
  have hX : slice Z false ∈ R.ultra := hZ.1
  have hsX := slice_mono hAZ false
  by_cases hy : (slice A true)ᶜ ∈ R.ultra
  · obtain ⟨u,hsu,huX,hu,hru⟩ := R.thinning _ _ hsX hs hX (R.rank (slice A true)ᶜ)
    refine ⟨joinSlices u (slice A true),?_,?_,Or.inl ?_⟩
    · rw [subset_iff_slice]
      intro b; cases b
      · simpa using hsu
      · simp
    · rw [subset_iff_slice]
      intro b; cases b
      · simpa using huX
      · simpa using slice_mono hAZ true
    · simpa only [slice_join_false,slice_join_true] using And.intro hu (And.intro hy hru)
  · have hs' : (slice Z false)ᶜ ∉ R.ultra := fun h ↦ (Ultrafilter.compl_mem_iff_notMem.mp h) hX
    have hX' : (slice A false)ᶜ ∈ R.ultra := Ultrafilter.compl_mem_iff_notMem.mpr hs
    obtain ⟨v,hZv,hvA,hv,hrv⟩ := R.thinning _ _ (compl_subset_compl.mpr hsX) hs' hX'
      (R.rank (slice A true))
    refine ⟨joinSlices vᶜ (slice A true),?_,?_,Or.inr ?_⟩
    · rw [subset_iff_slice]
      intro b; cases b
      · simpa using compl_subset_compl.mpr hvA
      · simp
    · rw [subset_iff_slice]
      intro b; cases b
      · simpa using compl_subset_compl.mpr hZv
      · simpa using slice_mono hAZ true
    · have hvc : vᶜ ∉ R.ultra := fun h ↦ (Ultrafilter.compl_mem_iff_notMem.mp h) hv
      simpa only [slice_join_false,slice_join_true,compl_compl] using And.intro hvc (And.intro hy hrv)

lemma exists_admissible_between {A Z : Set E0} (hAZ : A ⊆ Z) (hA : ¬ R.Upper A) (hZ : ¬ R.Lower Z) :
    ∃ B, A ⊆ B ∧ B ⊆ Z ∧ R.Admissible B := by
  by_cases ha : R.Admissible A
  · exact ⟨A,Subset.rfl,hAZ,ha⟩
  by_cases hz : R.Admissible Z
  · exact ⟨Z,hAZ,Subset.rfl,hz⟩
  have hAL : R.Lower A := by
    by_contra h
    exact ha ((R.admissible_iff A).mpr ⟨hA,h⟩)
  have hZU : R.Upper Z := by
    by_contra h
    exact hz ((R.admissible_iff Z).mpr ⟨h,hZ⟩)
  exact R.zone_crossing hAZ hAL hZU

end RankModel
end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Separation.lean =====

namespace OAI

section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample
namespace RankModel

variable (R : RankModel D) (hK : R.ideal = KIdeal)
include hK

lemma insert_prototype {ι : Type} (hι : Cardinal.mk ι < Cardinal.continuum)
    (T : ι → Set E0) {A Z : Set E0} (hAZ : A ⊆ Z)
    (hA : ¬ R.Upper A) (hZ : ¬ R.Lower Z)
    (hTA : ∀ i, ¬ Small (T i \ A)) (hZT : ∀ i, ¬ Small (Z \ T i)) :
    ∃ B, A ⊆ B ∧ B ⊆ Z ∧ R.Admissible B ∧
      ∀ i, ¬ Small (B \ T i) ∧ ¬ Small (T i \ B) := by
  classical
  let G := Z \ A
  let S0 (i : ι) : Set E0 := if Small (A \ T i) then G \ T i else Z \ T i
  let S1 (i : ι) : Set E0 := if Small (T i \ Z) then T i ∩ G else T i \ A
  have h0 (i : ι) : ¬ Small (S0 i) := by
    dsimp only [S0]
    split_ifs with hs
    · intro hg
      apply hZT i
      apply small_subset (small_union hs hg)
      intro x hx
      change x ∈ (A \ T i) ∪ ((Z \ A) \ T i)
      simp only [Set.mem_union,Set.mem_sdiff] at hx ⊢
      tauto
    · exact hZT i
  have h1 (i : ι) : ¬ Small (S1 i) := by
    dsimp only [S1]
    split_ifs with hs
    · intro hg
      apply hTA i
      apply small_subset (small_union hs hg)
      intro x hx
      change x ∈ (T i \ Z) ∪ (T i ∩ (Z \ A))
      simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff] at hx ⊢
      tauto
    · exact hTA i
  let traces (p : ι × Bool) : Set E0 := if p.2 then S1 p.1 else S0 p.1
  have ht : ∀ p, ¬ Small (traces p) := by
    rintro ⟨i,b⟩; cases b
    · exact h0 i
    · exact h1 i
  obtain ⟨t,hres⟩ := simultaneous_reservations (cardinal_prod_bool_lt hι) traces ht
  have hr0 (i : ι) : ¬ Small (S0 i ∩ HCell t false) := hres (i,false) false
  have hr1 (i : ι) : ¬ Small (S1 i ∩ HCell t true) := hres (i,true) true
  let A' := A ∪ (HCell t false ∩ G)
  let Z' := Z \ (HCell t true ∩ G)
  have hAA : A ⊆ A' := Set.subset_union_left
  have hZZ : Z' ⊆ Z := Set.sdiff_subset
  have hAZ' : A' ⊆ Z' := by
    intro x hx
    refine ⟨?_,?_⟩
    · rcases hx with hx | hx
      · exact hAZ hx
      · exact hx.2.1
    · intro hh
      rcases hx with hx | hx
      · exact hh.2.2 hx
      · exact Set.disjoint_left.mp (hCell_disjoint t) hx.1 hh.1
  have haInv : KSmall0 (A ∆ A') := by
    apply kSmall0_mono (hCell_kSmall0 t false)
    intro x hx
    change x ∈ A ∆ (A ∪ (HCell t false ∩ G)) at hx
    simp only [Set.mem_symmDiff,Set.mem_union,Set.mem_inter_iff] at hx
    tauto
  have hzInv : KSmall0 (Z ∆ Z') := by
    apply kSmall0_mono (hCell_kSmall0 t true)
    intro x hx
    change x ∈ Z ∆ (Z \ (HCell t true ∩ G)) at hx
    simp only [Set.mem_symmDiff,Set.mem_sdiff,Set.mem_inter_iff] at hx
    tauto
  have haU : ¬ R.Upper A' := ((R.status_invariant hK haInv).1).not.mp hA
  have hzL : ¬ R.Lower Z' := ((R.status_invariant hK hzInv).2.1).not.mp hZ
  obtain ⟨B,hAB,hBZ,hB⟩ := R.exists_admissible_between hAZ' haU hzL
  refine ⟨B,hAA.trans hAB,hBZ.trans hZZ,hB,fun i ↦ ⟨?_,?_⟩⟩
  · by_cases hs : Small (A \ T i)
    · have hr : ¬ Small ((G \ T i) ∩ HCell t false) := by simpa only [S0,ite_eq_left hs] using hr0 i
      intro hbad
      apply hr
      apply small_subset hbad
      intro x hx
      exact ⟨hAB (Or.inr ⟨hx.2,hx.1.1⟩),hx.1.2⟩
    · exact fun hb ↦ hs (small_subset hb (Set.sdiff_subset_sdiff_left (hAA.trans hAB)))
  · by_cases hs : Small (T i \ Z)
    · have hr : ¬ Small ((T i ∩ G) ∩ HCell t true) := by simpa only [S1,ite_eq_left hs] using hr1 i
      intro hbad
      apply hr
      apply small_subset hbad
      intro x hx
      exact ⟨hx.1.1,fun hxB ↦ (hBZ hxB).2 ⟨hx.2,hx.1.2⟩⟩
    · exact fun hb ↦ hs (small_subset hb (Set.sdiff_subset_sdiff_right (hBZ.trans hZZ)))

end RankModel
end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from Prototype.lean =====

namespace OAI

section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

lemma sameClass_iff_differences (T X : Set E0) : SameClass T X ↔ Small (X \ T) ∧ Small (T \ X) := by
  constructor
  · intro h
    exact ⟨small_subset h (by intro x hx; exact Or.inl hx),small_subset h (by intro x hx; exact Or.inr hx)⟩
  · rintro ⟨h1,h2⟩
    exact small_union h1 h2

lemma sameClass_of_small_gap {T I Y : Set E0} (hI : SameClass T I) (hIY : I ⊆ Y)
    (hgap : Small (Y \ I)) : SameClass T Y := by
  apply sameClass_trans hI
  apply small_subset hgap
  intro x hx
  rcases hx with hx|hx
  · exact hx
  · exact (hx.2 (hIY hx.1)).elim

lemma small_sdiff_of_class_subset {T S X Y : Set E0} (hX : SameClass T X)
    (hY : SameClass S Y) (hXY : X ⊆ Y) : Small (T \ S) := by
  apply small_subset (small_union hX hY)
  intro x hx
  have hxy := @hXY x
  simp only [Set.mem_sdiff,Set.mem_union,Set.mem_symmDiff] at hx ⊢
  tauto

def Outcome (I Y B : Set E0) : Prop := B ⊆ I ∨ (I ⊆ B ∧ B ⊆ Y) ∨ Y ⊆ B
lemma outcome_compl {I Y B : Set E0} (h : Outcome I Y B) : Outcome Yᶜ Iᶜ Bᶜ := by
  rcases h with h | ⟨h1,h2⟩ | h
  · exact Or.inr (Or.inr (compl_subset_compl.mpr h))
  · exact Or.inr (Or.inl ⟨compl_subset_compl.mpr h2,compl_subset_compl.mpr h1⟩)
  · exact Or.inl (compl_subset_compl.mpr h)

def Meets (F : Set (Set E0)) (I Y : Set E0) : Prop := ∃ B ∈ F, Outcome I Y B
lemma meets_mono {F G : Set (Set E0)} (hFG : F ⊆ G) {I Y : Set E0} (h : Meets F I Y) : Meets G I Y := by
  obtain ⟨B,hB,hout⟩ := h
  exact ⟨B,hFG hB,hout⟩

lemma localRule_meets_of_small_left (s : Bool) {T I Y : Set E0}
    (hT : ¬ Small T) (hTc : ¬ Small Tᶜ) (hIY : I ⊆ Y) (hTI : Small (T \ I)) :
    Meets (LocalRule s T) I Y := by
  by_cases hI : SameClass T I
  · by_cases hg : Small (Y \ I)
    · exact localRule_interval s hT hTc hIY hI (sameClass_of_small_gap hI hIY hg)
    · obtain ⟨B,hB,hBI | hIBY⟩ := localRule_lower_endpoint s hT hTc hIY hI hg
      · exact ⟨B,hB,Or.inl hBI⟩
      · exact ⟨B,hB,Or.inr (Or.inl hIBY)⟩
  · have hj : SameClass T (T ∩ I) := by
      apply small_subset hTI
      intro x hx
      simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_sdiff] at hx ⊢
      tauto
    have hg : ¬ Small (I \ (T ∩ I)) := by
      intro h
      apply hI
      apply small_subset (small_union h hTI)
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl ⟨hx.1,fun hi ↦ hx.2 hi.1⟩
      · exact Or.inr hx
    obtain ⟨B,hB,hBJ | ⟨_,hBI⟩⟩ := localRule_lower_endpoint s hT hTc inter_subset_right hj hg
    · exact ⟨B,hB,Or.inl (hBJ.trans inter_subset_right)⟩
    · exact ⟨B,hB,Or.inl hBI⟩

lemma localRule_meets_of_small_right (s : Bool) {T I Y : Set E0}
    (hT : ¬ Small T) (hTc : ¬ Small Tᶜ) (hIY : I ⊆ Y) (hYT : Small (Y \ T)) :
    Meets (LocalRule s T) I Y := by
  have he : Tᶜ \ Yᶜ = Y \ T := by ext x; simp only [Set.mem_sdiff,Set.mem_compl_iff]; tauto
  obtain ⟨B,hB,hout⟩ := localRule_meets_of_small_left (!s) hTc (by simpa using hT)
    (compl_subset_compl.mpr hIY) (by rwa [he])
  refine ⟨Bᶜ,?_,?_⟩
  · simpa only [Bool.not_not,compl_compl] using localRule_compl hB
  · simpa only [compl_compl] using outcome_compl hout

abbrev Prototype := Set E0 × Bool

def flipPrototype (p : Prototype) : Prototype := (p.1ᶜ,!p.2)
@[simp] lemma flipPrototype_flip (p : Prototype) : flipPrototype (flipPrototype p) = p := by
  simp [flipPrototype]

def PrototypeBases (P : Set Prototype) : Set (Set E0) := {B | ∃ p ∈ P, B ∈ LocalRule p.2 p.1}
lemma prototypeBases_mono {P Q : Set Prototype} (hPQ : P ⊆ Q) : PrototypeBases P ⊆ PrototypeBases Q := by
  rintro B ⟨p,hp,hB⟩
  exact ⟨p,hPQ hp,hB⟩
lemma localRule_subset_bases {P : Set Prototype} {p : Prototype} (hp : p ∈ P) :
    LocalRule p.2 p.1 ⊆ PrototypeBases P := fun _ h ↦ ⟨p,hp,h⟩

namespace RankModel
variable (R : RankModel D)

structure GoodPrototypes (P : Set Prototype) : Prop where
  admissible : ∀ p ∈ P, R.Admissible p.1
  flip_closed : ∀ p ∈ P, flipPrototype p ∈ P
  separated : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ Small (p.1 \ q.1)

lemma good_empty : R.GoodPrototypes ∅ := ⟨by simp,by simp,by simp⟩

lemma bases_compl_closed {P : Set Prototype} (hP : R.GoodPrototypes P) :
    ∀ ⦃B⦄, B ∈ PrototypeBases P → Bᶜ ∈ PrototypeBases P := by
  rintro B ⟨p,hp,hB⟩
  exact ⟨flipPrototype p,hP.flip_closed p hp,localRule_compl hB⟩

lemma bases_antichain {P : Set Prototype} (hP : R.GoodPrototypes P) :
    ∀ ⦃B C⦄, B ∈ PrototypeBases P → C ∈ PrototypeBases P → B ⊆ C → B = C := by
  rintro B C ⟨p,hp,hB⟩ ⟨q,hq,hC⟩ hBC
  by_cases he : p = q
  · subst q
    exact localRule_antichain p.2 p.1 hB hC hBC
  · exact (hP.separated p hp q hq he
      (small_sdiff_of_class_subset (localRule_class hB) (localRule_class hC) hBC)).elim

lemma bases_swap {P : Set Prototype} :
    ∀ ⦃B⦄, B ∈ PrototypeBases P → ∀ e ∈ B, ∀ f ∉ B, insert f (B \ {e}) ∈ PrototypeBases P := by
  rintro B ⟨p,hp,hB⟩ e he f hf
  exact ⟨p,hp,localRule_swap hB e he f hf⟩

variable (hK : R.ideal = KIdeal)
include hK
lemma bases_admissible {P : Set Prototype} (hP : R.GoodPrototypes P) :
    ∀ ⦃B⦄, B ∈ PrototypeBases P → R.Admissible B := by
  rintro B ⟨p,hp,hB⟩
  exact R.admissible_sameClass hK (hP.admissible p hp) (localRule_class hB)

lemma unmet_separation {P : Set Prototype} (hP : R.GoodPrototypes P)
    {I Y : Set E0} (hIY : I ⊆ Y) (hnot : ¬ Meets (PrototypeBases P) I Y) :
    ∀ p ∈ P, ¬ Small (p.1 \ I) ∧ ¬ Small (Y \ p.1) := by
  intro p hp
  have ht := R.admissible_positive hK (hP.admissible p hp)
  have htc := R.admissible_positive hK (R.admissible_compl (hP.admissible p hp))
  exact ⟨fun hs ↦ hnot (meets_mono (localRule_subset_bases hp)
    (localRule_meets_of_small_left p.2 ht htc hIY hs)),
    fun hs ↦ hnot (meets_mono (localRule_subset_bases hp)
    (localRule_meets_of_small_right p.2 ht htc hIY hs))⟩

end RankModel
end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from PrototypeExtension.lean =====

namespace OAI

section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

def prototypePair (B : Set E0) : Set Prototype := {(B,false),(Bᶜ,true)}
lemma mem_prototypePair {B : Set E0} {p : Prototype} :
    p ∈ prototypePair B ↔ p = (B,false) ∨ p = (Bᶜ,true) := by
  simp only [prototypePair,Set.mem_insert_iff,Set.mem_singleton_iff]
lemma prototypePair_finite (B : Set E0) : (prototypePair B).Finite := (Set.finite_singleton _).insert _
lemma symmDiff_inter_right (X Y : Set E0) : X ∆ (X ∩ Y) = X \ Y := by
  ext x
  simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_sdiff]
  tauto

namespace RankModel
variable (R : RankModel D)

lemma good_union {P Q : Set Prototype} (hP : R.GoodPrototypes P) (hQ : R.GoodPrototypes Q)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, ¬ Small (p.1 \ q.1) ∧ ¬ Small (q.1 \ p.1)) :
    R.GoodPrototypes (P ∪ Q) := by
  constructor
  · intro p hp
    exact hp.elim (hP.admissible p) (hQ.admissible p)
  · intro p hp
    exact hp.elim (fun h ↦ Or.inl (hP.flip_closed p h)) (fun h ↦ Or.inr (hQ.flip_closed p h))
  · intro p hp q hq hne
    rcases hp with hp|hp <;> rcases hq with hq|hq
    · exact hP.separated p hp q hq hne
    · exact (hPQ p hp q hq).1
    · exact (hPQ q hq p hp).2
    · exact hQ.separated p hp q hq hne

variable (hK : R.ideal = KIdeal)
include hK
lemma good_pair {B : Set E0} (hB : R.Admissible B) : R.GoodPrototypes (prototypePair B) := by
  constructor
  · intro p hp
    rcases mem_prototypePair.mp hp with rfl|rfl
    · exact hB
    · exact R.admissible_compl hB
  · intro p hp
    rcases mem_prototypePair.mp hp with rfl|rfl
    · exact mem_prototypePair.mpr (Or.inr rfl)
    · exact mem_prototypePair.mpr (Or.inl (by simp [flipPrototype]))
  · intro p hp q hq hne
    rcases mem_prototypePair.mp hp with rfl|rfl <;>
      rcases mem_prototypePair.mp hq with rfl|rfl
    · exact (hne rfl).elim
    · simpa only [Set.sdiff_compl,Set.inter_self] using R.admissible_positive hK hB
    · simpa only [Set.sdiff_eq_compl_inter,Set.inter_self] using
        R.admissible_positive hK (R.admissible_compl hB)
    · exact (hne rfl).elim

lemma good_insert_pair {P : Set Prototype} (hP : R.GoodPrototypes P) {B : Set E0}
    (hB : R.Admissible B)
    (hsep : ∀ p ∈ P, ¬ Small (B \ p.1) ∧ ¬ Small (p.1 \ B)) :
    R.GoodPrototypes (P ∪ prototypePair B) := by
  apply R.good_union hP (R.good_pair hK hB)
  intro p hp q hq
  rcases mem_prototypePair.mp hq with rfl|rfl
  · exact ⟨(hsep p hp).2,(hsep p hp).1⟩
  · have hh := hsep (flipPrototype p) (hP.flip_closed p hp)
    have h1 : p.1 \ Bᶜ = B \ (flipPrototype p).1 := by
      ext x; simp only [flipPrototype,Set.mem_sdiff,Set.mem_compl_iff]; tauto
    have h2 : Bᶜ \ p.1 = (flipPrototype p).1 \ B := by
      ext x; simp only [flipPrototype,Set.mem_sdiff,Set.mem_compl_iff]; tauto
    exact ⟨by rw [h1]; exact hh.1,by rw [h2]; exact hh.2⟩

lemma upper_difference_positive {I T : Set E0} (hI : R.Upper I) (hT : R.Admissible T) :
    ¬ Small (I \ T) := by
  intro hs
  have hi : KSmall0 (I ∆ (I ∩ T)) := by rw [symmDiff_inter_right]; exact small_kSmall0 hs
  have hup : R.Upper (I ∩ T) := ((R.status_invariant hK hi).1).mp hI
  exact ((R.admissible_iff T).mp hT).1 (R.upper_mono hup inter_subset_right)

lemma lower_difference_positive {Y T : Set E0} (hY : R.Lower Y) (hT : R.Admissible T) :
    ¬ Small (T \ Y) := by
  intro hs
  have hi : KSmall0 (T ∆ (T ∩ Y)) := by rw [symmDiff_inter_right]; exact small_kSmall0 hs
  have ht : R.Admissible (T ∩ Y) := ((R.status_invariant hK hi).2.2).mp hT
  exact ((R.admissible_iff _).mp ht).2 (R.lower_mono hY inter_subset_right)

/-- At an unmet interval the exact reservation construction adds one complementary pair. -/
lemma extend_unmet {P : Set Prototype} (hP : R.GoodPrototypes P)
    (hcard : Cardinal.mk P < Cardinal.continuum) {I Y : Set E0} (hIY : I ⊆ Y)
    (hnot : ¬ Meets (PrototypeBases P) I Y) :
    ∃ B, R.GoodPrototypes (P ∪ prototypePair B) ∧ Meets (PrototypeBases (P ∪ prototypePair B)) I Y := by
  have hsep := R.unmet_separation hK hP hIY hnot
  let T : P → Set E0 := fun p ↦ p.1.1
  have hfinish (B : Set E0) (hB : R.Admissible B)
      (hsepB : ∀ p : P, ¬ Small (B \ T p) ∧ ¬ Small (T p \ B))
      (hout : Outcome I Y B) :
      ∃ B, R.GoodPrototypes (P ∪ prototypePair B) ∧ Meets (PrototypeBases (P ∪ prototypePair B)) I Y := by
    refine ⟨B,R.good_insert_pair hK hP hB (fun p hp ↦ hsepB ⟨p,hp⟩),B,?_,hout⟩
    exact ⟨(B,false),Or.inr (mem_prototypePair.mpr (Or.inl rfl)),localRule_self false B⟩
  by_cases hI : R.Upper I
  · obtain ⟨B,_,hBI,hB,hsepB⟩ := R.insert_prototype hK hcard T (empty_subset I)
      R.not_upper_empty (R.upper_not_lower hI)
      (fun p ↦ by simpa using R.admissible_positive hK (hP.admissible p p.2))
      (fun p ↦ R.upper_difference_positive hK hI (hP.admissible p p.2))
    exact hfinish B hB hsepB (Or.inl hBI)
  by_cases hY : R.Lower Y
  · obtain ⟨B,hYB,_,hB,hsepB⟩ := R.insert_prototype hK hcard T (subset_univ Y)
      (fun h ↦ R.upper_not_lower h hY) R.not_lower_univ
      (fun p ↦ R.lower_difference_positive hK hY (hP.admissible p p.2))
      (fun p ↦ by simpa only [← Set.compl_eq_univ_sdiff] using
        R.admissible_positive hK (R.admissible_compl (hP.admissible p p.2)))
    exact hfinish B hB hsepB (Or.inr (Or.inr hYB))
  obtain ⟨B,hIB,hBY,hB,hsepB⟩ := R.insert_prototype hK hcard T hIY hI hY
    (fun p ↦ (hsep p p.2).1) (fun p ↦ (hsep p p.2).2)
  exact hfinish B hB hsepB (Or.inr (Or.inl ⟨hIB,hBY⟩))

end RankModel
end InfiniteMatroidCounterexample
end

end OAI

-- ===== adapted from TransfiniteConstruction.lean =====

namespace OAI

section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

def stagePrototypes : Option (Set E0) → Set Prototype
  | none => ∅
  | some B => prototypePair B
lemma stagePrototypes_finite (o : Option (Set E0)) : (stagePrototypes o).Finite := by
  cases o with
  | none => exact finite_empty
  | some B => exact prototypePair_finite B

def pastPrototypes (f : CIndex → Option (Set E0)) (a : CIndex) : Set Prototype :=
  ⋃ b : Iio a, stagePrototypes (f b)
def initialPrototypes (f : CIndex → Option (Set E0)) (a : CIndex) : Set Prototype :=
  pastPrototypes f a ∪ stagePrototypes (f a)
def allPrototypes (f : CIndex → Option (Set E0)) : Set Prototype :=
  ⋃ a, stagePrototypes (f a)

lemma stage_subset_past {f : CIndex → Option (Set E0)} {a b : CIndex} (h : b < a) :
    stagePrototypes (f b) ⊆ pastPrototypes f a := by
  intro p hp
  exact mem_iUnion.mpr ⟨⟨b,h⟩,hp⟩
lemma stage_subset_initial {f : CIndex → Option (Set E0)} {a b : CIndex} (h : b ≤ a) :
    stagePrototypes (f b) ⊆ initialPrototypes f a := by
  rcases h.lt_or_eq with h|rfl
  · exact (stage_subset_past h).trans subset_union_left
  · exact subset_union_right
lemma initial_subset_past {f : CIndex → Option (Set E0)} {a b : CIndex} (h : b < a) :
    initialPrototypes f b ⊆ pastPrototypes f a := by
  rintro p (hp|hp)
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hp
    exact stage_subset_past (c.2.trans h) hc
  · exact stage_subset_past h hp
lemma initial_subset_all (f : CIndex → Option (Set E0)) (a : CIndex) :
    initialPrototypes f a ⊆ allPrototypes f := by
  rintro p (hp|hp)
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨c,hc⟩
  · exact mem_iUnion.mpr ⟨a,hp⟩
lemma past_cardinal (f : CIndex → Option (Set E0)) (a : CIndex) :
    Cardinal.mk (pastPrototypes f a) < Cardinal.continuum :=
  finite_union_small (cindex_predecessors a) _ (fun b ↦ stagePrototypes_finite (f b))

lemma exists_interval_enumeration :
    ∃ e : CIndex → (Set E0 × Set E0), Function.Surjective e := by
  classical
  obtain ⟨e,he⟩ := exists_set_enumeration (E0 × Bool)
  refine ⟨fun a ↦ ({x | (x,false) ∈ e a},{x | (x,true) ∈ e a}),?_⟩
  rintro ⟨I,Y⟩
  obtain ⟨a,ha⟩ := he {p | if p.2 then p.1 ∈ Y else p.1 ∈ I}
  exact ⟨a,by simp [ha]⟩

namespace RankModel
variable (R : RankModel D)

lemma good_past_of_initial (f : CIndex → Option (Set E0)) (a : CIndex)
    (h : ∀ b < a, R.GoodPrototypes (initialPrototypes f b)) :
    R.GoodPrototypes (pastPrototypes f a) := by
  constructor
  · intro p hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact (h b b.2).admissible p (Or.inr hb)
  · intro p hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact initial_subset_past b.2 ((h b b.2).flip_closed p (Or.inr hb))
  · intro p hp q hq hne
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    obtain ⟨c,hc⟩ := mem_iUnion.mp hq
    have hg := h (max b.1 c.1) (max_lt b.2 c.2)
    exact hg.separated p (stage_subset_initial (le_max_left _ _) hb)
      q (stage_subset_initial (le_max_right _ _) hc) hne

lemma good_all_of_initial (f : CIndex → Option (Set E0))
    (h : ∀ a, R.GoodPrototypes (initialPrototypes f a)) :
    R.GoodPrototypes (allPrototypes f) := by
  constructor
  · intro p hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    exact (h a).admissible p (Or.inr ha)
  · intro p hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    exact initial_subset_all f a ((h a).flip_closed p (Or.inr ha))
  · intro p hp q hq hne
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hq
    exact (h (max a b)).separated p (stage_subset_initial (le_max_left _ _) ha)
      q (stage_subset_initial (le_max_right _ _) hb) hne

variable (hK : R.ideal = KIdeal)
include hK
lemma exists_stage (P : Set Prototype) (hP : R.GoodPrototypes P)
    (hcard : Cardinal.mk P < Cardinal.continuum) (I Y : Set E0) :
    ∃ o : Option (Set E0), R.GoodPrototypes (P ∪ stagePrototypes o) ∧
      (I ⊆ Y → Meets (PrototypeBases (P ∪ stagePrototypes o)) I Y) := by
  classical
  by_cases hIY : I ⊆ Y
  · by_cases hmet : Meets (PrototypeBases P) I Y
    · exact ⟨none,by simpa [stagePrototypes],by simpa [stagePrototypes] using (fun _ : I ⊆ Y ↦ hmet)⟩
    · obtain ⟨B,hB,hmet⟩ := R.extend_unmet hK hP hcard hIY hmet
      exact ⟨some B,hB,fun _ ↦ hmet⟩
  · exact ⟨none,by simpa [stagePrototypes],fun h ↦ (hIY h).elim⟩

noncomputable def assemblyStep (e : CIndex → (Set E0 × Set E0)) (a : CIndex)
    (f : Iio a → Option (Set E0)) : Option (Set E0) := by
  classical
  let P := ⋃ b : Iio a, stagePrototypes (f b)
  exact if h : R.GoodPrototypes P then
    Classical.choose (R.exists_stage hK P h
      (finite_union_small (cindex_predecessors a) _ (fun b ↦ stagePrototypes_finite (f b))) (e a).1 (e a).2)
    else none

noncomputable def assembled (e : CIndex → (Set E0 × Set E0)) : CIndex → Option (Set E0) :=
  wellFounded_lt.fix (fun a f ↦ R.assemblyStep hK e a (fun b ↦ f b b.2))

lemma assembled_eq (e : CIndex → (Set E0 × Set E0)) (a : CIndex) :
    R.assembled hK e a = R.assemblyStep hK e a (fun b ↦ R.assembled hK e b) :=
  WellFounded.fix_eq _ _ _

lemma assemblyStep_spec (e : CIndex → (Set E0 × Set E0)) (f : CIndex → Option (Set E0)) (a : CIndex)
    (h : R.GoodPrototypes (pastPrototypes f a)) :
    R.GoodPrototypes (pastPrototypes f a ∪ stagePrototypes (R.assemblyStep hK e a (fun b ↦ f b))) ∧
      ((e a).1 ⊆ (e a).2 →
        Meets (PrototypeBases (pastPrototypes f a ∪ stagePrototypes (R.assemblyStep hK e a (fun b ↦ f b))))
          (e a).1 (e a).2) := by
  classical
  unfold pastPrototypes at h ⊢
  simp only [assemblyStep,dite_eq_left h]
  exact Classical.choose_spec (R.exists_stage hK _ h
    (finite_union_small (cindex_predecessors a) _ (fun b ↦ stagePrototypes_finite (f b))) _ _)

lemma assembled_good_initial (e : CIndex → (Set E0 × Set E0)) (a : CIndex) :
    R.GoodPrototypes (initialPrototypes (R.assembled hK e) a) := by
  induction a using (wellFounded_lt (α := CIndex)).induction with
  | h a ih =>
    have hg := R.good_past_of_initial (R.assembled hK e) a ih
    have hs := (R.assemblyStep_spec hK e (R.assembled hK e) a hg).1
    change R.GoodPrototypes (pastPrototypes (R.assembled hK e) a ∪ stagePrototypes (R.assembled hK e a))
    rw [R.assembled_eq hK e a]
    exact hs

lemma assembled_meets (e : CIndex → (Set E0 × Set E0)) (a : CIndex)
    (hIY : (e a).1 ⊆ (e a).2) :
    Meets (PrototypeBases (allPrototypes (R.assembled hK e))) (e a).1 (e a).2 := by
  have hg := R.good_past_of_initial (R.assembled hK e) a
    (fun b _ ↦ R.assembled_good_initial hK e b)
  have hs := (R.assemblyStep_spec hK e (R.assembled hK e) a hg).2 hIY
  rw [← R.assembled_eq hK e a] at hs
  exact meets_mono (prototypeBases_mono (initial_subset_all _ _)) hs

/-- The continuum recursion meets every interval and preserves all old classes. -/
lemma exists_complete_prototypes : ∃ P : Set Prototype,
    R.GoodPrototypes P ∧ ∀ I Y, I ⊆ Y → Meets (PrototypeBases P) I Y := by
  obtain ⟨e,he⟩ := exists_interval_enumeration
  refine ⟨allPrototypes (R.assembled hK e),R.good_all_of_initial _ (R.assembled_good_initial hK e),?_⟩
  intro I Y hIY
  obtain ⟨a,ha⟩ := he (I,Y)
  have hs := R.assembled_meets hK e a (by simpa [ha] using hIY)
  simpa [ha] using hs


end RankModel
end InfiniteMatroidCounterexample
end

end OAI



namespace OAI
section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

lemma glue_not_small_infinite {X : Set E0} (h : ¬ Small X) : X.Infinite :=
  fun hfin ↦ h (small_finite hfin)

lemma glue_fProbe_add_card_ge {T D C : Set E0} (hDC : D ⊆ C) (n : ℕ) :
    fProbe T n D + (traceFinset (blockPrefix n) (C \ D)).card ≤ fProbe T n C := by
  classical
  have hC : C = D ∪ (C \ D) := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hx
      by_cases hxD : x ∈ D
      · exact Or.inl hxD
      · exact Or.inr ⟨hx, hxD⟩
    · rintro (hx | ⟨hx, _⟩)
      · exact hDC hx
      · exact hx
  have hcard : ((traceFinset (blockPrefix n) C).card : ℝ) =
      (traceFinset (blockPrefix n) D).card +
        (traceFinset (blockPrefix n) (C \ D)).card := by
    have h : (traceFinset (blockPrefix n) C).card =
        (traceFinset (blockPrefix n) D).card +
          (traceFinset (blockPrefix n) (C \ D)).card := by
      conv_lhs => rw [hC]
      rw [traceFinset_union, Finset.card_union_of_disjoint
        (traceFinset_disjoint _ Set.disjoint_sdiff_right)]
    exact_mod_cast h
  have hsup : tailSup (dProbe T D) n ≤ tailSup (dProbe T C) n :=
    tailSup_mono (dProbe_bddAbove T C) (fun m _ ↦ dProbe_mono T hDC m)
  have hinf : tailInf (dProbe T D) n ≤ tailInf (dProbe T C) n :=
    tailInf_mono (dProbe_bddBelow T D) (fun m _ ↦ dProbe_mono T hDC m)
  have hmul : ((blockPrefix n).card : ℝ) *
        (tailSup (dProbe T D) n + tailInf (dProbe T D) n) ≤
      ((blockPrefix n).card : ℝ) *
        (tailSup (dProbe T C) n + tailInf (dProbe T C) n) :=
    mul_le_mul_of_nonneg_left (add_le_add hsup hinf) (Nat.cast_nonneg _)
  have hfun : ∀ X : Set E0, fProbe T n X =
      pProbe T X n + ((blockPrefix n).card : ℝ) *
        (tailSup (dProbe T X) n + tailInf (dProbe T X) n) := fun X ↦ rfl
  have hp : ∀ X : Set E0, pProbe T X n =
      ((traceFinset (blockPrefix n) X).card : ℝ) -
        ((traceFinset (blockPrefix n) T).card : ℝ) := fun X ↦ rfl
  rw [hfun D, hfun C, hp D, hp C]
  linarith [hcard, hmul]

lemma glue_exists_trace_card_ge {X : Set E0} (hX : X.Infinite) (M : ℕ) :
    ∃ N, ∀ n ≥ N, M ≤ (traceFinset (blockPrefix n) X).card := by
  obtain ⟨F, hFX, hFcard⟩ := hX.exists_subset_card_eq M
  obtain ⟨N, hN⟩ := finite_subset_prefix (X := (F : Set E0)) F.finite_toSet
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : F ⊆ traceFinset (blockPrefix n) X := by
    intro x hx
    rw [mem_traceFinset]
    exact ⟨prefix_mono hn (hN hx), hFX hx⟩
  rw [← hFcard]
  exact Finset.card_le_card hsub

lemma glue_lower_not_subset {T B C : Set E0} (hB : B ∈ LocalLower T) (hC : C ∈ LocalLower T)
    (hinf : (C \ B).Infinite) : (B \ C).Infinite := by
  classical
  intro hfin
  set D : Set E0 := B ∩ C with hDdef
  have hDB : D ⊆ B := inter_subset_left
  have hDC : D ⊆ C := inter_subset_right
  have hBD : B \ D = B \ C := by
    ext x
    simp only [hDdef, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hfinBD : (B \ D).Finite := by rwa [hBD]
  set k : ℕ := (B \ D).ncard with hkdef
  have hev := finite_change_eventually (T := T) hDB hfinBD
  have hlim := probeLiminf_finite_change hev
  have hfreqC : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, fProbe T n C < ε := by
    intro ε hε
    have hlt : probeLiminf (fProbe T) C < (ε : EReal) := by
      have h0 : (0 : EReal) < (ε : EReal) := by
        simpa using EReal.coe_lt_coe_iff.mpr hε
      exact lt_of_le_of_lt hC.2.2 h0
    have hh := frequently_lt_of_liminf_lt (u := fun n ↦ ((fProbe T n C : ℝ) : EReal)) (h := hlt)
    simpa only [EReal.coe_lt_coe_iff] using hh
  have hinfCD : (C \ D).Infinite := hinf.mono (by
    intro x hx
    exact ⟨hx.1, fun hxD ↦ hx.2 hxD.1⟩)
  obtain ⟨N, hN⟩ := glue_exists_trace_card_ge hinfCD (k + 3)
  have hfreqD : ∃ᶠ n in atTop,
      ((fProbe T n D : ℝ) : EReal) ≤ ((-( (k : ℝ) + 2) : ℝ) : EReal) := by
    have h1 := hfreqC 1 one_pos
    have hev2 : ∀ᶠ n in atTop, (k + 3 : ℕ) ≤ (traceFinset (blockPrefix n) (C \ D)).card :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ hN n hn⟩
    have hboth := h1.and_eventually hev2
    refine hboth.mono fun n hn ↦ ?_
    have hge := glue_fProbe_add_card_ge (T := T) hDC n
    have hcardR : ((k + 3 : ℕ) : ℝ) ≤
        ((traceFinset (blockPrefix n) (C \ D)).card : ℝ) := by exact_mod_cast hn.2
    apply EReal.coe_le_coe_iff.mpr
    push_cast at hcardR
    linarith [hge, hn.1, hcardR]
  have hleD : probeLiminf (fProbe T) D ≤ ((-( (k : ℝ) + 2) : ℝ) : EReal) :=
    liminf_le_of_frequently_le' hfreqD
  have hltD : probeLiminf (fProbe T) D < ((-( (k : ℝ) + 1) : ℝ) : EReal) :=
    lt_of_le_of_lt hleD (EReal.coe_lt_coe_iff.mpr (by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith))
  have hltB : probeLiminf (fProbe T) B < ((-1 : ℝ) : EReal) := by
    rw [hlim]
    have hadd := EReal.add_lt_add_right_coe hltD (k : ℝ)
    have heq : ((-( (k : ℝ) + 1) : ℝ) : EReal) + ((k : ℝ) : EReal) =
        ((-1 : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      ring
    rwa [heq] at hadd
  have hge := hB.2.1
  have hge' : ((-1 : ℝ) : EReal) < probeLiminf (fProbe T) B := by
    simpa using hge
  exact absurd hltB (not_lt.mpr hge'.le)

lemma glue_localRule_not_subset {s : Bool} {T B C : Set E0}
    (hB : B ∈ LocalRule s T) (hC : C ∈ LocalRule s T)
    (hinf : (C \ B).Infinite) : (B \ C).Infinite := by
  cases s with
  | false =>
    have hB' : B ∈ LocalLower T := by simpa [LocalRule] using hB
    have hC' : C ∈ LocalLower T := by simpa [LocalRule] using hC
    exact glue_lower_not_subset hB' hC' hinf
  | true =>
    have hB' : Bᶜ ∈ LocalLower Tᶜ := by simpa [LocalRule, LocalUpper] using hB
    have hC' : Cᶜ ∈ LocalLower Tᶜ := by simpa [LocalRule, LocalUpper] using hC
    have h1 : (Bᶜ \ Cᶜ).Infinite := by
      have he : Bᶜ \ Cᶜ = C \ B := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_compl_iff]
        tauto
      rwa [he]
    have h2 := glue_lower_not_subset hC' hB' h1
    have he : Cᶜ \ Bᶜ = B \ C := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_compl_iff]
      tauto
    rwa [he] at h2

lemma glue_bases_diff {R : RankModel D} {P : Set Prototype} (hP : R.GoodPrototypes P)
    {B C : Set E0} (hB : B ∈ PrototypeBases P) (hC : C ∈ PrototypeBases P)
    (hne : ¬ ((B \ C).Finite ∧ (C \ B).Finite)) :
    (B \ C).Infinite ∧ (C \ B).Infinite := by
  classical
  obtain ⟨p, hp, hBp⟩ := hB
  obtain ⟨q, hq, hCq⟩ := hC
  have key : ∀ {B C : Set E0} {p q : Prototype}, p ∈ P → q ∈ P →
      B ∈ LocalRule p.2 p.1 → C ∈ LocalRule q.2 q.1 →
      ¬ ((B \ C).Finite ∧ (C \ B).Finite) → (B \ C).Infinite := by
    intro B C p q hp hq hBp hCq hne hfin
    by_cases hfin2 : (C \ B).Finite
    · exact absurd ⟨hfin, hfin2⟩ hne
    · have hinf : (C \ B).Infinite := hfin2
      by_cases hpq : p = q
      · subst q
        exact glue_localRule_not_subset hBp hCq hinf hfin
      · exfalso
        have hsep := hP.separated p hp q hq hpq
        apply hsep
        have hPB : Small (p.1 \ B) := small_subset (localRule_class hBp) (by
          intro x hx
          exact Or.inr hx)
        have hCQ : Small (C \ q.1) := small_subset (localRule_class hCq) (by
          intro x hx
          exact Or.inl hx)
        have hBCsmall : Small (B \ C) := small_finite hfin
        apply small_subset (small_union (small_union hPB hBCsmall) hCQ)
        intro x hx
        by_cases hxB : x ∈ B
        · by_cases hxC : x ∈ C
          · exact Or.inr ⟨hxC, hx.2⟩
          · exact Or.inl (Or.inr ⟨hxB, hxC⟩)
        · exact Or.inl (Or.inl ⟨hx.1, hxB⟩)
  refine ⟨key hp hq hBp hCq hne, key hq hp hCq hBp (fun h ↦ hne ⟨h.2, h.1⟩)⟩

def glueFinSetoid (ℬ : Set (Set E0)) : Setoid ℬ where
  r := fun B C ↦ (B.1 \ C.1).Finite ∧ (C.1 \ B.1).Finite
  iseqv :=
    { refl := fun B ↦ by simp
      symm := by
        intro x y h
        exact ⟨h.2, h.1⟩
      trans := by
        intro B C D h1 h2
        constructor
        · exact (h1.1.union h2.1).subset (by
            intro x hx
            by_cases hxC : x ∈ C.1
            · exact Or.inr ⟨hxC, hx.2⟩
            · exact Or.inl ⟨hx.1, hxC⟩)
        · exact (h2.2.union h1.2).subset (by
            intro x hx
            by_cases hxC : x ∈ C.1
            · exact Or.inr ⟨hxC, hx.2⟩
            · exact Or.inl ⟨hx.1, hxC⟩) }

noncomputable def glueSelected (ℬ : Set (Set E0)) : Set (Set E0) :=
  {B | ∃ q : Quotient (glueFinSetoid ℬ), (Quotient.out q).1 = B}

lemma glueSelected_subset {ℬ : Set (Set E0)} {B : Set E0} (hB : B ∈ glueSelected ℬ) :
    B ∈ ℬ := by
  obtain ⟨q, rfl⟩ := hB
  exact (Quotient.out q).2

lemma glueSelected_exists_rep {ℬ : Set (Set E0)} {B : Set E0} (hB : B ∈ ℬ) :
    ∃ A ∈ glueSelected ℬ, (A \ B).Finite ∧ (B \ A).Finite := by
  refine ⟨(Quotient.out (@Quotient.mk _ (glueFinSetoid ℬ) ⟨B, hB⟩)).1, ⟨_, rfl⟩, ?_⟩
  have h := Quotient.exact (s := glueFinSetoid ℬ)
    (Quotient.out_eq (@Quotient.mk _ (glueFinSetoid ℬ) ⟨B, hB⟩))
  exact h

lemma glueSelected_eq_of {ℬ : Set (Set E0)} {A C : Set E0}
    (hA : A ∈ glueSelected ℬ) (hC : C ∈ glueSelected ℬ)
    (h : (A \ C).Finite ∧ (C \ A).Finite) : A = C := by
  obtain ⟨q, hq⟩ := hA
  obtain ⟨q', hq'⟩ := hC
  have hqq : q = q' := by
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    apply Quotient.sound
    show ((Quotient.out q).1 \ (Quotient.out q').1).Finite ∧
      ((Quotient.out q').1 \ (Quotient.out q).1).Finite
    rw [hq, hq']
    exact h
  subst hqq
  rw [← hq, ← hq']

theorem glue_exists_strong_E0 : ∃ 𝒜0 : Set (Set E0),
    (∀ B ∈ 𝒜0, B.Infinite ∧ Bᶜ.Infinite) ∧
    (∀ B ∈ 𝒜0, ∀ C ∈ 𝒜0, B ≠ C → (B \ C).Infinite) ∧
    ∀ I Y : Set E0, I ⊆ Y → ∃ B ∈ 𝒜0,
      ((B \ I).Finite ∨ (I \ B).Finite) ∧ ((B \ Y).Finite ∨ (Y \ B).Finite) := by
  classical
  obtain ⟨R, hR⟩ := exists_concrete_rank
  obtain ⟨P, hP, hmeet⟩ := R.exists_complete_prototypes hR
  refine ⟨glueSelected (PrototypeBases P), ?_, ?_, ?_⟩
  · intro B hB
    have hBadm := R.bases_admissible hR hP (glueSelected_subset hB)
    exact ⟨glue_not_small_infinite (R.admissible_positive hR hBadm),
      glue_not_small_infinite (R.admissible_positive hR (R.admissible_compl hBadm))⟩
  · intro B hB C hC hne
    have hnot : ¬ ((B \ C).Finite ∧ (C \ B).Finite) :=
      fun h ↦ hne (glueSelected_eq_of hB hC h)
    exact (glue_bases_diff hP (glueSelected_subset hB) (glueSelected_subset hC) hnot).1
  · intro I Y hIY
    obtain ⟨B, hB, hout⟩ := hmeet I Y hIY
    obtain ⟨A, hA, hAB1, hAB2⟩ := glueSelected_exists_rep hB
    refine ⟨A, hA, ?_⟩
    rcases hout with hBI | ⟨hIB, hBY⟩ | hYB
    · have s1 : (A \ I).Finite := hAB1.subset (by
        intro x hx
        exact ⟨hx.1, fun hxB ↦ hx.2 (hBI hxB)⟩)
      have s2 : (A \ Y).Finite := hAB1.subset (by
        intro x hx
        exact ⟨hx.1, fun hxB ↦ hx.2 (hIY (hBI hxB))⟩)
      exact ⟨Or.inl s1, Or.inl s2⟩
    · have s1 : (I \ A).Finite := hAB2.subset (by
        intro x hx
        exact ⟨hIB hx.1, hx.2⟩)
      have s2 : (A \ Y).Finite := hAB1.subset (by
        intro x hx
        exact ⟨hx.1, fun hxB ↦ hx.2 (hBY hxB)⟩)
      exact ⟨Or.inr s1, Or.inl s2⟩
    · have s1 : (I \ A).Finite := hAB2.subset (by
        intro x hx
        exact ⟨hYB (hIY hx.1), hx.2⟩)
      have s2 : (Y \ A).Finite := hAB2.subset (by
        intro x hx
        exact ⟨hYB hx.1, hx.2⟩)
      exact ⟨Or.inr s1, Or.inr s2⟩

lemma glue_equiv_image_sdiff {α β : Type*} (e : α ≃ β) (X Y : Set α) :
    e '' X \ e '' Y = e '' (X \ Y) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro hy
    exact hnot ⟨x, hy, rfl⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩
    exact hy (e.injective hzy ▸ hz)

end InfiniteMatroidCounterexample
end
end OAI

open OAI.InfiniteMatroidCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_374167.main := by
  classical
  obtain ⟨𝒜0, hmid, hanti, hstrong⟩ := glue_exists_strong_E0
  refine ⟨{a | ∃ A ∈ 𝒜0, labelEquiv '' A = a}, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨hinf, hinfC⟩ := hmid A hA
    refine ⟨?_, ?_⟩
    · exact hinf.image labelEquiv.injective.injOn
    · have hcompl : (labelEquiv '' A)ᶜ = labelEquiv '' Aᶜ := by
        ext y
        constructor
        · intro hy
          refine ⟨labelEquiv.symm y, ?_, by simp⟩
          show labelEquiv.symm y ∉ A
          intro h
          exact hy ⟨labelEquiv.symm y, h, by simp⟩
        · rintro ⟨x, hx, rfl⟩
          show labelEquiv x ∉ labelEquiv '' A
          rintro ⟨z, hz, hzy⟩
          exact hx (labelEquiv.injective hzy ▸ hz)
      rw [hcompl]
      exact hinfC.image labelEquiv.injective.injOn
  · intro a ha b hb hab hfin
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨C, hC, rfl⟩ := hb
    have hAC : A ≠ C := fun h ↦ hab (by rw [h])
    have hfin' : (labelEquiv '' (A \ C)).Finite := by
      rw [← glue_equiv_image_sdiff]
      exact hfin
    exact hanti A hA C hC hAC (hfin'.of_finite_image labelEquiv.injective.injOn)
  · intro p q _hp _hq hpq
    have hpqfin : (p \ q).Finite := hpq
    set P : Set E0 := labelEquiv ⁻¹' p with hPdef
    set Q : Set E0 := labelEquiv ⁻¹' q with hQdef
    have hPQfin : (P \ Q).Finite := by
      have he : P \ Q = labelEquiv ⁻¹' (p \ q) := (Set.preimage_sdiff labelEquiv p q).symm
      rw [he]
      exact hpqfin.preimage labelEquiv.injective.injOn
    have hIY : P ⊆ Q ∪ P := by
      intro x hx
      exact Or.inr hx
    obtain ⟨A, hA, hcompI, hcompY⟩ := hstrong P (Q ∪ P) hIY
    have himgdiff : ∀ {X : Set E0} {Y : Set ℕ},
        labelEquiv '' X \ Y = labelEquiv '' (X \ labelEquiv ⁻¹' Y) := by
      intro X Y
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxY⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hxY⟩
    have hfin_image : ∀ {X : Set E0} {Y : Set ℕ},
        (labelEquiv '' X \ Y).Finite ↔ (X \ labelEquiv ⁻¹' Y).Finite := by
      intro X Y
      rw [himgdiff]
      constructor
      · intro hf
        exact hf.of_finite_image labelEquiv.injective.injOn
      · intro hf
        exact hf.image _
    have hfin_image' : ∀ {X Y : Set E0} {Z : Set ℕ},
        (labelEquiv '' X \ labelEquiv '' Y).Finite ↔ (X \ Y).Finite := by
      intro X Y Z
      rw [glue_equiv_image_sdiff]
      constructor
      · intro hf
        exact hf.of_finite_image labelEquiv.injective.injOn
      · intro hf
        exact hf.image _
    have hp_eq : p = labelEquiv '' P := by
      rw [hPdef]
      exact (Set.image_preimage_eq p labelEquiv.surjective).symm
    refine ⟨labelEquiv '' A, ⟨A, hA, rfl⟩, ?_, ?_⟩
    · show ((labelEquiv '' A) \ p).Finite ∨ (p \ (labelEquiv '' A)).Finite
      rcases hcompI with h | h
      · exact Or.inl ((hfin_image).mpr h)
      · refine Or.inr ?_
        rw [hp_eq, glue_equiv_image_sdiff]
        exact h.image _
    · show ((labelEquiv '' A) \ q).Finite ∨ (q \ (labelEquiv '' A)).Finite
      rcases hcompY with h | h
      · refine Or.inl ((hfin_image).mpr ?_)
        exact (h.union hPQfin).subset (by
          intro x hx
          by_cases hxP : x ∈ P
          · exact Or.inr ⟨hxP, hx.2⟩
          · exact Or.inl ⟨hx.1, by
              intro hxY
              rcases hxY with hxQ | hxP'
              · exact hx.2 hxQ
              · exact hxP hxP'⟩)
      · refine Or.inr ?_
        have hQA : (Q \ A).Finite := h.subset (by
          intro x hx
          exact ⟨Or.inl hx.1, hx.2⟩)
        have hq_eq : q = labelEquiv '' Q := by
          rw [hQdef]
          exact (Set.image_preimage_eq q labelEquiv.surjective).symm
        rw [hq_eq, glue_equiv_image_sdiff]
        exact hQA.image _
