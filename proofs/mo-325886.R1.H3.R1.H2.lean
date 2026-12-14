import OMAReductions.R_mo_325886_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-325886.R1.H3.lean (author @connoranderson)
-- The declarations below are copied verbatim from that merged proof (all of it except its final OMA.solution and its inlined copy of the reduction, which is imported).


/-!
# Hucht's scalar Euler product

For every 0 < q < 1, the nonnegative sum of squared, weighted Cauchy minors
equals the inverse fourth root of the Euler product. The proof uses a formal
Gaussian in the power sums. A finite Vandermonde determinant identifies its
normalized pivot coefficients with Hucht's two parity blocks. Taking the
Hall norm splits the partition sum into two independent copies of the original
minor series. Euler's ordinary partition generating series supplies the
real evaluation and absolute convergence.

The original problem was posed by Alfred Hucht. Its rational minor formulation
is the scalar hypothesis of the preceding reduction.
-/

section HuchtFileFrobeniusRows

open Finset
namespace HuchtFrobenius

/-- Rows sorted in increasing order, including leading zero padding. -/
abbrev Rows (N n : ℕ) := {f : Fin N → ℕ // Monotone f ∧ ∑ i, f i = n}

private def entries {N : ℕ} (f : Fin N → ℕ) : Multiset ℕ := List.ofFn f

private lemma sorted_entries {N : ℕ} (f : Fin N → ℕ) (hf : Monotone f) :
    (entries f).sort = List.ofFn f := by
  exact List.mergeSort_eq_self _ hf.sortedLE_ofFn.pairwise

private lemma entries_unique {N : ℕ} {f g : Fin N → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : entries f = entries g) : f = g := by
  apply List.ofFn_injective
  rw [← sorted_entries f hf, ← sorted_entries g hg, h]

private lemma exists_sorted (m : Multiset ℕ) (N : ℕ) (hm : m.card = N) :
    ∃ f : Fin N → ℕ, Monotone f ∧ entries f = m := by
  let L := m.sort
  have hL : L.length = N := by simpa [L] using hm
  subst N
  have h : L.length = m.card := by simp [L]
  let f : Fin m.card → ℕ := fun i => L.get (Fin.cast h.symm i)
  have hlist : List.ofFn f = L := by
    apply List.ext_getElem
    · simpa using h.symm
    · intro i hi hj
      simp [f]
  refine ⟨f, ?_, ?_⟩
  · rw [← List.sortedLE_ofFn_iff, hlist]
    exact (Multiset.pairwise_sort m (· ≤ ·)).sortedLE
  · simp only [entries, hlist, L, Multiset.sort_eq]

private lemma count_pos_parts {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  simpa [p.parts_sum] using Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)

private def toPartition {N n : ℕ} (f : Rows N n) : Nat.Partition n :=
  Nat.Partition.ofSums n (entries f.val) (by simpa [entries, List.sum_ofFn] using f.property.2)

private lemma recover {N n : ℕ} (f : Rows N n) :
    entries f.val =
      Multiset.replicate (N-(toPartition f).parts.card) 0 + (toPartition f).parts := by
  let m := entries f.val
  have hsplit := Multiset.filter_add_not (· = 0) m
  rw [Multiset.filter_eq'] at hsplit
  have hc := congrArg Multiset.card hsplit
  have hm : m.card = N := by simp [m, entries]
  simp only [Multiset.card_add, Multiset.card_replicate, hm] at hc
  change m.count 0 + (m.filter (· ≠ 0)).card = N at hc
  change m = Multiset.replicate (N - (m.filter (· ≠ 0)).card) 0 + m.filter (· ≠ 0)
  rw [show N - (m.filter (· ≠ 0)).card = m.count 0 by omega]
  exact hsplit.symm

private lemma toPartition_bijective {N n : ℕ} (hN : n ≤ N) :
    Function.Bijective (@toPartition N n) := by
  constructor
  · intro f g he
    apply Subtype.ext
    apply entries_unique f.property.1 g.property.1
    rw [recover f, recover g, he]
  · intro p
    let m := Multiset.replicate (N - p.parts.card) 0 + p.parts
    have hcard := (count_pos_parts p).trans hN
    have hm : m.card = N := by simp [m]; omega
    obtain ⟨f, hf, hfm⟩ := exists_sorted m N hm
    have hsum := congrArg Multiset.sum hfm
    have hs : ∑ i, f i = n := by simpa [m, entries, List.sum_ofFn, p.parts_sum] using hsum
    refine ⟨⟨f, hf, hs⟩, Nat.Partition.ext ?_⟩
    change (entries f).filter (· ≠ 0) = p.parts
    rw [hfm]
    have hfilt : p.parts.filter (· ≠ 0) = p.parts := Multiset.filter_eq_self.mpr (fun _ ha => (p.parts_pos ha).ne')
    have hz : (Multiset.replicate (N - p.parts.card) 0).filter (· ≠ 0) = 0 :=
      Multiset.filter_eq_nil.mpr (fun _ ha => not_not_intro (Multiset.eq_of_mem_replicate ha))
    rw [show m = _ from rfl, Multiset.filter_add, hfilt, hz, zero_add]

noncomputable def partitionRows {N n : ℕ} (hN : n ≤ N) : Nat.Partition n ≃ Rows N n :=
  (Equiv.ofBijective toPartition (toPartition_bijective hN)).symm

/-- Finite occupied exponents, measured above the vacuum rows 0 through N−1. -/
abbrev Exponents (N n : ℕ) := {S : Finset ℕ // S.card = N ∧ S.sum id = (range N).sum id + n}

private def shift {N n : ℕ} (f : Rows N n) (i : Fin N) := f.val i + i.val

private lemma shift_mono {N n : ℕ} (f : Rows N n) : StrictMono (shift f) := by
  intro i j hij
  exact add_lt_add_of_le_of_lt (f.property.1 hij.le) hij

private def exponentSet {N n : ℕ} (f : Rows N n) : Exponents N n := by
  let S := univ.image (shift f)
  have hi := (shift_mono f).injective
  refine ⟨S, ?_, ?_⟩
  · simp [S, card_image_of_injective _ hi]
  · rw [show S.sum id = ∑ i, shift f i by simp [S, sum_image hi.injOn]]
    simp only [shift, sum_add_distrib, f.property.2, id_eq]
    have hi : (∑ i : Fin N, i.val) = (range N).sum id := Fin.sum_univ_eq_sum_range id N
    simpa [id_eq] using congrArg (n + ·) hi |>.trans (Nat.add_comm n _)

private lemma mono_sub_index {N : ℕ} (f : Fin N → ℕ) (hf : StrictMono f) :
    Monotone (fun i => f i - i.val) ∧ ∀ i, i.val ≤ f i := by
  cases N with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ N =>
    constructor
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      have h := hf (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    · intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have h := hf (Fin.castSucc_lt_succ (i := i))
        simp only [Fin.val_castSucc] at ih
        simp only [Fin.val_succ]
        omega

private lemma exponentSet_bijective {N n : ℕ} : Function.Bijective (@exponentSet N n) := by
  constructor
  · intro f g he
    have hset := congrArg Subtype.val he
    change univ.image (shift f) = univ.image (shift g) at hset
    have hcard := (exponentSet f).property.1
    have hf := Finset.orderEmbOfFin_unique hcard (f := shift f)
      (fun i => mem_image_of_mem _ (mem_univ i)) (shift_mono f)
    have hg := Finset.orderEmbOfFin_unique hcard (f := shift g)
      (fun i => by change _ ∈ univ.image (shift f); rw [hset]; exact mem_image_of_mem _ (mem_univ i))
      (shift_mono g)
    apply Subtype.ext
    funext i
    exact Nat.add_right_cancel (congrFun (hf.trans hg.symm) i)
  · intro S
    let b := S.val.orderEmbOfFin S.property.1
    obtain ⟨hm,hb⟩ := mono_sub_index b b.strictMono
    let f (i : Fin N) := b i - i.val
    have hshift (i : Fin N) : f i + i.val = b i := Nat.sub_add_cancel (hb i)
    have himg : univ.image b = S.val := image_orderEmbOfFin_univ _ _
    have hsum : ∑ i, b i = S.val.sum id := by
      rw [← himg, sum_image b.injective.injOn]; rfl
    have hgrade : ∑ i, f i = n := by
      have hs := Finset.sum_congr (s₁ := univ) rfl (fun i _ => hshift i)
      rw [sum_add_distrib, hsum, S.property.2] at hs
      have hi : (∑ i : Fin N, i.val) = (range N).sum id := Fin.sum_univ_eq_sum_range id N
      rw [hi] at hs
      omega
    refine ⟨⟨f, hm, hgrade⟩, Subtype.ext ?_⟩
    change univ.image (fun i => f i + i.val) = S.val
    simpa only [hshift] using himg

noncomputable def partitionExponents {N n : ℕ} (hN : n ≤ N) :
    Nat.Partition n ≃ Exponents N n :=
  (partitionRows hN).trans (Equiv.ofBijective exponentSet exponentSet_bijective)

/-- Deleting the padded zeros recovers exactly the original multiset of positive parts. -/
theorem partitionRows_parts {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    ((List.ofFn (partitionRows hN p).val : List ℕ) : Multiset ℕ).filter (· ≠ 0) = p.parts := by
  exact congrArg Nat.Partition.parts
    ((Equiv.ofBijective toPartition (toPartition_bijective hN)).apply_symm_apply p)

/-- With padded row lengths in increasing order, the occupied exponent in slot i is λᵢ+i. -/
theorem partitionExponents_eq {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    (partitionExponents hN p).val = univ.image (fun i : Fin N => (partitionRows hN p).val i + i.val) :=
  rfl

end HuchtFrobenius

end HuchtFileFrobeniusRows

section HuchtFileFrobeniusPacking

open Finset
namespace HuchtFrobenius

def degree (A L : Finset ℕ) : ℕ := A.card + A.sum id + L.sum id

/-- The arm and leg coordinates, as decreasing sets, in homogeneous degree n. -/
abbrev Coordinates (n : ℕ) := {p : Finset ℕ × Finset ℕ //
  p.1.card = p.2.card ∧ degree p.1 p.2 = n}

def reflect (N j : ℕ) := N-1-j
def holes (N : ℕ) (L : Finset ℕ) := L.image (reflect N)
def raised (N : ℕ) (A : Finset ℕ) := A.image (fun a => N+a)
def pack (N : ℕ) (A L : Finset ℕ) := (range N \ holes N L) ∪ raised N A

def arms (N : ℕ) (S : Finset ℕ) := (S.filter (N ≤ ·)).image (· - N)
def legs (N : ℕ) (S : Finset ℕ) := holes N (range N \ S)

private lemma flip_flip {N j : ℕ} (hj : j < N) : reflect N (reflect N j) = j := by
  dsimp [reflect]; omega

private lemma flip_lt {N j : ℕ} (hj : j < N) : reflect N j < N := by
  dsimp [reflect]; omega

private lemma flip_inj {N : ℕ} {L : Finset ℕ} (hL : L ⊆ range N) :
    Set.InjOn (reflect N) L := by
  intro x hx y hy he
  have hx' := flip_flip (mem_range.mp (hL hx))
  have hy' := flip_flip (mem_range.mp (hL hy))
  exact hx'.symm.trans ((congrArg (reflect N) he).trans hy')

private lemma holes_bound {N : ℕ} {L : Finset ℕ} (hL : L ⊆ range N) :
    holes N L ⊆ range N := by
  intro x hx
  rcases mem_image.mp hx with ⟨l,hl,rfl⟩
  exact mem_range.mpr (flip_lt (mem_range.mp (hL hl)))

private lemma mem_holes {N x : ℕ} {L : Finset ℕ} (hL : L ⊆ range N) (hx : x < N) :
    x ∈ holes N L ↔ reflect N x ∈ L := by
  constructor
  · rintro he
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    rwa [flip_flip (mem_range.mp (hL hl))]
  · intro h
    exact mem_image.mpr ⟨_,h,flip_flip hx⟩

private lemma mem_raised {N x : ℕ} {A : Finset ℕ} : x ∈ raised N A ↔ N ≤ x ∧ x-N ∈ A := by
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    simp [ha]
  · rintro ⟨h,ha⟩
    exact mem_image.mpr ⟨_,ha,by omega⟩

theorem mem_arms {N x : ℕ} {S : Finset ℕ} : x ∈ arms N S ↔ N+x ∈ S := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    obtain ⟨hs,hN⟩ := mem_filter.mp hy
    rwa [show N+x=y by omega]
  · intro hx
    exact mem_image.mpr ⟨N+x,mem_filter.mpr ⟨hx,by omega⟩,by omega⟩

private lemma legs_bound (N : ℕ) (S : Finset ℕ) : legs N S ⊆ range N :=
  holes_bound sdiff_subset

theorem mem_legs {N x : ℕ} {S : Finset ℕ} :
    x ∈ legs N S ↔ x<N ∧ reflect N x ∉ S := by
  constructor
  · intro h
    have hx := mem_range.mp (legs_bound N S h)
    exact ⟨hx,(mem_sdiff.mp ((mem_holes sdiff_subset hx).mp h)).2⟩
  · rintro ⟨hx,hb⟩
    exact (mem_holes sdiff_subset hx).mpr (mem_sdiff.mpr ⟨mem_range.mpr (flip_lt hx),hb⟩)

private lemma low_pack {N x : ℕ} {A L : Finset ℕ} (hL : L ⊆ range N) (hx : x < N) :
    x ∈ pack N A L ↔ reflect N x ∉ L := by
  simp [pack,mem_raised,mem_holes hL hx,hx,Nat.not_le.mpr hx]

private lemma high_pack {N x : ℕ} {A L : Finset ℕ} (hx : N ≤ x) :
    x ∈ pack N A L ↔ x-N ∈ A := by
  simp [pack, mem_raised, hx, Nat.not_lt.mpr hx]

theorem arms_pack (N : ℕ) (A L : Finset ℕ) : arms N (pack N A L) = A := by
  ext x
  rw [mem_arms, high_pack (show N ≤ N+x by omega)]
  simp

theorem legs_pack {N : ℕ} {L : Finset ℕ} (hL : L ⊆ range N) (A : Finset ℕ) :
    legs N (pack N A L) = L := by
  ext x
  by_cases hx : x < N
  · simp [mem_legs, hx, low_pack hL (flip_lt hx), flip_flip hx]
  · have h : x ∉ L := fun he => hx (mem_range.mp (hL he))
    simp [mem_legs,hx,h]

theorem pack_arms_legs (N : ℕ) (S : Finset ℕ) : pack N (arms N S) (legs N S) = S := by
  ext x
  by_cases hx : x < N
  · simp [low_pack (legs_bound N S) hx, mem_legs, flip_lt hx, flip_flip hx]
  · rw [high_pack (by omega), mem_arms, show N+(x-N)=x by omega]

private lemma disj (N : ℕ) (A L : Finset ℕ) :
    Disjoint (range N \ holes N L) (raised N A) := by
  apply disjoint_left.mpr
  intro x hx hy
  have := mem_range.mp (mem_sdiff.mp hx).1
  have := (mem_raised.mp hy).1
  omega

private lemma pack_card {N : ℕ} (A L : Finset ℕ) (hL : L ⊆ range N) :
    (pack N A L).card + L.card = N + A.card := by
  have hl : (holes N L).card = L.card := card_image_of_injOn (flip_inj hL)
  have ha : (raised N A).card = A.card := card_image_of_injective _ ((show Function.Injective (fun x : ℕ => N+x) from fun _ _ h => Nat.add_left_cancel h))
  have hs := card_sdiff_add_card_eq_card (holes_bound hL)
  rw [card_range, hl] at hs
  rw [pack, card_union_of_disjoint (disj N A L), ha]
  omega

private lemma pack_sum {N : ℕ} (A L : Finset ℕ) (hL : L ⊆ range N) (hc : A.card = L.card) :
    (pack N A L).sum id = (range N).sum id + degree A L := by
  have hs := sum_sdiff (f := id) (holes_bound hL)
  change (range N \ holes N L).sum id + (holes N L).sum id = (range N).sum id at hs
  have hflip : (holes N L).sum id + L.sum id + L.card = L.card * N := by
    have h := sum_congr (s₁ := L) rfl (f := fun j => reflect N j + j + 1) (g := fun _ => N)
      (fun j hj => by have := mem_range.mp (hL hj); dsimp [reflect]; omega)
    simpa [holes, sum_image (flip_inj hL), sum_add_distrib] using h
  have hraised : (raised N A).sum id = A.card*N + A.sum id := by
    have hi : Function.Injective (fun x : ℕ => N+x) := fun _ _ h => Nat.add_left_cancel h
    rw [raised, sum_image hi.injOn]
    change ∑ x ∈ A, (N+x) = A.card*N + ∑ x ∈ A, x
    rw [sum_add_distrib]
    simp
  rw [pack, sum_union (disj N A L), hraised, hc]
  change (range N \ holes N L).sum id + (L.card*N + A.sum id) =
    (range N).sum id + (A.card + A.sum id + L.sum id)
  rw [hc]
  omega

private lemma coordinate_bound {n N : ℕ} (hN : n ≤ N) (p : Coordinates n) :
    p.val.2 ⊆ range N := by
  intro x hx
  have hle : x ≤ p.val.2.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  have hpos : 0 < p.val.2.card := card_pos.mpr ⟨x,hx⟩
  have he := p.property.2
  have hc := p.property.1
  dsimp only [degree] at he
  exact mem_range.mpr (by omega)

noncomputable def coordinateExponents {N n : ℕ} (hN : n ≤ N) : Coordinates n ≃
    {S : Finset ℕ // S.card = N ∧ S.sum id = (range N).sum id + n} where
  toFun p := ⟨pack N p.val.1 p.val.2, by
    have h := pack_card p.val.1 p.val.2 (coordinate_bound hN p)
    have hc := p.property.1
    omega, by rw [pack_sum _ _ (coordinate_bound hN p) p.property.1, p.property.2]⟩
  invFun S := ⟨(arms N S.val,legs N S.val), by
    have h := pack_card (arms N S.val) (legs N S.val) (legs_bound N S.val)
    rw [pack_arms_legs, S.property.1] at h
    exact (Nat.add_left_cancel h).symm, by
    have hc : (arms N S.val).card = (legs N S.val).card := by
      have h := pack_card (arms N S.val) (legs N S.val) (legs_bound N S.val)
      rw [pack_arms_legs, S.property.1] at h
      omega
    have h := pack_sum (arms N S.val) (legs N S.val) (legs_bound N S.val) hc
    rw [pack_arms_legs, S.property.2] at h
    exact (Nat.add_left_cancel h).symm⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (arms_pack N p.val.1 p.val.2) (legs_pack (coordinate_bound hN p) _)
  right_inv S := Subtype.ext (pack_arms_legs N S.val)

end HuchtFrobenius

end HuchtFileFrobeniusPacking

section HuchtFileFrobenius

open Finset

namespace HuchtFrobenius

/-- The finite Frobenius correspondence using N padded rows in degree n. -/
noncomputable def partitionCoordinatesAt {N n : ℕ} (hN : n ≤ N) : Nat.Partition n ≃ Coordinates n :=
  (partitionExponents hN).trans (coordinateExponents hN).symm

noncomputable def partitionCoordinates (n : ℕ) : Nat.Partition n ≃ Coordinates n :=
  partitionCoordinatesAt (le_refl n)

theorem coordinate_arms {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    (partitionCoordinatesAt hN p).val.1 = arms N (partitionExponents hN p).val := rfl

theorem coordinate_legs {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    (partitionCoordinatesAt hN p).val.2 = legs N (partitionExponents hN p).val := rfl

/-- The inverse map adds the occupied rows N+a and deletes the pivot rows N−1−b. -/
theorem reconstruct_exponents {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    pack N (partitionCoordinatesAt hN p).val.1 (partitionCoordinatesAt hN p).val.2 =
      (partitionExponents hN p).val :=
  pack_arms_legs N _

theorem card_coordinates (n : ℕ) : Nat.card (Coordinates n) = Fintype.card (Nat.Partition n) :=
  (Nat.card_congr (partitionCoordinates n).symm).trans Nat.card_eq_fintype_card

theorem sum_coordinates {G : Type*} [AddCommMonoid G] [TopologicalSpace G] [T2Space G]
    {n : ℕ} (w : Coordinates n → G) :
    (∑ p : Nat.Partition n, w (partitionCoordinates n p)) = ∑' q : Coordinates n, w q := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact (partitionCoordinates n).tsum_eq w

end HuchtFrobenius

end HuchtFileFrobenius

section HuchtFileCauchyPlancherel

open Matrix MvPolynomial
open scoped Matrix

namespace CauchyPlancherel

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A two-alphabet Cauchy kernel determines the dual Gram matrix as well. -/
theorem reverse_gram (K : Matrix I I ℚ) (z : I → ℚ) (hz : ∀ i, z i ≠ 0)
    (cauchy : K * diagonal (fun i => (z i)⁻¹) * K.transpose = 1) :
    K.transpose * K = diagonal z := by
  let D : Matrix I I ℚ := diagonal z
  let J : Matrix I I ℚ := diagonal (fun i => (z i)⁻¹)
  have dj : D*J = 1 := by
    rw [show D*J = diagonal (fun i => z i*(z i)⁻¹) from diagonal_mul_diagonal _ _]
    simp [hz,diagonal_one]
  have inverse : (J*K.transpose)*K = 1 := (mul_eq_one_comm.mp (by simpa [Matrix.mul_assoc] using cauchy :
    K*(J*K.transpose) = 1))
  calc
    K.transpose*K = (D*J)*(K.transpose*K) := by rw [dj,one_mul]
    _ = D*((J*K.transpose)*K) := by simp only [Matrix.mul_assoc]
    _ = diagonal z := by rw [inverse,mul_one]

theorem norm_of_gram (K : Matrix I I ℚ) (z : I → ℚ) (hz : ∀ i, z i ≠ 0)
    (cauchy : K * diagonal (fun i => (z i)⁻¹) * K.transpose = 1) (a : I → ℚ) :
    (∑ i, (K.mulVec a i)^2) = ∑ i, (a i)^2 * z i := by
  have gram := reverse_gram K z hz cauchy
  calc
    _ = K.mulVec a ⬝ᵥ K.mulVec a := by simp [dotProduct,pow_two]
    _ = a ⬝ᵥ K.transpose.mulVec (K.mulVec a) := (dotProduct_transpose_mulVec K a (K.mulVec a)).symm
    _ = a ⬝ᵥ (diagonal z).mulVec a := by rw [mulVec_mulVec,gram]
    _ = _ := by simp [dotProduct,mulVec_diagonal,pow_two,mul_left_comm,mul_comm]

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev Two (n : ℕ) := MvPolynomial (Fin n) (P n)

noncomputable def tensor {n : ℕ} (F G : P n) : Two n :=
  (MvPolynomial.map (MvPolynomial.C : ℚ →+* P n) F) * MvPolynomial.C G

/-- In nested polynomial rings this is coefficient extraction in independent alphabets. -/
noncomputable def mixed {n : ℕ} (x y : Fin n →₀ ℕ) (H : Two n) : ℚ :=
  MvPolynomial.coeff y (MvPolynomial.coeff x H)

private theorem coeff_mul_C {σ R : Type*} [CommSemiring R] (e : σ →₀ ℕ)
    (f : MvPolynomial σ R) (r : R) : MvPolynomial.coeff e (f*C r) = MvPolynomial.coeff e f * r := by
  rw [mul_comm,coeff_C_mul,mul_comm]

theorem mixed_tensor {n : ℕ} (x y : Fin n →₀ ℕ) (F G : P n) :
    mixed x y (tensor F G) = MvPolynomial.coeff x F * MvPolynomial.coeff y G := by
  simp [mixed,tensor,coeff_mul_C,coeff_map,coeff_C_mul]

omit [DecidableEq I] in
theorem mixed_weighted_sum {n : ℕ} (x y : Fin n →₀ ℕ) (k : I → ℚ) (F G : I → P n) :
    (mixed x y (∑ i, (C (C (k i)) : Two n)*tensor (F i) (G i))) =
      ∑ i, k i * (MvPolynomial.coeff x (F i) * MvPolynomial.coeff y (G i)) := by
  simp [mixed,tensor,coeff_sum,coeff_C_mul,coeff_mul_C,coeff_map]

/-- An explicit polynomial Cauchy identity, together with monomial selectors for its
alternants, gives the rational Plancherel norm of any power-sum coordinate vector. -/
theorem norm_from_double_cauchy {n : ℕ} (t : I → Fin n →₀ ℕ) (A Pμ : I → P n)
    (z : I → ℚ) (hz : ∀ i, z i ≠ 0)
    (orth : ∀ l m, MvPolynomial.coeff (t l) (A m) = if l=m then 1 else 0)
    (cauchy : (∑ i, tensor (A i) (A i)) =
      ∑ i, (C (C ((z i)⁻¹)) : Two n)*tensor (Pμ i) (Pμ i)) (a : I → ℚ) :
    (∑ l, (MvPolynomial.coeff (t l) (∑ i, C (a i)*Pμ i))^2) = ∑ i, (a i)^2*z i := by
  let K : Matrix I I ℚ := fun l m => MvPolynomial.coeff (t l) (Pμ m)
  have h : K * diagonal (fun i => (z i)⁻¹) * K.transpose = 1 := by
    ext l m
    have eq := congrArg (mixed (t l) (t m)) cauchy
    have lhs : mixed (t l) (t m) (∑ i, tensor (A i) (A i)) = (1 : Matrix I I ℚ) l m := by
      have v := mixed_weighted_sum (t l) (t m) (fun _ : I => (1:ℚ)) A A
      simpa [orth,Matrix.one_apply,eq_comm] using v
    rw [lhs,mixed_weighted_sum] at eq
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    simpa only [K,mul_left_comm,mul_assoc] using eq.symm
  convert norm_of_gram K z hz h a using 1
  simp only [K,Matrix.mulVec,dotProduct,coeff_sum,coeff_C_mul]; simp [mul_comm]

end CauchyPlancherel

end HuchtFileCauchyPlancherel

section HuchtFileAlternantExtraction

open MvPolynomial Matrix Equiv

namespace CauchyPlancherel

noncomputable def degreeVector {n : ℕ} (v : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v

noncomputable def alternant {n : ℕ} (e : Fin n → ℕ) : P n :=
  (Matrix.of fun i j : Fin n => (X i : P n) ^ e j).det

private theorem coeff_permutation_monomial {n : ℕ} (t e : Fin n → ℕ) (σ : Perm (Fin n)) :
    coeff (degreeVector t) (∏ j, (X (σ j) : P n)^e j) =
      if ∀ j, t (σ j) = e j then 1 else 0 := by
  classical
  have permute : (∏ j, (X (σ j) : P n)^e j) = ∏ j, (X j : P n)^e (σ.symm j) := by
    simpa using Equiv.prod_comp σ (fun j => (X j : P n)^e (σ.symm j))
  rw [permute,coeff_prod_X_pow]
  congr 1
  apply propext
  constructor
  · intro h j
    have hj := DFunLike.congr_fun h (σ j)
    simpa [degreeVector] using hj
  · intro h
    ext j
    simpa [degreeVector] using h (σ.symm j)

private theorem perm_match {I : Type*} {n : ℕ} (e : I → Fin n → ℕ)
    (hi : Function.Injective e) (hm : ∀ l, StrictMono (e l)) (l m : I) (σ : Perm (Fin n))
    (h : ∀ j, e l (σ j) = e m j) : l=m ∧ σ=1 := by
  have mono : StrictMono σ := fun a b ab => (hm l).lt_iff_lt.mp (by rw [h,h]; exact hm m ab)
  have unit : σ = 1 := Equiv.ext fun j => mono.apply_eq
  subst σ
  exact ⟨hi (funext h),rfl⟩

/-- In a rational alternant each strictly increasing exponent tuple selects its own determinant. -/
theorem alternant_selector {I : Type*} [DecidableEq I] {n : ℕ} (e : I → Fin n → ℕ)
    (hi : Function.Injective e) (hm : ∀ l, StrictMono (e l)) (l m : I) :
    coeff (degreeVector (e l)) (alternant (e m)) = if l=m then 1 else 0 := by
  classical
  rw [alternant,Matrix.det_apply,coeff_sum]
  simp only [Matrix.of_apply,coeff_smul,coeff_permutation_monomial]
  by_cases lm : l=m
  · subst m
    rw [if_pos rfl,Finset.sum_eq_single (1 : Perm (Fin n))]
    · simp
    · intro σ _ hs
      rw [if_neg (fun h => hs (perm_match e hi hm l l σ h).2),smul_zero]
    · simp
  · rw [if_neg lm]
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg (fun h => lm (perm_match e hi hm l m σ h).1),smul_zero]

noncomputable def powerSum (n k : ℕ) : P n := ∑ i, (X i : P n)^k
noncomputable def powerSumProduct (n : ℕ) (parts : Multiset ℕ) : P n :=
  (parts.map (powerSum n)).prod

/-- Plancherel as a direct consequence of one determinant Cauchy identity in two actual alphabets.
The diagonal weight, including the usual z_μ, is explicit and arbitrary. -/
theorem plancherel_of_alternant_cauchy {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (e : I → Fin n → ℕ) (parts : I → Multiset ℕ)
    (hi : Function.Injective e) (hm : ∀ l, StrictMono (e l))
    (z : I → ℚ) (hz : ∀ i, z i ≠ 0)
    (cauchy : (∑ l, tensor (alternant (e l)) (alternant (e l))) =
      ∑ l, (C (C ((z l)⁻¹)) : Two n) * tensor
        (alternant Fin.val * powerSumProduct n (parts l)) (alternant Fin.val * powerSumProduct n (parts l)))
    (a : I → ℚ) :
    (∑ l, (coeff (degreeVector (e l)) (∑ m, C (a m) * (alternant Fin.val * powerSumProduct n (parts m))))^2) =
      ∑ l, (a l)^2*z l :=
  norm_from_double_cauchy _ _ _ z hz (alternant_selector e hi hm) cauchy a

end CauchyPlancherel

end HuchtFileAlternantExtraction

section HuchtFilePartitionPlancherel

open MvPolynomial Matrix
namespace CauchyPlancherel

private theorem card_le_sum {s : Multiset ℕ} (h : ∀ k ∈ s, 0<k) : s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons k s ih =>
    have hp := h k (by simp)
    have hh := ih (fun j hj => h j (by simp [hj]))
    simp only [Multiset.card_cons,Multiset.sum_cons]; omega

private def padded {d : ℕ} (n : ℕ) (shape : Nat.Partition d) : Multiset ℕ :=
  shape.parts + Multiset.replicate (n-shape.parts.card) 0

private theorem padded_card {d n : ℕ} (hn : d≤n) (shape : Nat.Partition d) :
    (padded n shape).card = n := by
  have b := card_le_sum (s := shape.parts) (fun _ h => shape.parts_pos h)
  rw [shape.parts_sum] at b
  simp only [padded,Multiset.card_add,Multiset.card_replicate]; omega

private def sortedParts {d : ℕ} (n : ℕ) (shape : Nat.Partition d) : List ℕ :=
  (padded n shape).sort (· ≤ ·)

private theorem sorted_length {d n : ℕ} (hn : d≤n) (shape : Nat.Partition d) :
    (sortedParts n shape).length = n :=
  (Multiset.length_sort _).trans (padded_card hn shape)

/-- Parts padded by zeros in increasing order, shifted by (0,1,...,n-1). -/
def exponent {d n : ℕ} (hn : d≤n) (shape : Nat.Partition d) (i : Fin n) : ℕ :=
  i.val + (sortedParts n shape).get ⟨i.val,by rw [sorted_length hn]; exact i.isLt⟩

theorem exponent_strict {d n : ℕ} (hn : d≤n) (shape : Nat.Partition d) :
    StrictMono (exponent hn shape) := by
  intro i j h
  unfold exponent
  apply Nat.add_lt_add_of_lt_of_le h
  apply (Multiset.pairwise_sort _ _).rel_get_of_lt
  exact h

theorem exponent_injective {d n : ℕ} (hn : d≤n) :
    Function.Injective (exponent hn) := by
  intro l m e
  have eq : sortedParts n l = sortedParts n m := by
    apply List.ext_get
    · rw [sorted_length hn,sorted_length hn]
    · intro i h1 h2
      have b : i<n := (sorted_length hn l) ▸ h1
      exact Nat.add_left_cancel (congrFun e (⟨i,b⟩ : Fin n))
  have pe : padded n l = padded n m := by
    simpa [sortedParts] using congrArg (fun t : List ℕ => (t : Multiset ℕ)) eq
  have recover (p : Nat.Partition d) : (padded n p).filter (· ≠ 0) = p.parts := by
    simp [padded,Multiset.filter_eq_self.mpr (fun _ h => (p.parts_pos h).ne')]
    intro k hk
    exact Multiset.eq_of_mem_replicate hk
  exact Nat.Partition.ext (by rw [←recover l,←recover m,pe])

/-- The centralizer factor z_μ = ∏_k k^(m_k)m_k!. -/
noncomputable def zWeight {d : ℕ} (p : Nat.Partition d) : ℚ :=
  ∏ k ∈ p.parts.toFinset, (k:ℚ)^(p.parts.count k) * (p.parts.count k).factorial

theorem zWeight_ne {d : ℕ} (p : Nat.Partition d) : zWeight p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have positive : 0 < k := p.parts_pos (Multiset.mem_toFinset.mp hk)
  positivity

theorem tensor_mul {n : ℕ} (F G H J : P n) :
    tensor (F*G) (H*J) = tensor F H * tensor G J := by
  simp only [tensor,map_mul]; ring

/-- The Hall norm on polynomials of any finite degree, using the two-alphabet Cauchy identity
and the determinant definition of the Schur polynomials. -/
theorem partition_plancherel {d n : ℕ} (hn : d≤n)
    (s : Nat.Partition d → P n)
    (alternants : ∀ l, alternant (exponent hn l) = alternant Fin.val * s l)
    (cauchy : (∑ l : Nat.Partition d, tensor (s l) (s l)) = ∑ l : Nat.Partition d,
      (C (C ((zWeight l)⁻¹)) : Two n)*tensor (powerSumProduct n l.parts) (powerSumProduct n l.parts))
    (a : Nat.Partition d → ℚ) :
    (∑ l : Nat.Partition d, (coeff (degreeVector (exponent hn l))
      (alternant Fin.val * ∑ m : Nat.Partition d, C (a m)*powerSumProduct n m.parts))^2) =
      ∑ l : Nat.Partition d, (a l)^2*zWeight l := by
  classical
  let Δ : P n := alternant Fin.val
  have expanded : (∑ l : Nat.Partition d, tensor (alternant (exponent hn l)) (alternant (exponent hn l))) =
      ∑ l : Nat.Partition d, (C (C ((zWeight l)⁻¹)) : Two n)*
        tensor (Δ*powerSumProduct n l.parts) (Δ*powerSumProduct n l.parts) := by
    have H := congrArg (fun f => tensor Δ Δ*f) cauchy
    simp only [Finset.mul_sum] at H
    simp_rw [alternants,tensor_mul]
    simpa [Δ,mul_left_comm,mul_assoc] using H
  have main := plancherel_of_alternant_cauchy (exponent hn) (fun p => p.parts)
    (exponent_injective hn) (exponent_strict hn) zWeight zWeight_ne expanded a
  convert main using 1
  simp only [Finset.mul_sum,mul_left_comm]

/-- Direct change of basis for two presentations of the same polynomial. -/
theorem hall_isometry {d n : ℕ} (hn : d≤n) (s : Nat.Partition d → P n)
    (alternants : ∀ l, alternant (exponent hn l) = alternant Fin.val * s l)
    (cauchy : (∑ l : Nat.Partition d, tensor (s l) (s l)) = ∑ l : Nat.Partition d,
      (C (C ((zWeight l)⁻¹)) : Two n)*tensor (powerSumProduct n l.parts) (powerSumProduct n l.parts))
    (a c : Nat.Partition d → ℚ)
    (same : (∑ l : Nat.Partition d, C (c l)*s l) = ∑ l : Nat.Partition d, C (a l)*powerSumProduct n l.parts) :
    (∑ l : Nat.Partition d, (c l)^2) = ∑ l : Nat.Partition d, (a l)^2*zWeight l := by
  classical
  have sel := alternant_selector (exponent hn) (exponent_injective hn) (exponent_strict hn)
  have pick (l : Nat.Partition d) :
      coeff (degreeVector (exponent hn l))
        (alternant Fin.val * ∑ m : Nat.Partition d, C (a m)*powerSumProduct n m.parts) = c l := by
    rw [←same,Finset.mul_sum,coeff_sum]
    simp_rw [mul_left_comm (alternant Fin.val),←alternants,coeff_C_mul,sel]
    simp
  simpa only [pick] using partition_plancherel hn s alternants cauchy a

end CauchyPlancherel

end HuchtFilePartitionPlancherel

section HuchtFileFrobeniusExponent

open Finset
namespace HuchtFrobenius

theorem exponent_eq_row {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) (i : Fin N) :
    CauchyPlancherel.exponent hn p i = (partitionRows hn p).val i + i.val := by
  let f := (partitionRows hn p).val
  let m : Multiset ℕ := List.ofFn f
  have he : m.filter (· ≠ 0) = p.parts := partitionRows_parts hn p
  have hs := Multiset.filter_add_not (· = 0) m
  rw [Multiset.filter_eq'] at hs
  change Multiset.replicate (m.count 0) 0 + m.filter (· ≠ 0) = m at hs
  rw [he] at hs
  have hc := congrArg Multiset.card hs
  have hm : m.card = N := by simp [m]
  simp only [Multiset.card_add, Multiset.card_replicate, hm] at hc
  have hcount : m.count 0 = N-p.parts.card := by omega
  rw [hcount,add_comm] at hs
  have sorted : (p.parts + Multiset.replicate (N-p.parts.card) 0).sort = List.ofFn f := by
    rw [hs]
    exact List.mergeSort_eq_self _ (partitionRows hn p).property.1.sortedLE_ofFn.pairwise
  change i.val + ((p.parts+Multiset.replicate (N-p.parts.card) 0).sort (· ≤ ·))[i.val]'(by rw [sorted]; simp) = f i + i.val
  simp [sorted, add_comm]

theorem exponent_image {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) :
    univ.image (CauchyPlancherel.exponent hn p) = (partitionExponents hn p).val := by
  rw [partitionExponents_eq]
  apply Finset.image_congr
  exact fun i _ => exponent_eq_row hn p i

noncomputable def exponentOrder {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) :
    Fin N ≃ (partitionExponents hn p).val :=
  ((partitionExponents hn p).val.orderIsoOfFin (partitionExponents hn p).property.1).toEquiv

theorem exponentOrder_apply {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) (i : Fin N) :
    (exponentOrder hn p i).val = CauchyPlancherel.exponent hn p i := by
  have H := orderEmbOfFin_unique (partitionExponents hn p).property.1
    (f := CauchyPlancherel.exponent hn p)
    (fun j => by rw [← exponent_image hn p]; exact mem_image_of_mem _ (mem_univ _))
    (CauchyPlancherel.exponent_strict hn p)
  exact (congrFun H i).symm

end HuchtFrobenius

end HuchtFileFrobeniusExponent

section HuchtFileMixedExtraction

open Finset Matrix PowerSeries CauchyPlancherel

namespace HuchtFrobenius

/-- Substitute xᵢt for the univariate formal variable. -/
noncomputable def atVariable {N : ℕ} (i : Fin N) : PowerSeries ℚ →+* PowerSeries (P N) :=
  (rescale (MvPolynomial.X i)).comp (map (MvPolynomial.C : ℚ →+* P N))

theorem atVariable_coeff {N : ℕ} (i : Fin N) (F : PowerSeries ℚ) (k : ℕ) :
    coeff k (atVariable i F) = MvPolynomial.X i ^ k * MvPolynomial.C (coeff k F) := by
  simp [atVariable, coeff_rescale, coeff_map]

private theorem extract_product {N : ℕ} (F : Fin N → PowerSeries ℚ) (e : Fin N → ℕ) :
    MvPolynomial.coeff (degreeVector e) (coeff (∑ i, e i) (∏ i, atVariable i (F i))) =
      ∏ i, coeff (e i) (F i) := by
  classical
  rw [PowerSeries.coeff_prod, MvPolynomial.coeff_sum]
  have oneTerm (l : Fin N →₀ ℕ) :
      MvPolynomial.coeff (degreeVector e) (∏ i : Fin N, coeff (l i) (atVariable i (F i))) =
      if degreeVector e = l then ∏ i, coeff (l i) (F i) else 0 := by
    simp only [atVariable_coeff, prod_mul_distrib, ← map_prod]
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
    have hind : Finsupp.indicator univ (fun i _ => l i) = l := by ext; simp
    rw [hind]
    split <;> simp
  simp_rw [oneTerm]
  have hmem : degreeVector e ∈ univ.finsuppAntidiag (∑ i, e i) := by
    simp [mem_finsuppAntidiag, degreeVector]
  rw [sum_eq_single (degreeVector e)]
  · simp [degreeVector]
  · intro l _ hl; simp [Ne.symm hl]
  · exact fun h => (h hmem).elim

/-- Independent variables in the rows make the mixed coefficient of a determinant
the determinant of the corresponding univariate coefficients. -/
theorem mixed_determinant {N : ℕ} (F : Fin N → PowerSeries ℚ) (e : Fin N → ℕ) :
    MvPolynomial.coeff (degreeVector e)
      (coeff (∑ i, e i) (Matrix.of fun i j : Fin N => atVariable i (F j)).det) =
      (Matrix.of fun i j : Fin N => coeff (e i) (F j)).det := by
  classical
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin N => atVariable i (F j)),
      ← Matrix.det_transpose (Matrix.of fun i j : Fin N => coeff (e i) (F j))]
  simp only [Matrix.det_apply, map_sum, MvPolynomial.coeff_sum, Matrix.transpose_apply, Matrix.of_apply,
    Units.smul_def, map_zsmul, MvPolynomial.coeff_smul]
  apply sum_congr rfl
  intro σ _
  rw [extract_product]

end HuchtFrobenius

end HuchtFileMixedExtraction

section HuchtFileCycleSeries

open PowerSeries Finset Filter Topology
open scoped PowerSeries.WithPiTopology

namespace HuchtCycle
variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def weight (a : ℕ → R) (k r : ℕ) : R :=
  a k ^ r * algebraMap ℚ R (1 / (r.factorial : ℚ))

noncomputable def E (a : ℕ → R) : PowerSeries R := Nat.Partition.genFun (weight a)

noncomputable def factor (a : ℕ → R) (i : ℕ) : PowerSeries R :=
  expand (i+1) (by omega) (rescale (a (i+1)) (exp R))

private noncomputable local instance discreteBase : TopologicalSpace R := ⊥
private local instance : DiscreteTopology R := ⟨rfl⟩

omit [Algebra ℚ R] in
private lemma hasSum_expanded (m : ℕ) (hm : 0 < m) (f : PowerSeries R) :
    HasSum (fun j : ℕ => coeff j f • (X:PowerSeries R)^(m*j)) (expand m hm.ne' f) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [map_smul,coeff_X_pow,smul_eq_mul,mul_ite,mul_one,mul_zero,coeff_expand]
  by_cases d : m ∣ n
  · obtain ⟨k,rfl⟩ := d
    have eq : (fun i : ℕ => if k=i then coeff i f else 0) = (fun i => if i=k then coeff k f else 0) := by
      funext i
      by_cases hi : i = k
      · simp [hi]
      · simp [hi,Ne.symm hi]
    simpa [hm.ne',Nat.mul_div_cancel_left _ hm,eq] using
      (hasSum_ite_eq k (coeff k f) (SummationFilter.unconditional ℕ))
  · have hn (j : ℕ) : n ≠ m*j := fun e => d ⟨j,e⟩
    simp [d,hn]

private theorem hasProd_E (a : ℕ → R) : HasProd (factor a) (E a) := by
  have h := Nat.Partition.hasProd_genFun (weight a)
  have eq (i : ℕ) : factor a i = 1 + ∑' j : ℕ, weight a (i+1) (j+1) • (X:PowerSeries R)^((i+1)*(j+1)) := by
    have hs := hasSum_expanded (i+1) (by omega) (rescale (a (i+1)) (exp R))
    rw [factor,← hs.tsum_eq,hs.summable.tsum_eq_zero_add]
    simp [coeff_rescale,weight]
  rw [show factor a = _ from funext eq]
  exact h

theorem E_add (a b : ℕ → R) : E (a+b) = E a * E b := by
  apply (hasProd_E (a+b)).unique
  have h := (hasProd_E a).mul (hasProd_E b)
  convert h using 1
  funext i
  simp only [factor,Pi.add_apply,← map_mul,exp_mul_exp_eq_exp_add]

lemma E_constant (a : ℕ → R) : constantCoeff (E a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [E,Nat.Partition.coeff_genFun,Finsupp.prod]

private theorem deriv_rescale_exp (v : R) :
    derivative R (rescale v (exp R)) = C v * rescale v (exp R) := by
  ext n
  have e := congrArg (coeff n) (derivative_exp R)
  rw [coeff_derivative] at e
  simp only [coeff_derivative,coeff_C_mul,coeff_rescale,pow_succ]
  linear_combination v^(n+1)*e

private theorem deriv_factor (a : ℕ → R) (i : ℕ) :
    derivative R (factor a i) = factor a i * monomial i (((i+1:ℕ):R)*a (i+1)) := by
  let m := i+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  rw [factor,expand_apply,derivative_subst (HasSubst.X_pow hm),deriv_rescale_exp,
    subst_mul (HasSubst.X_pow hm),subst_C,derivative_pow,derivative_X]
  have mono (z : R) : monomial i z = C z * (X:PowerSeries R)^i := by
    ext j
    rw [coeff_monomial,coeff_C_mul_X_pow]
  simp only [m,Nat.add_sub_cancel,mono,map_mul,map_natCast]
  change C (a (i+1)) * _ * _ = _
  ring

private theorem deriv_partial (a : ℕ → R) (s : Finset ℕ) :
    derivative R (∏ i ∈ s, factor a i) =
      (∏ i ∈ s, factor a i)*(∑ i ∈ s, monomial i (((i+1:ℕ):R)*a (i+1))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,(derivative R).leibniz,ih,deriv_factor]
    simp only [smul_eq_mul]
    ring

theorem E_derivative (a : ℕ → R) : derivative R (E a) =
    E a * mk (fun i => ((i+1:ℕ):R)*a (i+1)) := by
  let F := fun s : Finset ℕ => ∏ i ∈ s, factor a i
  let L : PowerSeries R := mk (fun i => ((i+1:ℕ):R)*a (i+1))
  have ht : Tendsto F atTop (𝓝 (E a)) := hasProd_E a
  have D : Tendsto (fun s => derivative R (F s)) atTop (𝓝 (derivative R (E a))) := by
    rw [WithPiTopology.tendsto_iff_coeff_tendsto] at ht ⊢
    intro j
    simp only [coeff_derivative]
    exact (ht (j+1)).mul_const _
  have hs := PowerSeries.hasSum_of_monomials_self L
  simp only [L,coeff_mk] at hs
  apply tendsto_nhds_unique D
  simpa only [F,deriv_partial] using ht.mul hs

end HuchtCycle

end HuchtFileCycleSeries

section HuchtFileCycleEvaluation

open PowerSeries Finset HuchtCycle

namespace HuchtCycle
variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma mul_nat_cancel (k : ℕ) (hk : k ≠ 0) {x y : R} (eq : x*(k:R)=y*(k:R)) : x=y := by
  have h : (k:R)*algebraMap ℚ R (k:ℚ)⁻¹=1 := by
    rw [← map_natCast (algebraMap ℚ R) k,←map_mul,mul_inv_cancel₀ (by exact_mod_cast hk),map_one]
  calc
    x = (x*(k:R))*algebraMap ℚ R (k:ℚ)⁻¹ := by rw [mul_assoc,h,mul_one]
    _ = (y*(k:R))*algebraMap ℚ R (k:ℚ)⁻¹ := by rw [eq]
    _ = y := by rw [mul_assoc,h,mul_one]

theorem ode_unique {F G L : PowerSeries R} (hf : derivative R F = F*L)
    (hg : derivative R G = G*L) (h0 : constantCoeff F=constantCoeff G) : F=G := by
  apply PowerSeries.ext
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa using h0
    | succ j =>
      apply mul_nat_cancel (j+1) (by omega)
      have h1 := congrArg (coeff j) hf
      have h2 := congrArg (coeff j) hg
      rw [coeff_derivative,coeff_mul] at h1 h2
      rw [Nat.cast_add_one,h1,h2]
      apply sum_congr rfl
      rintro ⟨i,k⟩ hik
      rw [ih i (by have h : i+k=j := Finset.HasAntidiagonal.mem_antidiagonal.mp hik; omega)]

omit [Algebra ℚ R] in
private lemma deriv_rescale (c : R) (F : PowerSeries R) :
    derivative R (rescale c F)=C c*rescale c (derivative R F) := by
  ext k
  simp [coeff_derivative,coeff_rescale,coeff_C_mul,pow_succ]
  ring

theorem E_scale (c : R) (a : ℕ → R) :
    E (fun k => c^k*a k)=rescale c (E a) := by
  apply ode_unique (E_derivative _)
  · rw [deriv_rescale,E_derivative,map_mul]
    have h : C c*rescale c (mk (fun i => ((i+1:ℕ):R)*a (i+1))) =
        mk (fun i => ((i+1:ℕ):R)*(c^(i+1)*a (i+1))) := by
      ext i
      simp [coeff_C_mul,coeff_rescale,pow_succ]
      ring
    rw [←h]
    ring
  · rw [E_constant,←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,E_constant]

theorem E_zero : E (fun _ => (0:R)) = 1 := by
  apply ode_unique (E_derivative _)
  · have z : (mk (fun i : ℕ => ((i+1:ℕ):R)*0) : PowerSeries R) = 0 := by ext i; simp
    rw [z]; simp
  · simp [E_constant]

noncomputable def negRecip (k : ℕ) : R := algebraMap ℚ R (-(k:ℚ)⁻¹)

theorem E_negRecip : E (negRecip (R:=R)) = 1-X := by
  apply ode_unique (E_derivative _)
  · have one (i : ℕ) : ((i+1:ℕ):R)*negRecip (i+1) = -1 := by
      have e : ((i+1:ℕ):ℚ) * (-((i+1:ℕ):ℚ)⁻¹) = -1 := by
        rw [mul_neg,mul_inv_cancel₀ (by positivity)]
      simpa only [negRecip,map_mul,map_natCast,map_neg,map_one] using congrArg (algebraMap ℚ R) e
    have neg : (PowerSeries.mk (fun i => ((i+1:ℕ):R)*negRecip (i+1)) : PowerSeries R) = -(PowerSeries.mk 1) := by
      ext i
      simpa only [coeff_mk,map_neg,Pi.one_apply] using one i
    rw [neg,mul_neg,mul_comm (1-X),mk_one_mul_one_sub_eq_one]
    simp
  · simp [E_constant]

theorem E_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → R) :
    E (fun k => ∑ i ∈ s, a i k) = ∏ i ∈ s, E (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    rw [show (fun k => a i k+∑ j ∈ s, a j k)=a i+(fun k => ∑ j ∈ s, a j k) by rfl,E_add,ih]

/-- Cycle-index expansion of a finite product of linear factors over any
rational algebra. Positive and negative powers are obtained through E_add. -/
theorem linear_product {ι : Type*} (s : Finset ι) (c : ι → R) :
    E (fun k => (∑ i ∈ s, (c i)^k)*negRecip k) =
      ∏ i ∈ s, (1-C (c i)*X) := by
  simp_rw [Finset.sum_mul]
  rw [E_finset_sum]
  apply prod_congr rfl
  intro i _
  rw [E_scale,E_negRecip,map_sub,map_one,rescale_X]

theorem reciprocal_product {ι : Type*} (s : Finset ι) (c : ι → R) :
    E (fun k => -((∑ i ∈ s, (c i)^k)*negRecip k)) *
      (∏ i ∈ s, (1-C (c i)*X)) = 1 := by
  rw [←linear_product,←E_add]
  convert E_zero (R:=R) using 2
  funext k
  simp

end HuchtCycle

end HuchtFileCycleEvaluation

section HuchtFileHuchtKernel

namespace HuchtKernel

/-- Central binomial coefficients divided by powers of four. -/
def w : ℕ → ℚ
  | 0 => 1
  | n+1 => w n * (2*(n:ℚ)+1)/(2*((n:ℚ)+1))

/-- Coefficients of the square root of 1-x. -/
def a : ℕ → ℚ
  | 0 => 1
  | n+1 => -w n/(2*((n:ℚ)+1))

private def gap (i j : ℕ) : ℚ := 2*(i:ℚ)-2*(j:ℚ)-1
private theorem gap_ne (i j : ℕ) : gap i j ≠ 0 := by
  intro h
  unfold gap at h
  have e : 2*(i:ℚ) = 2*j+1 := by linarith
  have e' : 2*i = 2*j+1 := by exact_mod_cast e
  omega

/-- The even/odd coefficients of the antisymmetric kernel, with the uniform negative sign. -/
def c (i j : ℕ) : ℚ :=
  -((4*(i:ℚ)+1)*(2*(j:ℚ)+1)*w i*w j)/(2*gap i j*((i:ℚ)+j+1))

abbrev Bi := ℕ → ℕ → ℚ

/-- Multiplication by the first or second formal variable on coefficient arrays. -/
def sx (f : Bi) : Bi
  | 0, _ => 0
  | i+1,j => f i j

def sy (f : Bi) : Bi
  | _,0 => 0
  | i,j+1 => f i j

def prev (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => f i

def oneTerm (i j : ℕ) : ℚ := if i=0 ∧ j=0 then 1 else 0

/-- Coefficientwise defining identity (x-y)(1-xy)C = (1+x)A(x)A(y)-(1-xy). -/
theorem kernel_certificate :
    sx (c - sx (sy c)) - sy (c - sx (sy c)) =
      fun i j => (a i + prev a i)*a j - oneTerm i j + sx (sy oneTerm) i j := by
  funext i j
  rcases i with _|(_|i) <;> rcases j with _|(_|j)
  all_goals simp only [Pi.sub_apply,sx,sy,prev,oneTerm,Nat.succ_ne_zero,and_false,false_and,
    if_false,true_and,if_true, true_and, a,c,w]
  all_goals try norm_num
  all_goals field_simp (disch := first | exact gap_ne _ _ | positivity | norm_num [gap])
  all_goals (try simp only [gap,Nat.cast_succ]); ring

private theorem cross_injective {f g : Bi} (h : sx f - sy f = sx g - sy g) : f = g := by
  funext i j
  induction j generalizing i with
  | zero =>
    have eq := congrFun (congrFun h (i+1)) 0
    simpa [sx,sy] using eq
  | succ j ih =>
    have eq := congrFun (congrFun h (i+1)) (j+1)
    simp only [Pi.sub_apply,sx,sy] at eq
    linarith [ih (i+1)]

private theorem diag_injective {f g : Bi} (h : f-sx (sy f) = g-sx (sy g)) : f=g := by
  funext i j
  induction i generalizing j with
  | zero =>
    have e := congrFun (congrFun h 0) j
    simpa [sx] using e
  | succ i ih =>
    cases j with
    | zero =>
      have e := congrFun (congrFun h (i+1)) 0
      simpa [sx,sy] using e
    | succ j =>
      have e := congrFun (congrFun h (i+1)) (j+1)
      simp only [Pi.sub_apply,sx,sy] at e
      linarith [ih j]

/-- Uniqueness of the regular two-variable series at the apparent diagonal pole. -/
theorem coefficients_of_kernel {f : Bi}
    (h : sx (f - sx (sy f)) - sy (f - sx (sy f)) =
      fun i j => (a i + prev a i)*a j - oneTerm i j + sx (sy oneTerm) i j) :
    f = c := diag_injective (cross_injective (h.trans kernel_certificate.symm))

theorem w_product (n : ℕ) : w n = ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1)) := by
  induction n with
  | zero => simp [w]
  | succ n ih => rw [w,Finset.prod_range_succ,←ih]; ring

theorem c_hucht (i j : ℕ) : c i j =
    -(w i*((i:ℚ)+1/4) * ((2*(j:ℚ)+1)*w j) /
      (((i:ℚ)+1/4)^2-((j:ℚ)+3/4)^2)) := by
  have h : ((i:ℚ)+1/4)^2-((j:ℚ)+3/4)^2 = gap i j*((i:ℚ)+j+1)/2 := by unfold gap; ring
  rw [h]
  unfold c
  field_simp (disch := first | exact gap_ne _ _ | positivity)
  ring

end HuchtKernel

end HuchtFileHuchtKernel

section HuchtFileKernelPowerSeries

open PowerSeries
namespace HuchtKernel

abbrev FPS := PowerSeries ℚ
abbrev FPS2 := PowerSeries FPS
noncomputable def A : FPS := mk a
noncomputable def Y : FPS2 := C (X : FPS)
noncomputable def AX : FPS2 := map (C : ℚ →+* FPS) A
noncomputable def AY : FPS2 := C A
noncomputable def coeff2 (F : FPS2) : Bi := fun i j => coeff j (coeff i F)

private theorem coeff_succ_X_mul {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff (n+1) (X * F) = coeff n F := by
  simp

private theorem coeff2_X (F : FPS2) : coeff2 (X*F) = sx (coeff2 F) := by
  funext i j
  cases i with
  | zero => simp [coeff2,sx]
  | succ i => simp [coeff2,sx]

private theorem coeff2_Y (F : FPS2) : coeff2 (Y*F) = sy (coeff2 F) := by
  funext i j
  cases j with
  | zero => simp [coeff2,Y,sy,coeff_C_mul]
  | succ j => simp [coeff2,Y,sy,coeff_C_mul]

private theorem coeff2_sub (F G : FPS2) : coeff2 (F-G) = coeff2 F - coeff2 G := by
  funext i j; simp [coeff2]
private theorem coeff2_add (F G : FPS2) : coeff2 (F+G) = coeff2 F + coeff2 G := by
  funext i j; simp [coeff2]

private theorem coeff2_one : coeff2 1 = oneTerm := by
  funext i j
  cases i <;> cases j <;> simp [coeff2,oneTerm,coeff_one]

private theorem coeff2_tensor : coeff2 (AX*AY) = fun i j => a i * a j := by
  funext i j
  simp [coeff2,AX,AY,A,mul_comm,coeff_map,coeff_C_mul,coeff_mul_C]

/-- Any regular power series satisfying the diagonal quotient for the even/odd kernel
has exactly Hucht's signed rational entries as its coefficients. -/
theorem coefficients_of_series {F : FPS2}
    (h : (X-Y)*(1-X*Y)*F = (1+X)*AX*AY - (1-X*Y)) :
    coeff2 F = c := by
  apply coefficients_of_kernel
  have eq : X*(F-X*(Y*F)) - Y*(F-X*(Y*F)) =
      (AX*AY + X*(AX*AY)) - 1 + X*(Y*1) := by linear_combination h
  have e := congrArg coeff2 eq
  rw [coeff2_sub,coeff2_X,coeff2_Y,coeff2_sub,coeff2_X,coeff2_Y,coeff2_add,
    coeff2_sub,coeff2_add,coeff2_X,coeff2_X,coeff2_Y,coeff2_one,coeff2_tensor] at e
  rw [e]
  funext i j
  cases i <;> simp [sx,prev,add_mul]

private theorem coeff2_injective : Function.Injective coeff2 := by
  intro F G h
  exact PowerSeries.ext fun i => PowerSeries.ext fun j => congrFun (congrFun h i) j

/-- The constant-term-one square-root branch determines a regular formal quotient,
explicitly constructed from the signed entries. -/
noncomputable def kernel : FPS2 := mk fun i => mk (c i)

theorem kernel_identity : (X-Y)*(1-X*Y)*kernel = (1+X)*AX*AY - (1-X*Y) := by
  suffices e : X*(kernel-X*(Y*kernel)) - Y*(kernel-X*(Y*kernel)) =
      (AX*AY + X*(AX*AY)) - 1 + X*(Y*1) by linear_combination e
  apply coeff2_injective
  rw [coeff2_sub,coeff2_X,coeff2_Y,coeff2_sub,coeff2_X,coeff2_Y,coeff2_add,
    coeff2_sub,coeff2_add,coeff2_X,coeff2_X,coeff2_Y,coeff2_one,coeff2_tensor]
  have ec : coeff2 kernel = c := by funext i j; simp [coeff2,kernel]
  rw [ec,kernel_certificate]
  funext i j
  cases i <;> simp [sx,prev,add_mul]

private lemma deriv_a (n : ℕ) : ((n:ℚ)+1)*a (n+1) = ((n:ℚ)-1/2)*a n := by
  cases n with
  | zero => norm_num [a,w]
  | succ n =>
    simp only [a,w,Nat.cast_succ]
    field_simp; ring

private lemma A_ode : (1-X)*derivative ℚ A = -(C (1/2)*A) := by
  ext n
  rw [sub_mul,one_mul,map_sub,map_neg,coeff_C_mul]
  cases n with
  | zero => norm_num [A,coeff_derivative,a,w]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_derivative,coeff_derivative]
    simp only [A,coeff_mk,Nat.cast_succ]
    have e := deriv_a (n+1)
    have f := deriv_a n
    simp only [Nat.cast_succ] at e
    linarith

theorem A_squared : A^2 = 1-X := by
  let U : FPS := A^2
  have ode : (1-X)*derivative ℚ U = -U := by
    dsimp [U]
    rw [pow_two,(derivative ℚ).leibniz]
    simp only [smul_eq_mul]
    have h : (2:FPS) * C (1/2 : ℚ) = 1 := by
      rw [show (2:FPS) = C (2:ℚ) by exact (map_ofNat (C : ℚ →+* FPS) 2).symm,←map_mul]; norm_num
    linear_combination (2*A)*A_ode - A^2*h
  have cc : coeff 0 U = 1 := by simp [U,pow_two,A,a]
  have recur (n : ℕ) : ((n:ℚ)+1)*coeff (n+1) U = ((n:ℚ)-1)*coeff n U := by
    have e := congrArg (coeff n) ode
    rw [sub_mul,one_mul,map_sub,map_neg] at e
    cases n with
    | zero => simp [coeff_derivative] at e ⊢; linarith
    | succ n =>
      rw [coeff_succ_X_mul,coeff_derivative,coeff_derivative] at e
      simp only [Nat.cast_succ] at e ⊢
      linarith
  have van (n : ℕ) : coeff (n+2) U = 0 := by
    induction n with
    | zero => simpa using recur 1
    | succ n ih =>
      have e := recur (n+2)
      rw [ih,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (by positivity)
  apply PowerSeries.ext
  change ∀ n, coeff n U = coeff n (1-X)
  intro n
  rcases n with _|(_|n)
  · simpa using cc
  · have e := recur 0; simpa [cc] using e
  · simpa [PowerSeries.coeff_X] using van n

/-- Subtracting the kernel at t and at -t isolates the odd-t numerator.
This identity works in formal power series, including on the diagonal. -/
theorem project_even_odd {R : Type*} [CommRing R] (s t aS aT g gm : R)
    (hg : (s-t)*(1-s*t)*g = aS*aT-(1-s*t))
    (hm : (s+t)*(1+s*t)*gm = aS*aT-(1+s*t)) :
    (s^2-t^2)*(1-s^2*t^2)*(g-gm) =
      2*t*((1+s^2)*aS*aT-(1-s^2*t^2)) := by
  linear_combination (s+t)*(1+s*t)*hg - (s-t)*(1-s*t)*hm

@[simp] theorem constantCoeff_A : constantCoeff A = 1 := rfl

end HuchtKernel

end HuchtFileKernelPowerSeries

section HuchtFileGaussianAlphabet

open PowerSeries Finset HuchtCycle

namespace HuchtGaussian

/-- The product over ordered pairs splits into its diagonal and two copies
of the increasing index pairs. -/
lemma pair_product {ι M : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι] [CommMonoid M]
    (f : ι → ι → M) (symm : ∀ i j, f i j=f j i) :
    (∏ i, ∏ j, f i j) = (∏ i, f i i)*(∏ i, ∏ j ∈ Ioi i, f i j)^2 := by
  classical
  let v (i j : ι) := if i<j then f i j else 1
  have fac (i j : ι) : f i j = (if j=i then f i i else 1)*(v i j*v j i) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [v,lt,lt.asymm,lt.ne']
    · simp [eq,v]
    · simp [v,gt,gt.asymm,gt.ne,symm i j]
  have up (i : ι) : (∏ j, v i j) = ∏ j ∈ Ioi i, f i j := by
    have z : univ.filter (i<·) = Ioi i := by ext; simp
    rw [←z,Finset.prod_filter]
  calc
    _ = ∏ i, ∏ j, (if j=i then f i i else 1)*(v i j*v j i) := by
      apply prod_congr rfl; intro i _
      apply prod_congr rfl; intro j _; exact fac i j
    _ = (∏ i, f i i)*((∏ i, ∏ j, v i j)*(∏ i, ∏ j, v j i)) := by
      simp only [prod_mul_distrib]
      simp
    _ = _ := by
      rw [show (∏ i, ∏ j, v j i) = ∏ i, ∏ j, v i j from Finset.prod_comm]
      simp_rw [up]
      rw [pow_two]

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]

noncomputable def power (x : ι → R) (m : ℕ) := ∑ i, (x i)^m
noncomputable def gaussianParameter (x : ι → R) (m : ℕ) :=
  (power x m)^2 * negRecip m * algebraMap ℚ R (1/2)

noncomputable def root (c : R) : PowerSeries R :=
  rescale (c^2) (map (algebraMap ℚ R) HuchtKernel.A)

lemma root_sq (c : R) : (root c)^2 = 1 - C (c^2)*X := by
  unfold root
  rw [←map_pow,←map_pow,HuchtKernel.A_squared]
  simp [rescale_X]

lemma root_const (c : R) : constantCoeff (root c)=1 := by
  unfold root
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_map,coeff_zero_eq_constantCoeff_apply]
  simp

noncomputable def alphabet (x : ι → R) : PowerSeries R :=
  (∏ i, root (x i)) * ∏ i, ∏ j ∈ Ioi i, (1-C (x i*x j)*X)

/-- The Gaussian power-sum exponential and the finite alphabet product have
the same square over every rational commutative algebra. -/
theorem square_alphabet (x : ι → R) :
    (E (gaussianParameter x))^2 = (alphabet x)^2 := by
  classical
  let c (z : ι×ι) := x z.1*x z.2
  have twice : gaussianParameter x+gaussianParameter x =
      fun m => (∑ z : ι×ι, (c z)^m)*negRecip m := by
    funext m
    have sumc : (∑ z : ι×ι, (c z)^m) = (power x m)^2 := by
      simp [c,power,Fintype.sum_prod_type,mul_pow,pow_two,mul_sum,mul_comm]
    rw [sumc]
    change _*_*algebraMap ℚ R (1/2)+_*_*algebraMap ℚ R (1/2) = _
    have e : algebraMap ℚ R (1/2)+algebraMap ℚ R (1/2) = 1 := by rw [←map_add]; norm_num
    linear_combination (power x m)^2*negRecip m*e
  rw [pow_two,←E_add,twice,linear_product,Fintype.prod_prod_type]
  dsimp [c]
  rw [pair_product _ (fun i j => by rw [mul_comm (x i) (x j)])]
  unfold alphabet
  rw [mul_pow]
  congr 1
  rw [←Finset.prod_pow]
  apply prod_congr rfl
  intro i _
  simpa only [pow_two] using (root_sq (x i)).symm

/-- The positive-constant branch of the formal Gaussian identity. -/
theorem alphabet_eq [IsDomain R] [CharZero R] (x : ι → R) : E (gaussianParameter x) = alphabet x := by
  have cc : constantCoeff (alphabet x)=1 := by simp [alphabet,root_const]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (square_alphabet x) with h|h
  · exact h
  · have e := congrArg (constantCoeff : PowerSeries R →+* R) h
    rw [E_constant,map_neg,cc] at e
    have h₂ : (2:R) = 0 := by linear_combination e
    exact (two_ne_zero h₂).elim

end HuchtGaussian

end HuchtFileGaussianAlphabet

section HuchtFileOriginalKernel

open PowerSeries
namespace HuchtKernel

private noncomputable def dbl {R : Type*} [CommRing R] : PowerSeries R →+* PowerSeries R :=
  (expand (R := R) 2 (by decide)).toRingHom

private lemma dbl_X {R : Type*} [CommRing R] : dbl (X : PowerSeries R) = X^2 := expand_X ..
private lemma dbl_C {R : Type*} [CommRing R] (r : R) : dbl (C r) = C r := expand_C ..
private lemma coeff_dbl {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff (2*n) (dbl F) = coeff n F := coeff_expand_mul ..
private lemma coeff_dbl_odd {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) (hn : ¬2∣n) :
    coeff n (dbl F) = 0 := coeff_expand_of_not_dvd 2 (by decide) F hn

/-- Substitution (s,t) ↦ (s²,t²) on the iterated formal series ring. -/
noncomputable def both : FPS2 →+* FPS2 :=
  (dbl (R := FPS)).comp (map (dbl (R := ℚ)))

private theorem both_X : both X = X^2 := by simp [both,dbl_X]
private theorem both_Y : both Y = Y^2 := by simp [both,Y,dbl_X,dbl_C]

private theorem flip_both (F : FPS2) : rescale (-1:FPS) (both F) = both F := by
  ext1 m
  rw [coeff_rescale]
  by_cases hm : 2 ∣ m
  · obtain ⟨k,rfl⟩ := hm
    simp [pow_mul]
  · have z : coeff m (both F) = 0 := coeff_dbl_odd _ _ hm
    simp [z]

private theorem flip_Y : rescale (-1:FPS) Y = Y := by
  ext1 n
  cases n <;> simp [Y]

private theorem lifted_coeff (F : FPS2) (i j : ℕ) :
    coeff2 (Y*both F) (2*i) (2*j+1) = coeff2 F i j := by
  simp [coeff2,Y,both,coeff_C_mul,coeff_dbl,coeff_map]

private theorem regular : ((X:FPS2)^2-Y^2)*(1-X^2*Y^2) ≠ 0 := by
  apply mul_ne_zero
  · intro e
    have h := congrArg (constantCoeff : FPS2 →+* FPS) e
    simp [Y] at h
  · intro e
    have h := congrArg (constantCoeff : FPS2 →+* FPS) e
    simp [Y] at h

/-- Exact all-index extraction from the original antisymmetric kernel:
(s-t)(1-st)G=√(1-s²)√(1-t²)−(1-st). -/
theorem original_even_odd {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ) :
    coeff2 G (2*i) (2*j+1) = c i j := by
  let σ := rescale (-1:FPS)
  have hm : (X+Y)*(1+X*Y)*(-σ G) = both AX * both AY - (1+X*Y) := by
    have h := congrArg σ hg
    simp only [map_mul,map_sub,map_one,flip_both,σ,rescale_neg_one_X,flip_Y] at h
    dsimp [σ]
    linear_combination h
  have e := project_even_odd X Y (both AX) (both AY) G (-σ G) hg hm
  have eb := congrArg both kernel_identity
  simp only [map_mul,map_sub,map_add,map_one,both_X,both_Y] at eb
  have lifted : G+σ G = 2*(Y*both kernel) := by
    apply mul_left_cancel₀ regular
    linear_combination e - 2*Y*eb
  rw [two_mul] at lifted
  have atcoef := congrArg (fun F : FPS2 => coeff2 F (2*i) (2*j+1)) lifted
  have addc (F H : FPS2) : coeff2 (F+H) (2*i) (2*j+1) =
      coeff2 F (2*i) (2*j+1) + coeff2 H (2*i) (2*j+1) := by simp [coeff2]
  have flipc : coeff2 (σ G) (2*i) (2*j+1) = coeff2 G (2*i) (2*j+1) := by
    simp [coeff2,σ,pow_mul]
  rw [addc,addc,flipc,lifted_coeff] at atcoef
  have k : coeff2 kernel i j = c i j := by simp [coeff2,kernel]
  linarith

theorem original_hucht_entries {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ) :
    coeff2 G (2*i) (2*j+1) =
      -(w i*((i:ℚ)+1/4) * ((2*(j:ℚ)+1)*w j) / (((i:ℚ)+1/4)^2-((j:ℚ)+3/4)^2)) :=
  (original_even_odd hg i j).trans (c_hucht i j)

theorem both_AX_squared : (both AX)^2 = 1-X^2 := by
  have e : AX^2 = 1-X := by
    simpa [AX] using congrArg (map (C : ℚ →+* FPS)) A_squared
  simpa [both_X] using congrArg both e

theorem both_AY_squared : (both AY)^2 = 1-Y^2 := by
  have e : AY^2 = 1-Y := by simpa [AY,Y] using congrArg (C : FPS →+* FPS2) A_squared
  simpa [both_Y] using congrArg both e

/-- The removable formal quotient exists, including at the origin and the diagonal. -/
theorem original_exists : ∃ G : FPS2, (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y) := by
  let U : FPS2 := both AX * both AY
  let V : FPS2 := 1-X*Y
  have U2 : U^2 = (1-X^2)*(1-Y^2) := by simp [U,mul_pow,both_AX_squared,both_AY_squared]
  have norm : (U-V)*(U+V) = -(X-Y)^2 := by dsimp [V]; linear_combination U2
  have fold0 (F : FPS2) : constantCoeff (constantCoeff (both F)) = constantCoeff (constantCoeff F) := by
    simp only [← coeff_zero_eq_constantCoeff]
    change coeff (2*0) (coeff (2*0) (dbl ((map dbl) F))) = coeff 0 (coeff 0 F)
    rw [coeff_dbl,coeff_map,coeff_dbl]
  have AX0 : constantCoeff (constantCoeff AX) = 1 := by
    simp only [← coeff_zero_eq_constantCoeff]
    change coeff 0 (coeff 0 ((map C) A)) = 1
    rw [coeff_map]; simp [A,a]
  have AY0 : constantCoeff (constantCoeff AY) = 1 := by simp [AY]
  have uv : IsUnit (V*(U+V)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    norm_num [U,V,fold0,AX0,AY0]
  obtain ⟨z, hz⟩ := uv
  refine ⟨-(X-Y)*(↑(z⁻¹) : FPS2),?_⟩
  change (X-Y)*V*(-(X-Y)*(↑(z⁻¹) : FPS2))=U-V
  calc
    _ = (U-V)*((z : FPS2)*(↑(z⁻¹) : FPS2)) := by rw [hz]; linear_combination -(V*(↑(z⁻¹) : FPS2))*norm
    _ = _ := by simp

end HuchtKernel

end HuchtFileOriginalKernel

section HuchtFileKernelSymmetry

open PowerSeries
namespace HuchtKernel

private theorem eq2 {F G : FPS2} (h : ∀ i j, coeff2 F i j = coeff2 G i j) : F=G :=
  PowerSeries.ext fun i => PowerSeries.ext fun j => h i j

private theorem coeff2_mul (F G : FPS2) (i j : ℕ) :
    coeff2 (F*G) i j =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j,
        coeff2 F p.1 q.1 * coeff2 G p.2 q.2 := by
  simp only [coeff2,coeff_mul,map_sum]

private noncomputable def trF (F : FPS2) : FPS2 := mk fun i => mk fun j => coeff2 F j i
private theorem co_tr (F : FPS2) (i j : ℕ) : coeff2 (trF F) i j = coeff2 F j i := by
  simp [trF,coeff2]

noncomputable def swap : FPS2 →+* FPS2 where
  toFun := trF
  map_zero' := eq2 fun i j => by simp [coeff2,trF]
  map_one' := eq2 fun i j => by cases i <;> cases j <;> simp [trF,coeff2,coeff_one]
  map_add' F G := eq2 fun i j => by simp [trF,coeff2]
  map_mul' F G := eq2 fun i j => by simp only [co_tr,coeff2_mul]; rw [Finset.sum_comm]

private theorem swapped (F : FPS2) (i j : ℕ) : coeff2 (swap F) i j = coeff2 F j i := co_tr ..
private theorem swap_X : swap X = Y := by
  apply eq2; intro i j; rw [swapped]
  cases i <;> cases j <;> simp [coeff2,Y,coeff_C,coeff_X]
  split_ifs <;> simp_all
private theorem swap_Y : swap Y = X := by
  apply eq2; intro i j
  rw [swapped,←swap_X,swapped]

private theorem both_coeff (F : FPS2) (i j : ℕ) :
    coeff2 (both F) i j = if 2∣i ∧ 2∣j then coeff2 F (i/2) (j/2) else 0 := by
  simp only [coeff2,both,RingHom.comp_apply]
  change coeff j (coeff i ((expand 2 (by decide)) ((map (expand (R:=ℚ) 2 (by decide)).toRingHom) F))) = _
  rw [coeff_expand]
  split_ifs with a b
  all_goals simp_all [coeff_map,coeff_expand]

private theorem swap_both (F : FPS2) : swap (both F) = both (swap F) := by
  apply eq2; intro i j
  rw [swapped,both_coeff,both_coeff,swapped]
  simp [and_comm]

private theorem swap_AX : swap AX = AY := by
  apply eq2; intro i j; rw [swapped]
  cases i <;> cases j <;> simp [coeff2,AX,AY,coeff_map,coeff_C]

private theorem swap_AY : swap AY = AX := by
  apply eq2; intro i j; rw [swapped,←swap_AX,swapped]

theorem original_skew {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) :
    swap G = -G := by
  have hs := congrArg swap hg
  simp only [map_mul,map_sub,map_one,swap_X,swap_Y,swap_both,swap_AX,swap_AY] at hs
  have non : (X-Y)*(1-X*Y) ≠ (0:FPS2) := by
    apply mul_ne_zero <;> intro h
    all_goals have e := congrArg (constantCoeff : FPS2 →+* FPS) h
    all_goals simp [Y] at e
  apply mul_left_cancel₀ non
  linear_combination hg - hs

theorem original_odd_even {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ) :
    coeff2 G (2*j+1) (2*i) = -c i j := by
  rw [←swapped,original_skew hg]
  simp [coeff2, ← original_even_odd hg i j]

private noncomputable def parity : FPS2 →+* FPS2 :=
  (rescale (-1:FPS)).comp (map (rescale (-1:ℚ)))

private theorem parity_coeff (F : FPS2) (i j : ℕ) :
    coeff2 (parity F) i j = (-1 : ℚ)^(i+j)*coeff2 F i j := by
  have scalar : (-1:FPS)^i = C ((-1:ℚ)^i) := by simp
  change coeff j (coeff i ((rescale (-1 : FPS)) ((map (rescale (-1 : ℚ))) F))) = _
  rw [coeff_rescale,scalar,coeff_C_mul,coeff_map,coeff_rescale,pow_add]
  unfold coeff2
  ring

private theorem parity_both (F : FPS2) : parity (both F) = both F := by
  apply eq2; intro i j
  rw [parity_coeff,both_coeff]
  split_ifs with h
  · obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := h
    simp [pow_add,pow_mul]
  · simp

private theorem parity_X : parity X = -X := by simp [parity]
private theorem parity_Y : parity Y = -Y := by
  unfold parity Y
  rw [RingHom.comp_apply, map_C, rescale_neg_one_X, map_neg, map_neg]
  congr 1
  ext1 n
  cases n <;> simp

theorem original_same_parity {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ)
    (even : Even (i+j)) : coeff2 G i j = 0 := by
  have hs := congrArg parity hg
  simp only [map_mul,map_sub,map_one,parity_X,parity_Y,parity_both] at hs
  have non : (X-Y)*(1-X*Y) ≠ (0:FPS2) := by
    apply mul_ne_zero <;> intro h
    all_goals have e := congrArg (constantCoeff : FPS2 →+* FPS) h
    all_goals simp [Y] at e
  have neg : parity G = -G := by
    apply mul_left_cancel₀ non
    linear_combination hg - hs
  have e := congrArg (fun F => coeff2 F i j) neg
  rw [parity_coeff,even.neg_one_pow,one_mul] at e
  have : coeff2 (-G) i j = -coeff2 G i j := by simp [coeff2]
  linarith

end HuchtKernel

end HuchtFileKernelSymmetry

section HuchtFilePivotKernel

open PowerSeries HuchtKernel Finset

namespace HuchtPivot
variable {R : Type*} [CommRing R]

def geom (n : ℕ) (t s : R) := ∑ i ∈ range n, t^i*s^(n-1-i)

private lemma geom_mul (n : ℕ) (s t : R) : (s-t)*geom n t s = s^n-t^n := by
  have h := (Commute.all t s).mul_geom_sum₂ n
  dsimp [geom]
  linear_combination -h

/-- The numerator of the normalized finite pivot generating function has an
exact remainder divisible by the Nth power of the marking variable. -/
theorem pivot_identity (n : ℕ) (s t U K : R)
    (hk : (s-t)*(1-s*t)*K=U-(1-s*t)) :
    (s-t)*(1-s*t)*(U*geom n (t*(1+s^2)) (s*(1+t^2)) -
       (1+t^2)^n*(geom n t s + s^n*K)) =
      t^n*((1+t^2)^n*(1-s*t) - U*(1+s^2)^n) := by
  have fac : s*(1+t^2) - t*(1+s^2) = (s-t)*(1-s*t) := by ring
  have e := geom_mul n (s*(1+t^2)) (t*(1+s^2))
  rw [fac,mul_pow,mul_pow] at e
  linear_combination U*e - (1+t^2)^n*(1-s*t)*(geom_mul n s t) - (1+t^2)^n*s^n*hk

noncomputable abbrev liftT : FPS →+* FPS2 := map (C : ℚ →+* FPS)

private lemma liftT_X : liftT X = (X : FPS2) := by simp [liftT]

private lemma coeff_geom (n b : ℕ) (hb : b < n) :
    coeff b (geom n (X:FPS2) Y) = (X:FPS)^(n-1-b) := by
  simp only [geom,map_sum]
  rw [Finset.sum_eq_single b]
  · rw [mul_comm,show Y^(n-1-b) = C ((X:FPS)^(n-1-b)) by simp [Y],coeff_C_mul_X_pow]
    simp
  · intro i hi ne
    rw [mul_comm,show Y^(n-1-i) = C ((X:FPS)^(n-1-i)) by simp [Y],coeff_C_mul_X_pow]
    simp [Ne.symm ne]
  · simp [hb]

/-- The normalized pivot column has exactly one low monomial and its remaining
coefficients are the original kernel. It belongs to the span of N explicit
finite alternant columns, with scalar coefficients extracted from the t factor. -/
theorem column_expansion (n b : ℕ) (hb : b < n) (S u : FPS)
    (hu : (1+X^2)*u = 1) (K : FPS2)
    (hk : (Y-X)*(1-Y*X)*K = C S*liftT S-(1-Y*X)) :
    (X:FPS)^(n-1-b) + X^n*coeff b K =
      ∑ i ∈ range n,
        (S*X^(n-1-i)*(1+X^2)^i)*
          C (coeff b (S*X^i*(1+X^2)^(n-1-i)*u^n)) := by
  let Q : FPS2 := geom n X Y + Y^n*K
  let B : FPS2 := (C S*liftT S)*geom n (X*(1+Y^2)) (Y*(1+X^2))
  let U := liftT u
  have hu' : (1+(X:FPS2)^2)*U=1 := by
    simpa [U,liftT_X] using congrArg liftT hu
  have div : (X:FPS2)^n ∣ B-(1+X^2)^n*Q := by
    apply X_prime.pow_dvd_of_dvd_mul_left n (a:=(Y-X)*(1-Y*X))
    · rw [X_dvd_iff]
      simp [Y]
    · exact ⟨_,pivot_identity n Y X (C S*liftT S) K hk⟩
  have div' : (X:FPS2)^n ∣ B*U^n - Q := by
    have e : (1+(X:FPS2)^2)^n*U^n=1 := by rw [←mul_pow,hu',one_pow]
    convert dvd_mul_of_dvd_left div (U^n) using 1
    linear_combination Q*e
  have val := X_pow_dvd_iff.mp div' b hb
  rw [map_sub,sub_eq_zero] at val
  have lhs : coeff b Q = (X:FPS)^(n-1-b) + X^n*coeff b K := by
    simp only [Q,map_add,coeff_geom n b hb]
    rw [show Y^n = C ((X:FPS)^n) by simp [Y],coeff_C_mul]
  rw [← lhs,← val]
  dsimp [B,geom]
  rw [Finset.mul_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e : C S*liftT S*((X*(1+Y^2))^i*(Y*(1+X^2))^(n-1-i))*U^n =
      C (S*X^(n-1-i)*(1+X^2)^i) * liftT (S*X^i*(1+X^2)^(n-1-i)*u^n) := by
    dsimp only [U,Y]
    simp only [map_mul,map_pow,map_add,map_one,liftT_X,mul_pow]
    ring
  rw [e,coeff_C_mul,coeff_map]

end HuchtPivot

end HuchtFilePivotKernel

section HuchtFileFinitePivots

open PowerSeries HuchtKernel Finset Matrix

namespace HuchtPivot

noncomputable def S : FPS := expand 2 (by decide) A

private lemma liftRootS : both AX = liftT S := by
  change expand 2 (by decide) (map (expand 2 (by decide) : FPS →ₐ[ℚ] FPS).toRingHom (map C A)) =
    map (C : ℚ →+* FPS) (expand 2 (by decide) A)
  rw [map_expand]
  congr 1
  apply PowerSeries.ext
  intro i
  simp [coeff_map,expand_C]

private lemma innerRootS : both AY = C S := by
  change expand 2 (by decide) (map (expand 2 (by decide) : FPS →ₐ[ℚ] FPS).toRingHom (C A)) = C S
  rw [map_C,expand_C]
  rfl

private lemma S0 : constantCoeff S = 1 := by simp [S]

private lemma inv_exists : ∃ u : FPS, (1+X^2)*u=1 := by
  have hu : IsUnit (1+(X:FPS)^2) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨u,hu⟩ := hu
  exact ⟨↑(u⁻¹),by rw [←hu]; simp⟩

noncomputable def base (n j : ℕ) : FPS := S*X^(n-1-j)*(1+X^2)^j

noncomputable def pivot (n b : ℕ) (K : FPS2) : FPS := X^(n-1-b)+X^n*coeff b K

/-- Below the cutoff the normalized columns are the reversed identity; above
it they are exactly the bivariate kernel coefficients. -/
theorem pivot_low (n b k : ℕ) (hk : k < n) (K : FPS2) :
    coeff k (pivot n b K) = if k=n-1-b then 1 else 0 := by
  simp [pivot,coeff_X_pow,coeff_X_pow_mul',hk.not_ge]

theorem pivot_high (n b a : ℕ) (hb : b < n) (K : FPS2) :
    coeff (a+n) (pivot n b K) = coeff2 K b a := by
  simp [pivot,coeff_X_pow,coeff2,show a+n ≠ n-1-b by omega]

noncomputable def transform (n : ℕ) (u : FPS) : Matrix (Fin n) (Fin n) ℚ :=
  fun i b => coeff b.val (S*X^i.val*(1+X^2)^(n-1-i.val)*u^n)

private theorem transform_det (n : ℕ) (u : FPS) (hu : (1+X^2)*u=1) :
    (transform n u).det=1 := by
  have hzero : constantCoeff u = 1 := by
    simpa using congrArg (constantCoeff : FPS →+* ℚ) hu
  have e (i : Fin n) :
      S*X^i.val*(1+X^2)^(n-1-i.val)*u^n = X^i.val*(S*(1+X^2)^(n-1-i.val)*u^n) := by ring
  have tri : (transform n u).IsUpperTriangular := by
    intro i j h
    change coeff j.val _ = 0
    rw [e,coeff_X_pow_mul',if_neg (by exact Nat.not_le_of_lt h)]
  rw [Matrix.det_of_isUpperTriangular tri]
  apply Finset.prod_eq_one
  intro i hi
  simp [transform,e,coeff_X_pow_mul',coeff_zero_eq_constantCoeff,S0,hzero]

/-- Every maximal minor of the finite coefficient matrix is exactly the
corresponding minor of its explicit normalized pivot basis. -/
theorem maximal_minor (n : ℕ) (rows : Fin n → ℕ) (G : FPS2)
    (hg : (X-Y)*(1-X*Y)*G=both AX*both AY-(1-X*Y)) :
    (Matrix.of fun i j : Fin n => coeff (rows i) (base n j.val)).det =
      (Matrix.of fun i b : Fin n => coeff (rows i) (pivot n b.val (-G))).det := by
  obtain ⟨u,hu⟩ := inv_exists
  have hk : (Y-X)*(1-Y*X)*(-G) = C S*liftT S - (1-Y*X) := by
    rw [liftRootS,innerRootS] at hg
    linear_combination hg
  let M := Matrix.of fun i j : Fin n => coeff (rows i) (base n j.val)
  have eq : M * transform n u =
      Matrix.of fun i j : Fin n => coeff (rows i) (pivot n j.val (-G)) := by
    ext i j
    have hcol := column_expansion n j.val j.isLt S u hu (-G) hk
    have e := congrArg (coeff (rows i)) hcol
    simp only [map_sum,coeff_mul_C] at e
    rw [← Fin.sum_univ_eq_sum_range] at e
    simpa [M,Matrix.mul_apply,base,pivot,transform] using e.symm
  rw [←eq,Matrix.det_mul,transform_det n u hu,mul_one]

end HuchtPivot

end HuchtFileFinitePivots

section HuchtFileHuchtAlternant

/-! Finite determinant identities for the Schur expansion in Hucht's determinant problem. -/
namespace HuchtAlternant
open Matrix Finset
variable {R : Type*} [CommRing R]

/-- Homogeneous Joukowski alternant with arbitrary row factors. The projective
form is polynomial, so the identity allows zero parameters and repeated nodes. -/
theorem joukowski_alternant {n : ℕ} (x b : Fin n → R) :
    (Matrix.of fun i j : Fin n => b i * ((x i)^j.val * (1+(x i)^2)^j.rev.val)).det =
      (∏ i, b i) * (Matrix.vandermonde x).det *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1-x i*x j) := by
  change (Matrix.of fun i j => b i * Matrix.projVandermonde x (fun i => 1+(x i)^2) i j).det = _
  rw [Matrix.det_mul_column,Matrix.det_projVandermonde,Matrix.det_vandermonde]
  have factor (i j : Fin n) :
      x j * (1 + (x i)^2) - x i * (1 + (x j)^2) = (x j-x i)*(1-x i*x j) := by ring
  simp only [factor,Finset.prod_mul_distrib,mul_assoc]

/-- The signed Plücker coordinate for one row replacement, before reordering. -/
theorem single_replacement {J : Type*} [Fintype J] [DecidableEq J]
    (i : J) (row : J → R) :
    ((1 : Matrix J J R).updateRow i row).det = row i := by
  have combine : (∑ k, row k • (1 : Matrix J J R) k) = row := by
    ext j
    simp [Finset.sum_apply,Matrix.one_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [combine,Matrix.det_one,smul_eq_mul,mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix J J R) i row

/-- In pivot-normalized coordinates, a simultaneous row replacement is the
determinant of its one-row replacements. Holes are indexed by α and untouched
pivot rows by β, using the same order in rows and columns. Moving the appended
rows into increasing partition order contributes the signs in the written proof. -/
theorem minor_of_single_replacements {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (W : α → α ⊕ β → R) :
    (Matrix.fromBlocks (Matrix.of fun i j : α => W i (.inl j))
      (Matrix.of fun (i : α) (j : β) => W i (.inr j))
      (0 : Matrix β α R) (1 : Matrix β β R)).det =
    (Matrix.of fun i j : α =>
      ((1 : Matrix (α ⊕ β) (α ⊕ β) R).updateRow (Sum.inl j) (W i)).det).det := by
  simp [single_replacement]

/-- Complete symmetric functions after the power-sum substitution pₙ = xⁿ-yⁿ,
with the standard Jacobi–Trudi convention in negative degrees. -/
def diffComplete (x y : R) (k : ℤ) : R :=
  if k = 0 then 1 else if 0 < k then (x-y)*x^(k.toNat-1) else 0

/-- Every Jacobi–Trudi determinant having a second row of length at least two
vanishes in one positive and one negative variable. No division by x is used. -/
theorem nonhook_vanishes {n : ℕ} (x y : R) (parts : Fin (n+2) → ℕ)
    (ordered : parts 1 ≤ parts 0) (nonhook : 2 ≤ parts 1) :
    (Matrix.of fun i j : Fin (n+2) =>
      diffComplete x y ((parts i : ℤ) - i.val + j.val)).det = 0 := by
  let M := Matrix.of fun i j : Fin (n+2) =>
    diffComplete x y ((parts i : ℤ) - i.val + j.val)
  let k := parts 0 - parts 1 + 1
  have rows : M 0 = (x^k) • M 1 := by
    funext j
    have v : (1 : Fin (n+2)).val = 1 := by simp
    let a : ℤ := (parts 0 : ℤ) + j.val
    let b : ℤ := (parts 1 : ℤ) - 1 + j.val
    have ab : 0 < a := by dsimp [a]; omega
    have bb : 0 < b := by dsimp [b]; omega
    have power : a.toNat - 1 = k + (b.toNat - 1) := by dsimp [a,b,k]; omega
    simp only [M, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, sub_zero, v, Nat.cast_one,
      Pi.smul_apply, smul_eq_mul]
    change diffComplete x y a = x^k * diffComplete x y b
    rw [diffComplete,if_neg (ne_of_gt ab),if_pos ab,diffComplete,if_neg (ne_of_gt bb),if_pos bb,
      power,pow_add]
    ring
  change M.det = 0
  have nz : (0 : Fin (n+2)) ≠ 1 := by
    intro he
    simpa using congrArg Fin.val he
  calc
    M.det = (M.updateRow 0 (M 0)).det := by rw [Matrix.updateRow_eq_self]
    _ = (M.updateRow 0 (x^k • M 1)).det := congrArg (fun v => (M.updateRow 0 v).det) rows
    _ = 0 := by rw [Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero (M:=M) nz.symm,mul_zero]

end HuchtAlternant

end HuchtFileHuchtAlternant

section HuchtFileHuchtIndices

namespace HuchtParity
open Finset

abbrev IndexSets := Finset ℕ × Finset ℕ

/-- Split a set into its even and odd members, dividing the even or odd
coordinate by two. The inverse reconstructs 2a and 2b+1. -/
def split : Finset ℕ ≃ IndexSets :=
  Equiv.natSumNatEquivNat.symm.finsetCongr.trans Finset.sumEquiv.toEquiv

def merge (ev od : Finset ℕ) : Finset ℕ := split.symm (ev,od)

@[simp] theorem split_merge (ev od : Finset ℕ) : split (merge ev od) = (ev,od) :=
  split.apply_symm_apply _

@[simp] theorem merge_split (s : Finset ℕ) : merge (split s).1 (split s).2 = s :=
  split.symm_apply_apply _

theorem merge_map (ev od : Finset ℕ) :
    merge ev od = (ev.disjSum od).map Equiv.natSumNatEquivNat.toEmbedding := rfl

@[simp] theorem card_merge (ev od : Finset ℕ) : (merge ev od).card = ev.card+od.card := by
  simp [merge_map]

def weight (s : Finset ℕ) := ∑ i ∈ s, i

theorem weight_merge (ev od : Finset ℕ) :
    weight (merge ev od) = 2*weight ev+2*weight od+od.card := by
  simp [weight,merge_map,Finset.sum_map,Finset.sum_disjSum,Equiv.natSumNatEquivNat_apply,
    Finset.sum_add_distrib,Finset.mul_sum,add_assoc]

/-- Rectangular arrays select one square minor when their two index sets have equal size. -/
abbrev Minor := {p : IndexSets // p.1.card=p.2.card}

/-- Frobenius arm and leg sets whose even arms pair with odd legs and whose
odd arms pair with even legs. This entails equal total cardinalities. -/
abbrev Balanced := {p : IndexSets // (split p.1).1.card=(split p.2).2.card ∧
  (split p.2).1.card=(split p.1).2.card}

theorem balanced_cards (p : Balanced) : p.val.1.card=p.val.2.card := by
  obtain ⟨⟨a,b⟩,h₁,h₂⟩ := p
  have ra := card_merge (split a).1 (split a).2
  have rb := card_merge (split b).1 (split b).2
  rw [merge_split] at ra rb
  dsimp at h₁ h₂ ⊢
  omega

def blocks : Balanced ≃ Minor × Minor where
  toFun p := (⟨((split p.val.1).1,(split p.val.2).2),p.property.1⟩,
                ⟨((split p.val.2).1,(split p.val.1).2),p.property.2⟩)
  invFun p := ⟨(merge p.1.val.1 p.2.val.2,merge p.2.val.1 p.1.val.2), by
    simp only [split_merge]
    exact ⟨p.1.property,p.2.property⟩⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by simp

/-- Frobenius diagram size from arms and legs. On minor indices this is the
total power of q in the Cauchy minor with entries q^(i+j+1). -/
def degree (p : IndexSets) := p.1.card+weight p.1+weight p.2

theorem degree_blocks (p : Balanced) :
    degree p.val = 2*(degree (blocks p).1.val+degree (blocks p).2.val) := by
  obtain ⟨⟨k,l⟩,rfl⟩ := blocks.symm.surjective p
  rw [blocks.apply_symm_apply]
  change degree (merge k.val.1 l.val.2,merge l.val.1 k.val.2) = _
  simp only [degree,card_merge,weight_merge]
  have hk := k.property
  have hl := l.property
  omega

end HuchtParity

end HuchtFileHuchtIndices

section HuchtFileHuchtParity

namespace HuchtParity
open Matrix Finset
variable {R : Type*} [CommRing R]

/-- The signed hook array has only two mixed-parity blocks. The second is
the transpose of the first. Coordinates of X start at zero. -/
def crossHook (X : ℕ → ℕ → R) (a b : ℕ) : R :=
  if a%2=b%2 then 0 else if a%2=0 then X (a/2) (b/2) else X (b/2) (a/2)

@[simp] lemma cross_ee (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a) (2*b) = 0 := by
  simp [crossHook]
@[simp] lemma cross_oo (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a+1) (2*b+1) = 0 := by
  simp [crossHook,Nat.add_mod]
@[simp] lemma cross_eo (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a) (2*b+1) = X a b := by
  simp [crossHook,Nat.add_mod,show (2*b+1)/2=b by omega]
@[simp] lemma cross_oe (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a+1) (2*b) = X b a := by
  simp [crossHook,Nat.add_mod,show (2*a+1)/2=a by omega]

/-- A nonzero permutation monomial must match the row and column colors. -/
theorem det_zero_of_color_card_ne {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J R) (p q : J → Prop) [DecidablePred p] [DecidablePred q]
    (off : ∀ i j, ¬(p i ↔ q j) → M i j=0)
    (hne : Fintype.card {i // p i} ≠ Fintype.card {j // q j}) : M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have miss : ∃ j, ¬(p (σ j) ↔ q j) := by
    by_contra! matched
    exact hne (Fintype.card_congr (σ.subtypeEquiv fun i => (matched i).symm)).symm
  obtain ⟨j,hj⟩ := miss
  have z : (∏ i, M (σ i) i)=0 := Finset.prod_eq_zero (Finset.mem_univ j) (off _ _ hj)
  rw [z,smul_zero]

theorem cross_det_zero {J : Type*} [Fintype J] [DecidableEq J]
    (X : ℕ → ℕ → R) (a b : J → ℕ)
    (mismatch : Fintype.card {i // a i%2=0} ≠ Fintype.card {j // b j%2=1}) :
    (Matrix.of fun i j => crossHook X (a i) (b j)).det = 0 := by
  apply det_zero_of_color_card_ne _ _ _ _ mismatch
  intro i j h
  have eq : a i%2=b j%2 := by omega
  simp [crossHook,eq]

/-- Squaring removes the signs of independent row and column reindexings. -/
theorem det_submatrix_sq {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (M : Matrix K K R) (r c : J ≃ K) : (M.submatrix r c).det^2 = M.det^2 := by
  let σ := r.symm.trans c
  have eq : M.submatrix r c = (M.submatrix id σ).submatrix r r := by
    ext i j
    simp [Matrix.submatrix_apply,σ]
  rw [eq]
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_permute',mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

/-- Frobenius minors with matching color counts split into two squared
Cauchy minors, independently of the original order of the arm and leg lists. -/
theorem cross_det_sq {J α β : Type*} [Fintype J] [Fintype α] [Fintype β]
    [DecidableEq J] [DecidableEq α] [DecidableEq β]
    (X : ℕ → ℕ → R) (arms legs : J → ℕ) (r c : α ⊕ β ≃ J)
    (a b : α → ℕ) (u v : β → ℕ)
    (re : ∀ i, arms (r (.inl i)) = 2*a i) (ro : ∀ i, arms (r (.inr i)) = 2*v i+1)
    (co : ∀ i, legs (c (.inl i)) = 2*b i+1) (ce : ∀ i, legs (c (.inr i)) = 2*u i) :
    (Matrix.of fun i j => crossHook X (arms i) (legs j)).det^2 =
      (Matrix.of fun i j => X (a i) (b j)).det^2 * (Matrix.of fun i j => X (u i) (v j)).det^2 := by
  let M := Matrix.of fun i j => crossHook X (arms i) (legs j)
  let A := Matrix.of fun i j => X (a i) (b j)
  let B := Matrix.of fun i j => X (u i) (v j)
  have blocks : M.submatrix r c = Matrix.fromBlocks A 0 0 B.transpose := by
    ext i j
    cases i <;> cases j <;> simp [M,A,B,re,ro,co,ce]
  change M.det^2 = A.det^2*B.det^2
  rw [←det_submatrix_sq M r c,blocks]
  simp [mul_pow]

/-- Product of squared weights after splitting a balanced diagram into
two independent minors. -/
theorem weighted_product (p : Balanced) (q x y : R) :
    q^(degree p.val)*(x*y)^2 =
      ((q^2)^(degree (blocks p).1.val)*x^2) * ((q^2)^(degree (blocks p).2.val)*y^2) := by
  rw [degree_blocks,pow_mul,pow_add,mul_pow]
  ring

end HuchtParity

end HuchtFileHuchtParity

section HuchtFileHuchtMinor

namespace HuchtParity
open Matrix Finset
variable {R : Type*} [CommRing R]

/-- Increasing bijection between the row and column index sets of a minor. -/
noncomputable def columnOrder (p : Minor) : p.val.1 ≃ p.val.2 :=
  (p.val.1.orderIsoOfFin rfl).symm.toEquiv.trans (p.val.2.orderIsoOfFin p.property.symm).toEquiv

/-- A finite minor with rows and columns in the same increasing convention.
Reversing both orders leaves this determinant unchanged. -/
noncomputable def minor (X : ℕ → ℕ → R) (p : Minor) : R :=
  (Matrix.of fun (i j : p.val.1) => X i (columnOrder p j)).det

private def pack (e o : Finset ℕ) : e ⊕ o ≃ e.disjSum o where
  toFun := Sum.elim (fun i => ⟨.inl i.val,by simp⟩) (fun j => ⟨.inr j.val,by simp⟩)
  invFun := fun ⟨z,h⟩ => match z with
    | .inl i => .inl ⟨i,by simpa using h⟩
    | .inr j => .inr ⟨j,by simpa using h⟩
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨i|j,h⟩ <;> rfl

private noncomputable def mergeOrder (e o : Finset ℕ) : e ⊕ o ≃ merge e o :=
  (pack e o).trans (Finset.equivMap Equiv.natSumNatEquivNat.toEmbedding _)

@[simp] private theorem merge_left (e o : Finset ℕ) (i : e) :
    (mergeOrder e o (.inl i)).val = 2*i.val := rfl
@[simp] private theorem merge_right (e o : Finset ℕ) (i : o) :
    (mergeOrder e o (.inr i)).val = 2*i.val+1 := rfl

/-- Reconstruct the square Frobenius minor from its two independent Cauchy minors. -/
def combine (k l : Minor) : Minor :=
  ⟨(merge k.val.1 l.val.2,merge l.val.1 k.val.2),by
    simp only [card_merge]; have hk := k.property; have hl := l.property; omega⟩

theorem combined_minor_square (X : ℕ → ℕ → R) (k l : Minor) :
    (minor (crossHook X) (combine k l))^2 = (minor X k)^2*(minor X l)^2 := by
  let s := combine k l
  let rr : k.val.1 ⊕ l.val.1 ≃ s.val.1 :=
    (Equiv.sumCongr (Equiv.refl _) (columnOrder l)).trans (mergeOrder _ _)
  let cc : k.val.1 ⊕ l.val.1 ≃ s.val.1 :=
    ((Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) (columnOrder k)).trans
      (mergeOrder _ _))).trans (columnOrder s).symm
  apply cross_det_sq X (fun i : s.val.1 => i.val) (fun j => (columnOrder s j).val) rr cc
    (fun i => i.val) (fun i => (columnOrder k i).val) (fun j => j.val) (fun j => (columnOrder l j).val)
  · intro i; rfl
  · intro j; rfl
  · intro i
    change ((columnOrder s) ((columnOrder s).symm (mergeOrder _ _ (.inr (columnOrder k i))))).val = _
    exact (congrArg Subtype.val ((columnOrder s).apply_symm_apply _)).trans (merge_right _ _ _)
  · intro j
    change ((columnOrder s) ((columnOrder s).symm (mergeOrder _ _ (.inl j)))).val = _
    exact (congrArg Subtype.val ((columnOrder s).apply_symm_apply _)).trans (merge_left _ _ _)

noncomputable def balancedMinor (p : Balanced) : Minor := ⟨p.val,balanced_cards p⟩

theorem balanced_minor_square (X : ℕ → ℕ → R) (p : Balanced) :
    (minor (crossHook X) (balancedMinor p))^2 =
        (minor X (blocks p).1)^2 * (minor X (blocks p).2)^2 := by
  obtain ⟨⟨k,l⟩,rfl⟩ := blocks.symm.surjective p
  rw [blocks.apply_symm_apply]
  exact combined_minor_square X k l

private noncomputable def leftFiber {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : γ → Prop)
    (left : ∀ i, p (e (.inl i))) (right : ∀ j, ¬p (e (.inr j))) : α ≃ {z // p z} :=
  Equiv.ofBijective (fun i => ⟨e (.inl i),left i⟩) ⟨by
    intro i j h
    exact Sum.inl.inj (e.injective (congrArg Subtype.val h)),by
    intro z
    obtain ⟨i|j,he⟩ := e.surjective z.val
    · exact ⟨i,Subtype.ext he⟩
    · exact (right j (he.symm ▸ z.property)).elim⟩

private lemma counts (s : Finset ℕ) :
    Fintype.card {i : s // i.val%2=0} = (split s).1.card ∧
    Fintype.card {i : s // i.val%2=1} = (split s).2.card := by
  obtain ⟨⟨e,o⟩,rfl⟩ := split.symm.surjective s
  change Fintype.card {i : merge e o // i.val%2=0} = _ ∧
    Fintype.card {i : merge e o // i.val%2=1} = _
  rw [split.apply_symm_apply]
  constructor
  · let f := leftFiber (mergeOrder e o) (fun x => x.val%2=0)
      (by intro i; simp) (by intro j; simp [Nat.add_mod])
    simpa using (Fintype.card_congr f).symm
  · let f := leftFiber ((Equiv.sumComm _ _).trans (mergeOrder e o)) (fun x => x.val%2=1)
      (by intro i; change ((mergeOrder e o) (.inr i)).val%2=1; simp [Nat.add_mod])
      (by intro j; change ¬((mergeOrder e o) (.inl j)).val%2=1; simp)
    simpa using (Fintype.card_congr f).symm

theorem minor_zero_of_unbalanced (X : ℕ → ℕ → R) (p : Minor)
    (bad : ¬((split p.val.1).1.card=(split p.val.2).2.card ∧
        (split p.val.2).1.card=(split p.val.1).2.card)) : minor (crossHook X) p = 0 := by
  apply cross_det_zero X (fun i : p.val.1 => i.val) (fun i => (columnOrder p i).val)
  have equiv := (columnOrder p).subtypeEquiv (p:=fun i => (columnOrder p i).val%2=1)
    (q:=fun i => i.val%2=1) (fun _ => Iff.rfl)
  rw [(counts p.val.1).1,Fintype.card_congr equiv,(counts p.val.2).2]
  have ra := card_merge (split p.val.1).1 (split p.val.1).2
  have rb := card_merge (split p.val.2).1 (split p.val.2).2
  rw [merge_split] at ra rb
  have total := p.property
  omega

theorem weighted_minor_square (X : ℕ → ℕ → R) (p : Balanced) (q : R) :
    q^(degree p.val)*(minor (crossHook X) (balancedMinor p))^2 =
      ((q^2)^(degree (blocks p).1.val)*(minor X (blocks p).1)^2) *
      ((q^2)^(degree (blocks p).2.val)*(minor X (blocks p).2)^2) := by
  rw [balanced_minor_square,degree_blocks,pow_mul,pow_add]
  ring

end HuchtParity

end HuchtFileHuchtMinor

section HuchtFilePivotMinor

open Finset Matrix
namespace HuchtFrobenius

def exponentMinor {N n : ℕ} (hn : n ≤ N) (S : Exponents N n) : HuchtParity.Minor :=
  ⟨(arms N S.val,legs N S.val),((coordinateExponents hn).symm S).property.1⟩

private abbrev Keep (N : ℕ) (S : Finset ℕ) := {b : Fin N // b.val ∉ legs N S}

private theorem ref_inj {N : ℕ} {i j : Fin N} : reflect N i.val = reflect N j.val ↔ i=j := by
  constructor
  · intro h
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    simp only [reflect] at h
    omega
  · rintro rfl; rfl

private theorem keep_mem {N : ℕ} {S : Finset ℕ} (b : Keep N S) : reflect N b.val.val ∈ S := by
  have h := b.property
  simpa [mem_legs,b.val.isLt] using h

private def markedRow {N : ℕ} (S : Finset ℕ) : Keep N S ⊕ (arms N S) → S :=
  Sum.elim (fun b => ⟨reflect N b.val.val,keep_mem b⟩) (fun a => ⟨N+a.val,mem_arms.mp a.property⟩)

private noncomputable def rowOrder {N : ℕ} (S : Finset ℕ) : Keep N S ⊕ (arms N S) ≃ S := by
  apply Equiv.ofBijective (markedRow S)
  constructor
  · rintro (i|i) (j|j) he
    all_goals have h := congrArg Subtype.val he
    · exact congrArg Sum.inl (Subtype.ext (ref_inj.mp h))
    · have hi := i.val.isLt
      change reflect N i.val.val = N+j.val at h
      dsimp [reflect] at h; omega
    · have hj := j.val.isLt
      change N+i.val = reflect N j.val.val at h
      dsimp [reflect] at h; omega
    · exact congrArg Sum.inr (Subtype.ext (Nat.add_left_cancel h))
  · intro x
    by_cases hx : x.val < N
    · let b : Fin N := ⟨reflect N x.val,by dsimp [reflect]; omega⟩
      have hb : reflect N b.val = x.val := by dsimp [b,reflect]; omega
      have hkeep : b.val ∉ legs N S := by simp [mem_legs,hb,x.property]
      exact ⟨.inl ⟨b,hkeep⟩,Subtype.ext hb⟩
    · have he : N+(x.val-N) = x.val := by omega
      have ha : x.val-N ∈ arms N S := mem_arms.mpr (by rw [he]; exact x.property)
      exact ⟨.inr ⟨_,ha⟩,Subtype.ext he⟩

private noncomputable def colOf {N n : ℕ} (hn : n ≤ N) (S : Exponents N n) (a : arms N S.val) : Fin N :=
  let b := HuchtParity.columnOrder (exponentMinor hn S) a
  ⟨b.val,(mem_legs.mp b.property).1⟩

private noncomputable def markedCol {N n : ℕ} (hn : n ≤ N) (S : Exponents N n) :
    Keep N S.val ⊕ (arms N S.val) → Fin N := Sum.elim Subtype.val (colOf hn S)

private noncomputable def colOrder {N n : ℕ} (hn : n ≤ N) (S : Exponents N n) :
    Keep N S.val ⊕ (arms N S.val) ≃ Fin N := by
  classical
  apply Equiv.ofBijective (markedCol hn S)
  let e := HuchtParity.columnOrder (exponentMinor hn S)
  constructor
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · have h : i.val.val = (e j).val := congrArg Fin.val he
      exact (i.property (h ▸ (e j).property)).elim
    · have h : (e i).val = j.val.val := congrArg Fin.val he
      exact (j.property (h ▸ (e i).property)).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext (congrArg Fin.val he)))
  · intro b
    by_cases hb : b.val ∈ legs N S.val
    · let a := e.symm ⟨b.val,hb⟩
      exact ⟨.inr a,Fin.ext (congrArg Subtype.val (e.apply_symm_apply ⟨b.val,hb⟩))⟩
    · exact ⟨.inl ⟨b,hb⟩,rfl⟩

/-- Identity pivot rows leave a square high-row minor on the reflected holes.
Arbitrary independent indexing of the surviving rows contributes only a sign. -/
theorem det_pivot_minor {R : Type*} [CommRing R] {N n : ℕ} (hn : n ≤ N) (S : Exponents N n)
    (r : Fin N ≃ S.val) (W X : ℕ → ℕ → R)
    (low : ∀ k b, k<N → b<N → W k b = if k=reflect N b then 1 else 0)
    (high : ∀ a b, b<N → W (N+a) b = X a b) :
    (Matrix.of fun i j : Fin N => W (r i).val j.val).det^2 =
      (HuchtParity.minor X (exponentMinor hn S))^2 := by
  classical
  let p := exponentMinor hn S
  let M := Matrix.of fun i j : Fin N => W (r i).val j.val
  let rr := (rowOrder (N := N) S.val).trans r.symm
  let cc := colOrder hn S
  let D := Matrix.of fun i j : arms N S.val => X i.val (HuchtParity.columnOrder p j).val
  let C := Matrix.of fun (i : arms N S.val) (j : Keep N S.val) => X i.val j.val.val
  have ev (i j : Keep N S.val ⊕ (arms N S.val)) :
      M.submatrix rr cc i j = W (markedRow S.val i).val (markedCol hn S j).val := by
    change W (r (r.symm (rowOrder (N := N) S.val i))).val _ = _
    rw [r.apply_symm_apply]
    rfl
  have blk : M.submatrix rr cc = Matrix.fromBlocks 1 0 C D := by
    ext (i|i) (j|j)
    · rw [ev]
      change W (reflect N i.val.val) j.val.val = (1 : Matrix (Keep N S.val) _ R) i j
      have hi := i.val.isLt
      rw [low _ _ (by dsimp [reflect]; omega) j.val.isLt]
      simp only [ref_inj, Matrix.one_apply, Subtype.val_inj]
    · rw [ev]
      let b := colOf hn S j
      have hb : b.val ∈ legs N S.val := (HuchtParity.columnOrder p j).property
      change W (reflect N i.val.val) b.val = 0
      have hi := i.val.isLt
      rw [low _ _ (by dsimp [reflect]; omega) b.isLt]
      apply if_neg
      intro e
      exact i.property ((ref_inj.mp e) ▸ hb)
    · rw [ev]
      exact high i.val j.val.val j.val.isLt
    · rw [ev]
      exact high i.val (colOf hn S j).val (colOf hn S j).isLt
  have det := HuchtParity.det_submatrix_sq M rr cc
  rw [blk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at det
  exact det.symm

end HuchtFrobenius

end HuchtFilePivotMinor

section HuchtFileSignedHook

open Finset Matrix PowerSeries HuchtKernel
namespace HuchtFrobenius

private def columnSign (b : ℕ) : ℚ := if b%2=0 then 1 else -1

private lemma columnSign_sq (b : ℕ) : columnSign b ^ 2 = 1 := by
  unfold columnSign
  split <;> norm_num

/-- The normalized high entries differ from the unsigned cross-hook array only by a unit per column. -/
theorem normalized_coefficient {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G=both AX*both AY-(1-X*Y)) (a b : ℕ) :
    coeff2 (-G) b a = (if b%2=0 then 1 else -1 : ℚ) *
      HuchtParity.crossHook (fun i j => -c i j) a b := by
  have neg (i j : ℕ) : coeff2 (-G) i j = -coeff2 G i j := by simp [coeff2]
  have rep (x : ℕ) : (∃ k, x=2*k) ∨ (∃ k, x=2*k+1) := by
    by_cases h : x%2=0
    · exact Or.inl ⟨x/2,by omega⟩
    · exact Or.inr ⟨x/2,by omega⟩
  rcases rep a with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases rep b with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [neg,original_same_parity hg _ _ ⟨j+i,by omega⟩]
    simp
  · rw [neg,original_odd_even hg]
    simp [Nat.add_mod]
  · rw [neg,original_even_odd hg]
    simp
  · rw [neg,original_same_parity hg _ _ ⟨j+i+1,by omega⟩]
    simp

theorem normalized_minor {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G=both AX*both AY-(1-X*Y)) (p : HuchtParity.Minor) :
    (HuchtParity.minor (fun a b => coeff2 (-G) b a) p)^2 =
      (HuchtParity.minor (HuchtParity.crossHook (fun i j => -c i j)) p)^2 := by
  classical
  let M := Matrix.of fun i j : p.val.1 => HuchtParity.crossHook (fun k l => -c k l) i.val
    (HuchtParity.columnOrder p j).val
  let v (j : p.val.1) := columnSign (HuchtParity.columnOrder p j).val
  have he : HuchtParity.minor (fun a b => coeff2 (-G) b a) p =
      (Matrix.of fun i j => v j * M i j).det := by
    unfold HuchtParity.minor
    congr 1
    ext i j
    exact normalized_coefficient hg _ _
  rw [he, Matrix.det_mul_row, mul_pow, ← Finset.prod_pow]
  have hv : ∏ j : p.val.1, v j ^ 2 = 1 := prod_eq_one fun j _ => columnSign_sq _
  rw [hv, one_mul]
  rfl

end HuchtFrobenius

end HuchtFileSignedHook

section HuchtFileFrobeniusStability

open Finset

namespace HuchtFrobenius

/-- One extra row inserts a zero at the beginning of the increasing list. -/
theorem rows_succ {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    (partitionRows (Nat.le_succ_of_le hN) p).val = Fin.cons 0 (partitionRows hN p).val := by
  let r := partitionRows hN p
  have hm : Monotone (Fin.cons 0 r.val) := by
    rw [← List.sortedLE_ofFn_iff, List.ofFn_cons, List.sortedLE_iff_pairwise, List.pairwise_cons]
    exact ⟨fun a _ => Nat.zero_le a, r.property.1.sortedLE_ofFn.pairwise⟩
  have hs : ∑ i, Fin.cons 0 r.val i = n := by
    simpa [Fin.sum_univ_succ] using r.property.2
  let r' : Rows (N+1) n := ⟨Fin.cons 0 r.val,hm,hs⟩
  have he : partitionRows (Nat.le_succ_of_le hN) p = r' := by
    apply (partitionRows (Nat.le_succ_of_le hN)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Nat.Partition.ext
    change p.parts = ((List.ofFn (Fin.cons 0 r.val) : List ℕ) : Multiset ℕ).filter (· ≠ 0)
    simpa [List.ofFn_cons,r] using (partitionRows_parts hN p).symm
  exact congrArg Subtype.val he

theorem exponents_succ {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    (partitionExponents (Nat.le_succ_of_le hN) p).val =
      insert 0 ((partitionExponents hN p).val.image Nat.succ) := by
  rw [partitionExponents_eq, partitionExponents_eq, rows_succ hN p]
  ext x
  simp only [mem_image, mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      right
      exact ⟨(partitionRows hN p).val i + i.val,⟨i,rfl⟩,by simp only [Fin.cons_succ, Fin.val_succ]; omega⟩
  · rintro (rfl | ⟨k,⟨i,rfl⟩,rfl⟩)
    · exact ⟨0,by simp⟩
    · exact ⟨i.succ,by simp only [Fin.cons_succ, Fin.val_succ]; omega⟩

private lemma arms_succ (N : ℕ) (S : Finset ℕ) :
    arms (N+1) (insert 0 (S.image Nat.succ)) = arms N S := by
  ext x
  simp [mem_arms, Nat.succ_add]

private lemma legs_succ (N : ℕ) (S : Finset ℕ) :
    legs (N+1) (insert 0 (S.image Nat.succ)) = legs N S := by
  ext x
  by_cases h : x < N
  · have he : reflect (N+1) x = (reflect N x).succ := by dsimp [reflect]; omega
    simp [mem_legs,h,Nat.lt_succ_of_lt h,he]
  · have hbound : x < N+1 → reflect (N+1) x = 0 := by dsimp [reflect]; omega
    simp only [mem_legs, h, false_and, iff_false, not_and]
    intro hx
    simp [hbound hx]

theorem coordinates_succ {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    partitionCoordinatesAt (Nat.le_succ_of_le hN) p = partitionCoordinatesAt hN p := by
  apply Subtype.ext
  apply Prod.ext
  · rw [coordinate_arms, coordinate_arms, exponents_succ, arms_succ]
  · rw [coordinate_legs, coordinate_legs, exponents_succ, legs_succ]

/-- The degree-n Frobenius coordinates are independent of any padding width at least n. -/
theorem coordinates_stable {N n : ℕ} (hN : n ≤ N) (p : Nat.Partition n) :
    partitionCoordinatesAt hN p = partitionCoordinates n p := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => exact (coordinates_succ hN p).trans ih

end HuchtFrobenius

end HuchtFileFrobeniusStability

section HuchtFilePivotProjection

open PowerSeries HuchtKernel HuchtPivot HuchtParity Finset Matrix

namespace HuchtFrobenius

noncomputable def partitionMinor {n : ℕ} (p : Nat.Partition n) : HuchtParity.Minor :=
  ⟨(partitionCoordinates n p).val,(partitionCoordinates n p).property.1⟩

private theorem exponentMinor_partition {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) :
    exponentMinor hn (partitionExponents hn p) = partitionMinor p :=
  Subtype.ext (congrArg (fun q : Coordinates n => q.val) (coordinates_stable hn p))

/-- The squared alternant coefficient in the exact increasing exponent order of the
Hall norm is the squared cross-hook determinant on the partition's Frobenius coordinates. -/
theorem partition_pivot_minor {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G=both AX*both AY-(1-X*Y)) :
    (Matrix.of fun i j : Fin N => coeff (CauchyPlancherel.exponent hn p i)
      (HuchtPivot.base N j.val)).det^2 =
        (HuchtParity.minor (HuchtParity.crossHook (fun i j => -c i j)) (partitionMinor p))^2 := by
  rw [HuchtPivot.maximal_minor N _ G hg]
  let S := partitionExponents hn p
  have h := det_pivot_minor hn S (exponentOrder hn p)
    (fun k b => coeff k (HuchtPivot.pivot N b (-G))) (fun a b => coeff2 (-G) b a)
    (fun k b hk _ => HuchtPivot.pivot_low N b k hk (-G))
    (fun a b hb => by simpa [Nat.add_comm] using HuchtPivot.pivot_high N b a hb (-G))
  change (Matrix.of fun i j : Fin N => coeff ((exponentOrder hn p i).val)
    (HuchtPivot.pivot N j.val (-G))).det^2 =
    (minor (fun a b => coeff2 (-G) b a) (exponentMinor hn (partitionExponents hn p)))^2 at h
  simp only [exponentOrder_apply] at h
  rw [h, normalized_minor hg, exponentMinor_partition]

end HuchtFrobenius

end HuchtFilePivotProjection

section HuchtFileHuchtFiber

/-! Coefficientwise transport of the squared hook-minor norm to two
independent Cauchy minors, and of its square to the four-index fiber. -/
namespace HuchtParity
open scoped ENNReal

structure Grading (α : Type*) where
  deg : α → ℕ
  val : α → ℝ≥0∞

noncomputable def Grading.prod {α β} (A : Grading α) (B : Grading β) : Grading (α×β) :=
  ⟨fun p => A.deg p.1+B.deg p.2,fun p => A.val p.1*B.val p.2⟩

noncomputable def Grading.coefficient {α} (A : Grading α) (n : ℕ) : ℝ≥0∞ :=
  ∑' p : {p : α // A.deg p=n}, A.val p.val

/-- Two graded sums indexed by injections from a common type. Both systems
have zero weight off the two images. This allows rectangular zero minors. -/
structure Matching (ι α β : Type*) (A : Grading α) (B : Grading β) where
  l : ι → α
  r : ι → β
  linj : Function.Injective l
  rinj : Function.Injective r
  lzero : ∀ x, x ∉ Set.range l → A.val x=0
  rzero : ∀ y, y ∉ Set.range r → B.val y=0
  vals : ∀ i, A.val (l i)=B.val (r i)
  degs : ∀ i, A.deg (l i)=B.deg (r i)

def Matching.square {ι α β} {A : Grading α} {B : Grading β} (m : Matching ι α β A B) :
    Matching (ι×ι) (α×α) (β×β) (A.prod A) (B.prod B) where
  l := Prod.map m.l m.l
  r := Prod.map m.r m.r
  linj := m.linj.prodMap m.linj
  rinj := m.rinj.prodMap m.rinj
  lzero := by
    rintro ⟨x,y⟩ h
    change A.val x*A.val y=0
    by_cases hx : x∈Set.range m.l
    · obtain ⟨i, rfl⟩ := hx
      apply mul_eq_zero_of_right
      exact m.lzero y (fun ⟨j,hj⟩ => h ⟨(i,j),by simp [hj]⟩)
    · rw [m.lzero x hx,zero_mul]
  rzero := by
    rintro ⟨x,y⟩ h
    change B.val x*B.val y=0
    by_cases hx : x∈Set.range m.r
    · obtain ⟨i, rfl⟩ := hx
      apply mul_eq_zero_of_right
      exact m.rzero y (fun ⟨j,hj⟩ => h ⟨(i,j),by simp [hj]⟩)
    · rw [m.rzero x hx,zero_mul]
  vals := fun (i,j) => by simp [Grading.prod,m.vals]
  degs := fun (i,j) => by simp [Grading.prod,m.degs]

private lemma fiber_indicator {α} (A : Grading α) (n : ℕ) :
    A.coefficient n = ∑' x, if A.deg x=n then A.val x else 0 := by
  calc
    A.coefficient n = ∑' x, ({x | A.deg x=n} : Set α).indicator A.val x :=
      tsum_subtype _ _
    _ = _ := by
      apply tsum_congr
      intro x
      by_cases hx : A.deg x=n <;> simp [Set.indicator,hx]

theorem Matching.coefficient_eq {ι α β} {A : Grading α} {B : Grading β}
    (m : Matching ι α β A B) (n : ℕ) : A.coefficient n=B.coefficient n := by
  rw [fiber_indicator,fiber_indicator]
  let f := fun x => if A.deg x=n then A.val x else 0
  let g := fun y => if B.deg y=n then B.val y else 0
  have ls : Function.support f ⊆ Set.range m.l := by
    intro x hx
    by_contra no
    exact hx (by simp [f,m.lzero x no])
  have rs : Function.support g ⊆ Set.range m.r := by
    intro y hy
    by_contra no
    exact hy (by simp [g,m.rzero y no])
  calc
    (∑' x, f x) = ∑' i, f (m.l i) := (m.linj.tsum_eq ls).symm
    _ = ∑' i, g (m.r i) := tsum_congr fun i => by simp [f,g,m.vals,m.degs]
    _ = ∑' y, g y := m.rinj.tsum_eq rs

noncomputable def squaredWeight (X : ℕ → ℕ → ℝ) (s : IndexSets) : ℝ≥0∞ :=
  if h : s.1.card=s.2.card then ENNReal.ofReal ((minor X ⟨s,h⟩)^2) else 0

@[simp] theorem squaredWeight_minor (X : ℕ → ℕ → ℝ) (s : Minor) :
    squaredWeight X s.val=ENNReal.ofReal ((minor X s)^2) := by
  simp [squaredWeight,s.property]

noncomputable def hookGrading (X : ℕ → ℕ → ℝ) : Grading IndexSets := ⟨degree,squaredWeight (crossHook X)⟩

noncomputable def pairGrading (X : ℕ → ℕ → ℝ) : Grading (IndexSets×IndexSets) :=
  ⟨fun p => 2*(degree p.1+degree p.2),fun p => squaredWeight X p.1*squaredWeight X p.2⟩

noncomputable def parityMatching (X : ℕ → ℕ → ℝ) :
    Matching Balanced IndexSets (IndexSets×IndexSets) (hookGrading X) (pairGrading X) where
  l := Subtype.val
  r := fun p => ((blocks p).1.val,(blocks p).2.val)
  linj := Subtype.val_injective
  rinj := by
    intro i j h
    apply blocks.injective
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  lzero := by
    intro s outside
    change squaredWeight (crossHook X) s=0
    by_cases hs : s.1.card=s.2.card
    · let p : Minor := ⟨s,hs⟩
      have no : ¬((split s.1).1.card=(split s.2).2.card ∧ (split s.2).1.card=(split s.1).2.card) :=
        fun good => outside ⟨⟨s,good⟩,rfl⟩
      change squaredWeight (crossHook X) p.val=0
      rw [squaredWeight_minor,minor_zero_of_unbalanced _ p no]
      simp
    · simp [squaredWeight,hs]
  rzero := by
    rintro ⟨s,t⟩ outside
    change squaredWeight X s * squaredWeight X t=0
    by_cases hs : s.1.card=s.2.card
    · by_cases ht : t.1.card=t.2.card
      · exact (outside ⟨blocks.symm (⟨s,hs⟩,⟨t,ht⟩),by simp⟩).elim
      · simp [squaredWeight,ht]
    · simp [squaredWeight,hs]
  vals := by
    intro p
    change squaredWeight (crossHook X) (balancedMinor p).val = squaredWeight X (blocks p).1.val*squaredWeight X (blocks p).2.val
    simp only [squaredWeight_minor,balanced_minor_square,ENNReal.ofReal_mul (sq_nonneg _)]
  degs := degree_blocks

/-- Exact degree-2n coefficient of the sum of squared Frobenius minors. -/
theorem square_fiber (X : ℕ → ℕ → ℝ) (n : ℕ) :
    (hookGrading X).coefficient (2*n) =
      ∑' z : {z : IndexSets×IndexSets // degree z.1+degree z.2=n},
        squaredWeight X z.val.1*squaredWeight X z.val.2 := by
  rw [(parityMatching X).coefficient_eq]
  let d : Grading (IndexSets×IndexSets) :=
    ⟨fun z => degree z.1+degree z.2,(pairGrading X).val⟩
  change (pairGrading X).coefficient (2*n)=d.coefficient n
  rw [fiber_indicator,fiber_indicator]
  simp [d,pairGrading]

/-- The square of the Frobenius norm has exactly the four-index convolution
appearing in the official H2, including all nonsquare index pairs with zero weight. -/
theorem fourth_fiber (X : ℕ → ℕ → ℝ) (n : ℕ) :
    ((hookGrading X).prod (hookGrading X)).coefficient (2*n) =
      ∑' z : {z : (IndexSets×IndexSets)×(IndexSets×IndexSets) //
          (degree z.1.1+degree z.1.2)+(degree z.2.1+degree z.2.2)=n},
        (squaredWeight X z.val.1.1*squaredWeight X z.val.1.2)*
        (squaredWeight X z.val.2.1*squaredWeight X z.val.2.2) := by
  rw [(parityMatching X).square.coefficient_eq]
  let d : Grading ((IndexSets×IndexSets)×(IndexSets×IndexSets)) :=
    ⟨fun z => (degree z.1.1+degree z.1.2)+(degree z.2.1+degree z.2.2),
      ((pairGrading X).prod (pairGrading X)).val⟩
  change ((pairGrading X).prod (pairGrading X)).coefficient (2*n)=d.coefficient n
  rw [fiber_indicator,fiber_indicator]
  apply tsum_congr
  intro z
  simp [d,pairGrading,Grading.prod,←Nat.mul_add]

end HuchtParity

end HuchtFileHuchtFiber

section HuchtFileHuchtPartitionNorm

namespace HuchtParity
open scoped ENNReal

/-- Partitions of all degrees, equipped with their actual Frobenius coefficient. -/
abbrev AllPartitions := (n : ℕ) × Nat.Partition n

noncomputable def asIndex (p : AllPartitions) : IndexSets :=
  (HuchtFrobenius.partitionCoordinates p.1 p.2).val

theorem asIndex_degree (p : AllPartitions) : degree (asIndex p)=p.1 :=
  (HuchtFrobenius.partitionCoordinates p.1 p.2).property.2

theorem asIndex_injective : Function.Injective asIndex := by
  rintro ⟨n,p⟩ ⟨m,q⟩ h
  have d := congrArg degree h
  simp only [asIndex_degree] at d
  subst m
  have := (HuchtFrobenius.partitionCoordinates n).injective (Subtype.ext h)
  exact congrArg (Sigma.mk n) this

theorem asIndex_mem_range (p : IndexSets) (h : p.1.card=p.2.card) : p∈Set.range asIndex := by
  let q : HuchtFrobenius.Coordinates (degree p) := ⟨p,h,rfl⟩
  exact ⟨⟨degree p,(HuchtFrobenius.partitionCoordinates _).symm q⟩,by simp [asIndex,q]⟩

noncomputable def partitionGrading (X : ℕ → ℕ → ℝ) : Grading AllPartitions :=
  ⟨Sigma.fst,fun p => squaredWeight (crossHook X) (asIndex p)⟩

noncomputable def partitionMatching (X : ℕ → ℕ → ℝ) :
    Matching AllPartitions AllPartitions IndexSets (partitionGrading X) (hookGrading X) where
  l := id
  r := asIndex
  linj := Function.injective_id
  rinj := asIndex_injective
  lzero := fun p no => (no ⟨p,rfl⟩).elim
  rzero := by
    intro p no
    change squaredWeight _ p=0
    exact dif_neg (fun h => no (asIndex_mem_range p h))
  vals := fun _ => rfl
  degs := fun p => (asIndex_degree p).symm

private def partitionFiber (n : ℕ) : Nat.Partition n ≃ {p : AllPartitions // p.1=n} where
  toFun := fun p => ⟨⟨n,p⟩,rfl⟩
  invFun := fun ⟨⟨_,p⟩,h⟩ => h ▸ p
  left_inv := fun _ => rfl
  right_inv := by rintro ⟨⟨m,p⟩,rfl⟩; rfl

theorem partition_square_fiber (X : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ p : Nat.Partition (2*n), squaredWeight (crossHook X) (asIndex ⟨2*n,p⟩)) =
      ∑' z : {z : IndexSets×IndexSets // degree z.1+degree z.2=n},
        squaredWeight X z.val.1*squaredWeight X z.val.2 := by
  rw [← square_fiber,← (partitionMatching X).coefficient_eq]
  rw [← tsum_fintype (L := .unconditional _)]
  exact (partitionFiber (2*n)).tsum_eq (fun p => (partitionGrading X).val p.val)

theorem partition_fourth_fiber (X : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑' p : {p : AllPartitions×AllPartitions // p.1.1+p.2.1=2*n},
        squaredWeight (crossHook X) (asIndex p.val.1)*squaredWeight (crossHook X) (asIndex p.val.2)) =
      ∑' z : {z : (IndexSets×IndexSets)×(IndexSets×IndexSets) //
          (degree z.1.1+degree z.1.2)+(degree z.2.1+degree z.2.2)=n},
        (squaredWeight X z.val.1.1*squaredWeight X z.val.1.2)*
        (squaredWeight X z.val.2.1*squaredWeight X z.val.2.2) := by
  rw [← fourth_fiber,← (partitionMatching X).square.coefficient_eq]
  rfl

end HuchtParity

end HuchtFileHuchtPartitionNorm

section HuchtFilePivotPartitionWeight

open PowerSeries HuchtKernel HuchtParity Finset Matrix
open scoped ENNReal

namespace HuchtFrobenius

private theorem cast_cross {X : ℕ → ℕ → ℚ} (a b : ℕ) :
    ((crossHook X a b : ℚ) : ℝ) = crossHook (fun i j => (X i j : ℝ)) a b := by
  unfold crossHook
  split
  · simp
  · split <;> rfl

private theorem cast_cross_minor (X : ℕ → ℕ → ℚ) (p : HuchtParity.Minor) :
    ((minor (crossHook X) p : ℚ) : ℝ) = minor (crossHook (fun i j => (X i j : ℝ))) p := by
  simp only [minor, Rat.cast_det]
  congr 1
  ext i j
  exact cast_cross _ _

noncomputable def baseCoefficient {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) : ℚ :=
  (Matrix.of fun i j : Fin N => coeff (CauchyPlancherel.exponent hn p i)
      (HuchtPivot.base N j.val)).det

/-- The actual real graded weight equals the square of the rational Hall coefficient in each degree. -/
theorem partition_weight {n N : ℕ} (hn : n ≤ N) (p : Nat.Partition n) {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G=both AX*both AY-(1-X*Y)) :
    squaredWeight (crossHook (fun i j => ((-c i j : ℚ) : ℝ))) (asIndex ⟨n,p⟩) =
      ENNReal.ofReal (((baseCoefficient hn p)^2 : ℚ) : ℝ) := by
  change squaredWeight _ (partitionMinor p).val = _
  rw [squaredWeight_minor, ← cast_cross_minor]
  congr 1
  rw [← Rat.cast_pow]
  exact congrArg (fun x : ℚ => (x : ℝ)) (partition_pivot_minor hn p hg).symm

/-- The square of each parity-block weight has the graded sum given by the actual Hall determinants. -/
theorem coefficient_square_fiber {n N : ℕ} (hn : 2*n ≤ N) {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G=both AX*both AY-(1-X*Y)) :
    (∑ p : Nat.Partition (2*n), ENNReal.ofReal (((baseCoefficient hn p)^2 : ℚ) : ℝ)) =
      ∑' z : {z : IndexSets×IndexSets // HuchtParity.degree z.1 + HuchtParity.degree z.2 = n},
        squaredWeight (fun i j => ((-c i j : ℚ) : ℝ)) z.val.1 *
        squaredWeight (fun i j => ((-c i j : ℚ) : ℝ)) z.val.2 := by
  simpa only [partition_weight hn _ hg] using
    partition_square_fiber (fun i j => ((-c i j : ℚ) : ℝ)) n

/-- The four-index fiber is the convolution of the squared Hall coefficients at total degree 2n. -/
theorem coefficient_fourth_fiber (n : ℕ) {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G=both AX*both AY-(1-X*Y)) :
    (∑' p : {p : AllPartitions×AllPartitions // p.1.1+p.2.1=2*n},
       ENNReal.ofReal (((baseCoefficient (le_refl p.val.1.1) p.val.1.2)^2 : ℚ) : ℝ) *
       ENNReal.ofReal (((baseCoefficient (le_refl p.val.2.1) p.val.2.2)^2 : ℚ) : ℝ)) =
    ∑' z : {z : (IndexSets×IndexSets)×(IndexSets×IndexSets) //
      (HuchtParity.degree z.1.1+HuchtParity.degree z.1.2)+
        (HuchtParity.degree z.2.1+HuchtParity.degree z.2.2)=n},
      (squaredWeight (fun i j => ((-c i j : ℚ) : ℝ)) z.val.1.1 *
       squaredWeight (fun i j => ((-c i j : ℚ) : ℝ)) z.val.1.2) *
      (squaredWeight (fun i j => ((-c i j : ℚ) : ℝ)) z.val.2.1 *
       squaredWeight (fun i j => ((-c i j : ℚ) : ℝ)) z.val.2.2) := by
  rw [← partition_fourth_fiber (fun i j => ((-c i j : ℚ) : ℝ)) n]
  apply tsum_congr
  intro p
  rw [← partition_weight (le_refl _) p.val.1.2 hg, ← partition_weight (le_refl _) p.val.2.2 hg]

end HuchtFrobenius

end HuchtFilePivotPartitionWeight

section HuchtFileGaussianAlternant

open Finset Matrix PowerSeries HuchtKernel CauchyPlancherel

namespace HuchtFrobenius

private noncomputable abbrev node {N : ℕ} (i : Fin N) : P N := MvPolynomial.X i

private noncomputable def point {N : ℕ} (i : Fin N) : PowerSeries (P N) := C (node i) * X

private theorem at_root {N : ℕ} (i : Fin N) :
    atVariable i HuchtPivot.S = expand 2 (by decide) (HuchtGaussian.root (node i)) := by
  change rescale (node i) (map (MvPolynomial.C : ℚ →+* P N) (expand 2 (by decide) A)) =
    expand 2 (by decide) (rescale (node i ^ 2) (map (MvPolynomial.C : ℚ →+* P N) A))
  rw [map_expand]
  apply PowerSeries.ext
  intro k
  by_cases hk : 2 ∣ k
  · obtain ⟨j,rfl⟩ := hk
    rw [coeff_rescale,coeff_expand_mul,coeff_expand_mul,coeff_rescale,pow_mul]
  · rw [coeff_rescale,coeff_expand_of_not_dvd _ _ _ hk,coeff_expand_of_not_dvd _ _ _ hk,mul_zero]

private theorem scaled_vandermonde (N : ℕ) :
    (Matrix.vandermonde (@point N)).det = C (alternant (@Fin.val N)) * X^(∑ i : Fin N, i.val) := by
  let B := (C : P N →+* PowerSeries (P N)).mapMatrix (Matrix.vandermonde (@node N))
  have he : Matrix.vandermonde (@point N) = Matrix.of (fun i j : Fin N => X^j.val * B i j) := by
    ext i j
    simp [point, B, Matrix.vandermonde_apply, mul_pow, mul_comm]
  rw [he, Matrix.det_mul_row, prod_pow_eq_pow_sum]
  change X ^ (∑ i : Fin N, i.val) * ((C : P N →+* PowerSeries (P N)).mapMatrix
    (Matrix.vandermonde (@node N))).det = _
  rw [← RingHom.map_det, mul_comm]
  rfl

/-- In the reversed column order the full determinant is Δ(x) times the homogeneous
Gaussian alphabet and the single power of t coming from the Vandermonde. -/
theorem gaussian_alternant (N : ℕ) :
    (Matrix.of fun i j : Fin N => atVariable i (HuchtPivot.base N j.rev.val)).det =
      (C (alternant (@Fin.val N)) * expand 2 (by decide)
        (HuchtCycle.E (HuchtGaussian.gaussianParameter (fun i : Fin N => (MvPolynomial.X i : P N))))) *
        X^(∑ i : Fin N, i.val) := by
  have ex (i : Fin N) : atVariable i (X : FPS) = point i := by simp [atVariable,point,node,rescale_X]
  have mat : (Matrix.of fun i j : Fin N => atVariable i (HuchtPivot.base N j.rev.val)) =
      Matrix.of (fun i j : Fin N => atVariable i HuchtPivot.S *
        ((point i)^j.val*(1+(point i)^2)^j.rev.val)) := by
    ext1 i j
    have hj : N-1-j.rev.val = j.val := by have := j.isLt; rw [Fin.val_rev]; omega
    simp only [Matrix.of_apply,HuchtPivot.base,map_mul,map_add,map_one,map_pow,ex,hj,mul_assoc]
  rw [mat, HuchtAlternant.joukowski_alternant, scaled_vandermonde, HuchtGaussian.alphabet_eq]
  change _ = (C _ * expand 2 (by decide) (HuchtGaussian.alphabet (@node N)))*_
  have fac (i j : Fin N) : expand 2 (by decide) (1-C (node i*node j)*X) = 1-point i*point j := by
    simp only [map_sub,map_one,map_mul,expand_C,expand_X,point]
    ring
  have allFactors : expand 2 (by decide) (HuchtGaussian.alphabet (@node N)) =
      (∏ i, atVariable i HuchtPivot.S) * ∏ i : Fin N, ∏ j ∈ Ioi i, (1-point i*point j) := by
    rw [HuchtGaussian.alphabet, map_mul]
    simp only [map_prod]
    congr 1
    · exact prod_congr rfl (fun i _ => (at_root i).symm)
    · apply prod_congr rfl
      intro i _
      exact prod_congr rfl (fun j _ => fac i j)
  rw [allFactors]
  ring

/-- The exact coefficient used by the partition Hall norm, with no column-order sign after squaring. -/
theorem gaussian_base_square {d N : ℕ} (hd : d ≤ N) (p : Nat.Partition d) :
    (baseCoefficient hd p)^2 =
    (MvPolynomial.coeff (degreeVector (exponent hd p))
      (alternant (@Fin.val N) * coeff d (expand 2 (by decide)
        (HuchtCycle.E (HuchtGaussian.gaussianParameter (fun i : Fin N => (MvPolynomial.X i : P N)))))))^2 := by
  let e := exponent hd p
  have he : (∑ i : Fin N, e i) = d+∑ i : Fin N, i.val := by
    simp only [e,exponent_eq_row,sum_add_distrib,(partitionRows hd p).property.2]
  let M := Matrix.of fun i j : Fin N => coeff (e i) (HuchtPivot.base N j.val)
  have rev := HuchtParity.det_submatrix_sq M (Equiv.refl _) Fin.revPerm
  change (Matrix.of fun i j : Fin N => coeff (e i) (HuchtPivot.base N j.rev.val)).det^2 =
    (baseCoefficient hd p)^2 at rev
  rw [← rev, ←mixed_determinant (fun j : Fin N => HuchtPivot.base N j.rev.val) e,
    gaussian_alternant, he, coeff_mul_X_pow, coeff_C_mul]

theorem gaussian_base_even {m N : ℕ} (hm : 2*m ≤ N) (p : Nat.Partition (2*m)) :
    (baseCoefficient hm p)^2 =
      (MvPolynomial.coeff (degreeVector (exponent hm p))
        (alternant (@Fin.val N) * coeff m
          (HuchtCycle.E (HuchtGaussian.gaussianParameter (fun i : Fin N => (MvPolynomial.X i : P N))))))^2 := by
  rw [gaussian_base_square, coeff_expand_mul]

theorem gaussian_base_odd {m N : ℕ} (hm : 2*m+1 ≤ N) (p : Nat.Partition (2*m+1)) :
    baseCoefficient hm p = 0 := by
  have h := gaussian_base_square hm p
  rw [coeff_expand_of_not_dvd _ _ _ (show ¬2 ∣ 2*m+1 by omega)] at h
  simpa using h

end HuchtFrobenius

end HuchtFileGaussianAlternant

section HuchtFileHuchtCauchy

/-! The two Cauchy double alternants by evaluation of interpolation polynomials.
For linear factors f_j with distinct roots z_j, multiply row i by ∏_j f_j(x_i).
The resulting columns are evaluations of P_j=∏_{k ≠ j} f_k. Evaluating these
same columns at z gives a diagonal matrix and determines their determinant. -/
namespace HuchtCauchy
open Matrix Polynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K] {n : ℕ}

private lemma prod_off_diagonal (f : Fin n → Fin n → K) :
    (∏ i, ∏ j ∈ univ.erase i, f i j) = ∏ i, ∏ j ∈ Ioi i, (f i j*f j i) := by
  have part (i : Fin n) : univ.erase i=Ioi i ∪ Iio i := by
    ext j
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Ioi,mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have dis (i : Fin n) : Disjoint (Ioi i) (Iio i) :=
    disjoint_left.mpr fun j hj hk => (not_lt_of_gt (mem_Ioi.mp hj)) (mem_Iio.mp hk)
  simp_rw [part,prod_union (dis _),prod_mul_distrib]
  congr 1
  exact prod_comm' (fun i j => by simp)

private lemma eval_matrix (P : Fin n → K[X]) (d : ∀ j, (P j).natDegree<n) (v : Fin n → K) :
    Matrix.of (fun i j => (P j).eval (v i)) =
      vandermonde v * Matrix.of (fun (i j : Fin n) => (P j).coeff i) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.of_apply,eval_eq_sum_range' (d j),← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => mul_comm _ _

private lemma interpolation (x z : Fin n → K) (hz : Function.Injective z)
    (f : Fin n → K[X]) (hdeg : ∀ j, (f j).natDegree ≤ 1) (root : ∀ j, (f j).eval (z j)=0)
    (pair : Fin n → Fin n → K)
    (hp : ∀ i j, i<j → (f j).eval (z i)*(f i).eval (z j)=(z j-z i)*pair i j) :
    (Matrix.of (fun i j => ∏ k ∈ univ.erase j, (f k).eval (x i))).det =
      (vandermonde x).det*(∏ i, ∏ j ∈ Ioi i, pair i j) := by
  let P := fun j : Fin n => ∏ k ∈ univ.erase j, f k
  have d (j : Fin n) : (P j).natDegree<n := by
    refine (natDegree_prod_le _ _).trans_lt ?_
    have b := sum_le_sum (s := univ.erase j) (fun i _ => hdeg i)
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ j),card_univ,
      Fintype.card_fin] at b
    have := j.isLt
    omega
  let T := Matrix.of (fun (i j : Fin n) => (P j).coeff i)
  have evaluation (v : Fin n → K) :
      (Matrix.of (fun i j => ∏ k ∈ univ.erase j,(f k).eval (v i))).det =
        (vandermonde v).det*T.det := by
    simpa only [P,T,eval_prod,Matrix.det_mul] using congrArg Matrix.det (eval_matrix P d v)
  have diag : Matrix.of (fun i j => ∏ k ∈ univ.erase j,(f k).eval (z i)) =
      Matrix.diagonal (fun i => ∏ k ∈ univ.erase i,(f k).eval (z i)) := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp only [Matrix.of_apply,Matrix.diagonal_apply_ne _ h]
      exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩) (root i)
  have budget : (vandermonde z).det*T.det = (vandermonde z).det*(∏ i, ∏ j ∈ Ioi i,pair i j) := by
    rw [← evaluation,diag,det_diagonal,prod_off_diagonal,det_vandermonde]
    simp_rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j hj => hp i j (mem_Ioi.mp hj)
  rw [evaluation,mul_left_cancel₀ (det_vandermonde_ne_zero_iff.mpr hz) budget]

private lemma clear_rows (g : Fin n → Fin n → K) (h : ∀ i j, g i j≠0) :
    (∏ i, ∏ j,g i j)*(Matrix.of (fun i j => (g i j)⁻¹)).det =
      (Matrix.of (fun i j => ∏ k ∈ univ.erase j,g i k)).det := by
  rw [← Matrix.det_diagonal,← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.diagonal_mul,Matrix.of_apply]
  rw [← prod_erase_mul _ _ (mem_univ j),mul_assoc,mul_inv_cancel₀ (h i j),mul_one]

theorem additive_cauchy (x y : Fin n → K) (hy : Function.Injective y) (h : ∀ i j,x i≠y j) :
    (∏ i : Fin n, ∏ j : Fin n, (x i-y j))*(Matrix.of (fun i j : Fin n => (x i-y j)⁻¹)).det =
      (vandermonde x).det*(∏ i : Fin n, ∏ j ∈ Ioi i,(y i-y j)) := by
  rw [clear_rows (fun i j => x i-y j) (fun i j => sub_ne_zero.mpr (h i j))]
  have ev (i j : Fin n) : (X-C (y j)).eval (x i)=x i-y j := by simp
  have hh := interpolation x y hy (fun j => X-C (y j)) (fun j => by simp)
    (fun j => by simp) (fun i j => y i-y j) (fun i j _ => by simp [mul_comm])
  simpa only [ev] using hh

theorem multiplicative_cauchy (x y : Fin n → K) (hy : Function.Injective y)
    (hy0 : ∀ j,y j≠0) (h : ∀ i j,1-x i*y j≠0) :
    (∏ i : Fin n, ∏ j : Fin n, (1-x i*y j))*(Matrix.of (fun i j : Fin n => (1-x i*y j)⁻¹)).det =
      (vandermonde x).det*(vandermonde y).det := by
  rw [clear_rows (fun i j => 1-x i*y j) h,det_vandermonde y]
  let f := fun j => 1 - X*C (y j)
  have hd (j : Fin n) : (f j).natDegree≤1 := by
    dsimp only [f]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_mul_C_le _ _).trans (by simp)))
  have at_root (j : Fin n) : (f j).eval (y j)⁻¹=0 := by simp [f,hy0]
  have hp (i j : Fin n) (_ : i<j) : (f j).eval (y i)⁻¹*(f i).eval (y j)⁻¹=
      ((y j)⁻¹-(y i)⁻¹)*(y j-y i) := by
    simp only [f,eval_sub,eval_one,eval_mul,eval_X,eval_C]
    field_simp [hy0]
  simpa only [f,eval_sub,eval_one,eval_mul,eval_X,eval_C] using interpolation x (fun j => (y j)⁻¹) (inv_injective.comp hy) f hd
    at_root (fun i j => y j-y i) hp

end HuchtCauchy

end HuchtFileHuchtCauchy

section HuchtFileHuchtWeight

namespace HuchtCauchy
open Finset Matrix HuchtParity
variable {K : Type*} [Field K]

private lemma enumerate {s : Finset ℕ} {n : ℕ} (e : Fin n ≃o s) (f : ℕ → K) :
    (∏ i : Fin n, f (e i))=∏ j ∈ s,f j :=
  (e.toEquiv.prod_comp (fun j : s => f j)).trans (prod_coe_sort s f)

private lemma pairs {s : Finset ℕ} {n : ℕ} (e : Fin n ≃o s) (f : ℕ → ℕ → K) :
    (∏ i : Fin n, ∏ j ∈ Ioi i,f (e i) (e j))=
      ∏ i ∈ s,∏ j ∈ s.filter (i < ·),f i j := by
  rw [← enumerate e]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_filter,← enumerate e]
  have upper : Ioi i = univ.filter (i<·) := by ext j; simp
  rw [upper,prod_filter]
  refine prod_congr rfl fun j _ => ?_
  have h : ((e i : s):ℕ)<e j ↔ i<j := e.lt_iff_lt
  simp only [h]

/-- The ascending Vandermonde product in exactly the finite-set convention
of the official reduction. -/
def vand (f : ℕ → K) (s : Finset ℕ) : K :=
  ∏ i ∈ s,∏ j ∈ s.filter (i < ·), (f j-f i)

private lemma reverse_vand_sq (f : ℕ → K) (s : Finset ℕ) :
    (∏ i ∈ s, ∏ j ∈ s.filter (i<·),(f i-f j))^2=(vand f s)^2 := by
  simp only [vand,← prod_pow]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

theorem weighted_minor_sq (a b r c : ℕ → K) (hb : Function.Injective b)
    (h : ∀ i j,a i≠b j) (p : Minor) :
    (minor (fun i j => r i*c j/(a i-b j)) p)^2 =
      ((∏ i ∈ p.val.1,r i)*(∏ j ∈ p.val.2,c j)*vand a p.val.1*vand b p.val.2/
        (∏ i ∈ p.val.1,∏ j ∈ p.val.2,(a i-b j)))^2 := by
  let e := p.val.1.orderIsoOfFin rfl
  let f := p.val.2.orderIsoOfFin p.property.symm
  let x := fun i => a (e i)
  let y := fun j => b (f j)
  let B := Matrix.of fun i j => (x i-y j)⁻¹
  have ere (j) : columnOrder p (e j) = f j := by simp [e,f,columnOrder]
  have det : minor (fun i j => r i*c j/(a i-b j)) p =
      (∏ i : Fin p.val.1.card,r (e i))*(∏ j : Fin p.val.1.card,c (f j))*B.det := by
    unfold minor
    rw [← Matrix.det_submatrix_equiv_self e.toEquiv]
    have eq : ((Matrix.of (fun (i j : p.val.1) => r i*c (columnOrder p j)/
        (a i-b (columnOrder p j)))).submatrix e.toEquiv e.toEquiv) =
      (Matrix.of fun i j => r (e i)*(Matrix.of fun i j => c (f j)*B i j) i j) := by
      ext i j
      change r (e i)*c (columnOrder p (e j))/(a (e i)-b (columnOrder p (e j)))=_
      rw [ere]
      simp only [Matrix.of_apply,B,x,y,div_eq_mul_inv,mul_assoc]
    rw [eq,det_mul_column,det_mul_row,mul_assoc]
  have hy : Function.Injective y := hb.comp (Subtype.val_injective.comp f.injective)
  have hc := additive_cauchy x y hy (fun i j => h (e i) (f j))
  change _ * B.det=_ at hc
  have ne : (∏ i : Fin p.val.1.card, ∏ j : Fin p.val.1.card, (x i-y j))≠0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (h _ _)
  have quot := (eq_div_iff ne).mpr ((mul_comm _ _).trans hc)
  have va : (vandermonde x).det=vand a p.val.1 :=
    (det_vandermonde x).trans (pairs e (fun i j => a j-a i))
  have vb := pairs f (fun i j => b i-b j)
  have den : (∏ i : Fin p.val.1.card, ∏ j : Fin p.val.1.card, (x i-y j))=
      ∏ i ∈ p.val.1, ∏ j ∈ p.val.2,(a i-b j) :=
    (prod_congr rfl (fun i _ => enumerate f (fun j => a (e i)-b j))).trans
      (enumerate e (fun i => ∏ j ∈ p.val.2, (a i-b j)))
  rw [det,quot,va,den,enumerate e,enumerate f]
  simp only [y,vb,mul_pow,div_pow,reverse_vand_sq]
  ring

end HuchtCauchy

end HuchtFileHuchtWeight

section HuchtFileHuchtOfficialWeight

namespace HuchtWeight
open Finset HuchtParity
open scoped ENNReal

/-- This is the rational weight of mo-325886.R1.H3.R1.H2. -/
def w (n : ℕ) : ℚ := ∏ k ∈ range n, (2*(k : ℚ)+1)/(2*(k+1))
def u (i : ℕ) : ℚ := i+1/4
def v (j : ℕ) : ℚ := j+3/4
def row (i : ℕ) := w i*u i
def col (j : ℕ) := (2*j+1 : ℚ)*w j
def weight (r c : Finset ℕ) : ℚ := if r.card=c.card then
  ((∏ i ∈ r,row i)*(∏ j ∈ c,col j)*
    HuchtCauchy.vand (fun i => u i^2) r*HuchtCauchy.vand (fun j => v j^2) c/
    (∏ i ∈ r,∏ j ∈ c,(u i^2-v j^2)))^2 else 0

theorem w_eq (n : ℕ) : HuchtKernel.w n = w n := by
  induction n with
  | zero => simp [HuchtKernel.w,w]
  | succ n ih => rw [HuchtKernel.w,ih]; simp only [w,prod_range_succ,mul_div_assoc]

theorem disjoint_squares (i j : ℕ) : u i^2≠v j^2 := by
  intro he
  have hp : 0<u i := by dsimp [u]; positivity
  have hq : 0<v j := by dsimp [v]; positivity
  have eq : u i=v j := (pow_left_inj₀ hp.le hq.le (by decide : 2≠0)).mp he
  dsimp [u,v] at eq
  have e : 4*(i:ℚ)+1=4*j+3 := by linarith
  have en : 4*i+1=4*j+3 := by exact_mod_cast e
  omega

private lemma squares_injective : Function.Injective (fun j => v j^2) := by
  intro i j h
  have pos (k : ℕ) : 0≤v k := by dsimp [v]; positivity
  have eq := (pow_left_inj₀ (pos i) (pos j) (by decide : 2≠0)).mp h
  simpa [v] using eq

theorem kernel_entry (i j : ℕ) :
    -HuchtKernel.c i j = row i*col j/(u i^2-v j^2) := by
  simp only [HuchtKernel.c_hucht,neg_neg,w_eq,row,col,u,v]

theorem kernel_weight (s : IndexSets) :
    squaredWeight (fun i j => ((-HuchtKernel.c i j : ℚ) : ℝ)) s = ENNReal.ofReal (weight s.1 s.2 : ℝ) := by
  by_cases h : s.1.card=s.2.card
  · let p : Minor := ⟨s,h⟩
    change squaredWeight _ p.val=_
    rw [squaredWeight_minor]
    apply congrArg ENNReal.ofReal
    have map : minor (fun i j => ((-HuchtKernel.c i j : ℚ) : ℝ)) p =
        (minor (fun i j => -HuchtKernel.c i j) p : ℚ) := by
      simp only [minor,Rat.cast_det]
      rfl
    have hr : (minor (fun i j => -HuchtKernel.c i j) p)^2=weight s.1 s.2 := by
      rw [weight,if_pos h]
      simpa only [kernel_entry] using HuchtCauchy.weighted_minor_sq
        (fun i => u i^2) (fun j => v j^2) row col squares_injective disjoint_squares p
    rw [map,← Rat.cast_pow,hr]
  · simp [squaredWeight,weight,h]

end HuchtWeight

end HuchtFileHuchtOfficialWeight

section HuchtFileHallNorm

open PowerSeries HuchtKernel
open scoped PowerSeries.WithPiTopology

namespace HuchtHall

theorem w_central (n : ℕ) : w n = (Nat.centralBinom n : ℚ)/4^n := by
  induction n with
  | zero => norm_num [w,Nat.centralBinom]
  | succ n ih =>
    have e := congrArg (fun a : ℕ => (a : ℚ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at e
    rw [w,ih,pow_succ]
    field_simp
    linear_combination 2*e.symm

/-- The contribution of 2r copies of part m to the Hall square of the
power-sum exponential. -/
theorem multiplicity_norm (m r : ℕ) (hm : 0 < m) :
    ((-1:ℚ)^r/((2*(m:ℚ))^r*r.factorial))^2 *
       ((m:ℚ)^(2*r)*(2*r).factorial) = w r := by
  rw [w_central,Nat.centralBinom_eq_two_mul_choose,two_mul r,Nat.cast_add_choose ℚ]
  rw [pow_add,mul_pow,div_pow]
  have s : ((-1:ℚ)^r)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [s]
  have t : (4:ℚ)^r = (2^r:ℚ)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [t]
  field_simp

noncomputable def gaussian : FPS := mk w

lemma gaussian_derivative : gaussian = -(C (2:ℚ)*derivative ℚ A) := by
  apply PowerSeries.ext
  intro n
  simp only [gaussian,coeff_mk,map_neg,coeff_C_mul,coeff_derivative,A,a]
  field_simp

lemma gaussian_inverse : gaussian*A = 1 := by
  have e := congrArg (derivative ℚ) A_squared
  rw [pow_two,(derivative ℚ).leibniz] at e
  simp only [smul_eq_mul,map_sub,PowerSeries.derivative_one,PowerSeries.derivative_X] at e
  rw [gaussian_derivative,show C (2:ℚ) = (2:FPS) by exact map_ofNat _ 2]
  linear_combination -e

lemma gaussian_squared : gaussian^2 = (mk 1 : FPS) := by
  have h := mk_one_mul_one_sub_eq_one ℚ
  apply mul_right_cancel₀ (b := (1:FPS)-X) (by
    intro eq
    have := congrArg (coeff 0) eq
    simp at this)
  rw [h,← A_squared,← mul_pow,gaussian_inverse,one_pow]

/-- In the graded topology the factor for part m is precisely substitution
of X^m in the multiplicity series. -/
lemma expanded_factor (f : ℕ → ℚ) (hf : f 0 = 1) (m : ℕ) (hm : 0 < m) :
    expand m hm.ne' (mk f) =
      1 + ∑' j : ℕ, f (j+1) • (X:FPS)^(m*(j+1)) := by
  have hsum : HasSum (fun j : ℕ => f j • (X:FPS)^(m*j)) (expand m hm.ne' (mk f)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    simp only [map_smul,coeff_X_pow,smul_eq_mul,mul_ite,mul_one,mul_zero,coeff_expand,coeff_mk]
    by_cases d : m ∣ n
    · obtain ⟨k,rfl⟩ := d
      have eq : (fun i : ℕ => if k=i then f i else 0) = (fun i => if i=k then f k else 0) := by
        funext i
        by_cases hi : i = k
        · simp [hi]
        · simp [hi,Ne.symm hi]
      simpa [hm.ne',Nat.mul_div_cancel_left _ hm,eq] using
        (hasSum_ite_eq k (f k) (SummationFilter.unconditional ℕ))
    · have hn (j : ℕ) : n ≠ m*j := fun e => d ⟨j,e⟩
      simp [d,hn]
  rw [← hsum.tsum_eq,hsum.summable.tsum_eq_zero_add]
  simp [hf]

theorem gaussian_partition_square :
    (Nat.Partition.genFun (fun _ r => w r))^2 =
      Nat.Partition.genFun (fun _ _ => (1:ℚ)) := by
  have h := Nat.Partition.hasProd_genFun (fun _ r => w r)
  have h' := Nat.Partition.hasProd_genFun (fun _ _ => (1:ℚ))
  apply (h.pow 2).unique
  convert h' using 1
  funext i
  rw [← expanded_factor w (by rfl) (i+1) (by omega),
      ← expanded_factor (fun _ => (1:ℚ)) rfl (i+1) (by omega),←map_pow]
  exact congrArg (expand (i+1) (by omega)) gaussian_squared

theorem gaussian_square_coeff (n : ℕ) :
    coeff n ((Nat.Partition.genFun (fun _ r => w r))^2) =
      (Fintype.card (Nat.Partition n) : ℚ) := by
  rw [gaussian_partition_square,Nat.Partition.coeff_genFun]
  simp [Finsupp.prod]

end HuchtHall

end HuchtFileHallNorm

section HuchtFileEulerProduct

open Filter Finset PowerSeries Topology
open scoped PowerSeries.WithPiTopology

namespace HuchtEulerProduct

private noncomputable def factor (k : ℕ) : ℕ⟦X⟧ :=
  1 + ∑' j : ℕ, (X : ℕ⟦X⟧)^((k+1)*(j+1))

private lemma coeff_factor (k n : ℕ) :
    coeff n (factor k) = if (k+1) ∣ n then 1 else 0 := by
  have hs : Summable (fun j : ℕ => (X : ℕ⟦X⟧)^((k+1)*(j+1))) := by
    simpa [PowerSeries.smul_eq_C_mul] using Nat.Partition.summable_genFun_term (fun _ _ => (1 : ℕ)) k
  rw [factor, map_add, hs.map_tsum _ (WithPiTopology.continuous_coeff _ _)]
  simp only [coeff_one, coeff_X_pow]
  by_cases h0 : n = 0
  · subst n
    simp
  rw [if_neg h0, zero_add]
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by rintro rfl; simp at h0)
    rw [tsum_eq_single j]
    · simp
    · intro l hl
      simp [Ne.symm hl]
  · have h (j : ℕ) : n ≠ (k+1)*(j+1) := fun e => hd ⟨j+1,e⟩
    simp [h]

private noncomputable def weighted (t : ℝ) (P : ℕ⟦X⟧) (n : ℕ) : ℝ := ((coeff (R := ℕ) n P : ℕ) : ℝ)*t^n

private lemma eval_one (t : ℝ) : HasSum (weighted t 1) 1 := by
  convert! hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
  ext n
  by_cases h : n = 0 <;> simp [weighted, h]

private lemma eval_factor (k : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasSum (weighted t (factor k)) (1-t^(k+1))⁻¹ := by
  have hi : Function.Injective (fun j : ℕ => (k+1)*j) := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
  apply (hi.hasSum_iff ?_).mp
  · simpa [Function.comp_def, weighted, coeff_factor, pow_mul] using
      hasSum_geometric_of_lt_one (pow_nonneg ht.le (k+1)) (pow_lt_one₀ ht.le ht' (by omega : k+1 ≠ 0))
  · intro n hn
    have hd : ¬ (k+1) ∣ n := by
      rintro ⟨j, rfl⟩
      exact hn ⟨j,rfl⟩
    simp [weighted, coeff_factor, hd]

private lemma eval_mul {t x y : ℝ} {A B : ℕ⟦X⟧}
    (ha : HasSum (weighted t A) x) (hb : HasSum (weighted t B) y) :
    HasSum (weighted t (A*B)) (x*y) := by
  have hab := summable_mul_of_summable_norm ha.summable.norm hb.summable.norm
  have hc := (summable_sum_mul_antidiagonal_of_summable_mul hab).hasSum
  rw [← ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hab,
    ha.tsum_eq, hb.tsum_eq] at hc
  convert! hc using 1
  ext n
  simp only [weighted, coeff_mul, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : p.1 + p.2 = n := by simpa using hp
  rw [← hn, pow_add]
  ring

private noncomputable def partialSeries (N : ℕ) : ℕ⟦X⟧ :=
  ∏ k ∈ range N, factor k

private lemma eval_partial {t : ℝ} (ht : 0 < t) (ht' : t < 1) (N : ℕ) :
    HasSum (weighted t (partialSeries N)) (∏ k ∈ range N, (1-t^(k+1))⁻¹) := by
  induction N with
  | zero => simpa [partialSeries] using eval_one t
  | succ N ih =>
    simpa only [partialSeries, prod_range_succ] using eval_mul ih (eval_factor N ht ht')

private lemma partial_limit {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun N => ∏ k ∈ range N, (1-t^(k+1))⁻¹) atTop
      (𝓝 ((∏' k : ℕ, (1-t^(k+1)))⁻¹)) := by
  have hs : Summable (fun k : ℕ => -t^(k+1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one ht.le ht')).neg
  have hl : Summable (fun k : ℕ => Real.log (1-t^(k+1))) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs
  have hpos (k : ℕ) : 0 < 1-t^(k+1) := by
    exact sub_pos.mpr (pow_lt_one₀ ht.le ht' (by omega))
  have hp := Real.hasProd_of_hasSum_log hpos hl.hasSum
  simpa only [hp.tprod_eq, Finset.prod_inv_distrib] using
    hp.tendsto_prod_nat.inv₀ (Real.exp_ne_zero _)

private lemma coefficient_limit (n : ℕ) :
    Tendsto (fun N => coeff n (partialSeries N)) atTop (𝓝 (Fintype.card (Nat.Partition n))) := by
  have hp : HasProd factor (Nat.Partition.genFun (fun _ _ => (1 : ℕ))) := by
    change HasProd (fun k : ℕ => 1 + ∑' j : ℕ, (X : ℕ⟦X⟧)^((k+1)*(j+1))) _
    simpa [PowerSeries.smul_eq_C_mul] using Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℕ))
  have hc := (WithPiTopology.continuous_coeff ℕ n).continuousAt.tendsto.comp hp.tendsto_prod_nat
  simpa [partialSeries, Nat.Partition.coeff_genFun, Finsupp.prod] using hc

theorem euler_partition_product (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ)*t^n)
      ((∏' k : ℕ, (1-t^(k+1)))⁻¹) := by
  obtain ⟨r, htr, hr1⟩ := exists_between ht'
  have hr := ht.trans htr
  obtain ⟨C, hC⟩ := (partial_limit hr hr1).bddAbove_range
  have ratio : 0 ≤ t/r := div_nonneg ht.le hr.le
  have hs := (summable_geometric_of_lt_one ratio ((div_lt_one hr).mpr htr)).mul_left C
  have hb (N n : ℕ) : ‖weighted t (partialSeries N) n‖ ≤ C*(t/r)^n := by
    have eval := eval_partial hr hr1 N
    have hcoeff := eval.summable.le_tsum n (fun j _ => by dsimp [weighted]; positivity)
    rw [eval.tsum_eq] at hcoeff
    have hle := hcoeff.trans (hC ⟨N,rfl⟩)
    rw [Real.norm_of_nonneg (show 0 ≤ weighted t (partialSeries N) n by dsimp [weighted]; positivity)]
    calc
      weighted t (partialSeries N) n = weighted r (partialSeries N) n * (t/r)^n := by
        simp only [weighted, div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (pow_nonneg ratio n)
  have htend (n : ℕ) : Tendsto (fun N => weighted t (partialSeries N) n) atTop
      (𝓝 ((Fintype.card (Nat.Partition n) : ℝ)*t^n)) := by
    exact ((continuous_of_discreteTopology (f := fun j : ℕ => (j : ℝ))).continuousAt.tendsto.comp
      (coefficient_limit n)).mul_const _
  have hg := hs.of_norm_bounded (fun n => le_of_tendsto (tendsto_norm.comp (htend n))
    (Eventually.of_forall (fun N => hb N n)))
  have hlim := tendsto_tsum_of_dominated_convergence hs htend (Eventually.of_forall hb)
  have heq := fun N => (eval_partial ht ht' N).tsum_eq
  simp_rw [heq] at hlim
  exact hg.hasSum_iff.mpr (tendsto_nhds_unique hlim (partial_limit ht ht'))

end HuchtEulerProduct

end HuchtFileEulerProduct

section HuchtFileOMAReductions_R_mo_325886_R1_H3_R1

-- (The merged reduction reductions/mo-325886.R1.H3.R1.lean, inlined byte-identically at this point of the parent, is imported instead.)

end HuchtFileOMAReductions_R_mo_325886_R1_H3_R1

section HuchtFileHuchtSpectral

/-! Reindex the partition-pair norm by the two integer degrees and convert it
to a rational power-series convolution. This discharges the fourth-power H2
from the single spectral statement about each homogeneous Hall norm. -/
namespace HuchtSpectrum
open HuchtFrobenius HuchtKernel HuchtParity PowerSeries Finset
open scoped ENNReal

def Spectral : Prop := ∀ d : ℕ,
  (∑ p : Nat.Partition d, (baseCoefficient (le_refl d) p)^2) =
    if 2∣d then coeff (d/2) (Nat.Partition.genFun (fun _ r => HuchtKernel.w r)) else 0

private abbrev PairFiber (d : ℕ) := {p : AllPartitions×AllPartitions // p.1.1+p.2.1=d}
private abbrev SplitFiber (d : ℕ) := (k : antidiagonal d) ×
    (Nat.Partition k.val.1 × Nat.Partition k.val.2)

private def pairs (d : ℕ) : SplitFiber d ≃ PairFiber d where
  toFun := fun ⟨⟨⟨i,j⟩,h⟩,⟨p,q⟩⟩ => ⟨(⟨i,p⟩,⟨j,q⟩),mem_antidiagonal.mp h⟩
  invFun := fun ⟨⟨⟨i,p⟩,⟨j,q⟩⟩,h⟩ => ⟨⟨(i,j),mem_antidiagonal.mpr h⟩,(p,q)⟩
  left_inv := by rintro ⟨⟨⟨i,j⟩,h⟩,⟨p,q⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨i,p⟩,⟨j,q⟩⟩,h⟩; rfl

private noncomputable def normSeries : PowerSeries ℚ :=
  mk (fun d => ∑ p : Nat.Partition d,(baseCoefficient (le_refl d) p)^2)

private noncomputable def mass {d : ℕ} (p : Nat.Partition d) : ℝ≥0∞ :=
  ENNReal.ofReal (((baseCoefficient (le_refl d) p)^2 : ℚ) : ℝ)

private theorem sum_mass (d : ℕ) :
    (∑ p : Nat.Partition d,mass p)=ENNReal.ofReal ((coeff d normSeries : ℚ) : ℝ) := by
  simp only [normSeries,coeff_mk,mass,Rat.cast_sum,Rat.cast_pow]
  exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm

private lemma nonneg (d : ℕ) : 0≤((coeff d normSeries : ℚ) : ℝ) := by
  simp only [normSeries,coeff_mk,Rat.cast_sum,Rat.cast_pow]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

private theorem pair_mass (d : ℕ) :
    (∑' p : PairFiber d,mass p.val.1.2 * mass p.val.2.2) =
      ENNReal.ofReal ((coeff d (normSeries^2) : ℚ) : ℝ) := by
  rw [← (pairs d).tsum_eq (fun p => mass p.val.1.2*mass p.val.2.2)]
  change (∑' p : SplitFiber d,mass p.2.1*mass p.2.2)=_
  rw [ENNReal.tsum_sigma']
  have factor (k : antidiagonal d) : (∑' p : Nat.Partition k.val.1 × Nat.Partition k.val.2,
      mass p.1*mass p.2) = ENNReal.ofReal (((coeff k.val.1 normSeries)*(coeff k.val.2 normSeries) : ℚ) : ℝ) := by
    rw [tsum_fintype,Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← sum_mul,sum_mass,sum_mass,Rat.cast_mul,ENNReal.ofReal_mul (nonneg _)]
  simp only [factor,tsum_fintype]
  rw [pow_two,coeff_mul,Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg]
  · exact sum_coe_sort (antidiagonal d) (fun k =>
      ENNReal.ofReal (((coeff k.1 normSeries)*(coeff k.2 normSeries) : ℚ) : ℝ))
  · intro i _
    simpa only [Rat.cast_mul] using mul_nonneg (nonneg i.1) (nonneg i.2)

theorem h2_of_spectral (hs : Spectral) : OMA.R_mo_325886_R1_H3_R1.H2 := by
  have hh : normSeries = expand 2 (by decide) (Nat.Partition.genFun (fun _ r => HuchtKernel.w r)) := by
    apply PowerSeries.ext
    intro d
    rw [coeff_expand]
    simpa only [normSeries,coeff_mk] using hs d
  obtain ⟨G,hg⟩ := original_exists
  intro n
  have hf := coefficient_fourth_fiber n hg
  simp only [HuchtWeight.kernel_weight] at hf
  refine hf.symm.trans ?_
  change (∑' p : PairFiber (2*n),mass p.val.1.2*mass p.val.2.2)=_
  rw [pair_mass,hh,← map_pow,coeff_expand_mul,HuchtHall.gaussian_square_coeff]
  simp

theorem h3_of_spectral (hs : Spectral) : OMA.R_mo_325886_R1.H3 :=
  OMA.R_mo_325886_R1_H3_R1.main HuchtEulerProduct.euler_partition_product (h2_of_spectral hs)

end HuchtSpectrum

end HuchtFileHuchtSpectral

section HuchtFilePartitionExpansion

open PowerSeries Finset HuchtCycle

namespace HuchtCycle

noncomputable def scalarWeight {d : ℕ} (u : ℕ → ℚ) (p : Nat.Partition d) : ℚ :=
  ∏ k ∈ p.parts.toFinset, u k ^ (p.parts.count k) / (p.parts.count k).factorial

/-- Each coefficient factors as a scalar cycle-index weight times the product
of the selected power sums, with one factor per part. -/
theorem coeff_E_alphabet {R : Type*} [CommRing R] [Algebra ℚ R]
    (u : ℕ → ℚ) (v : ℕ → R) (d : ℕ) :
    coeff d (E (fun k => algebraMap ℚ R (u k)*v k)) =
      ∑ p : Nat.Partition d, algebraMap ℚ R (scalarWeight u p) * (p.parts.map v).prod := by
  rw [E,Nat.Partition.coeff_genFun]
  apply sum_congr rfl
  intro p _
  simp only [Finsupp.prod,Multiset.toFinsupp_support,Multiset.toFinsupp_apply,scalarWeight,
    map_prod,Finset.prod_multiset_map_count,←prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  simp only [weight,mul_pow,div_eq_mul_inv,map_mul,map_pow,one_mul]
  ring

end HuchtCycle

end HuchtFilePartitionExpansion

section HuchtFileDoubledPartitions

open Finset MvPolynomial CauchyPlancherel HuchtCycle HuchtKernel
namespace HuchtSpectral

/-- Doubling the multiplicity of every part doubles the partition's degree. -/
def twice {m : ℕ} (p : Nat.Partition m) : Nat.Partition (2*m) where
  parts := p.parts+p.parts
  parts_pos := by intro k hk; rcases Multiset.mem_add.mp hk with h|h <;> exact p.parts_pos h
  parts_sum := by rw [Multiset.sum_add,p.parts_sum,two_mul]

theorem twice_injective (m : ℕ) : Function.Injective (@twice m) := by
  intro p q eq
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro k
  have H := congrArg (fun l : Nat.Partition (2*m) => l.parts.count k) eq
  simp [twice] at H
  omega

noncomputable def u (k : ℕ) : ℚ := -1/(2*k)
noncomputable def amplitude {m : ℕ} (q : Nat.Partition (2*m)) : ℚ :=
  if h : ∃ p, twice p=q then scalarWeight u h.choose else 0

theorem amplitude_twice {m : ℕ} (p : Nat.Partition m) :
    amplitude (twice p) = scalarWeight u p := by
  unfold amplitude
  rw [dif_pos (show ∃ q, twice q=twice p from ⟨p,rfl⟩)]
  congr 1
  apply twice_injective
  exact Classical.choose_spec (show ∃ q, twice q=twice p from ⟨p,rfl⟩)

theorem amplitude_off {m : ℕ} {q : Nat.Partition (2*m)} (h : q ∉ Set.range (@twice m)) :
    amplitude q = 0 := dif_neg h

private lemma sum_range {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Nat.Partition (2*m) → R)
    (zero : ∀ q, q ∉ Set.range (@twice m) → f q = 0) :
    (∑ q, f q) = ∑ p : Nat.Partition m, f (twice p) := by
  classical
  calc
    _ = ∑ q ∈ univ.image (@twice m), f q := by
      apply (Finset.sum_subset (subset_univ _) ?_).symm
      intro q _ hq
      exact zero q (by simpa using hq)
    _ = _ := Finset.sum_image (fun _ _ _ _ h => twice_injective m h)

theorem norm_twice {m : ℕ} (p : Nat.Partition m) :
    (scalarWeight u p)^2 * zWeight (twice p) =
      ∏ k ∈ p.parts.toFinset, w (p.parts.count k) := by
  simp only [scalarWeight,zWeight,twice,Multiset.toFinset_add,Finset.union_self,Multiset.count_add,
    ←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have id := HuchtHall.multiplicity_norm k (p.parts.count k) (p.parts_pos (Multiset.mem_toFinset.mp hk))
  simpa only [u,div_pow,div_div,two_mul (p.parts.count k)] using id

theorem gaussian_spectral_norm (m : ℕ) :
    (∑ q : Nat.Partition (2*m), amplitude q ^2*zWeight q) =
    PowerSeries.coeff m (Nat.Partition.genFun (fun _ r => w r)) := by
  rw [sum_range (fun q : Nat.Partition (2*m) => amplitude q^2*zWeight q)
    (fun q h => by simp [amplitude_off h]),Nat.Partition.coeff_genFun]
  simp only [amplitude_twice,norm_twice,Finsupp.prod,Multiset.toFinsupp_support,Multiset.toFinsupp_apply]

/-- For any alphabet the doubled partition contributes the square of its power-sum monomial. -/
theorem gaussian_polynomial_sum (n m : ℕ) :
    (∑ q : Nat.Partition (2*m), C (amplitude q)*powerSumProduct n q.parts) =
    PowerSeries.coeff m (E (fun k => algebraMap ℚ (P n) (u k)*(powerSum n k)^2)) := by
  rw [sum_range (fun q : Nat.Partition (2*m) => C (amplitude q)*powerSumProduct n q.parts)
        (fun q h => by simp [amplitude_off h]),coeff_E_alphabet]
  apply Finset.sum_congr rfl
  intro p _
  rw [amplitude_twice]
  change C (scalarWeight u p) * _ = C (scalarWeight u p) * _
  congr 1
  simp [powerSumProduct,twice,←pow_two,Multiset.prod_map_pow]

end HuchtSpectral

end HuchtFileDoubledPartitions

section HuchtFileGeometricAlternant

open Matrix MvPolynomial Equiv Finset
namespace CauchyPlancherel

noncomputable def geometric {n : ℕ} (i j : Fin n) : PowerSeries (Two n) :=
  PowerSeries.mk fun k => tensor ((X i)^k) ((X j)^k)

noncomputable def geometricMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (PowerSeries (Two n)) :=
  Matrix.of geometric

noncomputable def extract {n : ℕ} (e f : Fin n → ℕ) (r : ℕ) :
    PowerSeries (Two n) →+ ℚ :=
  (lcoeff ℚ (degreeVector f)).toAddMonoidHom.comp
    ((lcoeff (P n) (degreeVector e)).toAddMonoidHom.comp (PowerSeries.coeff r).toAddMonoidHom)

private theorem tensor_prod {n : ℕ} (a b : Fin n → P n) :
    (∏ i, tensor (a i) (b i)) = tensor (∏ i, a i) (∏ i, b i) := by
  simp [tensor,Finset.prod_mul_distrib]

private theorem coeff_perm {n : ℕ} (e v : Fin n → ℕ) (σ : Perm (Fin n)) :
    coeff (degreeVector e) (∏ j, (X (σ j) : P n)^v j) =
      if ∀ j, e (σ j) = v j then 1 else 0 := by
  classical
  have reindex : (∏ j, (X (σ j) : P n)^v j) = ∏ j, (X j : P n)^v (σ.symm j) := by
    simpa using Equiv.prod_comp σ (fun j => (X j : P n)^v (σ.symm j))
  rw [reindex,coeff_prod_X_pow]
  congr 1; apply propext
  constructor
  · intro h j
    simpa [degreeVector] using DFunLike.congr_fun h (σ j)
  · intro h; ext j
    simpa [degreeVector] using h (σ.symm j)

private theorem mixed_monomials {n : ℕ} (e f : Fin n → ℕ) (σ : Perm (Fin n)) (v : Fin n →₀ ℕ) :
    mixed (degreeVector e) (degreeVector f)
      (∏ j, tensor ((X (σ j) : P n)^(v j)) ((X j : P n) ^ (v j))) =
    (if ∀ j, e (σ j) = v j then 1 else 0) * (if degreeVector f = v then 1 else 0) := by
  classical
  rw [tensor_prod,mixed_tensor,coeff_perm]
  have h := coeff_perm f (fun j => v j) (1 : Perm (Fin n))
  have vEq : (∀ j, f j = v j) ↔ degreeVector f = v := by
    constructor
    · intro h; ext j; exact h j
    · intro h j; exact DFunLike.congr_fun h j
  simpa only [Perm.one_apply,vEq] using congrArg (fun q : ℚ =>
    (if ∀ j, e (σ j)=v j then 1 else 0)*q) h

theorem extract_permutation {n : ℕ} (e f : Fin n → ℕ) (σ : Perm (Fin n)) :
    extract e f (∑ j, f j) (∏ j, geometric (σ j) j) =
      if ∀ j, e (σ j) = f j then 1 else 0 := by
  classical
  change mixed (degreeVector e) (degreeVector f) (PowerSeries.coeff (∑ j, f j) (∏ j, geometric (σ j) j)) = _
  rw [PowerSeries.coeff_prod]
  simp only [geometric,PowerSeries.coeff_mk]
  have split (s : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → Two n) :
      mixed (degreeVector e) (degreeVector f) (∑ v ∈ s, b v) =
      ∑ v ∈ s, mixed (degreeVector e) (degreeVector f) (b v) := by simp [mixed,coeff_sum]
  rw [split]
  simp_rw [mixed_monomials]
  rw [Finset.sum_eq_single (degreeVector f)]
  · simp [degreeVector]
  · intro v _ ne
    simp [Ne.symm ne]
  · intro hx
    exfalso
    apply hx
    simp [Finset.mem_finsuppAntidiag,degreeVector]

/-- Extracting a pair of ordered monomials from the finite geometric determinant yields the
Kronecker delta. The t-degree is recorded by the source exponent tuple. -/
theorem geometric_det_delta {n : ℕ} (e f : Fin n → ℕ) (em : StrictMono e) (fm : StrictMono f) :
    extract e f (∑ i, f i) (geometricMatrix n).det = if e=f then 1 else 0 := by
  classical
  rw [Matrix.det_apply,map_sum]
  have signmap (σ : Perm (Fin n)) (p : PowerSeries (Two n)) :
      extract e f (∑ i, f i) (Perm.sign σ • p) = Perm.sign σ • extract e f (∑ i, f i) p := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  simp only [geometricMatrix,Matrix.of_apply,signmap,extract_permutation]
  have mono (σ : Perm (Fin n)) (h : ∀ j, e (σ j)=f j) : σ=1 := by
    have hm : StrictMono σ := fun i j ij => em.lt_iff_lt.mp (by rw [h,h]; exact fm ij)
    exact Equiv.ext fun j => hm.apply_eq
  rw [Finset.sum_eq_single (1 : Perm (Fin n))]
  · by_cases q : e=f
    · subst f; simp
    · have h : ¬∀ j, e j=f j := fun h => q (funext h)
      simp [q,h]
  · intro σ _ ns
    rw [if_neg (fun h => ns (mono σ h)),smul_zero]
  · simp

/-- The geometric matrix entries are literal inverses of 1−t·x_i y_j. -/
theorem geometric_mul {n : ℕ} (i j : Fin n) :
    (1-PowerSeries.X*PowerSeries.C (tensor (X i) (X j)))*geometric i j = 1 := by
  apply PowerSeries.ext
  intro k
  rw [sub_mul,one_mul, mul_assoc,map_sub]
  cases k with
  | zero => simp [geometric,tensor]
  | succ k =>
    simp [geometric,pow_succ,←tensor_mul,mul_comm]

end CauchyPlancherel

end HuchtFileGeometricAlternant

section HuchtFileGeometricGram

open MvPolynomial Matrix
namespace CauchyPlancherel

def stair (n : ℕ) := ∑ i : Fin n, i.val
noncomputable def geometricProduct (n : ℕ) : PowerSeries (Two n) := ∏ i : Fin n, ∏ j : Fin n, geometric i j

theorem exponent_sum {d n : ℕ} (hn : d≤n) (p : Nat.Partition d) :
    ∑ i, exponent hn p i = d+stair n := by
  let m := p.parts + Multiset.replicate (n-p.parts.card) 0
  let l := m.sort (· ≤ ·)
  have b : p.parts.card ≤ d := by
    have aux (s : Multiset ℕ) (h : ∀ k∈s,0<k) : s.card ≤ s.sum := by
      induction s using Multiset.induction with
      | empty => simp
      | cons k s ih =>
        have hp := h k (by simp)
        have hh := ih (fun j hj => h j (by simp [hj]))
        simp only [Multiset.card_cons,Multiset.sum_cons]; omega
    exact (aux _ (fun _ h => p.parts_pos h)).trans_eq p.parts_sum
  have len : l.length = n := by
    simp only [l,Multiset.length_sort,m,Multiset.card_add,Multiset.card_replicate]; omega
  let part (i : Fin n) := l.get (i.cast len.symm)
  have eq (i : Fin n) : exponent hn p i = i.val + part i := rfl
  have listEq : List.ofFn part = l := by
    apply List.ext_get
    · simp [len]
    · intro i h1 h2
      simp [part]
  have total : (∑ i,part i) = d := by
    rw [←Fin.sum_ofFn,listEq]
    change l.sum = d
    have sm := congrArg Multiset.sum (Multiset.sort_eq (s:=m) (r:=((· ≤ ·) : ℕ → ℕ → Prop)))
    calc
      l.sum = (↑l : Multiset ℕ).sum := by simp
      _ = m.sum := sm
      _ = d := by simp [m,p.parts_sum]
  simp [eq,Finset.sum_add_distrib,total,stair,Nat.add_comm]

/-- Only the degree-d power-sum expansion of the geometric product and the multiplicative
Cauchy determinant are needed for the Hall norm. A Schur Cauchy identity is unnecessary. -/
theorem norm_from_geometric {d n : ℕ} (hn : d≤n)
    (determinant : (geometricMatrix n).det = PowerSeries.X^(stair n) *
      (PowerSeries.C (tensor (alternant Fin.val) (alternant Fin.val)) * geometricProduct n))
    (powers : PowerSeries.coeff d (geometricProduct n) =
      ∑ p : Nat.Partition d, (C (C ((zWeight p)⁻¹)) : Two n)*
        tensor (powerSumProduct n p.parts) (powerSumProduct n p.parts))
    (a : Nat.Partition d → ℚ) :
    (∑ l, (coeff (degreeVector (exponent hn l))
      (alternant Fin.val * ∑ m, C (a m)*powerSumProduct n m.parts))^2) =
      ∑ l, (a l)^2*zWeight l := by
  classical
  let v (l : Nat.Partition d) := degreeVector (exponent hn l)
  let Δ : P n := alternant Fin.val
  let Q (l : Nat.Partition d) := Δ*powerSumProduct n l.parts
  let K : Matrix (Nat.Partition d) (Nat.Partition d) ℚ := fun l m => coeff (v l) (Q m)
  have h (l m : Nat.Partition d) := geometric_det_delta (exponent hn l) (exponent hn m)
    (exponent_strict hn l) (exponent_strict hn m)
  have gram : K * diagonal (fun p => (zWeight p)⁻¹) * K.transpose = 1 := by
    ext l m
    have e := h l m
    rw [exponent_sum,determinant] at e
    change mixed (v l) (v m) (PowerSeries.coeff (d+stair n)
      (PowerSeries.X^(stair n) * (PowerSeries.C (tensor Δ Δ)*geometricProduct n))) = _ at e
    rw [PowerSeries.coeff_X_pow_mul,PowerSeries.coeff_C_mul,powers,Finset.mul_sum] at e
    have expand (p : Nat.Partition d) :
        tensor Δ Δ * (C (C ((zWeight p)⁻¹))*tensor (powerSumProduct n p.parts) (powerSumProduct n p.parts)) =
        C (C ((zWeight p)⁻¹))*tensor (Q p) (Q p) := by rw [mul_left_comm,←tensor_mul]
    simp_rw [expand] at e
    rw [mixed_weighted_sum] at e
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.one_apply]
    simpa only [K,(exponent_injective hn).eq_iff,mul_assoc,mul_left_comm] using e
  have picked (l : Nat.Partition d) : coeff (v l) (Δ*∑ m, C (a m)*powerSumProduct n m.parts) = K.mulVec a l := by
    simp only [Finset.mul_sum,mul_left_comm Δ,coeff_sum,coeff_C_mul,K,Q,Matrix.mulVec,dotProduct]
    simp [mul_comm]
  change (∑ l, (coeff (v l) (Δ*∑ m, C (a m)*powerSumProduct n m.parts))^2) = _
  simpa only [picked] using norm_of_gram K zWeight zWeight_ne gram a

end CauchyPlancherel

end HuchtFileGeometricGram

section HuchtFileCauchyPower

open MvPolynomial Finset HuchtCycle

namespace CauchyPlancherel

private noncomputable def letter {n : ℕ} (z : Fin n × Fin n) : Two n := tensor (X z.1) (X z.2)

private lemma sum_letter (n k : ℕ) :
    (∑ z : Fin n × Fin n, (letter z)^k) = tensor (powerSum n k) (powerSum n k) := by
  simp only [Fintype.sum_prod_type,letter,tensor,powerSum,map_sum,map_pow,mul_pow,sum_mul,mul_sum]
  rw [Finset.sum_comm]

private lemma inv_denominator (n : ℕ) :
    geometricProduct n * ∏ z : Fin n × Fin n, (1-PowerSeries.C (letter z)*PowerSeries.X) = 1 := by
  rw [Fintype.prod_prod_type]
  unfold geometricProduct
  rw [←prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [←prod_mul_distrib]
  apply prod_eq_one
  intro j _
  simpa [letter,mul_comm] using geometric_mul i j

private lemma zWeight_scalar {d : ℕ} (p : Nat.Partition d) :
    scalarWeight (fun k => (k:ℚ)⁻¹) p = (zWeight p)⁻¹ := by
  unfold scalarWeight zWeight
  rw [←Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro k _
  simp [div_eq_mul_inv,mul_comm]

private lemma tensor_part_prod (n : ℕ) (p : Multiset ℕ) :
    (p.map (fun k => tensor (powerSum n k) (powerSum n k))).prod =
      tensor (powerSumProduct n p) (powerSumProduct n p) := by
  induction p using Multiset.induction_on with
  | empty => simp [powerSumProduct,tensor]
  | cons k p ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,ih,powerSumProduct,←tensor_mul]

theorem geometric_power_coeff (d n : ℕ) :
    PowerSeries.coeff d (geometricProduct n) =
      ∑ p : Nat.Partition d, (C (C ((zWeight p)⁻¹)) : Two n)*
        tensor (powerSumProduct n p.parts) (powerSumProduct n p.parts) := by
  let u := fun k : ℕ => (k:ℚ)⁻¹
  let v := fun k => tensor (powerSum n k) (powerSum n k)
  have prodEq : geometricProduct n = E (fun k => algebraMap ℚ (Two n) (u k)*v k) := by
    have lhs := inv_denominator n
    have rhs := reciprocal_product (univ : Finset (Fin n × Fin n)) (@letter n)
    have param (k : ℕ) : -((∑ z : Fin n × Fin n, (letter z)^k)*negRecip k) =
        algebraMap ℚ (Two n) (u k)*v k := by
      rw [sum_letter]; simp [u,v,negRecip,mul_comm]; ring
    simp_rw [param] at rhs
    exact left_inv_eq_right_inv lhs (by rw [mul_comm]; exact rhs)
  rw [prodEq,coeff_E_alphabet]
  apply sum_congr rfl
  intro p _
  rw [show scalarWeight u p = _ from zWeight_scalar p]
  change C (C ((zWeight p)⁻¹)) * _ = _
  rw [show (p.parts.map v).prod = _ from tensor_part_prod n p.parts]

end CauchyPlancherel

end HuchtFileCauchyPower

section HuchtFileMultiplicativeTransfer

open MvPolynomial Matrix
namespace CauchyPlancherel

/-- Denominator-cleared multiplicative Cauchy double alternant over a field. -/
def MultiplicativeFormula (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ x y : Fin n → K, Function.Injective y → (∀ j, y j ≠ 0) → (∀ i j, 1-x i*y j ≠ 0) →
    (∏ i, ∏ j, (1-x i*y j))*(Matrix.of (fun i j => (1-x i*y j)⁻¹)).det =
      (Matrix.vandermonde x).det * (Matrix.vandermonde y).det

private theorem vmap {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}
    (f : A →+* B) (v : Fin n → A) :
    (vandermonde (fun i => f (v i))).det = f (vandermonde v).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

private theorem vscale {A : Type*} [CommRing A] {n : ℕ} (t : A) (v : Fin n → A) :
    (vandermonde (fun i => t*v i)).det = t^(stair n)*(vandermonde v).det := by
  have eq : vandermonde (fun i => t*v i) = vandermonde v * diagonal (fun i : Fin n => t^i.val) := by
    ext i j; simp [Matrix.mul_diagonal,Matrix.vandermonde_apply,mul_pow,mul_comm]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum,mul_comm]
  rfl

theorem determinant_from_field {n : ℕ} (formula : MultiplicativeFormula (FractionRing (PowerSeries (Two n))) n) :
    (geometricMatrix n).det = PowerSeries.X^(stair n) *
      (PowerSeries.C (tensor (alternant Fin.val) (alternant Fin.val)) * geometricProduct n) := by
  let R := PowerSeries (Two n)
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  let a (i : Fin n) : R := PowerSeries.C (X i : Two n)
  let b (j : Fin n) : R := PowerSeries.C (MvPolynomial.C (X j : P n))
  let t := (PowerSeries.X : R)
  let den (i j : Fin n) := 1-(t*a i)*b j
  have unit (i j) : den i j * geometric i j = 1 := by
    simpa [den,t,a,b,tensor,mul_assoc] using geometric_mul i j
  have b_inj : Function.Injective b :=
    PowerSeries.C_injective.comp ((MvPolynomial.C_injective _ _).comp MvPolynomial.X_injective)
  have bn (j : Fin n) : b j ≠ 0 := by
    intro h
    apply MvPolynomial.X_ne_zero (R:=ℚ) j
    apply MvPolynomial.C_injective (Fin n) (P n)
    apply PowerSeries.C_injective
    simpa [b] using h
  have dn (i j) : den i j ≠ 0 := left_ne_zero_of_mul_eq_one (unit i j)
  have imageDen (i j) : 1-φ (t*a i)*φ (b j) = φ (den i j) := by simp [den]
  have e := formula (fun i => φ (t*a i)) (fun j => φ (b j)) (inj.comp b_inj)
    (fun j => (map_ne_zero_iff φ inj).mpr (bn j))
    (fun i j => imageDen i j ▸ (map_ne_zero_iff φ inj).mpr (dn i j))
  have inverses (i j) : (φ (den i j))⁻¹ = φ (geometric i j) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←map_mul,unit,map_one]
  simp_rw [imageDen,inverses] at e
  rw [vmap φ,vmap φ] at e
  have mapped : (Matrix.of fun i j => φ (geometric i j)).det = φ (geometricMatrix n).det := by
    rw [RingHom.map_det]; rfl
  rw [mapped] at e
  have ringEq : (∏ i, ∏ j, den i j)*(geometricMatrix n).det =
      (vandermonde (fun i => t*a i)).det*(vandermonde b).det := by
    apply inj
    simpa only [map_mul,map_prod] using e
  have allUnit : (∏ i, ∏ j, den i j) * geometricProduct n = 1 := by
    simp only [geometricProduct,←Finset.prod_mul_distrib,unit,Finset.prod_const_one]
  have det_a : (vandermonde a).det = PowerSeries.C (MvPolynomial.map MvPolynomial.C (alternant (n:=n) Fin.val)) := by
    have M := vmap (PowerSeries.C : Two n →+* R) (fun i : Fin n => (X i : Two n))
    rw [show (vandermonde a).det = _ from M]
    congr 1
    change (vandermonde _).det = (MvPolynomial.map (MvPolynomial.C : ℚ →+* P n)) (vandermonde (fun i : Fin n => (X i : P n))).det
    simpa using vmap (MvPolynomial.map (MvPolynomial.C : ℚ →+* P n)) (fun i : Fin n => (X i : P n))
  have det_b : (vandermonde b).det = PowerSeries.C (MvPolynomial.C (alternant (n:=n) Fin.val)) := by
    rw [show (vandermonde b).det = _ from vmap (PowerSeries.C : Two n →+* R)
      (fun j : Fin n => (MvPolynomial.C (X j : P n) : Two n))]
    congr 1
    exact vmap (MvPolynomial.C : P n →+* Two n) (fun i : Fin n => X i)
  rw [vscale,det_a,det_b] at ringEq
  change (geometricMatrix n).det = t^stair n*(PowerSeries.C _*geometricProduct n)
  rw [tensor,map_mul]
  linear_combination geometricProduct n * ringEq - (geometricMatrix n).det * allUnit

/-- The two-alphabet determinant identity in the precise degree-completed polynomial ring. -/
theorem geometric_determinant (n : ℕ) :
    (geometricMatrix n).det = PowerSeries.X^(stair n) *
      (PowerSeries.C (tensor (alternant Fin.val) (alternant Fin.val)) * geometricProduct n) :=
  determinant_from_field (fun x y hy hy0 hd => HuchtCauchy.multiplicative_cauchy x y hy hy0 hd)

/-- The finite-degree Hall norm now has only the elementary exponential formula for
the power sums as input. Every determinant and alternating coefficient has been evaluated. -/
theorem norm_from_power_product {d n : ℕ} (hn : d≤n)
    (powers : PowerSeries.coeff d (geometricProduct n) =
      ∑ p : Nat.Partition d, (C (C ((zWeight p)⁻¹)) : Two n)*
        tensor (powerSumProduct n p.parts) (powerSumProduct n p.parts))
    (a : Nat.Partition d → ℚ) :
    (∑ l, (coeff (degreeVector (exponent hn l))
      (alternant Fin.val * ∑ m, C (a m)*powerSumProduct n m.parts))^2) =
      ∑ l, (a l)^2*zWeight l :=
  norm_from_geometric hn (geometric_determinant n) powers a

end CauchyPlancherel

end HuchtFileMultiplicativeTransfer

section HuchtFileSpectralGaussian

open Finset MvPolynomial CauchyPlancherel HuchtCycle HuchtKernel
namespace HuchtSpectral

private theorem parameter_eq (n : ℕ) :
    (fun k => algebraMap ℚ (P n) (u k)*(powerSum n k)^2) =
      HuchtGaussian.gaussianParameter (X : Fin n → P n) := by
  funext k
  have q : u k = -(k:ℚ)⁻¹*(1/2:ℚ) := by simp [u,div_eq_mul_inv]
  rw [q,map_mul]
  change _ = (powerSum n k)^2 * algebraMap ℚ (P n) (-(k:ℚ)⁻¹) * algebraMap ℚ (P n) (1/2)
  ring

/-- The degree-2m power sum polynomial of the Gaussian in a finite alphabet. -/
theorem gaussian_polynomial (n m : ℕ) :
    (∑ q : Nat.Partition (2*m), C (amplitude q)*powerSumProduct n q.parts) =
      PowerSeries.coeff m (E (HuchtGaussian.gaussianParameter (X : Fin n → P n))) := by
  rw [← parameter_eq]
  exact gaussian_polynomial_sum n m

/-- Hall's norm of the Gaussian, with its monomial coefficients taken after
multiplication by the Vandermonde, in any alphabet in the stable range. -/
theorem spectral_gaussian (m n : ℕ) (hn : 2*m ≤ n) :
    (∑ l : Nat.Partition (2*m), (coeff (degreeVector (exponent hn l))
      (alternant Fin.val * PowerSeries.coeff m
        (E (HuchtGaussian.gaussianParameter (X : Fin n → P n)))))^2) =
      PowerSeries.coeff m (Nat.Partition.genFun (fun _ r => w r)) := by
  have h := norm_from_power_product hn (geometric_power_coeff _ _) (@amplitude m)
  rwa [gaussian_polynomial,gaussian_spectral_norm] at h

/-- The Gaussian alphabet has no odd component when graded by total degree in its letters. -/
theorem tau_odd (n m : ℕ) :
    PowerSeries.coeff (2*m+1) (PowerSeries.expand 2 (by decide)
      (E (HuchtGaussian.gaussianParameter (X : Fin n → P n)))) = 0 :=
  PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

end HuchtSpectral

end HuchtFileSpectralGaussian

section HuchtFileSpectralConclusion

open HuchtFrobenius HuchtGaussian HuchtCycle CauchyPlancherel HuchtKernel PowerSeries
namespace HuchtConclusion

theorem spectral : HuchtSpectrum.Spectral := by
  intro d
  by_cases hd : 2 ∣ d
  · obtain ⟨m,rfl⟩ := hd
    rw [if_pos (dvd_mul_right 2 m),Nat.mul_div_cancel_left m (by decide : 0<2)]
    calc
      _ = ∑ p : Nat.Partition (2*m), (MvPolynomial.coeff (degreeVector (exponent (le_refl (2*m)) p))
          (alternant (@Fin.val (2*m)) * coeff m (E (gaussianParameter (fun i : Fin (2*m) => (MvPolynomial.X i : P (2*m)))))))^2 := by
        exact Finset.sum_congr rfl fun p _ => gaussian_base_even (le_refl _) p
      _ = _ := HuchtSpectral.spectral_gaussian m (2*m) (le_refl _)
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨m,rfl⟩ : ∃ m, d=2*m+1 := ⟨d/2,by omega⟩
    rw [gaussian_base_odd]
    norm_num

end HuchtConclusion

end HuchtFileSpectralConclusion


-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
theorem OMA.solution : OMA.R_mo_325886_R1_H3_R1.H2 :=
  HuchtSpectrum.h2_of_spectral HuchtConclusion.spectral
