import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Exact H1 via one high-degree point and a symbolic pair-budget contradiction.
    Credit: @AmfixXx (Certyfikat). The general linear packing result is classical
    (Seymour, Combinatorica 2 (1982), 91-97). We use the special hypotheses of
    this card. Fisher transport adapted from @sanchan, accepted PR 24900.
    No finite enumeration is needed. -/

namespace CertyfikatE19

open Finset
open scoped Classical

/-- Two distinct blocks cannot contain the same two distinct points. -/
lemma no_two_common {n : ℕ} {K : Finset (Finset (Fin n))}
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K) (hAB : A ≠ B)
    {x y : Fin n} (hxy : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hxB : x ∈ B) (hyB : y ∈ B) : False := by
  have hsub : ({x,y} : Finset (Fin n)) ⊆ A ∩ B := by grind
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at hcard
  have hlin := linear A hA B hB hAB
  omega

/-- Every ordered pair of distinct points is counted by at most one block. -/
lemma ordered_pair_budget {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∑ A ∈ K, (A.card * A.card - A.card)) ≤ n*n-n := by
  classical
  have hdis : (K : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.offDiag) := by
    intro A hA B hB hAB
    change Disjoint A.offDiag B.offDiag
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨hxA,hyA,hxy⟩ := Finset.mem_offDiag.mp hpA
    obtain ⟨hxB,hyB,_⟩ := Finset.mem_offDiag.mp hpB
    exact no_two_common linear hA hB hAB hxy hxA hyA hxB hyB
  have hsub : K.biUnion (fun A => A.offDiag) ⊆ (Finset.univ : Finset (Fin n)).offDiag := by grind
  calc (∑ A ∈ K, (A.card * A.card - A.card))
      = ∑ A ∈ K, A.offDiag.card := by simp
    _ = (K.biUnion (fun A => A.offDiag)).card := (Finset.card_biUnion hdis).symm
    _ ≤ (Finset.univ : Finset (Fin n)).offDiag.card := Finset.card_le_card hsub
    _ = n*n-n := by simp

/-- The star through x has disjoint punctured blocks. -/
lemma punctured_star_disjoint {n : ℕ} (K : Finset (Finset (Fin n))) (x : Fin n)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ((K.filter (fun A => x ∈ A) : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun A => A.erase x) := by
  classical
  intro A hA B hB hAB
  obtain ⟨hAK,hxA⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
  obtain ⟨hBK,hxB⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
  change Disjoint (A.erase x) (B.erase x)
  rw [Finset.disjoint_left]
  intro y hyA hyB
  obtain ⟨hyx,hyA'⟩ := Finset.mem_erase.mp hyA
  obtain ⟨_,hyB'⟩ := Finset.mem_erase.mp hyB
  exact no_two_common linear hAK hBK hAB hyx.symm hxA hyA' hxB hyB'

/-- If A and B are disjoint and avoid x, every x-block must hit their union.
    Linearity makes these hits disjoint, hence degree(x) ≤ |A|+|B|. -/
lemma degree_le_disjoint_pair {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    {x : Fin n} {A B : Finset (Fin n)} (hAK : A ∈ K) (hBK : B ∈ K)
    (hAB : A ≠ B) (hdAB : Disjoint A B) (hxA : x ∉ A) (hxB : x ∉ B) :
    (K.filter (fun C => x ∈ C)).card ≤ A.card + B.card := by
  classical
  let F := K.filter (fun C => x ∈ C)
  let U := A ∪ B
  have hh : ∀ C ∈ F, (C ∩ U).Nonempty := by
    intro C hC
    obtain ⟨hCK,hxC⟩ := Finset.mem_filter.mp hC
    have hAC : A ≠ C := by grind
    have hBC : B ≠ C := by grind
    by_contra hn
    have hCU : Disjoint C U := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hCA : Disjoint C A := hCU.mono_right Finset.subset_union_left
    have hCB : Disjoint C B := hCU.mono_right Finset.subset_union_right
    exact OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.no_triangle_edge
      K tri hAK hBK hCK hAB hAC hBC hdAB hCA.symm hCB.symm
  have hdis : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun C => C ∩ U) := by
    intro C hC D hD hCD
    obtain ⟨hCK,hxC⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hC)
    obtain ⟨hDK,hxD⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hD)
    change Disjoint (C ∩ U) (D ∩ U)
    rw [Finset.disjoint_left]
    intro y hyC hyD
    obtain ⟨hyC',hyU⟩ := Finset.mem_inter.mp hyC
    obtain ⟨hyD',_⟩ := Finset.mem_inter.mp hyD
    have hxy : x ≠ y := by grind
    exact no_two_common linear hCK hDK hCD hxy hxC hyC' hxD hyD'
  have hsub : F.biUnion (fun C => C ∩ U) ⊆ U := by simp
  change F.card ≤ A.card+B.card
  calc F.card = ∑ _C ∈ F, 1 := by simp
    _ ≤ ∑ C ∈ F, (C ∩ U).card := Finset.sum_le_sum (fun C hC => Finset.card_pos.mpr (hh C hC))
    _ = (F.biUnion (fun C => C ∩ U)).card := (Finset.card_biUnion hdis).symm
    _ ≤ U.card := Finset.card_le_card hsub
    _ = A.card + B.card := Finset.card_union_of_disjoint hdAB

/-- Integer version of the ordered-pair budget, suitable for arithmetic certificates. -/
lemma ordered_pair_budget_int {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∑ A ∈ K, (A.card : ℤ)*((A.card : ℤ)-1)) ≤ (n : ℤ)*((n : ℤ)-1) := by
  have h := ordered_pair_budget K linear
  have hcast : ((↑(∑ A ∈ K, (A.card*A.card-A.card)) : ℤ)) ≤
      (↑(n*n-n) : ℤ) := by exact_mod_cast h
  have heq (a : ℕ) : (↑(a*a-a) : ℤ) = (a : ℤ)*((a : ℤ)-1) := by
    rw [Nat.cast_sub (Nat.le_mul_self a), Nat.cast_mul]
    ring
  rw [Nat.cast_sum, heq n] at hcast
  simpa only [heq] using hcast

/-- Cardinality cost of a family, with a higher lower bound for large blocks.
    The two incidence subproblems need only specialize this weighted budget. -/
lemma weighted_pair_budget {n r s m l : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hm : m ≤ K.card) (hl : l ≤ (K.filter (fun A => s ≤ A.card)).card) :
    (m : ℤ)*(r : ℤ)*((r : ℤ)-1) +
      (l : ℤ)*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
        (n : ℤ)*((n : ℤ)-1) := by
  classical
  let R : ℤ := (r : ℤ)*((r : ℤ)-1)
  let D : ℤ := (s : ℤ)*((s : ℤ)-1)-R
  let F := K.filter (fun A => s ≤ A.card)
  have hrI : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hrsI : (r : ℤ) ≤ (s : ℤ) := by exact_mod_cast hrs
  have hR : 0 ≤ R := by positivity
  have monotoneCost (a b : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) : a*(a-1) ≤ b*(b-1) := by nlinarith
  have hD : 0 ≤ D := by grind
  have hp : ∀ A ∈ K, R + (if s ≤ A.card then D else 0) ≤
      (A.card : ℤ)*((A.card : ℤ)-1) := by
    intro A hA
    by_cases h : s ≤ A.card
    · rw [if_pos h]
      dsimp [D,R]
      have hsI : (1 : ℤ) ≤ (s : ℤ) := by omega
      have hI : (s : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast h
      have hc := monotoneCost _ _ hsI hI
      linarith only [hc]
    · rw [if_neg h, add_zero]
      dsimp [R]
      have hI : (r : ℤ) ≤ (A.card : ℤ) := by grind
      exact monotoneCost _ _ hrI hI
  have hsum := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib] at hsum
  have hconst : (∑ _A ∈ K, R) = (K.card : ℤ)*R := by simp [nsmul_eq_mul]
  have hlarge : (∑ A ∈ K, if s ≤ A.card then D else 0) = (F.card : ℤ)*D := by
    rw [← Finset.sum_filter]
    simp [F]
  rw [hconst,hlarge] at hsum
  have hmI : (m : ℤ) ≤ (K.card : ℤ) := by exact_mod_cast hm
  have hlI : (l : ℤ) ≤ (F.card : ℤ) := by exact_mod_cast hl
  have hbudget := ordered_pair_budget_int K linear
  have hbound := add_le_add (mul_le_mul_of_nonneg_right hmI hR)
    (mul_le_mul_of_nonneg_right hlI hD)
  have htotal := hbound.trans (hsum.trans hbudget)
  simpa only [R,D,mul_assoc] using htotal

open Finset
open scoped Classical

/-- A star whose blocks have size at least r and avoid x consumes at least
    r-1 distinct points per block in the complement of {x,y}. -/
lemma common_point_budget {n r : ℕ} (F : Finset (Finset (Fin n)))
    {x y : Fin n} (hxy : x ≠ y)
    (avoid : ∀ A ∈ F, x ∉ A) (common : ∀ A ∈ F, y ∈ A)
    (size : ∀ A ∈ F, r ≤ A.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) :
    F.card * (r-1) ≤ n-2 := by
  classical
  have hdis : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase y) := by
    intro A hA B hB hAB
    change Disjoint (A.erase y) (B.erase y)
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨hzy,hzA'⟩ := Finset.mem_erase.mp hzA
    obtain ⟨_,hzB'⟩ := Finset.mem_erase.mp hzB
    exact no_two_common linear hA hB hAB hzy.symm (common A hA) hzA' (common B hB) hzB'
  have hsub : F.biUnion (fun A => A.erase y) ⊆ Finset.univ \ ({x,y} : Finset (Fin n)) := by grind
  calc F.card * (r-1) = ∑ _A ∈ F, (r-1) := by simp
    _ ≤ ∑ A ∈ F, (A.erase y).card := Finset.sum_le_sum (fun A hA => by
      have hs := size A hA
      rw [Finset.card_erase_of_mem (common A hA)]
      omega)
    _ = (F.biUnion (fun A => A.erase y)).card := (Finset.card_biUnion hdis).symm
    _ ≤ (Finset.univ \ ({x,y} : Finset (Fin n))).card := Finset.card_le_card hsub
    _ = n-2 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hxy]

/-- If an intersecting linear family has a block avoiding y, each member
    through y must hit that block at a distinct point. -/
lemma degree_le_avoiding_block {n : ℕ} (F : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    {y : Fin n} {B : Finset (Fin n)} (hB : B ∈ F) (hyB : y ∉ B) :
    (F.filter (fun A => y ∈ A)).card ≤ B.card := by
  classical
  let S := F.filter (fun A => y ∈ A)
  have hh : ∀ A ∈ S, (A ∩ B).Nonempty := by grind
  have hdis : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A ∩ B) := by
    intro A hA C hC hAC
    obtain ⟨hAF,hyA⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
    obtain ⟨hCF,hyC⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hC)
    change Disjoint (A ∩ B) (C ∩ B)
    rw [Finset.disjoint_left]
    intro z hzA hzC
    obtain ⟨hzA',hzB⟩ := Finset.mem_inter.mp hzA
    have hzC' := (Finset.mem_inter.mp hzC).1
    have hyz : y ≠ z := fun e => hyB (e.symm ▸ hzB)
    exact no_two_common linear hAF hCF hAC hyz hyA hzA' hyC hzC'
  have hsub : S.biUnion (fun A => A ∩ B) ⊆ B := by simp
  change S.card ≤ B.card
  calc S.card = ∑ _A ∈ S, 1 := by simp
    _ ≤ ∑ A ∈ S, (A ∩ B).card := Finset.sum_le_sum (fun A hA => Finset.card_pos.mpr (hh A hA))
    _ = (S.biUnion (fun A => A ∩ B)).card := (Finset.card_biUnion hdis).symm
    _ ≤ B.card := Finset.card_le_card hsub

/-- Intersecting family without a common point, bounded block size k. -/
lemma no_common_point_budget {n k : ℕ} (F : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    (size : ∀ A ∈ F, A.card ≤ k)
    (avoid : ∀ y : Fin n, ∃ B ∈ F, y ∉ B) :
    F.card ≤ 1+k*(k-1) := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨A,hA⟩ := h
    let S (y : Fin n) := (F.erase A).filter (fun B => y ∈ B)
    have hcover : F.erase A ⊆ A.biUnion S := by
      intro B hB
      obtain ⟨hBA,hBF⟩ := Finset.mem_erase.mp hB
      obtain ⟨y,hy⟩ := inter A hA B hBF hBA.symm
      grind
    have hstar : ∀ y ∈ A, (S y).card ≤ k-1 := by
      intro y hyA
      obtain ⟨B,hBF,hyB⟩ := avoid y
      have hd := (degree_le_avoiding_block F linear inter hBF hyB).trans (size B hBF)
      have heq : S y = (F.filter (fun C => y ∈ C)).erase A := by aesop
      grind
    have hc : (F.erase A).card ≤ k*(k-1) := by
      calc (F.erase A).card ≤ (A.biUnion S).card := Finset.card_le_card hcover
        _ ≤ ∑ y ∈ A, (S y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ A, (k-1) := Finset.sum_le_sum hstar
        _ = A.card*(k-1) := by simp
        _ ≤ k*(k-1) := Nat.mul_le_mul_right _ (size A hA)
    have htotal := Finset.card_erase_add_one hA
    omega
  · aesop

/-- Combine the common-point and no-common-point branches, without Fisher. -/
lemma small_family_elementary_bound {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (x : Fin n) (hr : 2 ≤ r)
    (avoid : ∀ A ∈ F, x ∉ A)
    (lo : ∀ A ∈ F, r ≤ A.card) (hi : ∀ A ∈ F, A.card ≤ k)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) :
    F.card ≤ max ((n-2)/(r-1)) (k*(k-1)+1) := by
  classical
  by_cases hF : F.Nonempty
  · by_cases h : ∃ y : Fin n, ∀ A ∈ F, y ∈ A
    · obtain ⟨y,hy⟩ := h
      obtain ⟨A,hA⟩ := hF
      have hxy : x ≠ y := fun e => avoid A hA (e.symm ▸ hy A hA)
      have hb := common_point_budget F hxy avoid hy lo linear
      exact ((Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mpr hb).trans (le_max_left _ _)
    · push_neg at h
      have hb := no_common_point_budget F linear inter hi h
      exact (by omega : F.card ≤ k*(k-1)+1).trans (le_max_right _ _)
  · aesop

open Finset
open scoped Classical

lemma fisher_in_complement {n : ℕ} (F : Finset (Finset (Fin n))) (E : Finset (Fin n))
    (avoid : ∀ A ∈ F, Disjoint E A)
    (size : ∀ A ∈ F, 2 ≤ A.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) :
    F.card ≤ n-E.card := by
  classical
  let Comp : Finset (Fin n) := Finset.univ \ E
  have hComp : Fintype.card {v : Fin n // v ∈ Comp} = n-E.card := by aesop
  let e : {v : Fin n // v ∈ Comp} ≃ Fin (n-E.card) := Fintype.equivFinOfCardEq hComp
  let phi : Finset (Fin n) → Finset (Fin (n-E.card)) :=
    fun A => Finset.univ.filter (fun u : Fin (n-E.card) => (e.symm u).1 ∈ A)
  have hsubComp : ∀ A ∈ F, A ⊆ Comp := by
    intro A hA v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
      fun hvE => Finset.disjoint_left.mp (avoid A hA) hvE hv⟩
  have hphi_card : ∀ A ⊆ Comp, (phi A).card = A.card := by
    intro A hA
    refine Finset.card_bij (fun u _ => (e.symm u).1) ?_ ?_ ?_
    · grind
    · simp
    · intro v hv
      refine ⟨e ⟨v,hA hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> simp [hv]
  have hphi_inter : ∀ A B : Finset (Fin n), phi (A ∩ B) = phi A ∩ phi B := by grind
  have hphi_inj : Set.InjOn phi (F : Set (Finset (Fin n))) := by
    intro A hA B hB hEq
    ext v
    constructor
    · intro hvA
      have hvC := hsubComp A hA hvA
      have hu : e ⟨v,hvC⟩ ∈ phi A := by simp [phi,hvA]
      rw [hEq] at hu
      simpa [phi] using hu
    · intro hvB
      have hvC := hsubComp B hB hvB
      have hu : e ⟨v,hvC⟩ ∈ phi B := by simp [phi,hvB]
      rw [← hEq] at hu
      simpa [phi] using hu
  have hFisher : (F.image phi).card ≤ n-E.card := by
    apply E19FiveFisher.fisher_bound (F.image phi)
    · grind
    · intro X hX Y hY hXY
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hY
      have hAB : A ≠ B := fun h => hXY (congrArg phi h)
      rw [← hphi_inter, hphi_card (A ∩ B) (Finset.inter_subset_left.trans (hsubComp A hA))]
      exact linear A hA B hB hAB
    · intro X hX Y hY hXY
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hY
      have hAB : A ≠ B := fun h => hXY (congrArg phi h)
      obtain ⟨v,hv⟩ := inter A hA B hB hAB
      have hvC := hsubComp A hA (Finset.mem_inter.mp hv).1
      refine ⟨e ⟨v,hvC⟩, ?_⟩
      rw [← hphi_inter]
      simp [phi,Finset.mem_inter.mp hv]
  rwa [Finset.card_image_of_injOn hphi_inj] at hFisher

open Finset
open scoped Classical

lemma one_point_budget {n r : ℕ} (K : Finset (Finset (Fin n))) (x : Fin n)
    (hr : 3 ≤ r) (gap : 2*r*r-r ≤ n)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (big : 2*n < K.card)
    (d : ℕ) (hd : d = (K.filter (fun A => x ∈ A)).card)
    (hdn : d ≤ n) (hdb : n+2*r ≤ r*d) (hdU : d ≤ (n-r)/(r-1)+1) :
    let s := (d+1)/2
    let k := s-1
    let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
    let L : ℤ := 2*(n : ℤ)+1-d-C
    (2*(n : ℤ)+1)*r*((r : ℤ)-1) +
      L*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
        (n : ℤ)*((n : ℤ)-1) := by
  classical
  dsimp only
  let s := (d+1)/2
  let k := s-1
  let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
  let L : ℤ := 2*(n : ℤ)+1-d-C
  let F := K.filter (fun A => x ∉ A ∧ A.card < s)
  let G := K.filter (fun A => s ≤ A.card)
  let D := K.filter (fun A => x ∈ A)
  have hm : r ≤ 2*r*r := by nlinarith
  have hgap : 2*r*r ≤ n+r := by omega
  have hdmin : 2*r+1 ≤ d := by nlinarith
  have hrs : r+1 ≤ s := by dsimp [s]; omega
  have hfsub : F ⊆ K := Finset.filter_subset _ _
  have hfavoid : ∀ A ∈ F, x ∉ A := fun A hA => (Finset.mem_filter.mp hA).2.1
  have hflo : ∀ A ∈ F, r ≤ A.card := fun A hA => size A (hfsub hA)
  have hfhi : ∀ A ∈ F, A.card ≤ k := by grind
  have hflin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB h => linear A (hfsub hA) B (hfsub hB) h
  have hfinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    by_contra hn
    have hdAB := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hb := degree_le_disjoint_pair K linear tri (hfsub hA) (hfsub hB) hAB hdAB (hfavoid A hA) (hfavoid B hB)
    grind
  have hF1 : F.card ≤ n-1 := by
    have hb := fisher_in_complement F {x}
      (fun A hA => Finset.disjoint_left.mpr (fun z hz hza => hfavoid A hA ((Finset.mem_singleton.mp hz) ▸ hza)))
      (fun A hA => by have h := hflo A hA; omega) hflin hfinter
    grind
  have hF2 := small_family_elementary_bound F x (show 2 ≤ r by omega) hfavoid hflo hfhi hflin hfinter
  have hcover : K ⊆ F ∪ D ∪ G := by grind
  have hcard : K.card ≤ F.card+D.card+G.card := by
    calc K.card ≤ (F∪D∪G).card := Finset.card_le_card hcover
      _ ≤ (F∪D).card+G.card := Finset.card_union_le _ _
      _ ≤ F.card+D.card+G.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hdc : D.card = d := hd.symm
  let l := 2*n+1-d-C
  have hl : l ≤ G.card := by dsimp [l]; omega
  have hlI : (l : ℤ) = L := by omega
  have hB := weighted_pair_budget K (show 1 ≤ r by omega) (show r ≤ s by omega) size linear
    (show 2*n+1 ≤ K.card by omega) hl
  rw [hlI] at hB
  push_cast at hB
  have hB' : (2*(n : ℤ)+1)*(r : ℤ)*((r : ℤ)-1) +
    L*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤ (n : ℤ)*((n : ℤ)-1) := hB
  exact hB'

open Finset
open scoped Classical

lemma high_degree_witness {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (T : Finset (Fin n)) (hT : T ∈ K) (hTc : T.card = r)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (big : 2*n < K.card) :
    ∃ x ∈ T, let d := (K.filter (fun A => x ∈ A)).card
      d ≤ n ∧ n+2*r ≤ r*d ∧ d ≤ (n-r)/(r-1)+1 := by
  classical
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  let Disj := (K.erase T).filter (fun A => Disjoint T A)
  let Star (x : Fin n) := (K.erase T).filter (fun A => x ∈ A)
  let Deg (x : Fin n) := (K.filter (fun A => x ∈ A)).card
  have hpart : (K.erase T).card = Hit.card+Disj.card := by
    have heq : Disj = (K.erase T).filter (fun A => ¬ (T ∩ A).Nonempty) := by simp [Disj, Finset.disjoint_iff_inter_eq_empty]
    rw [heq]
    exact (Finset.card_filter_add_card_filter_not (s := K.erase T)
      (p := fun A => (T ∩ A).Nonempty)).symm
  have hDisj : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    obtain ⟨hAe,hTA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBe,hTB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hAT,hAK⟩ := Finset.mem_erase.mp hAe
    obtain ⟨hBT,hBK⟩ := Finset.mem_erase.mp hBe
    by_contra hn
    have hABd := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    exact OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.no_triangle_edge
      K tri hT hAK hBK hAT.symm hBT.symm hAB hTA hTB hABd
  have hsub : Disj ⊆ K := fun A hA => Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1
  have hF := fisher_in_complement Disj T
    (fun A hA => (Finset.mem_filter.mp hA).2)
    (fun A hA => by have h := size A (hsub hA); omega)
    (fun A hA B hB hAB => linear A (hsub hA) B (hsub hB) hAB) hDisj
  rw [hTc] at hF
  have hrn : r ≤ n := by
    have h := Finset.card_le_univ T
    simpa [hTc] using h
  have hHit : n+r ≤ Hit.card := by grind
  have hHitSub : Hit ⊆ T.biUnion Star := by
    intro A hA
    obtain ⟨hAe,hne⟩ := Finset.mem_filter.mp hA
    obtain ⟨x,hx⟩ := hne
    grind
  have hdeg : ∀ x ∈ T, Deg x = (Star x).card+1 := by
    intro x hx
    have heq : Star x = (K.filter (fun A => x ∈ A)).erase T := by grind
    grind
  have hStar : ∀ x ∈ T, (Star x).card ≤ (n-r)/(r-1) := by
    intro x hxT
    have hdis : (Star x : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase x) := by
      intro A hA B hB hAB
      obtain ⟨hAe,hxA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBe,hxB⟩ := Finset.mem_filter.mp hB
      change Disjoint (A.erase x) (B.erase x)
      rw [Finset.disjoint_left]
      intro y hyA hyB
      obtain ⟨hyx,hyA'⟩ := Finset.mem_erase.mp hyA
      obtain ⟨_,hyB'⟩ := Finset.mem_erase.mp hyB
      exact no_two_common linear (Finset.mem_of_mem_erase hAe) (Finset.mem_of_mem_erase hBe)
        hAB hyx.symm hxA hyA' hxB hyB'
    have hOut : (Star x).biUnion (fun A => A.erase x) ⊆ Finset.univ \ T := by
      intro y hy
      obtain ⟨A,hA,hyA⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hAe,hxA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAT,hAK⟩ := Finset.mem_erase.mp hAe
      obtain ⟨hyx,hyA'⟩ := Finset.mem_erase.mp hyA
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyT =>
        no_two_common linear hT hAK hAT.symm hyx.symm hxT hyT hxA hyA'⟩
    have hmul : (Star x).card*(r-1) ≤ n-r := by
      calc (Star x).card*(r-1) = ∑ _A ∈ Star x, (r-1) := by simp
        _ ≤ ∑ A ∈ Star x, (A.erase x).card := Finset.sum_le_sum (fun A hA => by
          obtain ⟨hAe,hxA⟩ := Finset.mem_filter.mp hA
          have hs := size A (Finset.mem_of_mem_erase hAe)
          rw [Finset.card_erase_of_mem hxA]
          omega)
        _ = ((Star x).biUnion (fun A => A.erase x)).card := (Finset.card_biUnion hdis).symm
        _ ≤ (Finset.univ \ T).card := Finset.card_le_card hOut
        _ = n-r := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTc]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mpr hmul
  have htne : T.Nonempty := Finset.card_pos.mp (by omega)
  have himg : (T.image Deg).Nonempty := htne.image _
  let D := (T.image Deg).max' himg
  have hDm : D ∈ T.image Deg := Finset.max'_mem _ _
  obtain ⟨x,hx,hxD⟩ := Finset.mem_image.mp hDm
  have hmax : ∀ y ∈ T, Deg y ≤ Deg x := by
    intro y hy
    rw [hxD]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
  have hsum : Hit.card ≤ r*(Star x).card := by
    calc Hit.card ≤ (T.biUnion Star).card := Finset.card_le_card hHitSub
      _ ≤ ∑ y ∈ T, (Star y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ T, (Star x).card := Finset.sum_le_sum (fun y hy => by
        have hm := hmax y hy
        rw [hdeg y hy,hdeg x hx] at hm
        omega)
      _ = r*(Star x).card := by simp [hTc]
  have hdb : n+2*r ≤ r*Deg x := by
    rw [hdeg x hx,Nat.mul_add,Nat.mul_one]
    omega
  have hdU : Deg x ≤ (n-r)/(r-1)+1 := by grind
  have hdiv : (n-r)/(r-1) ≤ n-r := Nat.div_le_self _ _
  exact ⟨x,hx,by change Deg x ≤ n ∧ n+2*r ≤ r*Deg x ∧ Deg x ≤ (n-r)/(r-1)+1; exact ⟨by omega,hdb,hdU⟩⟩


-- A concave quadratic is bounded below by the smaller endpoint value.
lemma positive_quadratic_interval (n l h a b : ℤ)
    (hl : l ≤ n) (hh : n ≤ h)
    (pl : 0 < a*l-l*l+b) (ph : 0 < a*h-h*h+b) :
    0 < a*n-n*n+b := by
  by_cases hc : l+n ≤ a
  · nlinarith
  · nlinarith

lemma small_lo_1 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*((2*(r+1)-1)*(r-1)+1)+1)*r*(r-1)+(2*((2*(r+1)-1)*(r-1)+1)-(r+1)*(r+1))*((r+1)*((r+1)-1)-r*(r-1))-((2*(r+1)-1)*(r-1)+1)*(((2*(r+1)-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 4*v^3 + 32*v^2 + 80*v + 60 := by positivity
    _ = _ := by dsimp [v]; ring

lemma small_lo_2 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*((2*(r+2)-1)*(r-1)+1)+1)*r*(r-1)+(2*((2*(r+2)-1)*(r-1)+1)-(r+2)*(r+2))*((r+2)*((r+2)-1)-r*(r-1))-((2*(r+2)-1)*(r-1)+1)*(((2*(r+2)-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 6*v^3 + 56*v^2 + 146*v + 74 := by positivity
    _ = _ := by dsimp [v]; ring

lemma small_lo_3 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*((2*(r+3)-1)*(r-1)+1)+1)*r*(r-1)+(2*((2*(r+3)-1)*(r-1)+1)-(r+3)*(r+3))*((r+3)*((r+3)-1)-r*(r-1))-((2*(r+3)-1)*(r-1)+1)*(((2*(r+3)-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 8*v^3 + 86*v^2 + 232*v + 16 := by positivity
    _ = _ := by dsimp [v]; ring

lemma small_hi_1 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*(2*r*((r+1)-1))+1)*r*(r-1)+(2*(2*r*((r+1)-1))-(r+1)*(r+1))*((r+1)*((r+1)-1)-r*(r-1))-(2*r*((r+1)-1))*((2*r*((r+1)-1))-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 2*v^3 + 17*v^2 + 45*v + 36 := by positivity
    _ = _ := by dsimp [v]; ring

lemma small_hi_2 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*(2*r*((r+2)-1))+1)*r*(r-1)+(2*(2*r*((r+2)-1))-(r+2)*(r+2))*((r+2)*((r+2)-1)-r*(r-1))-(2*r*((r+2)-1))*((2*r*((r+2)-1))-1) := by
  let v : ℤ := r-3
  calc
    0 < 4*v^3 + 37*v^2 + 99*v + 64 := by positivity
    _ = _ := by dsimp [v]; ring

lemma small_hi_3 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*(2*r*((r+3)-1))+1)*r*(r-1)+(2*(2*r*((r+3)-1))-(r+3)*(r+3))*((r+3)*((r+3)-1)-r*(r-1))-(2*r*((r+3)-1))*((2*r*((r+3)-1))-1) := by
  let v : ℤ := r-3
  calc
    0 < 6*v^3 + 63*v^2 + 177*v + 72 := by positivity
    _ = _ := by dsimp [v]; ring

lemma large_lo (r s : ℤ) (hr : 3 ≤ r) (hs : r+4 ≤ s) :
    0 < (2*((2*s-1)*(r-1)+1)+1)*r*(r-1)+(((2*s-1)*(r-1)+1)+2-2*s)*(s*(s-1)-r*(r-1))-((2*s-1)*(r-1)+1)*(((2*s-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  let w : ℤ := s-r-4
  have hw : 0 ≤ w := by dsimp [w]; omega
  calc
    0 < 2*v^3 + 2*v^2*w^2 + 16*v^2*w + 46*v^2 + 2*v*w^3 + 29*v*w^2 + 135*v*w + 238*v + 2*w^3 + 25*w^2 + 103*w + 168 := by positivity
    _ = _ := by dsimp [v,w]; ring

lemma large_hi (r s : ℤ) (hr : 3 ≤ r) (hs : r+4 ≤ s) :
    0 < (2*(2*r*(s-1))+1)*r*(r-1)+((2*r*(s-1))+2-2*s)*(s*(s-1)-r*(r-1))-(2*r*(s-1))*((2*r*(s-1))-1) := by
  let v : ℤ := r-3
  let w : ℤ := s-r-4
  have hw : 0 ≤ w := by dsimp [w]; omega
  calc
    0 < 2*v^2*w^2 + 10*v^2*w + 11*v^2 + 2*v*w^3 + 26*v*w^2 + 86*v*w + 71*v + 4*w^3 + 40*w^2 + 102*w + 42 := by positivity
    _ = _ := by dsimp [v,w]; ring

-- The small-s and large-s alternatives both contradict the single-point pair budget.
theorem one_point_arithmetic (r s n d c : ℤ)
    (hr : 3 ≤ r) (hrs : r+1 ≤ s)
    (hlo : (2*s-1)*(r-1)+1 ≤ n) (hhi : n ≤ 2*r*(s-1))
    (hd : d ≤ 2*s) (hc1 : c ≤ n-1) (hc2 : c ≤ (s-1)^2)
    (hb : (2*n+1)*r*(r-1)+(2*n+1-d-c)*(s*(s-1)-r*(r-1)) ≤ n*(n-1)) : False := by
  let l := (2*s-1)*(r-1)+1
  let h := 2*r*(s-1)
  let R := r*(r-1)
  let D := s*(s-1)-R
  have hD : 0 ≤ D := by nlinarith
  by_cases hsmall : s ≤ r+3
  · have hL : 2*n-s*s ≤ 2*n+1-d-c := by nlinarith only [hd,hc2]
    have hB := mul_le_mul_of_nonneg_right hL hD
    have hb' : (2*n+1)*R+(2*n-s*s)*D ≤ n*(n-1) := by grind
    have hpL : 0 < (2*l+1)*R+(2*l-s*s)*D-l*(l-1) := by
      have hs : s = r+1 ∨ s = r+2 ∨ s = r+3 := by omega
      rcases hs with e | e | e
      · simpa only [l,R,D,e,mul_assoc] using small_lo_1 r hr
      · simpa only [l,R,D,e,mul_assoc] using small_lo_2 r hr
      · simpa only [l,R,D,e,mul_assoc] using small_lo_3 r hr
    have hpH : 0 < (2*h+1)*R+(2*h-s*s)*D-h*(h-1) := by
      have hs : s = r+1 ∨ s = r+2 ∨ s = r+3 := by omega
      rcases hs with e | e | e
      · simpa only [h,R,D,e,mul_assoc] using small_hi_1 r hr
      · simpa only [h,R,D,e,mul_assoc] using small_hi_2 r hr
      · simpa only [h,R,D,e,mul_assoc] using small_hi_3 r hr
    have hp := positive_quadratic_interval n l h (2*(R+D)+1) (R-s*s*D)
      hlo hhi (by nlinarith only [hpL]) (by nlinarith only [hpH])
    nlinarith only [hp,hb']
  · have hs : r+4 ≤ s := by omega
    have hL : n+2-2*s ≤ 2*n+1-d-c := by omega
    have hB := mul_le_mul_of_nonneg_right hL hD
    have hb' : (2*n+1)*R+(n+2-2*s)*D ≤ n*(n-1) := by grind
    have hpL : 0 < (2*l+1)*R+(l+2-2*s)*D-l*(l-1) := by
      simpa only [l,R,D,mul_assoc] using large_lo r s hr hs
    have hpH : 0 < (2*h+1)*R+(h+2-2*s)*D-h*(h-1) := by
      simpa only [h,R,D,mul_assoc] using large_hi r s hr hs
    have hp := positive_quadratic_interval n l h (2*R+D+1) (R+(2-2*s)*D)
      hlo hhi (by nlinarith only [hpL]) (by nlinarith only [hpH])
    nlinarith only [hp,hb']

-- Derive the integer interval and both elementary upper bounds for the small-family cap.
lemma contradict_point_budget {n r d : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n)
    (gap : 2*r*r-r ≤ n) (hdb : n+2*r ≤ r*d)
    (hdU : d ≤ (n-r)/(r-1)+1)
    (hb : let s := (d+1)/2
      let k := s-1
      let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
      let L : ℤ := 2*(n : ℤ)+1-d-C
      (2*(n : ℤ)+1)*r*((r : ℤ)-1) +
        L*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
          (n : ℤ)*((n : ℤ)-1)) : False := by
  let s := (d+1)/2
  let k := s-1
  let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
  have hdle : d ≤ 2*s := by dsimp [s]; omega
  have hgap : 2*r*r ≤ n+r := by omega
  have hdmin : 2*r+1 ≤ d := by nlinarith
  have hks : k+1 = s := by dsimp [k]; omega
  have hhi : n ≤ 2*r*k := by nlinarith
  -- Multiply the upper bound on d by r-1 before casting to integers.
  have hdiv : (d-1)*(r-1) ≤ n-r :=
    (Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mp (by omega)
  have hdivI : (↑(d-1 : ℕ) : ℤ)*(↑(r-1 : ℕ) : ℤ) ≤ (↑(n-r : ℕ) : ℤ) := by omega
  rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub hrn] at hdivI
  have hdgeI : 2*(s : ℤ)-1 ≤ (d : ℤ) := by omega
  have hprod := mul_le_mul_of_nonneg_right hdgeI (show 0 ≤ (r : ℤ)-1 by omega)
  have hloI : (2*(s : ℤ)-1)*((r : ℤ)-1)+1 ≤ (n : ℤ) := by grind
  have hhiI : (n : ℤ) ≤ 2*(r : ℤ)*((s : ℤ)-1) := by grind
  have hscale := Nat.mul_le_mul_right k (show 2*r ≤ 3*(r-1) by omega)
  have hu : (n-2)/(r-1) ≤ 3*k := by
    have hlt : n-2 < (3*k+1)*(r-1) := by grind
    have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < r-1)).mpr hlt
    omega
  have hkq : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
  have hkq' : k*(k-1)+1 ≤ k*k := by
    have hh : k*(k-1)+k = k*k := by
      calc k*(k-1)+k = k*((k-1)+1) := by ring
        _ = k*k := by grind
    omega
  have hc1I : (C : ℤ) ≤ (n : ℤ)-1 := by omega
  have hc2I : (C : ℤ) ≤ ((s : ℤ)-1)^2 := by grind
  change (2*(n : ℤ)+1)*(r : ℤ)*((r : ℤ)-1) +
    (2*(n : ℤ)+1-(d : ℤ)-(C : ℤ))*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
      (n : ℤ)*((n : ℤ)-1) at hb
  exact one_point_arithmetic (r : ℤ) (s : ℤ) (n : ℤ) (d : ℤ) (C : ℤ)
    (by exact_mod_cast hr) (by omega) hloI hhiI (by omega) hc1I hc2I hb

end CertyfikatE19

-- The exact assigned hypothesis, without relying on any unmerged reduction.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n r K hr gap pack witness size linear degree many disorder nonsplit tri
  by_contra h
  have big : 2*n < K.card := by omega
  obtain ⟨T,hT,hTc⟩ := witness
  have hrn : r ≤ n := by
    have hh := Finset.card_le_univ T
    simpa [hTc] using hh
  obtain ⟨x,hx,hdn,hdb,hdU⟩ := CertyfikatE19.high_degree_witness K hr T hT hTc size linear tri big
  have hb := CertyfikatE19.one_point_budget K x hr gap size linear tri big _ rfl hdn hdb hdU
  exact CertyfikatE19.contradict_point_budget hr hrn gap hdb hdU hb
