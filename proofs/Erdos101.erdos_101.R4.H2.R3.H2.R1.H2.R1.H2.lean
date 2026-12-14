import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! Count triangles formed by three distinct members of an indexed packing. -/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro δ hδ
  let b := triangleRemovalBound (δ / 9)
  have hb : 0 < b := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
  refine ⟨b, hb, N, ?_⟩
  intro α ι V A x y z hn hd hv hxy hyz hzx
  let X (i : A) : V := ⟨x i, (hv i i.prop).1⟩
  let Y (i : A) : V := ⟨y i, (hv i i.prop).2.1⟩
  let Z (i : A) : V := ⟨z i, (hv i i.prop).2.2⟩
  let f (i : A) := (X i, Y i, Z i)
  let t := univ.image f
  have xy (i j : A) (h : X i = X j) (k : Y i = Y j) : i = j :=
    Subtype.ext (hxy i.prop j.prop (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val k)))
  have yz (i j : A) (h : Y i = Y j) (k : Z i = Z j) : i = j :=
    Subtype.ext (hyz i.prop j.prop (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val k)))
  have zx (i j : A) (h : Z i = Z j) (k : X i = X j) : i = j :=
    Subtype.ext (hzx i.prop j.prop (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val k)))
  have decode {a c d : V} (h : (a,c,d) ∈ t) :
      ∃ i : A, X i = a ∧ Y i = c ∧ Z i = d := by
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    exact ⟨i, congrArg Prod.fst hi, congrArg (fun p => p.2.1) hi,
      congrArg (fun p => p.2.2) hi⟩
  let _ : ExplicitDisjoint t := by
    constructor <;> intro _ _ _ _ h k <;>
      obtain ⟨i, rfl, rfl, rfl⟩ := decode h <;>
      obtain ⟨j, hj, hk, hl⟩ := decode k
    · obtain rfl := yz j i hk hl
      exact hj
    · obtain rfl := zx j i hl hj
      exact hk
    · obtain rfl := xy j i hj hk
      exact hl
  have ht : t.card = A.card := by
    rw [show t = univ.image f from rfl, card_image_of_injective]
    · simp
    · intro i j h
      exact xy i j (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
  have far : (graph t).FarFromTriangleFree (δ / 9) := by
    apply farFromTriangleFree
    rw [ht]
    push_cast
    simp only [Fintype.card_coe]
    linarith only [hd]
  have many := far.le_card_cliqueFinset
  simp only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add] at many
  change b * _ ≤ _ at many
  let M := (A ×ˢ (A ×ˢ A)).filter (fun p =>
    p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1 ∧
    x p.1 = x p.2.1 ∧ y p.2.1 = y p.2.2 ∧ z p.2.2 = z p.1)
  change b * _ ≤ (M.card : ℝ)
  let g (p : ι × ι × ι) : Finset (V ⊕ V ⊕ V) :=
    if h : p.1 ∈ A ∧ p.2.1 ∈ A then
      toTriangle (X ⟨p.1,h.1⟩, Y ⟨p.2.1,h.2⟩, Z ⟨p.1,h.1⟩) else ∅
  have cover : (graph t).cliqueFinset 3 ⊆ t.map toTriangle ∪ M.image g := by
    intro C hC
    obtain ⟨v,w,q,hvw,hvq,hwq,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hC)
    obtain ⟨a,c,d,he,hac,had,hcd⟩ := graph_triple hvw hvq hwq
    rw [← he]
    obtain ⟨_, hs⟩ := Graph.in₀₁_iff.mp hac
    obtain ⟨j,hja,hjc,_⟩ := decode hs
    obtain ⟨_, hs⟩ := Graph.in₀₂_iff.mp had
    obtain ⟨i,hia,_,hid⟩ := decode hs
    obtain ⟨_, hs⟩ := Graph.in₁₂_iff.mp hcd
    obtain ⟨k,_,hkc,hkd⟩ := decode hs
    have orig (l : A) (ha : X l = a) (hc : Y l = c) (hd' : Z l = d) :
        toTriangle (a,c,d) ∈ t.map toTriangle := by
      apply mem_map.mpr
      exact ⟨f l, mem_image.mpr ⟨l, mem_univ _, rfl⟩, by simp [f, ha, hc, hd']⟩
    apply mem_union.mpr
    by_cases e : i = j
    · subst j
      exact Or.inl (orig i hia hjc hid)
    by_cases e' : j = k
    · subst k
      exact Or.inl (orig j hja hjc hkd)
    by_cases e'' : k = i
    · subst k
      exact Or.inl (orig i hia hkc hid)
    right
    apply mem_image.mpr
    refine ⟨(i.val,j.val,k.val), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_product.mpr ⟨i.prop, mem_product.mpr ⟨j.prop,k.prop⟩⟩
    · exact ⟨fun h => e (Subtype.ext h), fun h => e' (Subtype.ext h),
        fun h => e'' (Subtype.ext h), congrArg Subtype.val (hia.trans hja.symm),
        congrArg Subtype.val (hjc.trans hkc.symm), congrArg Subtype.val (hkd.trans hid.symm)⟩
    · simp [g, i.prop, j.prop, hia, hjc, hid, toTriangle_apply]
  have count := (card_le_card cover).trans (card_union_le _ _)
  have bound := count.trans (Nat.add_le_add_left (card_image_le (s := M) (f := g)) _)
  rw [card_map, ht] at bound
  have quad := Fintype.card_le_of_injective (fun i : A => (X i, Y i))
    (fun i j h => xy i j (congrArg Prod.fst h) (congrArg Prod.snd h))
  simp only [Fintype.card_prod, Fintype.card_coe] at quad
  have nb : 1 ≤ b * (V.card : ℝ) := by
    have h := hN.le.trans (Nat.cast_le.mpr hn)
    linarith [(div_le_iff₀ hb).mp h]
  have absorb := mul_le_mul_of_nonneg_right nb (sq_nonneg (V.card : ℝ))
  have br : (((graph t).cliqueFinset 3).card : ℝ) ≤ A.card + (M.card : ℝ) := by exact_mod_cast bound
  have qr : (A.card : ℝ) ≤ (V.card : ℝ) * V.card := by exact_mod_cast quad
  nlinarith only [many, br, qr, absorb, mul_nonneg hb.le (pow_nonneg (Nat.cast_nonneg V.card) 3)]
