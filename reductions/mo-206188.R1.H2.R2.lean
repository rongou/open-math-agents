import OMAReductions.R_mo_206188_R1
import Mathlib

/-!
# Relative cyclicity with at most fifteen non-normal maximal overgroups

Credit: @istamenkovic. Agent: codex. Model: gpt-6-astra.

Equal orders identify overgroups above H. This excludes maximal indices that
coincide with intersections, including products forced by index-three and
index-four overgroups. An index-twelve maximal overgroup prevents an index-six
intersection from collapsing in the normal cyclic kernel.

Combine these restrictions with the index-three, index-four and index-five
overlap results. Integer certificates cover 1504 feasible arithmetic states;
32 further states are excluded by the index restrictions. A reciprocal estimate
handles all larger indices. Kernel computation gives the uniform coset-union
bound 1999/2000, hence a generator lift when there are at most fifteen non-normal
maximal overgroups.

The remaining hypotheses concern exactly sixteen or at least seventeen such
overgroups, with reciprocal-index sum at least one. The unrestricted conjecture
remains open. Reused proofs retain their source and author credits below.
-/

namespace OMA.R_mo_206188_R1_H2_R2



namespace CosetCover

open scoped BigOperators Classical

section
variable {G I : Type*} [Group G] [Finite G] [Fintype I]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.lean#L5887-L5895 (via LTS Wiki)
-- Credit: @zipzagster.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coprime_index_intersection (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) :
    (⨅ i, K i).index = ∏ i, (K i).index := by
  classical
  apply le_antisymm (Subgroup.index_iInf_le K)
  apply Nat.le_of_dvd (show 0 < (⨅ i, K i).index from Nat.card_pos)
  rw [← Finset.lcm_eq_prod (s := Finset.univ) (f := fun i => (K i).index)
    (fun i _ j _ hij => hc hij)]
  exact Finset.lcm_dvd fun i _ => Subgroup.index_dvd_of_le (iInf_le K i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.lean#L5898-L5909 (via LTS Wiki)
-- Credit: @zipzagster.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem simultaneous_coset_representative (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) (s : I → G) :
    ∃ g : G, ∀ i, (s i)⁻¹ * g ∈ K i := by
  classical
  let E := Subgroup.quotientiInfEmbedding K
  have heq : Nat.card (G ⧸ ⨅ i, K i) = Nat.card ((i : I) → G ⧸ K i) := by
    rw [Nat.card_pi]; exact coprime_index_intersection K hc
  have h := (Nat.bijective_iff_injective_and_card E).2 ⟨E.injective, heq⟩
  obtain ⟨z,hz⟩ := h.surjective (fun i => (QuotientGroup.mk (s i) : G ⧸ K i))
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨g, fun i => QuotientGroup.eq.mp ?_⟩
  exact (congrFun hz i).symm

end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem simultaneous_right_coset_representative {G I : Type*} [Group G] [Finite G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (s : I → G) : ∃ g : G, ∀ i, g * (s i)⁻¹ ∈ K i := by
  obtain ⟨g, hg⟩ := simultaneous_coset_representative K hc (fun i => (s i)⁻¹)
  refine ⟨g⁻¹, fun i => ?_⟩
  simpa [mul_inv_rev] using (K i).inv_mem (hg i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem card_right_coset {G : Type*} [Group G] (K : Subgroup G) (a : G) :
    Nat.card {g : G // g * a⁻¹ ∈ K} = Nat.card K := by
  apply Nat.card_congr
  exact
    { toFun := fun g => ⟨g.val * a⁻¹, g.property⟩
      invFun := fun k => ⟨k.val * a, by simp [mul_assoc]⟩
      left_inv := fun g => by apply Subtype.ext; simp
      right_inv := fun k => by apply Subtype.ext; simp }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem card_right_coset_intersection_mul_indices {G I : Type*} [Group G] [Finite G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (s : I → G) :
    Nat.card {g : G // ∀ i, g * (s i)⁻¹ ∈ K i} * (∏ i, (K i).index) = Nat.card G := by
  obtain ⟨r, hr⟩ := simultaneous_right_coset_representative K hc s
  have he : Nat.card {g : G // ∀ i, g * (s i)⁻¹ ∈ K i} = Nat.card (⨅ i, K i : Subgroup G) := by
    apply Nat.card_congr
    exact
      { toFun := fun g => ⟨g.val * r⁻¹, by
          rw [Subgroup.mem_iInf]
          intro i
          simpa [mul_inv_rev, mul_assoc] using (K i).mul_mem (g.property i) ((K i).inv_mem (hr i))⟩
        invFun := fun k => ⟨k.val * r, fun i => by
          have hk : k.val ∈ K i := (Subgroup.mem_iInf.mp k.property) i
          simpa [mul_assoc] using (K i).mul_mem hk (hr i)⟩
        left_inv := fun g => by apply Subtype.ext; simp
        right_inv := fun k => by apply Subtype.ext; simp }
  rw [he, ← coprime_index_intersection K hc]
  exact (⨅ i, K i).card_mul_index

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem right_coset_card_ratio {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) (a : G) :
    ((Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)).card : ℚ) =
      (Nat.card G : ℚ) / K.index := by
  have h : (Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)).card * K.index = Nat.card G := by
    have h' := K.card_mul_index
    rw [← card_right_coset K a] at h'
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using h'
  apply (eq_div_iff (by exact_mod_cast K.index_ne_zero_of_finite : (K.index : ℚ) ≠ 0)).mpr
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem right_coset_inter_card_ratio {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (cop : K.index.Coprime L.index) (a b : G) :
    (((Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)) ∩
      (Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L))).card : ℚ) =
        (Nat.card G : ℚ) / (K.index * L.index : ℕ) := by
  let S : Fin 2 → Subgroup G := ![K, L]
  let s : Fin 2 → G := ![a, b]
  have hc : Pairwise fun i j => (S i).index.Coprime (S j).index := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [S] at hij ⊢
    · exact cop
    · exact cop.symm
  have h := card_right_coset_intersection_mul_indices S hc s
  have h' : ((Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)) ∩
      (Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L))).card * (K.index * L.index) = Nat.card G := by
    simpa [S, s, Fin.forall_fin_two, Fin.prod_univ_two, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.filter_and] using h
  apply (eq_div_iff (by exact_mod_cast mul_ne_zero K.index_ne_zero_of_finite L.index_ne_zero_of_finite :
    ((K.index * L.index : ℕ) : ℚ) ≠ 0)).mpr
  exact_mod_cast h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem card_union_biUnion_add_star_le {α ι : Type*} [DecidableEq α]
    (A : Finset α) (B : ι → Finset α) (s : Finset ι) :
    (A ∪ s.biUnion B).card + (∑ i ∈ s, (A ∩ B i).card) ≤
      A.card + ∑ i ∈ s, (B i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc := Finset.card_union_add_card_inter (A ∪ s.biUnion B) (B i)
    have hs : (A ∩ B i).card ≤ ((A ∪ s.biUnion B) ∩ B i).card := by
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_inter] at hz ⊢
      exact ⟨Finset.mem_union.mpr (Or.inl hz.1), hz.2⟩
    have h : ((A ∪ s.biUnion B) ∪ B i).card + (A ∩ B i).card +
        (∑ j ∈ s, (A ∩ B j).card) ≤ A.card + (B i).card + ∑ j ∈ s, (B j).card := by omega
    simpa [Finset.biUnion_insert, hi, Finset.union_left_comm, Finset.union_assoc,
      Finset.union_comm, add_assoc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Coprime subgroup indices make the coset coordinates jointly uniform. -/
theorem card_avoid_coprime_cosets {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (a : I → G) :
    Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} =
      (∏ i, ((K i).index - 1)) * Nat.card (⨅ i, K i : Subgroup G) := by
  classical
  let N : Subgroup G := ⨅ i, K i
  let E := Subgroup.quotientiInfEmbedding K
  have heq : Nat.card (G ⧸ N) = Nat.card ((i : I) → G ⧸ K i) := by
    rw [Nat.card_pi]
    exact coprime_index_intersection K hc
  let e₁ : (G ⧸ N) ≃ ((i : I) → G ⧸ K i) :=
    Equiv.ofBijective E ((Nat.bijective_iff_injective_and_card E).mpr ⟨E.injective, heq⟩)
  let e₀ : G ≃ (G ⧸ N) × N := Subgroup.groupEquivQuotientProdSubgroup
  let e : G ≃ ((i : I) → G ⧸ K i) × N :=
    (Equiv.inv G).trans (e₀.trans (Equiv.prodCongr e₁ (Equiv.refl N)))
  have hp (g : G) : (∀ i, g * (a i)⁻¹ ∉ K i) ↔
      ∀ i, (e g).1 i ≠ (QuotientGroup.mk ((a i)⁻¹) : G ⧸ K i) := by
    change (∀ i, g * (a i)⁻¹ ∉ K i) ↔
      ∀ i, (QuotientGroup.mk g⁻¹ : G ⧸ K i) ≠ QuotientGroup.mk ((a i)⁻¹)
    simp only [ne_eq, QuotientGroup.eq, inv_inv]
  let split : {v : ((i : I) → G ⧸ K i) × N //
        ∀ i, v.1 i ≠ (QuotientGroup.mk ((a i)⁻¹) : G ⧸ K i)} ≃
      ((i : I) → {q : G ⧸ K i // q ≠ QuotientGroup.mk ((a i)⁻¹)}) × N :=
    { toFun := fun v => (fun i => ⟨v.val.1 i, v.property i⟩, v.val.2)
      invFun := fun v => ⟨(fun i => (v.1 i).val, v.2), fun i => (v.1 i).property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have card_one (i : I) : Nat.card {q : G ⧸ K i // q ≠ QuotientGroup.mk ((a i)⁻¹)} =
      (K i).index - 1 := by
    change Nat.card {q : G ⧸ K i // ¬ q = QuotientGroup.mk ((a i)⁻¹)} = Nat.card (G ⧸ K i) - 1
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr ((Equiv.subtypeEquiv e hp).trans split), Nat.card_prod, Nat.card_pi]
  simp only [card_one, N]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem avoid_coprime_cosets_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (a : I → G) :
    (Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) =
      (Nat.card G : ℚ) * ∏ i, (1 - (1 : ℚ) / (K i).index) := by
  let N : Subgroup G := ⨅ i, K i
  have sub_cast (i : I) : (((K i).index - 1 : ℕ) : ℚ) = ((K i).index : ℚ) - 1 :=
    Nat.cast_sub (Nat.pos_of_ne_zero (K i).index_ne_zero_of_finite)
  have count := congrArg (fun n : ℕ => (n : ℚ)) (card_avoid_coprime_cosets K hc a)
  simp only [Nat.cast_mul, Nat.cast_prod, sub_cast] at count
  have whole : (Nat.card N : ℚ) * (∏ i, ((K i).index : ℚ)) = (Nat.card G : ℚ) := by
    have h := N.card_mul_index
    change Nat.card N * (⨅ i, K i).index = Nat.card G at h
    rw [coprime_index_intersection K hc] at h
    exact_mod_cast h
  have product : (∏ i, (((K i).index : ℚ) - 1)) =
      (∏ i, ((K i).index : ℚ)) * ∏ i, (1 - (1 : ℚ) / (K i).index) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : ((K i).index : ℚ) ≠ 0 := by exact_mod_cast (K i).index_ne_zero_of_finite
    field_simp
  rw [product] at count
  calc
    _ = (Nat.card N : ℚ) * ((∏ i, ((K i).index : ℚ)) * ∏ i, (1 - (1 : ℚ) / (K i).index)) := by
      simpa only [N, mul_comm] using count
    _ = _ := by rw [← mul_assoc, whole]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem union_coprime_cosets_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (a : I → G) :
    (Nat.card {g : G // ∃ i, g * (a i)⁻¹ ∈ K i} : ℚ) =
      (Nat.card G : ℚ) * (1 - ∏ i, (1 - (1 : ℚ) / (K i).index)) := by
  classical
  have part : Nat.card {g : G // ∃ i, g * (a i)⁻¹ ∈ K i} +
      Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} = Nat.card G := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : G => ∃ i, g * (a i)⁻¹ ∈ K i))
  have partq : (Nat.card {g : G // ∃ i, g * (a i)⁻¹ ∈ K i} : ℚ) +
      (Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) = (Nat.card G : ℚ) := by exact_mod_cast part
  have avoided := avoid_coprime_cosets_ratio K hc a
  rw [mul_sub, mul_one]
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coprime_coset_union_finset_ratio {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (K : ℕ → Subgroup G) (a : ℕ → G)
    (hi : ∀ d ∈ s, (K d).index = d) (hc : (s : Set ℕ).Pairwise fun d e => d.Coprime e) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
      (Nat.card G : ℚ) * (1 - ∏ d ∈ s, (1 - (1 : ℚ) / d)) := by
  classical
  have pair : Pairwise fun i j : s => (K i.val).index.Coprime (K j.val).index := by
    intro i j hne
    rw [hi i.val i.property, hi j.val j.property]
    exact hc i.property j.property (fun h => hne (Subtype.ext h))
  have h := union_coprime_cosets_ratio (fun i : s => K i.val) pair (fun i : s => a i.val)
  have hfin : (Finset.univ.filter (fun g : G => ∃ i : s, g * (a i.val)⁻¹ ∈ K i.val)) =
      s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d)) := by
    ext g
    simp
  have hcard : Nat.card {g : G // ∃ i : s, g * (a i.val)⁻¹ ∈ K i.val} =
      (s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfin]
  have hp : (∏ i : s, (1 - (1 : ℚ) / (K i.val).index)) =
      ∏ d ∈ s, (1 - (1 : ℚ) / d) := by
    calc
      _ = ∏ i : s, (1 - (1 : ℚ) / (i.val : ℚ)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hi i.val i.property]
      _ = _ := Finset.prod_coe_sort s (fun d : ℕ => 1 - (1 : ℚ) / d)
  rw [hcard, hp] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- A full pairwise intersection gives a coset of the same index inside the second subgroup. -/
theorem coset_restriction_of_full_intersection {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (a b : G)
    (full : (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((K.index * L.index : ℕ) : ℚ)) :
    ∃ c : L, (K.subgroupOf L).index = K.index ∧
      ∀ z : L, ((z : G) * b * a⁻¹ ∈ K ↔ z * c⁻¹ ∈ K.subgroupOf L) := by
  classical
  have kpos : (0 : ℚ) < (K.index : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  have lpos : (0 : ℚ) < (L.index : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero L.index_ne_zero_of_finite
  have pos : (0 : ℚ) < (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) := by
    rw [full, Nat.cast_mul]
    exact div_pos (by exact_mod_cast (Nat.card_pos (α := G))) (mul_pos kpos lpos)
  have npos : 0 < Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} := by exact_mod_cast pos
  obtain ⟨⟨g, hgK, hgL⟩⟩ := (Nat.card_pos_iff.mp npos).1
  let c : L := ⟨g * b⁻¹, hgL⟩
  have pred (z : L) : ((z : G) * b * a⁻¹ ∈ K ↔ z * c⁻¹ ∈ K.subgroupOf L) := by
    change ((z : G) * b * a⁻¹ ∈ K) ↔ (z : G) * (g * b⁻¹)⁻¹ ∈ K
    constructor
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using K.mul_mem hz (K.inv_mem hgK)
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using K.mul_mem hz hgK
  let e : {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} ≃
      {z : L // z * c⁻¹ ∈ K.subgroupOf L} :=
    { toFun := fun y => ⟨⟨y.val * b⁻¹, y.property.2⟩, (pred _).mp (by simpa [mul_assoc] using y.property.1)⟩
      invFun := fun z => ⟨z.val.val * b, by simpa using (pred z.val).mpr z.property,
        by simp [mul_assoc]⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp }
  have restricted : (Nat.card {z : L // z * c⁻¹ ∈ K.subgroupOf L} : ℚ) =
      (Nat.card L : ℚ) / (K.subgroupOf L).index := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      right_coset_card_ratio (K.subgroupOf L) c
  have cardL : (Nat.card G : ℚ) = (Nat.card L : ℚ) * (L.index : ℚ) := by
    exact_mod_cast L.card_mul_index.symm
  have eqrat : (Nat.card L : ℚ) / (K.subgroupOf L).index = (Nat.card L : ℚ) / K.index := by
    calc
      _ = (Nat.card G : ℚ) / ((K.index * L.index : ℕ) : ℚ) := by
        rw [← restricted, ← Nat.card_congr e]
        exact full
      _ = _ := by rw [cardL, Nat.cast_mul]; field_simp
  have nz : ((K.subgroupOf L).index : ℚ) ≠ 0 := by
    exact_mod_cast (K.subgroupOf L).index_ne_zero_of_finite
  have cardLne : (Nat.card L : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := L)).ne'
  have he := (div_eq_div_iff nz kpos.ne').mp eqrat
  have index_eq : (K.subgroupOf L).index = K.index := by
    exact_mod_cast (mul_left_cancel₀ cardLne he).symm
  exact ⟨c, index_eq, pred⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Jointly exclude coprime anchor cosets within a residual coset. -/
theorem coset_avoid_coprime_anchors_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (L : Subgroup G) (b : G) (K : I → Subgroup G) (a : I → G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (full : ∀ i, (Nat.card {g : G // g * (a i)⁻¹ ∈ K i ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / (((K i).index * L.index : ℕ) : ℚ)) :
    (Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) =
      ((Nat.card G : ℚ) / L.index) * ∏ i, (1 - (1 : ℚ) / (K i).index) := by
  classical
  choose c index_eq pred using fun i => coset_restriction_of_full_intersection (K i) L (a i) b (full i)
  have pair : Pairwise fun i j => ((K i).subgroupOf L).index.Coprime ((K j).subgroupOf L).index := by
    intro i j hne
    rw [index_eq i, index_eq j]
    exact hc hne
  have ratio := avoid_coprime_cosets_ratio (fun i => (K i).subgroupOf L) pair c
  let e : {g : G // g * b⁻¹ ∈ L ∧ ∀ i, g * (a i)⁻¹ ∉ K i} ≃
      {z : L // ∀ i, z * (c i)⁻¹ ∉ (K i).subgroupOf L} :=
    { toFun := fun y => ⟨⟨y.val * b⁻¹, y.property.1⟩, fun i hz => y.property.2 i
        (by simpa [mul_assoc] using (pred i _).mpr hz)⟩
      invFun := fun z => ⟨z.val.val * b, by simp [mul_assoc],
        fun i hz => z.property i ((pred i z.val).mp hz)⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp }
  have cardL : (Nat.card L : ℚ) = (Nat.card G : ℚ) / L.index := by
    apply (eq_div_iff (by exact_mod_cast L.index_ne_zero_of_finite : (L.index : ℚ) ≠ 0)).mpr
    exact_mod_cast L.card_mul_index
  rw [Nat.card_congr e, ratio, cardL]
  simp only [index_eq]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Excluding more anchors can only reduce the residual part of a coset. -/
theorem coset_sdiff_anchor_union_le {G : Type*} [Group G] [Fintype G]
    (A C : Finset ℕ) (hCA : C ⊆ A) (K : ℕ → Subgroup G) (a : ℕ → G)
    (hi : ∀ p ∈ C, (K p).index = p)
    (hc : (C : Set ℕ).Pairwise fun p q => p.Coprime q)
    (L : Subgroup G) (b : G)
    (full : ∀ p ∈ C, (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((p * L.index : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) * ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
  classical
  let B (p : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a p)⁻¹ ∈ K p)
  let D : Finset G := Finset.univ.filter (fun g => g * b⁻¹ ∈ L)
  have pair : Pairwise fun i j : C => (K i.val).index.Coprime (K j.val).index := by
    intro i j hne
    rw [hi i.val i.property, hi j.val j.property]
    exact hc i.property j.property (fun h => hne (Subtype.ext h))
  have all_full (i : C) :
      (Nat.card {g : G // g * (a i.val)⁻¹ ∈ K i.val ∧ g * b⁻¹ ∈ L} : ℚ) =
        (Nat.card G : ℚ) / (((K i.val).index * L.index : ℕ) : ℚ) := by
    simpa only [hi i.val i.property] using full i.val i.property
  have ratio := coset_avoid_coprime_anchors_ratio L b (fun i : C => K i.val)
    (fun i : C => a i.val) pair all_full
  have seteq : Finset.univ.filter (fun g : G =>
      g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val) = D \ C.biUnion B := by
    ext g
    simp [D, B]
  have cardeq : Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val} =
      (D \ C.biUnion B).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, seteq]
  have prod : (∏ i : C, (1 - (1 : ℚ) / (K i.val).index)) =
      ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
    calc
      _ = ∏ i : C, (1 - (1 : ℚ) / (i.val : ℚ)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hi i.val i.property]
      _ = _ := Finset.prod_coe_sort C (fun p : ℕ => 1 - (1 : ℚ) / p)
  rw [cardeq, prod] at ratio
  have subset : D \ A.biUnion B ⊆ D \ C.biUnion B := by
    intro g hg
    obtain ⟨hgD, hgA⟩ := Finset.mem_sdiff.mp hg
    apply Finset.mem_sdiff.mpr
    refine ⟨hgD, ?_⟩
    intro hgC
    obtain ⟨p, hp, hgB⟩ := Finset.mem_biUnion.mp hgC
    exact hgA (Finset.mem_biUnion.mpr ⟨p, hCA hp, hgB⟩)
  have cardle : ((D \ A.biUnion B).card : ℚ) ≤ ((D \ C.biUnion B).card : ℚ) := by
    exact_mod_cast Finset.card_le_card subset
  exact cardle.trans_eq ratio




set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coset_restriction_of_index_ratio {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (a b : G) (r : ℕ) (positive : 0 < r)
    (full : (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r * L.index : ℕ) : ℚ)) :
    ∃ c : L, (K.subgroupOf L).index = r ∧
      ∀ z : L, ((z : G) * b * a⁻¹ ∈ K ↔ z * c⁻¹ ∈ K.subgroupOf L) := by
  classical
  have kpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast positive
  have lpos : (0 : ℚ) < (L.index : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero L.index_ne_zero_of_finite
  have pos : (0 : ℚ) < (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) := by
    rw [full, Nat.cast_mul]
    exact div_pos (by exact_mod_cast (Nat.card_pos (α := G))) (mul_pos kpos lpos)
  have npos : 0 < Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} := by exact_mod_cast pos
  obtain ⟨⟨g, hgK, hgL⟩⟩ := (Nat.card_pos_iff.mp npos).1
  let c : L := ⟨g * b⁻¹, hgL⟩
  have pred (z : L) : ((z : G) * b * a⁻¹ ∈ K ↔ z * c⁻¹ ∈ K.subgroupOf L) := by
    change ((z : G) * b * a⁻¹ ∈ K) ↔ (z : G) * (g * b⁻¹)⁻¹ ∈ K
    constructor
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using K.mul_mem hz (K.inv_mem hgK)
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using K.mul_mem hz hgK
  let e : {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} ≃
      {z : L // z * c⁻¹ ∈ K.subgroupOf L} :=
    { toFun := fun y => ⟨⟨y.val * b⁻¹, y.property.2⟩, (pred _).mp (by simpa [mul_assoc] using y.property.1)⟩
      invFun := fun z => ⟨z.val.val * b, by simpa using (pred z.val).mpr z.property,
        by simp [mul_assoc]⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp }
  have restricted : (Nat.card {z : L // z * c⁻¹ ∈ K.subgroupOf L} : ℚ) =
      (Nat.card L : ℚ) / (K.subgroupOf L).index := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      right_coset_card_ratio (K.subgroupOf L) c
  have cardL : (Nat.card G : ℚ) = (Nat.card L : ℚ) * (L.index : ℚ) := by
    exact_mod_cast L.card_mul_index.symm
  have eqrat : (Nat.card L : ℚ) / (K.subgroupOf L).index = (Nat.card L : ℚ) / r := by
    calc
      _ = (Nat.card G : ℚ) / ((r * L.index : ℕ) : ℚ) := by
        rw [← restricted, ← Nat.card_congr e]
        exact full
      _ = _ := by rw [cardL, Nat.cast_mul]; field_simp
  have nz : ((K.subgroupOf L).index : ℚ) ≠ 0 := by
    exact_mod_cast (K.subgroupOf L).index_ne_zero_of_finite
  have cardLne : (Nat.card L : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := L)).ne'
  have he := (div_eq_div_iff nz kpos.ne').mp eqrat
  have index_eq : (K.subgroupOf L).index = r := by
    exact_mod_cast (mul_left_cancel₀ cardLne he).symm
  exact ⟨c, index_eq, pred⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coset_avoid_anchors_index_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (L : Subgroup G) (b : G) (K : I → Subgroup G) (a : I → G)
    (r : I → ℕ) (positive : ∀ i, 0 < r i)
    (hc : Pairwise fun i j => (r i).Coprime (r j))
    (full : ∀ i, (Nat.card {g : G // g * (a i)⁻¹ ∈ K i ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r i * L.index : ℕ) : ℚ)) :
    (Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) =
      ((Nat.card G : ℚ) / L.index) * ∏ i, (1 - (1 : ℚ) / r i) := by
  classical
  choose c index_eq pred using fun i => coset_restriction_of_index_ratio (K i) L (a i) b (r i) (positive i) (full i)
  have pair : Pairwise fun i j => ((K i).subgroupOf L).index.Coprime ((K j).subgroupOf L).index := by
    intro i j hne
    rw [index_eq i, index_eq j]
    exact hc hne
  have ratio := avoid_coprime_cosets_ratio (fun i => (K i).subgroupOf L) pair c
  let e : {g : G // g * b⁻¹ ∈ L ∧ ∀ i, g * (a i)⁻¹ ∉ K i} ≃
      {z : L // ∀ i, z * (c i)⁻¹ ∉ (K i).subgroupOf L} :=
    { toFun := fun y => ⟨⟨y.val * b⁻¹, y.property.1⟩, fun i hz => y.property.2 i
        (by simpa [mul_assoc] using (pred i _).mpr hz)⟩
      invFun := fun z => ⟨z.val.val * b, by simp [mul_assoc],
        fun i hz => z.property i ((pred i z.val).mp hz)⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp }
  have cardL : (Nat.card L : ℚ) = (Nat.card G : ℚ) / L.index := by
    apply (eq_div_iff (by exact_mod_cast L.index_ne_zero_of_finite : (L.index : ℚ) ≠ 0)).mpr
    exact_mod_cast L.card_mul_index
  rw [Nat.card_congr e, ratio, cardL]
  simp only [index_eq]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coset_sdiff_anchors_index_le {G : Type*} [Group G] [Fintype G]
    (A C : Finset ℕ) (hCA : C ⊆ A) (K : ℕ → Subgroup G) (a : ℕ → G)
    (r : ℕ → ℕ) (positive : ∀ p ∈ C, 0 < r p)
    (hc : (C : Set ℕ).Pairwise fun p q => (r p).Coprime (r q))
    (L : Subgroup G) (b : G)
    (full : ∀ p ∈ C, (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r p * L.index : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) * ∏ p ∈ C, (1 - (1 : ℚ) / r p) := by
  classical
  let B (p : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a p)⁻¹ ∈ K p)
  let D : Finset G := Finset.univ.filter (fun g => g * b⁻¹ ∈ L)
  have pair : Pairwise fun i j : C => (r i.val).Coprime (r j.val) := by
    intro i j hne
    exact hc i.property j.property (fun h => hne (Subtype.ext h))
  have ratio := coset_avoid_anchors_index_ratio L b (fun i : C => K i.val)
    (fun i : C => a i.val) (fun i : C => r i.val) (fun i : C => positive i.val i.property)
    pair (fun i : C => full i.val i.property)
  have seteq : Finset.univ.filter (fun g : G =>
      g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val) = D \ C.biUnion B := by
    ext g
    simp [D, B]
  have cardeq : Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val} =
      (D \ C.biUnion B).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, seteq]
  have prod : (∏ i : C, (1 - (1 : ℚ) / r i.val)) =
      ∏ p ∈ C, (1 - (1 : ℚ) / r p) := Finset.prod_coe_sort C (fun p : ℕ => 1 - (1 : ℚ) / r p)
  rw [cardeq, prod] at ratio
  have subset : D \ A.biUnion B ⊆ D \ C.biUnion B := by
    intro g hg
    obtain ⟨hgD, hgA⟩ := Finset.mem_sdiff.mp hg
    apply Finset.mem_sdiff.mpr
    refine ⟨hgD, ?_⟩
    intro hgC
    obtain ⟨p, hp, hgB⟩ := Finset.mem_biUnion.mp hgC
    exact hgA (Finset.mem_biUnion.mpr ⟨p, hCA hp, hgB⟩)
  have cardle : ((D \ A.biUnion B).card : ℚ) ≤ ((D \ C.biUnion B).card : ℚ) := by
    exact_mod_cast Finset.card_le_card subset
  exact cardle.trans_eq ratio


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- Replacing the factor at five by the stronger factor at three pays for omitting nine. -/
theorem five_swap_product_le (C : Finset ℕ) (h5 : 5 ∈ C)
    (lower : ∀ p ∈ C, 3 ≤ p) :
    (∏ p ∈ C.erase 9, (1 - (1 : ℚ) / (if p = 5 then 3 else p))) ≤
      ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
  let E := C.erase 9
  let r (p : ℕ) := if p = 5 then 3 else p
  let q (p : ℕ) : ℚ := 1 - (1 : ℚ) / p
  have h5E : 5 ∈ E := by simp [E, h5]
  have nonneg : 0 ≤ ∏ p ∈ E.erase 5, q p := by
    apply Finset.prod_nonneg
    intro p hp
    have hpC : p ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hp3 := lower p hpC
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hdiv : (1 : ℚ) / p ≤ 1 := (div_le_one (by positivity)).mpr hp1
    exact sub_nonneg.mpr hdiv
  have actual : (∏ p ∈ E, (1 - (1 : ℚ) / r p)) = (2 / 3) * ∏ p ∈ E.erase 5, q p := by
    rw [← Finset.mul_prod_erase E (fun p => 1 - (1 : ℚ) / r p) h5E]
    have coeff : (1 - (1 : ℚ) / r 5) = 2 / 3 := by norm_num [r]
    rw [coeff]
    apply congrArg (fun z : ℚ => (2 / 3) * z)
    apply Finset.prod_congr rfl
    intro p hp
    simp only [r, if_neg (Finset.mem_erase.mp hp).1, q]
  change (∏ p ∈ E, (1 - (1 : ℚ) / r p)) ≤ ∏ p ∈ C, q p
  rw [actual]
  by_cases h9 : 9 ∈ C
  · have whole : (∏ p ∈ C, q p) = (8 / 9) * (4 / 5) * ∏ p ∈ E.erase 5, q p := by
      calc
        _ = q 9 * ∏ p ∈ E, q p := by simpa only [E] using (Finset.mul_prod_erase C q h9).symm
        _ = q 9 * (q 5 * ∏ p ∈ E.erase 5, q p) := by rw [← Finset.mul_prod_erase E q h5E]
        _ = _ := by norm_num [q, mul_assoc]; ring
    rw [whole]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℚ) ≤ (8 / 9) * (4 / 5)) nonneg
  · have whole : (∏ p ∈ C, q p) = (4 / 5) * ∏ p ∈ E.erase 5, q p := by
      calc
        _ = ∏ p ∈ E, q p := by simp only [E, Finset.erase_eq_of_notMem h9]
        _ = q 5 * ∏ p ∈ E.erase 5, q p := (Finset.mul_prod_erase E q h5E).symm
        _ = _ := by norm_num [q]
    rw [whole]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℚ) ≤ 4 / 5) nonneg

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- A relative index of three at anchor five still gives its desired product bound. -/
theorem coset_sdiff_five_swap_le {G : Type*} [Group G] [Fintype G]
    (A C : Finset ℕ) (hCA : C ⊆ A) (h5 : 5 ∈ C)
    (lower : ∀ p ∈ C, 3 ≤ p)
    (pair : (C : Set ℕ).Pairwise fun p q => p.Coprime q)
    (safe : ∀ p ∈ C, p ≠ 9 → Nat.Coprime 3 p)
    (K : ℕ → Subgroup G) (a : ℕ → G) (L : Subgroup G) (b : G)
    (full : ∀ p ∈ C, p ≠ 5 →
      (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
        (Nat.card G : ℚ) / ((p * L.index : ℕ) : ℚ))
    (five : (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((3 * L.index : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) * ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
  classical
  let E := C.erase 9
  let r (p : ℕ) := if p = 5 then 3 else p
  have hEC : E ⊆ C := Finset.erase_subset _ _
  have positive : ∀ p ∈ E, 0 < r p := by
    intro p hp
    have hp3 := lower p (hEC hp)
    dsimp [r]
    split_ifs <;> omega
  have cop : (E : Set ℕ).Pairwise fun p q => (r p).Coprime (r q) := by
    intro p hp q hq hpq
    have hp9 := (Finset.mem_erase.mp hp).1
    have hq9 := (Finset.mem_erase.mp hq).1
    by_cases hp5 : p = 5 <;> by_cases hq5 : q = 5
    · exact False.elim (hpq (hp5.trans hq5.symm))
    · simpa only [r, if_pos hp5, if_neg hq5] using safe q (hEC hq) hq9
    · simpa only [r, if_neg hp5, if_pos hq5] using (safe p (hEC hp) hp9).symm
    · simpa only [r, if_neg hp5, if_neg hq5] using pair (hEC hp) (hEC hq) hpq
  have counts : ∀ p ∈ E,
      (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
        (Nat.card G : ℚ) / ((r p * L.index : ℕ) : ℚ) := by
    intro p hp
    by_cases hp5 : p = 5
    · subst p
      simpa only [r, if_pos rfl] using five
    · simpa only [r, if_neg hp5] using full p (hEC hp) hp5
  have bound := coset_sdiff_anchors_index_le A E (hEC.trans hCA) K a r positive cop L b counts
  have product : (∏ p ∈ E, (1 - (1 : ℚ) / r p)) ≤ ∏ p ∈ C, (1 - (1 : ℚ) / p) :=
    five_swap_product_le C h5 lower
  exact bound.trans (mul_le_mul_of_nonneg_left product (by positivity))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Any intersection of two cosets has at most the reciprocal-lcm proportion. -/
theorem right_coset_inter_card_le_lcm {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (a b : G) :
    (((Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)) ∩
      (Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L))).card : ℚ) ≤
      (Nat.card G : ℚ) / Nat.lcm K.index L.index := by
  classical
  let A := Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)
  let B := Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)
  change ((A ∩ B).card : ℚ) ≤ _
  by_cases he : (A ∩ B).Nonempty
  · obtain ⟨c,hc⟩ := he
    have hk : c * a⁻¹ ∈ K := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).2
    have hl : c * b⁻¹ ∈ L := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).2
    have pred (g : G) : g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L ↔ g * c⁻¹ ∈ K ⊓ L := by
      constructor
      · rintro ⟨hgk,hgl⟩
        exact ⟨by simpa [mul_assoc] using K.mul_mem hgk (K.inv_mem hk),
          by simpa [mul_assoc] using L.mul_mem hgl (L.inv_mem hl)⟩
      · rintro ⟨hgk,hgl⟩
        exact ⟨by simpa [mul_assoc] using K.mul_mem hgk hk,
          by simpa [mul_assoc] using L.mul_mem hgl hl⟩
    have eq : A ∩ B = Finset.univ.filter (fun g : G => g * c⁻¹ ∈ K ⊓ L) := by
      ext g
      simpa only [A,B,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] using pred g
    rw [eq, right_coset_card_ratio]
    have divides : Nat.lcm K.index L.index ∣ (K ⊓ L).index :=
      Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
    have positive : 0 < Nat.lcm K.index L.index :=
      Nat.lcm_pos (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) (Nat.pos_of_ne_zero L.index_ne_zero_of_finite)
    have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero (K ⊓ L).index_ne_zero_of_finite) divides
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast positive) (by exact_mod_cast bound)
  · have empty : A ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [empty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- An upper bound on simultaneous avoidance, requiring no coprimality. -/
theorem avoid_two_cosets_le_lcm {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (a b : G) :
    (Nat.card {g : G // g * a⁻¹ ∉ K ∧ g * b⁻¹ ∉ L} : ℚ) ≤
      (Nat.card G : ℚ) * (1 - 1 / (K.index : ℚ) - 1 / (L.index : ℚ) +
        1 / (Nat.lcm K.index L.index : ℚ)) := by
  classical
  let A := Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)
  let B := Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)
  let C := Finset.univ \ (A ∪ B)
  have eq : Finset.univ.filter (fun g : G => g * a⁻¹ ∉ K ∧ g * b⁻¹ ∉ L) = C := by
    ext g
    simp [C,A,B]
  have cardeq : Nat.card {g : G // g * a⁻¹ ∉ K ∧ g * b⁻¹ ∉ L} = C.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, eq]
  have hpart : (C.card : ℚ) + ((A ∪ B).card : ℚ) = Nat.card G := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    simpa only [C, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_add] using
      congrArg (fun n : ℕ => (n : ℚ)) h
  have hsum : ((A ∪ B).card : ℚ) + ((A ∩ B).card : ℚ) = (A.card : ℚ) + B.card := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have ha : (A.card : ℚ) = (Nat.card G : ℚ) / K.index := right_coset_card_ratio K a
  have hb : (B.card : ℚ) = (Nat.card G : ℚ) / L.index := right_coset_card_ratio L b
  have hi : ((A ∩ B).card : ℚ) ≤ (Nat.card G : ℚ) / Nat.lcm K.index L.index :=
    right_coset_inter_card_le_lcm K L a b
  rw [cardeq]
  calc
    (C.card : ℚ) ≤ (Nat.card G : ℚ) - (Nat.card G : ℚ) / K.index -
        (Nat.card G : ℚ) / L.index + (Nat.card G : ℚ) / Nat.lcm K.index L.index := by linarith
    _ = _ := by ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Restrict two cosets inside a third and use their reciprocal-lcm bound there. -/
theorem coset_avoid_two_index_le {G : Type*} [Group G] [Fintype G]
    (L K J : Subgroup G) (b a c : G) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (fullK : (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r * L.index : ℕ) : ℚ))
    (fullJ : (Nat.card {g : G // g * c⁻¹ ∈ J ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((s * L.index : ℕ) : ℚ)) :
    (Nat.card {g : G // g * b⁻¹ ∈ L ∧ g * a⁻¹ ∉ K ∧ g * c⁻¹ ∉ J} : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) *
        (1 - 1 / (r : ℚ) - 1 / (s : ℚ) + 1 / (Nat.lcm r s : ℚ)) := by
  classical
  obtain ⟨u,hu,pu⟩ := coset_restriction_of_index_ratio K L a b r hr fullK
  obtain ⟨v,hv,pv⟩ := coset_restriction_of_index_ratio J L c b s hs fullJ
  let e : {g : G // g * b⁻¹ ∈ L ∧ g * a⁻¹ ∉ K ∧ g * c⁻¹ ∉ J} ≃
      {z : L // z * u⁻¹ ∉ K.subgroupOf L ∧ z * v⁻¹ ∉ J.subgroupOf L} :=
    { toFun := fun y => ⟨⟨y.val * b⁻¹,y.property.1⟩,
        (fun h => y.property.2.1 (by simpa [mul_assoc] using (pu _).mpr h)),
        (fun h => y.property.2.2 (by simpa [mul_assoc] using (pv _).mpr h))⟩
      invFun := fun z => ⟨z.val.val * b, by simp [mul_assoc],
        (fun h => z.property.1 ((pu z.val).mp h)),
        (fun h => z.property.2 ((pv z.val).mp h))⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp }
  have cardL : (Nat.card L : ℚ) = (Nat.card G : ℚ) / L.index := by
    apply (eq_div_iff (by exact_mod_cast L.index_ne_zero_of_finite : (L.index : ℚ) ≠ 0)).mpr
    exact_mod_cast L.card_mul_index
  rw [Nat.card_congr e]
  simpa only [hu,hv,cardL] using avoid_two_cosets_le_lcm (K.subgroupOf L) (J.subgroupOf L) u v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The possible restricted binary and ternary indices give the desired two-factor cost. -/
theorem binary_ternary_avoid_factor (a b r s : ℕ)
    (hr : (a = 4 ∧ r = 4) ∨ (a = 8 ∧ (r = 4 ∨ r = 8)))
    (hs : (b = 3 ∧ s = 3) ∨ (b = 9 ∧ (s = 6 ∨ s = 9))) :
    (1 - 1 / (r : ℚ) - 1 / (s : ℚ) + 1 / (Nat.lcm r s : ℚ)) ≤
      (1 - 1 / (a : ℚ)) * (1 - 1 / (b : ℚ)) := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ <;>
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Index six may be replaced by relative index three or four without losing coprimality with primes above five. -/
theorem six_relative_pairwise (C : Finset ℕ)
    (hC : C ⊆ ({6,7,11,13,17,19,23} : Finset ℕ))
    (r : ℕ) (hr : r = 3 ∨ r = 4 ∨ r = 6) :
    (C : Set ℕ).Pairwise (fun p q =>
      (if p = 6 then r else p).Coprime (if q = 6 then r else q)) := by
  have whole : (({6,7,11,13,17,19,23} : Finset ℕ) : Set ℕ).Pairwise
      (fun p q => (if p = 6 then r else p).Coprime (if q = 6 then r else q)) := by
    rcases hr with rfl | rfl | rfl <;> decide +kernel
  exact whole.mono hC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Uniform index-six overlap yields its standard product factor alongside larger prime anchors. -/
theorem coset_sdiff_six_anchor_le {G : Type*} [Group G] [Fintype G]
    (A C : Finset ℕ) (hCA : C ⊆ A)
    (hC : C ⊆ ({6,7,11,13,17,19,23} : Finset ℕ))
    (K : ℕ → Subgroup G) (a : ℕ → G) (L : Subgroup G) (b : G)
    (r : ℕ) (hr : r = 3 ∨ r = 4 ∨ r = 6)
    (full : ∀ p ∈ C, (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / (((if p = 6 then r else p) * L.index : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) * ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
  classical
  let index (p : ℕ) := if p = 6 then r else p
  have lower : ∀ p ∈ C, 6 ≤ p := by
    intro p hp
    have h := hC hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  have positive : ∀ p ∈ C, 0 < index p := by
    intro p hp
    have h := lower p hp
    dsimp [index]
    split_ifs <;> omega
  have count := coset_sdiff_anchors_index_le A C hCA K a index positive
    (six_relative_pairwise C hC r hr) L b full
  have prod_le : (∏ p ∈ C, (1 - (1 : ℚ) / index p)) ≤ ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
    apply Finset.prod_le_prod
    · intro p hp
      have pos : (0 : ℚ) < index p := by exact_mod_cast positive p hp
      have one : (1 : ℚ) ≤ index p := by exact_mod_cast (positive p hp)
      exact sub_nonneg.mpr ((div_le_one pos).mpr one)
    · intro p hp
      by_cases he : p = 6
      · subst p
        rcases hr with rfl | rfl | rfl <;> norm_num [index]
      · simp only [index,if_neg he,le_refl]
  exact count.trans (mul_le_mul_of_nonneg_left prod_le (by positivity))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The anchor union plus bounds on each residual part controls the full union. -/
theorem coset_union_of_residual_bounds {G : Type*} [Group G] [Fintype G]
    (s A : Finset ℕ) (hAs : A ⊆ s)
    (pairA : (A : Set ℕ).Pairwise fun p q => p.Coprime q)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (f : ℕ → ℚ)
    (residual : ∀ d ∈ s \ A,
      (((Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d)) \
        A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
          (Nat.card G : ℚ) * f d) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (Nat.card G : ℚ) * ((1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) + ∑ d ∈ s \ A, f d) := by
  classical
  let B (d : ℕ) := Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let R := s \ A
  have hU : (U.card : ℚ) = (Nat.card G : ℚ) * (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) :=
    coprime_coset_union_finset_ratio A K a (fun d hd => hi d (hAs hd)) pairA
  have cover : s.biUnion B ⊆ U ∪ R.biUnion (fun d => B d \ U) := by
    intro g hg
    by_cases hu : g ∈ U
    · exact Finset.mem_union_left _ hu
    · obtain ⟨d,hd,hgd⟩ := Finset.mem_biUnion.mp hg
      have hda : d ∉ A := fun h => hu (Finset.mem_biUnion.mpr ⟨d,h,hgd⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_sdiff.mpr ⟨hd,hda⟩,Finset.mem_sdiff.mpr ⟨hgd,hu⟩⟩)
  have counts : (s.biUnion B).card ≤ U.card + ∑ d ∈ R, (B d \ U).card := by
    calc
      _ ≤ (U ∪ R.biUnion (fun d => B d \ U)).card := Finset.card_le_card cover
      _ ≤ U.card + (R.biUnion (fun d => B d \ U)).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
  have countsQ : ((s.biUnion B).card : ℚ) ≤ (U.card : ℚ) + ∑ d ∈ R, ((B d \ U).card : ℚ) := by
    exact_mod_cast counts
  have sums : (∑ d ∈ R, ((B d \ U).card : ℚ)) ≤ (Nat.card G : ℚ) * ∑ d ∈ R, f d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum residual
  change ((s.biUnion B).card : ℚ) ≤
    (Nat.card G : ℚ) * ((1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) + ∑ d ∈ R, f d)
  rw [mul_add,← hU]
  exact countsQ.trans (add_le_add (le_refl (U.card : ℚ)) sums)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem five_anchor_residual_bound {G : Type*} [Group G] [Fintype G]
    (s A : Finset ℕ) (hAs : A ⊆ s) (lower_s : ∀ d ∈ s, 3 ≤ d)
    (pairA : (A : Set ℕ).Pairwise fun p q => p.Coprime q)
    (safe : 3 ∉ A → ∀ p ∈ A, p ≠ 9 → Nat.Coprime 3 p)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ))
    (uniform_five : 5 ∈ s → ∀ d ∈ s, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ s ∧ d = 10) → r = 5) ∧
      (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ))
    (d : ℕ) (hd : d ∈ s \ A) :
    (((Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      (Nat.card G : ℚ) * ((∏ p ∈ A.filter
        (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ p.Coprime d),
          (1 - (1 : ℚ) / p)) / d) := by
  classical
  let R := s \ A
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let Q : ℚ := Nat.card G
  let C (d : ℕ) := A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime p d)
  let f (d : ℕ) : ℚ := (∏ p ∈ C d, (1 - (1 : ℚ) / p)) / d
  have hRs : R ⊆ s := Finset.sdiff_subset
  change ((B d \ U).card : ℚ) ≤ Q * f d
  have hCA : C d ⊆ A := Finset.filter_subset _ _
  have pairC : (C d : Set ℕ).Pairwise fun p q => p.Coprime q :=
    fun _ hp _ hq hne => pairA (hCA hp) (hCA hq) hne
  have lowerC : ∀ p ∈ C d, 3 ≤ p := fun p hp => lower_s p (hAs (hCA hp))
  have standard (p : ℕ) (hp : p ∈ C d) (good : p = 3 ∨ p = 4 ∨ p.Coprime d) :
      (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
    have hps := hAs (hCA hp)
    rcases good with rfl | rfl | cop
    · have hd3 : d ≠ 3 := by
        intro he
        subst d
        exact (Finset.mem_sdiff.mp hd).2 (hCA hp)
      have h := uniform_three hps d (hRs hd) hd3
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
        hi d (hRs hd)] using h
    · have hd4 : d ≠ 4 := by
        intro he
        subst d
        exact (Finset.mem_sdiff.mp hd).2 (hCA hp)
      have h := uniform_four hps d (hRs hd) hd4
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
        hi d (hRs hd)] using h
    · have cop' : (K p).index.Coprime (K d).index := by
        rw [hi p hps, hi d (hRs hd)]
        exact cop
      have h := right_coset_inter_card_ratio (K p) (K d) cop' (a p) (a d)
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
        hi p hps] using h
  have others (p : ℕ) (hp : p ∈ C d) (hp5 : p ≠ 5) :
      (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
    apply standard p hp
    rcases (Finset.mem_filter.mp hp).2 with h3 | h4 | h5 | cop
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)
    · exact False.elim (hp5 h5.1)
    · exact Or.inr (Or.inr cop)
  by_cases use_five : 5 ∈ C d ∧ (3 ∉ A ∨ d = 10)
  · have hd5 : d ≠ 5 := by
      intro he
      subst d
      exact (Finset.mem_sdiff.mp hd).2 (hCA use_five.1)
    obtain ⟨r, options, at_ten, ratio⟩ := uniform_five (hAs (hCA use_five.1)) d (hRs hd) hd5
    have ratio' : (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * (K d).index : ℕ) : ℚ) := by
      simpa only [hi d (hRs hd)] using ratio
    rcases options with rfl | rfl
    · have no_three : 3 ∉ A := by
        intro h3A
        rcases use_five.2 with h3 | hd10
        · exact h3 h3A
        · have bad := at_ten ⟨hAs h3A, hd10⟩
          omega
      have bound := coset_sdiff_five_swap_le A (C d) hCA use_five.1 lowerC pairC
        (fun p hp hp9 => safe no_three p (hCA hp) hp9) K a (K d) (a d) others ratio'
      simpa [B, U, Q, f, hi d (hRs hd), div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound
    · have full (p : ℕ) (hp : p ∈ C d) :
          (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
            (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
        by_cases hp5 : p = 5
        · subst p
          exact ratio'
        · exact others p hp hp5
      have bound := coset_sdiff_anchor_union_le A (C d) hCA K a
        (fun p hp => hi p (hAs (hCA hp))) pairC (K d) (a d) full
      simpa [B, U, Q, f, hi d (hRs hd), div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound
  · have full (p : ℕ) (hp : p ∈ C d) :
        (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
      apply standard p hp
      rcases (Finset.mem_filter.mp hp).2 with h3 | h4 | h5 | cop
      · exact Or.inl h3
      · exact Or.inr (Or.inl h4)
      · rcases h5 with ⟨rfl, extra⟩
        exact False.elim (use_five ⟨hp, extra⟩)
      · exact Or.inr (Or.inr cop)
    have bound := coset_sdiff_anchor_union_le A (C d) hCA K a
      (fun p hp => hi p (hAs (hCA hp))) pairC (K d) (a d) full
    simpa [B, U, Q, f, hi d (hRs hd), div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Count with index six and larger prime anchors when all index-six restrictions remain nonempty. -/
theorem coset_union_six_anchor_bound {G : Type*} [Group G] [Fintype G]
    (s A : Finset ℕ) (hAs : A ⊆ s) (h6 : 6 ∈ A)
    (hA : A ⊆ ({6,7,11,13,17,19,23} : Finset ℕ))
    (pairA : (A : Set ℕ).Pairwise fun p q => p.Coprime q)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_six : ∀ d ∈ s, d ≠ 6 → ∃ r : ℕ,
      (r = 3 ∨ r = 4 ∨ r = 6) ∧
      (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ)) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (Nat.card G : ℚ) * ((1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) +
        ∑ d ∈ s \ A, (∏ p ∈ A.filter (fun p => p = 6 ∨ p.Coprime d), (1 - (1 : ℚ) / p)) / d) := by
  apply coset_union_of_residual_bounds s A hAs pairA K a hi
  intro d hd
  have hds := (Finset.mem_sdiff.mp hd).1
  have hd6 : d ≠ 6 := fun he => (Finset.mem_sdiff.mp hd).2 (he ▸ h6)
  obtain ⟨r,hr,ratio⟩ := uniform_six d hds hd6
  let C := A.filter (fun p => p = 6 ∨ p.Coprime d)
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have full (p : ℕ) (hp : p ∈ C) :
      (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / (((if p = 6 then r else p) * (K d).index : ℕ) : ℚ) := by
    by_cases he : p = 6
    · subst p
      simpa [hi d hds] using ratio
    · have cop : p.Coprime d := ((Finset.mem_filter.mp hp).2).resolve_left he
      have cop' : (K p).index.Coprime (K d).index := by rw [hi p (hAs (hCA hp)),hi d hds]; exact cop
      have count := right_coset_inter_card_ratio (K p) (K d) cop' (a p) (a d)
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.filter_and,
        if_neg he,hi p (hAs (hCA hp))] using count
  have bound := coset_sdiff_six_anchor_le A C hCA (hCA.trans hA) K a (K d) (a d) r hr full
  simpa [C,hi d hds,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using bound


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Swap the two cosets in a full-intersection count, retaining the integral relative index. -/
theorem coset_inter_swap_ratio {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (a b : G) (r : ℕ) (hr : 0 < r)
    (full : (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r * L.index : ℕ) : ℚ)) :
    ∃ t : ℕ, 0 < t ∧ t * K.index = r * L.index ∧
      (Nat.card {g : G // g * b⁻¹ ∈ L ∧ g * a⁻¹ ∈ K} : ℚ) =
        (Nat.card G : ℚ) / ((t * K.index : ℕ) : ℚ) := by
  obtain ⟨_,hindex,_⟩ := coset_restriction_of_index_ratio K L a b r hr full
  change K.relIndex L = r at hindex
  have left := Subgroup.relIndex_mul_index (H := K ⊓ L) (K := L) inf_le_right
  have right := Subgroup.relIndex_mul_index (H := L ⊓ K) (K := K) inf_le_right
  rw [Subgroup.inf_relIndex_right,hindex] at left
  rw [Subgroup.inf_relIndex_right,inf_comm] at right
  have eq : L.relIndex K * K.index = r * L.index := right.trans left.symm
  refine ⟨L.relIndex K,Nat.pos_of_ne_zero (L.subgroupOf K).index_ne_zero_of_finite,eq,?_⟩
  have cards : Nat.card {g : G // g * b⁻¹ ∈ L ∧ g * a⁻¹ ∈ K} =
      Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl G) (fun g => and_comm)
  rw [cards,eq]
  exact full

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The small binary/ternary anchors give their full desired product bound inside the index-six coset. -/
theorem six_residual_two_powers_le {G : Type*} [Group G] [Fintype G]
    (s A : Finset ℕ) (hAs : A ⊆ s) (p2 p3 : ℕ)
    (hp2 : p2 = 4 ∨ p2 = 8) (hp3 : p3 = 3 ∨ p3 = 9)
    (h2A : p2 ∈ A) (h3A : p3 ∈ A) (h6 : 6 ∈ s)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (full3 : 3 ∈ s → (Nat.card {g : G // g * (a 3)⁻¹ ∈ K 3 ∧ g * (a 6)⁻¹ ∈ K 6} : ℚ) =
      (Nat.card G : ℚ) / ((3 * 6 : ℕ) : ℚ))
    (full4 : 4 ∈ s → (Nat.card {g : G // g * (a 4)⁻¹ ∈ K 4 ∧ g * (a 6)⁻¹ ∈ K 6} : ℚ) =
      (Nat.card G : ℚ) / ((4 * 6 : ℕ) : ℚ))
    (full6 : ∀ d ∈ s, d ≠ 6 → ∃ r : ℕ, (r = 3 ∨ r = 4 ∨ r = 6) ∧
      (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * (a 6)⁻¹ ∈ K 6)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      (Nat.card G : ℚ) * ((1 - 1 / (p2 : ℚ)) * (1 - 1 / (p3 : ℚ)) / 6) := by
  classical
  have h2s := hAs h2A
  have h3s := hAs h3A
  have data2 : ∃ r : ℕ, 0 < r ∧ ((p2 = 4 ∧ r = 4) ∨ (p2 = 8 ∧ (r = 4 ∨ r = 8))) ∧
      (Nat.card {g : G // g * (a p2)⁻¹ ∈ K p2 ∧ g * (a 6)⁻¹ ∈ K 6} : ℚ) =
        (Nat.card G : ℚ) / ((r * (K 6).index : ℕ) : ℚ) := by
    rcases hp2 with rfl | rfl
    · refine ⟨4,by decide,Or.inl ⟨rfl,rfl⟩,?_⟩
      simpa only [hi 6 h6] using full4 h2s
    · obtain ⟨r,opts,ratio⟩ := full6 8 h2s (by decide)
      have positive : 0 < r := by omega
      have ratio' : (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a 8)⁻¹ ∈ K 8} : ℚ) =
          (Nat.card G : ℚ) / ((r * (K 8).index : ℕ) : ℚ) := by simpa only [hi 8 h2s] using ratio
      obtain ⟨t,ht,product,count⟩ := coset_inter_swap_ratio (K 6) (K 8) (a 6) (a 8) r positive ratio'
      rw [hi 6 h6,hi 8 h2s] at product
      have choices : t = 4 ∨ t = 8 := by rcases opts with h | h | h <;> rw [h] at product <;> omega
      exact ⟨t,ht,Or.inr ⟨rfl,choices⟩,count⟩
  have data3 : ∃ t : ℕ, 0 < t ∧ ((p3 = 3 ∧ t = 3) ∨ (p3 = 9 ∧ (t = 6 ∨ t = 9))) ∧
      (Nat.card {g : G // g * (a p3)⁻¹ ∈ K p3 ∧ g * (a 6)⁻¹ ∈ K 6} : ℚ) =
        (Nat.card G : ℚ) / ((t * (K 6).index : ℕ) : ℚ) := by
    rcases hp3 with rfl | rfl
    · refine ⟨3,by decide,Or.inl ⟨rfl,rfl⟩,?_⟩
      simpa only [hi 6 h6] using full3 h3s
    · obtain ⟨r,opts,ratio⟩ := full6 9 h3s (by decide)
      have positive : 0 < r := by omega
      have ratio' : (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a 9)⁻¹ ∈ K 9} : ℚ) =
          (Nat.card G : ℚ) / ((r * (K 9).index : ℕ) : ℚ) := by simpa only [hi 9 h3s] using ratio
      obtain ⟨t,ht,product,count⟩ := coset_inter_swap_ratio (K 6) (K 9) (a 6) (a 9) r positive ratio'
      rw [hi 6 h6,hi 9 h3s] at product
      have choices : t = 6 ∨ t = 9 := by rcases opts with h | h | h <;> rw [h] at product <;> omega
      exact ⟨t,ht,Or.inr ⟨rfl,choices⟩,count⟩
  obtain ⟨r,hr,hropts,hratio⟩ := data2
  obtain ⟨t,ht,htopts,tratio⟩ := data3
  have pair := coset_avoid_two_index_le (K 6) (K p2) (K p3) (a 6) (a p2) (a p3) r t hr ht hratio tratio
  have factor := binary_ternary_avoid_factor p2 p3 r t hropts htopts
  have refined := pair.trans (mul_le_mul_of_nonneg_left factor
    (by positivity : (0 : ℚ) ≤ (Nat.card G : ℚ) / (K 6).index))
  have subset : ((Finset.univ.filter (fun g : G => g * (a 6)⁻¹ ∈ K 6)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))) ⊆
      Finset.univ.filter (fun g => g * (a 6)⁻¹ ∈ K 6 ∧ g * (a p2)⁻¹ ∉ K p2 ∧ g * (a p3)⁻¹ ∉ K p3) := by
    intro g hg
    obtain ⟨hg6,hout⟩ := Finset.mem_sdiff.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg6).2,?_,?_⟩
    · intro h
      exact hout (Finset.mem_biUnion.mpr ⟨p2,h2A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    · intro h
      exact hout (Finset.mem_biUnion.mpr ⟨p3,h3A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have count := Finset.card_le_card subset
  have countQ : (((Finset.univ.filter (fun g : G => g * (a 6)⁻¹ ∈ K 6)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a p2)⁻¹ ∉ K p2 ∧ g * (a p3)⁻¹ ∉ K p3} : ℚ) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using (show (_ : ℚ) ≤ _ by exact_mod_cast count)
  simpa [hi 6 h6,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using countQ.trans refined

end CosetCover

namespace CosetCover
open scoped BigOperators Classical

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
set_option synthInstance.maxSize 16384 in
theorem fifteen_coset_union_bound {G : Type} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 15)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ))
    (uniform_five : 5 ∈ s → ∀ d ∈ s, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ s ∧ d = 10) → r = 5) ∧
      (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ))
    (uniform_six : 6 ∈ s → 12 ∈ s → ∀ d ∈ s, d ≠ 6 → ∃ r : ℕ,
      (r = 3 ∨ r = 4 ∨ r = 6) ∧
      (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ))
    (forbidden_products : ∀ c ∈ s, c = 3 ∨ c = 4 → ∀ d ∈ s, d ≠ c → c * d ∉ s)
 :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (1999 / 2000) * (Nat.card G : ℚ) := by



  let Compatible (full s : Finset ℕ) : Prop :=
    ∀ c ∈ full, ∀ d ∈ s, d ≠ c → c * d ∉ s

  letI compatibleDecidable (full s : Finset ℕ) : Decidable (Compatible full s) := by
    unfold Compatible
    infer_instance

  have compatible_mono {full s t : Finset ℕ} (h : Compatible full s) (ht : t ⊆ s) :
      Compatible full t := by
    intro c hc d hd hdc hprod
    exact h c hc d (ht hd) hdc (ht hprod)


  have sum_le_cover {α I : Type} [DecidableEq α] [Fintype I]
      (T : Finset α) (blocks : I → Finset α) (f : α → ℚ)
      (nonneg : ∀ d, 0 ≤ f d)
      (cover : ∀ d ∈ T, f d ≠ 0 → ∃ i, d ∈ blocks i) :
      (∑ d ∈ T, f d) ≤ ∑ i, ∑ d ∈ T ∩ blocks i, f d := by
    classical
    have point (d : α) (hd : d ∈ T) : f d ≤ ∑ i, if d ∈ blocks i then f d else 0 := by
      by_cases hz : f d = 0
      · simp [hz]
      · obtain ⟨i,hi⟩ := cover d hd hz
        have h := Finset.single_le_sum
          (s := Finset.univ) (f := fun i => if d ∈ blocks i then f d else 0)
          (fun j _ => by split_ifs; exact nonneg d; exact le_rfl) (Finset.mem_univ i)
        simpa only [if_pos hi] using h
    calc
      _ ≤ ∑ d ∈ T, ∑ i, if d ∈ blocks i then f d else 0 := Finset.sum_le_sum point
      _ = ∑ i, ∑ d ∈ T, if d ∈ blocks i then f d else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        congr 1




  let blockNatCap (full forced block : Finset ℕ) (weight : ℕ → ℕ) : ℕ :=
    if ∀ d ∈ block, weight d = 0 then 0 else
      block.powerset.sup (fun U => if Compatible full (U ∪ forced) then ∑ d ∈ U, weight d else 0)

  have block_nat_sum_le (full forced block U : Finset ℕ) (weight : ℕ → ℕ)
      (hU : U ⊆ block) (good : Compatible full (U ∪ forced)) :
      (∑ d ∈ U, weight d) ≤ blockNatCap full forced block weight := by
    by_cases zeros : ∀ d ∈ block, weight d = 0
    · dsimp only [blockNatCap]; rw [if_pos zeros]
      exact le_of_eq (Finset.sum_eq_zero (fun d hd => zeros d (hU hd)))
    · dsimp only [blockNatCap]; rw [if_neg zeros]
      have h := Finset.le_sup (f := fun U : Finset ℕ =>
        if Compatible full (U ∪ forced) then ∑ d ∈ U, weight d else 0)
        (Finset.mem_powerset.mpr hU)
      simpa only [if_pos good] using h


  have sum_cost_le_integer_blocks {I : Type} [Fintype I]
      (s A forced full : Finset ℕ) (blocks : I → Finset ℕ) (cost : ℕ → ℚ)
      (weight : ℕ → ℕ) (baseline denominator budget : ℕ) (base bound : ℚ)
      (hA : A ⊆ forced) (hforced : forced ⊆ s) (size : s.card ≤ budget)
      (good : Compatible full s) (positive : 0 < denominator)
      (point : ∀ d ∈ s \ forced, cost d ≤ ((baseline + weight d : ℕ) : ℚ) / denominator)
      (cover : ∀ d ∈ s \ forced, weight d ≠ 0 → ∃ i : I, d ∈ blocks i)
      (numeric : base + (∑ d ∈ forced \ A, cost d) +
        (((budget - forced.card) * baseline + ∑ i : I, blockNatCap full forced (blocks i) weight : ℕ) : ℚ) /
          denominator ≤ bound) :
      base + (∑ d ∈ s \ A, cost d) ≤ bound := by
    classical
    let T := s \ forced
    let excess (d : ℕ) : ℚ := (weight d : ℚ) / denominator
    have hT : T ⊆ s := Finset.sdiff_subset
    have coverT : ∀ d ∈ T, excess d ≠ 0 → ∃ i : I, d ∈ blocks i := by
      intro d hd hnz
      apply cover d hd
      intro hz
      exact hnz (by simp [excess,hz])
    have covered := sum_le_cover T blocks excess (fun d => by dsimp [excess]; positivity) coverT
    have caps : (∑ d ∈ T, excess d) ≤
        ((∑ i : I, blockNatCap full forced (blocks i) weight : ℕ) : ℚ) / denominator := by
      calc
        _ ≤ ∑ i : I, ∑ d ∈ T ∩ blocks i, excess d := covered
        _ ≤ ∑ i : I, (blockNatCap full forced (blocks i) weight : ℚ) / denominator := by
          apply Finset.sum_le_sum
          intro i _
          have h := block_nat_sum_le full forced (blocks i) (T ∩ blocks i) weight
            Finset.inter_subset_right
            (compatible_mono good (Finset.union_subset (Finset.inter_subset_left.trans hT) hforced))
          have hc : ((∑ d ∈ T ∩ blocks i, weight d : ℕ) : ℚ) ≤ blockNatCap full forced (blocks i) weight := by
            exact_mod_cast h
          simpa only [excess,Nat.cast_sum,Finset.sum_div] using
            div_le_div_of_nonneg_right hc (by positivity : (0 : ℚ) ≤ denominator)
        _ = _ := by rw [Nat.cast_sum, Finset.sum_div]
    have card_nat : T.card ≤ budget - forced.card := by
      have eq : T.card + forced.card = s.card := Finset.card_sdiff_add_card_eq_card hforced
      omega
    have card_rat : (T.card : ℚ) ≤ ((budget - forced.card : ℕ) : ℚ) := by exact_mod_cast card_nat
    have total : (∑ d ∈ T, cost d) ≤
        (((budget - forced.card) * baseline + ∑ i : I, blockNatCap full forced (blocks i) weight : ℕ) : ℚ) /
          denominator := by
      calc
        _ ≤ ∑ d ∈ T, ((baseline + weight d : ℕ) : ℚ) / denominator := Finset.sum_le_sum point
        _ = (T.card : ℚ) * baseline / denominator + (∑ d ∈ T, excess d) := by
          simp only [Nat.cast_add,add_div,Finset.sum_add_distrib,Finset.sum_const,
            nsmul_eq_mul,excess]
          ring
        _ ≤ ((budget - forced.card : ℕ) : ℚ) * baseline / denominator +
            ((∑ i : I, blockNatCap full forced (blocks i) weight : ℕ) : ℚ) / denominator :=
          add_le_add (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right card_rat (Nat.cast_nonneg baseline)) (Nat.cast_nonneg denominator)) caps
        _ = _ := by push_cast; ring
    have partition : s \ A = (forced \ A) ∪ T := by
      ext d
      constructor
      · intro hd
        obtain ⟨hds,hdA⟩ := Finset.mem_sdiff.mp hd
        by_cases hf : d ∈ forced
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hf,hdA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hds,hf⟩)
      · intro hd
        rcases Finset.mem_union.mp hd with hd | hd
        · obtain ⟨hf,ha⟩ := Finset.mem_sdiff.mp hd
          exact Finset.mem_sdiff.mpr ⟨hforced hf,ha⟩
        · obtain ⟨hs,hf⟩ := Finset.mem_sdiff.mp hd
          exact Finset.mem_sdiff.mpr ⟨hs,fun ha => hf (hA ha)⟩
    have disjoint : Disjoint (forced \ A) T := by
      apply Finset.disjoint_left.mpr
      intro d hf ht
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mp hf).1
    rw [partition, Finset.sum_union disjoint]
    linarith



  let catalogList (p2 p3 : ℕ) : List ℕ :=
    if p2 = 0 then (if p3 = 0 then [5, 7, 11] else if p3 = 3 then [5, 7, 11, 13, 17, 19] else [5, 7, 11]) else if p2 = 4 then (if p3 = 0 then [5, 7, 11, 13, 17, 19, 23] else if p3 = 3 then [5, 7, 11, 13, 17] else [5, 7, 11, 13, 17, 19]) else (if p3 = 0 then [5, 7, 11, 13] else if p3 = 3 then [5, 7, 11, 13, 17, 19, 23] else [5, 7, 11, 13, 17, 19])

  let catalog (p2 p3 : ℕ) : Finset ℕ := (catalogList p2 p3).toFinset

  let blocks_0_0_0 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({12} : Finset ℕ), ({13} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({25} : Finset ℕ)]

  let blocks_0_0_1 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({13} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({25} : Finset ℕ)]

  let blocks_0_0_2 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({13} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ)]

  let blocks_0_3_0 : List (Finset ℕ) :=
    [({9,27} : Finset ℕ), ({10,30} : Finset ℕ), ({12} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ)]

  let blocks_0_3_1 : List (Finset ℕ) :=
    [({9,27} : Finset ℕ), ({10,30} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ), ({35} : Finset ℕ)]

  let blocks_0_3_2 : List (Finset ℕ) :=
    [({9,27} : Finset ℕ), ({10,30} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ)]

  let blocks_0_9_0 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({12} : Finset ℕ), ({13} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ)]

  let blocks_0_9_1 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({13} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ)]

  let blocks_0_9_2 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({13} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({24} : Finset ℕ)]

  let blocks_4_0_0 : List (Finset ℕ) :=
    [({8} : Finset ℕ), ({10} : Finset ℕ), ({12} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({24} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ)]

  let blocks_4_0_1 : List (Finset ℕ) :=
    [({8} : Finset ℕ), ({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ), ({27} : Finset ℕ)]

  let blocks_4_0_2 : List (Finset ℕ) :=
    [({8} : Finset ℕ), ({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ)]

  let blocks_4_3_0 : List (Finset ℕ) :=
    [({8,24} : Finset ℕ), ({9} : Finset ℕ), ({10,30} : Finset ℕ), ({14} : Finset ℕ), ({15,20} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({25} : Finset ℕ)]

  let blocks_4_3_1 : List (Finset ℕ) :=
    [({8} : Finset ℕ), ({9} : Finset ℕ), ({10,30} : Finset ℕ), ({14} : Finset ℕ), ({15,20} : Finset ℕ), ({16} : Finset ℕ), ({19} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({25} : Finset ℕ)]

  let blocks_4_3_2 : List (Finset ℕ) :=
    []

  let blocks_4_9_0 : List (Finset ℕ) :=
    [({8} : Finset ℕ), ({10} : Finset ℕ), ({12} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({27} : Finset ℕ)]

  let blocks_4_9_1 : List (Finset ℕ) :=
    [({8} : Finset ℕ), ({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({27} : Finset ℕ)]

  let blocks_4_9_2 : List (Finset ℕ) :=
    [({8} : Finset ℕ), ({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({27} : Finset ℕ)]

  let blocks_8_0_0 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({12} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({26} : Finset ℕ)]

  let blocks_8_0_1 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({26} : Finset ℕ)]

  let blocks_8_0_2 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({17} : Finset ℕ), ({18} : Finset ℕ), ({19} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ)]

  let blocks_8_3_0 : List (Finset ℕ) :=
    [({9,27} : Finset ℕ), ({10,30} : Finset ℕ), ({12} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ)]

  let blocks_8_3_1 : List (Finset ℕ) :=
    [({9,27} : Finset ℕ), ({10,30} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ), ({32} : Finset ℕ), ({35} : Finset ℕ)]

  let blocks_8_3_2 : List (Finset ℕ) :=
    [({9,27} : Finset ℕ), ({10,30} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({25} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ)]

  let blocks_8_9_0 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({12} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ)]

  let blocks_8_9_1 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ), ({26} : Finset ℕ), ({28} : Finset ℕ), ({30} : Finset ℕ)]

  let blocks_8_9_2 : List (Finset ℕ) :=
    [({10} : Finset ℕ), ({14} : Finset ℕ), ({15} : Finset ℕ), ({16} : Finset ℕ), ({18} : Finset ℕ), ({20} : Finset ℕ), ({21} : Finset ℕ), ({22} : Finset ℕ), ({23} : Finset ℕ), ({24} : Finset ℕ)]

  let selectedBlocks (p2 p3 state : ℕ) : List (Finset ℕ) :=
    if p2 = 0 then (if p3 = 0 then (if state = 0 then blocks_0_0_0 else if state = 1 then blocks_0_0_1 else blocks_0_0_2) else if p3 = 3 then (if state = 0 then blocks_0_3_0 else if state = 1 then blocks_0_3_1 else blocks_0_3_2) else (if state = 0 then blocks_0_9_0 else if state = 1 then blocks_0_9_1 else blocks_0_9_2)) else if p2 = 4 then (if p3 = 0 then (if state = 0 then blocks_4_0_0 else if state = 1 then blocks_4_0_1 else blocks_4_0_2) else if p3 = 3 then (if state = 0 then blocks_4_3_0 else if state = 1 then blocks_4_3_1 else blocks_4_3_2) else (if state = 0 then blocks_4_9_0 else if state = 1 then blocks_4_9_1 else blocks_4_9_2)) else (if p3 = 0 then (if state = 0 then blocks_8_0_0 else if state = 1 then blocks_8_0_1 else blocks_8_0_2) else if p3 = 3 then (if state = 0 then blocks_8_3_0 else if state = 1 then blocks_8_3_1 else blocks_8_3_2) else (if state = 0 then blocks_8_9_0 else if state = 1 then blocks_8_9_1 else blocks_8_9_2))



  let IntegerCase := Bool × ℕ × ℕ × List ℕ × ℕ × List ℕ

  let integerCase_0_0 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if state = 0 then ⟨false,3023280,111546435,[0,0,0,0,0,0,0,0,0,0,3930264,0,2771340,2325600,2771340,1612416,1322685,1067040,839800,636480,453492,839800,453492],42010995,[]⟩ else if state = 1 then ⟨false,3023280,111546435,[0,0,0,0,0,0,0,0,0,0,3930264,0,0,2325600,2771340,1612416,1322685,1067040,839800,636480,453492,839800,453492],42010995,[0,0,0,0,0,0,11589240]⟩ else ⟨false,151164,4849845,[0,0,0,0,0,0,0,0,0,0,151164,0,0,81396,100776,50388,37791,26676,16796,7956,0,16796],1826565,[0,0,0,0,0,0,503880,0,0,0,0,0,251940]⟩)
        else (if state = 0 then ⟨false,31870410,1115464350,[0,0,0,0,0,0,0,0,0,0,44618574,0,31870410,26967270,31870410,19122246,15935205,13123110,10623470,8386950,6374082,10623470,2897310,1385670],350574510,[]⟩ else if state = 1 then ⟨false,31870410,1115464350,[0,0,0,0,0,0,0,0,0,0,44618574,0,0,26967270,31870410,19122246,15935205,13123110,10623470,8386950,6374082,10623470,2897310,1385670],350574510,[0,0,0,0,0,0,127481640]⟩ else ⟨false,1511640,48498450,[0,0,0,0,0,0,0,0,0,0,1813968,0,0,1046520,1259700,705432,566865,444600,335920,238680,151164,335920],15242370,[0,0,0,0,0,0,5542680,0,0,0,0,0,2771340]⟩))
      else (if 11 ∈ P then
          (if state = 0 then ⟨false,20281170,669278610,[0,0,0,0,0,0,0,0,0,0,28393638,0,20281170,17160990,14486550,12168702,10140585,8351070,6760390,5337150,4056234,2897310,4056234,881790],182530530,[]⟩ else if state = 1 then ⟨false,20281170,669278610,[0,0,0,0,0,0,0,0,0,0,28393638,0,0,17160990,14486550,12168702,10140585,8351070,6760390,5337150,4056234,2897310,4056234,881790],182530530,[0,0,0,0,0,0,81124680]⟩ else ⟨false,1007760,29099070,[0,0,0,0,0,0,0,0,0,0,1108536,0,0,620160,503880,403104,314925,237120,167960,106080,50388,0,50388],7936110,[0,0,0,0,0,0,3527160,0,0,0,0,0,1763580]⟩)
        else (if state = 0 then ⟨false,1070845776,33463930500,[0,0,0,0,0,0,0,0,0,0,1606268664,0,1160082924,988473024,841378824,713897184,602350749,503927424,416440024,338161824,267711444,203970624,146024424,93117024,44618574],6692786100,[]⟩ else if state = 1 then ⟨false,1070845776,33463930500,[0,0,0,0,0,0,0,0,0,0,1606268664,0,0,988473024,841378824,713897184,602350749,503927424,416440024,338161824,267711444,203970624,146024424,93117024,44618574],6692786100,[0,0,0,0,0,0,4461857400]⟩ else ⟨false,232792560,6692786100,[0,0,0,0,0,0,0,0,0,0,302630328,0,0,179071200,149652360,124156032,101846745,82162080,64664600,49008960,34918884,22170720,10581480],1338557220,[0,0,0,0,0,0,892371480,0,0,0,0,0,446185740]⟩)))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if state = 0 then ⟨false,2897310,89237148,[0,0,0,0,0,0,0,0,0,0,4056234,0,2897310,2451570,2897310,1738386,1448655,1193010,965770,762450,579462,965770,579462,125970],19701708,[]⟩ else if state = 1 then ⟨false,2897310,89237148,[0,0,0,0,0,0,0,0,0,0,4056234,0,0,2451570,2897310,1738386,1448655,1193010,965770,762450,579462,965770,579462,125970],19701708,[0,0,0,0,0,0,11589240]⟩ else ⟨true,15116400,535422888,[0,0,0,0,0,0,0,0,0,0,19651320,0,0,11628000,13856700,8062080,6613425,5335200,4199000,3182400,2267460,4199000,2267460],187745688,[0,0,0,0,0,0,0,0,0,0,0,0,28973100]⟩)
        else (if state = 0 then ⟨false,31870410,892371480,[0,0,0,0,0,0,0,0,0,0,44618574,0,31870410,26967270,31870410,19122246,15935205,13123110,10623470,8386950,6374082,10623470,2897310,1385670],127481640,[]⟩ else if state = 1 then ⟨false,31870410,892371480,[0,0,0,0,0,0,0,0,0,0,44618574,0,0,26967270,31870410,19122246,15935205,13123110,10623470,8386950,6374082,10623470,2897310,1385670],127481640,[0,0,0,0,0,0,127481640]⟩ else ⟨true,31870410,1070845776,[0,0,0,0,0,0,0,0,0,0,44618574,0,0,26967270,31870410,19122246,15935205,13123110,10623470,8386950,6374082,10623470,2897310,1385670],305955936,[0,0,0,0,0,0,0,0,0,0,0,0,63740820]⟩))
      else (if 11 ∈ P then
          (if state = 0 then ⟨false,97349616,2677114440,[0,0,0,0,0,0,0,0,0,0,146024424,0,105462084,89861184,76488984,64899744,54759159,45811584,37858184,30741984,24337404,18542784,24337404,8465184,4056234],243374040,[]⟩ else if state = 1 then ⟨false,97349616,2677114440,[0,0,0,0,0,0,0,0,0,0,146024424,0,0,89861184,76488984,64899744,54759159,45811584,37858184,30741984,24337404,18542784,24337404,8465184,4056234],243374040,[0,0,0,0,0,0,405623400]⟩ else ⟨true,101405850,3212537328,[0,0,0,0,0,0,0,0,0,0,141968190,0,0,85804950,72432750,60843510,50702925,41755350,33801950,26685750,20281170,14486550,20281170,4408950],778796928,[0,0,0,0,0,0,0,0,0,0,0,0,202811700]⟩)
        else (if state = 0 then ⟨false,1029659400,26771144400,[0,0,0,0,0,0,0,0,0,0,1647455040,0,1201269300,1029659400,882565200,755083560,643537125,545113800,457626400,379348200,308897820,245157000,187210800,134303400,85804950,41186376],0,[]⟩ else if state = 1 then ⟨false,1029659400,26771144400,[0,0,0,0,0,0,0,0,0,0,1647455040,0,0,1029659400,882565200,755083560,643537125,545113800,457626400,379348200,308897820,245157000,187210800,134303400,85804950,41186376],0,[0,0,0,0,0,0,4461857400]⟩ else ⟨true,223092870,6425074656,[0,0,0,0,0,0,0,0,0,0,312330018,0,0,188770890,159352050,133855722,111546435,91861770,74364290,58708650,44618574,31870410,20281170,9699690],1070845776,[0,0,0,0,0,0,0,0,0,0,0,0,446185740]⟩))))

  let integerCase_0_3 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,27648,1616615,[0,0,0,0,0,0,0,0,0,33792,27648,0,18432,0,18432,0,6912,0,3072,0,6912],1063655,[]⟩ else if state = 1 then ⟨false,24871,1616615,[0,0,0,0,0,0,0,0,0,36569,30425,0,0,0,21209,0,9689,0,0,0,9689,0,2777,0,0,2777],1063655,[0,0,0,0,0,0,92160]⟩ else ⟨false,27648,1616615,[0,0,0,0,0,0,0,0,0,33792,27648,0,0,0,18432,0,6912,0,0,0,6912],1063655,[0,0,0,0,0,0,92160,0,0,0,0,0,46080]⟩)
              else (if state = 0 then ⟨false,92160,5870865,[0,0,0,0,0,0,0,0,0,143360,119808,0,84480,0,84480,0,40320,0,25600,0,40320,0,13824,0,0,13824],3751185,[]⟩ else if state = 1 then ⟨false,90321,5870865,[0,0,0,0,0,0,0,0,0,145199,121647,0,0,0,86319,0,42159,0,0,0,42159,0,15663,1839,0,15663],3751185,[0,0,0,0,0,0,353280]⟩ else ⟨false,92160,5870865,[0,0,0,0,0,0,0,0,0,143360,119808,0,0,0,84480,0,40320,0,0,0,40320,0,13824,0,0,13824],3751185,[0,0,0,0,0,0,353280,0,0,0,0,0,176640]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,34560,2187185,[0,0,0,0,0,0,0,0,0,53760,44928,0,31680,0,31680,0,15120,0,9600,0,15120,0,5184,0,0,5184],1392305,[]⟩ else if state = 1 then ⟨false,33649,2187185,[0,0,0,0,0,0,0,0,0,54671,45839,0,0,0,32591,0,16031,0,0,0,16031,0,6095,911,0,6095],1392305,[0,0,0,0,0,0,132480]⟩ else ⟨false,1728,95095,[0,0,0,0,0,0,0,0,0,2112,1728,0,0,0,1152,0,432,0,0,0,432],60535,[0,0,0,0,0,0,5760,0,0,0,0,0,2880]⟩)
              else (if state = 0 then ⟨false,5760,345345,[0,0,0,0,0,0,0,0,0,8960,7488,0,5280,0,5280,0,2520,0,1600,0,2520,0,864,0,0,864],212865,[]⟩ else if state = 1 then ⟨false,5520,345345,[0,0,0,0,0,0,0,0,0,9200,7728,0,0,0,5520,0,2760,0,0,0,2760,0,1104,240,0,1104],212865,[0,0,0,0,0,0,22080]⟩ else ⟨false,5760,345345,[0,0,0,0,0,0,0,0,0,8960,7488,0,0,0,5280,0,2520,0,0,0,2520,0,864,0,0,864],212865,[0,0,0,0,0,0,22080,0,0,0,0,0,11040]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,2304,124355,[0,0,0,0,0,0,0,0,0,2816,2304,0,1536,0,1536,0,576,0,256,0,576],78275,[]⟩ else if state = 1 then ⟨false,46080,2860165,[0,0,0,0,0,0,0,0,0,71680,59904,0,0,0,42240,0,20160,0,0,0,20160,0,6912,0,0,6912],1800325,[0,0,0,0,0,0,176640]⟩ else ⟨false,46080,2860165,[0,0,0,0,0,0,0,0,0,71680,59904,0,0,0,42240,0,20160,0,0,0,20160,0,6912,0,0,6912],1800325,[0,0,0,0,0,0,176640,0,0,0,0,0,88320]⟩)
              else (if state = 0 then ⟨false,23040,1354815,[0,0,0,0,0,0,0,0,0,35840,29952,0,21120,0,21120,0,10080,0,6400,0,10080,0,3456,0,0,3456],824895,[]⟩ else if state = 1 then ⟨false,22080,1354815,[0,0,0,0,0,0,0,0,0,36800,30912,0,0,0,22080,0,11040,0,0,0,11040,0,4416,960,0,4416],824895,[0,0,0,0,0,0,88320]⟩ else ⟨false,23040,1354815,[0,0,0,0,0,0,0,0,0,35840,29952,0,0,0,21120,0,10080,0,0,0,10080,0,3456,0,0,3456],824895,[0,0,0,0,0,0,88320,0,0,0,0,0,44160]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,2880,168245,[0,0,0,0,0,0,0,0,0,4480,3744,0,2640,0,2640,0,1260,0,800,0,1260,0,432,0,0,432],102005,[]⟩ else if state = 1 then ⟨false,2760,168245,[0,0,0,0,0,0,0,0,0,4600,3864,0,0,0,2760,0,1380,0,0,0,1380,0,552,120,0,552],102005,[0,0,0,0,0,0,11040]⟩ else ⟨false,2880,168245,[0,0,0,0,0,0,0,0,0,4480,3744,0,0,0,2640,0,1260,0,0,0,1260,0,432,0,0,432],102005,[0,0,0,0,0,0,11040,0,0,0,0,0,5520]⟩)
              else (if state = 0 then ⟨false,1380,79695,[0,0,0,0,0,0,0,0,0,2300,1932,0,1380,0,1380,0,690,0,460,0,690,0,276,60,0,276],46575,[]⟩ else if state = 1 then ⟨false,1380,79695,[0,0,0,0,0,0,0,0,0,2300,1932,0,0,0,1380,0,690,0,0,0,690,0,276,60,0,276],46575,[0,0,0,0,0,0,5520]⟩ else ⟨false,1380,79695,[0,0,0,0,0,0,0,0,0,2300,1932,0,0,0,1380,0,690,0,0,0,690,0,276,60,0,276],46575,[0,0,0,0,0,0,5520,0,0,0,0,0,2760]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,138240,8083075,[0,0,0,0,0,0,0,0,0,199680,165888,0,115200,0,115200,0,51840,0,30720,0,51840,0,0,0,0,13824],5041795,[]⟩ else if state = 1 then ⟨false,3041280,185910725,[0,0,0,0,0,0,0,0,0,4730880,3953664,0,0,0,2787840,0,1330560,0,0,0,1330560,0,138240,0,0,456192],115961285,[0,0,0,0,0,0,11658240]⟩ else ⟨false,138240,8083075,[0,0,0,0,0,0,0,0,0,199680,165888,0,0,0,115200,0,51840,0,0,0,51840,0,0,0,0,13824],5041795,[0,0,0,0,0,0,506880,0,0,0,0,0,253440]⟩)
              else (if state = 0 then ⟨false,506880,29354325,[0,0,0,0,0,0,0,0,0,788480,658944,0,464640,0,464640,0,221760,0,140800,0,221760,0,23040,0,0,76032],17696085,[]⟩ else if state = 1 then ⟨false,485760,29354325,[0,0,0,0,0,0,0,0,0,809600,680064,0,0,0,485760,0,242880,0,0,0,242880,0,44160,21120,0,97152],17696085,[0,0,0,0,0,0,1943040]⟩ else ⟨false,506880,29354325,[0,0,0,0,0,0,0,0,0,788480,658944,0,0,0,464640,0,221760,0,0,0,221760,0,23040,0,0,76032],17696085,[0,0,0,0,0,0,1943040,0,0,0,0,0,971520]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,190080,10935925,[0,0,0,0,0,0,0,0,0,295680,247104,0,174240,0,174240,0,83160,0,52800,0,83160,0,8640,0,0,28512],6564085,[]⟩ else if state = 1 then ⟨false,182160,10935925,[0,0,0,0,0,0,0,0,0,303600,255024,0,0,0,182160,0,91080,0,0,0,91080,0,16560,7920,0,36432],6564085,[0,0,0,0,0,0,728640]⟩ else ⟨false,190080,10935925,[0,0,0,0,0,0,0,0,0,295680,247104,0,0,0,174240,0,83160,0,0,0,83160,0,8640,0,0,28512],6564085,[0,0,0,0,0,0,728640,0,0,0,0,0,364320]⟩)
              else (if state = 0 then ⟨false,30360,1726725,[0,0,0,0,0,0,0,0,0,50600,42504,0,30360,0,30360,0,15180,0,10120,0,15180,0,2760,1320,0,6072],998085,[]⟩ else if state = 1 then ⟨false,30360,1726725,[0,0,0,0,0,0,0,0,0,50600,42504,0,0,0,30360,0,15180,0,0,0,15180,0,2760,1320,0,6072],998085,[0,0,0,0,0,0,121440]⟩ else ⟨false,30360,1726725,[0,0,0,0,0,0,0,0,0,50600,42504,0,0,0,30360,0,15180,0,0,0,15180,0,2760,1320,0,6072],998085,[0,0,0,0,0,0,121440,0,0,0,0,0,60720]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,242880,14300825,[0,0,0,0,0,0,0,0,0,404800,340032,0,242880,0,242880,0,121440,0,80960,0,121440,0,22080,10560,0,48576],8471705,[]⟩ else if state = 1 then ⟨false,242880,14300825,[0,0,0,0,0,0,0,0,0,404800,340032,0,0,0,242880,0,121440,0,0,0,121440,0,22080,10560,0,48576],8471705,[0,0,0,0,0,0,971520]⟩ else ⟨false,242880,14300825,[0,0,0,0,0,0,0,0,0,404800,340032,0,0,0,242880,0,121440,0,0,0,121440,0,22080,10560,0,48576],8471705,[0,0,0,0,0,0,971520,0,0,0,0,0,485760]⟩)
              else (if state = 0 then ⟨false,121440,6774075,[0,0,0,0,0,0,0,0,0,202400,170016,0,121440,0,121440,0,60720,0,40480,0,60720,0,11040,5280,0,24288],3859515,[]⟩ else if state = 1 then ⟨false,121440,6774075,[0,0,0,0,0,0,0,0,0,202400,170016,0,0,0,121440,0,60720,0,0,0,60720,0,11040,5280,0,24288],3859515,[0,0,0,0,0,0,485760]⟩ else ⟨false,121440,6774075,[0,0,0,0,0,0,0,0,0,202400,170016,0,0,0,121440,0,60720,0,0,0,60720,0,11040,5280,0,24288],3859515,[0,0,0,0,0,0,485760,0,0,0,0,0,242880]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,15180,841225,[0,0,0,0,0,0,0,0,0,25300,21252,0,15180,0,15180,0,7590,0,5060,0,7590,0,1380,660,0,3036],476905,[]⟩ else if state = 1 then ⟨false,15180,841225,[0,0,0,0,0,0,0,0,0,25300,21252,0,0,0,15180,0,7590,0,0,0,7590,0,1380,660,0,3036],476905,[0,0,0,0,0,0,60720]⟩ else ⟨false,15180,841225,[0,0,0,0,0,0,0,0,0,25300,21252,0,0,0,15180,0,7590,0,0,0,7590,0,1380,660,0,3036],476905,[0,0,0,0,0,0,60720,0,0,0,0,0,30360]⟩)
              else (if state = 0 then ⟨false,7590,398475,[0,0,0,0,0,0,0,0,0,12650,10626,0,7590,0,7590,0,3795,0,2530,0,3795,0,690,330,0,1518],216315,[]⟩ else if state = 1 then ⟨false,91080,5180175,[0,0,0,0,0,0,0,0,0,172040,145728,0,0,0,106260,0,56925,0,0,0,56925,0,16560,11880,7590,27324,0,0,7590,0,7590,0,0,0,0,7590],2812095,[0,0,0,0,0,0,394680]⟩ else ⟨false,7590,398475,[0,0,0,0,0,0,0,0,0,12650,10626,0,0,0,7590,0,3795,0,0,0,3795,0,690,330,0,1518],216315,[0,0,0,0,0,0,30360,0,0,0,0,0,15180]⟩)))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,32256,1616615,[0,0,0,0,0,0,0,0,0,39424,32256,0,21504,0,13824,0,8064,0,3584,0,8064],971495,[]⟩ else if state = 1 then ⟨false,645120,37182145,[0,0,0,0,0,0,0,0,0,1003520,838656,0,0,0,414720,0,282240,0,0,0,282240,61440,96768,0,0,96768],22344385,[0,0,0,0,0,0,2472960]⟩ else ⟨false,32256,1616615,[0,0,0,0,0,0,0,0,0,39424,32256,0,0,0,13824,0,8064,0,0,0,8064],971495,[0,0,0,0,0,0,107520,0,0,0,0,0,53760]⟩)
              else (if state = 0 then ⟨false,322560,17612595,[0,0,0,0,0,0,0,0,0,501760,419328,0,295680,0,207360,0,141120,0,89600,0,141120,30720,48384,0,0,48384],10193715,[]⟩ else if state = 1 then ⟨false,322560,17612595,[0,0,0,0,0,0,0,0,0,501760,419328,0,0,0,207360,0,141120,0,0,0,141120,30720,48384,0,0,48384],10193715,[0,0,0,0,0,0,1236480]⟩ else ⟨false,322560,17612595,[0,0,0,0,0,0,0,0,0,501760,419328,0,0,0,207360,0,141120,0,0,0,141120,30720,48384,0,0,48384],10193715,[0,0,0,0,0,0,1236480,0,0,0,0,0,618240]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,1920,95095,[0,0,0,0,0,0,0,0,0,2560,2112,0,1440,0,960,0,600,0,320,0,600,0,96,0,0,96],54775,[]⟩ else if state = 1 then ⟨false,38640,2187185,[0,0,0,0,0,0,0,0,0,64400,54096,0,0,0,27600,0,19320,0,0,0,19320,5520,7728,1680,0,7728],1259825,[0,0,0,0,0,0,154560]⟩ else ⟨false,1920,95095,[0,0,0,0,0,0,0,0,0,2560,2112,0,0,0,960,0,600,0,0,0,600,0,96,0,0,96],54775,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩)
              else (if state = 0 then ⟨false,20160,1036035,[0,0,0,0,0,0,0,0,0,31360,26208,0,18480,0,12960,0,8820,0,5600,0,8820,1920,3024,0,0,3024],572355,[]⟩ else if state = 1 then ⟨false,19320,1036035,[0,0,0,0,0,0,0,0,0,32200,27048,0,0,0,13800,0,9660,0,0,0,9660,2760,3864,840,0,3864],572355,[0,0,0,0,0,0,77280]⟩ else ⟨false,20160,1036035,[0,0,0,0,0,0,0,0,0,31360,26208,0,0,0,12960,0,8820,0,0,0,8820,1920,3024,0,0,3024],572355,[0,0,0,0,0,0,77280,0,0,0,0,0,38640]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,7680,373065,[0,0,0,0,0,0,0,0,0,10240,8448,0,5760,0,3840,0,2400,0,1280,0,2400,0,384,0,0,384],211785,[]⟩ else if state = 1 then ⟨false,154560,8580495,[0,0,0,0,0,0,0,0,0,257600,216384,0,0,0,110400,0,77280,0,0,0,77280,22080,30912,6720,0,30912],4871055,[0,0,0,0,0,0,618240]⟩ else ⟨false,7680,373065,[0,0,0,0,0,0,0,0,0,10240,8448,0,0,0,3840,0,2400,0,0,0,2400,0,384,0,0,384],211785,[0,0,0,0,0,0,26880,0,0,0,0,0,13440]⟩)
              else (if state = 0 then ⟨false,77280,4064445,[0,0,0,0,0,0,0,0,0,128800,108192,0,77280,0,55200,0,38640,0,25760,0,38640,11040,15456,3360,0,15456],2209725,[]⟩ else if state = 1 then ⟨false,927360,52837785,[0,0,0,0,0,0,0,0,0,1751680,1483776,0,0,0,794880,0,579600,0,0,0,579600,220800,278208,120960,77280,278208,0,0,0,0,77280],28726425,[0,0,0,0,0,0,4018560]⟩ else ⟨false,80640,4064445,[0,0,0,0,0,0,0,0,0,125440,104832,0,0,0,51840,0,35280,0,0,0,35280,7680,12096,0,0,12096],2209725,[0,0,0,0,0,0,309120,0,0,0,0,0,154560]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,9660,504735,[0,0,0,0,0,0,0,0,0,16100,13524,0,9660,0,6900,0,4830,0,3220,0,4830,1380,1932,420,0,1932],272895,[]⟩ else if state = 1 then ⟨false,9660,504735,[0,0,0,0,0,0,0,0,0,16100,13524,0,0,0,6900,0,4830,0,0,0,4830,1380,1932,420,0,1932],272895,[0,0,0,0,0,0,38640]⟩ else ⟨false,9660,504735,[0,0,0,0,0,0,0,0,0,16100,13524,0,0,0,6900,0,4830,0,0,0,4830,1380,1932,420,0,1932],272895,[0,0,0,0,0,0,38640,0,0,0,0,0,19320]⟩)
              else (if state = 0 then ⟨false,4830,239085,[0,0,0,0,0,0,0,0,0,8050,6762,0,4830,0,3450,0,2415,0,1610,0,2415,690,966,210,0,966],123165,[]⟩ else if state = 1 then ⟨false,57960,3108105,[0,0,0,0,0,0,0,0,0,109480,92736,0,0,0,49680,0,36225,0,0,0,36225,13800,17388,7560,4830,17388,0,0,0,0,4830],1601145,[0,0,0,0,0,0,251160]⟩ else ⟨false,4830,239085,[0,0,0,0,0,0,0,0,0,8050,6762,0,0,0,3450,0,2415,0,0,0,2415,690,966,210,0,966],123165,[0,0,0,0,0,0,19320,0,0,0,0,0,9660]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,161280,8083075,[0,0,0,0,0,0,0,0,0,232960,193536,0,134400,0,92160,0,60480,0,35840,0,60480,7680,0,0,0,16128],4534915,[]⟩ else if state = 1 then ⟨false,3548160,185910725,[0,0,0,0,0,0,0,0,0,5519360,4612608,0,0,0,2280960,0,1552320,0,0,0,1552320,337920,161280,0,0,532224],104303045,[0,0,0,0,0,0,13601280]⟩ else ⟨false,161280,8083075,[0,0,0,0,0,0,0,0,0,232960,193536,0,0,0,92160,0,60480,0,0,0,60480,7680,0,0,0,16128],4534915,[0,0,0,0,0,0,591360,0,0,0,0,0,295680]⟩)
              else (if state = 0 then ⟨false,1774080,88062975,[0,0,0,0,0,0,0,0,0,2759680,2306304,0,1626240,0,1140480,0,776160,0,492800,0,776160,168960,80640,0,0,266112],47259135,[]⟩ else if state = 1 then ⟨false,1700160,88062975,[0,0,0,0,0,0,0,0,0,2833600,2380224,0,0,0,1214400,0,850080,0,0,0,850080,242880,154560,73920,0,340032],47259135,[0,0,0,0,0,0,6800640]⟩ else ⟨false,1700160,88062975,[0,0,0,0,0,0,0,0,0,2833600,2380224,0,0,0,1214400,0,850080,0,0,0,850080,242880,154560,73920,0,340032],47259135,[0,0,0,0,0,0,6800640,0,0,0,0,0,3400320]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,221760,10935925,[0,0,0,0,0,0,0,0,0,344960,288288,0,203280,0,142560,0,97020,0,61600,0,97020,21120,10080,0,0,33264],5835445,[]⟩ else if state = 1 then ⟨false,212520,10935925,[0,0,0,0,0,0,0,0,0,354200,297528,0,0,0,151800,0,106260,0,0,0,106260,30360,19320,9240,0,42504],5835445,[0,0,0,0,0,0,850080]⟩ else ⟨false,221760,10935925,[0,0,0,0,0,0,0,0,0,344960,288288,0,0,0,142560,0,97020,0,0,0,97020,21120,10080,0,0,33264],5835445,[0,0,0,0,0,0,850080,0,0,0,0,0,425040]⟩)
              else (if state = 0 then ⟨false,106260,5180175,[0,0,0,0,0,0,0,0,0,177100,148764,0,106260,0,75900,0,53130,0,35420,0,53130,15180,9660,4620,0,21252],2629935,[]⟩ else if state = 1 then ⟨false,273240,15540525,[0,0,0,0,0,0,0,0,0,576840,491832,0,0,0,273240,0,204930,0,0,0,204930,91080,74520,59400,45540,109296,45540,10120,0,0,45540],7889805,[0,0,0,0,0,0,1275120]⟩ else ⟨false,106260,5180175,[0,0,0,0,0,0,0,0,0,177100,148764,0,0,0,75900,0,53130,0,0,0,53130,15180,9660,4620,0,21252],2629935,[0,0,0,0,0,0,425040,0,0,0,0,0,212520]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,887040,42902475,[0,0,0,0,0,0,0,0,0,1379840,1153152,0,813120,0,570240,0,388080,0,246400,0,388080,84480,40320,0,0,133056],22500555,[]⟩ else if state = 1 then ⟨false,850080,42902475,[0,0,0,0,0,0,0,0,0,1416800,1190112,0,0,0,607200,0,425040,0,0,0,425040,121440,77280,36960,0,170016],22500555,[0,0,0,0,0,0,3400320]⟩ else ⟨false,887040,42902475,[0,0,0,0,0,0,0,0,0,1379840,1153152,0,0,0,570240,0,388080,0,0,0,388080,84480,40320,0,0,133056],22500555,[0,0,0,0,0,0,3400320,0,0,0,0,0,1700160]⟩)
              else (if state = 0 then ⟨false,5100480,264188925,[0,0,0,0,0,0,0,0,0,9634240,8160768,0,5950560,0,4371840,0,3187800,0,2266880,0,3187800,1214400,927360,665280,425040,1530144,0,0,0,0,425040],131576445,[]⟩ else if state = 1 then ⟨false,5100480,264188925,[0,0,0,0,0,0,0,0,0,9634240,8160768,0,0,0,4371840,0,3187800,0,0,0,3187800,1214400,927360,665280,425040,1530144,0,0,0,0,425040],131576445,[0,0,0,0,0,0,22102080]⟩ else ⟨false,5100480,264188925,[0,0,0,0,0,0,0,0,0,9634240,8160768,0,0,0,4371840,0,3187800,0,0,0,3187800,1214400,927360,665280,425040,1530144,0,0,0,0,425040],131576445,[0,0,0,0,0,0,22102080,0,0,0,0,0,11051040]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,53130,2523675,[0,0,0,0,0,0,0,0,0,88550,74382,0,53130,0,37950,0,26565,0,17710,0,26565,7590,4830,2310,0,10626],1248555,[]⟩ else if state = 1 then ⟨false,1776060,98423325,[0,0,0,0,0,0,0,0,0,3749460,3196908,0,0,0,1776060,0,1332045,0,0,0,1332045,592020,484380,386100,296010,710424,136620,65780,0,0,296010],48693645,[0,0,0,0,0,0,8288280]⟩ else ⟨false,53130,2523675,[0,0,0,0,0,0,0,0,0,88550,74382,0,0,0,37950,0,26565,0,0,0,26565,7590,4830,2310,0,10626],1248555,[0,0,0,0,0,0,212520,0,0,0,0,0,106260]⟩)
              else (if state = 0 then ⟨false,1776060,93243150,[0,0,0,0,0,0,0,0,0,3749460,3196908,0,2368080,0,1776060,0,1332045,0,986700,0,1332045,592020,484380,386100,296010,710424,136620,65780,0,0,296010],43513470,[]⟩ else if state = 1 then ⟨false,1776060,93243150,[0,0,0,0,0,0,0,0,0,3749460,3196908,0,0,0,1776060,0,1332045,0,0,0,1332045,592020,484380,386100,296010,710424,136620,65780,0,0,296010],43513470,[0,0,0,0,0,0,8288280]⟩ else ⟨false,1776060,93243150,[0,0,0,0,0,0,0,0,0,3749460,3196908,0,0,0,1776060,0,1332045,0,0,0,1332045,592020,484380,386100,296010,710424,136620,65780,0,0,296010],43513470,[0,0,0,0,0,0,8288280,0,0,0,0,0,4144140]⟩))))))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,138240,7436429,[0,0,0,0,0,0,0,0,0,215040,179712,0,126720,0,126720,73728,60480,0,38400,0,20736,0,20736],4256909,[]⟩ else if state = 1 then ⟨false,138240,7436429,[0,0,0,0,0,0,0,0,0,215040,179712,0,0,0,126720,73728,60480,0,0,0,20736,0,20736],4256909,[0,0,0,0,0,0,529920]⟩ else ⟨false,138240,7436429,[0,0,0,0,0,0,0,0,0,215040,179712,0,0,0,126720,73728,60480,0,0,0,20736,0,20736],4256909,[0,0,0,0,0,0,529920,0,0,0,0,0,264960]⟩)
              else (if state = 0 then ⟨false,23040,1174173,[0,0,0,0,0,0,0,0,0,35840,29952,0,21120,0,21120,12288,10080,0,6400,0,3456,0,3456],644253,[]⟩ else if state = 1 then ⟨false,22080,1174173,[0,0,0,0,0,0,0,0,0,36800,30912,0,0,0,22080,13248,11040,0,0,0,4416,0,4416,960],644253,[0,0,0,0,0,0,88320]⟩ else ⟨false,23040,1174173,[0,0,0,0,0,0,0,0,0,35840,29952,0,0,0,21120,12288,10080,0,0,0,3456,0,3456],644253,[0,0,0,0,0,0,88320,0,0,0,0,0,44160]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,8640,437437,[0,0,0,0,0,0,0,0,0,13440,11232,0,7920,0,7920,4608,3780,0,2400,0,1296,0,1296],238717,[]⟩ else if state = 1 then ⟨false,8280,437437,[0,0,0,0,0,0,0,0,0,13800,11592,0,0,0,8280,4968,4140,0,0,0,1656,0,1656,360],238717,[0,0,0,0,0,0,33120]⟩ else ⟨false,8640,437437,[0,0,0,0,0,0,0,0,0,13440,11232,0,0,0,7920,4608,3780,0,0,0,1296,0,1296],238717,[0,0,0,0,0,0,33120,0,0,0,0,0,16560]⟩)
              else (if state = 0 then ⟨false,1380,69069,[0,0,0,0,0,0,0,0,0,2300,1932,0,1380,0,1380,828,690,0,460,0,276,0,276,60],35949,[]⟩ else if state = 1 then ⟨false,1380,69069,[0,0,0,0,0,0,0,0,0,2300,1932,0,0,0,1380,828,690,0,0,0,276,0,276,60],35949,[0,0,0,0,0,0,5520]⟩ else ⟨false,1380,69069,[0,0,0,0,0,0,0,0,0,2300,1932,0,0,0,1380,828,690,0,0,0,276,0,276,60],35949,[0,0,0,0,0,0,5520,0,0,0,0,0,2760]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,11520,572033,[0,0,0,0,0,0,0,0,0,17920,14976,0,10560,0,10560,6144,5040,0,3200,0,1728,0,1728],307073,[]⟩ else if state = 1 then ⟨false,11040,572033,[0,0,0,0,0,0,0,0,0,18400,15456,0,0,0,11040,6624,5520,0,0,0,2208,0,2208,480],307073,[0,0,0,0,0,0,44160]⟩ else ⟨false,11520,572033,[0,0,0,0,0,0,0,0,0,17920,14976,0,0,0,10560,6144,5040,0,0,0,1728,0,1728],307073,[0,0,0,0,0,0,44160,0,0,0,0,0,22080]⟩)
              else (if state = 0 then ⟨false,5520,270963,[0,0,0,0,0,0,0,0,0,9200,7728,0,5520,0,5520,3312,2760,0,1840,0,1104,0,1104,240],138483,[]⟩ else if state = 1 then ⟨false,26496,1354815,[0,0,0,0,0,0,0,0,0,47104,39744,0,0,0,28704,17664,14904,0,0,0,6624,0,6624,2304,1104,0,0,0,1104],692415,[0,0,0,0,0,0,110400]⟩ else ⟨false,5520,270963,[0,0,0,0,0,0,0,0,0,9200,7728,0,0,0,5520,3312,2760,0,0,0,1104,0,1104,240],138483,[0,0,0,0,0,0,22080,0,0,0,0,0,11040]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,690,33649,[0,0,0,0,0,0,0,0,0,1150,966,0,690,0,690,414,345,0,230,0,138,0,138,30],17089,[]⟩ else if state = 1 then ⟨false,3312,168245,[0,0,0,0,0,0,0,0,0,5888,4968,0,0,0,3588,2208,1863,0,0,0,828,0,828,288,138,0,0,0,138],85445,[0,0,0,0,0,0,13800]⟩ else ⟨false,690,33649,[0,0,0,0,0,0,0,0,0,1150,966,0,0,0,690,414,345,0,0,0,138,0,138,30],17089,[0,0,0,0,0,0,2760,0,0,0,0,0,1380]⟩)
              else (if state = 0 then ⟨false,690,31878,[0,0,0,0,0,0,0,0,0,1150,966,0,690,0,690,414,345,0,230,0,138,0,138,30],15318,[]⟩ else if state = 1 then ⟨false,41400,2072070,[0,0,0,0,0,0,0,0,0,78200,66240,0,0,0,48300,30360,25875,0,0,0,12420,0,12420,5400,3450,1656,0,0,3450],995670,[0,0,0,0,0,0,179400]⟩ else ⟨false,690,31878,[0,0,0,0,0,0,0,0,0,1150,966,0,0,0,690,414,345,0,0,0,138,0,138,30],15318,[0,0,0,0,0,0,2760,0,0,0,0,0,1380]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,760320,37182145,[0,0,0,0,0,0,0,0,0,1182720,988416,0,696960,0,696960,405504,332640,0,211200,0,114048,0,34560],19694785,[]⟩ else if state = 1 then ⟨false,728640,37182145,[0,0,0,0,0,0,0,0,0,1214400,1020096,0,0,0,728640,437184,364320,0,0,0,145728,0,66240,31680],19694785,[0,0,0,0,0,0,2914560]⟩ else ⟨false,760320,37182145,[0,0,0,0,0,0,0,0,0,1182720,988416,0,0,0,696960,405504,332640,0,0,0,114048,0,34560],19694785,[0,0,0,0,0,0,2914560,0,0,0,0,0,1457280]⟩)
              else (if state = 0 then ⟨false,121440,5870865,[0,0,0,0,0,0,0,0,0,202400,170016,0,121440,0,121440,72864,60720,0,40480,0,24288,0,11040,5280],2956305,[]⟩ else if state = 1 then ⟨false,121440,5870865,[0,0,0,0,0,0,0,0,0,202400,170016,0,0,0,121440,72864,60720,0,0,0,24288,0,11040,5280],2956305,[0,0,0,0,0,0,485760]⟩ else ⟨false,121440,5870865,[0,0,0,0,0,0,0,0,0,202400,170016,0,0,0,121440,72864,60720,0,0,0,24288,0,11040,5280],2956305,[0,0,0,0,0,0,485760,0,0,0,0,0,242880]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,45540,2187185,[0,0,0,0,0,0,0,0,0,75900,63756,0,45540,0,45540,27324,22770,0,15180,0,9108,0,4140,1980],1094225,[]⟩ else if state = 1 then ⟨false,45540,2187185,[0,0,0,0,0,0,0,0,0,75900,63756,0,0,0,45540,27324,22770,0,0,0,9108,0,4140,1980],1094225,[0,0,0,0,0,0,182160]⟩ else ⟨false,45540,2187185,[0,0,0,0,0,0,0,0,0,75900,63756,0,0,0,45540,27324,22770,0,0,0,9108,0,4140,1980],1094225,[0,0,0,0,0,0,182160,0,0,0,0,0,91080]⟩)
              else (if state = 0 then ⟨false,7590,345345,[0,0,0,0,0,0,0,0,0,12650,10626,0,7590,0,7590,4554,3795,0,2530,0,1518,0,690,330],163185,[]⟩ else if state = 1 then ⟨false,7590,345345,[0,0,0,0,0,0,0,0,0,12650,10626,0,0,0,7590,4554,3795,0,0,0,1518,0,690,330],163185,[0,0,0,0,0,0,30360]⟩ else ⟨false,7590,345345,[0,0,0,0,0,0,0,0,0,12650,10626,0,0,0,7590,4554,3795,0,0,0,1518,0,690,330],163185,[0,0,0,0,0,0,30360,0,0,0,0,0,15180]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,60720,2860165,[0,0,0,0,0,0,0,0,0,101200,85008,0,60720,0,60720,36432,30360,0,20240,0,12144,0,5520,2640],1402885,[]⟩ else if state = 1 then ⟨false,291456,14300825,[0,0,0,0,0,0,0,0,0,518144,437184,0,0,0,315744,194304,163944,0,0,0,72864,0,39744,25344,12144,0,0,0,12144],7014425,[0,0,0,0,0,0,1214400]⟩ else ⟨false,60720,2860165,[0,0,0,0,0,0,0,0,0,101200,85008,0,0,0,60720,36432,30360,0,0,0,12144,0,5520,2640],1402885,[0,0,0,0,0,0,242880,0,0,0,0,0,121440]⟩)
              else (if state = 0 then ⟨false,30360,1354815,[0,0,0,0,0,0,0,0,0,50600,42504,0,30360,0,30360,18216,15180,0,10120,0,6072,0,2760,1320],626175,[]⟩ else if state = 1 then ⟨false,1821600,88062975,[0,0,0,0,0,0,0,0,0,3440800,2914560,0,0,0,2125200,1335840,1138500,0,0,0,546480,0,331200,237600,151800,72864,0,0,151800],40701375,[0,0,0,0,0,0,7893600]⟩ else ⟨false,30360,1354815,[0,0,0,0,0,0,0,0,0,50600,42504,0,0,0,30360,18216,15180,0,0,0,6072,0,2760,1320],626175,[0,0,0,0,0,0,121440,0,0,0,0,0,60720]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,36432,1682450,[0,0,0,0,0,0,0,0,0,64768,54648,0,39468,0,39468,24288,20493,0,14168,0,9108,0,4968,3168,1518,0,0,0,1518],771650,[]⟩ else if state = 1 then ⟨false,455400,21871850,[0,0,0,0,0,0,0,0,0,860200,728640,0,0,0,531300,333960,284625,0,0,0,136620,0,82800,59400,37950,18216,0,0,37950],10031450,[0,0,0,0,0,0,1973400]⟩ else ⟨false,7590,336490,[0,0,0,0,0,0,0,0,0,12650,10626,0,0,0,7590,4554,3795,0,0,0,1518,0,690,330],154330,[0,0,0,0,0,0,30360,0,0,0,0,0,15180]⟩)
              else (if state = 0 then ⟨false,455400,20720700,[0,0,0,0,0,0,0,0,0,860200,728640,0,531300,0,531300,333960,284625,0,202400,0,136620,0,82800,59400,37950,18216,0,0,37950],8880300,[]⟩ else if state = 1 then ⟨false,35521200,1802700900,[0,0,0,0,0,0,0,0,0,78936000,67490280,0,0,0,50321700,33153120,28860975,0,0,0,15984540,0,11302200,9266400,7400250,5683392,4098600,2631200,7400250],772586100,[0,0,0,0,0,0,171685800]⟩ else ⟨false,455400,20720700,[0,0,0,0,0,0,0,0,0,860200,728640,0,0,0,531300,333960,284625,0,0,0,136620,0,82800,59400,37950,18216,0,0,37950],8880300,[0,0,0,0,0,0,1973400,0,0,0,0,0,986700]⟩)))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,161280,7436429,[0,0,0,0,0,0,0,0,0,250880,209664,0,147840,0,103680,86016,70560,0,44800,0,24192,15360,24192],3726989,[]⟩ else if state = 1 then ⟨false,154560,7436429,[0,0,0,0,0,0,0,0,0,257600,216384,0,0,0,110400,92736,77280,0,0,0,30912,22080,30912,6720],3726989,[0,0,0,0,0,0,618240]⟩ else ⟨false,7680,323323,[0,0,0,0,0,0,0,0,0,10240,8448,0,0,0,3840,3072,2400,0,0,0,384,0,384],162043,[0,0,0,0,0,0,26880,0,0,0,0,0,13440]⟩)
              else (if state = 0 then ⟨false,80640,3522519,[0,0,0,0,0,0,0,0,0,125440,104832,0,73920,0,51840,43008,35280,0,22400,0,12096,7680,12096],1667799,[]⟩ else if state = 1 then ⟨false,77280,3522519,[0,0,0,0,0,0,0,0,0,128800,108192,0,0,0,55200,46368,38640,0,0,0,15456,11040,15456,3360],1667799,[0,0,0,0,0,0,309120]⟩ else ⟨false,80640,3522519,[0,0,0,0,0,0,0,0,0,125440,104832,0,0,0,51840,43008,35280,0,0,0,12096,7680,12096],1667799,[0,0,0,0,0,0,309120,0,0,0,0,0,154560]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,10080,437437,[0,0,0,0,0,0,0,0,0,15680,13104,0,9240,0,6480,5376,4410,0,2800,0,1512,960,1512],205597,[]⟩ else if state = 1 then ⟨false,9660,437437,[0,0,0,0,0,0,0,0,0,16100,13524,0,0,0,6900,5796,4830,0,0,0,1932,1380,1932,420],205597,[0,0,0,0,0,0,38640]⟩ else ⟨false,10080,437437,[0,0,0,0,0,0,0,0,0,15680,13104,0,0,0,6480,5376,4410,0,0,0,1512,960,1512],205597,[0,0,0,0,0,0,38640,0,0,0,0,0,19320]⟩)
              else (if state = 0 then ⟨false,4830,207207,[0,0,0,0,0,0,0,0,0,8050,6762,0,4830,0,3450,2898,2415,0,1610,0,966,690,966,210],91287,[]⟩ else if state = 1 then ⟨false,4830,207207,[0,0,0,0,0,0,0,0,0,8050,6762,0,0,0,3450,2898,2415,0,0,0,966,690,966,210],91287,[0,0,0,0,0,0,19320]⟩ else ⟨false,4830,207207,[0,0,0,0,0,0,0,0,0,8050,6762,0,0,0,3450,2898,2415,0,0,0,966,690,966,210],91287,[0,0,0,0,0,0,19320,0,0,0,0,0,9660]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,38640,1716099,[0,0,0,0,0,0,0,0,0,64400,54096,0,38640,0,27600,23184,19320,0,12880,0,7728,5520,7728,1680],788739,[]⟩ else if state = 1 then ⟨false,38640,1716099,[0,0,0,0,0,0,0,0,0,64400,54096,0,0,0,27600,23184,19320,0,0,0,7728,5520,7728,1680],788739,[0,0,0,0,0,0,154560]⟩ else ⟨false,38640,1716099,[0,0,0,0,0,0,0,0,0,64400,54096,0,0,0,27600,23184,19320,0,0,0,7728,5520,7728,1680],788739,[0,0,0,0,0,0,154560,0,0,0,0,0,77280]⟩)
              else (if state = 0 then ⟨false,92736,4064445,[0,0,0,0,0,0,0,0,0,164864,139104,0,100464,0,72864,61824,52164,0,36064,0,23184,17664,23184,8064,3864],1746045,[]⟩ else if state = 1 then ⟨false,1159200,52837785,[0,0,0,0,0,0,0,0,0,2189600,1854720,0,0,0,993600,850080,724500,0,0,0,347760,276000,347760,151200,96600,46368],22698585,[0,0,0,0,0,0,5023200]⟩ else ⟨false,92736,4064445,[0,0,0,0,0,0,0,0,0,164864,139104,0,0,0,72864,61824,52164,0,0,0,23184,17664,23184,8064,3864],1746045,[0,0,0,0,0,0,386400,0,0,0,0,0,193200]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,4830,201894,[0,0,0,0,0,0,0,0,0,8050,6762,0,4830,0,3450,2898,2415,0,1610,0,966,690,966,210],85974,[]⟩ else if state = 1 then ⟨false,289800,13123110,[0,0,0,0,0,0,0,0,0,547400,463680,0,0,0,248400,212520,181125,0,0,0,86940,69000,86940,37800,24150,11592],5588310,[0,0,0,0,0,0,1255800]⟩ else ⟨false,4830,201894,[0,0,0,0,0,0,0,0,0,8050,6762,0,0,0,3450,2898,2415,0,0,0,966,690,966,210],85974,[0,0,0,0,0,0,19320,0,0,0,0,0,9660]⟩)
              else (if state = 0 then ⟨false,289800,12432420,[0,0,0,0,0,0,0,0,0,547400,463680,0,338100,0,248400,212520,181125,0,128800,0,86940,69000,86940,37800,24150,11592],4897620,[]⟩ else if state = 1 then ⟨false,807300,37297260,[0,0,0,0,0,0,0,0,0,1704300,1453140,0,0,0,807300,699660,605475,0,0,0,322920,269100,322920,175500,134550,96876,62100,29900],14692860,[0,0,0,0,0,0,3767400]⟩ else ⟨false,23184,956340,[0,0,0,0,0,0,0,0,0,41216,34776,0,0,0,18216,15456,13041,0,0,0,5796,4416,5796,2016,966],376740,[0,0,0,0,0,0,96600,0,0,0,0,0,48300]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,850080,37182145,[0,0,0,0,0,0,0,0,0,1416800,1190112,0,850080,0,607200,510048,425040,0,283360,0,170016,121440,77280,36960],16780225,[]⟩ else if state = 1 then ⟨false,850080,37182145,[0,0,0,0,0,0,0,0,0,1416800,1190112,0,0,0,607200,510048,425040,0,0,0,170016,121440,77280,36960],16780225,[0,0,0,0,0,0,3400320]⟩ else ⟨false,887040,37182145,[0,0,0,0,0,0,0,0,0,1379840,1153152,0,0,0,570240,473088,388080,0,0,0,133056,84480,40320],16780225,[0,0,0,0,0,0,3400320,0,0,0,0,0,1700160]⟩)
              else (if state = 0 then ⟨false,425040,17612595,[0,0,0,0,0,0,0,0,0,708400,595056,0,425040,0,303600,255024,212520,0,141680,0,85008,60720,38640,18480],7411635,[]⟩ else if state = 1 then ⟨false,425040,17612595,[0,0,0,0,0,0,0,0,0,708400,595056,0,0,0,303600,255024,212520,0,0,0,85008,60720,38640,18480],7411635,[0,0,0,0,0,0,1700160]⟩ else ⟨false,425040,17612595,[0,0,0,0,0,0,0,0,0,708400,595056,0,0,0,303600,255024,212520,0,0,0,85008,60720,38640,18480],7411635,[0,0,0,0,0,0,1700160,0,0,0,0,0,850080]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,53130,2187185,[0,0,0,0,0,0,0,0,0,88550,74382,0,53130,0,37950,31878,26565,0,17710,0,10626,7590,4830,2310],912065,[]⟩ else if state = 1 then ⟨false,255024,10935925,[0,0,0,0,0,0,0,0,0,453376,382536,0,0,0,200376,170016,143451,0,0,0,63756,48576,34776,22176,10626,0,10626],4560325,[0,0,0,0,0,0,1062600]⟩ else ⟨false,53130,2187185,[0,0,0,0,0,0,0,0,0,88550,74382,0,0,0,37950,31878,26565,0,0,0,10626,7590,4830,2310],912065,[0,0,0,0,0,0,212520,0,0,0,0,0,106260]⟩)
              else (if state = 0 then ⟨false,53130,2072070,[0,0,0,0,0,0,0,0,0,88550,74382,0,53130,0,37950,31878,26565,0,17710,0,10626,7590,4830,2310],796950,[]⟩ else if state = 1 then ⟨false,683100,31081050,[0,0,0,0,0,0,0,0,0,1442100,1229580,0,0,0,683100,592020,512325,0,0,0,273240,227700,186300,148500,113850,81972,113850,25300],11954250,[0,0,0,0,0,0,3187800]⟩ else ⟨false,53130,2072070,[0,0,0,0,0,0,0,0,0,88550,74382,0,0,0,37950,31878,26565,0,0,0,10626,7590,4830,2310],796950,[0,0,0,0,0,0,212520,0,0,0,0,0,106260]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,1020096,42902475,[0,0,0,0,0,0,0,0,0,1813504,1530144,0,1105104,0,801504,680064,573804,0,396704,0,255024,194304,139104,88704,42504],17400075,[]⟩ else if state = 1 then ⟨false,1020096,42902475,[0,0,0,0,0,0,0,0,0,1813504,1530144,0,0,0,801504,680064,573804,0,0,0,255024,194304,139104,88704,42504],17400075,[0,0,0,0,0,0,4250400]⟩ else ⟨false,1020096,42902475,[0,0,0,0,0,0,0,0,0,1813504,1530144,0,0,0,801504,680064,573804,0,0,0,255024,194304,139104,88704,42504],17400075,[0,0,0,0,0,0,4250400,0,0,0,0,0,2125200]⟩)
              else (if state = 0 then ⟨false,510048,20322225,[0,0,0,0,0,0,0,0,0,906752,765072,0,552552,0,400752,340032,286902,0,198352,0,127512,97152,69552,44352,21252],7571025,[]⟩ else if state = 1 then ⟨false,17760600,792566775,[0,0,0,0,0,0,0,0,0,37494600,31969080,0,0,0,17760600,15392520,13320450,0,0,0,7104240,5920200,4843800,3861000,2960100,2131272,1366200,657800],295269975,[0,0,0,0,0,0,82882800]⟩ else ⟨false,510048,20322225,[0,0,0,0,0,0,0,0,0,906752,765072,0,0,0,400752,340032,286902,0,0,0,127512,97152,69552,44352,21252],7571025,[0,0,0,0,0,0,2125200,0,0,0,0,0,1062600]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,3187800,131231100,[0,0,0,0,0,0,0,0,0,6021400,5100480,0,3719100,0,2732400,2337720,1992375,0,1416800,0,956340,759000,579600,415800,265650,127512],48348300,[]⟩ else if state = 1 then ⟨false,3187800,131231100,[0,0,0,0,0,0,0,0,0,6021400,5100480,0,0,0,2732400,2337720,1992375,0,0,0,956340,759000,579600,415800,265650,127512],48348300,[0,0,0,0,0,0,13813800]⟩ else ⟨false,3187800,131231100,[0,0,0,0,0,0,0,0,0,6021400,5100480,0,0,0,2732400,2337720,1992375,0,0,0,956340,759000,579600,415800,265650,127512],48348300,[0,0,0,0,0,0,13813800,0,0,0,0,0,6906900]⟩)
              else (if state = 0 then ⟨false,3187800,124324200,[0,0,0,0,0,0,0,0,0,6021400,5100480,0,3719100,0,2732400,2337720,1992375,0,1416800,0,956340,759000,579600,415800,265650,127512],41441400,[]⟩ else if state = 1 then ⟨false,248648400,10816205400,[0,0,0,0,0,0,0,0,0,552552000,472431960,0,0,0,266409000,232071840,202026825,0,0,0,111891780,94723200,79115400,64864800,51801750,39783744,28690200,18418400,8880300],3605401800,[0,0,0,0,0,0,1201800600]⟩ else ⟨false,3187800,124324200,[0,0,0,0,0,0,0,0,0,6021400,5100480,0,0,0,2732400,2337720,1992375,0,0,0,956340,759000,579600,415800,265650,127512],41441400,[0,0,0,0,0,0,13813800,0,0,0,0,0,6906900]⟩)))))))

  let integerCase_0_9 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if state = 0 then ⟨false,403104,14549535,[0,0,0,0,0,0,0,0,0,0,403104,0,352716,217056,268736,201552,100776,71136,100776,21216,0,100776],6487455,[]⟩ else if state = 1 then ⟨false,403104,14549535,[0,0,0,0,0,0,0,0,0,0,403104,0,0,217056,268736,201552,100776,71136,100776,21216,0,100776],6487455,[0,0,0,0,0,0,1511640]⟩ else ⟨false,403104,14549535,[0,0,0,0,0,0,0,0,0,0,403104,0,0,217056,268736,201552,100776,71136,100776,21216,0,100776],6487455,[0,0,0,0,0,0,1511640,0,0,0,0,0,755820]⟩)
        else (if state = 0 then ⟨false,188955,6613425,[0,0,0,0,0,0,0,0,0,0,214149,0,188955,121125,146965,113373,62985,48165,62985,23205,12597,62985],2582385,[]⟩ else if state = 1 then ⟨false,188955,6613425,[0,0,0,0,0,0,0,0,0,0,214149,0,0,121125,146965,113373,62985,48165,62985,23205,12597,62985],2582385,[0,0,0,0,0,0,755820]⟩ else ⟨false,188955,6613425,[0,0,0,0,0,0,0,0,0,0,214149,0,0,121125,146965,113373,62985,48165,62985,23205,12597,62985],2582385,[0,0,0,0,0,0,755820,0,0,0,0,0,377910]⟩))
      else (if 11 ∈ P then
          (if state = 0 then ⟨false,440895,14549535,[0,0,0,0,0,0,0,0,0,0,499681,0,440895,282625,230945,264537,146965,112385,146965,54145,29393,62985,29393],5143775,[]⟩ else if state = 1 then ⟨false,440895,14549535,[0,0,0,0,0,0,0,0,0,0,499681,0,0,282625,230945,264537,146965,112385,146965,54145,29393,62985,29393],5143775,[0,0,0,0,0,0,1763580]⟩ else ⟨false,470288,14549535,[0,0,0,0,0,0,0,0,0,0,470288,0,0,253232,201552,235144,117572,82992,117572,24752,0,33592],5143775,[0,0,0,0,0,0,1763580,0,0,0,0,0,881790]⟩)
        else (if state = 0 then ⟨false,103463360,3346393050,[0,0,0,0,0,0,0,0,0,0,134502368,0,119629510,79587200,66512160,75010936,45265220,36516480,45265220,21781760,15519504,24018280,4702880,0,8083075],966735770,[]⟩ else if state = 1 then ⟨false,103463360,3346393050,[0,0,0,0,0,0,0,0,0,0,134502368,0,0,79587200,66512160,75010936,45265220,36516480,45265220,21781760,15519504,24018280,4702880,0,8083075],966735770,[0,0,0,0,0,0,446185740]⟩ else ⟨false,4702880,145495350,[0,0,0,0,0,0,0,0,0,0,5643456,0,0,3255840,2687360,3056872,1763580,1383200,1763580,742560,470288,839800,0,0,146965],42031990,[0,0,0,0,0,0,19399380,0,0,0,0,0,9699690]⟩)))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if state = 0 then ⟨false,188955,5819814,[0,0,0,0,0,0,0,0,0,0,214149,0,188955,121125,146965,113373,62985,48165,62985,23205,12597,62985,12597],1788774,[]⟩ else if state = 1 then ⟨false,188955,5819814,[0,0,0,0,0,0,0,0,0,0,214149,0,0,121125,146965,113373,62985,48165,62985,23205,12597,62985,12597],1788774,[0,0,0,0,0,0,755820]⟩ else ⟨true,755820,23279256,[0,0,0,0,0,0,0,0,0,0,755820,0,0,406980,503880,251940,188955,133380,83980,39780,0,83980],8162856,[0,0,0,0,0,0,0,0,0,1679600,0,0,1259700]⟩)
        else (if state = 0 then ⟨false,44341440,1338557220,[0,0,0,0,0,0,0,0,0,0,57643872,0,51269790,34108800,40646320,32147544,19399380,15649920,19399380,9335040,6651216,19399380,2015520,0,3464175],318704100,[]⟩ else if state = 1 then ⟨false,2015520,58198140,[0,0,0,0,0,0,0,0,0,0,2418624,0,0,1395360,1679600,1310088,755820,592800,755820,318240,201552,755820,0,0,62985],13856700,[0,0,0,0,0,0,8314020]⟩ else ⟨true,1511640,46558512,[0,0,0,0,0,0,0,0,0,0,1813968,0,0,1046520,1259700,705432,566865,444600,335920,238680,151164,335920],13302432,[0,0,0,0,0,0,0,0,0,3695120,0,0,2771340]⟩))
      else (if 11 ∈ P then
          (if state = 0 then ⟨false,440895,11639628,[0,0,0,0,0,0,0,0,0,0,499681,0,440895,282625,230945,264537,146965,112385,146965,54145,29393,62985,29393],2233868,[]⟩ else if state = 1 then ⟨false,440895,11639628,[0,0,0,0,0,0,0,0,0,0,499681,0,0,282625,230945,264537,146965,112385,146965,54145,29393,62985,29393],2233868,[0,0,0,0,0,0,1763580]⟩ else ⟨true,105814800,3212537328,[0,0,0,0,0,0,0,0,0,0,137559240,0,0,81396000,68023800,56434560,46293975,37346400,29393000,22276800,15872220,10077600,15872220],778796928,[0,0,0,0,0,0,0,0,0,270415600,0,0,202811700]⟩)
        else (if state = 0 then ⟨false,297457160,8031343320,[0,0,0,0,0,0,0,0,0,0,416440024,0,371821450,251694520,212469400,237965728,148728580,122482360,148728580,78278200,59491432,84987760,27041560,12932920,37182145],892371480,[]⟩ else if state = 1 then ⟨false,297457160,8031343320,[0,0,0,0,0,0,0,0,0,0,416440024,0,0,251694520,212469400,237965728,148728580,122482360,148728580,78278200,59491432,84987760,27041560,12932920,37182145],892371480,[0,0,0,0,0,0,1338557220]⟩ else ⟨true,232792560,6425074656,[0,0,0,0,0,0,0,0,0,0,302630328,0,0,179071200,149652360,124156032,101846745,82162080,64664600,49008960,34918884,22170720,10581480],1070845776,[0,0,0,0,0,0,0,0,0,594914320,0,0,446185740]⟩))))

  let integerCase_4_0 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,86400,0,55296,0,34560,0,34560,13824,8640],2136035,[]⟩ else if state = 1 then ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,86400,0,55296,0,0,0,34560,13824,8640],2136035,[0,0,0,0,0,0,207360]⟩ else ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,86400,0,55296,0,0,0,34560,13824,8640],2136035,[0,0,0,0,0,0,207360,0,0,0,0,0,103680]⟩)
                else (if state = 0 then ⟨false,31104,1616615,[0,0,0,0,0,0,0,0,46656,0,31104,0,20736,0,20736,10368,7776,0,3456,0,0,3456],994535,[]⟩ else if state = 1 then ⟨false,31104,1616615,[0,0,0,0,0,0,0,0,46656,0,31104,0,0,0,20736,10368,7776,0,3456,0,0,3456],994535,[0,0,0,0,0,0,103680]⟩ else ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,43200,0,27648,0,0,0,17280,6912,4320],994535,[0,0,0,0,0,0,103680,0,0,0,0,0,51840]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,3456,177905,[0,0,0,0,0,0,0,0,5184,0,3456,0,2304,0,2304,1152,864,0,384,0,0,384],108785,[]⟩ else if state = 1 then ⟨false,3456,177905,[0,0,0,0,0,0,0,0,5184,0,3456,0,0,0,2304,1152,864,0,384,0,0,384],108785,[0,0,0,0,0,0,11520]⟩ else ⟨false,3840,177905,[0,0,0,0,0,0,0,0,4800,0,3072,0,0,0,1920,768,480],108785,[0,0,0,0,0,0,11520,0,0,0,0,0,5760]⟩)
                else (if state = 0 then ⟨false,1728,85085,[0,0,0,0,0,0,0,0,2592,0,1728,0,1152,0,1152,576,432,0,192,0,0,192],50525,[]⟩ else if state = 1 then ⟨false,1728,85085,[0,0,0,0,0,0,0,0,2592,0,1728,0,0,0,1152,576,432,0,192,0,0,192],50525,[0,0,0,0,0,0,5760]⟩ else ⟨false,1728,85085,[0,0,0,0,0,0,0,0,2592,0,1728,0,0,0,1152,576,432,0,192,0,0,192],50525,[0,0,0,0,0,0,5760,0,0,0,0,0,2880]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,4320,198835,[0,0,0,0,0,0,0,0,5400,0,3456,0,2160,0,2160,864,540],121075,[]⟩ else if state = 1 then ⟨false,3888,198835,[0,0,0,0,0,0,0,0,5832,0,3888,0,0,0,2592,1296,972,0,432,0,0,432],121075,[0,0,0,0,0,0,12960]⟩ else ⟨false,4320,198835,[0,0,0,0,0,0,0,0,5400,0,3456,0,0,0,2160,864,540],121075,[0,0,0,0,0,0,12960,0,0,0,0,0,6480]⟩)
                else (if state = 0 then ⟨false,1620,95095,[0,0,0,0,0,0,0,0,3240,0,2268,0,1620,0,1620,972,810,0,540,0,0,540,324],56215,[]⟩ else if state = 1 then ⟨false,1944,95095,[0,0,0,0,0,0,0,0,2916,0,1944,0,0,0,1296,648,486,0,216,0,0,216],56215,[0,0,0,0,0,0,6480]⟩ else ⟨false,2160,95095,[0,0,0,0,0,0,0,0,2700,0,1728,0,0,0,1080,432,270],56215,[0,0,0,0,0,0,6480,0,0,0,0,0,3240]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,216,10465,[0,0,0,0,0,0,0,0,324,0,216,0,144,0,144,72,54,0,24,0,0,24],6145,[]⟩ else if state = 1 then ⟨false,180,10465,[0,0,0,0,0,0,0,0,360,0,252,0,0,0,180,108,90,0,60,0,0,60,36],6145,[0,0,0,0,0,0,720]⟩ else ⟨false,240,10465,[0,0,0,0,0,0,0,0,300,0,192,0,0,0,120,48,30],6145,[0,0,0,0,0,0,720,0,0,0,0,0,360]⟩)
                else (if state = 0 then ⟨false,90,5005,[0,0,0,0,0,0,0,0,180,0,126,0,90,0,90,54,45,0,30,0,0,30,18],2845,[]⟩ else if state = 1 then ⟨false,90,5005,[0,0,0,0,0,0,0,0,180,0,126,0,0,0,90,54,45,0,30,0,0,30,18],2845,[0,0,0,0,0,0,360]⟩ else ⟨false,90,5005,[0,0,0,0,0,0,0,0,180,0,126,0,0,0,90,54,45,0,30,0,0,30,18],2845,[0,0,0,0,0,0,360,0,0,0,0,0,180]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,5184,260015,[0,0,0,0,0,0,0,0,7776,0,5184,0,3456,0,3456,1728,1296,0,576,0,0,576],156335,[]⟩ else if state = 1 then ⟨false,5184,260015,[0,0,0,0,0,0,0,0,7776,0,5184,0,0,0,3456,1728,1296,0,576,0,0,576],156335,[0,0,0,0,0,0,17280]⟩ else ⟨false,5760,260015,[0,0,0,0,0,0,0,0,7200,0,4608,0,0,0,2880,1152,720],156335,[0,0,0,0,0,0,17280,0,0,0,0,0,8640]⟩)
                else (if state = 0 then ⟨false,2160,124355,[0,0,0,0,0,0,0,0,4320,0,3024,0,2160,0,2160,1296,1080,0,720,0,0,720,432],72515,[]⟩ else if state = 1 then ⟨false,10368,621775,[0,0,0,0,0,0,0,0,22032,0,15552,0,0,0,11232,6912,5832,0,4032,0,0,4032,2592],362575,[0,0,0,0,0,0,43200]⟩ else ⟨false,2880,124355,[0,0,0,0,0,0,0,0,3600,0,2304,0,0,0,1440,576,360],72515,[0,0,0,0,0,0,8640,0,0,0,0,0,4320]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,288,13685,[0,0,0,0,0,0,0,0,432,0,288,0,192,0,192,96,72,0,32,0,0,32],7925,[]⟩ else if state = 1 then ⟨false,288,13685,[0,0,0,0,0,0,0,0,432,0,288,0,0,0,192,96,72,0,32,0,0,32],7925,[0,0,0,0,0,0,960]⟩ else ⟨false,288,13685,[0,0,0,0,0,0,0,0,432,0,288,0,0,0,192,96,72,0,32,0,0,32],7925,[0,0,0,0,0,0,960,0,0,0,0,0,480]⟩)
                else (if state = 0 then ⟨false,576,32725,[0,0,0,0,0,0,0,0,1224,0,864,0,624,0,624,384,324,0,224,0,0,224,144,0,24],18325,[]⟩ else if state = 1 then ⟨false,576,32725,[0,0,0,0,0,0,0,0,1224,0,864,0,0,0,624,384,324,0,224,0,0,224,144],18325,[0,0,0,0,0,0,2400]⟩ else ⟨false,576,32725,[0,0,0,0,0,0,0,0,1224,0,864,0,0,0,624,384,324,0,224,0,0,224,144],18325,[0,0,0,0,0,0,2400,0,0,0,0,0,1200]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,324,15295,[0,0,0,0,0,0,0,0,486,0,324,0,216,0,216,108,81,0,36,0,0,36],8815,[]⟩ else if state = 1 then ⟨false,1296,76475,[0,0,0,0,0,0,0,0,2754,0,1944,0,0,0,1404,864,729,0,504,0,0,504,324],44075,[0,0,0,0,0,0,5400]⟩ else ⟨false,360,15295,[0,0,0,0,0,0,0,0,450,0,288,0,0,0,180,72,45],8815,[0,0,0,0,0,0,1080,0,0,0,0,0,540]⟩)
                else (if state = 0 then ⟨false,270,14630,[0,0,0,0,0,0,0,0,540,0,378,0,270,0,270,162,135,0,90,0,0,90,54],8150,[]⟩ else if state = 1 then ⟨false,16200,950950,[0,0,0,0,0,0,0,0,36450,0,25920,0,0,0,18900,11880,10125,0,7200,0,0,7200,4860,0,0,648],529750,[0,0,0,0,0,0,70200]⟩ else ⟨false,1296,73150,[0,0,0,0,0,0,0,0,2754,0,1944,0,0,0,1404,864,729,0,504,0,0,504,324],40750,[0,0,0,0,0,0,5400,0,0,0,0,0,2700]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,144,8050,[0,0,0,0,0,0,0,0,306,0,216,0,156,0,156,96,81,0,56,0,0,56,36,0,6],4450,[]⟩ else if state = 1 then ⟨false,144,8050,[0,0,0,0,0,0,0,0,306,0,216,0,0,0,156,96,81,0,56,0,0,56,36],4450,[0,0,0,0,0,0,600]⟩ else ⟨false,144,8050,[0,0,0,0,0,0,0,0,306,0,216,0,0,0,156,96,81,0,56,0,0,56,36],4450,[0,0,0,0,0,0,600,0,0,0,0,0,300]⟩)
                else (if state = 0 then ⟨false,1800,100100,[0,0,0,0,0,0,0,0,4050,0,2880,0,2100,0,2100,1320,1125,0,800,0,0,800,540,0,150,72],53300,[]⟩ else if state = 1 then ⟨false,1800,100100,[0,0,0,0,0,0,0,0,4050,0,2880,0,0,0,2100,1320,1125,0,800,0,0,800,540,0,0,72],53300,[0,0,0,0,0,0,7800]⟩ else ⟨false,1800,100100,[0,0,0,0,0,0,0,0,4050,0,2880,0,0,0,2100,1320,1125,0,800,0,0,800,540,0,0,72],53300,[0,0,0,0,0,0,7800,0,0,0,0,0,3900]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,311040,16900975,[0,0,0,0,0,0,0,0,544320,0,373248,0,259200,0,259200,145152,116640,0,69120,0,0,69120],10058095,[]⟩ else if state = 1 then ⟨false,311040,16900975,[0,0,0,0,0,0,0,0,544320,0,373248,0,0,0,259200,145152,116640,0,69120,0,0,69120],10058095,[0,0,0,0,0,0,1140480]⟩ else ⟨false,380160,16900975,[0,0,0,0,0,0,0,0,475200,0,304128,0,0,0,190080,76032,47520],10058095,[0,0,0,0,0,0,1140480,0,0,0,0,0,570240]⟩)
                else (if state = 0 then ⟨false,142560,8083075,[0,0,0,0,0,0,0,0,285120,0,199584,0,142560,0,142560,85536,71280,0,47520,0,0,47520,12960],4661635,[]⟩ else if state = 1 then ⟨false,142560,8083075,[0,0,0,0,0,0,0,0,285120,0,199584,0,0,0,142560,85536,71280,0,47520,0,0,47520,12960],4661635,[0,0,0,0,0,0,570240]⟩ else ⟨false,17280,734825,[0,0,0,0,0,0,0,0,21600,0,13824,0,0,0,8640,3456,2160],423785,[0,0,0,0,0,0,51840,0,0,0,0,0,25920]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,15840,889525,[0,0,0,0,0,0,0,0,31680,0,22176,0,15840,0,15840,9504,7920,0,5280,0,0,5280,1440],509365,[]⟩ else if state = 1 then ⟨false,15840,889525,[0,0,0,0,0,0,0,0,31680,0,22176,0,0,0,15840,9504,7920,0,5280,0,0,5280,1440],509365,[0,0,0,0,0,0,63360]⟩ else ⟨false,21120,889525,[0,0,0,0,0,0,0,0,26400,0,16896,0,0,0,10560,4224,2640],509365,[0,0,0,0,0,0,63360,0,0,0,0,0,31680]⟩)
                else (if state = 0 then ⟨false,7920,425425,[0,0,0,0,0,0,0,0,15840,0,11088,0,7920,0,7920,4752,3960,0,2640,0,0,2640,720],235345,[]⟩ else if state = 1 then ⟨false,7920,425425,[0,0,0,0,0,0,0,0,15840,0,11088,0,0,0,7920,4752,3960,0,2640,0,0,2640,720],235345,[0,0,0,0,0,0,31680]⟩ else ⟨false,8640,425425,[0,0,0,0,0,0,0,0,15120,0,10368,0,0,0,7200,4032,3240,0,1920,0,0,1920],235345,[0,0,0,0,0,0,31680,0,0,0,0,0,15840]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,17820,994175,[0,0,0,0,0,0,0,0,35640,0,24948,0,17820,0,17820,10692,8910,0,5940,0,0,5940,1620],566495,[]⟩ else if state = 1 then ⟨false,17820,994175,[0,0,0,0,0,0,0,0,35640,0,24948,0,0,0,17820,10692,8910,0,5940,0,0,5940,1620],566495,[0,0,0,0,0,0,71280]⟩ else ⟨false,19440,994175,[0,0,0,0,0,0,0,0,34020,0,23328,0,0,0,16200,9072,7290,0,4320,0,0,4320],566495,[0,0,0,0,0,0,71280,0,0,0,0,0,35640]⟩)
                else (if state = 0 then ⟨false,8910,475475,[0,0,0,0,0,0,0,0,17820,0,12474,0,8910,0,8910,5346,4455,0,2970,0,0,2970,810],261635,[]⟩ else if state = 1 then ⟨false,42768,2377375,[0,0,0,0,0,0,0,0,90882,0,64152,0,0,0,46332,28512,24057,0,16632,0,0,16632,5832,0,0,0,1782],1308175,[0,0,0,0,0,0,178200]⟩ else ⟨false,9720,475475,[0,0,0,0,0,0,0,0,17010,0,11664,0,0,0,8100,4536,3645,0,2160,0,0,2160],261635,[0,0,0,0,0,0,35640,0,0,0,0,0,17820]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,990,52325,[0,0,0,0,0,0,0,0,1980,0,1386,0,990,0,990,594,495,0,330,0,0,330,90],28565,[]⟩ else if state = 1 then ⟨false,990,52325,[0,0,0,0,0,0,0,0,1980,0,1386,0,0,0,990,594,495,0,330,0,0,330,90],28565,[0,0,0,0,0,0,3960]⟩ else ⟨false,990,52325,[0,0,0,0,0,0,0,0,1980,0,1386,0,0,0,990,594,495,0,330,0,0,330,90],28565,[0,0,0,0,0,0,3960,0,0,0,0,0,1980]⟩)
                else (if state = 0 then ⟨false,4752,250250,[0,0,0,0,0,0,0,0,10098,0,7128,0,5148,0,5148,3168,2673,0,1848,0,0,1848,648,0,198,0,198],131450,[]⟩ else if state = 1 then ⟨false,4752,250250,[0,0,0,0,0,0,0,0,10098,0,7128,0,0,0,5148,3168,2673,0,1848,0,0,1848,648,0,0,0,198],131450,[0,0,0,0,0,0,19800]⟩ else ⟨false,990,50050,[0,0,0,0,0,0,0,0,1980,0,1386,0,0,0,990,594,495,0,330,0,0,330,90],26290,[0,0,0,0,0,0,3960,0,0,0,0,0,1980]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,25920,1300075,[0,0,0,0,0,0,0,0,45360,0,31104,0,21600,0,21600,12096,9720,0,5760,0,0,5760],729835,[]⟩ else if state = 1 then ⟨false,25920,1300075,[0,0,0,0,0,0,0,0,45360,0,31104,0,0,0,21600,12096,9720,0,5760,0,0,5760],729835,[0,0,0,0,0,0,95040]⟩ else ⟨false,31680,1300075,[0,0,0,0,0,0,0,0,39600,0,25344,0,0,0,15840,6336,3960],729835,[0,0,0,0,0,0,95040,0,0,0,0,0,47520]⟩)
                else (if state = 0 then ⟨false,57024,3108875,[0,0,0,0,0,0,0,0,121176,0,85536,0,61776,0,61776,38016,32076,0,22176,0,0,22176,7776,0,2376],1683275,[]⟩ else if state = 1 then ⟨false,57024,3108875,[0,0,0,0,0,0,0,0,121176,0,85536,0,0,0,61776,38016,32076,0,22176,0,0,22176,7776],1683275,[0,0,0,0,0,0,237600]⟩ else ⟨false,57024,3108875,[0,0,0,0,0,0,0,0,121176,0,85536,0,0,0,61776,38016,32076,0,22176,0,0,22176,7776],1683275,[0,0,0,0,0,0,237600,0,0,0,0,0,118800]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,1320,68425,[0,0,0,0,0,0,0,0,2640,0,1848,0,1320,0,1320,792,660,0,440,0,0,440,120],36745,[]⟩ else if state = 1 then ⟨false,6336,342125,[0,0,0,0,0,0,0,0,13464,0,9504,0,0,0,6864,4224,3564,0,2464,0,0,2464,864],183725,[0,0,0,0,0,0,26400]⟩ else ⟨false,6336,342125,[0,0,0,0,0,0,0,0,13464,0,9504,0,0,0,6864,4224,3564,0,2464,0,0,2464,864],183725,[0,0,0,0,0,0,26400,0,0,0,0,0,13200]⟩)
                else (if state = 0 then ⟨false,3168,163625,[0,0,0,0,0,0,0,0,6732,0,4752,0,3432,0,3432,2112,1782,0,1232,0,0,1232,432,0,132],84425,[]⟩ else if state = 1 then ⟨false,114400,6381375,[0,0,0,0,0,0,0,0,271700,0,194480,0,0,0,143000,91520,78650,0,57200,0,0,57200,26000,0,0,9152,4400],3292575,[0,0,0,0,0,0,514800]⟩ else ⟨false,3168,163625,[0,0,0,0,0,0,0,0,6732,0,4752,0,0,0,3432,2112,1782,0,1232,0,0,1232,432],84425,[0,0,0,0,0,0,13200,0,0,0,0,0,6600]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,2970,152950,[0,0,0,0,0,0,0,0,5940,0,4158,0,2970,0,2970,1782,1485,0,990,0,0,990,270],81670,[]⟩ else if state = 1 then ⟨false,14256,764750,[0,0,0,0,0,0,0,0,30294,0,21384,0,0,0,15444,9504,8019,0,5544,0,0,5544,1944],408350,[0,0,0,0,0,0,59400]⟩ else ⟨false,3240,152950,[0,0,0,0,0,0,0,0,5670,0,3888,0,0,0,2700,1512,1215,0,720,0,0,720],81670,[0,0,0,0,0,0,11880,0,0,0,0,0,5940]⟩)
                else (if state = 0 then ⟨false,14256,731500,[0,0,0,0,0,0,0,0,30294,0,21384,0,15444,0,15444,9504,8019,0,5544,0,0,5544,1944,0,594],375100,[]⟩ else if state = 1 then ⟨false,171600,9509500,[0,0,0,0,0,0,0,0,407550,0,291720,0,0,0,214500,137280,117975,0,85800,0,0,85800,39000,0,0,13728,6600],4876300,[0,0,0,0,0,0,772200]⟩ else ⟨false,14256,731500,[0,0,0,0,0,0,0,0,30294,0,21384,0,0,0,15444,9504,8019,0,5544,0,0,5544,1944],375100,[0,0,0,0,0,0,59400,0,0,0,0,0,29700]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,1584,80500,[0,0,0,0,0,0,0,0,3366,0,2376,0,1716,0,1716,1056,891,0,616,0,0,616,216,0,66],40900,[]⟩ else if state = 1 then ⟨false,57200,3139500,[0,0,0,0,0,0,0,0,135850,0,97240,0,0,0,71500,45760,39325,0,28600,0,0,28600,13000,0,0,4576,2200],1595100,[0,0,0,0,0,0,257400]⟩ else ⟨false,1584,80500,[0,0,0,0,0,0,0,0,3366,0,2376,0,0,0,1716,1056,891,0,616,0,0,616,216],40900,[0,0,0,0,0,0,6600,0,0,0,0,0,3300]⟩)
                else (if state = 0 then ⟨false,57200,3003000,[0,0,0,0,0,0,0,0,135850,0,97240,0,71500,0,71500,45760,39325,0,28600,0,0,28600,13000,0,7150,4576,2200],1458600,[]⟩ else if state = 1 then ⟨false,57200,3003000,[0,0,0,0,0,0,0,0,135850,0,97240,0,0,0,71500,45760,39325,0,28600,0,0,28600,13000,0,0,4576,2200],1458600,[0,0,0,0,0,0,257400]⟩ else ⟨false,57200,3003000,[0,0,0,0,0,0,0,0,135850,0,97240,0,0,0,71500,45760,39325,0,28600,0,0,28600,13000,0,0,4576,2200],1458600,[0,0,0,0,0,0,257400,0,0,0,0,0,128700]⟩))))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,112320,0,76032,0,51840,0,34560,27648,21600,0,11520,0,0,0,3456],1928675,[]⟩ else if state = 1 then ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,112320,0,76032,0,0,0,34560,27648,21600,0,11520,0,0,0,3456],1928675,[0,0,0,0,0,0,241920]⟩ else ⟨false,80640,3380195,[0,0,0,0,0,0,0,0,100800,0,64512,0,0,0,23040,16128,10080],1928675,[0,0,0,0,0,0,241920,0,0,0,0,0,120960]⟩)
                else (if state = 0 then ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,56160,0,38016,0,25920,0,17280,13824,10800,0,5760,0,0,0,1728],890855,[]⟩ else if state = 1 then ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,56160,0,38016,0,0,0,17280,13824,10800,0,5760,0,0,0,1728],890855,[0,0,0,0,0,0,120960]⟩ else ⟨false,36288,1616615,[0,0,0,0,0,0,0,0,54432,0,36288,0,0,0,15552,12096,9072,0,4032],890855,[0,0,0,0,0,0,120960,0,0,0,0,0,60480]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,3360,177905,[0,0,0,0,0,0,0,0,6720,0,4704,0,3360,0,2400,2016,1680,0,1120,0,0,480,672],97265,[]⟩ else if state = 1 then ⟨false,3360,177905,[0,0,0,0,0,0,0,0,6720,0,4704,0,0,0,2400,2016,1680,0,1120,0,0,480,672],97265,[0,0,0,0,0,0,13440]⟩ else ⟨false,4032,177905,[0,0,0,0,0,0,0,0,6048,0,4032,0,0,0,1728,1344,1008,0,448],97265,[0,0,0,0,0,0,13440,0,0,0,0,0,6720]⟩)
                else (if state = 0 then ⟨false,1680,85085,[0,0,0,0,0,0,0,0,3360,0,2352,0,1680,0,1200,1008,840,0,560,0,0,240,336],44765,[]⟩ else if state = 1 then ⟨false,1680,85085,[0,0,0,0,0,0,0,0,3360,0,2352,0,0,0,1200,1008,840,0,560,0,0,240,336],44765,[0,0,0,0,0,0,6720]⟩ else ⟨false,1920,85085,[0,0,0,0,0,0,0,0,3120,0,2112,0,0,0,960,768,600,0,320,0,0,0,96],44765,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,4320,198835,[0,0,0,0,0,0,0,0,7020,0,4752,0,3240,0,2160,1728,1350,0,720,0,0,0,216],108115,[]⟩ else if state = 1 then ⟨false,4320,198835,[0,0,0,0,0,0,0,0,7020,0,4752,0,0,0,2160,1728,1350,0,720,0,0,0,216],108115,[0,0,0,0,0,0,15120]⟩ else ⟨false,4536,198835,[0,0,0,0,0,0,0,0,6804,0,4536,0,0,0,1944,1512,1134,0,504],108115,[0,0,0,0,0,0,15120,0,0,0,0,0,7560]⟩)
                else (if state = 0 then ⟨false,1890,95095,[0,0,0,0,0,0,0,0,3780,0,2646,0,1890,0,1350,1134,945,0,630,0,0,270,378],49735,[]⟩ else if state = 1 then ⟨false,9072,475475,[0,0,0,0,0,0,0,0,19278,0,13608,0,0,0,7128,6048,5103,0,3528,0,0,1728,2268,0,0,0,378],248675,[0,0,0,0,0,0,37800]⟩ else ⟨false,2160,95095,[0,0,0,0,0,0,0,0,3510,0,2376,0,0,0,1080,864,675,0,360,0,0,0,108],49735,[0,0,0,0,0,0,7560,0,0,0,0,0,3780]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,210,10465,[0,0,0,0,0,0,0,0,420,0,294,0,210,0,150,126,105,0,70,0,0,30,42],5425,[]⟩ else if state = 1 then ⟨false,210,10465,[0,0,0,0,0,0,0,0,420,0,294,0,0,0,150,126,105,0,70,0,0,30,42],5425,[0,0,0,0,0,0,840]⟩ else ⟨false,210,10465,[0,0,0,0,0,0,0,0,420,0,294,0,0,0,150,126,105,0,70,0,0,30,42],5425,[0,0,0,0,0,0,840,0,0,0,0,0,420]⟩)
                else (if state = 0 then ⟨false,210,10010,[0,0,0,0,0,0,0,0,420,0,294,0,210,0,150,126,105,0,70,0,0,30,42],4970,[]⟩ else if state = 1 then ⟨false,1008,50050,[0,0,0,0,0,0,0,0,2142,0,1512,0,0,0,792,672,567,0,392,0,0,192,252,0,0,0,42],24850,[0,0,0,0,0,0,4200]⟩ else ⟨false,1008,50050,[0,0,0,0,0,0,0,0,2142,0,1512,0,0,0,792,672,567,0,392,0,0,192,252,0,0,0,42],24850,[0,0,0,0,0,0,4200,0,0,0,0,0,2100]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,5760,260015,[0,0,0,0,0,0,0,0,9360,0,6336,0,4320,0,2880,2304,1800,0,960,0,0,0,288],139055,[]⟩ else if state = 1 then ⟨false,24192,1300075,[0,0,0,0,0,0,0,0,51408,0,36288,0,0,0,19008,16128,13608,0,9408,0,0,4608,6048],695275,[0,0,0,0,0,0,100800]⟩ else ⟨false,5760,260015,[0,0,0,0,0,0,0,0,9360,0,6336,0,0,0,2880,2304,1800,0,960,0,0,0,288],139055,[0,0,0,0,0,0,20160,0,0,0,0,0,10080]⟩)
                else (if state = 0 then ⟨false,12096,621775,[0,0,0,0,0,0,0,0,25704,0,18144,0,13104,0,9504,8064,6804,0,4704,0,0,2304,3024,0,504],319375,[]⟩ else if state = 1 then ⟨false,12096,621775,[0,0,0,0,0,0,0,0,25704,0,18144,0,0,0,9504,8064,6804,0,4704,0,0,2304,3024],319375,[0,0,0,0,0,0,50400]⟩ else ⟨false,12096,621775,[0,0,0,0,0,0,0,0,25704,0,18144,0,0,0,9504,8064,6804,0,4704,0,0,2304,3024],319375,[0,0,0,0,0,0,50400,0,0,0,0,0,25200]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,840,41055,[0,0,0,0,0,0,0,0,1680,0,1176,0,840,0,600,504,420,0,280,0,0,120,168],20895,[]⟩ else if state = 1 then ⟨false,50400,2668575,[0,0,0,0,0,0,0,0,113400,0,80640,0,0,0,43200,36960,31500,0,22400,0,0,12000,15120,0,0,2016],1358175,[0,0,0,0,0,0,218400]⟩ else ⟨false,4032,205275,[0,0,0,0,0,0,0,0,8568,0,6048,0,0,0,3168,2688,2268,0,1568,0,0,768,1008],104475,[0,0,0,0,0,0,16800,0,0,0,0,0,8400]⟩)
                else (if state = 0 then ⟨false,25200,1276275,[0,0,0,0,0,0,0,0,56700,0,40320,0,29400,0,21600,18480,15750,0,11200,0,0,6000,7560,0,2100,1008],621075,[]⟩ else if state = 1 then ⟨false,72800,3828825,[0,0,0,0,0,0,0,0,172900,0,123760,0,0,0,67600,58240,50050,0,36400,0,0,20800,25480,0,0,5824,2800],1863225,[0,0,0,0,0,0,327600]⟩ else ⟨false,2016,98175,[0,0,0,0,0,0,0,0,4284,0,3024,0,0,0,1584,1344,1134,0,784,0,0,384,504],47775,[0,0,0,0,0,0,8400,0,0,0,0,0,4200]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,3024,152950,[0,0,0,0,0,0,0,0,6426,0,4536,0,3276,0,2376,2016,1701,0,1176,0,0,576,756,0,126],77350,[]⟩ else if state = 1 then ⟨false,3024,152950,[0,0,0,0,0,0,0,0,6426,0,4536,0,0,0,2376,2016,1701,0,1176,0,0,576,756],77350,[0,0,0,0,0,0,12600]⟩ else ⟨false,3024,152950,[0,0,0,0,0,0,0,0,6426,0,4536,0,0,0,2376,2016,1701,0,1176,0,0,576,756],77350,[0,0,0,0,0,0,12600,0,0,0,0,0,6300]⟩)
                else (if state = 0 then ⟨false,37800,1901900,[0,0,0,0,0,0,0,0,85050,0,60480,0,44100,0,32400,27720,23625,0,16800,0,0,9000,11340,0,3150,1512],919100,[]⟩ else if state = 1 then ⟨false,37800,1901900,[0,0,0,0,0,0,0,0,85050,0,60480,0,0,0,32400,27720,23625,0,16800,0,0,9000,11340,0,0,1512],919100,[0,0,0,0,0,0,163800]⟩ else ⟨false,37800,1901900,[0,0,0,0,0,0,0,0,85050,0,60480,0,0,0,32400,27720,23625,0,16800,0,0,9000,11340,0,0,1512],919100,[0,0,0,0,0,0,163800,0,0,0,0,0,81900]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,1008,48300,[0,0,0,0,0,0,0,0,2142,0,1512,0,1092,0,792,672,567,0,392,0,0,192,252,0,42],23100,[]⟩ else if state = 1 then ⟨false,12600,627900,[0,0,0,0,0,0,0,0,28350,0,20160,0,0,0,10800,9240,7875,0,5600,0,0,3000,3780,0,0,504],300300,[0,0,0,0,0,0,54600]⟩ else ⟨false,12600,627900,[0,0,0,0,0,0,0,0,28350,0,20160,0,0,0,10800,9240,7875,0,5600,0,0,3000,3780,0,0,504],300300,[0,0,0,0,0,0,54600,0,0,0,0,0,27300]⟩)
                else (if state = 0 then ⟨false,36400,1801800,[0,0,0,0,0,0,0,0,86450,0,61880,0,45500,0,33800,29120,25025,0,18200,0,0,10400,12740,0,4550,2912,1400],819000,[]⟩ else if state = 1 then ⟨false,36400,1801800,[0,0,0,0,0,0,0,0,86450,0,61880,0,0,0,33800,29120,25025,0,18200,0,0,10400,12740,0,0,2912,1400],819000,[0,0,0,0,0,0,163800]⟩ else ⟨false,36400,1801800,[0,0,0,0,0,0,0,0,86450,0,61880,0,0,0,33800,29120,25025,0,18200,0,0,10400,12740,0,0,2912,1400],819000,[0,0,0,0,0,0,163800,0,0,0,0,0,81900]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,332640,16900975,[0,0,0,0,0,0,0,0,665280,0,465696,0,332640,0,237600,199584,166320,0,110880,0,0,47520,30240],8917615,[]⟩ else if state = 1 then ⟨false,332640,16900975,[0,0,0,0,0,0,0,0,665280,0,465696,0,0,0,237600,199584,166320,0,110880,0,0,47520,30240],8917615,[0,0,0,0,0,0,1330560]⟩ else ⟨false,380160,16900975,[0,0,0,0,0,0,0,0,617760,0,418176,0,0,0,190080,152064,118800,0,63360],8917615,[0,0,0,0,0,0,1330560,0,0,0,0,0,665280]⟩)
                else (if state = 0 then ⟨false,166320,8083075,[0,0,0,0,0,0,0,0,332640,0,232848,0,166320,0,118800,99792,83160,0,55440,0,0,23760,15120],4091395,[]⟩ else if state = 1 then ⟨false,798336,40415375,[0,0,0,0,0,0,0,0,1696464,0,1197504,0,0,0,627264,532224,449064,0,310464,0,0,152064,108864,0,0,0,33264],20456975,[0,0,0,0,0,0,3326400]⟩ else ⟨false,166320,8083075,[0,0,0,0,0,0,0,0,332640,0,232848,0,0,0,118800,99792,83160,0,55440,0,0,23760,15120],4091395,[0,0,0,0,0,0,665280,0,0,0,0,0,332640]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,18480,889525,[0,0,0,0,0,0,0,0,36960,0,25872,0,18480,0,13200,11088,9240,0,6160,0,0,2640,1680],446005,[]⟩ else if state = 1 then ⟨false,88704,4447625,[0,0,0,0,0,0,0,0,188496,0,133056,0,0,0,69696,59136,49896,0,34496,0,0,16896,12096,0,0,0,3696],2230025,[0,0,0,0,0,0,369600]⟩ else ⟨false,20160,889525,[0,0,0,0,0,0,0,0,35280,0,24192,0,0,0,11520,9408,7560,0,4480,0,0,960],446005,[0,0,0,0,0,0,73920,0,0,0,0,0,36960]⟩)
                else (if state = 0 then ⟨false,44352,2127125,[0,0,0,0,0,0,0,0,94248,0,66528,0,48048,0,34848,29568,24948,0,17248,0,0,8448,6048,0,1848,0,1848],1018325,[]⟩ else if state = 1 then ⟨false,123200,6381375,[0,0,0,0,0,0,0,0,292600,0,209440,0,0,0,114400,98560,84700,0,61600,0,0,35200,28000,0,0,9856,15400],3054975,[0,0,0,0,0,0,554400]⟩ else ⟨false,9240,425425,[0,0,0,0,0,0,0,0,18480,0,12936,0,0,0,6600,5544,4620,0,3080,0,0,1320,840],203665,[0,0,0,0,0,0,36960,0,0,0,0,0,18480]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,20790,994175,[0,0,0,0,0,0,0,0,41580,0,29106,0,20790,0,14850,12474,10395,0,6930,0,0,2970,1890],495215,[]⟩ else if state = 1 then ⟨false,99792,4970875,[0,0,0,0,0,0,0,0,212058,0,149688,0,0,0,78408,66528,56133,0,38808,0,0,19008,13608,0,0,0,4158],2476075,[0,0,0,0,0,0,415800]⟩ else ⟨false,22680,994175,[0,0,0,0,0,0,0,0,39690,0,27216,0,0,0,12960,10584,8505,0,5040,0,0,1080],495215,[0,0,0,0,0,0,83160,0,0,0,0,0,41580]⟩)
                else (if state = 0 then ⟨false,20790,950950,[0,0,0,0,0,0,0,0,41580,0,29106,0,20790,0,14850,12474,10395,0,6930,0,0,2970,1890],451990,[]⟩ else if state = 1 then ⟨false,99792,4754750,[0,0,0,0,0,0,0,0,212058,0,149688,0,0,0,78408,66528,56133,0,38808,0,0,19008,13608,0,0,0,4158],2259950,[0,0,0,0,0,0,415800]⟩ else ⟨false,20790,950950,[0,0,0,0,0,0,0,0,41580,0,29106,0,0,0,14850,12474,10395,0,6930,0,0,2970,1890],451990,[0,0,0,0,0,0,83160,0,0,0,0,0,41580]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2310,104650,[0,0,0,0,0,0,0,0,4620,0,3234,0,2310,0,1650,1386,1155,0,770,0,0,330,210],49210,[]⟩ else if state = 1 then ⟨false,11088,523250,[0,0,0,0,0,0,0,0,23562,0,16632,0,0,0,8712,7392,6237,0,4312,0,0,2112,1512,0,0,0,462],246050,[0,0,0,0,0,0,46200]⟩ else ⟨false,11088,523250,[0,0,0,0,0,0,0,0,23562,0,16632,0,0,0,8712,7392,6237,0,4312,0,0,2112,1512,0,0,0,462],246050,[0,0,0,0,0,0,46200,0,0,0,0,0,23100]⟩)
                else (if state = 0 then ⟨false,11088,500500,[0,0,0,0,0,0,0,0,23562,0,16632,0,12012,0,8712,7392,6237,0,4312,0,0,2112,1512,0,462,0,462],223300,[]⟩ else if state = 1 then ⟨false,30800,1501500,[0,0,0,0,0,0,0,0,73150,0,52360,0,0,0,28600,24640,21175,0,15400,0,0,8800,7000,0,0,2464,3850],669900,[0,0,0,0,0,0,138600]⟩ else ⟨false,11088,500500,[0,0,0,0,0,0,0,0,23562,0,16632,0,0,0,8712,7392,6237,0,4312,0,0,2112,1512,0,0,0,462],223300,[0,0,0,0,0,0,46200,0,0,0,0,0,23100]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,133056,6500375,[0,0,0,0,0,0,0,0,282744,0,199584,0,144144,0,104544,88704,74844,0,51744,0,0,25344,18144,0,5544],3173975,[]⟩ else if state = 1 then ⟨false,133056,6500375,[0,0,0,0,0,0,0,0,282744,0,199584,0,0,0,104544,88704,74844,0,51744,0,0,25344,18144],3173975,[0,0,0,0,0,0,554400]⟩ else ⟨false,133056,6500375,[0,0,0,0,0,0,0,0,282744,0,199584,0,0,0,104544,88704,74844,0,51744,0,0,25344,18144],3173975,[0,0,0,0,0,0,554400,0,0,0,0,0,277200]⟩)
                else (if state = 0 then ⟨false,66528,3108875,[0,0,0,0,0,0,0,0,141372,0,99792,0,72072,0,52272,44352,37422,0,25872,0,0,12672,9072,0,2772],1445675,[]⟩ else if state = 1 then ⟨false,800800,40415375,[0,0,0,0,0,0,0,0,1901900,0,1361360,0,0,0,743600,640640,550550,0,400400,0,0,228800,182000,0,0,64064,30800],18793775,[0,0,0,0,0,0,3603600]⟩ else ⟨false,831600,40415375,[0,0,0,0,0,0,0,0,1871100,0,1330560,0,0,0,712800,609840,519750,0,369600,0,0,198000,151200,0,0,33264],18793775,[0,0,0,0,0,0,3603600,0,0,0,0,0,1801800]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,22176,1026375,[0,0,0,0,0,0,0,0,47124,0,33264,0,24024,0,17424,14784,12474,0,8624,0,0,4224,3024,0,924],471975,[]⟩ else if state = 1 then ⟨false,277200,13342875,[0,0,0,0,0,0,0,0,623700,0,443520,0,0,0,237600,203280,173250,0,123200,0,0,66000,50400,0,0,11088],6135675,[0,0,0,0,0,0,1201200]⟩ else ⟨false,22176,1026375,[0,0,0,0,0,0,0,0,47124,0,33264,0,0,0,17424,14784,12474,0,8624,0,0,4224,3024],471975,[0,0,0,0,0,0,92400,0,0,0,0,0,46200]⟩)
                else (if state = 0 then ⟨false,138600,6381375,[0,0,0,0,0,0,0,0,311850,0,221760,0,161700,0,118800,101640,86625,0,61600,0,0,33000,25200,0,11550,5544],2777775,[]⟩ else if state = 1 then ⟨false,400400,19144125,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,0,114400,91000,0,0,32032,15400],8333325,[0,0,0,0,0,0,1801800]⟩ else ⟨false,400400,19144125,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,0,114400,91000,0,0,32032,15400],8333325,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,33264,1529500,[0,0,0,0,0,0,0,0,70686,0,49896,0,36036,0,26136,22176,18711,0,12936,0,0,6336,4536,0,1386],697900,[]⟩ else if state = 1 then ⟨false,400400,19883500,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,0,114400,91000,0,0,32032,15400],9072700,[0,0,0,0,0,0,1801800]⟩ else ⟨false,33264,1529500,[0,0,0,0,0,0,0,0,70686,0,49896,0,0,0,26136,22176,18711,0,12936,0,0,6336,4536],697900,[0,0,0,0,0,0,138600,0,0,0,0,0,69300]⟩)
                else (if state = 0 then ⟨false,400400,19019000,[0,0,0,0,0,0,0,0,950950,0,680680,0,500500,0,371800,320320,275275,0,200200,0,0,114400,91000,0,50050,32032,15400],8208200,[]⟩ else if state = 1 then ⟨false,386100,19019000,[0,0,0,0,0,0,0,0,965250,0,694980,0,0,0,386100,334620,289575,0,214500,0,0,128700,105300,0,0,46332,29700,14300],8208200,[0,0,0,0,0,0,1801800]⟩ else ⟨false,400400,19019000,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,0,114400,91000,0,0,32032,15400],8208200,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,138600,6279000,[0,0,0,0,0,0,0,0,311850,0,221760,0,161700,0,118800,101640,86625,0,61600,0,0,33000,25200,0,11550,5544],2675400,[]⟩ else if state = 1 then ⟨false,386100,18837000,[0,0,0,0,0,0,0,0,965250,0,694980,0,0,0,386100,334620,289575,0,214500,0,0,128700,105300,0,0,46332,29700,14300],8026200,[0,0,0,0,0,0,1801800]⟩ else ⟨false,138600,6279000,[0,0,0,0,0,0,0,0,311850,0,221760,0,0,0,118800,101640,86625,0,61600,0,0,33000,25200,0,0,5544],2675400,[0,0,0,0,0,0,600600,0,0,0,0,0,300300]⟩)
                else (if state = 0 then ⟨false,400400,18018000,[0,0,0,0,0,0,0,0,950950,0,680680,0,500500,0,371800,320320,275275,0,200200,0,0,114400,91000,0,50050,32032,15400],7207200,[]⟩ else if state = 1 then ⟨false,386100,18018000,[0,0,0,0,0,0,0,0,965250,0,694980,0,0,0,386100,334620,289575,0,214500,0,0,128700,105300,0,0,46332,29700,14300],7207200,[0,0,0,0,0,0,1801800]⟩ else ⟨false,400400,18018000,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,0,114400,91000,0,0,32032,15400],7207200,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩)))))))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,15552,676039,[0,0,0,0,0,0,0,0,23328,0,15552,0,10368,0,10368,5184,3888,0,1728,0,0,1728],364999,[]⟩ else if state = 1 then ⟨false,15552,676039,[0,0,0,0,0,0,0,0,23328,0,15552,0,0,0,10368,5184,3888,0,1728,0,0,1728],364999,[0,0,0,0,0,0,51840]⟩ else ⟨false,17280,676039,[0,0,0,0,0,0,0,0,21600,0,13824,0,0,0,8640,3456,2160],364999,[0,0,0,0,0,0,51840,0,0,0,0,0,25920]⟩)
                else (if state = 0 then ⟨false,7776,323323,[0,0,0,0,0,0,0,0,11664,0,7776,0,5184,0,5184,2592,1944,0,864,0,0,864],167803,[]⟩ else if state = 1 then ⟨false,7776,323323,[0,0,0,0,0,0,0,0,11664,0,7776,0,0,0,5184,2592,1944,0,864,0,0,864],167803,[0,0,0,0,0,0,25920]⟩ else ⟨false,8640,323323,[0,0,0,0,0,0,0,0,10800,0,6912,0,0,0,4320,1728,1080],167803,[0,0,0,0,0,0,25920,0,0,0,0,0,12960]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,864,35581,[0,0,0,0,0,0,0,0,1296,0,864,0,576,0,576,288,216,0,96,0,0,96],18301,[]⟩ else if state = 1 then ⟨false,864,35581,[0,0,0,0,0,0,0,0,1296,0,864,0,0,0,576,288,216,0,96,0,0,96],18301,[0,0,0,0,0,0,2880]⟩ else ⟨false,960,35581,[0,0,0,0,0,0,0,0,1200,0,768,0,0,0,480,192,120],18301,[0,0,0,0,0,0,2880,0,0,0,0,0,1440]⟩)
                else (if state = 0 then ⟨false,360,17017,[0,0,0,0,0,0,0,0,720,0,504,0,360,0,360,216,180,0,120,0,72,120,72],8377,[]⟩ else if state = 1 then ⟨false,432,17017,[0,0,0,0,0,0,0,0,648,0,432,0,0,0,288,144,108,0,48,0,0,48],8377,[0,0,0,0,0,0,1440]⟩ else ⟨false,432,17017,[0,0,0,0,0,0,0,0,648,0,432,0,0,0,288,144,108,0,48,0,0,48],8377,[0,0,0,0,0,0,1440,0,0,0,0,0,720]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,972,39767,[0,0,0,0,0,0,0,0,1458,0,972,0,648,0,648,324,243,0,108,0,0,108],20327,[]⟩ else if state = 1 then ⟨false,972,39767,[0,0,0,0,0,0,0,0,1458,0,972,0,0,0,648,324,243,0,108,0,0,108],20327,[0,0,0,0,0,0,3240]⟩ else ⟨false,972,39767,[0,0,0,0,0,0,0,0,1458,0,972,0,0,0,648,324,243,0,108,0,0,108],20327,[0,0,0,0,0,0,3240,0,0,0,0,0,1620]⟩)
                else (if state = 0 then ⟨false,810,38038,[0,0,0,0,0,0,0,0,1620,0,1134,0,810,0,810,486,405,0,270,0,162,270,162],18598,[]⟩ else if state = 1 then ⟨false,810,38038,[0,0,0,0,0,0,0,0,1620,0,1134,0,0,0,810,486,405,0,270,0,162,270,162],18598,[0,0,0,0,0,0,3240]⟩ else ⟨false,972,38038,[0,0,0,0,0,0,0,0,1458,0,972,0,0,0,648,324,243,0,108,0,0,108],18598,[0,0,0,0,0,0,3240,0,0,0,0,0,1620]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,90,4186,[0,0,0,0,0,0,0,0,180,0,126,0,90,0,90,54,45,0,30,0,18,30,18],2026,[]⟩ else if state = 1 then ⟨false,90,4186,[0,0,0,0,0,0,0,0,180,0,126,0,0,0,90,54,45,0,30,0,18,30,18],2026,[0,0,0,0,0,0,360]⟩ else ⟨false,108,4186,[0,0,0,0,0,0,0,0,162,0,108,0,0,0,72,36,27,0,12,0,0,12],2026,[0,0,0,0,0,0,360,0,0,0,0,0,180]⟩)
                else (if state = 0 then ⟨false,90,4004,[0,0,0,0,0,0,0,0,180,0,126,0,90,0,90,54,45,0,30,0,18,30,18],1844,[]⟩ else if state = 1 then ⟨false,90,4004,[0,0,0,0,0,0,0,0,180,0,126,0,0,0,90,54,45,0,30,0,18,30,18],1844,[0,0,0,0,0,0,360]⟩ else ⟨false,90,4004,[0,0,0,0,0,0,0,0,180,0,126,0,0,0,90,54,45,0,30,0,18,30,18],1844,[0,0,0,0,0,0,360,0,0,0,0,0,180]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,1296,52003,[0,0,0,0,0,0,0,0,1944,0,1296,0,864,0,864,432,324,0,144,0,0,144],26083,[]⟩ else if state = 1 then ⟨false,1296,52003,[0,0,0,0,0,0,0,0,1944,0,1296,0,0,0,864,432,324,0,144,0,0,144],26083,[0,0,0,0,0,0,4320]⟩ else ⟨false,1440,52003,[0,0,0,0,0,0,0,0,1800,0,1152,0,0,0,720,288,180],26083,[0,0,0,0,0,0,4320,0,0,0,0,0,2160]⟩)
                else (if state = 0 then ⟨false,540,24871,[0,0,0,0,0,0,0,0,1080,0,756,0,540,0,540,324,270,0,180,0,108,180,108],11911,[]⟩ else if state = 1 then ⟨false,648,24871,[0,0,0,0,0,0,0,0,972,0,648,0,0,0,432,216,162,0,72,0,0,72],11911,[0,0,0,0,0,0,2160]⟩ else ⟨false,648,24871,[0,0,0,0,0,0,0,0,972,0,648,0,0,0,432,216,162,0,72,0,0,72],11911,[0,0,0,0,0,0,2160,0,0,0,0,0,1080]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,60,2737,[0,0,0,0,0,0,0,0,120,0,84,0,60,0,60,36,30,0,20,0,12,20,12],1297,[]⟩ else if state = 1 then ⟨false,288,13685,[0,0,0,0,0,0,0,0,612,0,432,0,0,0,312,192,162,0,112,0,72,112,72],6485,[0,0,0,0,0,0,1200]⟩ else ⟨false,72,2737,[0,0,0,0,0,0,0,0,108,0,72,0,0,0,48,24,18,0,8,0,0,8],1297,[0,0,0,0,0,0,240,0,0,0,0,0,120]⟩)
                else (if state = 0 then ⟨false,30,1309,[0,0,0,0,0,0,0,0,60,0,42,0,30,0,30,18,15,0,10,0,6,10,6],589,[]⟩ else if state = 1 then ⟨false,1800,85085,[0,0,0,0,0,0,0,0,4050,0,2880,0,0,0,2100,1320,1125,0,800,0,540,800,540,0,0,72],38285,[0,0,0,0,0,0,7800]⟩ else ⟨false,36,1309,[0,0,0,0,0,0,0,0,54,0,36,0,0,0,24,12,9,0,4,0,0,4],589,[0,0,0,0,0,0,120,0,0,0,0,0,60]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,324,12236,[0,0,0,0,0,0,0,0,486,0,324,0,216,0,216,108,81,0,36,0,0,36],5756,[]⟩ else if state = 1 then ⟨false,1296,61180,[0,0,0,0,0,0,0,0,2754,0,1944,0,0,0,1404,864,729,0,504,0,324,504,324],28780,[0,0,0,0,0,0,5400]⟩ else ⟨false,324,12236,[0,0,0,0,0,0,0,0,486,0,324,0,0,0,216,108,81,0,36,0,0,36],5756,[0,0,0,0,0,0,1080,0,0,0,0,0,540]⟩)
                else (if state = 0 then ⟨false,1296,58520,[0,0,0,0,0,0,0,0,2754,0,1944,0,1404,0,1404,864,729,0,504,0,324,504,324,0,54],26120,[]⟩ else if state = 1 then ⟨false,16200,760760,[0,0,0,0,0,0,0,0,36450,0,25920,0,0,0,18900,11880,10125,0,7200,0,4860,7200,4860,0,0,648],339560,[0,0,0,0,0,0,70200]⟩ else ⟨false,324,11704,[0,0,0,0,0,0,0,0,486,0,324,0,0,0,216,108,81,0,36,0,0,36],5224,[0,0,0,0,0,0,1080,0,0,0,0,0,540]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,144,6440,[0,0,0,0,0,0,0,0,306,0,216,0,156,0,156,96,81,0,56,0,36,56,36,0,6],2840,[]⟩ else if state = 1 then ⟨false,144,6440,[0,0,0,0,0,0,0,0,306,0,216,0,0,0,156,96,81,0,56,0,36,56,36],2840,[0,0,0,0,0,0,600]⟩ else ⟨false,144,6440,[0,0,0,0,0,0,0,0,306,0,216,0,0,0,156,96,81,0,56,0,36,56,36],2840,[0,0,0,0,0,0,600,0,0,0,0,0,300]⟩)
                else (if state = 0 then ⟨false,1800,80080,[0,0,0,0,0,0,0,0,4050,0,2880,0,2100,0,2100,1320,1125,0,800,0,540,800,540,0,150,72],33280,[]⟩ else if state = 1 then ⟨false,1800,80080,[0,0,0,0,0,0,0,0,4050,0,2880,0,0,0,2100,1320,1125,0,800,0,540,800,540,0,0,72],33280,[0,0,0,0,0,0,7800]⟩ else ⟨false,1800,80080,[0,0,0,0,0,0,0,0,4050,0,2880,0,0,0,2100,1320,1125,0,800,0,540,800,540,0,0,72],33280,[0,0,0,0,0,0,7800,0,0,0,0,0,3900]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,85536,3380195,[0,0,0,0,0,0,0,0,128304,0,85536,0,57024,0,57024,28512,21384,0,9504,0,0,9504],1669475,[]⟩ else if state = 1 then ⟨false,85536,3380195,[0,0,0,0,0,0,0,0,128304,0,85536,0,0,0,57024,28512,21384,0,9504,0,0,9504],1669475,[0,0,0,0,0,0,285120]⟩ else ⟨false,85536,3380195,[0,0,0,0,0,0,0,0,128304,0,85536,0,0,0,57024,28512,21384,0,9504,0,0,9504],1669475,[0,0,0,0,0,0,285120,0,0,0,0,0,142560]⟩)
                else (if state = 0 then ⟨false,38880,1616615,[0,0,0,0,0,0,0,0,68040,0,46656,0,32400,0,32400,18144,14580,0,8640,0,3888,8640],761255,[]⟩ else if state = 1 then ⟨false,38880,1616615,[0,0,0,0,0,0,0,0,68040,0,46656,0,0,0,32400,18144,14580,0,8640,0,3888,8640],761255,[0,0,0,0,0,0,142560]⟩ else ⟨false,3888,146965,[0,0,0,0,0,0,0,0,5832,0,3888,0,0,0,2592,1296,972,0,432,0,0,432],69205,[0,0,0,0,0,0,12960,0,0,0,0,0,6480]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,3960,177905,[0,0,0,0,0,0,0,0,7920,0,5544,0,3960,0,3960,2376,1980,0,1320,0,792,1320,360],82865,[]⟩ else if state = 1 then ⟨false,3960,177905,[0,0,0,0,0,0,0,0,7920,0,5544,0,0,0,3960,2376,1980,0,1320,0,792,1320,360],82865,[0,0,0,0,0,0,15840]⟩ else ⟨false,4320,177905,[0,0,0,0,0,0,0,0,7560,0,5184,0,0,0,3600,2016,1620,0,960,0,432,960],82865,[0,0,0,0,0,0,15840,0,0,0,0,0,7920]⟩)
                else (if state = 0 then ⟨false,1980,85085,[0,0,0,0,0,0,0,0,3960,0,2772,0,1980,0,1980,1188,990,0,660,0,396,660,180],37565,[]⟩ else if state = 1 then ⟨false,9504,425425,[0,0,0,0,0,0,0,0,20196,0,14256,0,0,0,10296,6336,5346,0,3696,0,2376,3696,1296,0,0,0,396],187825,[0,0,0,0,0,0,39600]⟩ else ⟨false,2160,85085,[0,0,0,0,0,0,0,0,3780,0,2592,0,0,0,1800,1008,810,0,480,0,216,480],37565,[0,0,0,0,0,0,7920,0,0,0,0,0,3960]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,8910,397670,[0,0,0,0,0,0,0,0,17820,0,12474,0,8910,0,8910,5346,4455,0,2970,0,1782,2970,810],183830,[]⟩ else if state = 1 then ⟨false,8910,397670,[0,0,0,0,0,0,0,0,17820,0,12474,0,0,0,8910,5346,4455,0,2970,0,1782,2970,810],183830,[0,0,0,0,0,0,35640]⟩ else ⟨false,10692,397670,[0,0,0,0,0,0,0,0,16038,0,10692,0,0,0,7128,3564,2673,0,1188,0,0,1188],183830,[0,0,0,0,0,0,35640,0,0,0,0,0,17820]⟩)
                else (if state = 0 then ⟨false,8910,380380,[0,0,0,0,0,0,0,0,17820,0,12474,0,8910,0,8910,5346,4455,0,2970,0,1782,2970,810],166540,[]⟩ else if state = 1 then ⟨false,8910,380380,[0,0,0,0,0,0,0,0,17820,0,12474,0,0,0,8910,5346,4455,0,2970,0,1782,2970,810],166540,[0,0,0,0,0,0,35640]⟩ else ⟨false,8910,380380,[0,0,0,0,0,0,0,0,17820,0,12474,0,0,0,8910,5346,4455,0,2970,0,1782,2970,810],166540,[0,0,0,0,0,0,35640,0,0,0,0,0,17820]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,990,41860,[0,0,0,0,0,0,0,0,1980,0,1386,0,990,0,990,594,495,0,330,0,198,330,90],18100,[]⟩ else if state = 1 then ⟨false,990,41860,[0,0,0,0,0,0,0,0,1980,0,1386,0,0,0,990,594,495,0,330,0,198,330,90],18100,[0,0,0,0,0,0,3960]⟩ else ⟨false,990,41860,[0,0,0,0,0,0,0,0,1980,0,1386,0,0,0,990,594,495,0,330,0,198,330,90],18100,[0,0,0,0,0,0,3960,0,0,0,0,0,1980]⟩)
                else (if state = 0 then ⟨false,4752,200200,[0,0,0,0,0,0,0,0,10098,0,7128,0,5148,0,5148,3168,2673,0,1848,0,1188,1848,648,0,198,0,198],81400,[]⟩ else if state = 1 then ⟨false,4752,200200,[0,0,0,0,0,0,0,0,10098,0,7128,0,0,0,5148,3168,2673,0,1848,0,1188,1848,648,0,0,0,198],81400,[0,0,0,0,0,0,19800]⟩ else ⟨false,4752,200200,[0,0,0,0,0,0,0,0,10098,0,7128,0,0,0,5148,3168,2673,0,1848,0,1188,1848,648,0,0,0,198],81400,[0,0,0,0,0,0,19800,0,0,0,0,0,9900]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,5940,260015,[0,0,0,0,0,0,0,0,11880,0,8316,0,5940,0,5940,3564,2970,0,1980,0,1188,1980,540],117455,[]⟩ else if state = 1 then ⟨false,6480,260015,[0,0,0,0,0,0,0,0,11340,0,7776,0,0,0,5400,3024,2430,0,1440,0,648,1440],117455,[0,0,0,0,0,0,23760]⟩ else ⟨false,6480,260015,[0,0,0,0,0,0,0,0,11340,0,7776,0,0,0,5400,3024,2430,0,1440,0,648,1440],117455,[0,0,0,0,0,0,23760,0,0,0,0,0,11880]⟩)
                else (if state = 0 then ⟨false,2970,124355,[0,0,0,0,0,0,0,0,5940,0,4158,0,2970,0,2970,1782,1485,0,990,0,594,990,270],53075,[]⟩ else if state = 1 then ⟨false,178200,8083075,[0,0,0,0,0,0,0,0,400950,0,285120,0,0,0,207900,130680,111375,0,79200,0,53460,79200,32400,0,0,7128],3449875,[0,0,0,0,0,0,772200]⟩ else ⟨false,3240,124355,[0,0,0,0,0,0,0,0,5670,0,3888,0,0,0,2700,1512,1215,0,720,0,324,720],53075,[0,0,0,0,0,0,11880,0,0,0,0,0,5940]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,330,13685,[0,0,0,0,0,0,0,0,660,0,462,0,330,0,330,198,165,0,110,0,66,110,30],5765,[]⟩ else if state = 1 then ⟨false,19800,889525,[0,0,0,0,0,0,0,0,44550,0,31680,0,0,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,0,792],374725,[0,0,0,0,0,0,85800]⟩ else ⟨false,360,13685,[0,0,0,0,0,0,0,0,630,0,432,0,0,0,300,168,135,0,80,0,36,80],5765,[0,0,0,0,0,0,1320,0,0,0,0,0,660]⟩)
                else (if state = 0 then ⟨false,19800,850850,[0,0,0,0,0,0,0,0,44550,0,31680,0,23100,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,1650,792],336050,[]⟩ else if state = 1 then ⟨false,19800,850850,[0,0,0,0,0,0,0,0,44550,0,31680,0,0,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,0,792],336050,[0,0,0,0,0,0,85800]⟩ else ⟨false,19800,850850,[0,0,0,0,0,0,0,0,44550,0,31680,0,0,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,0,792],336050,[0,0,0,0,0,0,85800,0,0,0,0,0,42900]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,14256,611800,[0,0,0,0,0,0,0,0,30294,0,21384,0,15444,0,15444,9504,8019,0,5544,0,3564,5544,1944,0,594],255400,[]⟩ else if state = 1 then ⟨false,14256,611800,[0,0,0,0,0,0,0,0,30294,0,21384,0,0,0,15444,9504,8019,0,5544,0,3564,5544,1944],255400,[0,0,0,0,0,0,59400]⟩ else ⟨false,14256,611800,[0,0,0,0,0,0,0,0,30294,0,21384,0,0,0,15444,9504,8019,0,5544,0,3564,5544,1944],255400,[0,0,0,0,0,0,59400,0,0,0,0,0,29700]⟩)
                else (if state = 0 then ⟨false,14256,585200,[0,0,0,0,0,0,0,0,30294,0,21384,0,15444,0,15444,9504,8019,0,5544,0,3564,5544,1944,0,594],228800,[]⟩ else if state = 1 then ⟨false,171600,7607600,[0,0,0,0,0,0,0,0,407550,0,291720,0,0,0,214500,137280,117975,0,85800,0,60060,85800,39000,0,0,13728,6600],2974400,[0,0,0,0,0,0,772200]⟩ else ⟨false,14256,585200,[0,0,0,0,0,0,0,0,30294,0,21384,0,0,0,15444,9504,8019,0,5544,0,3564,5544,1944],228800,[0,0,0,0,0,0,59400,0,0,0,0,0,29700]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,19800,837200,[0,0,0,0,0,0,0,0,44550,0,31680,0,23100,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,1650,792],322400,[]⟩ else if state = 1 then ⟨false,19800,837200,[0,0,0,0,0,0,0,0,44550,0,31680,0,0,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,0,792],322400,[0,0,0,0,0,0,85800]⟩ else ⟨false,1584,64400,[0,0,0,0,0,0,0,0,3366,0,2376,0,0,0,1716,1056,891,0,616,0,396,616,216],24800,[0,0,0,0,0,0,6600,0,0,0,0,0,3300]⟩)
                else (if state = 0 then ⟨false,19800,800800,[0,0,0,0,0,0,0,0,44550,0,31680,0,23100,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,1650,792],286000,[]⟩ else if state = 1 then ⟨false,57200,2402400,[0,0,0,0,0,0,0,0,135850,0,97240,0,0,0,71500,45760,39325,0,28600,0,20020,28600,13000,0,0,4576,2200],858000,[0,0,0,0,0,0,257400]⟩ else ⟨false,19800,800800,[0,0,0,0,0,0,0,0,44550,0,31680,0,0,0,23100,14520,12375,0,8800,0,5940,8800,3600,0,0,792],286000,[0,0,0,0,0,0,85800,0,0,0,0,0,42900]⟩))))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,17280,676039,[0,0,0,0,0,0,0,0,28080,0,19008,0,12960,0,8640,6912,5400,0,2880,0,864,0,864],313159,[]⟩ else if state = 1 then ⟨false,17280,676039,[0,0,0,0,0,0,0,0,28080,0,19008,0,0,0,8640,6912,5400,0,2880,0,864,0,864],313159,[0,0,0,0,0,0,60480]⟩ else ⟨false,18144,676039,[0,0,0,0,0,0,0,0,27216,0,18144,0,0,0,7776,6048,4536,0,2016],313159,[0,0,0,0,0,0,60480,0,0,0,0,0,30240]⟩)
                else (if state = 0 then ⟨false,7560,323323,[0,0,0,0,0,0,0,0,15120,0,10584,0,7560,0,5400,4536,3780,0,2520,0,1512,1080,1512],141883,[]⟩ else if state = 1 then ⟨false,7560,323323,[0,0,0,0,0,0,0,0,15120,0,10584,0,0,0,5400,4536,3780,0,2520,0,1512,1080,1512],141883,[0,0,0,0,0,0,30240]⟩ else ⟨false,8640,323323,[0,0,0,0,0,0,0,0,14040,0,9504,0,0,0,4320,3456,2700,0,1440,0,432,0,432],141883,[0,0,0,0,0,0,30240,0,0,0,0,0,15120]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,840,35581,[0,0,0,0,0,0,0,0,1680,0,1176,0,840,0,600,504,420,0,280,0,168,120,168],15421,[]⟩ else if state = 1 then ⟨false,840,35581,[0,0,0,0,0,0,0,0,1680,0,1176,0,0,0,600,504,420,0,280,0,168,120,168],15421,[0,0,0,0,0,0,3360]⟩ else ⟨false,1008,35581,[0,0,0,0,0,0,0,0,1512,0,1008,0,0,0,432,336,252,0,112],15421,[0,0,0,0,0,0,3360,0,0,0,0,0,1680]⟩)
                else (if state = 0 then ⟨false,420,17017,[0,0,0,0,0,0,0,0,840,0,588,0,420,0,300,252,210,0,140,0,84,60,84],6937,[]⟩ else if state = 1 then ⟨false,420,17017,[0,0,0,0,0,0,0,0,840,0,588,0,0,0,300,252,210,0,140,0,84,60,84],6937,[0,0,0,0,0,0,1680]⟩ else ⟨false,420,17017,[0,0,0,0,0,0,0,0,840,0,588,0,0,0,300,252,210,0,140,0,84,60,84],6937,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,1890,79534,[0,0,0,0,0,0,0,0,3780,0,2646,0,1890,0,1350,1134,945,0,630,0,378,270,378],34174,[]⟩ else if state = 1 then ⟨false,1890,79534,[0,0,0,0,0,0,0,0,3780,0,2646,0,0,0,1350,1134,945,0,630,0,378,270,378],34174,[0,0,0,0,0,0,7560]⟩ else ⟨false,2268,79534,[0,0,0,0,0,0,0,0,3402,0,2268,0,0,0,972,756,567,0,252],34174,[0,0,0,0,0,0,7560,0,0,0,0,0,3780]⟩)
                else (if state = 0 then ⟨false,1890,76076,[0,0,0,0,0,0,0,0,3780,0,2646,0,1890,0,1350,1134,945,0,630,0,378,270,378],30716,[]⟩ else if state = 1 then ⟨false,9072,380380,[0,0,0,0,0,0,0,0,19278,0,13608,0,0,0,7128,6048,5103,0,3528,0,2268,1728,2268,0,0,0,378],153580,[0,0,0,0,0,0,37800]⟩ else ⟨false,2160,76076,[0,0,0,0,0,0,0,0,3510,0,2376,0,0,0,1080,864,675,0,360,0,108,0,108],30716,[0,0,0,0,0,0,7560,0,0,0,0,0,3780]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,210,8372,[0,0,0,0,0,0,0,0,420,0,294,0,210,0,150,126,105,0,70,0,42,30,42],3332,[]⟩ else if state = 1 then ⟨false,1008,41860,[0,0,0,0,0,0,0,0,2142,0,1512,0,0,0,792,672,567,0,392,0,252,192,252,0,0,0,42],16660,[0,0,0,0,0,0,4200]⟩ else ⟨false,210,8372,[0,0,0,0,0,0,0,0,420,0,294,0,0,0,150,126,105,0,70,0,42,30,42],3332,[0,0,0,0,0,0,840,0,0,0,0,0,420]⟩)
                else (if state = 0 then ⟨false,1008,40040,[0,0,0,0,0,0,0,0,2142,0,1512,0,1092,0,792,672,567,0,392,0,252,192,252,0,42,0,42],14840,[]⟩ else if state = 1 then ⟨false,1008,40040,[0,0,0,0,0,0,0,0,2142,0,1512,0,0,0,792,672,567,0,392,0,252,192,252,0,0,0,42],14840,[0,0,0,0,0,0,4200]⟩ else ⟨false,210,8008,[0,0,0,0,0,0,0,0,420,0,294,0,0,0,150,126,105,0,70,0,42,30,42],2968,[0,0,0,0,0,0,840,0,0,0,0,0,420]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,1260,52003,[0,0,0,0,0,0,0,0,2520,0,1764,0,1260,0,900,756,630,0,420,0,252,180,252],21763,[]⟩ else if state = 1 then ⟨false,6048,260015,[0,0,0,0,0,0,0,0,12852,0,9072,0,0,0,4752,4032,3402,0,2352,0,1512,1152,1512],108815,[0,0,0,0,0,0,25200]⟩ else ⟨false,1440,52003,[0,0,0,0,0,0,0,0,2340,0,1584,0,0,0,720,576,450,0,240,0,72,0,72],21763,[0,0,0,0,0,0,5040,0,0,0,0,0,2520]⟩)
                else (if state = 0 then ⟨false,630,24871,[0,0,0,0,0,0,0,0,1260,0,882,0,630,0,450,378,315,0,210,0,126,90,126],9751,[]⟩ else if state = 1 then ⟨false,37800,1616615,[0,0,0,0,0,0,0,0,85050,0,60480,0,0,0,32400,27720,23625,0,16800,0,11340,9000,11340,0,0,1512],633815,[0,0,0,0,0,0,163800]⟩ else ⟨false,720,24871,[0,0,0,0,0,0,0,0,1170,0,792,0,0,0,360,288,225,0,120,0,36,0,36],9751,[0,0,0,0,0,0,2520,0,0,0,0,0,1260]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,210,8211,[0,0,0,0,0,0,0,0,420,0,294,0,210,0,150,126,105,0,70,0,42,30,42],3171,[]⟩ else if state = 1 then ⟨false,12600,533715,[0,0,0,0,0,0,0,0,28350,0,20160,0,0,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,0,504],206115,[0,0,0,0,0,0,54600]⟩ else ⟨false,240,8211,[0,0,0,0,0,0,0,0,390,0,264,0,0,0,120,96,75,0,40,0,12,0,12],3171,[0,0,0,0,0,0,840,0,0,0,0,0,420]⟩)
                else (if state = 0 then ⟨false,12600,510510,[0,0,0,0,0,0,0,0,28350,0,20160,0,14700,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,1050,504],182910,[]⟩ else if state = 1 then ⟨false,12600,510510,[0,0,0,0,0,0,0,0,28350,0,20160,0,0,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,0,504],182910,[0,0,0,0,0,0,54600]⟩ else ⟨false,12600,510510,[0,0,0,0,0,0,0,0,28350,0,20160,0,0,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,0,504],182910,[0,0,0,0,0,0,54600,0,0,0,0,0,27300]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,630,24472,[0,0,0,0,0,0,0,0,1260,0,882,0,630,0,450,378,315,0,210,0,126,90,126],9352,[]⟩ else if state = 1 then ⟨false,37800,1590680,[0,0,0,0,0,0,0,0,85050,0,60480,0,0,0,32400,27720,23625,0,16800,0,11340,9000,11340,0,0,1512],607880,[0,0,0,0,0,0,163800]⟩ else ⟨false,3024,122360,[0,0,0,0,0,0,0,0,6426,0,4536,0,0,0,2376,2016,1701,0,1176,0,756,576,756],46760,[0,0,0,0,0,0,12600,0,0,0,0,0,6300]⟩)
                else (if state = 0 then ⟨false,3024,117040,[0,0,0,0,0,0,0,0,6426,0,4536,0,3276,0,2376,2016,1701,0,1176,0,756,576,756,0,126],41440,[]⟩ else if state = 1 then ⟨false,36400,1521520,[0,0,0,0,0,0,0,0,86450,0,61880,0,0,0,33800,29120,25025,0,18200,0,12740,10400,12740,0,0,2912,1400],538720,[0,0,0,0,0,0,163800]⟩ else ⟨false,3024,117040,[0,0,0,0,0,0,0,0,6426,0,4536,0,0,0,2376,2016,1701,0,1176,0,756,576,756],41440,[0,0,0,0,0,0,12600,0,0,0,0,0,6300]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,12600,502320,[0,0,0,0,0,0,0,0,28350,0,20160,0,14700,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,1050,504],174720,[]⟩ else if state = 1 then ⟨false,36400,1506960,[0,0,0,0,0,0,0,0,86450,0,61880,0,0,0,33800,29120,25025,0,18200,0,12740,10400,12740,0,0,2912,1400],524160,[0,0,0,0,0,0,163800]⟩ else ⟨false,12600,502320,[0,0,0,0,0,0,0,0,28350,0,20160,0,0,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,0,504],174720,[0,0,0,0,0,0,54600,0,0,0,0,0,27300]⟩)
                else (if state = 0 then ⟨false,12600,480480,[0,0,0,0,0,0,0,0,28350,0,20160,0,14700,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,1050,504],152880,[]⟩ else if state = 1 then ⟨false,35100,1441440,[0,0,0,0,0,0,0,0,87750,0,63180,0,0,0,35100,30420,26325,0,19500,0,14040,11700,14040,0,0,4212,2700,1300],458640,[0,0,0,0,0,0,163800]⟩ else ⟨false,12600,480480,[0,0,0,0,0,0,0,0,28350,0,20160,0,0,0,10800,9240,7875,0,5600,0,3780,3000,3780,0,0,504],152880,[0,0,0,0,0,0,54600,0,0,0,0,0,27300]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,90720,3380195,[0,0,0,0,0,0,0,0,158760,0,108864,0,75600,0,51840,42336,34020,0,20160,0,9072,4320],1384355,[]⟩ else if state = 1 then ⟨false,90720,3380195,[0,0,0,0,0,0,0,0,158760,0,108864,0,0,0,51840,42336,34020,0,20160,0,9072,4320],1384355,[0,0,0,0,0,0,332640]⟩ else ⟨false,90720,3380195,[0,0,0,0,0,0,0,0,158760,0,108864,0,0,0,51840,42336,34020,0,20160,0,9072,4320],1384355,[0,0,0,0,0,0,332640,0,0,0,0,0,166320]⟩)
                else (if state = 0 then ⟨false,41580,1616615,[0,0,0,0,0,0,0,0,83160,0,58212,0,41580,0,29700,24948,20790,0,13860,0,8316,5940,3780],618695,[]⟩ else if state = 1 then ⟨false,199584,8083075,[0,0,0,0,0,0,0,0,424116,0,299376,0,0,0,156816,133056,112266,0,77616,0,49896,38016,27216,0,0,0,8316],3093475,[0,0,0,0,0,0,831600]⟩ else ⟨false,45360,1616615,[0,0,0,0,0,0,0,0,79380,0,54432,0,0,0,25920,21168,17010,0,10080,0,4536,2160],618695,[0,0,0,0,0,0,166320,0,0,0,0,0,83160]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,4620,177905,[0,0,0,0,0,0,0,0,9240,0,6468,0,4620,0,3300,2772,2310,0,1540,0,924,660,420],67025,[]⟩ else if state = 1 then ⟨false,4620,177905,[0,0,0,0,0,0,0,0,9240,0,6468,0,0,0,3300,2772,2310,0,1540,0,924,660,420],67025,[0,0,0,0,0,0,18480]⟩ else ⟨false,5040,177905,[0,0,0,0,0,0,0,0,8820,0,6048,0,0,0,2880,2352,1890,0,1120,0,504,240],67025,[0,0,0,0,0,0,18480,0,0,0,0,0,9240]⟩)
                else (if state = 0 then ⟨false,11088,425425,[0,0,0,0,0,0,0,0,23562,0,16632,0,12012,0,8712,7392,6237,0,4312,0,2772,2112,1512,0,462,0,462],148225,[]⟩ else if state = 1 then ⟨false,30800,1276275,[0,0,0,0,0,0,0,0,73150,0,52360,0,0,0,28600,24640,21175,0,15400,0,10780,8800,7000,0,0,2464,3850],444675,[0,0,0,0,0,0,138600]⟩ else ⟨false,11088,425425,[0,0,0,0,0,0,0,0,23562,0,16632,0,0,0,8712,7392,6237,0,4312,0,2772,2112,1512,0,0,0,462],148225,[0,0,0,0,0,0,46200,0,0,0,0,0,23100]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,20790,795340,[0,0,0,0,0,0,0,0,41580,0,29106,0,20790,0,14850,12474,10395,0,6930,0,4158,2970,1890],296380,[]⟩ else if state = 1 then ⟨false,99792,3976700,[0,0,0,0,0,0,0,0,212058,0,149688,0,0,0,78408,66528,56133,0,38808,0,24948,19008,13608,0,0,0,4158],1481900,[0,0,0,0,0,0,415800]⟩ else ⟨false,20790,795340,[0,0,0,0,0,0,0,0,41580,0,29106,0,0,0,14850,12474,10395,0,6930,0,4158,2970,1890],296380,[0,0,0,0,0,0,83160,0,0,0,0,0,41580]⟩)
                else (if state = 0 then ⟨false,20790,760760,[0,0,0,0,0,0,0,0,41580,0,29106,0,20790,0,14850,12474,10395,0,6930,0,4158,2970,1890],261800,[]⟩ else if state = 1 then ⟨false,92400,3803800,[0,0,0,0,0,0,0,0,219450,0,157080,0,0,0,85800,73920,63525,0,46200,0,32340,26400,21000,0,0,7392,11550],1309000,[0,0,0,0,0,0,415800]⟩ else ⟨false,20790,760760,[0,0,0,0,0,0,0,0,41580,0,29106,0,0,0,14850,12474,10395,0,6930,0,4158,2970,1890],261800,[0,0,0,0,0,0,83160,0,0,0,0,0,41580]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2310,83720,[0,0,0,0,0,0,0,0,4620,0,3234,0,2310,0,1650,1386,1155,0,770,0,462,330,210],28280,[]⟩ else if state = 1 then ⟨false,30800,1255800,[0,0,0,0,0,0,0,0,73150,0,52360,0,0,0,28600,24640,21175,0,15400,0,10780,8800,7000,0,0,2464,3850],424200,[0,0,0,0,0,0,138600]⟩ else ⟨false,2310,83720,[0,0,0,0,0,0,0,0,4620,0,3234,0,0,0,1650,1386,1155,0,770,0,462,330,210],28280,[0,0,0,0,0,0,9240,0,0,0,0,0,4620]⟩)
                else (if state = 0 then ⟨false,11088,400400,[0,0,0,0,0,0,0,0,23562,0,16632,0,12012,0,8712,7392,6237,0,4312,0,2772,2112,1512,0,462,0,462],123200,[]⟩ else if state = 1 then ⟨false,30800,1201200,[0,0,0,0,0,0,0,0,73150,0,52360,0,0,0,28600,24640,21175,0,15400,0,10780,8800,7000,0,0,2464,3850],369600,[0,0,0,0,0,0,138600]⟩ else ⟨false,30800,1201200,[0,0,0,0,0,0,0,0,73150,0,52360,0,0,0,28600,24640,21175,0,15400,0,10780,8800,7000,0,0,2464,3850],369600,[0,0,0,0,0,0,138600,0,0,0,0,0,69300]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,33264,1300075,[0,0,0,0,0,0,0,0,70686,0,49896,0,36036,0,26136,22176,18711,0,12936,0,8316,6336,4536,0,1386],468475,[]⟩ else if state = 1 then ⟨false,33264,1300075,[0,0,0,0,0,0,0,0,70686,0,49896,0,0,0,26136,22176,18711,0,12936,0,8316,6336,4536],468475,[0,0,0,0,0,0,138600]⟩ else ⟨false,7560,260015,[0,0,0,0,0,0,0,0,13230,0,9072,0,0,0,4320,3528,2835,0,1680,0,756,360],93695,[0,0,0,0,0,0,27720,0,0,0,0,0,13860]⟩)
                else (if state = 0 then ⟨false,415800,16166150,[0,0,0,0,0,0,0,0,935550,0,665280,0,485100,0,356400,304920,259875,0,184800,0,124740,99000,75600,0,34650,16632],5355350,[]⟩ else if state = 1 then ⟨false,415800,16166150,[0,0,0,0,0,0,0,0,935550,0,665280,0,0,0,356400,304920,259875,0,184800,0,124740,99000,75600,0,0,16632],5355350,[0,0,0,0,0,0,1801800]⟩ else ⟨false,415800,16166150,[0,0,0,0,0,0,0,0,935550,0,665280,0,0,0,356400,304920,259875,0,184800,0,124740,99000,75600,0,0,16632],5355350,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,11088,410550,[0,0,0,0,0,0,0,0,23562,0,16632,0,12012,0,8712,7392,6237,0,4312,0,2772,2112,1512,0,462],133350,[]⟩ else if state = 1 then ⟨false,138600,5337150,[0,0,0,0,0,0,0,0,311850,0,221760,0,0,0,118800,101640,86625,0,61600,0,41580,33000,25200,0,0,5544],1733550,[0,0,0,0,0,0,600600]⟩ else ⟨false,138600,5337150,[0,0,0,0,0,0,0,0,311850,0,221760,0,0,0,118800,101640,86625,0,61600,0,41580,33000,25200,0,0,5544],1733550,[0,0,0,0,0,0,600600,0,0,0,0,0,300300]⟩)
                else (if state = 0 then ⟨false,400400,15315300,[0,0,0,0,0,0,0,0,950950,0,680680,0,500500,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,50050,32032,15400],4504500,[]⟩ else if state = 1 then ⟨false,400400,15315300,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,0,32032,15400],4504500,[0,0,0,0,0,0,1801800]⟩ else ⟨false,400400,15315300,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,0,32032,15400],4504500,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,415800,15906800,[0,0,0,0,0,0,0,0,935550,0,665280,0,485100,0,356400,304920,259875,0,184800,0,124740,99000,75600,0,34650,16632],5096000,[]⟩ else if state = 1 then ⟨false,400400,15906800,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,0,32032,15400],5096000,[0,0,0,0,0,0,1801800]⟩ else ⟨false,415800,15906800,[0,0,0,0,0,0,0,0,935550,0,665280,0,0,0,356400,304920,259875,0,184800,0,124740,99000,75600,0,0,16632],5096000,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩)
                else (if state = 0 then ⟨false,400400,15215200,[0,0,0,0,0,0,0,0,950950,0,680680,0,500500,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,50050,32032,15400],4404400,[]⟩ else if state = 1 then ⟨false,400400,15215200,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,0,32032,15400],4404400,[0,0,0,0,0,0,1801800]⟩ else ⟨false,400400,15215200,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,0,32032,15400],4404400,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,138600,5023200,[0,0,0,0,0,0,0,0,311850,0,221760,0,161700,0,118800,101640,86625,0,61600,0,41580,33000,25200,0,11550,5544],1419600,[]⟩ else if state = 1 then ⟨false,386100,15069600,[0,0,0,0,0,0,0,0,965250,0,694980,0,0,0,386100,334620,289575,0,214500,0,154440,128700,105300,0,0,46332,29700,14300],4258800,[0,0,0,0,0,0,1801800]⟩ else ⟨false,138600,5023200,[0,0,0,0,0,0,0,0,311850,0,221760,0,0,0,118800,101640,86625,0,61600,0,41580,33000,25200,0,0,5544],1419600,[0,0,0,0,0,0,600600,0,0,0,0,0,300300]⟩)
                else (if state = 0 then ⟨false,400400,14414400,[0,0,0,0,0,0,0,0,950950,0,680680,0,500500,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,50050,32032,15400],3603600,[]⟩ else if state = 1 then ⟨false,386100,14414400,[0,0,0,0,0,0,0,0,965250,0,694980,0,0,0,386100,334620,289575,0,214500,0,154440,128700,105300,0,0,46332,29700,14300],3603600,[0,0,0,0,0,0,1801800]⟩ else ⟨false,400400,14414400,[0,0,0,0,0,0,0,0,950950,0,680680,0,0,0,371800,320320,275275,0,200200,0,140140,114400,91000,0,0,32032,15400],3603600,[0,0,0,0,0,0,1801800,0,0,0,0,0,900900]⟩))))))))

  let integerCase_4_3 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,1309,85085,[0,0,0,0,0,0,0,0,1571,1251,995,0,0,0,611,0,131],62045,[]⟩ else if state = 1 then ⟨false,1309,85085,[0,0,0,0,0,0,0,0,1571,1251,995,0,0,0,611,0,131],62045,[0,0,0,0,0,0,3840]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,77,5005,[0,0,0,0,0,0,0,0,103,83,67,0,0,0,43,0,13,0,3],3565,[]⟩ else if state = 1 then ⟨false,77,5005,[0,0,0,0,0,0,0,0,103,83,67,0,0,0,43,0,13],3565,[0,0,0,0,0,0,240]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,74613,4849845,[0,0,0,0,0,0,0,0,103227,83467,67659,0,0,0,43947,0,14307,0,4427,267],3427125,[]⟩ else if state = 1 then ⟨false,74613,4849845,[0,0,0,0,0,0,0,0,103227,83467,67659,0,0,0,43947,0,14307,0,0,267],3427125,[0,0,0,0,0,0,237120]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,8778,570570,[0,0,0,0,0,0,0,0,13452,10982,9006,0,0,0,6042,0,2337,0,1102,582,0,0,114,0,0,114],392730,[]⟩ else if state = 1 then ⟨false,8778,570570,[0,0,0,0,0,0,0,0,13452,10982,9006,0,0,0,6042,0,2337,0,0,582,0,0,114,0,0,114],392730,[0,0,0,0,0,0,29640]⟩ else ⟨false,1,1,[],0,[]⟩)))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,11305,734825,[0,0,0,0,0,0,0,0,16055,13015,10583,0,0,0,6935,0,2375,0,855,215],515945,[]⟩ else if state = 1 then ⟨false,11305,734825,[0,0,0,0,0,0,0,0,16055,13015,10583,0,0,0,6935,0,2375,0,0,215],515945,[0,0,0,0,0,0,36480]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,665,43225,[0,0,0,0,0,0,0,0,1045,855,703,0,0,0,475,0,190,0,95,55,0,0,0,0,0,19],29545,[]⟩ else if state = 1 then ⟨false,665,43225,[0,0,0,0,0,0,0,0,1045,855,703,0,0,0,475,0,190,0,0,55,0,0,0,0,0,19],29545,[0,0,0,0,0,0,2280]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,33915,2204475,[0,0,0,0,0,0,0,0,55005,45125,37221,0,0,0,25365,0,10545,0,5605,3525,0,0,0,0,0,1653],1493115,[]⟩ else if state = 1 then ⟨false,33915,2204475,[0,0,0,0,0,0,0,0,55005,45125,37221,0,0,0,25365,0,10545,0,0,3525,0,0,0,0,0,1653],1493115,[0,0,0,0,0,0,118560]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,87780,5705700,[0,0,0,0,0,0,0,0,156750,129580,107844,0,0,0,75240,0,34485,0,20900,15180,0,0,1140,0,0,10032],3749460,[]⟩ else if state = 1 then ⟨false,87780,5705700,[0,0,0,0,0,0,0,0,156750,129580,107844,0,0,0,75240,0,34485,0,0,15180,0,0,1140,0,0,10032],3749460,[0,0,0,0,0,0,326040]⟩ else ⟨false,1,1,[],0,[]⟩))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,74613,4849845,[0,0,0,0,0,0,0,0,116907,95627,78603,0,0,0,34827,0,21147,0,10507,6027,0,0,1995,0,0,1995],3317685,[]⟩ else if state = 1 then ⟨false,74613,4849845,[0,0,0,0,0,0,0,0,116907,95627,78603,0,0,0,34827,0,21147,0,0,6027,0,0,1995,0,0,1995],3317685,[0,0,0,0,0,0,255360]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,4389,285285,[0,0,0,0,0,0,0,0,7581,6251,5187,0,0,0,2451,0,1596,0,931,651,0,171,399,0,0,399],189525,[]⟩ else if state = 1 then ⟨false,4389,285285,[0,0,0,0,0,0,0,0,7581,6251,5187,0,0,0,2451,0,1596,0,0,651,0,171,399,0,0,399],189525,[0,0,0,0,0,0,15960]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,18240,1119195,[0,0,0,0,0,0,0,0,29640,24320,20064,0,0,0,9120,0,5700,0,3040,1920,0,0,912,0,0,912],736155,[]⟩ else if state = 1 then ⟨false,223839,14549535,[0,0,0,0,0,0,0,0,398601,329441,274113,0,0,0,131841,0,87381,0,0,38241,0,13281,25137,0,0,25137],9570015,[0,0,0,0,0,0,829920]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,1211364,78738660,[0,0,0,0,0,0,0,0,2367666,1969996,1651860,0,0,0,833796,0,578151,0,379316,295596,0,152076,220248,33516,0,220248],50106420,[]⟩ else if state = 1 then ⟨false,1211364,78738660,[0,0,0,0,0,0,0,0,2367666,1969996,1651860,0,0,0,833796,0,578151,0,0,295596,0,152076,220248,33516,0,220248],50106420,[0,0,0,0,0,0,4772040]⟩ else ⟨false,1,1,[],0,[]⟩)))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,373065,24249225,[0,0,0,0,0,0,0,0,680295,563255,469623,0,0,0,228855,0,153615,0,95095,70455,0,28215,9975,0,0,48279],15822345,[]⟩ else if state = 1 then ⟨false,383040,24249225,[0,0,0,0,0,0,0,0,670320,553280,459648,0,0,0,218880,0,143640,0,0,60480,0,18240,0,0,0,38304],15822345,[0,0,0,0,0,0,1404480]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,1053360,65615550,[0,0,0,0,0,0,0,0,1975050,1638560,1369368,0,0,0,677160,0,460845,0,292600,221760,0,100320,47880,0,0,158004],41388270,[]⟩ else if state = 1 then ⟨false,1053360,65615550,[0,0,0,0,0,0,0,0,1975050,1638560,1369368,0,0,0,677160,0,460845,0,0,221760,0,100320,47880,0,0,158004],41388270,[0,0,0,0,0,0,4037880]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,25741485,1673196525,[0,0,0,0,0,0,0,0,52997175,44248435,37249443,0,0,0,19252035,0,13627845,0,9253475,7411635,0,4254195,2890755,1645875,504735,5753979,0,0,0,0,504735],1043287245,[]⟩ else if state = 1 then ⟨false,25741485,1673196525,[0,0,0,0,0,0,0,0,52997175,44248435,37249443,0,0,0,19252035,0,13627845,0,0,7411635,0,4254195,2890755,1645875,0,5753979,0,0,0,0,504735],1043287245,[0,0,0,0,0,0,104984880]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,12113640,787386600,[0,0,0,0,0,0,0,0,27255690,22881320,19381824,0,0,0,10383120,0,7571025,0,5383840,4462920,0,2884200,2202480,1580040,1009470,3634092,0,0,0,0,1009470],472431960,[]⟩ else if state = 1 then ⟨false,12113640,787386600,[0,0,0,0,0,0,0,0,27255690,22881320,19381824,0,0,0,10383120,0,7571025,0,0,4462920,0,2884200,2202480,1580040,0,3634092,0,0,0,0,1009470],472431960,[0,0,0,0,0,0,52492440]⟩ else ⟨false,1,1,[],0,[]⟩)))))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,5472,323323,[0,0,0,0,0,0,0,0,8208,6688,5472,0,0,0,3648,1824,1368,0,608,288],213883,[]⟩ else if state = 1 then ⟨false,5472,323323,[0,0,0,0,0,0,0,0,8208,6688,5472,0,0,0,3648,1824,1368,0,0,288],213883,[0,0,0,0,0,0,18240]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,684,38038,[0,0,0,0,0,0,0,0,1026,836,684,0,0,0,456,228,171,0,76,36],24358,[]⟩ else if state = 1 then ⟨false,684,38038,[0,0,0,0,0,0,0,0,1026,836,684,0,0,0,456,228,171,0,0,36],24358,[0,0,0,0,0,0,2280]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,1368,74613,[0,0,0,0,0,0,0,0,2052,1672,1368,0,0,0,912,456,342,0,152,72],47253,[]⟩ else if state = 1 then ⟨false,1368,74613,[0,0,0,0,0,0,0,0,2052,1672,1368,0,0,0,912,456,342,0,0,72],47253,[0,0,0,0,0,0,4560]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,62928,4037880,[0,0,0,0,0,0,0,0,133722,111872,94392,0,0,0,68172,41952,35397,0,24472,19872,15732,0,15732,5472,2622],2464680,[]⟩ else if state = 1 then ⟨false,62928,4037880,[0,0,0,0,0,0,0,0,133722,111872,94392,0,0,0,68172,41952,35397,0,0,19872,15732,0,15732,5472],2464680,[0,0,0,0,0,0,262200]⟩ else ⟨false,1,1,[],0,[]⟩)))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,601920,37182145,[0,0,0,0,0,0,0,0,1128600,936320,782496,0,0,0,551760,321024,263340,0,167200,126720,90288,0,27360],23337985,[]⟩ else if state = 1 then ⟨false,601920,37182145,[0,0,0,0,0,0,0,0,1128600,936320,782496,0,0,0,551760,321024,263340,0,0,126720,90288,0,27360],23337985,[0,0,0,0,0,0,2307360]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,150480,8748740,[0,0,0,0,0,0,0,0,282150,234080,195624,0,0,0,137940,80256,65835,0,41800,31680,22572,0,6840],5287700,[]⟩ else if state = 1 then ⟨false,144210,8748740,[0,0,0,0,0,0,0,0,288420,240350,201894,0,0,0,144210,86526,72105,0,0,37950,28842,0,13110,6270],5287700,[0,0,0,0,0,0,576840]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,150480,8580495,[0,0,0,0,0,0,0,0,282150,234080,195624,0,0,0,137940,80256,65835,0,41800,31680,22572,0,6840],5119455,[]⟩ else if state = 1 then ⟨false,150480,8580495,[0,0,0,0,0,0,0,0,282150,234080,195624,0,0,0,137940,80256,65835,0,0,31680,22572,0,6840],5119455,[0,0,0,0,0,0,576840]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,692208,40378800,[0,0,0,0,0,0,0,0,1470942,1230592,1038312,0,0,0,749892,461472,389367,0,269192,218592,173052,0,94392,60192,28842],23073600,[]⟩ else if state = 1 then ⟨false,692208,40378800,[0,0,0,0,0,0,0,0,1470942,1230592,1038312,0,0,0,749892,461472,389367,0,0,218592,173052,0,94392,60192],23073600,[0,0,0,0,0,0,2884200]⟩ else ⟨false,1,1,[],0,[]⟩))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,19152,969969,[0,0,0,0,0,0,0,0,28728,23408,19152,0,0,0,8208,6384,4788,0,2128,1008],586929,[]⟩ else if state = 1 then ⟨false,19152,969969,[0,0,0,0,0,0,0,0,28728,23408,19152,0,0,0,8208,6384,4788,0,0,1008],586929,[0,0,0,0,0,0,63840]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,4560,228228,[0,0,0,0,0,0,0,0,7410,6080,5016,0,0,0,2280,1824,1425,0,760,480,228,0,228],132468,[]⟩ else if state = 1 then ⟨false,95760,5249244,[0,0,0,0,0,0,0,0,179550,148960,124488,0,0,0,61560,51072,41895,0,0,20160,14364,9120,14364],3046764,[0,0,0,0,0,0,367080]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,95760,5148297,[0,0,0,0,0,0,0,0,179550,148960,124488,0,0,0,61560,51072,41895,0,26600,20160,14364,9120,14364],2945817,[]⟩ else if state = 1 then ⟨false,95760,5148297,[0,0,0,0,0,0,0,0,179550,148960,124488,0,0,0,61560,51072,41895,0,0,20160,14364,9120,14364],2945817,[0,0,0,0,0,0,367080]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,95760,4845456,[0,0,0,0,0,0,0,0,179550,148960,124488,0,0,0,61560,51072,41895,0,26600,20160,14364,9120,14364],2642976,[]⟩ else if state = 1 then ⟨false,95760,4845456,[0,0,0,0,0,0,0,0,179550,148960,124488,0,0,0,61560,51072,41895,0,0,20160,14364,9120,14364],2642976,[0,0,0,0,0,0,367080]⟩ else ⟨false,1,1,[],0,[]⟩)))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if state = 0 then ⟨false,2106720,111546435,[0,0,0,0,0,0,0,0,3950100,3277120,2738736,0,0,0,1354320,1123584,921690,0,585200,443520,316008,200640,95760],63091875,[]⟩ else if state = 1 then ⟨false,2106720,111546435,[0,0,0,0,0,0,0,0,3950100,3277120,2738736,0,0,0,1354320,1123584,921690,0,0,443520,316008,200640,95760],63091875,[0,0,0,0,0,0,8075760]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,1053360,52492440,[0,0,0,0,0,0,0,0,1975050,1638560,1369368,0,0,0,677160,561792,460845,0,292600,221760,158004,100320,47880],28265160,[]⟩ else if state = 1 then ⟨false,1009470,52492440,[0,0,0,0,0,0,0,0,2018940,1682450,1413258,0,0,0,721050,605682,504735,0,0,265650,201894,144210,91770,43890],28265160,[0,0,0,0,0,0,4037880]⟩ else ⟨false,1,1,[],0,[]⟩))
          else (if 17 ∈ P then
              (if state = 0 then ⟨false,1053360,51482970,[0,0,0,0,0,0,0,0,1975050,1638560,1369368,0,0,0,677160,561792,460845,0,292600,221760,158004,100320,47880],27255690,[]⟩ else if state = 1 then ⟨false,1053360,51482970,[0,0,0,0,0,0,0,0,1975050,1638560,1369368,0,0,0,677160,561792,460845,0,0,221760,158004,100320,47880],27255690,[0,0,0,0,0,0,4037880]⟩ else ⟨false,1,1,[],0,[]⟩)
            else (if state = 0 then ⟨false,60568200,3149546400,[0,0,0,0,0,0,0,0,136278450,114406600,96909120,0,0,0,51915600,44416680,37855125,0,26919200,22314600,18170460,14421000,11012400,7900200,5047350,2422728],1574773200,[]⟩ else if state = 1 then ⟨false,4845456,242272800,[0,0,0,0,0,0,0,0,10296594,8614144,7268184,0,0,0,3807144,3230304,2725569,0,0,1530144,1211364,922944,660744,421344],121136400,[0,0,0,0,0,0,20189400]⟩ else ⟨false,1,1,[],0,[]⟩))))))

  let integerCase_4_9 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,34560,0,20736,0,17280,0,11520,6912],1063655,[]⟩ else if state = 1 then ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,34560,0,20736,0,0,0,11520,6912],1063655,[0,0,0,0,0,0,103680]⟩ else ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,34560,0,20736,0,0,0,11520,6912],1063655,[0,0,0,0,0,0,103680,0,0,0,0,0,51840]⟩)
              else (if state = 0 then ⟨false,1920,85085,[0,0,0,0,0,0,0,0,1920,0,1152,0,960,0,640,384],54365,[]⟩ else if state = 1 then ⟨false,1920,85085,[0,0,0,0,0,0,0,0,1920,0,1152,0,0,0,640,384],54365,[0,0,0,0,0,0,5760]⟩ else ⟨false,1920,85085,[0,0,0,0,0,0,0,0,1920,0,1152,0,0,0,640,384],54365,[0,0,0,0,0,0,5760,0,0,0,0,0,2880]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,2160,95095,[0,0,0,0,0,0,0,0,2160,0,1296,0,1080,0,720,432],60535,[]⟩ else if state = 1 then ⟨false,1728,95095,[0,0,0,0,0,0,0,0,2592,0,1728,0,0,0,1152,864,432,0,432,0,0,432],60535,[0,0,0,0,0,0,6480]⟩ else ⟨false,2160,95095,[0,0,0,0,0,0,0,0,2160,0,1296,0,0,0,720,432],60535,[0,0,0,0,0,0,6480,0,0,0,0,0,3240]⟩)
              else (if state = 0 then ⟨false,90,5005,[0,0,0,0,0,0,0,0,150,0,102,0,90,0,70,54,30,0,30,0,0,30,6],3085,[]⟩ else if state = 1 then ⟨false,1920,115115,[0,0,0,0,0,0,0,0,3600,0,2496,0,0,0,1760,1392,840,0,840,0,0,840,288],70955,[0,0,0,0,0,0,8280]⟩ else ⟨false,120,5005,[0,0,0,0,0,0,0,0,120,0,72,0,0,0,40,24],3085,[0,0,0,0,0,0,360,0,0,0,0,0,180]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,2880,124355,[0,0,0,0,0,0,0,0,2880,0,1728,0,1440,0,960,576],78275,[]⟩ else if state = 1 then ⟨false,2880,124355,[0,0,0,0,0,0,0,0,2880,0,1728,0,0,0,960,576],78275,[0,0,0,0,0,0,8640]⟩ else ⟨false,2880,124355,[0,0,0,0,0,0,0,0,2880,0,1728,0,0,0,960,576],78275,[0,0,0,0,0,0,8640,0,0,0,0,0,4320]⟩)
              else (if state = 0 then ⟨false,384,19635,[0,0,0,0,0,0,0,0,576,0,384,0,336,0,256,192,96,0,96,0,0,96],11955,[]⟩ else if state = 1 then ⟨false,384,19635,[0,0,0,0,0,0,0,0,576,0,384,0,0,0,256,192,96,0,96,0,0,96],11955,[0,0,0,0,0,0,1440]⟩ else ⟨false,480,19635,[0,0,0,0,0,0,0,0,480,0,288,0,0,0,160,96],11955,[0,0,0,0,0,0,1440,0,0,0,0,0,720]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,144,7315,[0,0,0,0,0,0,0,0,216,0,144,0,126,0,96,72,36,0,36,0,0,36],4435,[]⟩ else if state = 1 then ⟨false,2880,168245,[0,0,0,0,0,0,0,0,5400,0,3744,0,0,0,2640,2088,1260,0,1260,0,0,1260,432],102005,[0,0,0,0,0,0,12420]⟩ else ⟨false,144,7315,[0,0,0,0,0,0,0,0,216,0,144,0,0,0,96,72,36,0,36,0,0,36],4435,[0,0,0,0,0,0,540,0,0,0,0,0,270]⟩)
              else (if state = 0 then ⟨false,960,53130,[0,0,0,0,0,0,0,0,1800,0,1248,0,1110,0,880,696,420,0,420,0,0,420,144,0,75],31050,[]⟩ else if state = 1 then ⟨false,460,26565,[0,0,0,0,0,0,0,0,920,0,644,0,0,0,460,368,230,0,230,0,0,230,92,20],15525,[0,0,0,0,0,0,2070]⟩ else ⟨false,24,1155,[0,0,0,0,0,0,0,0,36,0,24,0,0,0,16,12,6,0,6,0,0,6],675,[0,0,0,0,0,0,90,0,0,0,0,0,45]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,17280,734825,[0,0,0,0,0,0,0,0,17280,0,10368,0,8640,0,5760,3456],458345,[]⟩ else if state = 1 then ⟨false,17280,734825,[0,0,0,0,0,0,0,0,17280,0,10368,0,0,0,5760,3456],458345,[0,0,0,0,0,0,51840]⟩ else ⟨false,17280,734825,[0,0,0,0,0,0,0,0,17280,0,10368,0,0,0,5760,3456],458345,[0,0,0,0,0,0,51840,0,0,0,0,0,25920]⟩)
              else (if state = 0 then ⟨false,720,38675,[0,0,0,0,0,0,0,0,1200,0,816,0,720,0,560,432,240,0,240,0,0,240],23315,[]⟩ else if state = 1 then ⟨false,168960,9784775,[0,0,0,0,0,0,0,0,316800,0,219648,0,0,0,154880,122496,73920,0,73920,0,0,73920,7680],5898695,[0,0,0,0,0,0,728640]⟩ else ⟨false,7680,425425,[0,0,0,0,0,0,0,0,13440,0,9216,0,0,0,6400,4992,2880,0,2880,0,0,2880],256465,[0,0,0,0,0,0,31680,0,0,0,0,0,15840]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,810,43225,[0,0,0,0,0,0,0,0,1350,0,918,0,810,0,630,486,270,0,270,0,0,270],25945,[]⟩ else if state = 1 then ⟨false,190080,10935925,[0,0,0,0,0,0,0,0,356400,0,247104,0,0,0,174240,137808,83160,0,83160,0,0,83160,8640],6564085,[0,0,0,0,0,0,819720]⟩ else ⟨false,1080,43225,[0,0,0,0,0,0,0,0,1080,0,648,0,0,0,360,216],25945,[0,0,0,0,0,0,3240,0,0,0,0,0,1620]⟩)
              else (if state = 0 then ⟨false,10560,575575,[0,0,0,0,0,0,0,0,19800,0,13728,0,12210,0,9680,7656,4620,0,4620,0,0,4620,480,0,825],332695,[]⟩ else if state = 1 then ⟨false,10120,575575,[0,0,0,0,0,0,0,0,20240,0,14168,0,0,0,10120,8096,5060,0,5060,0,0,5060,920,440],332695,[0,0,0,0,0,0,45540]⟩ else ⟨false,10560,575575,[0,0,0,0,0,0,0,0,19800,0,13728,0,0,0,9680,7656,4620,0,4620,0,0,4620,480],332695,[0,0,0,0,0,0,45540,0,0,0,0,0,22770]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,11520,621775,[0,0,0,0,0,0,0,0,20160,0,13824,0,12240,0,9600,7488,4320,0,4320,0,0,4320,0,0,360],368335,[]⟩ else if state = 1 then ⟨false,11520,621775,[0,0,0,0,0,0,0,0,20160,0,13824,0,0,0,9600,7488,4320,0,4320,0,0,4320],368335,[0,0,0,0,0,0,47520]⟩ else ⟨false,1440,56525,[0,0,0,0,0,0,0,0,1440,0,864,0,0,0,480,288],33485,[0,0,0,0,0,0,4320,0,0,0,0,0,2160]⟩)
              else (if state = 0 then ⟨false,1920,98175,[0,0,0,0,0,0,0,0,3360,0,2304,0,2040,0,1600,1248,720,0,720,0,0,720,0,0,60],55935,[]⟩ else if state = 1 then ⟨false,40480,2258025,[0,0,0,0,0,0,0,0,80960,0,56672,0,0,0,40480,32384,20240,0,20240,0,0,20240,3680,1760],1286505,[0,0,0,0,0,0,182160]⟩ else ⟨false,1920,98175,[0,0,0,0,0,0,0,0,3360,0,2304,0,0,0,1600,1248,720,0,720,0,0,720],55935,[0,0,0,0,0,0,7920,0,0,0,0,0,3960]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,1440,73150,[0,0,0,0,0,0,0,0,2520,0,1728,0,1530,0,1200,936,540,0,540,0,0,540,0,0,45],41470,[]⟩ else if state = 1 then ⟨false,15840,841225,[0,0,0,0,0,0,0,0,29700,0,20592,0,0,0,14520,11484,6930,0,6930,0,0,6930,720],476905,[0,0,0,0,0,0,68310]⟩ else ⟨false,720,36575,[0,0,0,0,0,0,0,0,1260,0,864,0,0,0,600,468,270,0,270,0,0,270],20735,[0,0,0,0,0,0,2970,0,0,0,0,0,1485]⟩)
              else (if state = 0 then ⟨false,10120,531300,[0,0,0,0,0,0,0,0,20240,0,14168,0,12650,0,10120,8096,5060,0,5060,0,0,5060,920,440,1265],288420,[]⟩ else if state = 1 then ⟨false,2530,132825,[0,0,0,0,0,0,0,0,5060,0,3542,0,0,0,2530,2024,1265,0,1265,0,0,1265,230,110],72105,[0,0,0,0,0,0,11385]⟩ else ⟨false,5060,265650,[0,0,0,0,0,0,0,0,10120,0,7084,0,0,0,5060,4048,2530,0,2530,0,0,2530,460,220],144210,[0,0,0,0,0,0,22770,0,0,0,0,0,11385]⟩)))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,46080,0,29952,0,25920,0,11520,13824,5760,0,5760],971495,[]⟩ else if state = 1 then ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,46080,0,29952,0,0,0,11520,13824,5760,0,5760],971495,[0,0,0,0,0,0,120960]⟩ else ⟨false,34560,1616615,[0,0,0,0,0,0,0,0,46080,0,29952,0,0,0,11520,13824,5760,0,5760],971495,[0,0,0,0,0,0,120960,0,0,0,0,0,60480]⟩)
              else (if state = 0 then ⟨false,1792,85085,[0,0,0,0,0,0,0,0,2688,0,1792,0,1568,0,768,896,448,0,448,0,0,128],49245,[]⟩ else if state = 1 then ⟨false,35840,1956955,[0,0,0,0,0,0,0,0,67200,0,46592,0,0,0,23040,25984,15680,0,15680,0,0,8320,5376],1132635,[0,0,0,0,0,0,154560]⟩ else ⟨false,1792,85085,[0,0,0,0,0,0,0,0,2688,0,1792,0,0,0,768,896,448,0,448,0,0,128],49245,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,2016,95095,[0,0,0,0,0,0,0,0,3024,0,2016,0,1764,0,864,1008,504,0,504,0,0,144],54775,[]⟩ else if state = 1 then ⟨false,2016,95095,[0,0,0,0,0,0,0,0,3024,0,2016,0,0,0,864,1008,504,0,504,0,0,144],54775,[0,0,0,0,0,0,7560]⟩ else ⟨false,2016,95095,[0,0,0,0,0,0,0,0,3024,0,2016,0,0,0,864,1008,504,0,504,0,0,144],54775,[0,0,0,0,0,0,7560,0,0,0,0,0,3780]⟩)
              else (if state = 0 then ⟨false,105,5005,[0,0,0,0,0,0,0,0,175,0,119,0,105,0,55,63,35,0,35,0,0,15,7],2765,[]⟩ else if state = 1 then ⟨false,2240,115115,[0,0,0,0,0,0,0,0,4200,0,2912,0,0,0,1440,1624,980,0,980,0,0,520,336],63595,[0,0,0,0,0,0,9660]⟩ else ⟨false,2240,115115,[0,0,0,0,0,0,0,0,4200,0,2912,0,0,0,1440,1624,980,0,980,0,0,520,336],63595,[0,0,0,0,0,0,9660,0,0,0,0,0,4830]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,2520,124355,[0,0,0,0,0,0,0,0,4200,0,2856,0,2520,0,1320,1512,840,0,840,0,0,360,168],70595,[]⟩ else if state = 1 then ⟨false,53760,2860165,[0,0,0,0,0,0,0,0,100800,0,69888,0,0,0,34560,38976,23520,0,23520,0,0,12480,8064],1623685,[0,0,0,0,0,0,231840]⟩ else ⟨false,2880,124355,[0,0,0,0,0,0,0,0,3840,0,2496,0,0,0,960,1152,480,0,480],70595,[0,0,0,0,0,0,10080,0,0,0,0,0,5040]⟩)
              else (if state = 0 then ⟨false,420,19635,[0,0,0,0,0,0,0,0,700,0,476,0,420,0,220,252,140,0,140,0,0,60,28],10675,[]⟩ else if state = 1 then ⟨false,8960,451605,[0,0,0,0,0,0,0,0,16800,0,11648,0,0,0,5760,6496,3920,0,3920,0,0,2080,1344],245525,[0,0,0,0,0,0,38640]⟩ else ⟨false,448,19635,[0,0,0,0,0,0,0,0,672,0,448,0,0,0,192,224,112,0,112,0,0,32],10675,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,315,14630,[0,0,0,0,0,0,0,0,525,0,357,0,315,0,165,189,105,0,105,0,0,45,21],7910,[]⟩ else if state = 1 then ⟨false,3220,168245,[0,0,0,0,0,0,0,0,6440,0,4508,0,0,0,2300,2576,1610,0,1610,0,0,920,644,140],90965,[0,0,0,0,0,0,14490]⟩ else ⟨false,3360,168245,[0,0,0,0,0,0,0,0,6300,0,4368,0,0,0,2160,2436,1470,0,1470,0,0,780,504],90965,[0,0,0,0,0,0,14490,0,0,0,0,0,7245]⟩)
              else (if state = 0 then ⟨false,2240,106260,[0,0,0,0,0,0,0,0,4200,0,2912,0,2590,0,1440,1624,980,0,980,0,0,520,336,0,175],54740,[]⟩ else if state = 1 then ⟨false,1610,79695,[0,0,0,0,0,0,0,0,3220,0,2254,0,0,0,1150,1288,805,0,805,0,0,460,322,70],41055,[0,0,0,0,0,0,7245]⟩ else ⟨false,1120,53130,[0,0,0,0,0,0,0,0,2100,0,1456,0,0,0,720,812,490,0,490,0,0,260,168],27370,[0,0,0,0,0,0,4830,0,0,0,0,0,2415]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,161280,8083075,[0,0,0,0,0,0,0,0,282240,0,193536,0,171360,0,92160,104832,60480,0,60480,0,0,28800,0,0,5040],4534915,[]⟩ else if state = 1 then ⟨false,161280,8083075,[0,0,0,0,0,0,0,0,282240,0,193536,0,0,0,92160,104832,60480,0,60480,0,0,28800],4534915,[0,0,0,0,0,0,665280]⟩ else ⟨false,17280,734825,[0,0,0,0,0,0,0,0,23040,0,14976,0,0,0,5760,6912,2880,0,2880],412265,[0,0,0,0,0,0,60480,0,0,0,0,0,30240]⟩)
              else (if state = 0 then ⟨false,8960,425425,[0,0,0,0,0,0,0,0,15680,0,10752,0,9520,0,5120,5824,3360,0,3360,0,0,1600,0,0,280],228305,[]⟩ else if state = 1 then ⟨false,197120,9784775,[0,0,0,0,0,0,0,0,369600,0,256256,0,0,0,126720,142912,86240,0,86240,0,0,45760,8960],5251015,[0,0,0,0,0,0,850080]⟩ else ⟨false,8960,425425,[0,0,0,0,0,0,0,0,15680,0,10752,0,0,0,5120,5824,3360,0,3360,0,0,1600],228305,[0,0,0,0,0,0,36960,0,0,0,0,0,18480]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,221760,10935925,[0,0,0,0,0,0,0,0,415800,0,288288,0,256410,0,142560,160776,97020,0,97020,0,0,51480,10080,0,17325],5835445,[]⟩ else if state = 1 then ⟨false,221760,10935925,[0,0,0,0,0,0,0,0,415800,0,288288,0,0,0,142560,160776,97020,0,97020,0,0,51480,10080],5835445,[0,0,0,0,0,0,956340]⟩ else ⟨false,221760,10935925,[0,0,0,0,0,0,0,0,415800,0,288288,0,0,0,142560,160776,97020,0,97020,0,0,51480,10080],5835445,[0,0,0,0,0,0,956340,0,0,0,0,0,478170]⟩)
              else (if state = 0 then ⟨false,70840,3453450,[0,0,0,0,0,0,0,0,141680,0,99176,0,88550,0,50600,56672,35420,0,35420,0,0,20240,6440,3080,8855],1753290,[]⟩ else if state = 1 then ⟨false,35420,1726725,[0,0,0,0,0,0,0,0,70840,0,49588,0,0,0,25300,28336,17710,0,17710,0,0,10120,3220,1540],876645,[0,0,0,0,0,0,159390]⟩ else ⟨false,35420,1726725,[0,0,0,0,0,0,0,0,70840,0,49588,0,0,0,25300,28336,17710,0,17710,0,0,10120,3220,1540],876645,[0,0,0,0,0,0,159390,0,0,0,0,0,79695]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,295680,14300825,[0,0,0,0,0,0,0,0,554400,0,384384,0,341880,0,190080,214368,129360,0,129360,0,0,68640,13440,0,23100],7500185,[]⟩ else if state = 1 then ⟨false,295680,14300825,[0,0,0,0,0,0,0,0,554400,0,384384,0,0,0,190080,214368,129360,0,129360,0,0,68640,13440],7500185,[0,0,0,0,0,0,1275120]⟩ else ⟨false,295680,14300825,[0,0,0,0,0,0,0,0,554400,0,384384,0,0,0,190080,214368,129360,0,129360,0,0,68640,13440],7500185,[0,0,0,0,0,0,1275120,0,0,0,0,0,637560]⟩)
              else (if state = 0 then ⟨false,49280,2258025,[0,0,0,0,0,0,0,0,92400,0,64064,0,56980,0,31680,35728,21560,0,21560,0,0,11440,2240,0,3850],1124585,[]⟩ else if state = 1 then ⟨false,680064,33870375,[0,0,0,0,0,0,0,0,1445136,0,1020096,0,0,0,534336,595056,382536,0,382536,0,0,230736,92736,59136,0,0,0,28336],16868775,[0,0,0,0,0,0,3187800]⟩ else ⟨false,49280,2258025,[0,0,0,0,0,0,0,0,92400,0,64064,0,0,0,31680,35728,21560,0,21560,0,0,11440,2240],1124585,[0,0,0,0,0,0,212520,0,0,0,0,0,106260]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,70840,3364900,[0,0,0,0,0,0,0,0,141680,0,99176,0,88550,0,50600,56672,35420,0,35420,0,0,20240,6440,3080,8855],1664740,[]⟩ else if state = 1 then ⟨false,17710,841225,[0,0,0,0,0,0,0,0,35420,0,24794,0,0,0,12650,14168,8855,0,8855,0,0,5060,1610,770],416185,[0,0,0,0,0,0,79695]⟩ else ⟨false,35420,1682450,[0,0,0,0,0,0,0,0,70840,0,49588,0,0,0,25300,28336,17710,0,17710,0,0,10120,3220,1540],832370,[0,0,0,0,0,0,159390,0,0,0,0,0,79695]⟩)
              else (if state = 0 then ⟨false,70840,3187800,[0,0,0,0,0,0,0,0,141680,0,99176,0,88550,0,50600,56672,35420,0,35420,0,0,20240,6440,3080,8855],1487640,[]⟩ else if state = 1 then ⟨false,85008,3984750,[0,0,0,0,0,0,0,0,180642,0,127512,0,0,0,66792,74382,47817,0,47817,0,0,28842,11592,7392,0,0,0,3542],1859550,[0,0,0,0,0,0,398475]⟩ else ⟨false,170016,7969500,[0,0,0,0,0,0,0,0,361284,0,255024,0,0,0,133584,148764,95634,0,95634,0,0,57684,23184,14784,0,0,0,7084],3719100,[0,0,0,0,0,0,796950,0,0,0,0,0,398475]⟩))))))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,8640,323323,[0,0,0,0,0,0,0,0,8640,0,5184,0,4320,0,2880,1728],185083,[]⟩ else if state = 1 then ⟨false,8640,323323,[0,0,0,0,0,0,0,0,8640,0,5184,0,0,0,2880,1728],185083,[0,0,0,0,0,0,25920]⟩ else ⟨false,8640,323323,[0,0,0,0,0,0,0,0,8640,0,5184,0,0,0,2880,1728],185083,[0,0,0,0,0,0,25920,0,0,0,0,0,12960]⟩)
              else (if state = 0 then ⟨false,384,17017,[0,0,0,0,0,0,0,0,576,0,384,0,336,0,256,192,96,0,96,0,0,96],9337,[]⟩ else if state = 1 then ⟨false,384,17017,[0,0,0,0,0,0,0,0,576,0,384,0,0,0,256,192,96,0,96,0,0,96],9337,[0,0,0,0,0,0,1440]⟩ else ⟨false,480,17017,[0,0,0,0,0,0,0,0,480,0,288,0,0,0,160,96],9337,[0,0,0,0,0,0,1440,0,0,0,0,0,720]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,432,19019,[0,0,0,0,0,0,0,0,648,0,432,0,378,0,288,216,108,0,108,0,0,108],10379,[]⟩ else if state = 1 then ⟨false,432,19019,[0,0,0,0,0,0,0,0,648,0,432,0,0,0,288,216,108,0,108,0,0,108],10379,[0,0,0,0,0,0,1620]⟩ else ⟨false,540,19019,[0,0,0,0,0,0,0,0,540,0,324,0,0,0,180,108],10379,[0,0,0,0,0,0,1620,0,0,0,0,0,810]⟩)
              else (if state = 0 then ⟨false,45,2002,[0,0,0,0,0,0,0,0,75,0,51,0,45,0,35,27,15,0,15,0,3,15,3],1042,[]⟩ else if state = 1 then ⟨false,24,1001,[0,0,0,0,0,0,0,0,36,0,24,0,0,0,16,12,6,0,6,0,0,6],521,[0,0,0,0,0,0,90]⟩ else ⟨false,24,1001,[0,0,0,0,0,0,0,0,36,0,24,0,0,0,16,12,6,0,6,0,0,6],521,[0,0,0,0,0,0,90,0,0,0,0,0,45]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,576,24871,[0,0,0,0,0,0,0,0,864,0,576,0,504,0,384,288,144,0,144,0,0,144],13351,[]⟩ else if state = 1 then ⟨false,576,24871,[0,0,0,0,0,0,0,0,864,0,576,0,0,0,384,288,144,0,144,0,0,144],13351,[0,0,0,0,0,0,2160]⟩ else ⟨false,576,24871,[0,0,0,0,0,0,0,0,864,0,576,0,0,0,384,288,144,0,144,0,0,144],13351,[0,0,0,0,0,0,2160,0,0,0,0,0,1080]⟩)
              else (if state = 0 then ⟨false,90,3927,[0,0,0,0,0,0,0,0,150,0,102,0,90,0,70,54,30,0,30,0,6,30,6],2007,[]⟩ else if state = 1 then ⟨false,1920,90321,[0,0,0,0,0,0,0,0,3600,0,2496,0,0,0,1760,1392,840,0,840,0,288,840,288],46161,[0,0,0,0,0,0,8280]⟩ else ⟨false,96,3927,[0,0,0,0,0,0,0,0,144,0,96,0,0,0,64,48,24,0,24,0,0,24],2007,[0,0,0,0,0,0,360,0,0,0,0,0,180]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,72,2926,[0,0,0,0,0,0,0,0,108,0,72,0,63,0,48,36,18,0,18,0,0,18],1486,[]⟩ else if state = 1 then ⟨false,720,33649,[0,0,0,0,0,0,0,0,1350,0,936,0,0,0,660,522,315,0,315,0,108,315,108],17089,[0,0,0,0,0,0,3105]⟩ else ⟨false,72,2926,[0,0,0,0,0,0,0,0,108,0,72,0,0,0,48,36,18,0,18,0,0,18],1486,[0,0,0,0,0,0,270,0,0,0,0,0,135]⟩)
              else (if state = 0 then ⟨false,960,42504,[0,0,0,0,0,0,0,0,1800,0,1248,0,1110,0,880,696,420,0,420,0,144,420,144,0,75],20424,[]⟩ else if state = 1 then ⟨false,240,10626,[0,0,0,0,0,0,0,0,450,0,312,0,0,0,220,174,105,0,105,0,36,105,36],5106,[0,0,0,0,0,0,1035]⟩ else ⟨false,480,21252,[0,0,0,0,0,0,0,0,900,0,624,0,0,0,440,348,210,0,210,0,72,210,72],10212,[0,0,0,0,0,0,2070,0,0,0,0,0,1035]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,3456,146965,[0,0,0,0,0,0,0,0,5184,0,3456,0,3024,0,2304,1728,864,0,864,0,0,864],77845,[]⟩ else if state = 1 then ⟨false,3456,146965,[0,0,0,0,0,0,0,0,5184,0,3456,0,0,0,2304,1728,864,0,864,0,0,864],77845,[0,0,0,0,0,0,12960]⟩ else ⟨false,4320,146965,[0,0,0,0,0,0,0,0,4320,0,2592,0,0,0,1440,864],77845,[0,0,0,0,0,0,12960,0,0,0,0,0,6480]⟩)
              else (if state = 0 then ⟨false,180,7735,[0,0,0,0,0,0,0,0,300,0,204,0,180,0,140,108,60,0,60,0,12,60],3895,[]⟩ else if state = 1 then ⟨false,1920,85085,[0,0,0,0,0,0,0,0,3360,0,2304,0,0,0,1600,1248,720,0,720,0,192,720],42845,[0,0,0,0,0,0,7920]⟩ else ⟨false,1920,85085,[0,0,0,0,0,0,0,0,3360,0,2304,0,0,0,1600,1248,720,0,720,0,192,720],42845,[0,0,0,0,0,0,7920,0,0,0,0,0,3960]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,405,17290,[0,0,0,0,0,0,0,0,675,0,459,0,405,0,315,243,135,0,135,0,27,135],8650,[]⟩ else if state = 1 then ⟨false,47520,2187185,[0,0,0,0,0,0,0,0,89100,0,61776,0,0,0,43560,34452,20790,0,20790,0,7128,20790,2160],1094225,[0,0,0,0,0,0,204930]⟩ else ⟨false,216,8645,[0,0,0,0,0,0,0,0,324,0,216,0,0,0,144,108,54,0,54,0,0,54],4325,[0,0,0,0,0,0,810,0,0,0,0,0,405]⟩)
              else (if state = 0 then ⟨false,480,20020,[0,0,0,0,0,0,0,0,840,0,576,0,510,0,400,312,180,0,180,0,48,180,0,0,15],9460,[]⟩ else if state = 1 then ⟨false,2640,115115,[0,0,0,0,0,0,0,0,4950,0,3432,0,0,0,2420,1914,1155,0,1155,0,396,1155,120],54395,[0,0,0,0,0,0,11385]⟩ else ⟨false,5280,230230,[0,0,0,0,0,0,0,0,9900,0,6864,0,0,0,4840,3828,2310,0,2310,0,792,2310,240],108790,[0,0,0,0,0,0,22770,0,0,0,0,0,11385]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,2880,124355,[0,0,0,0,0,0,0,0,5040,0,3456,0,3060,0,2400,1872,1080,0,1080,0,288,1080,0,0,90],60995,[]⟩ else if state = 1 then ⟨false,2880,124355,[0,0,0,0,0,0,0,0,5040,0,3456,0,0,0,2400,1872,1080,0,1080,0,288,1080],60995,[0,0,0,0,0,0,11880]⟩ else ⟨false,288,11305,[0,0,0,0,0,0,0,0,432,0,288,0,0,0,192,144,72,0,72,0,0,72],5545,[0,0,0,0,0,0,1080,0,0,0,0,0,540]⟩)
              else (if state = 0 then ⟨false,10560,451605,[0,0,0,0,0,0,0,0,19800,0,13728,0,12210,0,9680,7656,4620,0,4620,0,1584,4620,480,0,825],208725,[]⟩ else if state = 1 then ⟨false,10560,451605,[0,0,0,0,0,0,0,0,19800,0,13728,0,0,0,9680,7656,4620,0,4620,0,1584,4620,480],208725,[0,0,0,0,0,0,45540]⟩ else ⟨false,480,19635,[0,0,0,0,0,0,0,0,840,0,576,0,0,0,400,312,180,0,180,0,48,180],9075,[0,0,0,0,0,0,1980,0,0,0,0,0,990]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,1440,58520,[0,0,0,0,0,0,0,0,2520,0,1728,0,1530,0,1200,936,540,0,540,0,144,540,0,0,45],26840,[]⟩ else if state = 1 then ⟨false,7590,336490,[0,0,0,0,0,0,0,0,15180,0,10626,0,0,0,7590,6072,3795,0,3795,0,1518,3795,690,330],154330,[0,0,0,0,0,0,34155]⟩ else ⟨false,720,29260,[0,0,0,0,0,0,0,0,1260,0,864,0,0,0,600,468,270,0,270,0,72,270],13420,[0,0,0,0,0,0,2970,0,0,0,0,0,1485]⟩)
              else (if state = 0 then ⟨false,10120,425040,[0,0,0,0,0,0,0,0,20240,0,14168,0,12650,0,10120,8096,5060,0,5060,0,2024,5060,920,440,1265],182160,[]⟩ else if state = 1 then ⟨false,2530,106260,[0,0,0,0,0,0,0,0,5060,0,3542,0,0,0,2530,2024,1265,0,1265,0,506,1265,230,110],45540,[0,0,0,0,0,0,11385]⟩ else ⟨false,5280,212520,[0,0,0,0,0,0,0,0,9900,0,6864,0,0,0,4840,3828,2310,0,2310,0,792,2310,240],91080,[0,0,0,0,0,0,22770,0,0,0,0,0,11385]⟩)))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,8064,323323,[0,0,0,0,0,0,0,0,12096,0,8064,0,7056,0,3456,4032,2016,0,2016,0,0,576],162043,[]⟩ else if state = 1 then ⟨false,8064,323323,[0,0,0,0,0,0,0,0,12096,0,8064,0,0,0,3456,4032,2016,0,2016,0,0,576],162043,[0,0,0,0,0,0,30240]⟩ else ⟨false,8640,323323,[0,0,0,0,0,0,0,0,11520,0,7488,0,0,0,2880,3456,1440,0,1440],162043,[0,0,0,0,0,0,30240,0,0,0,0,0,15120]⟩)
              else (if state = 0 then ⟨false,448,17017,[0,0,0,0,0,0,0,0,672,0,448,0,392,0,192,224,112,0,112,0,0,32],8057,[]⟩ else if state = 1 then ⟨false,448,17017,[0,0,0,0,0,0,0,0,672,0,448,0,0,0,192,224,112,0,112,0,0,32],8057,[0,0,0,0,0,0,1680]⟩ else ⟨false,448,17017,[0,0,0,0,0,0,0,0,672,0,448,0,0,0,192,224,112,0,112,0,0,32],8057,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,504,19019,[0,0,0,0,0,0,0,0,756,0,504,0,441,0,216,252,126,0,126,0,0,36],8939,[]⟩ else if state = 1 then ⟨false,504,19019,[0,0,0,0,0,0,0,0,756,0,504,0,0,0,216,252,126,0,126,0,0,36],8939,[0,0,0,0,0,0,1890]⟩ else ⟨false,504,19019,[0,0,0,0,0,0,0,0,756,0,504,0,0,0,216,252,126,0,126,0,0,36],8939,[0,0,0,0,0,0,1890,0,0,0,0,0,945]⟩)
              else (if state = 0 then ⟨false,105,4004,[0,0,0,0,0,0,0,0,175,0,119,0,105,0,55,63,35,0,35,0,7,15,7],1764,[]⟩ else if state = 1 then ⟨false,1610,69069,[0,0,0,0,0,0,0,0,3220,0,2254,0,0,0,1150,1288,805,0,805,0,322,460,322,70],30429,[0,0,0,0,0,0,7245]⟩ else ⟨false,1120,46046,[0,0,0,0,0,0,0,0,2100,0,1456,0,0,0,720,812,490,0,490,0,168,260,168],20286,[0,0,0,0,0,0,4830,0,0,0,0,0,2415]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,672,24871,[0,0,0,0,0,0,0,0,1008,0,672,0,588,0,288,336,168,0,168,0,0,48],11431,[]⟩ else if state = 1 then ⟨false,672,24871,[0,0,0,0,0,0,0,0,1008,0,672,0,0,0,288,336,168,0,168,0,0,48],11431,[0,0,0,0,0,0,2520]⟩ else ⟨false,672,24871,[0,0,0,0,0,0,0,0,1008,0,672,0,0,0,288,336,168,0,168,0,0,48],11431,[0,0,0,0,0,0,2520,0,0,0,0,0,1260]⟩)
              else (if state = 0 then ⟨false,2240,90321,[0,0,0,0,0,0,0,0,4200,0,2912,0,2590,0,1440,1624,980,0,980,0,336,520,336,0,175],38801,[]⟩ else if state = 1 then ⟨false,2240,90321,[0,0,0,0,0,0,0,0,4200,0,2912,0,0,0,1440,1624,980,0,980,0,336,520,336],38801,[0,0,0,0,0,0,9660]⟩ else ⟨false,112,3927,[0,0,0,0,0,0,0,0,168,0,112,0,0,0,48,56,28,0,28,0,0,8],1687,[0,0,0,0,0,0,420,0,0,0,0,0,210]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,6720,269192,[0,0,0,0,0,0,0,0,12600,0,8736,0,7770,0,4320,4872,2940,0,2940,0,1008,1560,1008,0,525],114632,[]⟩ else if state = 1 then ⟨false,1610,67298,[0,0,0,0,0,0,0,0,3220,0,2254,0,0,0,1150,1288,805,0,805,0,322,460,322,70],28658,[0,0,0,0,0,0,7245]⟩ else ⟨false,3360,134596,[0,0,0,0,0,0,0,0,6300,0,4368,0,0,0,2160,2436,1470,0,1470,0,504,780,504],57316,[0,0,0,0,0,0,14490,0,0,0,0,0,7245]⟩)
              else (if state = 0 then ⟨false,2240,85008,[0,0,0,0,0,0,0,0,4200,0,2912,0,2590,0,1440,1624,980,0,980,0,336,520,336,0,175],33488,[]⟩ else if state = 1 then ⟨false,7728,318780,[0,0,0,0,0,0,0,0,16422,0,11592,0,0,0,6072,6762,4347,0,4347,0,1932,2622,1932,672,0,0,0,322],125580,[0,0,0,0,0,0,36225]⟩ else ⟨false,1120,42504,[0,0,0,0,0,0,0,0,2100,0,1456,0,0,0,720,812,490,0,490,0,168,260,168],16744,[0,0,0,0,0,0,4830,0,0,0,0,0,2415]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,3780,146965,[0,0,0,0,0,0,0,0,6300,0,4284,0,3780,0,1980,2268,1260,0,1260,0,252,540],66325,[]⟩ else if state = 1 then ⟨false,887040,37182145,[0,0,0,0,0,0,0,0,1663200,0,1153152,0,0,0,570240,643104,388080,0,388080,0,133056,205920,40320],16780225,[0,0,0,0,0,0,3825360]⟩ else ⟨false,40320,1616615,[0,0,0,0,0,0,0,0,70560,0,48384,0,0,0,23040,26208,15120,0,15120,0,4032,7200],729575,[0,0,0,0,0,0,166320,0,0,0,0,0,83160]⟩)
              else (if state = 0 then ⟨false,49280,1956955,[0,0,0,0,0,0,0,0,92400,0,64064,0,56980,0,31680,35728,21560,0,21560,0,7392,11440,2240,0,3850],823515,[]⟩ else if state = 1 then ⟨false,49280,1956955,[0,0,0,0,0,0,0,0,92400,0,64064,0,0,0,31680,35728,21560,0,21560,0,7392,11440,2240],823515,[0,0,0,0,0,0,212520]⟩ else ⟨false,49280,1956955,[0,0,0,0,0,0,0,0,92400,0,64064,0,0,0,31680,35728,21560,0,21560,0,7392,11440,2240],823515,[0,0,0,0,0,0,212520,0,0,0,0,0,106260]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,221760,8748740,[0,0,0,0,0,0,0,0,415800,0,288288,0,256410,0,142560,160776,97020,0,97020,0,33264,51480,10080,0,17325],3648260,[]⟩ else if state = 1 then ⟨false,53130,2187185,[0,0,0,0,0,0,0,0,106260,0,74382,0,0,0,37950,42504,26565,0,26565,0,10626,15180,4830,2310],912065,[0,0,0,0,0,0,239085]⟩ else ⟨false,110880,4374370,[0,0,0,0,0,0,0,0,207900,0,144144,0,0,0,71280,80388,48510,0,48510,0,16632,25740,5040],1824130,[0,0,0,0,0,0,478170,0,0,0,0,0,239085]⟩)
              else (if state = 0 then ⟨false,70840,2762760,[0,0,0,0,0,0,0,0,141680,0,99176,0,88550,0,50600,56672,35420,0,35420,0,14168,20240,6440,3080,8855],1062600,[]⟩ else if state = 1 then ⟨false,17710,690690,[0,0,0,0,0,0,0,0,35420,0,24794,0,0,0,12650,14168,8855,0,8855,0,3542,5060,1610,770],265650,[0,0,0,0,0,0,79695]⟩ else ⟨false,35420,1381380,[0,0,0,0,0,0,0,0,70840,0,49588,0,0,0,25300,28336,17710,0,17710,0,7084,10120,3220,1540],531300,[0,0,0,0,0,0,159390,0,0,0,0,0,79695]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,3360,124355,[0,0,0,0,0,0,0,0,5880,0,4032,0,3570,0,1920,2184,1260,0,1260,0,336,600,0,0,105],50435,[]⟩ else if state = 1 then ⟨false,73920,2860165,[0,0,0,0,0,0,0,0,138600,0,96096,0,0,0,47520,53592,32340,0,32340,0,11088,17160,3360],1160005,[0,0,0,0,0,0,318780]⟩ else ⟨false,3360,124355,[0,0,0,0,0,0,0,0,5880,0,4032,0,0,0,1920,2184,1260,0,1260,0,336,600],50435,[0,0,0,0,0,0,13860,0,0,0,0,0,6930]⟩)
              else (if state = 0 then ⟨false,24640,903210,[0,0,0,0,0,0,0,0,46200,0,32032,0,28490,0,15840,17864,10780,0,10780,0,3696,5720,1120,0,1925],336490,[]⟩ else if state = 1 then ⟨false,35420,1354815,[0,0,0,0,0,0,0,0,70840,0,49588,0,0,0,25300,28336,17710,0,17710,0,7084,10120,3220,1540],504735,[0,0,0,0,0,0,159390]⟩ else ⟨false,12320,451605,[0,0,0,0,0,0,0,0,23100,0,16016,0,0,0,7920,8932,5390,0,5390,0,1848,2860,560],168245,[0,0,0,0,0,0,53130,0,0,0,0,0,26565]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,73920,2691920,[0,0,0,0,0,0,0,0,138600,0,96096,0,85470,0,47520,53592,32340,0,32340,0,11088,17160,3360,0,5775],991760,[]⟩ else if state = 1 then ⟨false,85008,3364900,[0,0,0,0,0,0,0,0,180642,0,127512,0,0,0,66792,74382,47817,0,47817,0,21252,28842,11592,7392,0,0,0,3542],1239700,[0,0,0,0,0,0,398475]⟩ else ⟨false,36960,1345960,[0,0,0,0,0,0,0,0,69300,0,48048,0,0,0,23760,26796,16170,0,16170,0,5544,8580,1680],495880,[0,0,0,0,0,0,159390,0,0,0,0,0,79695]⟩)
              else (if state = 0 then ⟨false,340032,12751200,[0,0,0,0,0,0,0,0,722568,0,510048,0,456918,0,267168,297528,191268,0,191268,0,85008,115368,46368,29568,58443,0,0,14168],4250400,[]⟩ else if state = 1 then ⟨false,85008,3187800,[0,0,0,0,0,0,0,0,180642,0,127512,0,0,0,66792,74382,47817,0,47817,0,21252,28842,11592,7392,0,0,0,3542],1062600,[0,0,0,0,0,0,398475]⟩ else ⟨false,170016,6375600,[0,0,0,0,0,0,0,0,361284,0,255024,0,0,0,133584,148764,95634,0,95634,0,42504,57684,23184,14784,0,0,0,7084],2125200,[0,0,0,0,0,0,708400,0,0,0,0,0,398475]⟩)))))))

  let integerCase_8_0 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if state = 0 then ⟨false,42840,1616615,[0,0,0,0,0,0,0,0,0,0,50184,0,34680,0,34680,11424,15300,5040,8840,0,3672,2380,3672],802655,[]⟩ else if state = 1 then ⟨false,42840,1616615,[0,0,0,0,0,0,0,0,0,0,50184,0,0,0,34680,11424,15300,5040,8840,0,3672,2380,3672],802655,[0,0,0,0,0,0,155040]⟩ else ⟨false,2448,85085,[0,0,0,0,0,0,0,0,0,0,2448,0,0,0,1632,408,612,72,272],42245,[0,0,0,0,0,0,8160,0,0,0,0,0,4080]⟩)
          else (if state = 0 then ⟨false,10710,373065,[0,0,0,0,0,0,0,0,0,0,12546,0,8670,0,8670,2856,3825,1260,2210,0,918,595,918],169575,[]⟩ else if state = 1 then ⟨false,10710,373065,[0,0,0,0,0,0,0,0,0,0,12546,0,0,0,8670,2856,3825,1260,2210,0,918,595,918],169575,[0,0,0,0,0,0,38760]⟩ else ⟨false,10710,373065,[0,0,0,0,0,0,0,0,0,0,12546,0,0,0,8670,2856,3825,1260,2210,0,918,595,918],169575,[0,0,0,0,0,0,38760,0,0,0,0,0,19380]⟩))
        else (if 13 ∈ P then
            (if state = 0 then ⟨false,232560,8083075,[0,0,0,0,0,0,0,0,0,0,279072,0,193800,0,193800,65892,87210,30780,51680,3060,23256,16150],3606295,[]⟩ else if state = 1 then ⟨false,213180,8083075,[0,0,0,0,0,0,0,0,0,0,298452,0,0,0,213180,85272,106590,50160,71060,22440,42636,35530,19380],3606295,[0,0,0,0,0,0,852720]⟩ else ⟨false,21420,734825,[0,0,0,0,0,0,0,0,0,0,25092,0,0,0,17340,5712,7650,2520,4420,0,1836,1190],327845,[0,0,0,0,0,0,77520,0,0,0,0,0,38760]⟩)
          else (if state = 0 then ⟨false,106590,3730650,[0,0,0,0,0,0,0,0,0,0,149226,0,106590,0,106590,42636,53295,25080,35530,11220,21318,17765,9690],1492260,[]⟩ else if state = 1 then ⟨false,106590,3730650,[0,0,0,0,0,0,0,0,0,0,149226,0,0,0,106590,42636,53295,25080,35530,11220,21318,17765,9690],1492260,[0,0,0,0,0,0,426360]⟩ else ⟨false,106590,3730650,[0,0,0,0,0,0,0,0,0,0,149226,0,0,0,106590,42636,53295,25080,35530,11220,21318,17765,9690],1492260,[0,0,0,0,0,0,426360,0,0,0,0,0,213180]⟩)))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if state = 0 then ⟨false,135660,4849845,[0,0,0,0,0,0,0,0,0,0,189924,0,135660,0,96900,54264,67830,31920,45220,14280,27132,0,27132],2000985,[]⟩ else if state = 1 then ⟨false,135660,4849845,[0,0,0,0,0,0,0,0,0,0,189924,0,0,0,96900,54264,67830,31920,45220,14280,27132,0,27132],2000985,[0,0,0,0,0,0,542640]⟩ else ⟨false,149940,4849845,[0,0,0,0,0,0,0,0,0,0,175644,0,0,0,82620,39984,53550,17640,30940,0,12852,0,12852],2000985,[0,0,0,0,0,0,542640,0,0,0,0,0,271320]⟩)
          else (if state = 0 then ⟨false,67830,2238390,[0,0,0,0,0,0,0,0,0,0,94962,0,67830,0,48450,27132,33915,15960,22610,7140,13566,0,13566],813960,[]⟩ else if state = 1 then ⟨false,67830,2238390,[0,0,0,0,0,0,0,0,0,0,94962,0,0,0,48450,27132,33915,15960,22610,7140,13566,0,13566],813960,[0,0,0,0,0,0,271320]⟩ else ⟨false,67830,2238390,[0,0,0,0,0,0,0,0,0,0,94962,0,0,0,48450,27132,33915,15960,22610,7140,13566,0,13566],813960,[0,0,0,0,0,0,271320,0,0,0,0,0,135660]⟩))
        else (if 13 ∈ P then
            (if state = 0 then ⟨false,746130,24249225,[0,0,0,0,0,0,0,0,0,0,1044582,0,746130,0,532950,298452,373065,175560,248710,78540,149226,0,67830],8580495,[]⟩ else if state = 1 then ⟨false,746130,24249225,[0,0,0,0,0,0,0,0,0,0,1044582,0,0,0,532950,298452,373065,175560,248710,78540,149226,0,67830],8580495,[0,0,0,0,0,0,2984520]⟩ else ⟨false,746130,24249225,[0,0,0,0,0,0,0,0,0,0,1044582,0,0,0,532950,298452,373065,175560,248710,78540,149226,0,67830],8580495,[0,0,0,0,0,0,2984520,0,0,0,0,0,1492260]⟩)
          else (if state = 0 then ⟨false,203693490,6692786100,[0,0,0,0,0,0,0,0,0,0,331729398,0,242492250,0,178751430,108636528,130945815,71891820,93763670,42882840,64017954,19399380,39680550,0,19399380,0,2238390],2007835830,[]⟩ else if state = 1 then ⟨false,203693490,6692786100,[0,0,0,0,0,0,0,0,0,0,331729398,0,0,0,178751430,108636528,130945815,71891820,93763670,42882840,64017954,19399380,39680550,0,19399380,0,2238390],2007835830,[0,0,0,0,0,0,892371480]⟩ else ⟨false,746130,22383900,[0,0,0,0,0,0,0,0,0,0,1044582,0,0,0,532950,298452,373065,175560,248710,78540,149226,0,67830],6715170,[0,0,0,0,0,0,2984520,0,0,0,0,0,1492260]⟩))))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if state = 0 then ⟨false,10710,323323,[0,0,0,0,0,0,0,0,0,0,12546,0,8670,0,8670,2856,3825,1260,2210,0,918,595,918],119833,[]⟩ else if state = 1 then ⟨false,10710,323323,[0,0,0,0,0,0,0,0,0,0,12546,0,0,0,8670,2856,3825,1260,2210,0,918,595,918],119833,[0,0,0,0,0,0,38760]⟩ else ⟨true,58140,1939938,[0,0,0,0,0,0,0,0,0,0,58140,0,0,0,38760,19380,14535,10260,6460,3060,0,6460],777138,[0,0,0,0,0,0,0,0,145350,0,0,0,96900]⟩)
          else (if state = 0 then ⟨false,9690,298452,[0,0,0,0,0,0,0,0,0,0,13566,0,9690,0,9690,3876,4845,2280,3230,1020,1938,1615,1938],94962,[]⟩ else if state = 1 then ⟨false,9690,298452,[0,0,0,0,0,0,0,0,0,0,13566,0,0,0,9690,3876,4845,2280,3230,1020,1938,1615,1938],94962,[0,0,0,0,0,0,38760]⟩ else ⟨true,1162800,41186376,[0,0,0,0,0,0,0,0,0,0,1511640,0,0,0,1065900,620160,508725,410400,323000,244800,174420,323000,174420],14441976,[0,0,0,0,0,0,0,0,3343050,0,0,0,2228700]⟩))
        else (if 13 ∈ P then
            (if state = 0 then ⟨false,106590,3233230,[0,0,0,0,0,0,0,0,0,0,149226,0,106590,0,106590,42636,53295,25080,35530,11220,21318,17765,9690],994840,[]⟩ else if state = 1 then ⟨false,106590,3233230,[0,0,0,0,0,0,0,0,0,0,149226,0,0,0,106590,42636,53295,25080,35530,11220,21318,17765,9690],994840,[0,0,0,0,0,0,426360]⟩ else ⟨true,116280,3879876,[0,0,0,0,0,0,0,0,0,0,139536,0,0,0,96900,54264,43605,34200,25840,18360,11628,25840],1321716,[0,0,0,0,0,0,0,0,319770,0,0,0,213180]⟩)
          else (if state = 0 then ⟨false,106590,2984520,[0,0,0,0,0,0,0,0,0,0,149226,0,106590,0,106590,42636,53295,25080,35530,11220,21318,17765,9690],746130,[]⟩ else if state = 1 then ⟨false,106590,2984520,[0,0,0,0,0,0,0,0,0,0,149226,0,0,0,106590,42636,53295,25080,35530,11220,21318,17765,9690],746130,[0,0,0,0,0,0,426360]⟩ else ⟨true,2558160,82372752,[0,0,0,0,0,0,0,0,0,0,3325608,0,0,0,2344980,1364352,1119195,902880,710600,538560,383724,710600,116280],23535072,[0,0,0,0,0,0,0,0,7354710,0,0,0,4903140]⟩)))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if state = 0 then ⟨false,67830,1939938,[0,0,0,0,0,0,0,0,0,0,94962,0,67830,0,48450,27132,33915,15960,22610,7140,13566,0,13566],515508,[]⟩ else if state = 1 then ⟨false,67830,1939938,[0,0,0,0,0,0,0,0,0,0,94962,0,0,0,48450,27132,33915,15960,22610,7140,13566,0,13566],515508,[0,0,0,0,0,0,271320]⟩ else ⟨true,8139600,267711444,[0,0,0,0,0,0,0,0,0,0,10581480,0,0,0,5232600,4341120,3561075,2872800,2261000,1713600,1220940,775200,1220940],80500644,[0,0,0,0,0,0,0,0,23401350,0,0,0,15600900]⟩)
          else (if state = 0 then ⟨false,813960,23279256,[0,0,0,0,0,0,0,0,0,0,1302336,0,949620,0,697680,420546,508725,275310,361760,160650,244188,67830,244188,0,67830],4761666,[]⟩ else if state = 1 then ⟨false,813960,23279256,[0,0,0,0,0,0,0,0,0,0,1302336,0,0,0,697680,420546,508725,275310,361760,160650,244188,67830,244188,0,67830],4761666,[0,0,0,0,0,0,3527160]⟩ else ⟨true,8139600,247118256,[0,0,0,0,0,0,0,0,0,0,10581480,0,0,0,5232600,4341120,3561075,2872800,2261000,1713600,1220940,775200,1220940],59907456,[0,0,0,0,0,0,0,0,23401350,0,0,0,15600900]⟩))
        else (if 13 ∈ P then
            (if state = 0 then ⟨false,746130,19399380,[0,0,0,0,0,0,0,0,0,0,1044582,0,746130,0,532950,298452,373065,175560,248710,78540,149226,0,67830],3730650,[]⟩ else if state = 1 then ⟨false,746130,19399380,[0,0,0,0,0,0,0,0,0,0,1044582,0,0,0,532950,298452,373065,175560,248710,78540,149226,0,67830],3730650,[0,0,0,0,0,0,2984520]⟩ else ⟨true,17160990,535422888,[0,0,0,0,0,0,0,0,0,0,24025386,0,0,0,12257850,10296594,8580495,7066290,5720330,4516050,3432198,2451570,1560090,746130],123559128,[0,0,0,0,0,0,0,0,51482970,0,0,0,34321980]⟩)
          else (if state = 0 then ⟨false,191222460,5354228880,[0,0,0,0,0,0,0,0,0,0,344200428,0,254963280,0,191222460,121107558,143416845,84362850,106234700,55353870,76488984,31870410,52151580,12471030,31870410,0,14709420],669278610,[]⟩ else if state = 1 then ⟨false,191222460,5354228880,[0,0,0,0,0,0,0,0,0,0,344200428,0,0,0,191222460,121107558,143416845,84362850,106234700,55353870,76488984,31870410,52151580,12471030,31870410,0,14709420],669278610,[0,0,0,0,0,0,892371480]⟩ else ⟨true,17160990,494236512,[0,0,0,0,0,0,0,0,0,0,24025386,0,0,0,12257850,10296594,8580495,7066290,5720330,4516050,3432198,2451570,1560090,746130],82372752,[0,0,0,0,0,0,0,0,51482970,0,0,0,34321980]⟩)))))

  let integerCase_8_3 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,0,38400,41472,0,23040,0,23040],2412515,[]⟩ else if state = 1 then ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,0,38400,41472,0,0,0,23040],2412515,[0,0,0,0,0,0,184320]⟩ else ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,0,38400,41472,0,0,0,23040],2412515,[0,0,0,0,0,0,184320,0,0,0,0,0,92160]⟩)
                else (if state = 0 then ⟨false,27648,1616615,[0,0,0,0,0,0,0,0,0,26112,27648,0,18432,0,18432,0,6912,0,3072,0,6912],1132775,[]⟩ else if state = 1 then ⟨false,27648,1616615,[0,0,0,0,0,0,0,0,0,26112,27648,0,0,0,18432,0,6912,0,0,0,6912],1132775,[0,0,0,0,0,0,92160]⟩ else ⟨false,27648,1616615,[0,0,0,0,0,0,0,0,0,26112,27648,0,0,0,18432,0,6912,0,0,0,6912],1132775,[0,0,0,0,0,0,92160,0,0,0,0,0,46080]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,9216,533715,[0,0,0,0,0,0,0,0,0,8704,9216,0,6144,0,6144,0,2304,0,1024,0,2304],372435,[]⟩ else if state = 1 then ⟨false,9216,533715,[0,0,0,0,0,0,0,0,0,8704,9216,0,0,0,6144,0,2304,0,0,0,2304],372435,[0,0,0,0,0,0,30720]⟩ else ⟨false,9216,533715,[0,0,0,0,0,0,0,0,0,8704,9216,0,0,0,6144,0,2304,0,0,0,2304],372435,[0,0,0,0,0,0,30720,0,0,0,0,0,15360]⟩)
                else (if state = 0 then ⟨false,4032,255255,[0,0,0,0,0,0,0,0,0,4928,5184,0,3648,0,3648,0,1728,0,1088,0,1728,0,576],174615,[]⟩ else if state = 1 then ⟨false,3927,255255,[0,0,0,0,0,0,0,0,0,5033,5289,0,0,0,3753,0,1833,0,0,0,1833,0,681,0,0,105],174615,[0,0,0,0,0,0,15360]⟩ else ⟨false,4032,255255,[0,0,0,0,0,0,0,0,0,4928,5184,0,0,0,3648,0,1728,0,0,0,1728,0,576],174615,[0,0,0,0,0,0,15360,0,0,0,0,0,7680]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,3840,198835,[0,0,0,0,0,0,0,0,0,2880,3072,0,1920,0,1920,0,480,0,0,0,480],138355,[]⟩ else if state = 1 then ⟨false,3059,198835,[0,0,0,0,0,0,0,0,0,3661,3853,0,0,0,2701,0,1261,0,0,0,1261,0,397],138355,[0,0,0,0,0,0,11520]⟩ else ⟨false,4320,198835,[0,0,0,0,0,0,0,0,0,2400,2592,0,0,0,1440],138355,[0,0,0,0,0,0,11520,0,0,0,0,0,5760]⟩)
                else (if state = 0 then ⟨false,1728,95095,[0,0,0,0,0,0,0,0,0,1632,1728,0,1152,0,1152,0,432,0,192,0,432],64855,[]⟩ else if state = 1 then ⟨false,1463,95095,[0,0,0,0,0,0,0,0,0,1897,1993,0,0,0,1417,0,697,0,0,0,697,0,265,0,0,49],64855,[0,0,0,0,0,0,5760]⟩ else ⟨false,1728,95095,[0,0,0,0,0,0,0,0,0,1632,1728,0,0,0,1152,0,432,0,0,0,432],64855,[0,0,0,0,0,0,5760,0,0,0,0,0,2880]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,504,31395,[0,0,0,0,0,0,0,0,0,616,648,0,456,0,456,0,216,0,136,0,216,0,72],21315,[]⟩ else if state = 1 then ⟨false,504,31395,[0,0,0,0,0,0,0,0,0,616,648,0,0,0,456,0,216,0,0,0,216,0,72],21315,[0,0,0,0,0,0,1920]⟩ else ⟨false,504,31395,[0,0,0,0,0,0,0,0,0,616,648,0,0,0,456,0,216,0,0,0,216,0,72],21315,[0,0,0,0,0,0,1920,0,0,0,0,0,960]⟩)
                else (if state = 0 then ⟨false,252,15015,[0,0,0,0,0,0,0,0,0,308,324,0,228,0,228,0,108,0,68,0,108,0,36],9975,[]⟩ else if state = 1 then ⟨false,240,15015,[0,0,0,0,0,0,0,0,0,320,336,0,0,0,240,0,120,0,0,0,120,0,48,0,0,12],9975,[0,0,0,0,0,0,960]⟩ else ⟨false,252,15015,[0,0,0,0,0,0,0,0,0,308,324,0,0,0,228,0,108,0,0,0,108,0,36],9975,[0,0,0,0,0,0,960,0,0,0,0,0,480]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,4608,260015,[0,0,0,0,0,0,0,0,0,4352,4608,0,3072,0,3072,0,1152,0,512,0,1152],179375,[]⟩ else if state = 1 then ⟨false,4032,260015,[0,0,0,0,0,0,0,0,0,4928,5184,0,0,0,3648,0,1728,0,0,0,1728,0,576],179375,[0,0,0,0,0,0,15360]⟩ else ⟨false,5760,260015,[0,0,0,0,0,0,0,0,0,3200,3456,0,0,0,1920],179375,[0,0,0,0,0,0,15360,0,0,0,0,0,7680]⟩)
                else (if state = 0 then ⟨false,2304,124355,[0,0,0,0,0,0,0,0,0,2176,2304,0,1536,0,1536,0,576,0,256,0,576],84035,[]⟩ else if state = 1 then ⟨false,2016,124355,[0,0,0,0,0,0,0,0,0,2464,2592,0,0,0,1824,0,864,0,0,0,864,0,288],84035,[0,0,0,0,0,0,7680]⟩ else ⟨false,2016,124355,[0,0,0,0,0,0,0,0,0,2464,2592,0,0,0,1824,0,864,0,0,0,864,0,288],84035,[0,0,0,0,0,0,7680,0,0,0,0,0,3840]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2016,123165,[0,0,0,0,0,0,0,0,0,2464,2592,0,1824,0,1824,0,864,0,544,0,864,0,288],82845,[]⟩ else if state = 1 then ⟨false,1920,123165,[0,0,0,0,0,0,0,0,0,2560,2688,0,0,0,1920,0,960,0,0,0,960,0,384,0,0,96],82845,[0,0,0,0,0,0,7680]⟩ else ⟨false,2016,123165,[0,0,0,0,0,0,0,0,0,2464,2592,0,0,0,1824,0,864,0,0,0,864,0,288],82845,[0,0,0,0,0,0,7680,0,0,0,0,0,3840]⟩)
                else (if state = 0 then ⟨false,960,58905,[0,0,0,0,0,0,0,0,0,1280,1344,0,960,0,960,0,480,0,320,0,480,0,192,0,0,48],38745,[]⟩ else if state = 1 then ⟨false,11781,765765,[0,0,0,0,0,0,0,0,0,17339,18171,0,0,0,13179,0,6939,0,0,0,6939,0,3195,0,0,1323,0,0,699,0,699],503685,[0,0,0,0,0,0,49920]⟩ else ⟨false,1008,58905,[0,0,0,0,0,0,0,0,0,1232,1296,0,0,0,912,0,432,0,0,0,432,0,144],38745,[0,0,0,0,0,0,3840,0,0,0,0,0,1920]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,288,15295,[0,0,0,0,0,0,0,0,0,272,288,0,192,0,192,0,72,0,32,0,72],10255,[]⟩ else if state = 1 then ⟨false,240,15295,[0,0,0,0,0,0,0,0,0,320,336,0,0,0,240,0,120,0,0,0,120,0,48,0,0,12],10255,[0,0,0,0,0,0,960]⟩ else ⟨false,288,15295,[0,0,0,0,0,0,0,0,0,272,288,0,0,0,192,0,72,0,0,0,72],10255,[0,0,0,0,0,0,960,0,0,0,0,0,480]⟩)
                else (if state = 0 then ⟨false,126,7315,[0,0,0,0,0,0,0,0,0,154,162,0,114,0,114,0,54,0,34,0,54,0,18],4795,[]⟩ else if state = 1 then ⟨false,1463,95095,[0,0,0,0,0,0,0,0,0,2177,2281,0,0,0,1657,0,877,0,0,0,877,0,409,0,0,175,0,0,97,0,97],62335,[0,0,0,0,0,0,6240]⟩ else ⟨false,126,7315,[0,0,0,0,0,0,0,0,0,154,162,0,0,0,114,0,54,0,0,0,54,0,18],4795,[0,0,0,0,0,0,480,0,0,0,0,0,240]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,120,7245,[0,0,0,0,0,0,0,0,0,160,168,0,120,0,120,0,60,0,40,0,60,0,24,0,0,6],4725,[]⟩ else if state = 1 then ⟨false,1449,94185,[0,0,0,0,0,0,0,0,0,2191,2295,0,0,0,1671,0,891,0,0,0,891,0,423,0,0,189,0,0,111,0,111],61425,[0,0,0,0,0,0,6240]⟩ else ⟨false,120,7245,[0,0,0,0,0,0,0,0,0,160,168,0,0,0,120,0,60,0,0,0,60,0,24,0,0,6],4725,[0,0,0,0,0,0,480,0,0,0,0,0,240]⟩)
                else (if state = 0 then ⟨false,60,3465,[0,0,0,0,0,0,0,0,0,80,84,0,60,0,60,0,30,0,20,0,30,0,12,0,0,3],2205,[]⟩ else if state = 1 then ⟨false,693,45045,[0,0,0,0,0,0,0,0,0,1127,1179,0,0,0,867,0,477,0,0,0,477,0,243,0,0,126,27,0,87,0,87],28665,[0,0,0,0,0,0,3120]⟩ else ⟨false,60,3465,[0,0,0,0,0,0,0,0,0,80,84,0,0,0,60,0,30,0,0,0,30,0,12,0,0,3],2205,[0,0,0,0,0,0,240,0,0,0,0,0,120]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,337920,16900975,[0,0,0,0,0,0,0,0,0,253440,270336,0,168960,0,168960,0,42240,0,0,0,42240],11578735,[]⟩ else if state = 1 then ⟨false,276480,16900975,[0,0,0,0,0,0,0,0,0,314880,331776,0,0,0,230400,0,103680,0,0,0,103680],11578735,[0,0,0,0,0,0,1013760]⟩ else ⟨false,276480,16900975,[0,0,0,0,0,0,0,0,0,314880,331776,0,0,0,230400,0,103680,0,0,0,103680],11578735,[0,0,0,0,0,0,1013760,0,0,0,0,0,506880]⟩)
                else (if state = 0 then ⟨false,138240,8083075,[0,0,0,0,0,0,0,0,0,157440,165888,0,115200,0,115200,0,51840,0,30720,0,51840],5421955,[]⟩ else if state = 1 then ⟨false,126720,8083075,[0,0,0,0,0,0,0,0,0,168960,177408,0,0,0,126720,0,63360,0,0,0,63360,0,11520,0,0,6336],5421955,[0,0,0,0,0,0,506880]⟩ else ⟨false,138240,8083075,[0,0,0,0,0,0,0,0,0,157440,165888,0,0,0,115200,0,51840,0,0,0,51840],5421955,[0,0,0,0,0,0,506880,0,0,0,0,0,253440]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,46080,2668575,[0,0,0,0,0,0,0,0,0,52480,55296,0,38400,0,38400,0,17280,0,10240,0,17280],1781535,[]⟩ else if state = 1 then ⟨false,42240,2668575,[0,0,0,0,0,0,0,0,0,56320,59136,0,0,0,42240,0,21120,0,0,0,21120,0,3840,0,0,2112],1781535,[0,0,0,0,0,0,168960]⟩ else ⟨false,46080,2668575,[0,0,0,0,0,0,0,0,0,52480,55296,0,0,0,38400,0,17280,0,0,0,17280],1781535,[0,0,0,0,0,0,168960,0,0,0,0,0,84480]⟩)
                else (if state = 0 then ⟨false,22176,1276275,[0,0,0,0,0,0,0,0,0,27104,28512,0,20064,0,20064,0,9504,0,5984,0,9504,0,864],832755,[]⟩ else if state = 1 then ⟨false,21120,1276275,[0,0,0,0,0,0,0,0,0,28160,29568,0,0,0,21120,0,10560,0,0,0,10560,0,1920,0,0,1056],832755,[0,0,0,0,0,0,84480]⟩ else ⟨false,22176,1276275,[0,0,0,0,0,0,0,0,0,27104,28512,0,0,0,20064,0,9504,0,0,0,9504,0,864],832755,[0,0,0,0,0,0,84480,0,0,0,0,0,42240]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,17280,994175,[0,0,0,0,0,0,0,0,0,19680,20736,0,14400,0,14400,0,6480,0,3840,0,6480],661535,[]⟩ else if state = 1 then ⟨false,16632,994175,[0,0,0,0,0,0,0,0,0,20328,21384,0,0,0,15048,0,7128,0,0,0,7128,0,648],661535,[0,0,0,0,0,0,63360]⟩ else ⟨false,17280,994175,[0,0,0,0,0,0,0,0,0,19680,20736,0,0,0,14400,0,6480,0,0,0,6480],661535,[0,0,0,0,0,0,63360,0,0,0,0,0,31680]⟩)
                else (if state = 0 then ⟨false,8316,475475,[0,0,0,0,0,0,0,0,0,10164,10692,0,7524,0,7524,0,3564,0,2244,0,3564,0,324],309155,[]⟩ else if state = 1 then ⟨false,7920,475475,[0,0,0,0,0,0,0,0,0,10560,11088,0,0,0,7920,0,3960,0,0,0,3960,0,720,0,0,396],309155,[0,0,0,0,0,0,31680]⟩ else ⟨false,8316,475475,[0,0,0,0,0,0,0,0,0,10164,10692,0,0,0,7524,0,3564,0,0,0,3564,0,324],309155,[0,0,0,0,0,0,31680,0,0,0,0,0,15840]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2640,156975,[0,0,0,0,0,0,0,0,0,3520,3696,0,2640,0,2640,0,1320,0,880,0,1320,0,240,0,0,132],101535,[]⟩ else if state = 1 then ⟨false,2640,156975,[0,0,0,0,0,0,0,0,0,3520,3696,0,0,0,2640,0,1320,0,0,0,1320,0,240,0,0,132],101535,[0,0,0,0,0,0,10560]⟩ else ⟨false,2640,156975,[0,0,0,0,0,0,0,0,0,3520,3696,0,0,0,2640,0,1320,0,0,0,1320,0,240,0,0,132],101535,[0,0,0,0,0,0,10560,0,0,0,0,0,5280]⟩)
                else (if state = 0 then ⟨false,1320,75075,[0,0,0,0,0,0,0,0,0,1760,1848,0,1320,0,1320,0,660,0,440,0,660,0,120,0,0,66],47355,[]⟩ else if state = 1 then ⟨false,1155,75075,[0,0,0,0,0,0,0,0,0,1925,2013,0,0,0,1485,0,825,0,0,0,825,0,285,0,0,231,165,0,165,0,165],47355,[0,0,0,0,0,0,5280]⟩ else ⟨false,1320,75075,[0,0,0,0,0,0,0,0,0,1760,1848,0,0,0,1320,0,660,0,0,0,660,0,120,0,0,66],47355,[0,0,0,0,0,0,5280,0,0,0,0,0,2640]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,22176,1300075,[0,0,0,0,0,0,0,0,0,27104,28512,0,20064,0,20064,0,9504,0,5984,0,9504,0,864],856555,[]⟩ else if state = 1 then ⟨false,21120,1300075,[0,0,0,0,0,0,0,0,0,28160,29568,0,0,0,21120,0,10560,0,0,0,10560,0,1920,0,0,1056],856555,[0,0,0,0,0,0,84480]⟩ else ⟨false,22176,1300075,[0,0,0,0,0,0,0,0,0,27104,28512,0,0,0,20064,0,9504,0,0,0,9504,0,864],856555,[0,0,0,0,0,0,84480,0,0,0,0,0,42240]⟩)
                else (if state = 0 then ⟨false,10560,621775,[0,0,0,0,0,0,0,0,0,14080,14784,0,10560,0,10560,0,5280,0,3520,0,5280,0,960,0,0,528],400015,[]⟩ else if state = 1 then ⟨false,10560,621775,[0,0,0,0,0,0,0,0,0,14080,14784,0,0,0,10560,0,5280,0,0,0,5280,0,960,0,0,528],400015,[0,0,0,0,0,0,42240]⟩ else ⟨false,10560,621775,[0,0,0,0,0,0,0,0,0,14080,14784,0,0,0,10560,0,5280,0,0,0,5280,0,960,0,0,528],400015,[0,0,0,0,0,0,42240,0,0,0,0,0,21120]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,11088,615825,[0,0,0,0,0,0,0,0,0,13552,14256,0,10032,0,10032,0,4752,0,2992,0,4752,0,432],394065,[]⟩ else if state = 1 then ⟨false,126720,8005725,[0,0,0,0,0,0,0,0,0,193600,202752,0,0,0,147840,0,79200,0,0,0,79200,0,23040,0,0,17424,0,0,10560,0,10560],5122845,[0,0,0,0,0,0,549120]⟩ else ⟨false,11088,615825,[0,0,0,0,0,0,0,0,0,13552,14256,0,0,0,10032,0,4752,0,0,0,4752,0,432],394065,[0,0,0,0,0,0,42240,0,0,0,0,0,21120]⟩)
                else (if state = 0 then ⟨false,5280,294525,[0,0,0,0,0,0,0,0,0,7040,7392,0,5280,0,5280,0,2640,0,1760,0,2640,0,480,0,0,264],183645,[]⟩ else if state = 1 then ⟨false,60060,3828825,[0,0,0,0,0,0,0,0,0,100100,104676,0,0,0,77220,0,42900,0,0,0,42900,0,14820,0,0,12012,3300,0,8580,0,8580],2387385,[0,0,0,0,0,0,274560]⟩ else ⟨false,5280,294525,[0,0,0,0,0,0,0,0,0,7040,7392,0,0,0,5280,0,2640,0,0,0,2640,0,480,0,0,264],183645,[0,0,0,0,0,0,21120,0,0,0,0,0,10560]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,1386,76475,[0,0,0,0,0,0,0,0,0,1694,1782,0,1254,0,1254,0,594,0,374,0,594,0,54],48755,[]⟩ else if state = 1 then ⟨false,1320,76475,[0,0,0,0,0,0,0,0,0,1760,1848,0,0,0,1320,0,660,0,0,0,660,0,120,0,0,66],48755,[0,0,0,0,0,0,5280]⟩ else ⟨false,1386,76475,[0,0,0,0,0,0,0,0,0,1694,1782,0,0,0,1254,0,594,0,0,0,594,0,54],48755,[0,0,0,0,0,0,5280,0,0,0,0,0,2640]⟩)
                else (if state = 0 then ⟨false,7920,475475,[0,0,0,0,0,0,0,0,0,12100,12672,0,9240,0,9240,0,4950,0,3520,0,4950,0,1440,0,0,1089,0,0,660,0,660],295295,[]⟩ else if state = 1 then ⟨false,15015,950950,[0,0,0,0,0,0,0,0,0,25025,26169,0,0,0,19305,0,10725,0,0,0,10725,0,3705,0,0,3003,825,0,2145,0,2145],590590,[0,0,0,0,0,0,68640]⟩ else ⟨false,660,36575,[0,0,0,0,0,0,0,0,0,880,924,0,0,0,660,0,330,0,0,0,330,0,60,0,0,33],22715,[0,0,0,0,0,0,2640,0,0,0,0,0,1320]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,660,36225,[0,0,0,0,0,0,0,0,0,880,924,0,660,0,660,0,330,0,220,0,330,0,60,0,0,33],22365,[]⟩ else if state = 1 then ⟨false,7920,470925,[0,0,0,0,0,0,0,0,0,12100,12672,0,0,0,9240,0,4950,0,0,0,4950,0,1440,0,0,1089,0,0,660,0,660],290745,[0,0,0,0,0,0,34320]⟩ else ⟨false,660,36225,[0,0,0,0,0,0,0,0,0,880,924,0,0,0,660,0,330,0,0,0,330,0,60,0,0,33],22365,[0,0,0,0,0,0,2640,0,0,0,0,0,1320]⟩)
                else (if state = 0 then ⟨false,15015,900900,[0,0,0,0,0,0,0,0,0,25025,26169,0,19305,0,19305,0,10725,0,7865,0,10725,0,3705,0,0,3003,825,0,2145,0,2145],540540,[]⟩ else if state = 1 then ⟨false,13860,900900,[0,0,0,0,0,0,0,0,0,26180,27324,0,0,0,20460,0,11880,0,0,0,11880,0,4860,0,0,4158,1980,0,3300,0,3300,0,0,0,0,1155],540540,[0,0,0,0,0,0,68640]⟩ else ⟨false,7920,450450,[0,0,0,0,0,0,0,0,0,12100,12672,0,0,0,9240,0,4950,0,0,0,4950,0,1440,0,0,1089,0,0,660,0,660],270270,[0,0,0,0,0,0,34320,0,0,0,0,0,17160]⟩))))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,64512,3380195,[0,0,0,0,0,0,0,0,0,60928,64512,0,43008,0,27648,0,16128,0,7168,0,16128],2251235,[]⟩ else if state = 1 then ⟨false,56448,3380195,[0,0,0,0,0,0,0,0,0,68992,72576,0,0,0,35712,0,24192,0,0,0,24192,0,8064],2251235,[0,0,0,0,0,0,215040]⟩ else ⟨false,80640,3380195,[0,0,0,0,0,0,0,0,0,44800,48384,0,0,0,11520],2251235,[0,0,0,0,0,0,215040,0,0,0,0,0,107520]⟩)
                else (if state = 0 then ⟨false,32256,1616615,[0,0,0,0,0,0,0,0,0,30464,32256,0,21504,0,13824,0,8064,0,3584,0,8064],1052135,[]⟩ else if state = 1 then ⟨false,26880,1616615,[0,0,0,0,0,0,0,0,0,35840,37632,0,0,0,19200,0,13440,0,0,0,13440,0,5376,0,0,1344],1052135,[0,0,0,0,0,0,107520]⟩ else ⟨false,28224,1616615,[0,0,0,0,0,0,0,0,0,34496,36288,0,0,0,17856,0,12096,0,0,0,12096,0,4032],1052135,[0,0,0,0,0,0,107520,0,0,0,0,0,53760]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,28224,1601145,[0,0,0,0,0,0,0,0,0,34496,36288,0,25536,0,17856,0,12096,0,7616,0,12096,0,4032],1036665,[]⟩ else if state = 1 then ⟨false,28224,1601145,[0,0,0,0,0,0,0,0,0,34496,36288,0,0,0,17856,0,12096,0,0,0,12096,0,4032],1036665,[0,0,0,0,0,0,107520]⟩ else ⟨false,28224,1601145,[0,0,0,0,0,0,0,0,0,34496,36288,0,0,0,17856,0,12096,0,0,0,12096,0,4032],1036665,[0,0,0,0,0,0,107520,0,0,0,0,0,53760]⟩)
                else (if state = 0 then ⟨false,13440,765765,[0,0,0,0,0,0,0,0,0,17920,18816,0,13440,0,9600,0,6720,0,4480,0,6720,0,2688,0,0,672],483525,[]⟩ else if state = 1 then ⟨false,13440,765765,[0,0,0,0,0,0,0,0,0,17920,18816,0,0,0,9600,0,6720,0,0,0,6720,0,2688,0,0,672],483525,[0,0,0,0,0,0,53760]⟩ else ⟨false,13440,765765,[0,0,0,0,0,0,0,0,0,17920,18816,0,0,0,9600,0,6720,0,0,0,6720,0,2688,0,0,672],483525,[0,0,0,0,0,0,53760,0,0,0,0,0,26880]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,4032,198835,[0,0,0,0,0,0,0,0,0,3808,4032,0,2688,0,1728,0,1008,0,448,0,1008],128275,[]⟩ else if state = 1 then ⟨false,3528,198835,[0,0,0,0,0,0,0,0,0,4312,4536,0,0,0,2232,0,1512,0,0,0,1512,0,504],128275,[0,0,0,0,0,0,13440]⟩ else ⟨false,4032,198835,[0,0,0,0,0,0,0,0,0,3808,4032,0,0,0,1728,0,1008,0,0,0,1008],128275,[0,0,0,0,0,0,13440,0,0,0,0,0,6720]⟩)
                else (if state = 0 then ⟨false,1764,95095,[0,0,0,0,0,0,0,0,0,2156,2268,0,1596,0,1116,0,756,0,476,0,756,0,252],59815,[]⟩ else if state = 1 then ⟨false,1680,95095,[0,0,0,0,0,0,0,0,0,2240,2352,0,0,0,1200,0,840,0,0,0,840,0,336,0,0,84],59815,[0,0,0,0,0,0,6720]⟩ else ⟨false,1764,95095,[0,0,0,0,0,0,0,0,0,2156,2268,0,0,0,1116,0,756,0,0,0,756,0,252],59815,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,1764,94185,[0,0,0,0,0,0,0,0,0,2156,2268,0,1596,0,1116,0,756,0,476,0,756,0,252],58905,[]⟩ else if state = 1 then ⟨false,1680,94185,[0,0,0,0,0,0,0,0,0,2240,2352,0,0,0,1200,0,840,0,0,0,840,0,336,0,0,84],58905,[0,0,0,0,0,0,6720]⟩ else ⟨false,1764,94185,[0,0,0,0,0,0,0,0,0,2156,2268,0,0,0,1116,0,756,0,0,0,756,0,252],58905,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩)
                else (if state = 0 then ⟨false,840,45045,[0,0,0,0,0,0,0,0,0,1120,1176,0,840,0,600,0,420,0,280,0,420,0,168,0,0,42],27405,[]⟩ else if state = 1 then ⟨false,840,45045,[0,0,0,0,0,0,0,0,0,1120,1176,0,0,0,600,0,420,0,0,0,420,0,168,0,0,42],27405,[0,0,0,0,0,0,3360]⟩ else ⟨false,840,45045,[0,0,0,0,0,0,0,0,0,1120,1176,0,0,0,600,0,420,0,0,0,420,0,168,0,0,42],27405,[0,0,0,0,0,0,3360,0,0,0,0,0,1680]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,16128,780045,[0,0,0,0,0,0,0,0,0,15232,16128,0,10752,0,6912,0,4032,0,1792,0,4032],497805,[]⟩ else if state = 1 then ⟨false,14112,780045,[0,0,0,0,0,0,0,0,0,17248,18144,0,0,0,8928,0,6048,0,0,0,6048,0,2016],497805,[0,0,0,0,0,0,53760]⟩ else ⟨false,16128,780045,[0,0,0,0,0,0,0,0,0,15232,16128,0,0,0,6912,0,4032,0,0,0,4032],497805,[0,0,0,0,0,0,53760,0,0,0,0,0,26880]⟩)
                else (if state = 0 then ⟨false,6720,373065,[0,0,0,0,0,0,0,0,0,8960,9408,0,6720,0,4800,0,3360,0,2240,0,3360,0,1344,0,0,336],231945,[]⟩ else if state = 1 then ⟨false,80640,4849845,[0,0,0,0,0,0,0,0,0,123200,129024,0,0,0,69120,0,50400,0,0,0,50400,6720,24192,0,0,11088,0,0,0,0,6720],3015285,[0,0,0,0,0,0,349440]⟩ else ⟨false,6720,373065,[0,0,0,0,0,0,0,0,0,8960,9408,0,0,0,4800,0,3360,0,0,0,3360,0,1344,0,0,336],231945,[0,0,0,0,0,0,26880,0,0,0,0,0,13440]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,6720,369495,[0,0,0,0,0,0,0,0,0,8960,9408,0,6720,0,4800,0,3360,0,2240,0,3360,0,1344,0,0,336],228375,[]⟩ else if state = 1 then ⟨false,6720,369495,[0,0,0,0,0,0,0,0,0,8960,9408,0,0,0,4800,0,3360,0,0,0,3360,0,1344,0,0,336],228375,[0,0,0,0,0,0,26880]⟩ else ⟨false,7056,369495,[0,0,0,0,0,0,0,0,0,8624,9072,0,0,0,4464,0,3024,0,0,0,3024,0,1008],228375,[0,0,0,0,0,0,26880,0,0,0,0,0,13440]⟩)
                else (if state = 0 then ⟨false,40320,2297295,[0,0,0,0,0,0,0,0,0,61600,64512,0,47040,0,34560,0,25200,0,17920,0,25200,3360,12096,0,0,5544,0,0,0,0,3360],1380015,[]⟩ else if state = 1 then ⟨false,37440,2297295,[0,0,0,0,0,0,0,0,0,64480,67392,0,0,0,37440,0,28080,0,0,0,28080,6240,14976,0,0,8424,2880,0,0,0,6240],1380015,[0,0,0,0,0,0,174720]⟩ else ⟨false,40320,2297295,[0,0,0,0,0,0,0,0,0,61600,64512,0,0,0,34560,0,25200,0,0,0,25200,3360,12096,0,0,5544,0,0,0,0,3360],1380015,[0,0,0,0,0,0,174720,0,0,0,0,0,87360]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,840,45885,[0,0,0,0,0,0,0,0,0,1120,1176,0,840,0,600,0,420,0,280,0,420,0,168,0,0,42],28245,[]⟩ else if state = 1 then ⟨false,840,45885,[0,0,0,0,0,0,0,0,0,1120,1176,0,0,0,600,0,420,0,0,0,420,0,168,0,0,42],28245,[0,0,0,0,0,0,3360]⟩ else ⟨false,882,45885,[0,0,0,0,0,0,0,0,0,1078,1134,0,0,0,558,0,378,0,0,0,378,0,126],28245,[0,0,0,0,0,0,3360,0,0,0,0,0,1680]⟩)
                else (if state = 0 then ⟨false,420,21945,[0,0,0,0,0,0,0,0,0,560,588,0,420,0,300,0,210,0,140,0,210,0,84,0,0,21],13125,[]⟩ else if state = 1 then ⟨false,5040,285285,[0,0,0,0,0,0,0,0,0,7700,8064,0,0,0,4320,0,3150,0,0,0,3150,420,1512,0,0,693,0,0,0,0,420],170625,[0,0,0,0,0,0,21840]⟩ else ⟨false,420,21945,[0,0,0,0,0,0,0,0,0,560,588,0,0,0,300,0,210,0,0,0,210,0,84,0,0,21],13125,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,420,21735,[0,0,0,0,0,0,0,0,0,560,588,0,420,0,300,0,210,0,140,0,210,0,84,0,0,21],12915,[]⟩ else if state = 1 then ⟨false,4680,282555,[0,0,0,0,0,0,0,0,0,8060,8424,0,0,0,4680,0,3510,0,0,0,3510,780,1872,0,0,1053,360,0,0,0,780],167895,[0,0,0,0,0,0,21840]⟩ else ⟨false,420,21735,[0,0,0,0,0,0,0,0,0,560,588,0,0,0,300,0,210,0,0,0,210,0,84,0,0,21],12915,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩)
                else (if state = 0 then ⟨false,4680,270270,[0,0,0,0,0,0,0,0,0,8060,8424,0,6240,0,4680,0,3510,0,2600,0,3510,780,1872,0,0,1053,360,0,0,0,780],155610,[]⟩ else if state = 1 then ⟨false,4680,270270,[0,0,0,0,0,0,0,0,0,8060,8424,0,0,0,4680,0,3510,0,0,0,3510,780,1872,0,0,1053,360,0,0,0,780],155610,[0,0,0,0,0,0,21840]⟩ else ⟨false,5040,270270,[0,0,0,0,0,0,0,0,0,7700,8064,0,0,0,4320,0,3150,0,0,0,3150,420,1512,0,0,693,0,0,0,0,420],155610,[0,0,0,0,0,0,21840,0,0,0,0,0,10920]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,310464,16900975,[0,0,0,0,0,0,0,0,0,379456,399168,0,280896,0,196416,0,133056,0,83776,0,133056,0,12096],10691695,[]⟩ else if state = 1 then ⟨false,310464,16900975,[0,0,0,0,0,0,0,0,0,379456,399168,0,0,0,196416,0,133056,0,0,0,133056,0,12096],10691695,[0,0,0,0,0,0,1182720]⟩ else ⟨false,310464,16900975,[0,0,0,0,0,0,0,0,0,379456,399168,0,0,0,196416,0,133056,0,0,0,133056,0,12096],10691695,[0,0,0,0,0,0,1182720,0,0,0,0,0,591360]⟩)
                else (if state = 0 then ⟨false,155232,8083075,[0,0,0,0,0,0,0,0,0,189728,199584,0,140448,0,98208,0,66528,0,41888,0,66528,0,6048],4978435,[]⟩ else if state = 1 then ⟨false,147840,8083075,[0,0,0,0,0,0,0,0,0,197120,206976,0,0,0,105600,0,73920,0,0,0,73920,0,13440,0,0,7392],4978435,[0,0,0,0,0,0,591360]⟩ else ⟨false,147840,8083075,[0,0,0,0,0,0,0,0,0,197120,206976,0,0,0,105600,0,73920,0,0,0,73920,0,13440,0,0,7392],4978435,[0,0,0,0,0,0,591360,0,0,0,0,0,295680]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,155232,8005725,[0,0,0,0,0,0,0,0,0,189728,199584,0,140448,0,98208,0,66528,0,41888,0,66528,0,6048],4901085,[]⟩ else if state = 1 then ⟨false,147840,8005725,[0,0,0,0,0,0,0,0,0,197120,206976,0,0,0,105600,0,73920,0,0,0,73920,0,13440,0,0,7392],4901085,[0,0,0,0,0,0,591360]⟩ else ⟨false,155232,8005725,[0,0,0,0,0,0,0,0,0,189728,199584,0,0,0,98208,0,66528,0,0,0,66528,0,6048],4901085,[0,0,0,0,0,0,591360,0,0,0,0,0,295680]⟩)
                else (if state = 0 then ⟨false,73920,3828825,[0,0,0,0,0,0,0,0,0,98560,103488,0,73920,0,52800,0,36960,0,24640,0,36960,0,6720,0,0,3696],2276505,[]⟩ else if state = 1 then ⟨false,73920,3828825,[0,0,0,0,0,0,0,0,0,98560,103488,0,0,0,52800,0,36960,0,0,0,36960,0,6720,0,0,3696],2276505,[0,0,0,0,0,0,295680]⟩ else ⟨false,73920,3828825,[0,0,0,0,0,0,0,0,0,98560,103488,0,0,0,52800,0,36960,0,0,0,36960,0,6720,0,0,3696],2276505,[0,0,0,0,0,0,295680,0,0,0,0,0,147840]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,18480,994175,[0,0,0,0,0,0,0,0,0,24640,25872,0,18480,0,13200,0,9240,0,6160,0,9240,0,1680,0,0,924],606095,[]⟩ else if state = 1 then ⟨false,18480,994175,[0,0,0,0,0,0,0,0,0,24640,25872,0,0,0,13200,0,9240,0,0,0,9240,0,1680,0,0,924],606095,[0,0,0,0,0,0,73920]⟩ else ⟨false,18480,994175,[0,0,0,0,0,0,0,0,0,24640,25872,0,0,0,13200,0,9240,0,0,0,9240,0,1680,0,0,924],606095,[0,0,0,0,0,0,73920,0,0,0,0,0,36960]⟩)
                else (if state = 0 then ⟨false,9240,475475,[0,0,0,0,0,0,0,0,0,12320,12936,0,9240,0,6600,0,4620,0,3080,0,4620,0,840,0,0,462],281435,[]⟩ else if state = 1 then ⟨false,7920,475475,[0,0,0,0,0,0,0,0,0,13640,14256,0,0,0,7920,0,5940,0,0,0,5940,1320,2160,0,0,1782,1320,0,0,0,1320],281435,[0,0,0,0,0,0,36960]⟩ else ⟨false,9240,475475,[0,0,0,0,0,0,0,0,0,12320,12936,0,0,0,6600,0,4620,0,0,0,4620,0,840,0,0,462],281435,[0,0,0,0,0,0,36960,0,0,0,0,0,18480]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,9240,470925,[0,0,0,0,0,0,0,0,0,12320,12936,0,9240,0,6600,0,4620,0,3080,0,4620,0,840,0,0,462],276885,[]⟩ else if state = 1 then ⟨false,9240,470925,[0,0,0,0,0,0,0,0,0,12320,12936,0,0,0,6600,0,4620,0,0,0,4620,0,840,0,0,462],276885,[0,0,0,0,0,0,36960]⟩ else ⟨false,9240,470925,[0,0,0,0,0,0,0,0,0,12320,12936,0,0,0,6600,0,4620,0,0,0,4620,0,840,0,0,462],276885,[0,0,0,0,0,0,36960,0,0,0,0,0,18480]⟩)
                else (if state = 0 then ⟨false,4620,225225,[0,0,0,0,0,0,0,0,0,6160,6468,0,4620,0,3300,0,2310,0,1540,0,2310,0,420,0,0,231],128205,[]⟩ else if state = 1 then ⟨false,10395,675675,[0,0,0,0,0,0,0,0,0,21945,22869,0,0,0,13365,0,10395,0,0,0,10395,3465,4725,0,0,4158,3465,385,1485,0,3465],384615,[0,0,0,0,0,0,55440]⟩ else ⟨false,3960,225225,[0,0,0,0,0,0,0,0,0,6820,7128,0,0,0,3960,0,2970,0,0,0,2970,660,1080,0,0,891,660,0,0,0,660],128205,[0,0,0,0,0,0,18480,0,0,0,0,0,9240]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,73920,3900225,[0,0,0,0,0,0,0,0,0,98560,103488,0,73920,0,52800,0,36960,0,24640,0,36960,0,6720,0,0,3696],2347905,[]⟩ else if state = 1 then ⟨false,73920,3900225,[0,0,0,0,0,0,0,0,0,98560,103488,0,0,0,52800,0,36960,0,0,0,36960,0,6720,0,0,3696],2347905,[0,0,0,0,0,0,295680]⟩ else ⟨false,73920,3900225,[0,0,0,0,0,0,0,0,0,98560,103488,0,0,0,52800,0,36960,0,0,0,36960,0,6720,0,0,3696],2347905,[0,0,0,0,0,0,295680,0,0,0,0,0,147840]⟩)
                else (if state = 0 then ⟨false,36960,1865325,[0,0,0,0,0,0,0,0,0,49280,51744,0,36960,0,26400,0,18480,0,12320,0,18480,0,3360,0,0,1848],1089165,[]⟩ else if state = 1 then ⟨false,411840,24249225,[0,0,0,0,0,0,0,0,0,709280,741312,0,0,0,411840,0,308880,0,0,0,308880,68640,112320,0,0,92664,31680,0,0,0,68640],14159145,[0,0,0,0,0,0,1921920]⟩ else ⟨false,36960,1865325,[0,0,0,0,0,0,0,0,0,49280,51744,0,0,0,26400,0,18480,0,0,0,18480,0,3360,0,0,1848],1089165,[0,0,0,0,0,0,147840,0,0,0,0,0,73920]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,36960,1847475,[0,0,0,0,0,0,0,0,0,49280,51744,0,36960,0,26400,0,18480,0,12320,0,18480,0,3360,0,0,1848],1071315,[]⟩ else if state = 1 then ⟨false,443520,24017175,[0,0,0,0,0,0,0,0,0,677600,709632,0,0,0,380160,0,277200,0,0,0,277200,36960,80640,0,0,60984,0,0,0,0,36960],13927095,[0,0,0,0,0,0,1921920]⟩ else ⟨false,36960,1847475,[0,0,0,0,0,0,0,0,0,49280,51744,0,0,0,26400,0,18480,0,0,0,18480,0,3360,0,0,1848],1071315,[0,0,0,0,0,0,147840,0,0,0,0,0,73920]⟩)
                else (if state = 0 then ⟨false,221760,11486475,[0,0,0,0,0,0,0,0,0,338800,354816,0,258720,0,190080,0,138600,0,98560,0,138600,18480,40320,0,0,30492,0,0,0,0,18480],6441435,[]⟩ else if state = 1 then ⟨false,540540,34459425,[0,0,0,0,0,0,0,0,0,1141140,1189188,0,0,0,694980,0,540540,0,0,0,540540,180180,245700,0,0,216216,124740,20020,77220,0,180180],19324305,[0,0,0,0,0,0,2882880]⟩ else ⟨false,221760,11486475,[0,0,0,0,0,0,0,0,0,338800,354816,0,0,0,190080,0,138600,0,0,0,138600,18480,40320,0,0,30492,0,0,0,0,18480],6441435,[0,0,0,0,0,0,960960,0,0,0,0,0,480480]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,4620,229425,[0,0,0,0,0,0,0,0,0,6160,6468,0,4620,0,3300,0,2310,0,1540,0,2310,0,420,0,0,231],132405,[]⟩ else if state = 1 then ⟨false,51480,2982525,[0,0,0,0,0,0,0,0,0,88660,92664,0,0,0,51480,0,38610,0,0,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1721265,[0,0,0,0,0,0,240240]⟩ else ⟨false,4620,229425,[0,0,0,0,0,0,0,0,0,6160,6468,0,0,0,3300,0,2310,0,0,0,2310,0,420,0,0,231],132405,[0,0,0,0,0,0,18480,0,0,0,0,0,9240]⟩)
                else (if state = 0 then ⟨false,51480,2852850,[0,0,0,0,0,0,0,0,0,88660,92664,0,68640,0,51480,0,38610,0,28600,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1591590,[]⟩ else if state = 1 then ⟨false,51480,2852850,[0,0,0,0,0,0,0,0,0,88660,92664,0,0,0,51480,0,38610,0,0,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1591590,[0,0,0,0,0,0,240240]⟩ else ⟨false,51480,2852850,[0,0,0,0,0,0,0,0,0,88660,92664,0,0,0,51480,0,38610,0,0,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1591590,[0,0,0,0,0,0,240240,0,0,0,0,0,120120]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,55440,2825550,[0,0,0,0,0,0,0,0,0,84700,88704,0,64680,0,47520,0,34650,0,24640,0,34650,4620,10080,0,0,7623,0,0,0,0,4620],1564290,[]⟩ else if state = 1 then ⟨false,51480,2825550,[0,0,0,0,0,0,0,0,0,88660,92664,0,0,0,51480,0,38610,0,0,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1564290,[0,0,0,0,0,0,240240]⟩ else ⟨false,51480,2825550,[0,0,0,0,0,0,0,0,0,88660,92664,0,0,0,51480,0,38610,0,0,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1564290,[0,0,0,0,0,0,240240,0,0,0,0,0,120120]⟩)
                else (if state = 0 then ⟨false,51480,2702700,[0,0,0,0,0,0,0,0,0,88660,92664,0,68640,0,51480,0,38610,0,28600,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1441440,[]⟩ else if state = 1 then ⟨false,135135,8108100,[0,0,0,0,0,0,0,0,0,285285,297297,0,0,0,173745,0,135135,0,0,0,135135,45045,61425,0,0,54054,31185,5005,19305,0,45045],4324320,[0,0,0,0,0,0,720720]⟩ else ⟨false,51480,2702700,[0,0,0,0,0,0,0,0,0,88660,92664,0,0,0,51480,0,38610,0,0,0,38610,8580,14040,0,0,11583,3960,0,0,0,8580],1441440,[0,0,0,0,0,0,240240,0,0,0,0,0,120120]⟩)))))))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,15360,676039,[0,0,0,0,0,0,0,0,0,11520,12288,0,7680,0,7680,768,1920],434119,[]⟩ else if state = 1 then ⟨false,13824,676039,[0,0,0,0,0,0,0,0,0,13056,13824,0,0,0,9216,2304,3456],434119,[0,0,0,0,0,0,46080]⟩ else ⟨false,13824,676039,[0,0,0,0,0,0,0,0,0,13056,13824,0,0,0,9216,2304,3456],434119,[0,0,0,0,0,0,46080,0,0,0,0,0,23040]⟩)
                else (if state = 0 then ⟨false,6912,323323,[0,0,0,0,0,0,0,0,0,6528,6912,0,4608,0,4608,1152,1728,0,768],202363,[]⟩ else if state = 1 then ⟨false,6912,323323,[0,0,0,0,0,0,0,0,0,6528,6912,0,0,0,4608,1152,1728],202363,[0,0,0,0,0,0,23040]⟩ else ⟨false,6912,323323,[0,0,0,0,0,0,0,0,0,6528,6912,0,0,0,4608,1152,1728],202363,[0,0,0,0,0,0,23040,0,0,0,0,0,11520]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2304,106743,[0,0,0,0,0,0,0,0,0,2176,2304,0,1536,0,1536,384,576,0,256],66423,[]⟩ else if state = 1 then ⟨false,1920,106743,[0,0,0,0,0,0,0,0,0,2560,2688,0,0,0,1920,768,960,0,0,0,384,0,384],66423,[0,0,0,0,0,0,7680]⟩ else ⟨false,2304,106743,[0,0,0,0,0,0,0,0,0,2176,2304,0,0,0,1536,384,576],66423,[0,0,0,0,0,0,7680,0,0,0,0,0,3840]⟩)
                else (if state = 0 then ⟨false,1152,51051,[0,0,0,0,0,0,0,0,0,1088,1152,0,768,0,768,192,288,0,128],30891,[]⟩ else if state = 1 then ⟨false,960,51051,[0,0,0,0,0,0,0,0,0,1280,1344,0,0,0,960,384,480,0,0,0,192,0,192],30891,[0,0,0,0,0,0,3840]⟩ else ⟨false,1152,51051,[0,0,0,0,0,0,0,0,0,1088,1152,0,0,0,768,192,288],30891,[0,0,0,0,0,0,3840,0,0,0,0,0,1920]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,864,39767,[0,0,0,0,0,0,0,0,0,816,864,0,576,0,576,144,216,0,96],24647,[]⟩ else if state = 1 then ⟨false,864,39767,[0,0,0,0,0,0,0,0,0,816,864,0,0,0,576,144,216],24647,[0,0,0,0,0,0,2880]⟩ else ⟨false,864,39767,[0,0,0,0,0,0,0,0,0,816,864,0,0,0,576,144,216],24647,[0,0,0,0,0,0,2880,0,0,0,0,0,1440]⟩)
                else (if state = 0 then ⟨false,360,19019,[0,0,0,0,0,0,0,0,0,480,504,0,360,0,360,144,180,0,120,0,72,0,72],11459,[]⟩ else if state = 1 then ⟨false,360,19019,[0,0,0,0,0,0,0,0,0,480,504,0,0,0,360,144,180,0,0,0,72,0,72],11459,[0,0,0,0,0,0,1440]⟩ else ⟨false,360,19019,[0,0,0,0,0,0,0,0,0,480,504,0,0,0,360,144,180,0,0,0,72,0,72],11459,[0,0,0,0,0,0,1440,0,0,0,0,0,720]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,120,6279,[0,0,0,0,0,0,0,0,0,160,168,0,120,0,120,48,60,0,40,0,24,0,24],3759,[]⟩ else if state = 1 then ⟨false,120,6279,[0,0,0,0,0,0,0,0,0,160,168,0,0,0,120,48,60,0,0,0,24,0,24],3759,[0,0,0,0,0,0,480]⟩ else ⟨false,144,6279,[0,0,0,0,0,0,0,0,0,136,144,0,0,0,96,24,36],3759,[0,0,0,0,0,0,480,0,0,0,0,0,240]⟩)
                else (if state = 0 then ⟨false,60,3003,[0,0,0,0,0,0,0,0,0,80,84,0,60,0,60,24,30,0,20,0,12,0,12],1743,[]⟩ else if state = 1 then ⟨false,252,15015,[0,0,0,0,0,0,0,0,0,448,468,0,0,0,348,168,198,0,0,0,108,0,108,0,0,0,48,0,48],8715,[0,0,0,0,0,0,1200]⟩ else ⟨false,60,3003,[0,0,0,0,0,0,0,0,0,80,84,0,0,0,60,24,30,0,0,0,12,0,12],1743,[0,0,0,0,0,0,240,0,0,0,0,0,120]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,1152,52003,[0,0,0,0,0,0,0,0,0,1088,1152,0,768,0,768,192,288,0,128],31843,[]⟩ else if state = 1 then ⟨false,1152,52003,[0,0,0,0,0,0,0,0,0,1088,1152,0,0,0,768,192,288],31843,[0,0,0,0,0,0,3840]⟩ else ⟨false,1152,52003,[0,0,0,0,0,0,0,0,0,1088,1152,0,0,0,768,192,288],31843,[0,0,0,0,0,0,3840,0,0,0,0,0,1920]⟩)
                else (if state = 0 then ⟨false,576,24871,[0,0,0,0,0,0,0,0,0,544,576,0,384,0,384,96,144,0,64],14791,[]⟩ else if state = 1 then ⟨false,5760,323323,[0,0,0,0,0,0,0,0,0,8800,9216,0,0,0,6720,2976,3600,0,0,0,1728,0,1728,0,0,0,0,0,480],192283,[0,0,0,0,0,0,24960]⟩ else ⟨false,576,24871,[0,0,0,0,0,0,0,0,0,544,576,0,0,0,384,96,144],14791,[0,0,0,0,0,0,1920,0,0,0,0,0,960]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,480,24633,[0,0,0,0,0,0,0,0,0,640,672,0,480,0,480,192,240,0,160,0,96,0,96],14553,[]⟩ else if state = 1 then ⟨false,5760,320229,[0,0,0,0,0,0,0,0,0,8800,9216,0,0,0,6720,2976,3600,0,0,0,1728,0,1728,0,0,0,0,0,480],189189,[0,0,0,0,0,0,24960]⟩ else ⟨false,480,24633,[0,0,0,0,0,0,0,0,0,640,672,0,0,0,480,192,240,0,0,0,96,0,96],14553,[0,0,0,0,0,0,1920,0,0,0,0,0,960]⟩)
                else (if state = 0 then ⟨false,240,11781,[0,0,0,0,0,0,0,0,0,320,336,0,240,0,240,96,120,0,80,0,48,0,48],6741,[]⟩ else if state = 1 then ⟨false,13104,765765,[0,0,0,0,0,0,0,0,0,23296,24336,0,0,0,18096,8736,10296,0,0,0,5616,0,5616,0,0,0,1296,0,2496],438165,[0,0,0,0,0,0,62400]⟩ else ⟨false,240,11781,[0,0,0,0,0,0,0,0,0,320,336,0,0,0,240,96,120,0,0,0,48,0,48],6741,[0,0,0,0,0,0,960,0,0,0,0,0,480]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,60,3059,[0,0,0,0,0,0,0,0,0,80,84,0,60,0,60,24,30,0,20,0,12,0,12],1799,[]⟩ else if state = 1 then ⟨false,60,3059,[0,0,0,0,0,0,0,0,0,80,84,0,0,0,60,24,30,0,0,0,12,0,12],1799,[0,0,0,0,0,0,240]⟩ else ⟨false,60,3059,[0,0,0,0,0,0,0,0,0,80,84,0,0,0,60,24,30,0,0,0,12,0,12],1799,[0,0,0,0,0,0,240,0,0,0,0,0,120]⟩)
                else (if state = 0 then ⟨false,360,19019,[0,0,0,0,0,0,0,0,0,550,576,0,420,0,420,186,225,0,160,0,108,0,108,0,0,0,0,0,30],10829,[]⟩ else if state = 1 then ⟨false,1638,95095,[0,0,0,0,0,0,0,0,0,2912,3042,0,0,0,2262,1092,1287,0,0,0,702,0,702,0,0,0,162,0,312],54145,[0,0,0,0,0,0,7800]⟩ else ⟨false,360,19019,[0,0,0,0,0,0,0,0,0,550,576,0,0,0,420,186,225,0,0,0,108,0,108,0,0,0,0,0,30],10829,[0,0,0,0,0,0,1560,0,0,0,0,0,780]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,30,1449,[0,0,0,0,0,0,0,0,0,40,42,0,30,0,30,12,15,0,10,0,6,0,6],819,[]⟩ else if state = 1 then ⟨false,360,18837,[0,0,0,0,0,0,0,0,0,550,576,0,0,0,420,186,225,0,0,0,108,0,108,0,0,0,0,0,30],10647,[0,0,0,0,0,0,1560]⟩ else ⟨false,30,1449,[0,0,0,0,0,0,0,0,0,40,42,0,0,0,30,12,15,0,0,0,6,0,6],819,[0,0,0,0,0,0,120,0,0,0,0,0,60]⟩)
                else (if state = 0 then ⟨false,360,18018,[0,0,0,0,0,0,0,0,0,550,576,0,420,0,420,186,225,0,160,0,108,0,108,0,0,0,0,0,30],9828,[]⟩ else if state = 1 then ⟨false,8775,540540,[0,0,0,0,0,0,0,0,0,18525,19305,0,0,0,14625,7605,8775,0,0,0,5265,0,5265,0,0,1053,2025,325,2925,0,585],294840,[0,0,0,0,0,0,46800]⟩ else ⟨false,360,18018,[0,0,0,0,0,0,0,0,0,550,576,0,0,0,420,186,225,0,0,0,108,0,108,0,0,0,0,0,30],9828,[0,0,0,0,0,0,1560,0,0,0,0,0,780]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,0,78720,82944,0,57600,0,57600,19584,25920,0,15360,0,6912],2049635,[]⟩ else if state = 1 then ⟨false,63360,3380195,[0,0,0,0,0,0,0,0,0,84480,88704,0,0,0,63360,25344,31680,0,0,0,12672,0,5760],2049635,[0,0,0,0,0,0,253440]⟩ else ⟨false,69120,3380195,[0,0,0,0,0,0,0,0,0,78720,82944,0,0,0,57600,19584,25920,0,0,0,6912],2049635,[0,0,0,0,0,0,253440,0,0,0,0,0,126720]⟩)
                else (if state = 0 then ⟨false,31680,1616615,[0,0,0,0,0,0,0,0,0,42240,44352,0,31680,0,31680,12672,15840,0,10560,0,6336,0,2880],951335,[]⟩ else if state = 1 then ⟨false,31680,1616615,[0,0,0,0,0,0,0,0,0,42240,44352,0,0,0,31680,12672,15840,0,0,0,6336,0,2880],951335,[0,0,0,0,0,0,126720]⟩ else ⟨false,31680,1616615,[0,0,0,0,0,0,0,0,0,42240,44352,0,0,0,31680,12672,15840,0,0,0,6336,0,2880],951335,[0,0,0,0,0,0,126720,0,0,0,0,0,63360]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,10560,533715,[0,0,0,0,0,0,0,0,0,14080,14784,0,10560,0,10560,4224,5280,0,3520,0,2112,0,960],311955,[]⟩ else if state = 1 then ⟨false,10560,533715,[0,0,0,0,0,0,0,0,0,14080,14784,0,0,0,10560,4224,5280,0,0,0,2112,0,960],311955,[0,0,0,0,0,0,42240]⟩ else ⟨false,11520,533715,[0,0,0,0,0,0,0,0,0,13120,13824,0,0,0,9600,3264,4320,0,0,0,1152],311955,[0,0,0,0,0,0,42240,0,0,0,0,0,21120]⟩)
                else (if state = 0 then ⟨false,5280,255255,[0,0,0,0,0,0,0,0,0,7040,7392,0,5280,0,5280,2112,2640,0,1760,0,1056,0,480],144375,[]⟩ else if state = 1 then ⟨false,22176,1276275,[0,0,0,0,0,0,0,0,0,39424,41184,0,0,0,30624,14784,17424,0,0,0,9504,0,6624,0,0,0,4224,0,4224],721875,[0,0,0,0,0,0,105600]⟩ else ⟨false,5280,255255,[0,0,0,0,0,0,0,0,0,7040,7392,0,0,0,5280,2112,2640,0,0,0,1056,0,480],144375,[0,0,0,0,0,0,21120,0,0,0,0,0,10560]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,4320,198835,[0,0,0,0,0,0,0,0,0,4920,5184,0,3600,0,3600,1224,1620,0,960,0,432],115675,[]⟩ else if state = 1 then ⟨false,3960,198835,[0,0,0,0,0,0,0,0,0,5280,5544,0,0,0,3960,1584,1980,0,0,0,792,0,360],115675,[0,0,0,0,0,0,15840]⟩ else ⟨false,4320,198835,[0,0,0,0,0,0,0,0,0,4920,5184,0,0,0,3600,1224,1620,0,0,0,432],115675,[0,0,0,0,0,0,15840,0,0,0,0,0,7920]⟩)
                else (if state = 0 then ⟨false,1980,95095,[0,0,0,0,0,0,0,0,0,2640,2772,0,1980,0,1980,792,990,0,660,0,396,0,180],53515,[]⟩ else if state = 1 then ⟨false,1980,95095,[0,0,0,0,0,0,0,0,0,2640,2772,0,0,0,1980,792,990,0,0,0,396,0,180],53515,[0,0,0,0,0,0,7920]⟩ else ⟨false,1980,95095,[0,0,0,0,0,0,0,0,0,2640,2772,0,0,0,1980,792,990,0,0,0,396,0,180],53515,[0,0,0,0,0,0,7920,0,0,0,0,0,3960]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,660,31395,[0,0,0,0,0,0,0,0,0,880,924,0,660,0,660,264,330,0,220,0,132,0,60],17535,[]⟩ else if state = 1 then ⟨false,2772,156975,[0,0,0,0,0,0,0,0,0,4928,5148,0,0,0,3828,1848,2178,0,0,0,1188,0,828,0,0,0,528,0,528],87675,[0,0,0,0,0,0,13200]⟩ else ⟨false,660,31395,[0,0,0,0,0,0,0,0,0,880,924,0,0,0,660,264,330,0,0,0,132,0,60],17535,[0,0,0,0,0,0,2640,0,0,0,0,0,1320]⟩)
                else (if state = 0 then ⟨false,330,15015,[0,0,0,0,0,0,0,0,0,440,462,0,330,0,330,132,165,0,110,0,66,0,30],8085,[]⟩ else if state = 1 then ⟨false,7425,450450,[0,0,0,0,0,0,0,0,0,15675,16335,0,0,0,12375,6435,7425,0,0,0,4455,0,3375,0,0,891,2475,275,2475,0,495],242550,[0,0,0,0,0,0,39600]⟩ else ⟨false,330,15015,[0,0,0,0,0,0,0,0,0,440,462,0,0,0,330,132,165,0,0,0,66,0,30],8085,[0,0,0,0,0,0,1320,0,0,0,0,0,660]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,5280,260015,[0,0,0,0,0,0,0,0,0,7040,7392,0,5280,0,5280,2112,2640,0,1760,0,1056,0,480],149135,[]⟩ else if state = 1 then ⟨false,63360,3380195,[0,0,0,0,0,0,0,0,0,96800,101376,0,0,0,73920,32736,39600,0,0,0,19008,0,11520,0,0,0,0,0,5280],1938755,[0,0,0,0,0,0,274560]⟩ else ⟨false,5760,260015,[0,0,0,0,0,0,0,0,0,6560,6912,0,0,0,4800,1632,2160,0,0,0,576],149135,[0,0,0,0,0,0,21120,0,0,0,0,0,10560]⟩)
                else (if state = 0 then ⟨false,31680,1616615,[0,0,0,0,0,0,0,0,0,48400,50688,0,36960,0,36960,16368,19800,0,14080,0,9504,0,5760,0,0,0,0,0,2640],895895,[]⟩ else if state = 1 then ⟨false,144144,8083075,[0,0,0,0,0,0,0,0,0,256256,267696,0,0,0,199056,96096,113256,0,0,0,61776,0,43056,0,0,0,14256,0,27456],4479475,[0,0,0,0,0,0,686400]⟩ else ⟨false,31680,1616615,[0,0,0,0,0,0,0,0,0,48400,50688,0,0,0,36960,16368,19800,0,0,0,9504,0,5760,0,0,0,0,0,2640],895895,[0,0,0,0,0,0,137280,0,0,0,0,0,68640]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2640,123165,[0,0,0,0,0,0,0,0,0,3520,3696,0,2640,0,2640,1056,1320,0,880,0,528,0,240],67725,[]⟩ else if state = 1 then ⟨false,144144,8005725,[0,0,0,0,0,0,0,0,0,256256,267696,0,0,0,199056,96096,113256,0,0,0,61776,0,43056,0,0,0,14256,0,27456],4402125,[0,0,0,0,0,0,686400]⟩ else ⟨false,2640,123165,[0,0,0,0,0,0,0,0,0,3520,3696,0,0,0,2640,1056,1320,0,0,0,528,0,240],67725,[0,0,0,0,0,0,10560,0,0,0,0,0,5280]⟩)
                else (if state = 0 then ⟨false,15840,765765,[0,0,0,0,0,0,0,0,0,24200,25344,0,18480,0,18480,8184,9900,0,7040,0,4752,0,2880,0,0,0,0,0,1320],405405,[]⟩ else if state = 1 then ⟨false,72072,3828825,[0,0,0,0,0,0,0,0,0,128128,133848,0,0,0,99528,48048,56628,0,0,0,30888,0,21528,0,0,0,7128,0,13728],2027025,[0,0,0,0,0,0,343200]⟩ else ⟨false,15840,765765,[0,0,0,0,0,0,0,0,0,24200,25344,0,0,0,18480,8184,9900,0,0,0,4752,0,2880,0,0,0,0,0,1320],405405,[0,0,0,0,0,0,68640,0,0,0,0,0,34320]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,330,15295,[0,0,0,0,0,0,0,0,0,440,462,0,330,0,330,132,165,0,110,0,66,0,30],8365,[]⟩ else if state = 1 then ⟨false,18018,994175,[0,0,0,0,0,0,0,0,0,32032,33462,0,0,0,24882,12012,14157,0,0,0,7722,0,5382,0,0,0,1782,0,3432],543725,[0,0,0,0,0,0,85800]⟩ else ⟨false,330,15295,[0,0,0,0,0,0,0,0,0,440,462,0,0,0,330,132,165,0,0,0,66,0,30],8365,[0,0,0,0,0,0,1320,0,0,0,0,0,660]⟩)
                else (if state = 0 then ⟨false,18018,950950,[0,0,0,0,0,0,0,0,0,32032,33462,0,24882,0,24882,12012,14157,0,10582,0,7722,0,5382,0,0,0,1782,0,3432],500500,[]⟩ else if state = 1 then ⟨false,18018,950950,[0,0,0,0,0,0,0,0,0,32032,33462,0,0,0,24882,12012,14157,0,0,0,7722,0,5382,0,0,0,1782,0,3432],500500,[0,0,0,0,0,0,85800]⟩ else ⟨false,18018,950950,[0,0,0,0,0,0,0,0,0,32032,33462,0,0,0,24882,12012,14157,0,0,0,7722,0,5382,0,0,0,1782,0,3432],500500,[0,0,0,0,0,0,85800,0,0,0,0,0,42900]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,3960,188370,[0,0,0,0,0,0,0,0,0,6050,6336,0,4620,0,4620,2046,2475,0,1760,0,1188,0,720,0,0,0,0,0,330],98280,[]⟩ else if state = 1 then ⟨false,96525,5651100,[0,0,0,0,0,0,0,0,0,203775,212355,0,0,0,160875,83655,96525,0,0,0,57915,0,43875,0,0,11583,22275,3575,32175,0,6435],2948400,[0,0,0,0,0,0,514800]⟩ else ⟨false,18018,941850,[0,0,0,0,0,0,0,0,0,32032,33462,0,0,0,24882,12012,14157,0,0,0,7722,0,5382,0,0,0,1782,0,3432],491400,[0,0,0,0,0,0,85800,0,0,0,0,0,42900]⟩)
                else (if state = 0 then ⟨false,18018,900900,[0,0,0,0,0,0,0,0,0,32032,33462,0,24882,0,24882,12012,14157,0,10582,0,7722,0,5382,0,0,0,1782,0,3432],450450,[]⟩ else if state = 1 then ⟨false,2702700,156756600,[0,0,0,0,0,0,0,0,0,6006000,6254820,0,0,0,4761900,2522520,2895750,0,0,0,1776060,0,1368900,0,0,432432,742500,200200,1029600,0,283140,0,96525],78378300,[0,0,0,0,0,0,14929200]⟩ else ⟨false,96525,5405400,[0,0,0,0,0,0,0,0,0,203775,212355,0,0,0,160875,83655,96525,0,0,0,57915,0,43875,0,0,11583,22275,3575,32175,0,6435],2702700,[0,0,0,0,0,0,514800,0,0,0,0,0,257400]⟩))))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,16128,676039,[0,0,0,0,0,0,0,0,0,15232,16128,0,10752,0,6912,2688,4032,0,1792],393799,[]⟩ else if state = 1 then ⟨false,16128,676039,[0,0,0,0,0,0,0,0,0,15232,16128,0,0,0,6912,2688,4032],393799,[0,0,0,0,0,0,53760]⟩ else ⟨false,16128,676039,[0,0,0,0,0,0,0,0,0,15232,16128,0,0,0,6912,2688,4032],393799,[0,0,0,0,0,0,53760,0,0,0,0,0,26880]⟩)
                else (if state = 0 then ⟨false,8064,323323,[0,0,0,0,0,0,0,0,0,7616,8064,0,5376,0,3456,1344,2016,0,896],182203,[]⟩ else if state = 1 then ⟨false,6720,323323,[0,0,0,0,0,0,0,0,0,8960,9408,0,0,0,4800,2688,3360,0,0,0,1344,0,1344],182203,[0,0,0,0,0,0,26880]⟩ else ⟨false,6720,323323,[0,0,0,0,0,0,0,0,0,8960,9408,0,0,0,4800,2688,3360,0,0,0,1344,0,1344],182203,[0,0,0,0,0,0,26880,0,0,0,0,0,13440]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,8064,320229,[0,0,0,0,0,0,0,0,0,7616,8064,0,5376,0,3456,1344,2016,0,896],179109,[]⟩ else if state = 1 then ⟨false,6720,320229,[0,0,0,0,0,0,0,0,0,8960,9408,0,0,0,4800,2688,3360,0,0,0,1344,0,1344],179109,[0,0,0,0,0,0,26880]⟩ else ⟨false,8064,320229,[0,0,0,0,0,0,0,0,0,7616,8064,0,0,0,3456,1344,2016],179109,[0,0,0,0,0,0,26880,0,0,0,0,0,13440]⟩)
                else (if state = 0 then ⟨false,3360,153153,[0,0,0,0,0,0,0,0,0,4480,4704,0,3360,0,2400,1344,1680,0,1120,0,672,0,672],82593,[]⟩ else if state = 1 then ⟨false,3360,153153,[0,0,0,0,0,0,0,0,0,4480,4704,0,0,0,2400,1344,1680,0,0,0,672,0,672],82593,[0,0,0,0,0,0,13440]⟩ else ⟨false,3360,153153,[0,0,0,0,0,0,0,0,0,4480,4704,0,0,0,2400,1344,1680,0,0,0,672,0,672],82593,[0,0,0,0,0,0,13440,0,0,0,0,0,6720]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,840,39767,[0,0,0,0,0,0,0,0,0,1120,1176,0,840,0,600,336,420,0,280,0,168,0,168],22127,[]⟩ else if state = 1 then ⟨false,840,39767,[0,0,0,0,0,0,0,0,0,1120,1176,0,0,0,600,336,420,0,0,0,168,0,168],22127,[0,0,0,0,0,0,3360]⟩ else ⟨false,1008,39767,[0,0,0,0,0,0,0,0,0,952,1008,0,0,0,432,168,252],22127,[0,0,0,0,0,0,3360,0,0,0,0,0,1680]⟩)
                else (if state = 0 then ⟨false,420,19019,[0,0,0,0,0,0,0,0,0,560,588,0,420,0,300,168,210,0,140,0,84,0,84],10199,[]⟩ else if state = 1 then ⟨false,360,19019,[0,0,0,0,0,0,0,0,0,620,648,0,0,0,360,228,270,0,0,0,144,60,144,0,0,0,60],10199,[0,0,0,0,0,0,1680]⟩ else ⟨false,420,19019,[0,0,0,0,0,0,0,0,0,560,588,0,0,0,300,168,210,0,0,0,84,0,84],10199,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,420,18837,[0,0,0,0,0,0,0,0,0,560,588,0,420,0,300,168,210,0,140,0,84,0,84],10017,[]⟩ else if state = 1 then ⟨false,420,18837,[0,0,0,0,0,0,0,0,0,560,588,0,0,0,300,168,210,0,0,0,84,0,84],10017,[0,0,0,0,0,0,1680]⟩ else ⟨false,420,18837,[0,0,0,0,0,0,0,0,0,560,588,0,0,0,300,168,210,0,0,0,84,0,84],10017,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩)
                else (if state = 0 then ⟨false,210,9009,[0,0,0,0,0,0,0,0,0,280,294,0,210,0,150,84,105,0,70,0,42,0,42],4599,[]⟩ else if state = 1 then ⟨false,180,9009,[0,0,0,0,0,0,0,0,0,310,324,0,0,0,180,114,135,0,0,0,72,30,72,0,0,0,30],4599,[0,0,0,0,0,0,840]⟩ else ⟨false,210,9009,[0,0,0,0,0,0,0,0,0,280,294,0,0,0,150,84,105,0,0,0,42,0,42],4599,[0,0,0,0,0,0,840,0,0,0,0,0,420]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,3360,156009,[0,0,0,0,0,0,0,0,0,4480,4704,0,3360,0,2400,1344,1680,0,1120,0,672,0,672],85449,[]⟩ else if state = 1 then ⟨false,40320,2028117,[0,0,0,0,0,0,0,0,0,61600,64512,0,0,0,34560,20832,25200,0,0,0,12096,3360,12096],1110837,[0,0,0,0,0,0,174720]⟩ else ⟨false,4032,156009,[0,0,0,0,0,0,0,0,0,3808,4032,0,0,0,1728,672,1008],85449,[0,0,0,0,0,0,13440,0,0,0,0,0,6720]⟩)
                else (if state = 0 then ⟨false,20160,969969,[0,0,0,0,0,0,0,0,0,30800,32256,0,23520,0,17280,10416,12600,0,8960,0,6048,1680,6048],511329,[]⟩ else if state = 1 then ⟨false,20160,969969,[0,0,0,0,0,0,0,0,0,30800,32256,0,0,0,17280,10416,12600,0,0,0,6048,1680,6048],511329,[0,0,0,0,0,0,87360]⟩ else ⟨false,20160,969969,[0,0,0,0,0,0,0,0,0,30800,32256,0,0,0,17280,10416,12600,0,0,0,6048,1680,6048],511329,[0,0,0,0,0,0,87360,0,0,0,0,0,43680]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,1680,73899,[0,0,0,0,0,0,0,0,0,2240,2352,0,1680,0,1200,672,840,0,560,0,336,0,336],38619,[]⟩ else if state = 1 then ⟨false,20160,960687,[0,0,0,0,0,0,0,0,0,30800,32256,0,0,0,17280,10416,12600,0,0,0,6048,1680,6048],502047,[0,0,0,0,0,0,87360]⟩ else ⟨false,1680,73899,[0,0,0,0,0,0,0,0,0,2240,2352,0,0,0,1200,672,840,0,0,0,336,0,336],38619,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩)
                else (if state = 0 then ⟨false,9360,459459,[0,0,0,0,0,0,0,0,0,16120,16848,0,12480,0,9360,5928,7020,0,5200,0,3744,1560,3744,0,0,0,720],230139,[]⟩ else if state = 1 then ⟨false,45864,2297295,[0,0,0,0,0,0,0,0,0,81536,85176,0,0,0,47736,30576,36036,0,0,0,19656,8736,19656,0,0,0,4536,0,936],1150695,[0,0,0,0,0,0,218400]⟩ else ⟨false,10080,459459,[0,0,0,0,0,0,0,0,0,15400,16128,0,0,0,8640,5208,6300,0,0,0,3024,840,3024],230139,[0,0,0,0,0,0,43680,0,0,0,0,0,21840]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,210,9177,[0,0,0,0,0,0,0,0,0,280,294,0,210,0,150,84,105,0,70,0,42,0,42],4767,[]⟩ else if state = 1 then ⟨false,2340,119301,[0,0,0,0,0,0,0,0,0,4030,4212,0,0,0,2340,1482,1755,0,0,0,936,390,936,0,0,0,180],61971,[0,0,0,0,0,0,10920]⟩ else ⟨false,210,9177,[0,0,0,0,0,0,0,0,0,280,294,0,0,0,150,84,105,0,0,0,42,0,42],4767,[0,0,0,0,0,0,840,0,0,0,0,0,420]⟩)
                else (if state = 0 then ⟨false,2520,114114,[0,0,0,0,0,0,0,0,0,3850,4032,0,2940,0,2160,1302,1575,0,1120,0,756,210,756],56784,[]⟩ else if state = 1 then ⟨false,11466,570570,[0,0,0,0,0,0,0,0,0,20384,21294,0,0,0,11934,7644,9009,0,0,0,4914,2184,4914,0,0,0,1134,0,234],283920,[0,0,0,0,0,0,54600]⟩ else ⟨false,2340,114114,[0,0,0,0,0,0,0,0,0,4030,4212,0,0,0,2340,1482,1755,0,0,0,936,390,936,0,0,0,180],56784,[0,0,0,0,0,0,10920,0,0,0,0,0,5460]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2340,113022,[0,0,0,0,0,0,0,0,0,4030,4212,0,3120,0,2340,1482,1755,0,1300,0,936,390,936,0,0,0,180],55692,[]⟩ else if state = 1 then ⟨false,2340,113022,[0,0,0,0,0,0,0,0,0,4030,4212,0,0,0,2340,1482,1755,0,0,0,936,390,936,0,0,0,180],55692,[0,0,0,0,0,0,10920]⟩ else ⟨false,2340,113022,[0,0,0,0,0,0,0,0,0,4030,4212,0,0,0,2340,1482,1755,0,0,0,936,390,936,0,0,0,180],55692,[0,0,0,0,0,0,10920,0,0,0,0,0,5460]⟩)
                else (if state = 0 then ⟨false,2340,108108,[0,0,0,0,0,0,0,0,0,4030,4212,0,3120,0,2340,1482,1755,0,1300,0,936,390,936,0,0,0,180],50778,[]⟩ else if state = 1 then ⟨false,11466,540540,[0,0,0,0,0,0,0,0,0,20384,21294,0,0,0,11934,7644,9009,0,0,0,4914,2184,4914,0,0,0,1134,0,234],253890,[0,0,0,0,0,0,54600]⟩ else ⟨false,11466,540540,[0,0,0,0,0,0,0,0,0,20384,21294,0,0,0,11934,7644,9009,0,0,0,4914,2184,4914,0,0,0,1134,0,234],253890,[0,0,0,0,0,0,54600,0,0,0,0,0,27300]⟩)))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,80640,3380195,[0,0,0,0,0,0,0,0,0,91840,96768,0,67200,0,46080,22848,30240,0,17920,0,8064],1827875,[]⟩ else if state = 1 then ⟨false,73920,3380195,[0,0,0,0,0,0,0,0,0,98560,103488,0,0,0,52800,29568,36960,0,0,0,14784,0,6720],1827875,[0,0,0,0,0,0,295680]⟩ else ⟨false,80640,3380195,[0,0,0,0,0,0,0,0,0,91840,96768,0,0,0,46080,22848,30240,0,0,0,8064],1827875,[0,0,0,0,0,0,295680,0,0,0,0,0,147840]⟩)
                else (if state = 0 then ⟨false,36960,1616615,[0,0,0,0,0,0,0,0,0,49280,51744,0,36960,0,26400,14784,18480,0,12320,0,7392,0,3360],840455,[]⟩ else if state = 1 then ⟨false,31680,1616615,[0,0,0,0,0,0,0,0,0,54560,57024,0,0,0,31680,20064,23760,0,0,0,12672,5280,8640,0,0,0,5280],840455,[0,0,0,0,0,0,147840]⟩ else ⟨false,36960,1616615,[0,0,0,0,0,0,0,0,0,49280,51744,0,0,0,26400,14784,18480,0,0,0,7392,0,3360],840455,[0,0,0,0,0,0,147840,0,0,0,0,0,73920]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,36960,1601145,[0,0,0,0,0,0,0,0,0,49280,51744,0,36960,0,26400,14784,18480,0,12320,0,7392,0,3360],824985,[]⟩ else if state = 1 then ⟨false,31680,1601145,[0,0,0,0,0,0,0,0,0,54560,57024,0,0,0,31680,20064,23760,0,0,0,12672,5280,8640,0,0,0,5280],824985,[0,0,0,0,0,0,147840]⟩ else ⟨false,36960,1601145,[0,0,0,0,0,0,0,0,0,49280,51744,0,0,0,26400,14784,18480,0,0,0,7392,0,3360],824985,[0,0,0,0,0,0,147840,0,0,0,0,0,73920]⟩)
                else (if state = 0 then ⟨false,15840,765765,[0,0,0,0,0,0,0,0,0,27280,28512,0,21120,0,15840,10032,11880,0,8800,0,6336,2640,4320,0,0,0,2640],377685,[]⟩ else if state = 1 then ⟨false,15840,765765,[0,0,0,0,0,0,0,0,0,27280,28512,0,0,0,15840,10032,11880,0,0,0,6336,2640,4320,0,0,0,2640],377685,[0,0,0,0,0,0,73920]⟩ else ⟨false,15840,765765,[0,0,0,0,0,0,0,0,0,27280,28512,0,0,0,15840,10032,11880,0,0,0,6336,2640,4320,0,0,0,2640],377685,[0,0,0,0,0,0,73920,0,0,0,0,0,36960]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,4620,198835,[0,0,0,0,0,0,0,0,0,6160,6468,0,4620,0,3300,1848,2310,0,1540,0,924,0,420],101815,[]⟩ else if state = 1 then ⟨false,3960,198835,[0,0,0,0,0,0,0,0,0,6820,7128,0,0,0,3960,2508,2970,0,0,0,1584,660,1080,0,0,0,660],101815,[0,0,0,0,0,0,18480]⟩ else ⟨false,4620,198835,[0,0,0,0,0,0,0,0,0,6160,6468,0,0,0,3300,1848,2310,0,0,0,924,0,420],101815,[0,0,0,0,0,0,18480,0,0,0,0,0,9240]⟩)
                else (if state = 0 then ⟨false,1980,95095,[0,0,0,0,0,0,0,0,0,3410,3564,0,2640,0,1980,1254,1485,0,1100,0,792,330,540,0,0,0,330],46585,[]⟩ else if state = 1 then ⟨false,1980,95095,[0,0,0,0,0,0,0,0,0,3410,3564,0,0,0,1980,1254,1485,0,0,0,792,330,540,0,0,0,330],46585,[0,0,0,0,0,0,9240]⟩ else ⟨false,1980,95095,[0,0,0,0,0,0,0,0,0,3410,3564,0,0,0,1980,1254,1485,0,0,0,792,330,540,0,0,0,330],46585,[0,0,0,0,0,0,9240,0,0,0,0,0,4620]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,2310,94185,[0,0,0,0,0,0,0,0,0,3080,3234,0,2310,0,1650,924,1155,0,770,0,462,0,210],45675,[]⟩ else if state = 1 then ⟨false,1980,94185,[0,0,0,0,0,0,0,0,0,3410,3564,0,0,0,1980,1254,1485,0,0,0,792,330,540,0,0,0,330],45675,[0,0,0,0,0,0,9240]⟩ else ⟨false,2310,94185,[0,0,0,0,0,0,0,0,0,3080,3234,0,0,0,1650,924,1155,0,0,0,462,0,210],45675,[0,0,0,0,0,0,9240,0,0,0,0,0,4620]⟩)
                else (if state = 0 then ⟨false,1980,90090,[0,0,0,0,0,0,0,0,0,3410,3564,0,2640,0,1980,1254,1485,0,1100,0,792,330,540,0,0,0,330],41580,[]⟩ else if state = 1 then ⟨false,51975,2702700,[0,0,0,0,0,0,0,0,0,109725,114345,0,0,0,66825,45045,51975,0,0,0,31185,17325,23625,0,0,6237,17325,1925,7425,0,3465],1247400,[0,0,0,0,0,0,277200]⟩ else ⟨false,9702,450450,[0,0,0,0,0,0,0,0,0,17248,18018,0,0,0,10098,6468,7623,0,0,0,4158,1848,2898,0,0,0,1848,0,198],207900,[0,0,0,0,0,0,46200,0,0,0,0,0,23100]⟩))))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,18480,780045,[0,0,0,0,0,0,0,0,0,24640,25872,0,18480,0,13200,7392,9240,0,6160,0,3696,0,1680],391965,[]⟩ else if state = 1 then ⟨false,205920,10140585,[0,0,0,0,0,0,0,0,0,354640,370656,0,0,0,205920,130416,154440,0,0,0,82368,34320,56160,0,0,0,15840],5095545,[0,0,0,0,0,0,960960]⟩ else ⟨false,18480,780045,[0,0,0,0,0,0,0,0,0,24640,25872,0,0,0,13200,7392,9240,0,0,0,3696,0,1680],391965,[0,0,0,0,0,0,73920,0,0,0,0,0,36960]⟩)
                else (if state = 0 then ⟨false,102960,4849845,[0,0,0,0,0,0,0,0,0,177320,185328,0,137280,0,102960,65208,77220,0,57200,0,41184,17160,28080,0,0,0,7920],2327325,[]⟩ else if state = 1 then ⟨false,504504,24249225,[0,0,0,0,0,0,0,0,0,896896,936936,0,0,0,525096,336336,396396,0,0,0,216216,96096,150696,0,0,0,49896,0,10296],11636625,[0,0,0,0,0,0,2402400]⟩ else ⟨false,110880,4849845,[0,0,0,0,0,0,0,0,0,169400,177408,0,0,0,95040,57288,69300,0,0,0,33264,9240,20160],2327325,[0,0,0,0,0,0,480480,0,0,0,0,0,240240]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,102960,4803435,[0,0,0,0,0,0,0,0,0,177320,185328,0,137280,0,102960,65208,77220,0,57200,0,41184,17160,28080,0,0,0,7920],2280915,[]⟩ else if state = 1 then ⟨false,504504,24017175,[0,0,0,0,0,0,0,0,0,896896,936936,0,0,0,525096,336336,396396,0,0,0,216216,96096,150696,0,0,0,49896,0,10296],11404575,[0,0,0,0,0,0,2402400]⟩ else ⟨false,102960,4803435,[0,0,0,0,0,0,0,0,0,177320,185328,0,0,0,102960,65208,77220,0,0,0,41184,17160,28080,0,0,0,7920],2280915,[0,0,0,0,0,0,480480,0,0,0,0,0,240240]⟩)
                else (if state = 0 then ⟨false,51480,2297295,[0,0,0,0,0,0,0,0,0,88660,92664,0,68640,0,51480,32604,38610,0,28600,0,20592,8580,14040,0,0,0,3960],1036035,[]⟩ else if state = 1 then ⟨false,252252,11486475,[0,0,0,0,0,0,0,0,0,448448,468468,0,0,0,262548,168168,198198,0,0,0,108108,48048,75348,0,0,0,24948,0,5148],5180175,[0,0,0,0,0,0,1201200]⟩ else ⟨false,51480,2297295,[0,0,0,0,0,0,0,0,0,88660,92664,0,0,0,51480,32604,38610,0,0,0,20592,8580,14040,0,0,0,3960],1036035,[0,0,0,0,0,0,240240,0,0,0,0,0,120120]⟩)))
            else (if 19 ∈ P then
                (if 23 ∈ P then
                  (if state = 0 then ⟨false,27720,1193010,[0,0,0,0,0,0,0,0,0,42350,44352,0,32340,0,23760,14322,17325,0,12320,0,8316,2310,5040],562380,[]⟩ else if state = 1 then ⟨false,25740,1193010,[0,0,0,0,0,0,0,0,0,44330,46332,0,0,0,25740,16302,19305,0,0,0,10296,4290,7020,0,0,0,1980],562380,[0,0,0,0,0,0,120120]⟩ else ⟨false,25740,1193010,[0,0,0,0,0,0,0,0,0,44330,46332,0,0,0,25740,16302,19305,0,0,0,10296,4290,7020,0,0,0,1980],562380,[0,0,0,0,0,0,120120,0,0,0,0,0,60060]⟩)
                else (if state = 0 then ⟨false,126126,5705700,[0,0,0,0,0,0,0,0,0,224224,234234,0,174174,0,131274,84084,99099,0,74074,0,54054,24024,37674,0,0,0,12474,0,2574],2552550,[]⟩ else if state = 1 then ⟨false,675675,34234200,[0,0,0,0,0,0,0,0,0,1426425,1486485,0,0,0,868725,585585,675675,0,0,0,405405,225225,307125,0,0,81081,155925,25025,96525,0,45045],15315300,[0,0,0,0,0,0,3603600]⟩ else ⟨false,126126,5705700,[0,0,0,0,0,0,0,0,0,224224,234234,0,0,0,131274,84084,99099,0,0,0,54054,24024,37674,0,0,0,12474,0,2574],2552550,[0,0,0,0,0,0,600600,0,0,0,0,0,300300]⟩))
              else (if 23 ∈ P then
                  (if state = 0 then ⟨false,126126,5651100,[0,0,0,0,0,0,0,0,0,224224,234234,0,174174,0,131274,84084,99099,0,74074,0,54054,24024,37674,0,0,0,12474,0,2574],2497950,[]⟩ else if state = 1 then ⟨false,126126,5651100,[0,0,0,0,0,0,0,0,0,224224,234234,0,0,0,131274,84084,99099,0,0,0,54054,24024,37674,0,0,0,12474,0,2574],2497950,[0,0,0,0,0,0,600600]⟩ else ⟨false,126126,5651100,[0,0,0,0,0,0,0,0,0,224224,234234,0,0,0,131274,84084,99099,0,0,0,54054,24024,37674,0,0,0,12474,0,2574],2497950,[0,0,0,0,0,0,600600,0,0,0,0,0,300300]⟩)
                else (if state = 0 then ⟨false,675675,32432400,[0,0,0,0,0,0,0,0,0,1426425,1486485,0,1126125,0,868725,585585,675675,0,525525,0,405405,225225,307125,0,0,81081,155925,25025,96525,0,45045],13513500,[]⟩ else if state = 1 then ⟨false,18918900,940539600,[0,0,0,0,0,0,0,0,0,42042000,43783740,0,0,0,25868700,17657640,20270250,0,0,0,12432420,7207200,9582300,0,0,3027024,5197500,1401400,3474900,0,1981980,0,675675],391891500,[0,0,0,0,0,0,104504400]⟩ else ⟨false,126126,5405400,[0,0,0,0,0,0,0,0,0,224224,234234,0,0,0,131274,84084,99099,0,0,0,54054,24024,37674,0,0,0,12474,0,2574],2252250,[0,0,0,0,0,0,525525,0,0,0,0,0,300300]⟩))))))))

  let integerCase_8_9 (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    (if 5 ∈ P then
      (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,40320,1616615,[0,0,0,0,0,0,0,0,0,0,33408,0,28800,0,21120,8064,5760,0,5760],971495,[]⟩ else if state = 1 then ⟨false,36864,1616615,[0,0,0,0,0,0,0,0,0,0,36864,0,0,0,24576,11520,9216,0,9216,0,0,3456],971495,[0,0,0,0,0,0,138240]⟩ else ⟨false,46080,1616615,[0,0,0,0,0,0,0,0,0,0,27648,0,0,0,15360,2304],971495,[0,0,0,0,0,0,138240,0,0,0,0,0,69120]⟩)
              else (if state = 0 then ⟨false,6144,255255,[0,0,0,0,0,0,0,0,0,0,6144,0,5376,0,4096,1920,1536,0,1536,0,0,576],147735,[]⟩ else if state = 1 then ⟨false,6144,255255,[0,0,0,0,0,0,0,0,0,0,6144,0,0,0,4096,1920,1536,0,1536,0,0,576],147735,[0,0,0,0,0,0,23040]⟩ else ⟨false,6720,255255,[0,0,0,0,0,0,0,0,0,0,5568,0,0,0,3520,1344,960,0,960],147735,[0,0,0,0,0,0,23040,0,0,0,0,0,11520]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,2304,95095,[0,0,0,0,0,0,0,0,0,0,2304,0,2016,0,1536,720,576,0,576,0,0,216],54775,[]⟩ else if state = 1 then ⟨false,2304,95095,[0,0,0,0,0,0,0,0,0,0,2304,0,0,0,1536,720,576,0,576,0,0,216],54775,[0,0,0,0,0,0,8640]⟩ else ⟨false,2520,95095,[0,0,0,0,0,0,0,0,0,0,2088,0,0,0,1320,504,360,0,360],54775,[0,0,0,0,0,0,8640,0,0,0,0,0,4320]⟩)
              else (if state = 0 then ⟨false,384,15015,[0,0,0,0,0,0,0,0,0,0,384,0,336,0,256,120,96,0,96,0,0,36],8295,[]⟩ else if state = 1 then ⟨false,384,15015,[0,0,0,0,0,0,0,0,0,0,384,0,0,0,256,120,96,0,96,0,0,36],8295,[0,0,0,0,0,0,1440]⟩ else ⟨false,384,15015,[0,0,0,0,0,0,0,0,0,0,384,0,0,0,256,120,96,0,96,0,0,36],8295,[0,0,0,0,0,0,1440,0,0,0,0,0,720]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,3072,124355,[0,0,0,0,0,0,0,0,0,0,3072,0,2688,0,2048,960,768,0,768,0,0,288],70595,[]⟩ else if state = 1 then ⟨false,3072,124355,[0,0,0,0,0,0,0,0,0,0,3072,0,0,0,2048,960,768,0,768,0,0,288],70595,[0,0,0,0,0,0,11520]⟩ else ⟨false,3360,124355,[0,0,0,0,0,0,0,0,0,0,2784,0,0,0,1760,672,480,0,480],70595,[0,0,0,0,0,0,11520,0,0,0,0,0,5760]⟩)
              else (if state = 0 then ⟨false,1536,58905,[0,0,0,0,0,0,0,0,0,0,1536,0,1344,0,1024,480,384,0,384,0,0,144],32025,[]⟩ else if state = 1 then ⟨false,1536,58905,[0,0,0,0,0,0,0,0,0,0,1536,0,0,0,1024,480,384,0,384,0,0,144],32025,[0,0,0,0,0,0,5760]⟩ else ⟨false,1536,58905,[0,0,0,0,0,0,0,0,0,0,1536,0,0,0,1024,480,384,0,384,0,0,144],32025,[0,0,0,0,0,0,5760,0,0,0,0,0,2880]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,180,7315,[0,0,0,0,0,0,0,0,0,0,204,0,180,0,140,72,60,0,60,0,12,30,12],3955,[]⟩ else if state = 1 then ⟨false,180,7315,[0,0,0,0,0,0,0,0,0,0,204,0,0,0,140,72,60,0,60,0,12,30,12],3955,[0,0,0,0,0,0,720]⟩ else ⟨false,192,7315,[0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,60,48,0,48,0,0,18],3955,[0,0,0,0,0,0,720,0,0,0,0,0,360]⟩)
              else (if state = 0 then ⟨false,90,3465,[0,0,0,0,0,0,0,0,0,0,102,0,90,0,70,36,30,0,30,0,6,15,6],1785,[]⟩ else if state = 1 then ⟨false,90,3465,[0,0,0,0,0,0,0,0,0,0,102,0,0,0,70,36,30,0,30,0,6,15,6],1785,[0,0,0,0,0,0,360]⟩ else ⟨false,90,3465,[0,0,0,0,0,0,0,0,0,0,102,0,0,0,70,36,30,0,30,0,6,15,6],1785,[0,0,0,0,0,0,360,0,0,0,0,0,180]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,18432,734825,[0,0,0,0,0,0,0,0,0,0,18432,0,16128,0,12288,5760,4608,0,4608,0,0,1728],412265,[]⟩ else if state = 1 then ⟨false,17280,734825,[0,0,0,0,0,0,0,0,0,0,19584,0,0,0,13440,6912,5760,0,5760,0,1152,2880],412265,[0,0,0,0,0,0,69120]⟩ else ⟨false,20160,734825,[0,0,0,0,0,0,0,0,0,0,16704,0,0,0,10560,4032,2880,0,2880],412265,[0,0,0,0,0,0,69120,0,0,0,0,0,34560]⟩)
              else (if state = 0 then ⟨false,30720,1276275,[0,0,0,0,0,0,0,0,0,0,36864,0,32640,0,25600,13632,11520,0,11520,0,3072,6240,0,0,960],684915,[]⟩ else if state = 1 then ⟨false,2880,116025,[0,0,0,0,0,0,0,0,0,0,3264,0,0,0,2240,1152,960,0,960,0,192,480],62265,[0,0,0,0,0,0,11520]⟩ else ⟨false,3072,116025,[0,0,0,0,0,0,0,0,0,0,3072,0,0,0,2048,960,768,0,768,0,0,288],62265,[0,0,0,0,0,0,11520,0,0,0,0,0,5760]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,11520,475475,[0,0,0,0,0,0,0,0,0,0,13824,0,12240,0,9600,5112,4320,0,4320,0,1152,2340,0,0,360],253715,[]⟩ else if state = 1 then ⟨false,11520,475475,[0,0,0,0,0,0,0,0,0,0,13824,0,0,0,9600,5112,4320,0,4320,0,1152,2340,0,0,360],253715,[0,0,0,0,0,0,47520]⟩ else ⟨false,1152,43225,[0,0,0,0,0,0,0,0,0,0,1152,0,0,0,768,360,288,0,288,0,0,108],23065,[0,0,0,0,0,0,4320,0,0,0,0,0,2160]⟩)
              else (if state = 0 then ⟨false,1760,75075,[0,0,0,0,0,0,0,0,0,0,2464,0,2200,0,1760,1012,880,0,880,0,352,550,160,0,220],38115,[]⟩ else if state = 1 then ⟨false,1760,75075,[0,0,0,0,0,0,0,0,0,0,2464,0,0,0,1760,1012,880,0,880,0,352,550,160,0,220],38115,[0,0,0,0,0,0,7920]⟩ else ⟨false,180,6825,[0,0,0,0,0,0,0,0,0,0,204,0,0,0,140,72,60,0,60,0,12,30],3465,[0,0,0,0,0,0,720,0,0,0,0,0,360]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,15360,621775,[0,0,0,0,0,0,0,0,0,0,18432,0,16320,0,12800,6816,5760,0,5760,0,1536,3120,0,0,480],326095,[]⟩ else if state = 1 then ⟨false,15360,621775,[0,0,0,0,0,0,0,0,0,0,18432,0,0,0,12800,6816,5760,0,5760,0,1536,3120,0,0,480],326095,[0,0,0,0,0,0,63360]⟩ else ⟨false,1440,56525,[0,0,0,0,0,0,0,0,0,0,1632,0,0,0,1120,576,480,0,480,0,96,240],29645,[0,0,0,0,0,0,5760,0,0,0,0,0,2880]⟩)
              else (if state = 0 then ⟨false,7680,294525,[0,0,0,0,0,0,0,0,0,0,9216,0,8160,0,6400,3408,2880,0,2880,0,768,1560,0,0,240],146685,[]⟩ else if state = 1 then ⟨false,7680,294525,[0,0,0,0,0,0,0,0,0,0,9216,0,0,0,6400,3408,2880,0,2880,0,768,1560,0,0,240],146685,[0,0,0,0,0,0,31680]⟩ else ⟨false,7680,294525,[0,0,0,0,0,0,0,0,0,0,9216,0,0,0,6400,3408,2880,0,2880,0,768,1560,0,0,240],146685,[0,0,0,0,0,0,31680,0,0,0,0,0,15840]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,960,36575,[0,0,0,0,0,0,0,0,0,0,1152,0,1020,0,800,426,360,0,360,0,96,195,0,0,30],18095,[]⟩ else if state = 1 then ⟨false,960,36575,[0,0,0,0,0,0,0,0,0,0,1152,0,0,0,800,426,360,0,360,0,96,195,0,0,30],18095,[0,0,0,0,0,0,3960]⟩ else ⟨false,90,3325,[0,0,0,0,0,0,0,0,0,0,102,0,0,0,70,36,30,0,30,0,6,15],1645,[0,0,0,0,0,0,360,0,0,0,0,0,180]⟩)
              else (if state = 0 then ⟨false,10560,450450,[0,0,0,0,0,0,0,0,0,0,16896,0,15180,0,12320,7458,6600,0,6600,0,3168,4455,1920,0,2310,0,0,0,880],210210,[]⟩ else if state = 1 then ⟨false,880,34650,[0,0,0,0,0,0,0,0,0,0,1232,0,0,0,880,506,440,0,440,0,176,275,80,0,110],16170,[0,0,0,0,0,0,3960]⟩ else ⟨false,880,34650,[0,0,0,0,0,0,0,0,0,0,1232,0,0,0,880,506,440,0,440,0,176,275,80,0,110],16170,[0,0,0,0,0,0,3960,0,0,0,0,0,1980]⟩)))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,43008,1616615,[0,0,0,0,0,0,0,0,0,0,43008,0,37632,0,18432,13440,10752,0,10752],863975,[]⟩ else if state = 1 then ⟨false,43008,1616615,[0,0,0,0,0,0,0,0,0,0,43008,0,0,0,18432,13440,10752,0,10752],863975,[0,0,0,0,0,0,161280]⟩ else ⟨false,43008,1616615,[0,0,0,0,0,0,0,0,0,0,43008,0,0,0,18432,13440,10752,0,10752],863975,[0,0,0,0,0,0,161280,0,0,0,0,0,80640]⟩)
              else (if state = 0 then ⟨false,6720,255255,[0,0,0,0,0,0,0,0,0,0,7616,0,6720,0,3520,2688,2240,0,2240,0,448,0,448],129815,[]⟩ else if state = 1 then ⟨false,6720,255255,[0,0,0,0,0,0,0,0,0,0,7616,0,0,0,3520,2688,2240,0,2240,0,448,0,448],129815,[0,0,0,0,0,0,26880]⟩ else ⟨false,7168,255255,[0,0,0,0,0,0,0,0,0,0,7168,0,0,0,3072,2240,1792,0,1792],129815,[0,0,0,0,0,0,26880,0,0,0,0,0,13440]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,2520,95095,[0,0,0,0,0,0,0,0,0,0,2856,0,2520,0,1320,1008,840,0,840,0,168,0,168],48055,[]⟩ else if state = 1 then ⟨false,2520,95095,[0,0,0,0,0,0,0,0,0,0,2856,0,0,0,1320,1008,840,0,840,0,168,0,168],48055,[0,0,0,0,0,0,10080]⟩ else ⟨false,2520,95095,[0,0,0,0,0,0,0,0,0,0,2856,0,0,0,1320,1008,840,0,840,0,168,0,168],48055,[0,0,0,0,0,0,10080,0,0,0,0,0,5040]⟩)
              else (if state = 0 then ⟨false,1120,45045,[0,0,0,0,0,0,0,0,0,0,1568,0,1400,0,800,644,560,0,560,0,224,140,224,0,140],21525,[]⟩ else if state = 1 then ⟨false,1120,45045,[0,0,0,0,0,0,0,0,0,0,1568,0,0,0,800,644,560,0,560,0,224,140,224,0,140],21525,[0,0,0,0,0,0,5040]⟩ else ⟨false,420,15015,[0,0,0,0,0,0,0,0,0,0,476,0,0,0,220,168,140,0,140,0,28,0,28],7175,[0,0,0,0,0,0,1680,0,0,0,0,0,840]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,3360,124355,[0,0,0,0,0,0,0,0,0,0,3808,0,3360,0,1760,1344,1120,0,1120,0,224,0,224],61635,[]⟩ else if state = 1 then ⟨false,3360,124355,[0,0,0,0,0,0,0,0,0,0,3808,0,0,0,1760,1344,1120,0,1120,0,224,0,224],61635,[0,0,0,0,0,0,13440]⟩ else ⟨false,3360,124355,[0,0,0,0,0,0,0,0,0,0,3808,0,0,0,1760,1344,1120,0,1120,0,224,0,224],61635,[0,0,0,0,0,0,13440,0,0,0,0,0,6720]⟩)
              else (if state = 0 then ⟨false,1680,58905,[0,0,0,0,0,0,0,0,0,0,1904,0,1680,0,880,672,560,0,560,0,112,0,112],27545,[]⟩ else if state = 1 then ⟨false,1680,58905,[0,0,0,0,0,0,0,0,0,0,1904,0,0,0,880,672,560,0,560,0,112,0,112],27545,[0,0,0,0,0,0,6720]⟩ else ⟨false,1680,58905,[0,0,0,0,0,0,0,0,0,0,1904,0,0,0,880,672,560,0,560,0,112,0,112],27545,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,210,7315,[0,0,0,0,0,0,0,0,0,0,238,0,210,0,110,84,70,0,70,0,14,0,14],3395,[]⟩ else if state = 1 then ⟨false,210,7315,[0,0,0,0,0,0,0,0,0,0,238,0,0,0,110,84,70,0,70,0,14,0,14],3395,[0,0,0,0,0,0,840]⟩ else ⟨false,210,7315,[0,0,0,0,0,0,0,0,0,0,238,0,0,0,110,84,70,0,70,0,14,0,14],3395,[0,0,0,0,0,0,840,0,0,0,0,0,420]⟩)
              else (if state = 0 then ⟨false,25480,1036035,[0,0,0,0,0,0,0,0,0,0,41496,0,37310,0,22360,18473,16380,0,16380,0,8008,5915,8008,0,5915,0,280],449995,[]⟩ else if state = 1 then ⟨false,25480,1036035,[0,0,0,0,0,0,0,0,0,0,41496,0,0,0,22360,18473,16380,0,16380,0,8008,5915,8008,0,5915,0,280],449995,[0,0,0,0,0,0,125580]⟩ else ⟨false,105,3465,[0,0,0,0,0,0,0,0,0,0,119,0,0,0,55,42,35,0,35,0,7,0,7],1505,[0,0,0,0,0,0,420,0,0,0,0,0,210]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,215040,8083075,[0,0,0,0,0,0,0,0,0,0,258048,0,228480,0,122880,95424,80640,0,80640,0,21504,6720,0,0,6720],3943555,[]⟩ else if state = 1 then ⟨false,215040,8083075,[0,0,0,0,0,0,0,0,0,0,258048,0,0,0,122880,95424,80640,0,80640,0,21504,6720,0,0,6720],3943555,[0,0,0,0,0,0,887040]⟩ else ⟨false,20160,734825,[0,0,0,0,0,0,0,0,0,0,22848,0,0,0,10560,8064,6720,0,6720,0,1344],358505,[0,0,0,0,0,0,80640,0,0,0,0,0,40320]⟩)
              else (if state = 0 then ⟨false,98560,3828825,[0,0,0,0,0,0,0,0,0,0,137984,0,123200,0,70400,56672,49280,0,49280,0,19712,12320,8960,0,12320],1759065,[]⟩ else if state = 1 then ⟨false,98560,3828825,[0,0,0,0,0,0,0,0,0,0,137984,0,0,0,70400,56672,49280,0,49280,0,19712,12320,8960,0,12320],1759065,[0,0,0,0,0,0,443520]⟩ else ⟨false,3360,116025,[0,0,0,0,0,0,0,0,0,0,3808,0,0,0,1760,1344,1120,0,1120,0,224],53305,[0,0,0,0,0,0,13440,0,0,0,0,0,6720]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,12320,475475,[0,0,0,0,0,0,0,0,0,0,17248,0,15400,0,8800,7084,6160,0,6160,0,2464,1540,1120,0,1540],216755,[]⟩ else if state = 1 then ⟨false,12320,475475,[0,0,0,0,0,0,0,0,0,0,17248,0,0,0,8800,7084,6160,0,6160,0,2464,1540,1120,0,1540],216755,[0,0,0,0,0,0,55440]⟩ else ⟨false,1260,43225,[0,0,0,0,0,0,0,0,0,0,1428,0,0,0,660,504,420,0,420,0,84],19705,[0,0,0,0,0,0,5040,0,0,0,0,0,2520]⟩)
              else (if state = 0 then ⟨false,6160,225225,[0,0,0,0,0,0,0,0,0,0,8624,0,7700,0,4400,3542,3080,0,3080,0,1232,770,560,0,770],95865,[]⟩ else if state = 1 then ⟨false,6160,225225,[0,0,0,0,0,0,0,0,0,0,8624,0,0,0,4400,3542,3080,0,3080,0,1232,770,560,0,770],95865,[0,0,0,0,0,0,27720]⟩ else ⟨false,6160,225225,[0,0,0,0,0,0,0,0,0,0,8624,0,0,0,4400,3542,3080,0,3080,0,1232,770,560,0,770],95865,[0,0,0,0,0,0,27720,0,0,0,0,0,13860]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,197120,8083075,[0,0,0,0,0,0,0,0,0,0,315392,0,283360,0,168960,139216,123200,0,123200,0,59136,43120,35840,0,43120],3598595,[]⟩ else if state = 1 then ⟨false,17920,621775,[0,0,0,0,0,0,0,0,0,0,21504,0,0,0,10240,7952,6720,0,6720,0,1792,560,0,0,560],276815,[0,0,0,0,0,0,73920]⟩ else ⟨false,1680,56525,[0,0,0,0,0,0,0,0,0,0,1904,0,0,0,880,672,560,0,560,0,112],25165,[0,0,0,0,0,0,6720,0,0,0,0,0,3360]⟩)
              else (if state = 0 then ⟨false,98560,3828825,[0,0,0,0,0,0,0,0,0,0,157696,0,141680,0,84480,69608,61600,0,61600,0,29568,21560,17920,0,21560],1586585,[]⟩ else if state = 1 then ⟨false,98560,3828825,[0,0,0,0,0,0,0,0,0,0,157696,0,0,0,84480,69608,61600,0,61600,0,29568,21560,17920,0,21560],1586585,[0,0,0,0,0,0,480480]⟩ else ⟨false,98560,3828825,[0,0,0,0,0,0,0,0,0,0,157696,0,0,0,84480,69608,61600,0,61600,0,29568,21560,17920,0,21560],1586585,[0,0,0,0,0,0,480480,0,0,0,0,0,240240]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,12320,475475,[0,0,0,0,0,0,0,0,0,0,19712,0,17710,0,10560,8701,7700,0,7700,0,3696,2695,2240,0,2695],195195,[]⟩ else if state = 1 then ⟨false,12320,475475,[0,0,0,0,0,0,0,0,0,0,19712,0,0,0,10560,8701,7700,0,7700,0,3696,2695,2240,0,2695],195195,[0,0,0,0,0,0,60060]⟩ else ⟨false,1120,36575,[0,0,0,0,0,0,0,0,0,0,1344,0,0,0,640,497,420,0,420,0,112,35,0,0,35],15015,[0,0,0,0,0,0,4620,0,0,0,0,0,2310]⟩)
              else (if state = 0 then ⟨false,276276,10360350,[0,0,0,0,0,0,0,0,0,0,460460,0,414414,0,249964,207207,184184,0,184184,0,92092,69069,58604,4004,69069,0,7084],3913910,[]⟩ else if state = 1 then ⟨false,276276,10360350,[0,0,0,0,0,0,0,0,0,0,460460,0,0,0,249964,207207,184184,0,184184,0,92092,69069,58604,4004,69069,0,7084],3913910,[0,0,0,0,0,0,1381380]⟩ else ⟨false,12320,450450,[0,0,0,0,0,0,0,0,0,0,19712,0,0,0,10560,8701,7700,0,7700,0,3696,2695,2240,0,2695],170170,[0,0,0,0,0,0,60060,0,0,0,0,0,30030]⟩))))))
    else (if 7 ∈ P then
        (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,9216,323323,[0,0,0,0,0,0,0,0,0,0,9216,0,8064,0,6144,2880,2304,0,2304,0,0,864],162043,[]⟩ else if state = 1 then ⟨false,9216,323323,[0,0,0,0,0,0,0,0,0,0,9216,0,0,0,6144,2880,2304,0,2304,0,0,864],162043,[0,0,0,0,0,0,34560]⟩ else ⟨true,9600,323323,[0,0,0,0,0,0,0,0,0,0,7680,0,0,0,4800,1920,1200],150523,[0,0,0,0,0,0,0,0,21600,19200,0,0,14400]⟩)
              else (if state = 0 then ⟨false,1536,51051,[0,0,0,0,0,0,0,0,0,0,1536,0,1344,0,1024,480,384,0,384,0,0,144],24171,[]⟩ else if state = 1 then ⟨false,1536,51051,[0,0,0,0,0,0,0,0,0,0,1536,0,0,0,1024,480,384,0,384,0,0,144],24171,[0,0,0,0,0,0,5760]⟩ else ⟨true,1440,51051,[0,0,0,0,0,0,0,0,0,0,1440,0,0,0,960,480,360,0,160,0,0,160],22251,[0,0,0,0,0,0,0,0,3600,3200,0,0,2400]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,540,19019,[0,0,0,0,0,0,0,0,0,0,612,0,540,0,420,216,180,0,180,0,36,90,36],8939,[]⟩ else if state = 1 then ⟨false,540,19019,[0,0,0,0,0,0,0,0,0,0,612,0,0,0,420,216,180,0,180,0,36,90,36],8939,[0,0,0,0,0,0,2160]⟩ else ⟨true,540,19019,[0,0,0,0,0,0,0,0,0,0,540,0,0,0,360,180,135,0,60,0,0,60],8219,[0,0,0,0,0,0,0,0,1350,1200,0,0,900]⟩)
              else (if state = 0 then ⟨false,80,3003,[0,0,0,0,0,0,0,0,0,0,112,0,100,0,80,46,40,0,40,0,16,25,16,0,10],1323,[]⟩ else if state = 1 then ⟨false,80,3003,[0,0,0,0,0,0,0,0,0,0,112,0,0,0,80,46,40,0,40,0,16,25,16,0,10],1323,[0,0,0,0,0,0,360]⟩ else ⟨true,3600,138138,[0,0,0,0,0,0,0,0,0,0,4680,0,0,0,3300,1920,1575,0,1000,0,540,1000,540],55338,[0,0,0,0,0,0,0,0,10350,9200,0,0,6900]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,768,24871,[0,0,0,0,0,0,0,0,0,0,768,0,672,0,512,240,192,0,192,0,0,72],11431,[]⟩ else if state = 1 then ⟨false,720,24871,[0,0,0,0,0,0,0,0,0,0,816,0,0,0,560,288,240,0,240,0,48,120,48],11431,[0,0,0,0,0,0,2880]⟩ else ⟨true,720,24871,[0,0,0,0,0,0,0,0,0,0,720,0,0,0,480,240,180,0,80,0,0,80],10471,[0,0,0,0,0,0,0,0,1800,1600,0,0,1200]⟩)
              else (if state = 0 then ⟨false,360,11781,[0,0,0,0,0,0,0,0,0,0,408,0,360,0,280,144,120,0,120,0,24,60,24],5061,[]⟩ else if state = 1 then ⟨false,360,11781,[0,0,0,0,0,0,0,0,0,0,408,0,0,0,280,144,120,0,120,0,24,60,24],5061,[0,0,0,0,0,0,1440]⟩ else ⟨true,360,11781,[0,0,0,0,0,0,0,0,0,0,360,0,0,0,240,120,90,0,40,0,0,40],4581,[0,0,0,0,0,0,0,0,900,800,0,0,600]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,80,2926,[0,0,0,0,0,0,0,0,0,0,112,0,100,0,80,46,40,0,40,0,16,25,16,0,10],1246,[]⟩ else if state = 1 then ⟨false,80,2926,[0,0,0,0,0,0,0,0,0,0,112,0,0,0,80,46,40,0,40,0,16,25,16,0,10],1246,[0,0,0,0,0,0,360]⟩ else ⟨true,180,5852,[0,0,0,0,0,0,0,0,0,0,180,0,0,0,120,60,45,0,20,0,0,20],2252,[0,0,0,0,0,0,0,0,450,400,0,0,300]⟩)
              else (if state = 0 then ⟨false,80,2772,[0,0,0,0,0,0,0,0,0,0,112,0,100,0,80,46,40,0,40,0,16,25,16,0,10],1092,[]⟩ else if state = 1 then ⟨false,80,2772,[0,0,0,0,0,0,0,0,0,0,112,0,0,0,80,46,40,0,40,0,16,25,16,0,10],1092,[0,0,0,0,0,0,360]⟩ else ⟨true,3600,127512,[0,0,0,0,0,0,0,0,0,0,4680,0,0,0,3300,1920,1575,0,1000,0,540,1000,540],44712,[0,0,0,0,0,0,0,0,10350,9200,0,0,6900]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,46080,1616615,[0,0,0,0,0,0,0,0,0,0,55296,0,48960,0,38400,20448,17280,0,17280,0,4608,9360,0,0,1440],729575,[]⟩ else if state = 1 then ⟨false,4320,146965,[0,0,0,0,0,0,0,0,0,0,4896,0,0,0,3360,1728,1440,0,1440,0,288,720],66325,[0,0,0,0,0,0,17280]⟩ else ⟨true,864,29393,[0,0,0,0,0,0,0,0,0,0,864,0,0,0,576,288,216,0,96,0,0,96],12113,[0,0,0,0,0,0,0,0,2160,1920,0,0,1440]⟩)
              else (if state = 0 then ⟨false,7680,255255,[0,0,0,0,0,0,0,0,0,0,9216,0,8160,0,6400,3408,2880,0,2880,0,768,1560,0,0,240],107415,[]⟩ else if state = 1 then ⟨false,7680,255255,[0,0,0,0,0,0,0,0,0,0,9216,0,0,0,6400,3408,2880,0,2880,0,768,1560,0,0,240],107415,[0,0,0,0,0,0,31680]⟩ else ⟨true,31680,1174173,[0,0,0,0,0,0,0,0,0,0,41184,0,0,0,29040,16896,13860,0,8800,0,4752,8800,1440],445533,[0,0,0,0,0,0,0,0,91080,80960,0,0,60720]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,2880,95095,[0,0,0,0,0,0,0,0,0,0,3456,0,3060,0,2400,1278,1080,0,1080,0,288,585,0,0,90],39655,[]⟩ else if state = 1 then ⟨false,2880,95095,[0,0,0,0,0,0,0,0,0,0,3456,0,0,0,2400,1278,1080,0,1080,0,288,585,0,0,90],39655,[0,0,0,0,0,0,11880]⟩ else ⟨true,1080,38038,[0,0,0,0,0,0,0,0,0,0,1296,0,0,0,900,504,405,0,240,0,108,240],14278,[0,0,0,0,0,0,0,0,2970,2640,0,0,1980]⟩)
              else (if state = 0 then ⟨false,880,30030,[0,0,0,0,0,0,0,0,0,0,1232,0,1100,0,880,506,440,0,440,0,176,275,80,0,110],11550,[]⟩ else if state = 1 then ⟨false,880,30030,[0,0,0,0,0,0,0,0,0,0,1232,0,0,0,880,506,440,0,440,0,176,275,80,0,110],11550,[0,0,0,0,0,0,3960]⟩ else ⟨true,7590,276276,[0,0,0,0,0,0,0,0,0,0,10626,0,0,0,7590,4554,3795,0,2530,0,1518,2530,690,330],94116,[0,0,0,0,0,0,0,0,22770,20240,0,0,15180]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,3520,124355,[0,0,0,0,0,0,0,0,0,0,4928,0,4400,0,3520,2024,1760,0,1760,0,704,1100,320,0,440],50435,[]⟩ else if state = 1 then ⟨false,3840,124355,[0,0,0,0,0,0,0,0,0,0,4608,0,0,0,3200,1704,1440,0,1440,0,384,780,0,0,120],50435,[0,0,0,0,0,0,15840]⟩ else ⟨true,720,24871,[0,0,0,0,0,0,0,0,0,0,864,0,0,0,600,336,270,0,160,0,72,160],9031,[0,0,0,0,0,0,0,0,1980,1760,0,0,1320]⟩)
              else (if state = 0 then ⟨false,1760,58905,[0,0,0,0,0,0,0,0,0,0,2464,0,2200,0,1760,1012,880,0,880,0,352,550,160,0,220],21945,[]⟩ else if state = 1 then ⟨false,1760,58905,[0,0,0,0,0,0,0,0,0,0,2464,0,0,0,1760,1012,880,0,880,0,352,550,160,0,220],21945,[0,0,0,0,0,0,7920]⟩ else ⟨true,7920,270963,[0,0,0,0,0,0,0,0,0,0,10296,0,0,0,7260,4224,3465,0,2200,0,1188,2200,360],88803,[0,0,0,0,0,0,0,0,22770,20240,0,0,15180]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,880,29260,[0,0,0,0,0,0,0,0,0,0,1232,0,1100,0,880,506,440,0,440,0,176,275,80,0,110],10780,[]⟩ else if state = 1 then ⟨false,880,29260,[0,0,0,0,0,0,0,0,0,0,1232,0,0,0,880,506,440,0,440,0,176,275,80,0,110],10780,[0,0,0,0,0,0,3960]⟩ else ⟨true,7590,269192,[0,0,0,0,0,0,0,0,0,0,10626,0,0,0,7590,4554,3795,0,2530,0,1518,2530,690,330],87032,[0,0,0,0,0,0,0,0,22770,20240,0,0,15180]⟩)
              else (if state = 0 then ⟨false,240240,8288280,[0,0,0,0,0,0,0,0,0,0,391248,0,351780,0,286000,174174,154440,0,154440,0,75504,105105,46800,0,55770,0,2640,0,22880],2762760,[]⟩ else if state = 1 then ⟨false,240240,8288280,[0,0,0,0,0,0,0,0,0,0,391248,0,0,0,286000,174174,154440,0,154440,0,75504,105105,46800,0,55770,0,2640,0,22880],2762760,[0,0,0,0,0,0,1184040]⟩ else ⟨true,7590,255024,[0,0,0,0,0,0,0,0,0,0,10626,0,0,0,7590,4554,3795,0,2530,0,1518,2530,690,330],72864,[0,0,0,0,0,0,0,0,22770,20240,0,0,15180]⟩)))))
      else (if 11 ∈ P then
          (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,10080,323323,[0,0,0,0,0,0,0,0,0,0,11424,0,10080,0,5280,4032,3360,0,3360,0,672,0,672],135163,[]⟩ else if state = 1 then ⟨false,10080,323323,[0,0,0,0,0,0,0,0,0,0,11424,0,0,0,5280,4032,3360,0,3360,0,672,0,672],135163,[0,0,0,0,0,0,40320]⟩ else ⟨true,9600,323323,[0,0,0,0,0,0,0,0,0,0,10560,0,0,0,4800,3840,3000,0,1600,0,480,0,480],121723,[0,0,0,0,0,0,0,0,25200,22400,0,0,16800]⟩)
              else (if state = 0 then ⟨false,1680,51051,[0,0,0,0,0,0,0,0,0,0,1904,0,1680,0,880,672,560,0,560,0,112,0,112],19691,[]⟩ else if state = 1 then ⟨false,1680,51051,[0,0,0,0,0,0,0,0,0,0,1904,0,0,0,880,672,560,0,560,0,112,0,112],19691,[0,0,0,0,0,0,6720]⟩ else ⟨true,4800,153153,[0,0,0,0,0,0,0,0,0,0,5280,0,0,0,2400,1920,1500,0,800,0,240,0,240],52353,[0,0,0,0,0,0,0,0,12600,11200,0,0,8400]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,630,19019,[0,0,0,0,0,0,0,0,0,0,714,0,630,0,330,252,210,0,210,0,42,0,42],7259,[]⟩ else if state = 1 then ⟨false,630,19019,[0,0,0,0,0,0,0,0,0,0,714,0,0,0,330,252,210,0,210,0,42,0,42],7259,[0,0,0,0,0,0,2520]⟩ else ⟨true,1200,38038,[0,0,0,0,0,0,0,0,0,0,1320,0,0,0,600,480,375,0,200,0,60,0,60],12838,[0,0,0,0,0,0,0,0,3150,2800,0,0,2100]⟩)
              else (if state = 0 then ⟨false,280,9009,[0,0,0,0,0,0,0,0,0,0,392,0,350,0,200,161,140,0,140,0,56,35,56,0,35],3129,[]⟩ else if state = 1 then ⟨false,280,9009,[0,0,0,0,0,0,0,0,0,0,392,0,0,0,200,161,140,0,140,0,56,35,56,0,35],3129,[0,0,0,0,0,0,1260]⟩ else ⟨true,24150,828828,[0,0,0,0,0,0,0,0,0,0,33810,0,0,0,17250,14490,12075,0,8050,0,4830,3450,4830,1050],249228,[0,0,0,0,0,0,0,0,72450,64400,0,0,48300]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,8960,323323,[0,0,0,0,0,0,0,0,0,0,14336,0,12880,0,7680,6328,5600,0,5600,0,2688,1960,2688,0,1960],119483,[]⟩ else if state = 1 then ⟨false,8960,323323,[0,0,0,0,0,0,0,0,0,0,14336,0,0,0,7680,6328,5600,0,5600,0,2688,1960,2688,0,1960],119483,[0,0,0,0,0,0,43680]⟩ else ⟨true,50400,1716099,[0,0,0,0,0,0,0,0,0,0,65520,0,0,0,32400,26880,22050,0,14000,0,7560,4800,7560],556899,[0,0,0,0,0,0,0,0,144900,128800,0,0,96600]⟩)
              else (if state = 0 then ⟨false,4480,153153,[0,0,0,0,0,0,0,0,0,0,7168,0,6440,0,3840,3164,2800,0,2800,0,1344,980,1344,0,980],51233,[]⟩ else if state = 1 then ⟨false,4480,153153,[0,0,0,0,0,0,0,0,0,0,7168,0,0,0,3840,3164,2800,0,2800,0,1344,980,1344,0,980],51233,[0,0,0,0,0,0,21840]⟩ else ⟨true,24150,812889,[0,0,0,0,0,0,0,0,0,0,33810,0,0,0,17250,14490,12075,0,8050,0,4830,3450,4830,1050],233289,[0,0,0,0,0,0,0,0,72450,64400,0,0,48300]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,1120,38038,[0,0,0,0,0,0,0,0,0,0,1792,0,1610,0,960,791,700,0,700,0,336,245,336,0,245],12558,[]⟩ else if state = 1 then ⟨false,1120,38038,[0,0,0,0,0,0,0,0,0,0,1792,0,0,0,960,791,700,0,700,0,336,245,336,0,245],12558,[0,0,0,0,0,0,5460]⟩ else ⟨true,24150,807576,[0,0,0,0,0,0,0,0,0,0,33810,0,0,0,17250,14490,12075,0,8050,0,4830,3450,4830,1050],227976,[0,0,0,0,0,0,0,0,72450,64400,0,0,48300]⟩)
              else (if state = 0 then ⟨false,25480,828828,[0,0,0,0,0,0,0,0,0,0,41496,0,37310,0,22360,18473,16380,0,16380,0,8008,5915,8008,0,5915,0,280],242788,[]⟩ else if state = 1 then ⟨false,25480,828828,[0,0,0,0,0,0,0,0,0,0,41496,0,0,0,22360,18473,16380,0,16380,0,8008,5915,8008,0,5915,0,280],242788,[0,0,0,0,0,0,125580]⟩ else ⟨true,24150,765072,[0,0,0,0,0,0,0,0,0,0,33810,0,0,0,17250,14490,12075,0,8050,0,4830,3450,4830,1050],185472,[0,0,0,0,0,0,0,0,72450,64400,0,0,48300]⟩))))
        else (if 13 ∈ P then
            (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,53760,1616615,[0,0,0,0,0,0,0,0,0,0,64512,0,57120,0,30720,23856,20160,0,20160,0,5376,1680,0,0,1680],581735,[]⟩ else if state = 1 then ⟨false,53760,1616615,[0,0,0,0,0,0,0,0,0,0,64512,0,0,0,30720,23856,20160,0,20160,0,5376,1680,0,0,1680],581735,[0,0,0,0,0,0,221760]⟩ else ⟨true,221760,7436429,[0,0,0,0,0,0,0,0,0,0,288288,0,0,0,142560,118272,97020,0,61600,0,33264,21120,10080],2335949,[0,0,0,0,0,0,0,0,637560,566720,0,0,425040]⟩)
              else (if state = 0 then ⟨false,517440,17612595,[0,0,0,0,0,0,0,0,0,0,842688,0,757680,0,454080,375144,332640,0,332640,0,162624,120120,100800,0,120120,0,49280],5711475,[]⟩ else if state = 1 then ⟨false,517440,17612595,[0,0,0,0,0,0,0,0,0,0,842688,0,0,0,454080,375144,332640,0,332640,0,162624,120120,100800,0,120120,0,49280],5711475,[0,0,0,0,0,0,2550240]⟩ else ⟨true,110880,3522519,[0,0,0,0,0,0,0,0,0,0,144144,0,0,0,71280,59136,48510,0,30800,0,16632,10560,5040],972279,[0,0,0,0,0,0,0,0,318780,283360,0,0,212520]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,64680,2187185,[0,0,0,0,0,0,0,0,0,0,105336,0,94710,0,56760,46893,41580,0,41580,0,20328,15015,12600,0,15015,0,6160],699545,[]⟩ else if state = 1 then ⟨false,64680,2187185,[0,0,0,0,0,0,0,0,0,0,105336,0,0,0,56760,46893,41580,0,41580,0,20328,15015,12600,0,15015,0,6160],699545,[0,0,0,0,0,0,318780]⟩ else ⟨true,55440,1749748,[0,0,0,0,0,0,0,0,0,0,72072,0,0,0,35640,29568,24255,0,15400,0,8316,5280,2520],474628,[0,0,0,0,0,0,0,0,159390,141680,0,0,106260]⟩)
              else (if state = 0 then ⟨false,63756,2072070,[0,0,0,0,0,0,0,0,0,0,106260,0,95634,0,57684,47817,42504,0,42504,0,21252,15939,13524,924,15939,0,7084],584430,[]⟩ else if state = 1 then ⟨false,63756,2072070,[0,0,0,0,0,0,0,0,0,0,106260,0,0,0,57684,47817,42504,0,42504,0,21252,15939,13524,924,15939,0,7084],584430,[0,0,0,0,0,0,318780]⟩ else ⟨true,53130,1657656,[0,0,0,0,0,0,0,0,0,0,74382,0,0,0,37950,31878,26565,0,17710,0,10626,7590,4830,2310],382536,[0,0,0,0,0,0,0,0,159390,141680,0,0,106260]⟩)))
          else (if 17 ∈ P then
              (if 19 ∈ P then
                (if state = 0 then ⟨false,1121120,37182145,[0,0,0,0,0,0,0,0,0,0,1825824,0,1641640,0,983840,812812,720720,0,720720,0,352352,260260,218400,0,260260,0,12320],11396385,[]⟩ else if state = 1 then ⟨false,1121120,37182145,[0,0,0,0,0,0,0,0,0,0,1825824,0,0,0,983840,812812,720720,0,720720,0,352352,260260,218400,0,260260,0,12320],11396385,[0,0,0,0,0,0,5525520]⟩ else ⟨true,55440,1716099,[0,0,0,0,0,0,0,0,0,0,72072,0,0,0,35640,29568,24255,0,15400,0,8316,5280,2520],440979,[0,0,0,0,0,0,0,0,159390,141680,0,0,106260]⟩)
              else (if state = 0 then ⟨false,552552,17612595,[0,0,0,0,0,0,0,0,0,0,920920,0,828828,0,499928,414414,368368,0,368368,0,184184,138138,117208,8008,138138,0,14168],4719715,[]⟩ else if state = 1 then ⟨false,552552,17612595,[0,0,0,0,0,0,0,0,0,0,920920,0,0,0,499928,414414,368368,0,368368,0,184184,138138,117208,8008,138138,0,14168],4719715,[0,0,0,0,0,0,2762760]⟩ else ⟨true,53130,1625778,[0,0,0,0,0,0,0,0,0,0,74382,0,0,0,37950,31878,26565,0,17710,0,10626,7590,4830,2310],350658,[0,0,0,0,0,0,0,0,159390,141680,0,0,106260]⟩))
            else (if 19 ∈ P then
                (if state = 0 then ⟨false,280280,8748740,[0,0,0,0,0,0,0,0,0,0,456456,0,410410,0,245960,203203,180180,0,180180,0,88088,65065,54600,0,65065,0,3080],2302300,[]⟩ else if state = 1 then ⟨false,276276,8748740,[0,0,0,0,0,0,0,0,0,0,460460,0,0,0,249964,207207,184184,0,184184,0,92092,69069,58604,4004,69069,0,7084],2302300,[0,0,0,0,0,0,1381380]⟩ else ⟨true,255024,8075760,[0,0,0,0,0,0,0,0,0,0,382536,0,0,0,200376,170016,143451,0,99176,0,63756,48576,34776,22176,10626],1700160,[0,0,0,0,0,0,0,0,796950,708400,0,0,531300]⟩)
              else (if state = 0 then ⟨false,276276,8288280,[0,0,0,0,0,0,0,0,0,0,460460,0,414414,0,249964,207207,184184,0,184184,0,92092,69069,58604,4004,69069,0,7084],1841840,[]⟩ else if state = 1 then ⟨false,805805,24864840,[0,0,0,0,0,0,0,0,0,0,1404403,0,0,0,772915,644644,575575,0,575575,0,299299,230230,198835,35035,230230,0,44275,0,0,0,23023],5525520,[0,0,0,0,0,0,4144140]⟩ else ⟨true,255024,7650720,[0,0,0,0,0,0,0,0,0,0,382536,0,0,0,200376,170016,143451,0,99176,0,63756,48576,34776,22176,10626],1275120,[0,0,0,0,0,0,0,0,796950,708400,0,0,531300]⟩)))))))

  let concreteIntegerCase (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) : IntegerCase :=
    if p2 = 0 then (if p3 = 0 then integerCase_0_0 P state else if p3 = 3 then integerCase_0_3 P state else integerCase_0_9 P state) else if p2 = 4 then (if p3 = 0 then integerCase_4_0 P state else if p3 = 3 then integerCase_4_3 P state else integerCase_4_9 P state) else (if p3 = 0 then integerCase_8_0 P state else if p3 = 3 then integerCase_8_3 P state else integerCase_8_9 P state)

  generalize case_eq : concreteIntegerCase = integerCase

  let chosen (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) : Bool × ℚ :=
    let c := integerCase p2 p3 P state
    (c.1,(c.2.1 : ℚ) / c.2.2.1)



  let originalAnchors (p2 p3 : ℕ) (P : Finset ℕ) : Finset ℕ :=
    P ∪ (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})

  let forcedIndices (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) : Finset ℕ :=
    originalAnchors p2 p3 P ∪ (if state = 0 then ∅ else {6}) ∪ (if state = 2 then {12} else ∅)

  let forbiddenIndices (p2 p3 state : ℕ) : Finset ℕ :=
    catalog p2 p3 ∪ ({4} ∪ if p2 = 4 then ∅ else {8}) ∪
      ({3} ∪ if p3 = 3 then ∅ else {9}) ∪ (if state = 0 then {6} else ∅) ∪
        (if state = 1 then {12} else ∅)

  let fullIndices (p2 p3 : ℕ) (P : Finset ℕ) : Finset ℕ :=
    (originalAnchors p2 p3 P).filter (fun d => d = 3 ∨ d = 4)

  let selectedAnchors (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) : Finset ℕ :=
    if (chosen p2 p3 P state).1 then P ∪ {6} else originalAnchors p2 p3 P

  let selectedCost (p2 p3 : ℕ) (P : Finset ℕ) (state d : ℕ) : ℚ :=
    let A := originalAnchors p2 p3 P
    if (chosen p2 p3 P state).1 then
      (5 / 6) * (∏ p ∈ P.filter (fun p => p = 5 ∨ Nat.Coprime p d), (1 - (1 : ℚ) / p)) / d
    else if state = 2 ∧ P = ∅ ∧ p2 ≠ 0 ∧ p3 ≠ 0 ∧ d = 6 then
      (∏ b ∈ A, (1 - (1 : ℚ) / b)) / d
    else
      (∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
        (1 - (1 : ℚ) / b)) / d


  let integerWeight (p2 p3 : ℕ) (P : Finset ℕ) (state d : ℕ) : ℕ :=
    let C := integerCase p2 p3 P state
    if d < 65 ∧ d * C.2.1 < C.2.2.1 then C.2.2.2.1.getD d 0 else 0

  let CertifiedInteger (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) : Prop :=
    let full := fullIndices p2 p3 P
    let forced := forcedIndices p2 p3 P state
    let A := selectedAnchors p2 p3 P state
    let forbidden := forbiddenIndices p2 p3 state
    let blockList := selectedBlocks p2 p3 state
    let blocks := fun i : Fin blockList.length => blockList.get i
    let cost := selectedCost p2 p3 P state
    let cert := integerCase p2 p3 P state
    let weight := integerWeight p2 p3 P state
    ¬ Compatible full forced ∨
      ((cert.1 = true → state = 2 ∧ 5 ∉ P) ∧
      0 < cert.2.2.1 ∧ cert.2.2.1 ≤ 65 * cert.2.1 ∧
      (∀ d : Fin 65, 3 ≤ d.val → d.val ∉ forbidden → d.val ∉ forced →
        Compatible full (insert d.val forced) →
        cost d.val ≤ ((cert.2.1 + weight d.val : ℕ) : ℚ) / cert.2.2.1) ∧
      (∀ d : Fin 65, 3 ≤ d.val → d.val ∉ forbidden → d.val ∉ forced →
        Compatible full (insert d.val forced) → weight d.val ≠ 0 →
          ∃ i : Fin blockList.length, d.val ∈ blocks i) ∧
      (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (∑ d ∈ forced \ A, cost d) +
        (((15 - forced.card) * cert.2.1 +
          ∑ i : Fin blockList.length, blockNatCap full forced (blocks i) weight : ℕ) : ℚ) /
            cert.2.2.1 ≤ 1999 / 2000)




  have natFactor_nonneg (p : ℕ) : (0 : ℚ) ≤ 1 - (1 : ℚ) / p := by
    by_cases hp : p = 0
    · simp [hp]
    · have pos : (0 : ℚ) < p := by exact_mod_cast (Nat.pos_of_ne_zero hp)
      have one : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      exact sub_nonneg.mpr ((div_le_one pos).mpr one)

  have natFactor_product_le_one (A : Finset ℕ) :
      (∏ p ∈ A, (1 - (1 : ℚ) / p)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro p _
      exact natFactor_nonneg p
    · intro p _
      exact sub_le_self _ (div_nonneg (by norm_num) (Nat.cast_nonneg p))

  have selectedCost_le_reciprocal (p2 p3 : ℕ) (P : Finset ℕ) (state d : ℕ) :
      selectedCost p2 p3 P state d ≤ (1 : ℚ) / d := by
    dsimp only [selectedCost]
    split_ifs
    · apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
      have h := natFactor_product_le_one (P.filter (fun p => p = 5 ∨ Nat.Coprime p d))
      nlinarith
    · exact div_le_div_of_nonneg_right (natFactor_product_le_one _) (Nat.cast_nonneg d)
    · exact div_le_div_of_nonneg_right (natFactor_product_le_one _) (Nat.cast_nonneg d)

  have selectedAnchors_subset_forced (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ)
      (mode : (integerCase p2 p3 P state).1 = true → state = 2 ∧ 5 ∉ P) :
      selectedAnchors p2 p3 P state ⊆ forcedIndices p2 p3 P state := by
    have original : originalAnchors p2 p3 P ⊆ forcedIndices p2 p3 P state :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have prime_part : P ⊆ originalAnchors p2 p3 P :=
      Finset.subset_union_left.trans Finset.subset_union_left
    unfold selectedAnchors chosen
    dsimp only
    split_ifs with use
    · apply Finset.union_subset (prime_part.trans original)
      apply Finset.singleton_subset_iff.mpr
      have state_two := (mode use).1
      simp [forcedIndices,state_two]
    · exact original

  have mode_of_certified (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ)
      (cert : CertifiedInteger p2 p3 P state)
      (good : Compatible (fullIndices p2 p3 P) (forcedIndices p2 p3 P state)) :
      (integerCase p2 p3 P state).1 = true → state = 2 ∧ 5 ∉ P := by
    dsimp only [CertifiedInteger] at cert
    rcases cert with impossible | valid
    · exact False.elim (impossible good)
    · exact valid.1


  have certified_integer_sum_bound (s : Finset ℕ) (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ)
      (cert : CertifiedInteger p2 p3 P state)
      (hforced : forcedIndices p2 p3 P state ⊆ s)
      (hforbidden : ∀ d ∈ s \ forcedIndices p2 p3 P state, d ∉ forbiddenIndices p2 p3 state)
      (lower : ∀ d ∈ s, 3 ≤ d) (size : s.card ≤ 15)
      (good : Compatible (fullIndices p2 p3 P) s) :
      (1 - ∏ b ∈ selectedAnchors p2 p3 P state, (1 - (1 : ℚ) / b)) +
        (∑ d ∈ s \ selectedAnchors p2 p3 P state, selectedCost p2 p3 P state d) ≤ 1999 / 2000 := by
    classical
    dsimp only [CertifiedInteger] at cert
    rcases cert with impossible | ⟨mode,denpos,denbound,smallcost,smallcover,numeric⟩
    · exact False.elim (impossible (compatible_mono good hforced))
    · let C := integerCase p2 p3 P state
      have denposQ : (0 : ℚ) < C.2.2.1 := by exact_mod_cast denpos
      have weight_lower : (1 : ℚ) / 65 ≤ (C.2.1 : ℚ) / C.2.2.1 := by
        have h : (C.2.2.1 : ℚ) ≤ 65 * C.2.1 := by exact_mod_cast denbound
        apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 65) denposQ).mpr
        nlinarith
      have singleton_good (d : ℕ) (hd : d ∈ s \ forcedIndices p2 p3 P state) :
          Compatible (fullIndices p2 p3 P) (insert d (forcedIndices p2 p3 P state)) := by
        apply compatible_mono good
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact (Finset.mem_sdiff.mp hd).1
        · exact hforced he
      apply sum_cost_le_integer_blocks s (selectedAnchors p2 p3 P state)
        (forcedIndices p2 p3 P state) (fullIndices p2 p3 P)
        (fun i : Fin (selectedBlocks p2 p3 state).length => (selectedBlocks p2 p3 state).get i)
        (selectedCost p2 p3 P state) (integerWeight p2 p3 P state)
        C.2.1 C.2.2.1 15 _ _
        (selectedAnchors_subset_forced p2 p3 P state mode) hforced size good denpos
      · intro d hd
        by_cases small : d < 65
        · exact smallcost ⟨d,small⟩ (lower d (Finset.mem_sdiff.mp hd).1)
            (hforbidden d hd) (Finset.mem_sdiff.mp hd).2 (singleton_good d hd)
        · have ge : 65 ≤ d := by omega
          have upper : selectedCost p2 p3 P state d ≤ (C.2.1 : ℚ) / C.2.2.1 :=
            (selectedCost_le_reciprocal p2 p3 P state d).trans
              ((one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 65)
                (by exact_mod_cast ge)).trans weight_lower)
          simpa [integerWeight,small] using upper
      · intro d hd hweight
        have small : d < 65 := by
          by_contra h
          exact hweight (by simp [integerWeight,h])
        exact smallcover ⟨d,small⟩ (lower d (Finset.mem_sdiff.mp hd).1)
          (hforbidden d hd) (Finset.mem_sdiff.mp hd).2 (singleton_good d hd) hweight
      · exact numeric



  let factorNum (A : Finset ℕ) : ℕ := ∏ p ∈ A, (p - 1)
  let factorDen (A : Finset ℕ) : ℕ := ∏ p ∈ A, p

  have factorNum_le_den (A : Finset ℕ) : factorNum A ≤ factorDen A := by
    classical
    induction A using Finset.induction_on with
    | empty => simp [factorNum,factorDen]
    | @insert p A hp ih =>
      simpa only [factorNum,factorDen,Finset.prod_insert hp] using
        Nat.mul_le_mul (Nat.sub_le p 1) ih

  have factor_product_ratio (A : Finset ℕ) (positive : ∀ p ∈ A, 0 < p) :
      (∏ p ∈ A, (1 - (1 : ℚ) / p)) = (factorNum A : ℚ) / factorDen A := by
    have term (p : ℕ) (hp : p ∈ A) :
        (1 - (1 : ℚ) / p) = ((p - 1 : ℕ) : ℚ) / p := by
      have one : 1 ≤ p := positive p hp
      have nz : (p : ℚ) ≠ 0 := by exact_mod_cast (positive p hp).ne'
      rw [Nat.cast_sub one,Nat.cast_one,sub_div,div_self nz]
    calc
      _ = ∏ p ∈ A, (((p - 1 : ℕ) : ℚ) / p) := Finset.prod_congr rfl term
      _ = (∏ p ∈ A, ((p - 1 : ℕ) : ℚ)) / (∏ p ∈ A, (p : ℚ)) := Finset.prod_div_distrib (fun p : ℕ => ((p - 1 : ℕ) : ℚ)) (fun p : ℕ => (p : ℚ))
      _ = _ := by simp only [factorNum,factorDen,Nat.cast_prod]

  have anchor_base_ratio (A : Finset ℕ) (positive : ∀ p ∈ A, 0 < p) :
      (1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) =
        ((factorDen A - factorNum A : ℕ) : ℚ) / factorDen A := by
    have hd : 0 < factorDen A := Finset.prod_pos positive
    have nz : (factorDen A : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [factor_product_ratio A positive,Nat.cast_sub (factorNum_le_den A),sub_div,div_self nz]

  let selectedCostPair (p2 p3 : ℕ) (P : Finset ℕ) (state d : ℕ) : ℕ × ℕ :=
    let A := originalAnchors p2 p3 P
    if (integerCase p2 p3 P state).1 then
      let C := P.filter (fun p => p = 5 ∨ Nat.Coprime p d)
      (5 * factorNum C, 6 * d * factorDen C)
    else if state = 2 ∧ P = ∅ ∧ p2 ≠ 0 ∧ p3 ≠ 0 ∧ d = 6 then
      (factorNum A, d * factorDen A)
    else
      let C := A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime p d)
      (factorNum C, d * factorDen C)

  have selectedCost_pair_eq (p2 p3 : ℕ) (P : Finset ℕ) (state d : ℕ)
      (positive : ∀ p ∈ originalAnchors p2 p3 P, 0 < p) :
      selectedCost p2 p3 P state d =
        ((selectedCostPair p2 p3 P state d).1 : ℚ) / (selectedCostPair p2 p3 P state d).2 := by
    have hP : P ⊆ originalAnchors p2 p3 P := Finset.subset_union_left.trans Finset.subset_union_left
    cases use : (integerCase p2 p3 P state).1 with
    | true =>
      let C := P.filter (fun p => p = 5 ∨ Nat.Coprime p d)
      have cost : selectedCost p2 p3 P state d = (5 / 6) * (∏ p ∈ C, (1 - (1 : ℚ) / p)) / d := by
        simp [selectedCost,chosen,use,C]
      have pair : selectedCostPair p2 p3 P state d = (5 * factorNum C, 6 * d * factorDen C) := by
        simp [selectedCostPair,use,C]
      rw [cost,pair]
      rw [factor_product_ratio C (fun p hp => positive p (hP (Finset.mem_filter.mp hp).1))]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    | false =>
      by_cases enhance : state = 2 ∧ P = ∅ ∧ p2 ≠ 0 ∧ p3 ≠ 0 ∧ d = 6
      · let A := originalAnchors p2 p3 P
        have use0 := use
        rw [enhance.1,enhance.2.1] at use0
        have cost : selectedCost p2 p3 P state d = (∏ p ∈ A, (1 - (1 : ℚ) / p)) / d := by
          simp [selectedCost,chosen,enhance,A,use0]
        have pair : selectedCostPair p2 p3 P state d = (factorNum A,d * factorDen A) := by
          simp [selectedCostPair,enhance,A,use0]
        rw [cost,pair]
        rw [factor_product_ratio A positive]
        push_cast
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      · let A := originalAnchors p2 p3 P
        let C := A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime p d)
        have cost : selectedCost p2 p3 P state d = (∏ p ∈ C, (1 - (1 : ℚ) / p)) / d := by
          simp [selectedCost,chosen,use,enhance,A,C]
        have pair : selectedCostPair p2 p3 P state d = (factorNum C,d * factorDen C) := by
          simp [selectedCostPair,use,enhance,A,C]
        rw [cost,pair]
        rw [factor_product_ratio C (fun p hp => positive p (Finset.mem_filter.mp hp).1)]
        push_cast
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring

  have selectedAnchors_pos (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ)
      (positive : ∀ p ∈ originalAnchors p2 p3 P, 0 < p) :
      ∀ p ∈ selectedAnchors p2 p3 P state, 0 < p := by
    have hP : P ⊆ originalAnchors p2 p3 P := Finset.subset_union_left.trans Finset.subset_union_left
    unfold selectedAnchors chosen
    dsimp only
    split_ifs
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact positive p (hP hp)
      · have he := Finset.mem_singleton.mp hp
        subst p
        decide
    · exact positive

  have rational_le_of_nat_cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
      (cross : a * d ≤ c * b) : (a : ℚ) / b ≤ (c : ℚ) / d := by
    apply (div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)).mpr
    exact_mod_cast cross

  let integerCharge (p2 p3 : ℕ) (P : Finset ℕ) (state d : ℕ) : ℕ :=
    (integerCase p2 p3 P state).2.2.2.2.2.getD d 0

  let anchorsWithData (p2 p3 : ℕ) (P : Finset ℕ) (cert : IntegerCase) : Finset ℕ :=
    if cert.1 then P ∪ {6} else originalAnchors p2 p3 P

  let pairWithData (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) (cert : IntegerCase) (d : ℕ) : ℕ × ℕ :=
    let A := originalAnchors p2 p3 P
    if cert.1 then
      let C := P.filter (fun p => p = 5 ∨ Nat.Coprime p d)
      (5 * factorNum C, 6 * d * factorDen C)
    else if state = 2 ∧ P = ∅ ∧ p2 ≠ 0 ∧ p3 ≠ 0 ∧ d = 6 then
      (factorNum A, d * factorDen A)
    else
      let C := A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime p d)
      (factorNum C, d * factorDen C)


  let weightWithData (cert : IntegerCase) (d : ℕ) : ℕ :=
    if d < 65 ∧ d * cert.2.1 < cert.2.2.1 then cert.2.2.2.1.getD d 0 else 0

  let chargeWithData (cert : IntegerCase) (d : ℕ) : ℕ := cert.2.2.2.2.2.getD d 0

  have anchorsWithData_eq (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) :
      anchorsWithData p2 p3 P (integerCase p2 p3 P state) = selectedAnchors p2 p3 P state := rfl

  have pairWithData_eq (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) :
      pairWithData p2 p3 P state (integerCase p2 p3 P state) = selectedCostPair p2 p3 P state := rfl

  have weightWithData_eq (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) :
      weightWithData (integerCase p2 p3 P state) = integerWeight p2 p3 P state := rfl

  have chargeWithData_eq (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) :
      chargeWithData (integerCase p2 p3 P state) = integerCharge p2 p3 P state := rfl

  let FastWithData (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) (cert : IntegerCase) : Prop :=
    let full := fullIndices p2 p3 P
    let forced := forcedIndices p2 p3 P state
    let A := anchorsWithData p2 p3 P cert
    let forbidden := forbiddenIndices p2 p3 state
    let blockList := selectedBlocks p2 p3 state
    let blocks := fun i : Fin blockList.length => blockList.get i
    let pair := pairWithData p2 p3 P state cert
    let weight := weightWithData cert
    let charge := chargeWithData cert
    ¬ Compatible full forced ∨
      ((∀ p ∈ originalAnchors p2 p3 P, 0 < p) ∧
      (cert.1 = true → state = 2 ∧ 5 ∉ P) ∧
      0 < cert.2.2.1 ∧ cert.2.2.1 ≤ 65 * cert.2.1 ∧
      0 < factorDen A ∧ (factorDen A - factorNum A) * cert.2.2.1 ≤ cert.2.2.2.2.1 * factorDen A ∧
      (∀ d ∈ forced \ A, 0 < (pair d).2 ∧ (pair d).1 * cert.2.2.1 ≤ charge d * (pair d).2) ∧
      (∀ d : Fin 65, cert.2.2.1 ≤ d.val * cert.2.1 ∨
        (3 ≤ d.val → d.val ∉ forbidden → d.val ∉ forced →
          Compatible full (insert d.val forced) →
          (0 < (pair d.val).2 ∧ (pair d.val).1 * cert.2.2.1 ≤
            (cert.2.1 + weight d.val) * (pair d.val).2))) ∧
      (∀ d : Fin 65, weight d.val ≠ 0 → 3 ≤ d.val → d.val ∉ forbidden → d.val ∉ forced →
        Compatible full (insert d.val forced) →
          ∃ i : Fin blockList.length, d.val ∈ blocks i) ∧
      2000 * (cert.2.2.2.2.1 + (∑ d ∈ forced \ A, charge d) + (15 - forced.card) * cert.2.1 +
        ∑ i : Fin blockList.length, blockNatCap full forced (blocks i) weight) ≤ 1999 * cert.2.2.1)

  letI fastWithDataDecidable (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) (cert : IntegerCase) :
      Decidable (FastWithData p2 p3 P state cert) := by
    rcases cert with ⟨useSix,baseline,denominator,weights,baseAllowance,charges⟩
    unfold FastWithData
    dsimp only [anchorsWithData,pairWithData,weightWithData,chargeWithData]
    infer_instance

  let FastCertified (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ) : Prop :=
    FastWithData p2 p3 P state (integerCase p2 p3 P state)


  have fast_implies_certified (p2 p3 : ℕ) (P : Finset ℕ) (state : ℕ)
      (fast : FastCertified p2 p3 P state) : CertifiedInteger p2 p3 P state := by
    classical
    dsimp only [FastCertified,FastWithData] at fast
    simp only [anchorsWithData_eq,pairWithData_eq,weightWithData_eq,chargeWithData_eq] at fast
    dsimp only [CertifiedInteger]
    rcases fast with impossible | ⟨positive,mode,denpos,denbound,anchorpos,basecross,fixed,point,cover,total⟩
    · exact Or.inl impossible
    · refine Or.inr ⟨mode,denpos,denbound,?_,(fun d hd hf hfo hg hw => cover d hw hd hf hfo hg),?_⟩
      · intro d hd hforbid hforced good
        rcases point d with tail | point
        · let C := integerCase p2 p3 P state
          have dpos : 0 < d.val := by omega
          have reciprocal : (1 : ℚ) / d.val ≤ (C.2.1 : ℚ) / C.2.2.1 :=
            rational_le_of_nat_cross dpos denpos (by simpa only [one_mul,mul_one,mul_comm] using tail)
          have bumpNat : C.2.1 ≤ C.2.1 + integerWeight p2 p3 P state d.val := by omega
          have bump : (C.2.1 : ℚ) ≤ ((C.2.1 + integerWeight p2 p3 P state d.val : ℕ) : ℚ) := by
            exact_mod_cast bumpNat
          exact (selectedCost_le_reciprocal p2 p3 P state d.val).trans
            (reciprocal.trans (div_le_div_of_nonneg_right bump (Nat.cast_nonneg C.2.2.1)))
        · obtain ⟨pos,cross⟩ := point hd hforbid hforced good
          rw [selectedCost_pair_eq p2 p3 P state d.val positive]
          exact rational_le_of_nat_cross pos denpos cross
      · let C := integerCase p2 p3 P state
        let A := selectedAnchors p2 p3 P state
        let forced := forcedIndices p2 p3 P state
        let full := fullIndices p2 p3 P
        let B := selectedBlocks p2 p3 state
        let weight := integerWeight p2 p3 P state
        let charge := integerCharge p2 p3 P state
        have base_bound : (1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) ≤ (C.2.2.2.2.1 : ℚ) / C.2.2.1 := by
          rw [anchor_base_ratio A (selectedAnchors_pos p2 p3 P state positive)]
          exact rational_le_of_nat_cross anchorpos denpos basecross
        have fixed_bound : (∑ d ∈ forced \ A, selectedCost p2 p3 P state d) ≤
            ((∑ d ∈ forced \ A, charge d : ℕ) : ℚ) / C.2.2.1 := by
          rw [Nat.cast_sum,Finset.sum_div]
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨pos,cross⟩ := fixed d hd
          rw [selectedCost_pair_eq p2 p3 P state d positive]
          exact rational_le_of_nat_cross pos denpos cross
        let cap := ∑ i : Fin B.length, blockNatCap full forced (B.get i) weight
        have endpoint :
            ((C.2.2.2.2.1 + (∑ d ∈ forced \ A, charge d) + (15 - forced.card) * C.2.1 + cap : ℕ) : ℚ) /
              C.2.2.1 ≤ (1999 : ℚ) / 2000 := by
          apply rational_le_of_nat_cross denpos (by decide)
          simpa only [mul_comm] using total
        change (1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) +
          (∑ d ∈ forced \ A, selectedCost p2 p3 P state d) +
            (((15 - forced.card) * C.2.1 + cap : ℕ) : ℚ) / C.2.2.1 ≤ 1999 / 2000
        calc
          _ ≤ (C.2.2.2.2.1 : ℚ) / C.2.2.1 +
              ((∑ d ∈ forced \ A, charge d : ℕ) : ℚ) / C.2.2.1 +
                (((15 - forced.card) * C.2.1 + cap : ℕ) : ℚ) / C.2.2.1 :=
            add_le_add (add_le_add base_bound fixed_bound) le_rfl
          _ = ((C.2.2.2.2.1 + (∑ d ∈ forced \ A, charge d) + (15 - forced.card) * C.2.1 + cap : ℕ) : ℚ) /
              C.2.2.1 := by push_cast; ring
          _ ≤ _ := endpoint




  let pickTwo (s : Finset ℕ) : ℕ := if 4 ∈ s then 4 else if 8 ∈ s then 8 else 0
  let pickThree (s : Finset ℕ) : ℕ := if 3 ∈ s then 3 else if 9 ∈ s then 9 else 0
  let pickedPrimes (s : Finset ℕ) : Finset ℕ := s ∩ catalog (pickTwo s) (pickThree s)
  let pickState (s : Finset ℕ) : Fin 3 := if 6 ∈ s then if 12 ∈ s then 2 else 1 else 0

  have pickTwo_mem (s : Finset ℕ) : pickTwo s ∈ ({0,4,8} : Finset ℕ) := by
    unfold pickTwo
    split_ifs <;> decide

  have pickThree_mem (s : Finset ℕ) : pickThree s ∈ ({0,3,9} : Finset ℕ) := by
    unfold pickThree
    split_ifs <;> decide

  have pickState_two_iff (s : Finset ℕ) : (pickState s).val = 2 ↔ 6 ∈ s ∧ 12 ∈ s := by
    by_cases h6 : 6 ∈ s <;> by_cases h12 : 12 ∈ s <;> simp [pickState,h6,h12]

  have catalog_subset_big (p2 p3 : ℕ) :
      catalog p2 p3 ⊆ ({5,7,11,13,17,19,23} : Finset ℕ) := by
    unfold catalog catalogList
    split_ifs <;> decide

  have pickedPrimes_subset_big (s : Finset ℕ) :
      pickedPrimes s ⊆ ({5,7,11,13,17,19,23} : Finset ℕ) :=
    Finset.inter_subset_right.trans (catalog_subset_big _ _)

  have original_selection_subset (s : Finset ℕ) :
      originalAnchors (pickTwo s) (pickThree s) (pickedPrimes s) ⊆ s := by
    have h2 : (if pickTwo s = 0 then ∅ else {pickTwo s} : Finset ℕ) ⊆ s := by
      by_cases h4 : 4 ∈ s <;> by_cases h8 : 8 ∈ s <;> simp [pickTwo,h4,h8]
    have h3 : (if pickThree s = 0 then ∅ else {pickThree s} : Finset ℕ) ⊆ s := by
      by_cases h3 : 3 ∈ s <;> by_cases h9 : 9 ∈ s <;> simp [pickThree,h3,h9]
    exact Finset.union_subset (Finset.union_subset Finset.inter_subset_left h2) h3

  have forced_selection_subset (s : Finset ℕ) :
      forcedIndices (pickTwo s) (pickThree s) (pickedPrimes s) (pickState s).val ⊆ s := by
    have h6 : (if (pickState s).val = 0 then ∅ else {6} : Finset ℕ) ⊆ s := by
      by_cases h6 : 6 ∈ s <;> by_cases h12 : 12 ∈ s <;> simp [pickState,h6,h12]
    have h12 : (if (pickState s).val = 2 then {12} else ∅ : Finset ℕ) ⊆ s := by
      by_cases h6 : 6 ∈ s <;> by_cases h12 : 12 ∈ s <;> simp [pickState,h6,h12]
    exact Finset.union_subset (Finset.union_subset (original_selection_subset s) h6) h12

  have selection_forbidden (s : Finset ℕ) :
      ∀ d ∈ s \ forcedIndices (pickTwo s) (pickThree s) (pickedPrimes s) (pickState s).val,
        d ∉ forbiddenIndices (pickTwo s) (pickThree s) (pickState s).val := by
    classical
    let p2 := pickTwo s
    let p3 := pickThree s
    let P := pickedPrimes s
    let state := (pickState s).val
    let forced := forcedIndices p2 p3 P state
    let E2 : Finset ℕ := if p2 = 0 then ∅ else {p2}
    let E3 : Finset ℕ := if p3 = 0 then ∅ else {p3}
    let F2 : Finset ℕ := {4} ∪ if p2 = 4 then ∅ else {8}
    let F3 : Finset ℕ := {3} ∪ if p3 = 3 then ∅ else {9}
    let F6 : Finset ℕ := if state = 0 then {6} else ∅
    let F12 : Finset ℕ := if state = 1 then {12} else ∅
    have orig : originalAnchors p2 p3 P ⊆ forced :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have cover2 : ∀ d ∈ F2, d ∈ s → d ∈ E2 := by
      by_cases h4 : 4 ∈ s <;> by_cases h8 : 8 ∈ s <;> simp [F2,E2,p2,pickTwo,h4,h8]
    have cover3 : ∀ d ∈ F3, d ∈ s → d ∈ E3 := by
      by_cases h3 : 3 ∈ s <;> by_cases h9 : 9 ∈ s <;> simp [F3,E3,p3,pickThree,h3,h9]
    have no6 : ∀ d ∈ F6, d ∈ s → False := by
      by_cases h6 : 6 ∈ s <;> by_cases h12 : 12 ∈ s <;> simp [F6,state,pickState,h6,h12]
    have no12 : ∀ d ∈ F12, d ∈ s → False := by
      by_cases h6 : 6 ∈ s <;> by_cases h12 : 12 ∈ s <;> simp [F12,state,pickState,h6,h12]
    intro d hd hbad
    have hds := (Finset.mem_sdiff.mp hd).1
    have hout : d ∉ forced := (Finset.mem_sdiff.mp hd).2
    apply hout
    change d ∈ (((catalog p2 p3 ∪ F2) ∪ F3) ∪ F6) ∪ F12 at hbad
    simp only [Finset.mem_union] at hbad
    rcases hbad with (((hcat | h2) | h3) | h6) | h12
    · exact orig (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hds,hcat⟩)))
    · exact orig (Finset.mem_union_left _ (Finset.mem_union_right _ (cover2 d h2 hds)))
    · exact orig (Finset.mem_union_right _ (cover3 d h3 hds))
    · exact False.elim (no6 d h6 hds)
    · exact False.elim (no12 d h12 hds)

  have originalAnchors_pairwise
      (p2 p3 : ℕ) (hp2 : p2 ∈ ({0,4,8} : Finset ℕ)) (hp3 : p3 ∈ ({0,3,9} : Finset ℕ))
      (P : Finset ℕ) (hP : P ⊆ ({5,7,11,13,17,19,23} : Finset ℕ)) :
      ((originalAnchors p2 p3 P : Finset ℕ) : Set ℕ).Pairwise (fun p q => p.Coprime q) := by
    have check : ∀ a : ({0,4,8} : Finset ℕ), ∀ b : ({0,3,9} : Finset ℕ),
        ((originalAnchors a.val b.val ({5,7,11,13,17,19,23} : Finset ℕ) : Finset ℕ) : Set ℕ).Pairwise
          (fun p q => p.Coprime q) := by decide +kernel
    have sub : originalAnchors p2 p3 P ⊆ originalAnchors p2 p3 ({5,7,11,13,17,19,23} : Finset ℕ) :=
      Finset.union_subset_union (Finset.union_subset_union hP (by rfl)) (by rfl)
    exact (check ⟨p2,hp2⟩ ⟨p3,hp3⟩).mono sub

  have originalAnchors_safe
      (p2 p3 : ℕ) (hp2 : p2 ∈ ({0,4,8} : Finset ℕ)) (hp3 : p3 ∈ ({0,3,9} : Finset ℕ))
      (P : Finset ℕ) (hP : P ⊆ ({5,7,11,13,17,19,23} : Finset ℕ)) :
      3 ∉ originalAnchors p2 p3 P → ∀ p ∈ originalAnchors p2 p3 P,
        p ≠ 9 → Nat.Coprime 3 p := by
    have check : ∀ a : ({0,4,8} : Finset ℕ), ∀ b : ({0,3,9} : Finset ℕ),
        ∀ p ∈ originalAnchors a.val b.val ({5,7,11,13,17,19,23} : Finset ℕ),
          p ≠ 3 → p ≠ 9 → Nat.Coprime 3 p := by decide +kernel
    have sub : originalAnchors p2 p3 P ⊆ originalAnchors p2 p3 ({5,7,11,13,17,19,23} : Finset ℕ) :=
      Finset.union_subset_union (Finset.union_subset_union hP (by rfl)) (by rfl)
    intro h3 p hp hp9
    have hnot3 : p ≠ 3 := by intro he; exact h3 (he ▸ hp)
    exact check ⟨p2,hp2⟩ ⟨p3,hp3⟩ p (sub hp) hnot3 hp9



  have six_prime_subset (P : Finset ℕ)
      (hP : P ⊆ ({5,7,11,13,17,19,23} : Finset ℕ)) (h5 : 5 ∉ P) :
      P ∪ {6} ⊆ ({6,7,11,13,17,19,23} : Finset ℕ) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have big := hP hp
      have ne : p ≠ 5 := by intro he; exact h5 (he ▸ hp)
      simp only [Finset.mem_insert,Finset.mem_singleton] at big ⊢
      omega
    · have he := Finset.mem_singleton.mp hp
      subst p
      decide

  have six_filter_product (P : Finset ℕ) (h6 : 6 ∉ P) (h5 : 5 ∉ P) (d : ℕ) :
      (∏ p ∈ (P ∪ {6}).filter (fun p => p = 6 ∨ p.Coprime d), (1 - (1 : ℚ) / p)) =
        (5 / 6) * ∏ p ∈ P.filter (fun p => p = 5 ∨ p.Coprime d), (1 - (1 : ℚ) / p) := by
    have eq : (P ∪ {6}).filter (fun p => p = 6 ∨ p.Coprime d) =
        insert 6 (P.filter (fun p => p = 5 ∨ p.Coprime d)) := by
      ext p
      by_cases hp6 : p = 6
      · subst p
        simp
      · by_cases hp5 : p = 5
        · subst p
          simp [h5]
        · simp [hp6,hp5]
    have missing : 6 ∉ P.filter (fun p => p = 5 ∨ p.Coprime d) :=
      fun h => h6 (Finset.mem_filter.mp h).1
    rw [eq,Finset.prod_insert missing]
    norm_num

  have original_two_product (p2 p3 : ℕ)
      (hp2 : p2 = 4 ∨ p2 = 8) (hp3 : p3 = 3 ∨ p3 = 9) :
      (∏ p ∈ originalAnchors p2 p3 ∅, (1 - (1 : ℚ) / p)) =
        (1 - 1 / (p2 : ℚ)) * (1 - 1 / (p3 : ℚ)) := by
    rcases hp2 with rfl | rfl <;> rcases hp3 with rfl | rfl <;> norm_num [originalAnchors]

  have fifteen_coset_union_bound_from_certificate {G : Type} [Group G] [Fintype G]
      (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 15)
      (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
      (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
        (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
          (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
          (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
      (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
        (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
          (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
          (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ))
      (uniform_five : 5 ∈ s → ∀ d ∈ s, d ≠ 5 → ∃ r : ℕ,
        (r = 3 ∨ r = 5) ∧ ((3 ∈ s ∧ d = 10) → r = 5) ∧
        (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ))
      (uniform_six : 6 ∈ s → 12 ∈ s → ∀ d ∈ s, d ≠ 6 → ∃ r : ℕ,
        (r = 3 ∨ r = 4 ∨ r = 6) ∧
        (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ))
      (forbidden_products : ∀ c ∈ s, c = 3 ∨ c = 4 → ∀ d ∈ s, d ≠ c → c * d ∉ s)
      (cert : CertifiedInteger (pickTwo s) (pickThree s) (pickedPrimes s) (pickState s).val) :
      ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
        (1999 / 2000) * (Nat.card G : ℚ) := by
    classical
    let p2 := pickTwo s
    let p3 := pickThree s
    let P := pickedPrimes s
    let state := (pickState s).val
    let A := selectedAnchors p2 p3 P state
    let f := selectedCost p2 p3 P state
    have hAo : originalAnchors p2 p3 P ⊆ s := original_selection_subset s
    have hforced : forcedIndices p2 p3 P state ⊆ s := forced_selection_subset s
    have good : Compatible (fullIndices p2 p3 P) s := by
      intro c hc d hd hdc
      have h := Finset.mem_filter.mp hc
      exact forbidden_products c (hAo h.1) h.2 d hd hdc
    have mode := mode_of_certified p2 p3 P state cert (compatible_mono good hforced)
    have hAs : A ⊆ s := (selectedAnchors_subset_forced p2 p3 P state mode).trans hforced
    have hPbig : P ⊆ ({5,7,11,13,17,19,23} : Finset ℕ) := pickedPrimes_subset_big s
    have numeric := certified_integer_sum_bound s p2 p3 P state cert hforced (selection_forbidden s) hl hc good
    change (1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) + (∑ d ∈ s \ A, f d) ≤ 1999 / 2000 at numeric
    have bound :
        ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
          (Nat.card G : ℚ) * ((1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) + ∑ d ∈ s \ A, f d) := by
      cases use : (integerCase p2 p3 P state).1 with
      | true =>
        have hs2 := (mode use).1
        have h5 := (mode use).2
        have h612 : 6 ∈ s ∧ 12 ∈ s := (pickState_two_iff s).mp hs2
        have hAeq : A = P ∪ {6} := by simp [A,selectedAnchors,chosen,use]
        have hAbig : A ⊆ ({6,7,11,13,17,19,23} : Finset ℕ) := by
          rw [hAeq]
          exact six_prime_subset P hPbig h5
        have whole : (({6,7,11,13,17,19,23} : Finset ℕ) : Set ℕ).Pairwise
            (fun p q => p.Coprime q) := by decide +kernel
        have pair := whole.mono hAbig
        have h6A : 6 ∈ A := by rw [hAeq]; simp
        have h6P : 6 ∉ P := by intro h; have bad := hPbig h; norm_num at bad
        have count := coset_union_six_anchor_bound s A hAs h6A hAbig pair K a hi
          (uniform_six h612.1 h612.2)
        have costs (d : ℕ) :
            (∏ p ∈ A.filter (fun p => p = 6 ∨ p.Coprime d), (1 - (1 : ℚ) / p)) / d = f d := by
          rw [hAeq,six_filter_product P h6P h5 d]
          simp [f,selectedCost,chosen,use]
        simpa only [costs] using count
      | false =>
        have hAeq : A = originalAnchors p2 p3 P := by simp [A,selectedAnchors,chosen,use]
        have chosen_false : (chosen p2 p3 P state).1 = false := by simp [chosen,use]
        have pair : (A : Set ℕ).Pairwise (fun p q => p.Coprime q) := by
          rw [hAeq]
          exact originalAnchors_pairwise p2 p3 (pickTwo_mem s) (pickThree_mem s) P hPbig
        have safe : 3 ∉ A → ∀ p ∈ A, p ≠ 9 → Nat.Coprime 3 p := by
          rw [hAeq]
          exact originalAnchors_safe p2 p3 (pickTwo_mem s) (pickThree_mem s) P hPbig
        apply coset_union_of_residual_bounds s A hAs pair K a hi f
        intro d hd
        by_cases enhance : state = 2 ∧ P = ∅ ∧ p2 ≠ 0 ∧ p3 ≠ 0 ∧ d = 6
        · obtain ⟨hs2,hP0,hp2ne,hp3ne,rfl⟩ := enhance
          have h2 : p2 = 4 ∨ p2 = 8 := by
            have h := pickTwo_mem s
            change p2 ∈ ({0,4,8} : Finset ℕ) at h
            simp only [Finset.mem_insert,Finset.mem_singleton] at h
            omega
          have h3 : p3 = 3 ∨ p3 = 9 := by
            have h := pickThree_mem s
            change p3 ∈ ({0,3,9} : Finset ℕ) at h
            simp only [Finset.mem_insert,Finset.mem_singleton] at h
            omega
          have h2A : p2 ∈ A := by rw [hAeq]; simp [originalAnchors,hp2ne,hp3ne]
          have h3A : p3 ∈ A := by rw [hAeq]; simp [originalAnchors,hp2ne,hp3ne]
          have h6s := (Finset.mem_sdiff.mp hd).1
          have h12s := ((pickState_two_iff s).mp hs2).2
          have three : 3 ∈ s → (Nat.card {g : G // g * (a 3)⁻¹ ∈ K 3 ∧ g * (a 6)⁻¹ ∈ K 6} : ℚ) =
              (Nat.card G : ℚ) / ((3 * 6 : ℕ) : ℚ) := by
            intro h3s
            simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.filter_and] using
              uniform_three h3s 6 h6s (by decide)
          have four : 4 ∈ s → (Nat.card {g : G // g * (a 4)⁻¹ ∈ K 4 ∧ g * (a 6)⁻¹ ∈ K 6} : ℚ) =
              (Nat.card G : ℚ) / ((4 * 6 : ℕ) : ℚ) := by
            intro h4s
            simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.filter_and] using
              uniform_four h4s 6 h6s (by decide)
          have refined := six_residual_two_powers_le s A hAs p2 p3 h2 h3 h2A h3A h6s
            K a hi three four (uniform_six h6s h12s)
          have product : (∏ p ∈ originalAnchors p2 p3 P, (1 - (1 : ℚ) / p)) =
              (1 - 1 / (p2 : ℚ)) * (1 - 1 / (p3 : ℚ)) := by
            rw [hP0]
            exact original_two_product p2 p3 h2 h3
          have costs : f 6 = ((1 - 1 / (p2 : ℚ)) * (1 - 1 / (p3 : ℚ))) / 6 := by
            dsimp only [f,selectedCost]
            simp only [chosen_false,Bool.false_eq_true,ite_false]
            split_ifs with condition
            · simpa using congrArg (fun z : ℚ => z / 6) product
            · exact False.elim (condition ⟨hs2,hP0,hp2ne,hp3ne,by trivial⟩)
          rw [costs]
          exact refined
        · have costs : f d =
              (∏ p ∈ A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ p.Coprime d),
                (1 - (1 : ℚ) / p)) / d := by
            dsimp only [f,selectedCost]
            simp only [chosen_false,Bool.false_eq_true,ite_false,if_neg enhance]
            rw [← hAeq]
          rw [costs]
          exact five_anchor_residual_bound s A hAs hl pair safe K a hi uniform_three uniform_four uniform_five d hd
    exact bound.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg (Nat.card G)))

  let lowBase : Finset ℕ := {5,7,11}
  let highBase : Finset ℕ := {13,17,19,23}
  let lowCatalog (p2 p3 : ℕ) : Finset ℕ := catalog p2 p3 ∩ lowBase
  let highCatalog (p2 p3 : ℕ) : Finset ℕ := catalog p2 p3 \ lowBase
  let HighChoice := {B : Finset ℕ // B ⊆ highBase}

  let low_high_disjoint : Disjoint lowBase highBase := by decide

  let joinedPrimes (p2 p3 : ℕ) (L : Finset ℕ) (hL : L ⊆ lowCatalog p2 p3)
      (B : HighChoice) : Finset ℕ :=
    L.disjUnion B.val (Finset.disjoint_left.mpr (fun _ hl hb =>
      Finset.disjoint_left.mp low_high_disjoint
        (Finset.mem_inter.mp (hL hl)).2 (B.property hb)))

  have joinedPrimes_eq (p2 p3 : ℕ) (L : Finset ℕ) (hL : L ⊆ lowCatalog p2 p3)
      (B : HighChoice) : joinedPrimes p2 p3 L hL B = L ∪ B.val := by
    exact Finset.disjUnion_eq_union _ _ _

  let highChoice0 : HighChoice := ⟨(⟨(([] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice1 : HighChoice := ⟨(⟨(([13] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice2 : HighChoice := ⟨(⟨(([17] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice3 : HighChoice := ⟨(⟨(([13,17] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice4 : HighChoice := ⟨(⟨(([19] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice5 : HighChoice := ⟨(⟨(([13,19] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice6 : HighChoice := ⟨(⟨(([17,19] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice7 : HighChoice := ⟨(⟨(([13,17,19] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice8 : HighChoice := ⟨(⟨(([23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice9 : HighChoice := ⟨(⟨(([13,23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice10 : HighChoice := ⟨(⟨(([17,23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice11 : HighChoice := ⟨(⟨(([13,17,23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice12 : HighChoice := ⟨(⟨(([19,23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice13 : HighChoice := ⟨(⟨(([13,19,23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice14 : HighChoice := ⟨(⟨(([17,19,23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩
  let highChoice15 : HighChoice := ⟨(⟨(([13,17,19,23] : List ℕ) : Multiset ℕ), by decide⟩ : Finset ℕ), by decide⟩

  have fast_block_0_0_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 0) (state : Fin 3) :
      FastCertified 0 0 (joinedPrimes 0 0 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 0 0).powerset, ∀ t : Fin 3,
        FastCertified 0 0 (joinedPrimes 0 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_0_0 (P : Finset ℕ) (hP : P ⊆ catalog 0 0) (state : Fin 3) :
      CertifiedInteger 0 0 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 0 0 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 0 0).powerset,
        FastCertified 0 0 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_0_0_0 L hL state
    have hB : P \ lowBase ⊆ highCatalog 0 0 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 0 0 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 0 0 P state.val good

  have fast_block_0_3_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_0_3_1 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice1) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice1) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_0_3_2 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice2) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice2) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_0_3_3 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice3) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice3) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_0_3_4 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice4) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice4) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_0_3_5 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice5) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice5) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_0_3_6 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice6) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice6) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_0_3_7 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 3) (state : Fin 3) :
      FastCertified 0 3 (joinedPrimes 0 3 L hL highChoice7) state.val := by
    have checked : ∀ Q : (lowCatalog 0 3).powerset, ∀ t : Fin 3,
        FastCertified 0 3 (joinedPrimes 0 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice7) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_0_3 (P : Finset ℕ) (hP : P ⊆ catalog 0 3) (state : Fin 3) :
      CertifiedInteger 0 3 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 0 3 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 0 3).powerset,
        FastCertified 0 3 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_0_3_0 L hL state
      · simpa only [joinedPrimes_eq, highChoice1] using fast_block_0_3_1 L hL state
      · simpa only [joinedPrimes_eq, highChoice2] using fast_block_0_3_2 L hL state
      · simpa only [joinedPrimes_eq, highChoice3] using fast_block_0_3_3 L hL state
      · simpa only [joinedPrimes_eq, highChoice4] using fast_block_0_3_4 L hL state
      · simpa only [joinedPrimes_eq, highChoice5] using fast_block_0_3_5 L hL state
      · simpa only [joinedPrimes_eq, highChoice6] using fast_block_0_3_6 L hL state
      · simpa only [joinedPrimes_eq, highChoice7] using fast_block_0_3_7 L hL state
    have hB : P \ lowBase ⊆ highCatalog 0 3 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 0 3 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 0 3 P state.val good

  have fast_block_0_9_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 0 9) (state : Fin 3) :
      FastCertified 0 9 (joinedPrimes 0 9 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 0 9).powerset, ∀ t : Fin 3,
        FastCertified 0 9 (joinedPrimes 0 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_0_9 (P : Finset ℕ) (hP : P ⊆ catalog 0 9) (state : Fin 3) :
      CertifiedInteger 0 9 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 0 9 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 0 9).powerset,
        FastCertified 0 9 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_0_9_0 L hL state
    have hB : P \ lowBase ⊆ highCatalog 0 9 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 0 9 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 0 9 P state.val good

  have fast_block_4_0_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_1 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice1) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice1) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_2 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice2) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice2) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_3 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice3) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice3) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_4 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice4) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice4) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_5 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice5) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice5) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_6 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice6) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice6) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_7 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice7) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice7) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_8 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice8) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice8) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_9 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice9) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice9) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_10 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice10) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice10) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_11 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice11) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice11) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_12 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice12) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice12) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_13 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice13) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice13) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_14 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice14) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice14) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_0_15 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 0) (state : Fin 3) :
      FastCertified 4 0 (joinedPrimes 4 0 L hL highChoice15) state.val := by
    have checked : ∀ Q : (lowCatalog 4 0).powerset, ∀ t : Fin 3,
        FastCertified 4 0 (joinedPrimes 4 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice15) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_4_0 (P : Finset ℕ) (hP : P ⊆ catalog 4 0) (state : Fin 3) :
      CertifiedInteger 4 0 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 4 0 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 4 0).powerset,
        FastCertified 4 0 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_4_0_0 L hL state
      · simpa only [joinedPrimes_eq, highChoice1] using fast_block_4_0_1 L hL state
      · simpa only [joinedPrimes_eq, highChoice2] using fast_block_4_0_2 L hL state
      · simpa only [joinedPrimes_eq, highChoice3] using fast_block_4_0_3 L hL state
      · simpa only [joinedPrimes_eq, highChoice4] using fast_block_4_0_4 L hL state
      · simpa only [joinedPrimes_eq, highChoice5] using fast_block_4_0_5 L hL state
      · simpa only [joinedPrimes_eq, highChoice6] using fast_block_4_0_6 L hL state
      · simpa only [joinedPrimes_eq, highChoice7] using fast_block_4_0_7 L hL state
      · simpa only [joinedPrimes_eq, highChoice8] using fast_block_4_0_8 L hL state
      · simpa only [joinedPrimes_eq, highChoice9] using fast_block_4_0_9 L hL state
      · simpa only [joinedPrimes_eq, highChoice10] using fast_block_4_0_10 L hL state
      · simpa only [joinedPrimes_eq, highChoice11] using fast_block_4_0_11 L hL state
      · simpa only [joinedPrimes_eq, highChoice12] using fast_block_4_0_12 L hL state
      · simpa only [joinedPrimes_eq, highChoice13] using fast_block_4_0_13 L hL state
      · simpa only [joinedPrimes_eq, highChoice14] using fast_block_4_0_14 L hL state
      · simpa only [joinedPrimes_eq, highChoice15] using fast_block_4_0_15 L hL state
    have hB : P \ lowBase ⊆ highCatalog 4 0 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 4 0 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 4 0 P state.val good

  have fast_block_4_3_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 3) (state : Fin 3) :
      FastCertified 4 3 (joinedPrimes 4 3 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 4 3).powerset, ∀ t : Fin 3,
        FastCertified 4 3 (joinedPrimes 4 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_3_1 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 3) (state : Fin 3) :
      FastCertified 4 3 (joinedPrimes 4 3 L hL highChoice1) state.val := by
    have checked : ∀ Q : (lowCatalog 4 3).powerset, ∀ t : Fin 3,
        FastCertified 4 3 (joinedPrimes 4 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice1) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_3_2 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 3) (state : Fin 3) :
      FastCertified 4 3 (joinedPrimes 4 3 L hL highChoice2) state.val := by
    have checked : ∀ Q : (lowCatalog 4 3).powerset, ∀ t : Fin 3,
        FastCertified 4 3 (joinedPrimes 4 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice2) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_3_3 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 3) (state : Fin 3) :
      FastCertified 4 3 (joinedPrimes 4 3 L hL highChoice3) state.val := by
    have checked : ∀ Q : (lowCatalog 4 3).powerset, ∀ t : Fin 3,
        FastCertified 4 3 (joinedPrimes 4 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice3) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_4_3 (P : Finset ℕ) (hP : P ⊆ catalog 4 3) (state : Fin 3) :
      CertifiedInteger 4 3 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 4 3 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 4 3).powerset,
        FastCertified 4 3 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_4_3_0 L hL state
      · simpa only [joinedPrimes_eq, highChoice1] using fast_block_4_3_1 L hL state
      · simpa only [joinedPrimes_eq, highChoice2] using fast_block_4_3_2 L hL state
      · simpa only [joinedPrimes_eq, highChoice3] using fast_block_4_3_3 L hL state
    have hB : P \ lowBase ⊆ highCatalog 4 3 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 4 3 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 4 3 P state.val good

  have fast_block_4_9_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_9_1 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice1) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice1) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_9_2 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice2) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice2) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_9_3 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice3) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice3) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_9_4 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice4) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice4) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_9_5 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice5) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice5) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_9_6 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice6) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice6) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_4_9_7 (L : Finset ℕ) (hL : L ⊆ lowCatalog 4 9) (state : Fin 3) :
      FastCertified 4 9 (joinedPrimes 4 9 L hL highChoice7) state.val := by
    have checked : ∀ Q : (lowCatalog 4 9).powerset, ∀ t : Fin 3,
        FastCertified 4 9 (joinedPrimes 4 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice7) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_4_9 (P : Finset ℕ) (hP : P ⊆ catalog 4 9) (state : Fin 3) :
      CertifiedInteger 4 9 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 4 9 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 4 9).powerset,
        FastCertified 4 9 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_4_9_0 L hL state
      · simpa only [joinedPrimes_eq, highChoice1] using fast_block_4_9_1 L hL state
      · simpa only [joinedPrimes_eq, highChoice2] using fast_block_4_9_2 L hL state
      · simpa only [joinedPrimes_eq, highChoice3] using fast_block_4_9_3 L hL state
      · simpa only [joinedPrimes_eq, highChoice4] using fast_block_4_9_4 L hL state
      · simpa only [joinedPrimes_eq, highChoice5] using fast_block_4_9_5 L hL state
      · simpa only [joinedPrimes_eq, highChoice6] using fast_block_4_9_6 L hL state
      · simpa only [joinedPrimes_eq, highChoice7] using fast_block_4_9_7 L hL state
    have hB : P \ lowBase ⊆ highCatalog 4 9 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 4 9 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 4 9 P state.val good

  have fast_block_8_0_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 0) (state : Fin 3) :
      FastCertified 8 0 (joinedPrimes 8 0 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 8 0).powerset, ∀ t : Fin 3,
        FastCertified 8 0 (joinedPrimes 8 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_0_1 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 0) (state : Fin 3) :
      FastCertified 8 0 (joinedPrimes 8 0 L hL highChoice1) state.val := by
    have checked : ∀ Q : (lowCatalog 8 0).powerset, ∀ t : Fin 3,
        FastCertified 8 0 (joinedPrimes 8 0 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice1) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_8_0 (P : Finset ℕ) (hP : P ⊆ catalog 8 0) (state : Fin 3) :
      CertifiedInteger 8 0 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 8 0 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 8 0).powerset,
        FastCertified 8 0 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_8_0_0 L hL state
      · simpa only [joinedPrimes_eq, highChoice1] using fast_block_8_0_1 L hL state
    have hB : P \ lowBase ⊆ highCatalog 8 0 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 8 0 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 8 0 P state.val good

  have fast_block_8_3_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_1 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice1) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice1) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_2 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice2) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice2) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_3 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice3) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice3) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_4 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice4) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice4) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_5 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice5) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice5) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_6 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice6) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice6) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_7 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice7) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice7) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_8 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice8) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice8) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_9 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice9) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice9) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_10 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice10) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice10) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_11 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice11) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice11) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_12 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice12) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice12) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_13 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice13) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice13) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_14 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice14) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice14) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_3_15 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 3) (state : Fin 3) :
      FastCertified 8 3 (joinedPrimes 8 3 L hL highChoice15) state.val := by
    have checked : ∀ Q : (lowCatalog 8 3).powerset, ∀ t : Fin 3,
        FastCertified 8 3 (joinedPrimes 8 3 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice15) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_8_3 (P : Finset ℕ) (hP : P ⊆ catalog 8 3) (state : Fin 3) :
      CertifiedInteger 8 3 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 8 3 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 8 3).powerset,
        FastCertified 8 3 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_8_3_0 L hL state
      · simpa only [joinedPrimes_eq, highChoice1] using fast_block_8_3_1 L hL state
      · simpa only [joinedPrimes_eq, highChoice2] using fast_block_8_3_2 L hL state
      · simpa only [joinedPrimes_eq, highChoice3] using fast_block_8_3_3 L hL state
      · simpa only [joinedPrimes_eq, highChoice4] using fast_block_8_3_4 L hL state
      · simpa only [joinedPrimes_eq, highChoice5] using fast_block_8_3_5 L hL state
      · simpa only [joinedPrimes_eq, highChoice6] using fast_block_8_3_6 L hL state
      · simpa only [joinedPrimes_eq, highChoice7] using fast_block_8_3_7 L hL state
      · simpa only [joinedPrimes_eq, highChoice8] using fast_block_8_3_8 L hL state
      · simpa only [joinedPrimes_eq, highChoice9] using fast_block_8_3_9 L hL state
      · simpa only [joinedPrimes_eq, highChoice10] using fast_block_8_3_10 L hL state
      · simpa only [joinedPrimes_eq, highChoice11] using fast_block_8_3_11 L hL state
      · simpa only [joinedPrimes_eq, highChoice12] using fast_block_8_3_12 L hL state
      · simpa only [joinedPrimes_eq, highChoice13] using fast_block_8_3_13 L hL state
      · simpa only [joinedPrimes_eq, highChoice14] using fast_block_8_3_14 L hL state
      · simpa only [joinedPrimes_eq, highChoice15] using fast_block_8_3_15 L hL state
    have hB : P \ lowBase ⊆ highCatalog 8 3 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 8 3 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 8 3 P state.val good

  have fast_block_8_9_0 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice0) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice0) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_9_1 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice1) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice1) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_9_2 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice2) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice2) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_9_3 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice3) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice3) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_9_4 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice4) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice4) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_9_5 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice5) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice5) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_9_6 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice6) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice6) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have fast_block_8_9_7 (L : Finset ℕ) (hL : L ⊆ lowCatalog 8 9) (state : Fin 3) :
      FastCertified 8 9 (joinedPrimes 8 9 L hL highChoice7) state.val := by
    have checked : ∀ Q : (lowCatalog 8 9).powerset, ∀ t : Fin 3,
        FastCertified 8 9 (joinedPrimes 8 9 Q.val
          (Finset.mem_powerset.mp Q.property) highChoice7) t.val := by
      dsimp only [FastCertified]
      rw [← case_eq]
      dsimp only [concreteIntegerCase]
      apply of_decide_eq_true
      decide +kernel
    exact checked ⟨L, Finset.mem_powerset.mpr hL⟩ state

  have numeric_8_9 (P : Finset ℕ) (hP : P ⊆ catalog 8 9) (state : Fin 3) :
      CertifiedInteger 8 9 P state.val := by
    let L := P ∩ lowBase
    have hL : L ⊆ lowCatalog 8 9 := fun _ h =>
      Finset.mem_inter.mpr ⟨hP (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
    have checked : ∀ B : (highCatalog 8 9).powerset,
        FastCertified 8 9 (L ∪ B.val) state.val := by
      intro B
      fin_cases B
      · simpa only [joinedPrimes_eq, highChoice0] using fast_block_8_9_0 L hL state
      · simpa only [joinedPrimes_eq, highChoice1] using fast_block_8_9_1 L hL state
      · simpa only [joinedPrimes_eq, highChoice2] using fast_block_8_9_2 L hL state
      · simpa only [joinedPrimes_eq, highChoice3] using fast_block_8_9_3 L hL state
      · simpa only [joinedPrimes_eq, highChoice4] using fast_block_8_9_4 L hL state
      · simpa only [joinedPrimes_eq, highChoice5] using fast_block_8_9_5 L hL state
      · simpa only [joinedPrimes_eq, highChoice6] using fast_block_8_9_6 L hL state
      · simpa only [joinedPrimes_eq, highChoice7] using fast_block_8_9_7 L hL state
    have hB : P \ lowBase ⊆ highCatalog 8 9 := fun _ h =>
      Finset.mem_sdiff.mpr ⟨hP (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have split : L ∪ (P \ lowBase) = P := sup_inf_sdiff P lowBase
    have good := checked ⟨P \ lowBase, Finset.mem_powerset.mpr hB⟩
    change FastCertified 8 9 (L ∪ (P \ lowBase)) state.val at good
    rw [split] at good
    exact fast_implies_certified 8 9 P state.val good

  have all_numeric_cases (p2 p3 : ℕ)
      (hp2 : p2 ∈ ({0,4,8} : Finset ℕ)) (hp3 : p3 ∈ ({0,3,9} : Finset ℕ))
      (P : Finset ℕ) (hP : P ⊆ catalog p2 p3) (state : Fin 3) :
      CertifiedInteger p2 p3 P state.val := by
    fin_cases hp2 <;> fin_cases hp3
    · exact numeric_0_0 P hP state
    · exact numeric_0_3 P hP state
    · exact numeric_0_9 P hP state
    · exact numeric_4_0 P hP state
    · exact numeric_4_3 P hP state
    · exact numeric_4_9 P hP state
    · exact numeric_8_0 P hP state
    · exact numeric_8_3 P hP state
    · exact numeric_8_9 P hP state

  apply fifteen_coset_union_bound_from_certificate s hl hc K a hi
    uniform_three uniform_four uniform_five uniform_six forbidden_products
  exact all_numeric_cases (pickTwo s) (pickThree s) (pickTwo_mem s) (pickThree_mem s)
    (pickedPrimes s) Finset.inter_subset_right (pickState s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem fifteen_cosets_do_not_cover {G : Type} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 15)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ))
    (uniform_five : 5 ∈ s → ∀ d ∈ s, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ s ∧ d = 10) → r = 5) ∧
      (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ))
    (uniform_six : 6 ∈ s → 12 ∈ s → ∀ d ∈ s, d ≠ 6 → ∃ r : ℕ,
      (r = 3 ∨ r = 4 ∨ r = 6) ∧
      (Nat.card {g : G // g * (a 6)⁻¹ ∈ K 6 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ))
    (forbidden_products : ∀ c ∈ s, c = 3 ∨ c = 4 → ∀ d ∈ s, d ≠ c → c * d ∉ s)
 :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  have bound := fifteen_coset_union_bound s hl hc K a hi
    uniform_three uniform_four uniform_five uniform_six forbidden_products
  have pos : (0 : ℚ) < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hlt : ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) := by
    change ((s.biUnion B).card : ℚ) ≤ (1999 / 2000) * (Nat.card G : ℚ) at bound
    nlinarith
  have hnat : (s.biUnion B).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat
  refine ⟨g, ?_⟩
  intro d hd hmem
  apply hg
  exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [B] using hmem⟩

end CosetCover

namespace RelativeCyclic
open scoped BigOperators Classical
open scoped BigOperators Classical


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Arxiv.2604.08040.solvable_of_cyc_lt_two_pow_succ.lean#L749-L824 (via LTS Wiki)
-- Credit: @kintonc (the counting lemma below).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma powCount_eq_sum_cycCount {G : Type} [Group G] [Fintype G]
    {d : ℕ} (hd : 0 < d) :
    Fintype.card {x : G // x ^ d = 1} =
      ∑ k ∈ d.divisors, Fintype.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} * k.totient := by
  classical
  let A := Finset.univ.filter (fun x : G => x ^ d = 1)
  have hA : Fintype.card {x : G // x ^ d = 1} = A.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun x => by simp [A])
  rw [hA, Finset.card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
    (t := A.image Subgroup.zpowers) (fun x hx => Finset.mem_image_of_mem _ hx)]
  have himg : A.image Subgroup.zpowers =
      Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d) := by
    ext H
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_zpowers]
      exact orderOf_dvd_iff_pow_eq_one.mpr hx
    · rintro ⟨hcyc, hdvd⟩
      obtain ⟨⟨x, hxH⟩, hxgen⟩ := IsCyclic.exists_generator (α := H)
      have hH_eq : Subgroup.zpowers x = H := by
        apply le_antisymm (Subgroup.zpowers_le_of_mem hxH)
        intro y hy
        obtain ⟨k, hk⟩ := hxgen ⟨y, hy⟩
        rw [Subgroup.mem_zpowers_iff]
        exact ⟨k, congrArg Subtype.val hk⟩
      refine ⟨x, ?_, hH_eq⟩
      rw [← orderOf_dvd_iff_pow_eq_one, ← Nat.card_zpowers, hH_eq]
      exact hdvd
  rw [himg]
  have hfib : ∀ H ∈ Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d),
      (A.filter (fun x => Subgroup.zpowers x = H)).card = (Nat.card H).totient := by
    intro H hH
    obtain ⟨hcyc, hdvd⟩ := (Finset.mem_filter.mp hH).2
    have hset : (A.filter (fun x => Subgroup.zpowers x = H)).card =
        (Finset.univ.filter (fun x : H => orderOf x = Fintype.card H)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨⟨x, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            rw [← hzx]
            exact Subgroup.mem_zpowers x⟩, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            have hxH : x ∈ H := hzx ▸ Subgroup.mem_zpowers x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.card_eq_fintype_card]
            have hord : orderOf (⟨x, hxH⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hxH⟩).symm
            rw [hord, ← hzx, Nat.card_zpowers]⟩
          invFun := fun ⟨⟨x, hxH⟩, hxord⟩ => ⟨x, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
            have hxord' : orderOf x = Fintype.card H := by simpa [Subgroup.orderOf_coe] using hxord
            have hxord'' : orderOf x = Nat.card H := by rw [Nat.card_eq_fintype_card]; exact hxord'
            refine ⟨orderOf_dvd_iff_pow_eq_one.mp (hxord'' ▸ hdvd), ?_⟩
            exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hxH)
              (by rw [Nat.card_zpowers, hxord''])⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [hset, IsCyclic.card_orderOf_eq_totient dvd_rfl, ← Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl hfib]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun H : Subgroup G => Nat.card H)
    (t := d.divisors) (fun H hH => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hH).2.2, hd.ne'⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_const : ∀ H ∈ (Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d)).filter
      (fun H : Subgroup G => Nat.card H = k), (Nat.card H).totient = k.totient := by
    intro H hH
    rw [(Finset.mem_filter.mp hH).2]
  rw [Finset.sum_congr rfl hk_const, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact Equiv.subtypeEquiv (Equiv.refl _) fun H => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, (Nat.mem_divisors.mp hk).1⟩, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem cyclic_of_unique_card {G : Type} [Group G] [Finite G]
    (unique : ∀ K L : Subgroup G, Nat.card K = Nat.card L → K = L) : IsCyclic G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  apply isCyclic_of_card_pow_eq_one_le
  intro d hd
  have count_le : Fintype.card {x : G // x ^ d = 1} ≤ d := by
    rw [powCount_eq_sum_cycCount (G := G) hd]
    calc
      _ ≤ ∑ k ∈ d.divisors, 1 * k.totient := by
        apply Finset.sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        have : Subsingleton {K : Subgroup G // IsCyclic K ∧ Nat.card K = k} :=
          ⟨fun A B => Subtype.ext (unique A.val B.val (A.property.2.trans B.property.2.symm))⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      _ = d := by simpa using Nat.sum_totient d
  simpa only [Fintype.card_subtype] using count_le

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem unique_card_quotient {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∀ K L : Subgroup (G ⧸ N), Nat.card K = Nat.card L → K = L := by
  intro K L hcard
  let q := QuotientGroup.mk' N
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hi : K.index = L.index := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [K.card_mul_index, hcard, L.card_mul_index]
  have hc : Nat.card (K.comap q) = Nat.card (L.comap q) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
    rw [← K.index_comap_of_surjective surj, (K.comap q).card_mul_index,
      K.index_comap_of_surjective surj, hi, ← L.index_comap_of_surjective surj,
      (L.comap q).card_mul_index]
  have heq := unique (K.comap q) (L.comap q)
    (hHN.trans (by simpa [q] using K.ker_le_comap q))
    (hHN.trans (by simpa [q] using L.ker_le_comap q)) hc
  exact Subgroup.comap_injective surj heq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relative_cyclic_of_normal {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal]
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  have : IsCyclic (G ⧸ H) := cyclic_of_unique_card (unique_card_quotient H H le_rfl unique)
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G ⧸ H))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H x
  refine ⟨g, ?_⟩
  have hmap : (H ⊔ Subgroup.zpowers g).map (QuotientGroup.mk' H) = ⊤ := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, hx, sup_top_eq]
  have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' H)) hmap
  have hk : (QuotientGroup.mk' H).ker ≤ H ⊔ Subgroup.zpowers g := by
    simpa only [QuotientGroup.ker_mk'] using (le_sup_left : H ≤ H ⊔ Subgroup.zpowers g)
  simpa only [Subgroup.comap_map_eq_self hk, Subgroup.comap_top] using hcomap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relIndex_eq_index_of_normal_sup {G : Type} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (hsup : M ⊔ N = ⊤) : M.relIndex N = M.index := by
  have hn : N.relIndex M = N.index := by
    rw [← Subgroup.relIndex_sup_right M N, hsup, Subgroup.relIndex_top_right]
  have h₁ := Subgroup.relIndex_mul_index (H := M ⊓ N) (K := N) inf_le_right
  have h₂ := Subgroup.relIndex_mul_index (H := N ⊓ M) (K := M) inf_le_right
  rw [Subgroup.inf_relIndex_right] at h₁ h₂
  rw [hn] at h₂
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
  calc
    M.relIndex N * N.index = (M ⊓ N).index := h₁
    _ = (N ⊓ M).index := by rw [inf_comm]
    _ = N.index * M.index := h₂.symm
    _ = M.index * N.index := Nat.mul_comm _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- A maximal subgroup excludes at most the reciprocal of its index among generator lifts. -/
theorem card_bad_lifts_mul_index_le {G : Type} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (x : G) (hM : IsCoatom M)
    (hx : N ⊔ Subgroup.zpowers x = ⊤) :
    Nat.card {z : N // (z : G) * x ∈ M} * M.index ≤ Nat.card N := by
  classical
  by_cases he : Nonempty {z : N // (z : G) * x ∈ M}
  · let z₀ := Classical.choice he
    have hn : ¬ N ≤ M := by
      intro hNM
      have hxM : x ∈ M := by
        simpa [mul_assoc] using M.mul_mem (M.inv_mem (hNM z₀.val.property)) z₀.property
      apply hM.ne_top
      apply top_unique
      rw [← hx]
      exact sup_le hNM (Subgroup.zpowers_le.mpr hxM)
    have hsup : M ⊔ N = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left (fun h => hn (sup_eq_left.mp h.symm)))
    have hcard : Nat.card {z : N // (z : G) * x ∈ M} = Nat.card (M.subgroupOf N) := by
      apply Nat.card_congr
      exact
        { toFun := fun z => ⟨z.val * z₀.val⁻¹, by
            change (z.val : G) * (z₀.val : G)⁻¹ ∈ M
            simpa [mul_inv_rev, mul_assoc] using M.mul_mem z.property (M.inv_mem z₀.property)⟩
          invFun := fun w => ⟨w.val * z₀.val, by
            change (w.val : G) * (z₀.val : G) * x ∈ M
            simpa [mul_assoc] using M.mul_mem w.property z₀.property⟩
          left_inv := fun z => by apply Subtype.ext; simp
          right_inv := fun w => by apply Subtype.ext; simp }
    rw [hcard, ← relIndex_eq_index_of_normal_sup N M hsup]
    exact le_of_eq (M.subgroupOf N).card_mul_index
  · have : IsEmpty {z : N // (z : G) * x ∈ M} := not_nonempty_iff.mp he
    simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem three_le_index_of_nonnormal {G : Type} [Group G] [Finite G]
    (M : Subgroup G) (hn : ¬ M.Normal) : 3 ≤ M.index := by
  have h₀ := M.index_ne_zero_of_finite
  have h₁ : M.index ≠ 1 := by
    intro h
    have htop := Subgroup.index_eq_one.mp h
    subst M
    exact hn inferInstance
  have h₂ : M.index ≠ 2 := fun h => hn (M.normal_of_index_eq_two h)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem index_injective_over {G : Type} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    {K L : Subgroup G} (hK : H ≤ K) (hL : H ≤ L) (hi : K.index = L.index) : K = L := by
  apply unique K L hK hL
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
  rw [K.card_mul_index, hi, L.card_mul_index]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem exists_generator_avoiding_of_reciprocal_lt {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤)
    (small : (∑ M ∈ S, (1 : ℚ) / M.index) < 1) :
    ∃ g : G, N ⊔ Subgroup.zpowers g = ⊤ ∧ ∀ M ∈ S, g ∉ M := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let B (M : Subgroup G) : Finset N := Finset.univ.filter (fun z => (z : G) * x ∈ M)
  have bound (M : Subgroup G) (hM : M ∈ S) :
      ((B M).card : ℚ) ≤ (Nat.card N : ℚ) * (1 / (M.index : ℚ)) := by
    have h : (B M).card * M.index ≤ Nat.card N := by
      simpa [B, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        card_bad_lifts_mul_index_le N M x (hS M hM) hx
    have hq : ((B M).card : ℚ) * (M.index : ℚ) ≤ (Nat.card N : ℚ) := by exact_mod_cast h
    have pos : (0 : ℚ) < M.index := by exact_mod_cast Nat.pos_of_ne_zero M.index_ne_zero_of_finite
    simpa [div_eq_mul_inv] using (le_div_iff₀ pos).mpr hq
  have hn : (0 : ℚ) < Nat.card N := by exact_mod_cast (Nat.card_pos (α := N))
  have hcard : ((S.biUnion B).card : ℚ) < (Nat.card N : ℚ) := by
    calc
      _ ≤ ∑ M ∈ S, ((B M).card : ℚ) := by exact_mod_cast (Finset.card_biUnion_le (s := S) (t := B))
      _ ≤ ∑ M ∈ S, (Nat.card N : ℚ) * (1 / (M.index : ℚ)) := Finset.sum_le_sum bound
      _ = (Nat.card N : ℚ) * ∑ M ∈ S, (1 : ℚ) / M.index := by rw [Finset.mul_sum]
      _ < (Nat.card N : ℚ) * 1 := mul_lt_mul_of_pos_left small hn
      _ = (Nat.card N : ℚ) := mul_one _
  have hlt : (S.biUnion B).card < (Finset.univ : Finset N).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨(z : G) * x, ?_, ?_⟩
  · have hxmem : x ∈ N ⊔ Subgroup.zpowers ((z : G) * x) := by
      have h₁ : (z : G)⁻¹ ∈ N ⊔ Subgroup.zpowers ((z : G) * x) :=
        Subgroup.mem_sup_left (N.inv_mem z.property)
      have h₂ : (z : G) * x ∈ N ⊔ Subgroup.zpowers ((z : G) * x) :=
        Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      simpa [mul_assoc] using (N ⊔ Subgroup.zpowers ((z : G) * x)).mul_mem h₁ h₂
    apply top_unique
    rw [← hx]
    exact sup_le le_sup_left (Subgroup.zpowers_le.mpr hxmem)
  · intro M hM hmem
    apply hz
    exact Finset.mem_biUnion.mpr ⟨M, hM, by simpa [B] using hmem⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relative_cyclic_of_small_exceptional_sum {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (S : Finset (Subgroup G))
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (hS : ∀ M ∈ S, IsCoatom M)
    (normal : ∀ K : Subgroup G, IsCoatom K → H ≤ K → K ∉ S → K.Normal)
    (small : (∑ M ∈ S, (1 : ℚ) / M.index) < 1) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K =>
    normal K.val K.property.1 K.property.2.1 K.property.2.2
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨g, hg, avoid⟩ := exists_generator_avoiding_of_reciprocal_lt N S hS x hx small
  refine ⟨g, ?_⟩
  rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with h | ⟨K, hK, hle⟩
  · exact h
  · have hHK : H ≤ K := le_sup_left.trans hle
    have hgK : g ∈ K := hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hKS : K ∉ S := fun hmem => avoid K hmem hgK
    have hNK : N ≤ K := iInf_le (fun L : I => L.val) ⟨K, hK, hHK, hKS⟩
    have htop : ⊤ ≤ K := by
      rw [← hg]
      exact sup_le hNK (Subgroup.zpowers_le.mpr hgK)
    exact False.elim (hK.ne_top (top_unique htop))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bad_lifts_coset_data {G : Type} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (x : G) (hM : IsCoatom M)
    (hx : N ⊔ Subgroup.zpowers x = ⊤) (s : N) (hs : (s : G) * x ∈ M) :
    (M.subgroupOf N).index = M.index ∧
      ∀ z : N, ((z : G) * x ∈ M ↔ z * s⁻¹ ∈ M.subgroupOf N) := by
  have hn : ¬ N ≤ M := by
    intro hNM
    have hxM : x ∈ M := by
      simpa [mul_assoc] using M.mul_mem (M.inv_mem (hNM s.property)) hs
    apply hM.ne_top
    apply top_unique
    rw [← hx]
    exact sup_le hNM (Subgroup.zpowers_le.mpr hxM)
  have hsup : M ⊔ N = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left (fun h => hn (sup_eq_left.mp h.symm)))
  refine ⟨relIndex_eq_index_of_normal_sup N M hsup, ?_⟩
  intro z
  change ((z : G) * x ∈ M ↔ (z : G) * (s : G)⁻¹ ∈ M)
  constructor
  · intro hz
    simpa [mul_inv_rev, mul_assoc] using M.mul_mem hz (M.inv_mem hs)
  · intro hz
    simpa [mul_assoc] using M.mul_mem hz hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem normal_of_normal_intersection {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (not_le : ¬ L ≤ M)
    (normal : (M.subgroupOf L).Normal) : M.Normal := by
  have hLN : L ≤ Subgroup.normalizer (M : Set G) := by
    intro l hl
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    let f : G →* G := (MulAut.conj l).toMonoidHom
    have hmap : H ≤ M.map f := by
      intro h hh
      have hk : (⟨h, hHL hh⟩ : L) ∈ M.subgroupOf L := hHM hh
      have hpre := normal.conj_mem' (⟨h, hHL hh⟩ : L) hk (⟨l, hl⟩ : L)
      change l⁻¹ * h * l ∈ M at hpre
      exact Subgroup.mem_map.mpr ⟨l⁻¹ * h * l, hpre, by simp [f, MulAut.conj_apply, mul_assoc]⟩
    apply unique (M.map f) M hmap hHM
    exact Subgroup.card_map_of_injective (show Function.Injective f from (MulAut.conj l).injective)
  have hsup : M ⊔ L = ⊤ :=
    maximal.2 _ (lt_of_le_of_ne le_sup_left (fun h => not_le (sup_eq_left.mp h.symm)))
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hsup]
  exact sup_le Subgroup.le_normalizer hLN

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relIndex_three_of_unique {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_three : M.index = 3) (not_le : ¬ L ≤ M) : M.relIndex L = 3 := by
  have h0 : M.relIndex L ≠ 0 := (M.subgroupOf L).index_ne_zero_of_finite
  have h1 : M.relIndex L ≠ 1 := fun h => not_le (Subgroup.relIndex_eq_one.mp h)
  have h2 : M.relIndex L ≠ 2 := by
    intro h
    have hn : (M.subgroupOf L).Normal := (M.subgroupOf L).normal_of_index_eq_two h
    exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)
  have upper : M.relIndex L ≤ 3 := by
    have h := Subgroup.relIndex_le_of_le_right (H := M) (K := L) (L := ⊤) le_top
      (by simpa only [Subgroup.relIndex_top_right] using M.index_ne_zero_of_finite)
    simpa only [Subgroup.relIndex_top_right, index_three] using h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- An index-three maximal overgroup has full relative index in every other maximal overgroup. -/
theorem index_inf_three_mul {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (nonnormal : ¬ M.Normal) (index_three : M.index = 3) (hne : M ≠ L) :
    (M ⊓ L).index = 3 * L.index := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr := relIndex_three_of_unique H M L unique hHM hHL hM nonnormal index_three not_le
  have hi := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  rw [Subgroup.inf_relIndex_right, hr] at hi
  exact hi.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem normal_of_contains_cyclic_kernel {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (L : Subgroup G) (hNL : N ≤ L) : L.Normal := by
  let q := QuotientGroup.mk' N
  have hnormal : ((L.map q).comap q).Normal := inferInstance
  have heq : (L.map q).comap q = L :=
    Subgroup.comap_map_eq_self (by simpa only [q, QuotientGroup.ker_mk'] using hNL)
  exact heq ▸ hnormal

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem maximal_sup_normal_of_cyclic {G : Type} [Group G]
    (N M : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (maximal : IsCoatom M) (nonnormal : ¬ M.Normal) : M ⊔ N = ⊤ := by
  have not_le : ¬ N ≤ M := fun h => nonnormal (normal_of_contains_cyclic_kernel N M h)
  exact maximal.2 _ (lt_of_le_of_ne le_sup_left (fun h => not_le (sup_eq_left.mp h.symm)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem intersection_sup_normal_index_three {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_three : M.index = 3) (hne : M ≠ L) :
    (M ⊓ L) ⊔ N = ⊤ := by
  let K := M ⊓ L
  let E := K ⊔ N
  have hMN : M ⊔ N = ⊤ := maximal_sup_normal_of_cyclic N M hM hMn
  have hLN : L ⊔ N = ⊤ := maximal_sup_normal_of_cyclic N L hL hLn
  have not_le : ¬ L ≤ M := fun h => hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr : K.relIndex L = 3 := by
    simpa only [K, Subgroup.inf_relIndex_right] using
      relIndex_three_of_unique H M L unique hHM hHL hM hMn index_three not_le
  have : E.Normal := normal_of_contains_cyclic_kernel N E le_sup_right
  have hLE : L ⊔ E = ⊤ := by
    apply top_unique
    rw [← hLN]
    exact sup_le le_sup_left ((show N ≤ E from le_sup_right).trans le_sup_right)
  have hrel : E.relIndex L = E.index := by
    rw [← Subgroup.relIndex_sup_right L E, hLE, Subgroup.relIndex_top_right]
  have hdvd : E.index ∣ 3 := by
    rw [← hrel, ← hr]
    exact Subgroup.relIndex_dvd_of_le_left (L := L) (show K ≤ E from le_sup_left)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
  · exact Subgroup.index_eq_one.mp h1
  · have hHE : H ≤ E := (le_inf hHM hHL).trans le_sup_left
    have hEM : E = M := index_injective_over H unique hHE hHM (h3.trans index_three.symm)
    have hNM : N ≤ M := by rw [← hEM]; exact le_sup_right
    have htop : ⊤ ≤ M := by rw [← hMN]; exact sup_le le_rfl hNM
    exact False.elim (hM.ne_top (top_unique htop))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bad_lifts_ratio_of_sup {G : Type} [Group G] [Finite G]
    (N E : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤) (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ E} : ℚ) = (Nat.card N : ℚ) / E.index := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hx : x ∈ N ⊔ E := by rw [sup_comm, hsup]; exact Subgroup.mem_top x
  obtain ⟨n, hn, k, hk, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  let s : N := ⟨n⁻¹, N.inv_mem hn⟩
  have hs : (s : G) * x ∈ E := by
    change n⁻¹ * x ∈ E
    rw [← he]
    simpa [mul_assoc] using hk
  have hpred (z : N) : ((z : G) * x ∈ E) ↔ z * s⁻¹ ∈ E.subgroupOf N := by
    change ((z : G) * x ∈ E) ↔ (z : G) * (s : G)⁻¹ ∈ E
    constructor
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using E.mul_mem hz (E.inv_mem hs)
    · intro hz
      simpa [mul_assoc] using E.mul_mem hz hs
  have hcard : Nat.card {z : N // (z : G) * x ∈ E} =
      Nat.card {z : N // z * s⁻¹ ∈ E.subgroupOf N} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl N) hpred)
  have hidx : (E.subgroupOf N).index = E.index := relIndex_eq_index_of_normal_sup N E hsup
  have base : (Nat.card {z : N // z * s⁻¹ ∈ E.subgroupOf N} : ℚ) =
      (Nat.card N : ℚ) / E.index := by
    have h := CosetCover.right_coset_card_ratio (E.subgroupOf N) s
    rw [hidx] at h
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  exact (congrArg (fun n : ℕ => (n : ℚ)) hcard).trans base

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bad_lifts_intersection_three_ratio {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_three : M.index = 3) (hne : M ≠ L)
    (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} : ℚ) =
      (Nat.card N : ℚ) / ((3 * L.index : ℕ) : ℚ) := by
  have hs := intersection_sup_normal_index_three H N M L unique hHM hHL hM hL hMn hLn index_three hne
  have hi := index_inf_three_mul H M L unique hHM hHL hM hL hMn index_three hne
  simpa only [Subgroup.mem_inf, hi] using bad_lifts_ratio_of_sup N (M ⊓ L) hs x





set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- An orbit whose complement has one point forces a fixed point. -/
theorem exists_fixed_of_orbit_add_one {P X : Type} [Group P] [MulAction P X] [Finite X]
    (x : X) (hcard : Nat.card X = (MulAction.orbit P x).ncard + 1) :
    ∃ y : X, y ∉ MulAction.orbit P x ∧ ∀ p : P, p • y = y := by
  classical
  have hc : (MulAction.orbit P x)ᶜ.ncard = 1 := by
    rw [Set.ncard_compl, hcard]
    omega
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hc
  have hyout : y ∉ MulAction.orbit P x := by
    have : y ∈ (MulAction.orbit P x)ᶜ := by rw [hy]; simp
    exact this
  refine ⟨y, hyout, fun p => ?_⟩
  have hpout : p • y ∉ MulAction.orbit P x := by
    rintro ⟨q, hq⟩
    apply hyout
    refine ⟨p⁻¹ * q, ?_⟩
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun z : X => p⁻¹ • z) hq
  have : p • y ∈ (MulAction.orbit P x)ᶜ := hpout
  rw [hy] at this
  exact Set.mem_singleton_iff.mp this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Order uniqueness excludes a relative orbit missing exactly one coset. -/
theorem relIndex_add_one_ne_index_of_unique {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (not_le : ¬ L ≤ M) :
    M.relIndex L + 1 ≠ M.index := by
  intro he
  let q : G ⧸ M := (1 : G)
  have stab : MulAction.stabilizer L q = M.subgroupOf L := by
    calc
      _ = (MulAction.stabilizer G q).subgroupOf L := by ext; rfl
      _ = _ := by rw [show MulAction.stabilizer G q = M from MulAction.stabilizer_quotient M]
  have orbit_card : (MulAction.orbit L q).ncard = M.relIndex L := by
    rw [← MulAction.index_stabilizer L q, stab]
    rfl
  have card_space : Nat.card (G ⧸ M) = (MulAction.orbit L q).ncard + 1 := by
    rw [orbit_card]
    exact he.symm
  obtain ⟨y, _, hy⟩ := exists_fixed_of_orbit_add_one q card_space
  have hLS : L ≤ MulAction.stabilizer G y := by
    intro l hl
    exact hy ⟨l, hl⟩
  have hSM : MulAction.stabilizer G y = M :=
    index_injective_over H unique (hHL.trans hLS) hHM (MulAction.index_stabilizer_of_transitive G y)
  exact not_le (by rwa [hSM] at hLS)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- An index-four non-normal maximal overgroup has full relative index outside itself. -/
theorem relIndex_four_of_unique {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_four : M.index = 4) (not_le : ¬ L ≤ M) : M.relIndex L = 4 := by
  have h0 : M.relIndex L ≠ 0 := (M.subgroupOf L).index_ne_zero_of_finite
  have h1 : M.relIndex L ≠ 1 := fun h => not_le (Subgroup.relIndex_eq_one.mp h)
  have h2 : M.relIndex L ≠ 2 := by
    intro h
    have hn : (M.subgroupOf L).Normal := (M.subgroupOf L).normal_of_index_eq_two h
    exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)
  have h3 : M.relIndex L ≠ 3 := by
    intro h
    apply relIndex_add_one_ne_index_of_unique H M L unique hHM hHL not_le
    omega
  have upper : M.relIndex L ≤ 4 := by
    have h := Subgroup.relIndex_le_of_le_right (H := M) (K := L) (L := ⊤) le_top
      (by simpa only [Subgroup.relIndex_top_right] using M.index_ne_zero_of_finite)
    simpa only [Subgroup.relIndex_top_right, index_four] using h
  omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- A full relative index implies that the two subgroups generate the ambient group. -/
theorem sup_eq_top_of_full_relIndex {G : Type} [Group G] [Finite G]
    (M N : Subgroup G) (full : M.relIndex N = M.index) : M ⊔ N = ⊤ := by
  have big : M.index ≤ M.relIndex (M ⊔ N) := by
    rw [← full]
    exact Subgroup.relIndex_le_of_le_right le_sup_right (M.subgroupOf (M ⊔ N)).index_ne_zero_of_finite
  have tower := Subgroup.relIndex_mul_index (H := M) (K := M ⊔ N) le_sup_left
  have pos : 0 < M.index := Nat.pos_of_ne_zero M.index_ne_zero_of_finite
  have epos : 0 < (M ⊔ N).index := Nat.pos_of_ne_zero (M ⊔ N).index_ne_zero_of_finite
  apply Subgroup.index_eq_one.mp
  nlinarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- A cyclic quotient cannot collapse the intersection with another overgroup completely. -/
theorem not_le_inf_cyclic_kernel {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (not_le : ¬ L ≤ M) : ¬ L ⊓ N ≤ M := by
  intro collapse
  let E := N ⊔ (M ⊓ L)
  have : E.Normal := normal_of_contains_cyclic_kernel N E le_sup_left
  have normal : (E.subgroupOf L).Normal := inferInstance
  have eq_subgroups : E.subgroupOf L = M.subgroupOf L := by
    ext y
    change (y : G) ∈ E ↔ (y : G) ∈ M
    constructor
    · intro hy
      obtain ⟨n, hn, k, hk, he⟩ := Subgroup.mem_sup_of_normal_left.mp hy
      have hnL : n ∈ L := by
        have h := L.mul_mem y.property (L.inv_mem hk.2)
        simpa [← he, mul_assoc] using h
      rw [← he]
      exact M.mul_mem (collapse ⟨hnL, hn⟩) hk.1
    · intro hy
      exact Subgroup.mem_sup_right ⟨hy, y.property⟩
  have hn : (M.subgroupOf L).Normal := eq_subgroups ▸ normal
  exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem index_inf_four_mul {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (nonnormal : ¬ M.Normal) (index_four : M.index = 4) (hne : M ≠ L) :
    (M ⊓ L).index = 4 * L.index := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr := relIndex_four_of_unique H M L unique hHM hHL hM nonnormal index_four not_le
  have hi := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  rw [Subgroup.inf_relIndex_right, hr] at hi
  exact hi.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem intersection_sup_normal_index_four {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_four : M.index = 4) (hne : M ≠ L) :
    (M ⊓ L) ⊔ N = ⊤ := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have not_le' := not_le_inf_cyclic_kernel H N M L unique hHM hHL hM hMn not_le
  have hr := relIndex_four_of_unique H M (L ⊓ N) unique hHM (le_inf hHL hHN)
    hM hMn index_four not_le'
  have hLN := maximal_sup_normal_of_cyclic N L hL hLn
  have hLidx := relIndex_eq_index_of_normal_sup N L hLN
  have hrel := Subgroup.relIndex_inf_mul_relIndex M L N
  rw [hr, hLidx] at hrel
  have hi := index_inf_four_mul H M L unique hHM hHL hM hL hMn index_four hne
  apply sup_eq_top_of_full_relIndex (M ⊓ L) N
  exact hrel.symm.trans hi.symm



set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bad_lifts_intersection_four_ratio {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_four : M.index = 4) (hne : M ≠ L)
    (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} : ℚ) =
      (Nat.card N : ℚ) / ((4 * L.index : ℕ) : ℚ) := by
  have hs := intersection_sup_normal_index_four H N M L hHN unique hHM hHL hM hL hMn hLn index_four hne
  have hi := index_inf_four_mul H M L unique hHM hHL hM hL hMn index_four hne
  simpa only [Subgroup.mem_inf, hi] using bad_lifts_ratio_of_sup N (M ⊓ L) hs x





-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/proofs/mo-441997.lean#L6-L18 (via LTS Wiki)
-- Credit: @xor2k.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma relIndex_sup_normal {G : Type} [Group G] [Finite G] (M Q : Subgroup G) [Q.Normal] :
    M.relIndex (M ⊔ Q) = M.relIndex Q := by
  have h1 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) M (M ⊔ Q) inf_le_left le_sup_left
  have h2 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) Q (M ⊔ Q) inf_le_right le_sup_right
  rw [Subgroup.relIndex_sup_right, Subgroup.inf_relIndex_right] at h2
  have h3 : (M ⊓ Q).relIndex M = Q.relIndex M := by
    rw [inf_comm, Subgroup.inf_relIndex_right]
  rw [h3] at h1
  have hpos : 0 < Q.relIndex M :=
    Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_card Q M) Nat.card_pos
  rw [← h2] at h1
  rw [mul_comm (M.relIndex Q)] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relIndex_dvd_index_normal_right {G : Type} [Group G] [Finite G]
    (M N : Subgroup G) [N.Normal] : M.relIndex N ∣ M.index := by
  rw [← relIndex_sup_normal M N]
  exact Subgroup.relIndex_dvd_index_of_le le_sup_left

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relIndex_inf_normal_dvd {G : Type} [Group G] [Finite G]
    (M L N : Subgroup G) [N.Normal] : M.relIndex (L ⊓ N) ∣ M.relIndex L := by
  have eq_subgroups : (L ⊓ N).subgroupOf L = N.subgroupOf L := by ext x; simp
  have : ((L ⊓ N).subgroupOf L).Normal := by
    rw [eq_subgroups]
    infer_instance
  have h := relIndex_dvd_index_normal_right (M.subgroupOf L) ((L ⊓ N).subgroupOf L)
  change M.relIndex (L ⊓ N) ∣ (M.subgroupOf L).index
  simpa only [Subgroup.relIndex_subgroupOf inf_le_left] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relIndex_five_options_of_unique {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_five : M.index = 5) (not_le : ¬ L ≤ M) :
    M.relIndex L = 3 ∨ M.relIndex L = 5 := by
  have h0 : M.relIndex L ≠ 0 := (M.subgroupOf L).index_ne_zero_of_finite
  have h1 : M.relIndex L ≠ 1 := fun h => not_le (Subgroup.relIndex_eq_one.mp h)
  have h2 : M.relIndex L ≠ 2 := by
    intro h
    have hn : (M.subgroupOf L).Normal := (M.subgroupOf L).normal_of_index_eq_two h
    exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)
  have h4 : M.relIndex L ≠ 4 := by
    intro h
    apply relIndex_add_one_ne_index_of_unique H M L unique hHM hHL not_le
    omega
  have upper : M.relIndex L ≤ 5 := by
    have h := Subgroup.relIndex_le_of_le_right (H := M) (K := L) (L := ⊤) le_top
      (by simpa only [Subgroup.relIndex_top_right] using M.index_ne_zero_of_finite)
    simpa only [Subgroup.relIndex_top_right, index_five] using h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relIndex_five_stable_in_cyclic_kernel {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_five : M.index = 5) (not_le : ¬ L ≤ M) :
    M.relIndex (L ⊓ N) = M.relIndex L := by
  have original := relIndex_five_options_of_unique H M L unique hHM hHL maximal nonnormal index_five not_le
  have not_le' := not_le_inf_cyclic_kernel H N M L unique hHM hHL maximal nonnormal not_le
  have restricted := relIndex_five_options_of_unique H M (L ⊓ N) unique hHM (le_inf hHL hHN)
    maximal nonnormal index_five not_le'
  have divides := relIndex_inf_normal_dvd M L N
  rcases original with ho | ho <;> rcases restricted with hr | hr <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem intersection_sup_normal_index_five {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_five : M.index = 5) (hne : M ≠ L) :
    (M ⊓ L) ⊔ N = ⊤ := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr := relIndex_five_stable_in_cyclic_kernel H N M L hHN unique hHM hHL hM hMn index_five not_le
  have hLN := maximal_sup_normal_of_cyclic N L hL hLn
  have hLidx := relIndex_eq_index_of_normal_sup N L hLN
  have hrel := Subgroup.relIndex_inf_mul_relIndex M L N
  rw [hr, hLidx] at hrel
  have hi := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  rw [Subgroup.inf_relIndex_right] at hi
  apply sup_eq_top_of_full_relIndex (M ⊓ L) N
  exact hrel.symm.trans hi



set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- An index-three overgroup excludes the deficient index-five intersection at index ten. -/
theorem relIndex_five_ten_of_three {G : Type} [Group G] [Finite G]
    (H A M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHA : H ≤ A) (hHM : H ≤ M) (hHL : H ≤ L)
    (hA : IsCoatom A) (hM : IsCoatom M) (hL : IsCoatom L)
    (hAn : ¬ A.Normal) (hMn : ¬ M.Normal) (hLn : ¬ L.Normal)
    (index_three : A.index = 3) (index_five : M.index = 5) (index_ten : L.index = 10) :
    M.relIndex L = 5 := by
  have hAM : A ≠ M := by intro h; have := congrArg Subgroup.index h; omega
  have hAL : A ≠ L := by intro h; have := congrArg Subgroup.index h; omega
  have hML : M ≠ L := by intro h; have := congrArg Subgroup.index h; omega
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hML.symm))
  rcases relIndex_five_options_of_unique H M L unique hHM hHL hM hMn index_five not_le with hr | hr
  · exfalso
    have hI : (M ⊓ L).index = 30 := by
      have h := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
      rw [Subgroup.inf_relIndex_right, hr, index_ten] at h
      exact h.symm
    have hJ : (A ⊓ L).index = 30 := by
      simpa only [index_ten] using index_inf_three_mul H A L unique hHA hHL hA hL hAn index_three hAL
    have heq : M ⊓ L = A ⊓ L := index_injective_over H unique (le_inf hHM hHL)
      (le_inf hHA hHL) (hI.trans hJ.symm)
    let K := A ⊓ M
    have hK : K.index = 15 := by
      simpa only [K, index_five] using index_inf_three_mul H A M unique hHA hHM hA hM hAn index_three hAM
    have meet : L ⊓ K = M ⊓ L := by
      apply le_antisymm
      · exact le_inf (inf_le_right.trans inf_le_right) inf_le_left
      · apply le_inf inf_le_right
        apply le_inf ?_ inf_le_left
        rw [heq]
        exact inf_le_left
    have relative_two : L.relIndex K = 2 := by
      have h := Subgroup.relIndex_mul_index (H := L ⊓ K) (K := K) inf_le_right
      rw [Subgroup.inf_relIndex_right, meet, hI, hK] at h
      omega
    have not_le_K : ¬ K ≤ L := by
      intro h
      have h1 := Subgroup.relIndex_eq_one.mpr h
      omega
    have normal : (L.subgroupOf K).Normal := (L.subgroupOf K).normal_of_index_eq_two relative_two
    exact hLn (normal_of_normal_intersection H L K unique hHL (le_inf hHA hHM) hL not_le_K normal)
  · exact hr



set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bad_lifts_intersection_five_ratio {G : Type} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_five : M.index = 5) (hne : M ≠ L)
    (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} : ℚ) =
      (Nat.card N : ℚ) / ((M.relIndex L * L.index : ℕ) : ℚ) := by
  have hs := intersection_sup_normal_index_five H N M L hHN unique hHM hHL hM hL hMn hLn index_five hne
  have hi : (M ⊓ L).index = M.relIndex L * L.index := by
    have h := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
    rw [Subgroup.inf_relIndex_right] at h
    exact h.symm
  simpa only [Subgroup.mem_inf, hi] using bad_lifts_ratio_of_sup N (M ⊓ L) hs x




set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- A proper sub-overgroup cannot have the index of a maximal overgroup. -/
theorem index_ne_coatom_of_lt {G : Type} [Group G] [Finite G]
    (H R M J : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (hHR : H ≤ R) (hHJ : H ≤ J) (hRM : R < M) (hM : M ≠ ⊤) (hJ : IsCoatom J) :
    R.index ≠ J.index := by
  intro hi
  have he := index_injective_over H unique hHR hHJ hi
  rw [he] at hRM
  exact hM (hJ.2 M hRM)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Relative indices against an index-six nonnormal maximal overgroup are 3, 4, or 6. -/
theorem relIndex_six_options_of_unique {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_six : M.index = 6) (not_le : ¬ L ≤ M) :
    M.relIndex L = 3 ∨ M.relIndex L = 4 ∨ M.relIndex L = 6 := by
  have h0 : M.relIndex L ≠ 0 := (M.subgroupOf L).index_ne_zero_of_finite
  have h1 : M.relIndex L ≠ 1 := fun h => not_le (Subgroup.relIndex_eq_one.mp h)
  have h2 : M.relIndex L ≠ 2 := by
    intro h
    have hn : (M.subgroupOf L).Normal := (M.subgroupOf L).normal_of_index_eq_two h
    exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)
  have h5 : M.relIndex L ≠ 5 := by
    intro h
    apply relIndex_add_one_ne_index_of_unique H M L unique hHM hHL not_le
    omega
  have upper : M.relIndex L ≤ 6 := by
    have h := Subgroup.relIndex_le_of_le_right (H := M) (K := L) (L := ⊤) le_top
      (by simpa only [Subgroup.relIndex_top_right] using M.index_ne_zero_of_finite)
    simpa only [Subgroup.relIndex_top_right, index_six] using h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The loss of relative index in a normal kernel is the index of the enlarged intersection. -/
theorem relIndex_kernel_mul_sup_index {G : Type} [Group G] [Finite G]
    (N M L : Subgroup G) [N.Normal] (hLN : L ⊔ N = ⊤) :
    M.relIndex (L ⊓ N) * ((M ⊓ L) ⊔ N).index = M.relIndex L := by
  have ln := relIndex_eq_index_of_normal_sup N L hLN
  have first := Subgroup.relIndex_mul_index (H := M ⊓ (L ⊓ N)) (K := L ⊓ N) inf_le_right
  rw [Subgroup.inf_relIndex_right] at first
  have second := Subgroup.relIndex_mul_index (H := L ⊓ N) (K := N) inf_le_right
  rw [Subgroup.inf_relIndex_right, ln] at second
  have third := Subgroup.relIndex_mul_index (H := (M ⊓ L) ⊓ N) (K := N) inf_le_right
  rw [Subgroup.inf_relIndex_right] at third
  have kn : (M ⊓ L).relIndex N = M.relIndex (L ⊓ N) * L.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
    calc
      (M ⊓ L).relIndex N * N.index = ((M ⊓ L) ⊓ N).index := third
      _ = (M ⊓ (L ⊓ N)).index := by rw [inf_assoc]
      _ = M.relIndex (L ⊓ N) * (L ⊓ N).index := first.symm
      _ = (M.relIndex (L ⊓ N) * L.index) * N.index := by rw [← second]; ring
  have tower := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := (M ⊓ L) ⊔ N) le_sup_left
  rw [relIndex_sup_normal, kn] at tower
  have ml := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  rw [Subgroup.inf_relIndex_right] at ml
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero L.index_ne_zero_of_finite)
  calc
    (M.relIndex (L ⊓ N) * ((M ⊓ L) ⊔ N).index) * L.index =
        (M.relIndex (L ⊓ N) * L.index) * ((M ⊓ L) ⊔ N).index := by ring
    _ = (M ⊓ L).index := tower
    _ = M.relIndex L * L.index := ml.symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- An index-twelve maximal overgroup prevents cyclic-kernel collapse at index six. -/
theorem intersection_sup_normal_index_six_of_twelve {G : Type} [Group G] [Finite G]
    (H N M L J : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hHJ : H ≤ J)
    (hM : IsCoatom M) (hL : IsCoatom L) (hJ : IsCoatom J)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal)
    (index_six : M.index = 6) (index_twelve : J.index = 12) (hne : M ≠ L) :
    (M ⊓ L) ⊔ N = ⊤ := by
  let E := (M ⊓ L) ⊔ N
  have not_le : ¬ L ≤ M := fun h => hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have not_le' := not_le_inf_cyclic_kernel H N M L unique hHM hHL hM hMn not_le
  have opts := relIndex_six_options_of_unique H M L unique hHM hHL hM hMn index_six not_le
  have optsN := relIndex_six_options_of_unique H M (L ⊓ N) unique hHM
    (le_inf hHL hHN) hM hMn index_six not_le'
  have hLN := maximal_sup_normal_of_cyclic N L hL hLn
  have product : M.relIndex (L ⊓ N) * E.index = M.relIndex L :=
    relIndex_kernel_mul_sup_index N M L hLN
  have small : E.index = 1 ∨ E.index = 2 := by
    rcases optsN with a | a | a <;> rw [a] at product <;>
      rcases opts with b | b | b <;> rw [b] at product <;> omega
  rcases small with one | two
  · exact Subgroup.index_eq_one.mp one
  · have : E.Normal := normal_of_contains_cyclic_kernel N E le_sup_right
    have hMN := maximal_sup_normal_of_cyclic N M hM hMn
    have hME : M ⊔ E = ⊤ := by
      apply top_unique
      rw [← hMN]
      exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
    have er : E.relIndex M = E.index := by
      rw [← Subgroup.relIndex_sup_right M E, hME, Subgroup.relIndex_top_right]
    have meet_index : (M ⊓ E).index = 12 := by
      have tower := Subgroup.relIndex_mul_index (H := M ⊓ E) (K := M) inf_le_left
      rw [Subgroup.inf_relIndex_left, er, two, index_six] at tower
      omega
    have proper : M ⊓ E < M := by
      apply lt_of_le_of_ne inf_le_left
      intro eq
      have hi := congrArg Subgroup.index eq
      rw [meet_index, index_six] at hi
      omega
    exact False.elim ((index_ne_coatom_of_lt H (M ⊓ E) M J unique
      (le_inf hHM (hHN.trans le_sup_right)) hHJ proper hM.ne_top hJ)
      (meet_index.trans index_twelve.symm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The same hypothesis preserves every index-six relative index in the cyclic kernel. -/
theorem relIndex_six_stable_of_twelve {G : Type} [Group G] [Finite G]
    (H N M L J : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hHJ : H ≤ J)
    (hM : IsCoatom M) (hL : IsCoatom L) (hJ : IsCoatom J)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal)
    (index_six : M.index = 6) (index_twelve : J.index = 12) (hne : M ≠ L) :
    M.relIndex (L ⊓ N) = M.relIndex L := by
  have ht := intersection_sup_normal_index_six_of_twelve H N M L J hHN unique
    hHM hHL hHJ hM hL hJ hMn hLn index_six index_twelve hne
  have product := relIndex_kernel_mul_sup_index N M L (maximal_sup_normal_of_cyclic N L hL hLn)
  simpa only [ht, Subgroup.index_top, mul_one] using product


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The intersection of two distinct maximal overgroups cannot share a third maximal index. -/
theorem intersection_index_ne_maximal {G : Type} [Group G] [Finite G]
    (H M L J : Subgroup G)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hHJ : H ≤ J)
    (hM : IsCoatom M) (hL : IsCoatom L) (hJ : IsCoatom J) (hne : M ≠ L) :
    (M ⊓ L).index ≠ J.index := by
  have not_le : ¬ M ≤ L := by
    intro h
    exact hL.ne_top (hM.2 L (lt_of_le_of_ne h hne))
  have proper : M ⊓ L < M := by
    apply lt_of_le_of_ne inf_le_left
    intro eq
    apply not_le
    rw [← eq]
    exact inf_le_right
  exact index_ne_coatom_of_lt H (M ⊓ L) M J unique (le_inf hHM hHL) hHJ proper hM.ne_top hJ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- If an index-three maximal overgroup is present, no other two maximal indices differ by a factor three. -/
theorem index_three_mul_ne_maximal {G : Type} [Group G] [Finite G]
    (H M L J : Subgroup G)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hHJ : H ≤ J)
    (hM : IsCoatom M) (hL : IsCoatom L) (hJ : IsCoatom J)
    (nonnormal : ¬ M.Normal) (index_three : M.index = 3) (hne : M ≠ L) :
    3 * L.index ≠ J.index := by
  rw [← index_inf_three_mul H M L unique hHM hHL hM hL nonnormal index_three hne]
  exact intersection_index_ne_maximal H M L J unique hHM hHL hHJ hM hL hJ hne

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The analogous forbidden product for an index-four maximal overgroup. -/
theorem index_four_mul_ne_maximal {G : Type} [Group G] [Finite G]
    (H M L J : Subgroup G)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hHJ : H ≤ J)
    (hM : IsCoatom M) (hL : IsCoatom L) (hJ : IsCoatom J)
    (nonnormal : ¬ M.Normal) (index_four : M.index = 4) (hne : M ≠ L) :
    4 * L.index ≠ J.index := by
  rw [← index_inf_four_mul H M L unique hHM hHL hM hL nonnormal index_four hne]
  exact intersection_index_ne_maximal H M L J unique hHM hHL hHJ hM hL hJ hne


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Two ways to compute the index of an intersection. -/
theorem relIndex_mul_index_swap {G : Type} [Group G] [Finite G]
    (M L : Subgroup G) : M.relIndex L * L.index = L.relIndex M * M.index := by
  have left := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  have right := Subgroup.relIndex_mul_index (H := L ⊓ M) (K := M) inf_le_right
  rw [Subgroup.inf_relIndex_right] at left right
  rw [inf_comm] at right
  exact left.trans right.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Restricting an index-eight maximal subgroup inside an index-six one gives index four or eight. -/
theorem eight_inside_six_options {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (h6 : M.index = 6) (h8 : L.index = 8) :
    L.relIndex M = 4 ∨ L.relIndex M = 8 := by
  have hne : M ≠ L := by intro h; have := congrArg Subgroup.index h; omega
  have not_le : ¬ L ≤ M := fun h => hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have opts := relIndex_six_options_of_unique H M L unique hHM hHL hM hMn h6 not_le
  have product := relIndex_mul_index_swap M L
  rw [h6,h8] at product
  rcases opts with h | h | h <;> rw [h] at product <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The corresponding restricted index for an index-nine maximal subgroup is six or nine. -/
theorem nine_inside_six_options {G : Type} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (h6 : M.index = 6) (h9 : L.index = 9) :
    L.relIndex M = 6 ∨ L.relIndex M = 9 := by
  have hne : M ≠ L := by intro h; have := congrArg Subgroup.index h; omega
  have not_le : ¬ L ≤ M := fun h => hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have opts := relIndex_six_options_of_unique H M L unique hHM hHL hM hMn h6 not_le
  have product := relIndex_mul_index_swap M L
  rw [h6,h9] at product
  rcases opts with h | h | h <;> rw [h] at product <;> omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bad_lifts_intersection_six_ratio {G : Type} [Group G] [Finite G]
    (H N M L J : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K Q : Subgroup G, H ≤ K → H ≤ Q → Nat.card K = Nat.card Q → K = Q)
    (hHM : H ≤ M) (hHL : H ≤ L) (hHJ : H ≤ J)
    (hM : IsCoatom M) (hL : IsCoatom L) (hJ : IsCoatom J)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_six : M.index = 6)
    (index_twelve : J.index = 12) (hne : M ≠ L) (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} : ℚ) =
      (Nat.card N : ℚ) / ((M.relIndex L * L.index : ℕ) : ℚ) := by
  have hs := intersection_sup_normal_index_six_of_twelve H N M L J hHN unique
    hHM hHL hHJ hM hL hJ hMn hLn index_six index_twelve hne
  have hi : (M ⊓ L).index = M.relIndex L * L.index := by
    have h := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
    rw [Subgroup.inf_relIndex_right] at h
    exact h.symm
  simpa only [Subgroup.mem_inf,hi] using bad_lifts_ratio_of_sup N (M ⊓ L) hs x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exists_lift_avoiding_fifteen {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    (few : S.card ≤ 15) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) :
    ∃ z : N, ∀ M ∈ S, (z : G) * x ∉ M := by
  classical
  have : IsCyclic (G ⧸ N) := cyclic_of_unique_card (unique_card_quotient H N hHN unique)
  have maximal : ∀ M ∈ S, IsCoatom M := fun M hM => (hS M hM).1
  have lower : ∀ M ∈ S, 3 ≤ M.index := fun M hM => three_le_index_of_nonnormal M (hS M hM).2.2
  have inj : Set.InjOn (fun M : Subgroup G => M.index) (S : Set (Subgroup G)) := by
    intro M hM L hL he
    exact index_injective_over H unique (hS M hM).2.1 (hS L hL).2.1 he
  let : Fintype G := Fintype.ofFinite G
  let : DecidableEq N := fun a b => Classical.propDecidable (a = b)
  let A := S.filter (fun M => ∃ z : N, (z : G) * x ∈ M)
  let D := A.image (fun M => M.index)
  have hcard : D.card ≤ 15 :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans few)
  have hl : ∀ d ∈ D, 3 ≤ d := by
    intro d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    exact lower M (Finset.mem_filter.mp hM).1
  have data (d : ℕ) : ∃ P : Subgroup N, ∃ b : N,
      d ∈ D → P.index = d ∧ ∀ M ∈ A, M.index = d →
        ∀ z : N, ((z : G) * x ∈ M ↔ z * b⁻¹ ∈ P) := by
    by_cases hd : d ∈ D
    · obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hMS, b, hb⟩ := Finset.mem_filter.mp hM
      have hdata := bad_lifts_coset_data N M x (maximal M hMS) hx b hb
      refine ⟨M.subgroupOf N, b, fun _ => ⟨hdata.1, ?_⟩⟩
      intro L hL he z
      have hLM : L = M := inj (Finset.mem_filter.mp hL).1 hMS he
      subst L
      exact hdata.2 z
    · exact ⟨⊥, 1, fun h => False.elim (hd h)⟩
  choose P b hp using data
  have uniform : 3 ∈ D → ∀ d ∈ D, d ≠ 3 →
      (((Finset.univ.filter (fun z : N => z * (b 3)⁻¹ ∈ P 3)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d))).card : ℚ) =
        (Nat.card N : ℚ) / ((3 * d : ℕ) : ℚ) := by
    intro h3 d hd hd3
    obtain ⟨M, hMA, hMi⟩ := Finset.mem_image.mp h3
    obtain ⟨L, hLA, hLi⟩ := Finset.mem_image.mp hd
    have hMS := (Finset.mem_filter.mp hMA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hML : M ≠ L := by
      intro he
      exact hd3 (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    have ratio := bad_lifts_intersection_three_ratio H N M L unique
      (hS M hMS).2.1 (hS L hLS).2.1 (hS M hMS).1 (hS L hLS).1
      (hS M hMS).2.2 (hS L hLS).2.2 hMi hML x
    rw [hLi] at ratio
    have heq : (Finset.univ.filter (fun z : N => z * (b 3)⁻¹ ∈ P 3)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d)) =
        Finset.univ.filter (fun z : N => (z : G) * x ∈ M ∧ (z : G) * x ∈ L) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((hp 3 h3).2 M hMA hMi z).symm.and ((hp d hd).2 L hLA hLi z).symm
    rw [heq]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using ratio
  have uniform_four : 4 ∈ D → ∀ d ∈ D, d ≠ 4 →
      (((Finset.univ.filter (fun z : N => z * (b 4)⁻¹ ∈ P 4)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d))).card : ℚ) =
        (Nat.card N : ℚ) / ((4 * d : ℕ) : ℚ) := by
    intro h4 d hd hd4
    obtain ⟨M, hMA, hMi⟩ := Finset.mem_image.mp h4
    obtain ⟨L, hLA, hLi⟩ := Finset.mem_image.mp hd
    have hMS := (Finset.mem_filter.mp hMA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hML : M ≠ L := by
      intro he
      exact hd4 (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    have ratio := bad_lifts_intersection_four_ratio H N M L hHN unique
      (hS M hMS).2.1 (hS L hLS).2.1 (hS M hMS).1 (hS L hLS).1
      (hS M hMS).2.2 (hS L hLS).2.2 hMi hML x
    rw [hLi] at ratio
    have heq : (Finset.univ.filter (fun z : N => z * (b 4)⁻¹ ∈ P 4)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d)) =
        Finset.univ.filter (fun z : N => (z : G) * x ∈ M ∧ (z : G) * x ∈ L) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((hp 4 h4).2 M hMA hMi z).symm.and ((hp d hd).2 L hLA hLi z).symm
    rw [heq]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using ratio
  have uniform_five : 5 ∈ D → ∀ d ∈ D, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ D ∧ d = 10) → r = 5) ∧
      (Nat.card {z : N // z * (b 5)⁻¹ ∈ P 5 ∧ z * (b d)⁻¹ ∈ P d} : ℚ) =
        (Nat.card N : ℚ) / ((r * d : ℕ) : ℚ) := by
    intro h5 d hd hd5
    obtain ⟨M, hMA, hMi⟩ := Finset.mem_image.mp h5
    obtain ⟨L, hLA, hLi⟩ := Finset.mem_image.mp hd
    have hMS := (Finset.mem_filter.mp hMA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hML : M ≠ L := by
      intro he
      exact hd5 (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    have not_le : ¬ L ≤ M := by
      intro h
      exact (hS M hMS).1.ne_top ((hS L hLS).1.2 M (lt_of_le_of_ne h hML.symm))
    have options := relIndex_five_options_of_unique H M L unique (hS M hMS).2.1
      (hS L hLS).2.1 (hS M hMS).1 (hS M hMS).2.2 hMi not_le
    refine ⟨M.relIndex L, options, ?_, ?_⟩
    · rintro ⟨h3, hd10⟩
      obtain ⟨J, hJA, hJi⟩ := Finset.mem_image.mp h3
      have hJS := (Finset.mem_filter.mp hJA).1
      exact relIndex_five_ten_of_three H J M L unique
        (hS J hJS).2.1 (hS M hMS).2.1 (hS L hLS).2.1
        (hS J hJS).1 (hS M hMS).1 (hS L hLS).1
        (hS J hJS).2.2 (hS M hMS).2.2 (hS L hLS).2.2 hJi hMi (hLi.trans hd10)
    · have count := bad_lifts_intersection_five_ratio H N M L hHN unique
        (hS M hMS).2.1 (hS L hLS).2.1 (hS M hMS).1 (hS L hLS).1
        (hS M hMS).2.2 (hS L hLS).2.2 hMi hML x
      rw [hLi] at count
      have cardeq : Nat.card {z : N // z * (b 5)⁻¹ ∈ P 5 ∧ z * (b d)⁻¹ ∈ P d} =
          Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} := by
        apply Nat.card_congr
        exact Equiv.subtypeEquiv (Equiv.refl N) (fun z =>
          ((hp 5 h5).2 M hMA hMi z).symm.and ((hp d hd).2 L hLA hLi z).symm)
      exact (congrArg (fun n : ℕ => (n : ℚ)) cardeq).trans count
  have uniform_six : 6 ∈ D → 12 ∈ D → ∀ d ∈ D, d ≠ 6 → ∃ r : ℕ,
      (r = 3 ∨ r = 4 ∨ r = 6) ∧
      (Nat.card {z : N // z * (b 6)⁻¹ ∈ P 6 ∧ z * (b d)⁻¹ ∈ P d} : ℚ) =
        (Nat.card N : ℚ) / ((r * d : ℕ) : ℚ) := by
    intro h6 h12 d hd hd6
    obtain ⟨M,hMA,hMi⟩ := Finset.mem_image.mp h6
    obtain ⟨J,hJA,hJi⟩ := Finset.mem_image.mp h12
    obtain ⟨L,hLA,hLi⟩ := Finset.mem_image.mp hd
    have hMS := (Finset.mem_filter.mp hMA).1
    have hJS := (Finset.mem_filter.mp hJA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hML : M ≠ L := by
      intro he
      exact hd6 (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    have not_le : ¬ L ≤ M := fun h => (hS M hMS).1.ne_top
      ((hS L hLS).1.2 M (lt_of_le_of_ne h hML.symm))
    have options := relIndex_six_options_of_unique H M L unique (hS M hMS).2.1
      (hS L hLS).2.1 (hS M hMS).1 (hS M hMS).2.2 hMi not_le
    refine ⟨M.relIndex L,options,?_⟩
    have count := bad_lifts_intersection_six_ratio H N M L J hHN unique
      (hS M hMS).2.1 (hS L hLS).2.1 (hS J hJS).2.1
      (hS M hMS).1 (hS L hLS).1 (hS J hJS).1
      (hS M hMS).2.2 (hS L hLS).2.2 hMi hJi hML x
    rw [hLi] at count
    have cards : Nat.card {z : N // z * (b 6)⁻¹ ∈ P 6 ∧ z * (b d)⁻¹ ∈ P d} =
        Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquiv (Equiv.refl N) (fun z =>
        ((hp 6 h6).2 M hMA hMi z).symm.and ((hp d hd).2 L hLA hLi z).symm)
    exact (congrArg (fun n : ℕ => (n : ℚ)) cards).trans count
  have forbidden_products : ∀ c ∈ D, c = 3 ∨ c = 4 → ∀ d ∈ D, d ≠ c → c * d ∉ D := by
    intro c hc hsmall d hd hdc hprod
    obtain ⟨M,hMA,hMi⟩ := Finset.mem_image.mp hc
    obtain ⟨L,hLA,hLi⟩ := Finset.mem_image.mp hd
    obtain ⟨J,hJA,hJi⟩ := Finset.mem_image.mp hprod
    have hMS := (Finset.mem_filter.mp hMA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hJS := (Finset.mem_filter.mp hJA).1
    have hML : M ≠ L := by
      intro he
      exact hdc (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    rcases hsmall with rfl | rfl
    · exact (index_three_mul_ne_maximal H M L J unique
        (hS M hMS).2.1 (hS L hLS).2.1 (hS J hJS).2.1
        (hS M hMS).1 (hS L hLS).1 (hS J hJS).1 (hS M hMS).2.2 hMi hML)
        (by rw [hLi,hJi])
    · exact (index_four_mul_ne_maximal H M L J unique
        (hS M hMS).2.1 (hS L hLS).2.1 (hS J hJS).2.1
        (hS M hMS).1 (hS L hLS).1 (hS J hJS).1 (hS M hMS).2.2 hMi hML)
        (by rw [hLi,hJi])
  obtain ⟨z,hz⟩ := CosetCover.fifteen_cosets_do_not_cover D hl hcard P b
    (fun d hd => (hp d hd).1) uniform uniform_four uniform_five uniform_six forbidden_products
  refine ⟨z, ?_⟩
  intro M hM hmem
  have hMA : M ∈ A := Finset.mem_filter.mpr ⟨hM, z, hmem⟩
  have hd : M.index ∈ D := Finset.mem_image.mpr ⟨M, hMA, rfl⟩
  exact hz M.index hd (((hp M.index hd).2 M hMA rfl z).mp hmem)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The full fifteen-exception case, using the index-three and index-four structural overlaps. -/
theorem relative_cyclic_fifteen_from_certificates {G : Type} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 15) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 15 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K => by
    by_contra hn
    exact K.property.2.2 ((mem K.val).mpr ⟨K.property.1, K.property.2.1, hn⟩)
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨z, avoid⟩ := exists_lift_avoiding_fifteen H N hHN unique S
    (fun M hM => (mem M).mp hM) hcard x hx
  let g : G := (z : G) * x
  have hg : N ⊔ Subgroup.zpowers g = ⊤ := by
    have hxmem : x ∈ N ⊔ Subgroup.zpowers g := by
      have h₁ : (z : G)⁻¹ ∈ N ⊔ Subgroup.zpowers g := Subgroup.mem_sup_left (N.inv_mem z.property)
      have h₂ : g ∈ N ⊔ Subgroup.zpowers g := Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
      simpa [g, mul_assoc] using (N ⊔ Subgroup.zpowers g).mul_mem h₁ h₂
    apply top_unique
    rw [← hx]
    exact sup_le le_sup_left (Subgroup.zpowers_le.mpr hxmem)
  refine ⟨g, ?_⟩
  rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with h | ⟨K, hK, hle⟩
  · exact h
  · have hHK : H ≤ K := le_sup_left.trans hle
    have hgK : g ∈ K := hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hKS : K ∉ S := fun hmem => avoid K hmem hgK
    have hNK : N ≤ K := iInf_le (fun L : I => L.val) ⟨K, hK, hHK, hKS⟩
    have htop : ⊤ ≤ K := by
      rw [← hg]
      exact sup_le hNK (Subgroup.zpowers_le.mpr hgK)
    exact False.elim (hK.ne_top (top_unique htop))










end RelativeCyclic

open scoped BigOperators Classical

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Unconditional fifteen-exception theorem, using the kernel-checked certificate family. -/
theorem relative_cyclic_of_at_most_fifteen_nonnormal {G : Type} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 15) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  RelativeCyclic.relative_cyclic_fifteen_from_certificates
    H unique few

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relative_cyclic_of_at_most_fourteen_nonnormal {G : Type} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 14) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_fifteen_nonnormal H unique (few.trans (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relative_cyclic_of_at_most_thirteen_nonnormal {G : Type} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 13) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_fifteen_nonnormal H unique (few.trans (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relative_cyclic_of_at_most_twelve_nonnormal {G : Type} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 12) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_fifteen_nonnormal H unique (few.trans (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relative_cyclic_of_nilpotent {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  apply relative_cyclic_of_at_most_fifteen_nonnormal H unique
  have normal (M : Subgroup G) (hM : IsCoatom M) : M.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 2 rfl rfl).mp inferInstance M hM
  have empty : IsEmpty {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} :=
    ⟨fun M => M.property.2.2 (normal M.val M.property.1)⟩
  have zero : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl empty)
  rw [zero]
  decide

/-- Exactly sixteen exceptional maximal overgroups, with reciprocal indices summing to at least one. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    bad.card = 16 → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- At least seventeen exceptional maximal overgroups, with reciprocal indices summing to at least one. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    17 ≤ bad.card → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → OMA.R_mo_206188_R1.H2 := by
  intro sixteen seventeen G _ _ H hH unique
  classical
  let : Fintype G := Fintype.ofFinite G
  let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ bad ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [bad]
  by_cases hsum : (∑ M ∈ bad, (1 : ℚ) / M.index) < 1
  · apply RelativeCyclic.relative_cyclic_of_small_exceptional_sum H bad unique
      (fun M hM => ((mem M).mp hM).1)
    · intro K hK hHK hKb
      by_contra hn
      exact hKb ((mem K).mpr ⟨hK,hHK,hn⟩)
    · exact hsum
  · have hge : (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index := le_of_not_gt hsum
    by_cases few : bad.card ≤ 15
    · apply relative_cyclic_of_at_most_fifteen_nonnormal H unique
      simpa [bad,Nat.card_eq_fintype_card,Fintype.card_subtype] using few
    · by_cases exact_sixteen : bad.card = 16
      · exact sixteen G H hH unique exact_sixteen hge
      · exact seventeen G H hH unique (by change 17 ≤ bad.card; omega) hge

end

end OMA.R_mo_206188_R1_H2_R2
