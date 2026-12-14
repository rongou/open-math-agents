-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_322045

namespace MO322045Proof

open OMA.S_mo_322045

abbrev V3 := ZMod 2 × ZMod 2 × ZMod 2

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma v3_add_self (x : V3) : x + x = 0 := by
  revert x
  decide

private lemma v3_add_eq_zero (x y : V3) : x + y = 0 ↔ x = y := by
  revert x y
  decide

private lemma v3_triple_add (x : V3) : x + x + x = x := by
  revert x
  decide

private lemma v3_quad_add (x : V3) : x + x + x + x = 0 := by
  revert x
  decide

private def e8 : V3 ≃ Fin 8 where
  toFun v := ⟨v.1.val + 2 * v.2.1.val + 4 * v.2.2.val, by
    have h1 := v.1.val_lt
    have h2 := v.2.1.val_lt
    have h3 := v.2.2.val_lt
    omega⟩
  invFun i := ((i.val % 2 : ℕ), ((i.val / 2) % 2 : ℕ), ((i.val / 4) % 2 : ℕ))
  left_inv := by decide
  right_inv := by decide

private def IsBasis (B : Finset V3) : Prop :=
  B.card = 4 ∧ ∑ x ∈ B, x ≠ 0

private instance : DecidablePred IsBasis := fun B =>
  inferInstanceAs (Decidable (B.card = 4 ∧ ∑ x ∈ B, x ≠ 0))

private def IsAffineEquiv (f : V3 ≃ V3) : Prop :=
  ∀ x y z : V3, f (x + y + z) = f x + f y + f z

private def affFun (p0 p1 p2 p3 : V3) (c : V3) : V3 :=
  p0 + c.1 • (p1 + p0) + c.2.1 • (p2 + p0) + c.2.2 • (p3 + p0)

private lemma affFun_triple (p0 p1 p2 p3 a b c : V3) :
    affFun p0 p1 p2 p3 (a + b + c) =
      affFun p0 p1 p2 p3 a + affFun p0 p1 p2 p3 b + affFun p0 p1 p2 p3 c := by
  calc affFun p0 p1 p2 p3 (a + b + c)
      = (p0 + p0 + p0) + (a.1 + b.1 + c.1) • (p1 + p0) +
          (a.2.1 + b.2.1 + c.2.1) • (p2 + p0) + (a.2.2 + b.2.2 + c.2.2) • (p3 + p0) := by
            simp only [affFun, Prod.fst_add, Prod.snd_add, v3_triple_add]
    _ = affFun p0 p1 p2 p3 a + affFun p0 p1 p2 p3 b + affFun p0 p1 p2 p3 c := by
            simp only [affFun, add_smul]
            abel

private lemma affFun_000 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (0, 0, 0) = p0 := by
  simp [affFun]

private lemma affFun_100 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (1, 0, 0) = p1 := by
  simp only [affFun, one_smul, zero_smul, add_zero]
  have h : p0 + (p1 + p0) = p1 + (p0 + p0) := by abel
  rw [h, v3_add_self, add_zero]

private lemma affFun_010 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (0, 1, 0) = p2 := by
  simp only [affFun, one_smul, zero_smul, add_zero]
  have h : p0 + (p2 + p0) = p2 + (p0 + p0) := by abel
  rw [h, v3_add_self, add_zero]

private lemma affFun_001 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (0, 0, 1) = p3 := by
  simp only [affFun, one_smul, zero_smul, add_zero]
  have h : p0 + (p3 + p0) = p3 + (p0 + p0) := by abel
  rw [h, v3_add_self, add_zero]

private lemma affFun_110 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (1, 1, 0) = p0 + p1 + p2 := by
  simp only [affFun, one_smul, zero_smul, add_zero]
  have h : p0 + (p1 + p0) + (p2 + p0) = p0 + p1 + p2 + (p0 + p0) := by abel
  rw [h, v3_add_self, add_zero]

private lemma affFun_101 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (1, 0, 1) = p0 + p1 + p3 := by
  simp only [affFun, one_smul, zero_smul, add_zero]
  have h : p0 + (p1 + p0) + (p3 + p0) = p0 + p1 + p3 + (p0 + p0) := by abel
  rw [h, v3_add_self, add_zero]

private lemma affFun_011 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (0, 1, 1) = p0 + p2 + p3 := by
  simp only [affFun, one_smul, zero_smul, add_zero]
  have h : p0 + (p2 + p0) + (p3 + p0) = p0 + p2 + p3 + (p0 + p0) := by abel
  rw [h, v3_add_self, add_zero]

private lemma affFun_111 (p0 p1 p2 p3 : V3) : affFun p0 p1 p2 p3 (1, 1, 1) = p1 + p2 + p3 := by
  simp only [affFun, one_smul]
  have h : p0 + (p1 + p0) + (p2 + p0) + (p3 + p0) = p1 + p2 + p3 + (p0 + p0 + p0 + p0) := by abel
  rw [h, v3_quad_add, add_zero]

private lemma affFun_injective {p0 p1 p2 p3 : V3}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hsum : p0 + p1 + p2 + p3 ≠ 0) :
    Function.Injective (affFun p0 p1 p2 p3) := by
  intro a b hab
  have hdiff : affFun p0 p1 p2 p3 a + affFun p0 p1 p2 p3 b = 0 := by
    rw [hab, v3_add_self]
  have hlin : (a + b).1 • (p1 + p0) + (a + b).2.1 • (p2 + p0) + (a + b).2.2 • (p3 + p0) = 0 := by
    have h1 : affFun p0 p1 p2 p3 a + affFun p0 p1 p2 p3 b =
        (p0 + p0) + ((a + b).1 • (p1 + p0) + (a + b).2.1 • (p2 + p0) + (a + b).2.2 • (p3 + p0)) := by
      simp only [affFun, Prod.fst_add, Prod.snd_add, add_smul]
      abel
    rw [h1, v3_add_self, zero_add] at hdiff
    exact hdiff
  have hd : a + b = 0 := by
    rcases hd_eq : a + b with ⟨d1, d2, d3⟩
    rw [hd_eq] at hlin
    rcases zmod2_cases d1 with rfl | rfl <;>
    rcases zmod2_cases d2 with rfl | rfl <;>
    rcases zmod2_cases d3 with rfl | rfl
    · rfl
    · simp only [zero_smul, one_smul, zero_add] at hlin
      exact absurd ((v3_add_eq_zero p3 p0).mp hlin).symm h03
    · simp only [zero_smul, one_smul, zero_add, add_zero] at hlin
      exact absurd ((v3_add_eq_zero p2 p0).mp hlin).symm h02
    · simp only [zero_smul, one_smul, zero_add] at hlin
      have : p2 + p3 = 0 := by
        have h : (p2 + p0) + (p3 + p0) = (p2 + p3) + (p0 + p0) := by abel
        rw [h, v3_add_self, add_zero] at hlin
        exact hlin
      exact absurd ((v3_add_eq_zero p2 p3).mp this) h23
    · simp only [zero_smul, one_smul, add_zero] at hlin
      exact absurd ((v3_add_eq_zero p1 p0).mp hlin).symm h01
    · simp only [zero_smul, one_smul, add_zero] at hlin
      have : p1 + p3 = 0 := by
        have h : (p1 + p0) + (p3 + p0) = (p1 + p3) + (p0 + p0) := by abel
        rw [h, v3_add_self, add_zero] at hlin
        exact hlin
      exact absurd ((v3_add_eq_zero p1 p3).mp this) h13
    · simp only [zero_smul, one_smul, add_zero] at hlin
      have : p1 + p2 = 0 := by
        have h : (p1 + p0) + (p2 + p0) = (p1 + p2) + (p0 + p0) := by abel
        rw [h, v3_add_self, add_zero] at hlin
        exact hlin
      exact absurd ((v3_add_eq_zero p1 p2).mp this) h12
    · simp only [one_smul] at hlin
      have : p0 + p1 + p2 + p3 = 0 := by
        have h : (p1 + p0) + (p2 + p0) + (p3 + p0) = (p0 + p1 + p2 + p3) + (p0 + p0) := by abel
        rw [h, v3_add_self, add_zero] at hlin
        exact hlin
      exact absurd this hsum
  exact (v3_add_eq_zero a b).mp hd

private noncomputable def affEquiv {p0 p1 p2 p3 : V3}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hsum : p0 + p1 + p2 + p3 ≠ 0) : V3 ≃ V3 :=
  Equiv.ofBijective (affFun p0 p1 p2 p3)
    (Finite.injective_iff_bijective.mp (affFun_injective h01 h02 h03 h12 h13 h23 hsum))

private lemma isAffineEquiv_symm {f : V3 ≃ V3} (hf : IsAffineEquiv f) :
    IsAffineEquiv f.symm := by
  intro x y z
  apply f.injective
  rw [hf, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]

private lemma isAffineEquiv_trans {f g : V3 ≃ V3}
    (hf : IsAffineEquiv f) (hg : IsAffineEquiv g) :
    IsAffineEquiv (f.trans g) := by
  intro x y z
  dsimp only [Equiv.trans_apply]
  rw [hf, hg]

private lemma isBasis_map_of_isAffineEquiv {f : V3 ≃ V3} (hf : IsAffineEquiv f)
    {B : Finset V3} :
    IsBasis (B.map f.toEmbedding) ↔ IsBasis B := by
  unfold IsBasis
  constructor
  · rintro ⟨hcard, hsum⟩
    rw [Finset.card_map] at hcard
    refine ⟨hcard, ?_⟩
    rcases Finset.card_eq_four.mp hcard with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] at hsum
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
    · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · intro h0
        apply hsum
        have h1 : a + b + c = d := by
          have : (a + b + c) + d = 0 := by rw [← h0]; abel
          exact (v3_add_eq_zero _ _).mp this
        have h2 : f a + f b + f c = f d := by rw [← hf, h1]
        have : f a + (f b + (f c + f d)) = (f a + f b + f c) + f d := by abel
        rw [this, h2, v3_add_self]
      · simp [hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    · simp [f.injective.ne hcd]
    · simp [f.injective.ne hbc, f.injective.ne hbd]
    · simp [f.injective.ne hab, f.injective.ne hac, f.injective.ne had]
  · rintro ⟨hcard, hsum⟩
    refine ⟨by rw [Finset.card_map]; exact hcard, ?_⟩
    rcases Finset.card_eq_four.mp hcard with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
      · intro h0
        apply hsum
        have h1 : f a + f b + f c = f d := by
          have : (f a + f b + f c) + f d = 0 := by rw [← h0]; abel
          exact (v3_add_eq_zero _ _).mp this
        have h2 : a + b + c = d := f.injective (by rw [hf, h1])
        have : a + (b + (c + d)) = (a + b + c) + d := by abel
        rw [this, h2, v3_add_self]
      · simp [hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    · simp [f.injective.ne hcd]
    · simp [f.injective.ne hbc, f.injective.ne hbd]
    · simp [f.injective.ne hab, f.injective.ne hac, f.injective.ne had]

private lemma basis_to_tuple {B : Finset V3} (hB : IsBasis B) :
    ∃ p0 p1 p2 p3 : V3,
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      p0 + p1 + p2 + p3 ≠ 0 ∧ B = {p0, p1, p2, p3} := by
  rcases Finset.card_eq_four.mp hB.1 with ⟨p0, p1, p2, p3, h01, h02, h03, h12, h13, h23, hEq⟩
  refine ⟨p0, p1, p2, p3, h01, h02, h03, h12, h13, h23, ?_, hEq⟩
  have hsum := hB.2
  rw [hEq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
  · convert hsum using 1; abel
  · simp [h23]
  · simp [h12, h13]
  · simp [h01, h02, h03]

private lemma exists_affEquiv_map_basis {B1 B2 : Finset V3}
    (h1 : IsBasis B1) (h2 : IsBasis B2) :
    ∃ f : V3 ≃ V3, IsAffineEquiv f ∧ B1.map f.toEmbedding = B2 := by
  rcases basis_to_tuple h1 with ⟨p0, p1, p2, p3, hp01, hp02, hp03, hp12, hp13, hp23, hpsum, rfl⟩
  rcases basis_to_tuple h2 with ⟨q0, q1, q2, q3, hq01, hq02, hq03, hq12, hq13, hq23, hqsum, rfl⟩
  let fp := affEquiv hp01 hp02 hp03 hp12 hp13 hp23 hpsum
  let fq := affEquiv hq01 hq02 hq03 hq12 hq13 hq23 hqsum
  refine ⟨fp.symm.trans fq,
    isAffineEquiv_trans (isAffineEquiv_symm (affFun_triple p0 p1 p2 p3))
      (affFun_triple q0 q1 q2 q3), ?_⟩
  have hfp0 : fp.symm p0 = (0, 0, 0) := fp.symm_apply_eq.mpr (affFun_000 p0 p1 p2 p3).symm
  have hfp1 : fp.symm p1 = (1, 0, 0) := fp.symm_apply_eq.mpr (affFun_100 p0 p1 p2 p3).symm
  have hfp2 : fp.symm p2 = (0, 1, 0) := fp.symm_apply_eq.mpr (affFun_010 p0 p1 p2 p3).symm
  have hfp3 : fp.symm p3 = (0, 0, 1) := fp.symm_apply_eq.mpr (affFun_001 p0 p1 p2 p3).symm
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply, Equiv.trans_apply,
    hfp0, hfp1, hfp2, hfp3]
  change ({affFun q0 q1 q2 q3 (0, 0, 0), affFun q0 q1 q2 q3 (1, 0, 0),
    affFun q0 q1 q2 q3 (0, 1, 0), affFun q0 q1 q2 q3 (0, 0, 1)} : Finset V3) = {q0, q1, q2, q3}
  rw [affFun_000, affFun_100, affFun_010, affFun_001]

private lemma canonical_adj_pair {B1 B2 : Finset V3}
    (h1 : IsBasis B1) (h2 : IsBasis B2) (hinter : (B1 ∩ B2).card = 3) :
    ∃ p0 p1 p2 a : V3,
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ a ∧ p1 ≠ p2 ∧ p1 ≠ a ∧ p2 ≠ a ∧
      p0 + p1 + p2 + a ≠ 0 ∧
      B1 = {p0, p1, p2, a} ∧ B2 = {p0, p1, p2, p1 + p2 + a} := by
  rcases Finset.card_eq_three.mp hinter with ⟨x, y, z, hxy, hxz, hyz, hI⟩
  have hs1 : (B1 \ (B1 ∩ B2)).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter B1 (B1 ∩ B2)
    have hint : B1 ∩ (B1 ∩ B2) = B1 ∩ B2 := by ext u; simp
    rw [hint, h1.1, hinter] at hsum
    omega
  have hs2 : (B2 \ (B1 ∩ B2)).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter B2 (B1 ∩ B2)
    have hint : B2 ∩ (B1 ∩ B2) = B1 ∩ B2 := by ext u; simp
    rw [hint, h2.1, hinter] at hsum
    omega
  rcases Finset.card_eq_one.mp hs1 with ⟨a, haEq⟩
  rcases Finset.card_eq_one.mp hs2 with ⟨b, hbEq⟩
  have hB1 : B1 = {x, y, z, a} := by
    have h := Finset.sdiff_union_of_subset (Finset.inter_subset_left (s₁ := B1) (s₂ := B2))
    rw [haEq, hI] at h
    ext u
    rw [← h]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hB2 : B2 = {x, y, z, b} := by
    have h := Finset.sdiff_union_of_subset (Finset.inter_subset_right (s₁ := B1) (s₂ := B2))
    rw [hbEq, hI] at h
    ext u
    rw [← h]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have ha_notin : a ∉ B1 ∩ B2 := by
    have : a ∈ B1 \ (B1 ∩ B2) := by rw [haEq]; exact Finset.mem_singleton_self a
    exact (Finset.mem_sdiff.mp this).2
  have hb_notin : b ∉ B1 ∩ B2 := by
    have : b ∈ B2 \ (B1 ∩ B2) := by rw [hbEq]; exact Finset.mem_singleton_self b
    exact (Finset.mem_sdiff.mp this).2
  have ha_in1 : a ∈ B1 := by
    have : a ∈ B1 \ (B1 ∩ B2) := by rw [haEq]; exact Finset.mem_singleton_self a
    exact (Finset.mem_sdiff.mp this).1
  have hb_in2 : b ∈ B2 := by
    have : b ∈ B2 \ (B1 ∩ B2) := by rw [hbEq]; exact Finset.mem_singleton_self b
    exact (Finset.mem_sdiff.mp this).1
  have hxa : x ≠ a := fun h => ha_notin (by rw [hI, ← h]; simp)
  have hya : y ≠ a := fun h => ha_notin (by rw [hI, ← h]; simp)
  have hza : z ≠ a := fun h => ha_notin (by rw [hI, ← h]; simp)
  have hxb : x ≠ b := fun h => hb_notin (by rw [hI, ← h]; simp)
  have hyb : y ≠ b := fun h => hb_notin (by rw [hI, ← h]; simp)
  have hzb : z ≠ b := fun h => hb_notin (by rw [hI, ← h]; simp)
  have hab : a ≠ b := fun h => ha_notin (Finset.mem_inter.mpr ⟨ha_in1, h ▸ hb_in2⟩)
  have hsum1 : x + y + z + a ≠ 0 := by
    have hs := h1.2
    rw [hB1, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hs
    · convert hs using 1; abel
    · simp [hza]
    · simp [hyz, hya]
    · simp [hxy, hxz, hxa]
  have hsum2 : x + y + z + b ≠ 0 := by
    have hs := h2.2
    rw [hB2, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hs
    · convert hs using 1; abel
    · simp [hzb]
    · simp [hyz, hyb]
    · simp [hxy, hxz, hxb]
  let fp := affEquiv hxy hxz hxa hyz hya hza hsum1
  obtain ⟨c, hc⟩ := fp.surjective b
  change affFun x y z a c = b at hc
  rcases c with ⟨c1, c2, c3⟩
  rcases zmod2_cases c1 with rfl | rfl <;>
  rcases zmod2_cases c2 with rfl | rfl <;>
  rcases zmod2_cases c3 with rfl | rfl
  · rw [affFun_000] at hc; exact absurd hc hxb
  · rw [affFun_001] at hc; exact absurd hc hab
  · rw [affFun_010] at hc; exact absurd hc hzb
  · rw [affFun_011] at hc
    refine ⟨y, x, z, a, hxy.symm, hyz, hya, hxz, hxa, hza, ?_, ?_, ?_⟩
    · convert hsum1 using 1; abel
    · rw [hB1]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [hB2, ← hc]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [affFun_100] at hc; exact absurd hc hyb
  · rw [affFun_101] at hc
    refine ⟨z, x, y, a, hxz.symm, hyz.symm, hza, hxy, hxa, hya, ?_, ?_, ?_⟩
    · convert hsum1 using 1; abel
    · rw [hB1]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [hB2, ← hc]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [affFun_110] at hc
    exfalso; apply hsum2
    rw [← hc]
    exact v3_add_self (x + y + z)
  · rw [affFun_111] at hc
    refine ⟨x, y, z, a, hxy, hxz, hxa, hyz, hya, hza, hsum1, hB1, ?_⟩
    rw [hB2, ← hc]

private lemma exists_affEquiv_map_pair {B1 B2 B1' B2' : Finset V3}
    (h1 : IsBasis B1) (h2 : IsBasis B2) (hi : (B1 ∩ B2).card = 3)
    (h1' : IsBasis B1') (h2' : IsBasis B2') (hi' : (B1' ∩ B2').card = 3) :
    ∃ f : V3 ≃ V3, IsAffineEquiv f ∧
      B1.map f.toEmbedding = B1' ∧ B2.map f.toEmbedding = B2' := by
  rcases canonical_adj_pair h1 h2 hi with
    ⟨p0, p1, p2, a, hp01, hp02, hp0a, hp12, hp1a, hp2a, hpsum, rfl, rfl⟩
  rcases canonical_adj_pair h1' h2' hi' with
    ⟨q0, q1, q2, a', hq01, hq02, hq0a, hq12, hq1a, hq2a, hqsum, rfl, rfl⟩
  let fp := affEquiv hp01 hp02 hp0a hp12 hp1a hp2a hpsum
  let fq := affEquiv hq01 hq02 hq0a hq12 hq1a hq2a hqsum
  let f := fp.symm.trans fq
  have hf : IsAffineEquiv f :=
    isAffineEquiv_trans (isAffineEquiv_symm (affFun_triple p0 p1 p2 a))
      (affFun_triple q0 q1 q2 a')
  have hfp0 : fp.symm p0 = (0, 0, 0) := fp.symm_apply_eq.mpr (affFun_000 p0 p1 p2 a).symm
  have hfp1 : fp.symm p1 = (1, 0, 0) := fp.symm_apply_eq.mpr (affFun_100 p0 p1 p2 a).symm
  have hfp2 : fp.symm p2 = (0, 1, 0) := fp.symm_apply_eq.mpr (affFun_010 p0 p1 p2 a).symm
  have hfpa : fp.symm a = (0, 0, 1) := fp.symm_apply_eq.mpr (affFun_001 p0 p1 p2 a).symm
  have h0 : f p0 = q0 := by simp [f, hfp0, fq, affEquiv, affFun_000]
  have h1m : f p1 = q1 := by simp [f, hfp1, fq, affEquiv, affFun_100]
  have h2m : f p2 = q2 := by simp [f, hfp2, fq, affEquiv, affFun_010]
  have ham : f a = a' := by simp [f, hfpa, fq, affEquiv, affFun_001]
  have hb : f (p1 + p2 + a) = q1 + q2 + a' := by rw [hf, h1m, h2m, ham]
  refine ⟨f, hf, ?_, ?_⟩
  · simp [Finset.map_insert, Finset.map_singleton, h0, h1m, h2m, ham]
  · simp [Finset.map_insert, Finset.map_singleton, h0, h1m, h2m, hb]

private lemma sum_sdiff_add_sdiff (B1 B2 : Finset V3) :
    (∑ x ∈ B1, x) + (∑ x ∈ B2, x) = (∑ x ∈ B1 \ B2, x) + (∑ x ∈ B2 \ B1, x) := by
  have h1 : ∑ x ∈ B1, x = (∑ x ∈ B1 \ B2, x) + (∑ x ∈ B1 ∩ B2, x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B1 B2), Finset.sdiff_union_inter]
  have h2 : ∑ x ∈ B2, x = (∑ x ∈ B2 \ B1, x) + (∑ x ∈ B1 ∩ B2, x) := by
    have hd : Disjoint (B2 \ B1) (B1 ∩ B2) := by
      rw [Finset.inter_comm]
      exact Finset.disjoint_sdiff_inter B2 B1
    rw [← Finset.sum_union hd, Finset.inter_comm, Finset.sdiff_union_inter]
  rw [h1, h2]
  have hc : ((∑ x ∈ B1 \ B2, x) + ∑ x ∈ B1 ∩ B2, x) + ((∑ x ∈ B2 \ B1, x) + ∑ x ∈ B1 ∩ B2, x) =
      ((∑ x ∈ B1 \ B2, x) + ∑ x ∈ B2 \ B1, x) + ((∑ x ∈ B1 ∩ B2, x) + ∑ x ∈ B1 ∩ B2, x) := by
    abel
  rw [hc, v3_add_self, add_zero]

private lemma exists_swap_pair {B1 B2 : Finset V3}
    (h1 : IsBasis B1) (h2 : IsBasis B2) (hne : B1 ≠ B2) (hinter : (B1 ∩ B2).card ≠ 3) :
    ∃ C1 C2 : Finset V3,
      IsBasis C1 ∧ IsBasis C2 ∧ C1 ≠ B1 ∧ C1 ≠ B2 ∧
      ∀ x : V3,
        (if x ∈ B1 then (1 : ℝ) else 0) + (if x ∈ B2 then (1 : ℝ) else 0) =
        (if x ∈ C1 then (1 : ℝ) else 0) + (if x ∈ C2 then (1 : ℝ) else 0) := by
  have hcard1 : (B1 \ B2).card = 4 - (B1 ∩ B2).card := by
    have hsum := Finset.card_sdiff_add_card_inter B1 B2
    rw [h1.1] at hsum
    omega
  have hcard2 : (B2 \ B1).card = 4 - (B1 ∩ B2).card := by
    have hsum := Finset.card_sdiff_add_card_inter B2 B1
    rw [Finset.inter_comm, h2.1] at hsum
    omega
  have hle : (B1 ∩ B2).card ≤ 4 := by
    calc (B1 ∩ B2).card ≤ B1.card := Finset.card_le_card Finset.inter_subset_left
      _ = 4 := h1.1
  have hlt4 : (B1 ∩ B2).card ≠ 4 := by
    intro h4
    have hsub1 : B1 ∩ B2 = B1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4, h1.1])
    have hsub2 : B1 ∩ B2 = B2 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h4, h2.1])
    exact hne (hsub1.symm.trans hsub2)
  have hge2 : 2 ≤ (B1 \ B2).card := by omega
  have hge2' : 2 ≤ (B2 \ B1).card := by omega
  set s1 : V3 := ∑ x ∈ B1, x
  set s2 : V3 := ∑ x ∈ B2, x
  have hex : ∃ a ∈ B1 \ B2, ∃ b ∈ B2 \ B1, a + b ≠ s1 ∧ a + b ≠ s2 := by
    by_cases h3 : 3 ≤ (B2 \ B1).card
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (B1 \ B2).card)
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
      rcases Finset.card_eq_three.mp hTcard with ⟨b1, b2, b3, hb12, hb13, hb23, rfl⟩
      have hb1 : b1 ∈ B2 \ B1 := hTsub (by simp)
      have hb2 : b2 ∈ B2 \ B1 := hTsub (by simp)
      have hb3 : b3 ∈ B2 \ B1 := hTsub (by simp)
      by_cases h11 : a + b1 ≠ s1 ∧ a + b1 ≠ s2
      · exact ⟨a, ha, b1, hb1, h11⟩
      by_cases h22 : a + b2 ≠ s1 ∧ a + b2 ≠ s2
      · exact ⟨a, ha, b2, hb2, h22⟩
      by_cases h33 : a + b3 ≠ s1 ∧ a + b3 ≠ s2
      · exact ⟨a, ha, b3, hb3, h33⟩
      exfalso
      push Not at h11 h22 h33
      have hne12 : a + b1 ≠ a + b2 := fun h => hb12 (add_left_cancel h)
      have hne13 : a + b1 ≠ a + b3 := fun h => hb13 (add_left_cancel h)
      have hne23 : a + b2 ≠ a + b3 := fun h => hb23 (add_left_cancel h)
      by_cases p1 : a + b1 = s1
      · have p2 : a + b2 = s2 := h22 (fun h => hne12 (p1.trans h.symm))
        have p3 : a + b3 = s2 := h33 (fun h => hne13 (p1.trans h.symm))
        exact hne23 (p2.trans p3.symm)
      · have p1' : a + b1 = s2 := h11 p1
        by_cases p2 : a + b2 = s1
        · have p3 : a + b3 = s2 := h33 (fun h => hne23 (p2.trans h.symm))
          exact hne13 (p1'.trans p3.symm)
        · exact hne12 (p1'.trans (h22 p2).symm)
    · have hc1 : (B1 \ B2).card = 2 := by omega
      have hc2 : (B2 \ B1).card = 2 := by omega
      rcases Finset.card_eq_two.mp hc1 with ⟨a1, a2, ha12, hEq1⟩
      rcases Finset.card_eq_two.mp hc2 with ⟨b1, b2, hb12, hEq2⟩
      have ha1 : a1 ∈ B1 \ B2 := by rw [hEq1]; simp
      have hb1 : b1 ∈ B2 \ B1 := by rw [hEq2]; simp
      have hb2 : b2 ∈ B2 \ B1 := by rw [hEq2]; simp
      by_cases h11 : a1 + b1 ≠ s1 ∧ a1 + b1 ≠ s2
      · exact ⟨a1, ha1, b1, hb1, h11⟩
      by_cases h12 : a1 + b2 ≠ s1 ∧ a1 + b2 ≠ s2
      · exact ⟨a1, ha1, b2, hb2, h12⟩
      exfalso
      push Not at h11 h12
      have hne12 : a1 + b1 ≠ a1 + b2 := fun h => hb12 (add_left_cancel h)
      have hss : s1 + s2 = a1 + a2 + b1 + b2 := by
        have hsum := sum_sdiff_add_sdiff B1 B2
        rw [hEq1, hEq2, Finset.sum_pair ha12, Finset.sum_pair hb12] at hsum
        convert hsum using 1; abel
      have hss' : s1 + s2 = b1 + b2 := by
        by_cases p1 : a1 + b1 = s1
        · have p2 : a1 + b2 = s2 := h12 (fun h => hne12 (p1.trans h.symm))
          rw [← p1, ← p2]
          have : (a1 + b1) + (a1 + b2) = (b1 + b2) + (a1 + a1) := by abel
          rw [this, v3_add_self, add_zero]
        · have p1' : a1 + b1 = s2 := h11 p1
          have p2 : a1 + b2 = s1 := by
            by_contra h
            exact hne12 (p1'.trans (h12 h).symm)
          rw [← p1', ← p2]
          have : (a1 + b2) + (a1 + b1) = (b1 + b2) + (a1 + a1) := by abel
          rw [this, v3_add_self, add_zero]
      have haeq : a1 + a2 = 0 := by
        have hcancel : (a1 + a2) + (b1 + b2) = 0 + (b1 + b2) := by
          calc (a1 + a2) + (b1 + b2) = s1 + s2 := by rw [hss]; abel
            _ = 0 + (b1 + b2) := by rw [hss', zero_add]
        exact add_right_cancel hcancel
      exact ha12 ((v3_add_eq_zero a1 a2).mp haeq)
  rcases hex with ⟨a, ha, b, hb, hs1, hs2⟩
  have ha1 : a ∈ B1 := (Finset.mem_sdiff.mp ha).1
  have ha2 : a ∉ B2 := (Finset.mem_sdiff.mp ha).2
  have hb2 : b ∈ B2 := (Finset.mem_sdiff.mp hb).1
  have hb1 : b ∉ B1 := (Finset.mem_sdiff.mp hb).2
  have hab : a ≠ b := fun h => hb1 (h ▸ ha1)
  let C1 := insert b (B1.erase a)
  let C2 := insert a (B2.erase b)
  have hC1_card : C1.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hb1]), Finset.card_erase_of_mem ha1, h1.1]
  have hC2_card : C2.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha2]), Finset.card_erase_of_mem hb2, h2.1]
  have hC1_sum : ∑ x ∈ C1, x = s1 + a + b := by
    rw [Finset.sum_insert (by simp [hb1])]
    have her : ∑ x ∈ B1.erase a, x = s1 + a := by
      have := Finset.add_sum_erase B1 (fun x => x) ha1
      calc ∑ x ∈ B1.erase a, x
          = (a + a) + ∑ x ∈ B1.erase a, x := by rw [v3_add_self, zero_add]
        _ = (a + ∑ x ∈ B1.erase a, x) + a := by abel
        _ = s1 + a := by rw [this]
    rw [her]; abel
  have hC2_sum : ∑ x ∈ C2, x = s2 + a + b := by
    rw [Finset.sum_insert (by simp [ha2])]
    have her : ∑ x ∈ B2.erase b, x = s2 + b := by
      have := Finset.add_sum_erase B2 (fun x => x) hb2
      calc ∑ x ∈ B2.erase b, x
          = (b + b) + ∑ x ∈ B2.erase b, x := by rw [v3_add_self, zero_add]
        _ = (b + ∑ x ∈ B2.erase b, x) + b := by abel
        _ = s2 + b := by rw [this]
    rw [her]; abel
  have hC1_basis : IsBasis C1 := by
    refine ⟨hC1_card, ?_⟩
    rw [hC1_sum]
    intro h0
    apply hs1
    have : (a + b) + s1 = 0 := by rw [← h0]; abel
    exact (v3_add_eq_zero _ _).mp this
  have hC2_basis : IsBasis C2 := by
    refine ⟨hC2_card, ?_⟩
    rw [hC2_sum]
    intro h0
    apply hs2
    have : (a + b) + s2 = 0 := by rw [← h0]; abel
    exact (v3_add_eq_zero _ _).mp this
  have hC1_ne1 : C1 ≠ B1 := fun h => hb1 (h ▸ Finset.mem_insert_self b _)
  have hC1_ne2 : C1 ≠ B2 := by
    obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha]; omega : 0 < ((B1 \ B2).erase a).card)
    have ha'_ne : a' ≠ a := (Finset.mem_erase.mp ha').1
    have ha'_in : a' ∈ B1 \ B2 := (Finset.mem_erase.mp ha').2
    have ha'_inC1 : a' ∈ C1 :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha'_ne, (Finset.mem_sdiff.mp ha'_in).1⟩)
    exact fun h => (Finset.mem_sdiff.mp ha'_in).2 (h ▸ ha'_inC1)
  refine ⟨C1, C2, hC1_basis, hC2_basis, hC1_ne1, hC1_ne2, ?_⟩
  intro x
  by_cases hxa : x = a
  · rw [hxa]
    have hnotin : a ∉ C1 := by simp [C1, hab]
    have hin : a ∈ C2 := Finset.mem_insert_self a _
    simp [ha1, ha2, hnotin, hin]
  · by_cases hxb : x = b
    · rw [hxb]
      have hin : b ∈ C1 := Finset.mem_insert_self b _
      have hnotin : b ∉ C2 := by simp [C2, Ne.symm hab]
      simp [hb1, hb2, hin, hnotin]
    · have h1x : x ∈ C1 ↔ x ∈ B1 := by simp [C1, hxa, hxb]
      have h2x : x ∈ C2 ↔ x ∈ B2 := by simp [C2, hxa, hxb]
      simp [h1x, h2x]

private noncomputable def vec (B : Finset V3) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun i : Fin 8 => if e8.symm i ∈ B then (1 : ℝ) else 0)

private lemma vec_ofLp (B : Finset V3) (i : Fin 8) :
    (vec B).ofLp i = if e8.symm i ∈ B then (1 : ℝ) else 0 := rfl

private lemma vec_injective : Function.Injective vec := by
  intro B1 B2 h
  ext v
  have hv := congrArg (fun x : EuclideanSpace ℝ (Fin 8) => x.ofLp (e8 v)) h
  simp only [vec_ofLp, Equiv.symm_apply_apply] at hv
  by_cases h1 : v ∈ B1 <;> by_cases h2 : v ∈ B2 <;> simp [h1, h2] at hv ⊢

private lemma vec_norm_sq {B : Finset V3} (hB : IsBasis B) : ‖vec B‖ ^ 2 = 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin 8, ‖(vec B).ofLp i‖ ^ 2 = ∑ v : V3, (if v ∈ B then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv e8.symm _ _ ?_
    intro i
    simp only [vec_ofLp]
    split_ifs <;> norm_num
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hB.1]
  norm_num

private lemma vec_dist_sq_eq (B1 B2 : Finset V3) :
    dist (vec B1) (vec B2) ^ 2 =
      ∑ v : V3, (if (v ∈ B1 ↔ v ∈ B2) then (0 : ℝ) else 1) := by
  rw [EuclideanSpace.dist_sq_eq]
  refine Fintype.sum_equiv e8.symm _ _ ?_
  intro i
  simp only [vec_ofLp]
  by_cases h1 : e8.symm i ∈ B1 <;> by_cases h2 : e8.symm i ∈ B2 <;> simp [h1, h2]

private noncomputable def basisFinset : Finset (Finset V3) :=
  Finset.univ.filter IsBasis

private noncomputable def points : Finset (EuclideanSpace ℝ (Fin 8)) :=
  basisFinset.image vec

private def P : Set (EuclideanSpace ℝ (Fin 8)) :=
  convexHull ℝ (points : Set (EuclideanSpace ℝ (Fin 8)))

private lemma mem_points_iff (x : EuclideanSpace ℝ (Fin 8)) :
    x ∈ (points : Set (EuclideanSpace ℝ (Fin 8))) ↔ ∃ B : Finset V3, IsBasis B ∧ vec B = x := by
  simp [points, basisFinset]

private lemma points_nonempty : points.Nonempty := by
  let B0 : Finset V3 := {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}
  have hB0 : IsBasis B0 := by decide
  exact ⟨vec B0, Finset.mem_image.mpr ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0⟩, rfl⟩⟩

private noncomputable def isoOfEquiv (f : V3 ≃ V3) :
    EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (e8.symm.trans (f.trans e8))

private lemma isoOfEquiv_vec (f : V3 ≃ V3) (B : Finset V3) :
    isoOfEquiv f (vec B) = vec (B.map f.toEmbedding) := by
  ext i
  change (vec B).ofLp ((e8.symm.trans (f.trans e8)).symm i) = (vec (B.map f.toEmbedding)).ofLp i
  simp only [vec_ofLp, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hmem : f.symm (e8.symm i) ∈ B ↔ e8.symm i ∈ B.map f.toEmbedding := by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨f.symm (e8.symm i), h, f.apply_symm_apply _⟩
    · rintro ⟨u, hu, heq⟩; rw [← heq, f.symm_apply_apply]; exact hu
  exact if_congr hmem rfl rfl

private lemma isoOfEquiv_image_convexHull (f : V3 ≃ V3)
    (s : Set (EuclideanSpace ℝ (Fin 8))) :
    (isoOfEquiv f).toIsometryEquiv '' convexHull ℝ s =
      convexHull ℝ ((isoOfEquiv f) '' s) := by
  have h := LinearMap.image_convexHull (isoOfEquiv f).toLinearMap s
  exact h

private lemma isoOfEquiv_image_points {f : V3 ≃ V3} (hf : IsAffineEquiv f) :
    (isoOfEquiv f) '' (points : Set (EuclideanSpace ℝ (Fin 8))) =
      (points : Set (EuclideanSpace ℝ (Fin 8))) := by
  ext x
  simp only [Set.mem_image, mem_points_iff]
  constructor
  · rintro ⟨y, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨B.map f.toEmbedding, (isBasis_map_of_isAffineEquiv hf).mpr hB, (isoOfEquiv_vec f B).symm⟩
  · rintro ⟨B, hB, rfl⟩
    let B' := B.map f.symm.toEmbedding
    have hB' : IsBasis B' := (isBasis_map_of_isAffineEquiv (isAffineEquiv_symm hf)).mpr hB
    refine ⟨vec B', ⟨B', hB', rfl⟩, ?_⟩
    rw [isoOfEquiv_vec]
    congr 1
    ext v
    simp [B']

private lemma isoOfEquiv_image_P {f : V3 ≃ V3} (hf : IsAffineEquiv f) :
    (isoOfEquiv f).toIsometryEquiv '' P = P := by
  rw [P, isoOfEquiv_image_convexHull, isoOfEquiv_image_points hf]

private noncomputable def linSum (B : Finset V3) : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin 8, if e8.symm i ∈ B then x.ofLp i else 0
  map_add' x y := by
    simp only [PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

private lemma linSum_vec (B B' : Finset V3) :
    linSum B (vec B') = ((B ∩ B').card : ℝ) := by
  change (∑ i : Fin 8, if e8.symm i ∈ B then (if e8.symm i ∈ B' then (1 : ℝ) else 0) else 0) = _
  have hsum :
      (∑ i : Fin 8, if e8.symm i ∈ B then (if e8.symm i ∈ B' then (1 : ℝ) else 0) else 0) =
      ∑ v : V3, if v ∈ B ∩ B' then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv e8.symm _ _ ?_
    intro i
    by_cases h1 : e8.symm i ∈ B <;> by_cases h2 : e8.symm i ∈ B' <;> simp [h1, h2]
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma linSum_le_four_on_P {B : Finset V3} (hB : IsBasis B) {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ P) : linSum B x ≤ 4 := by
  have hsub : P ⊆ {y | linSum B y ≤ 4} := by
    refine convexHull_min ?_ ?_
    · intro p hp
      rcases (mem_points_iff p).mp hp with ⟨B', _, rfl⟩
      simp only [Set.mem_ofPred_eq, linSum_vec]
      have hc : (B ∩ B').card ≤ 4 := by
        calc (B ∩ B').card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
          _ = 4 := hB.1
      exact_mod_cast hc
    · intro y1 hy1 y2 hy2 a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hy1 hy2 ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith
  exact hsub hx

private lemma eq_vec_of_linSum_eq_four {B : Finset V3} (hB : IsBasis B)
    {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ P) (h4 : linSum B x = 4) :
    x = vec B := by
  rw [P, convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
  have hbound : ∀ i ∈ t, z i ≠ vec B → linSum B (z i) ≤ 3 := by
    intro i hi hne
    rcases (mem_points_iff (z i)).mp (hz i hi) with ⟨B', hB', hEq⟩
    rw [← hEq, linSum_vec]
    have hlt : (B ∩ B').card < 4 := by
      have hle : (B ∩ B').card ≤ 4 := by
        calc (B ∩ B').card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
          _ = 4 := hB.1
      by_contra hge
      have h4' : (B ∩ B').card = 4 := by omega
      have h1 : B ∩ B' = B :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4', hB.1])
      have h2 : B ∩ B' = B' :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h4', hB'.1])
      exact hne (by rw [← hEq, ← h2, h1])
    have : (B ∩ B').card ≤ 3 := by omega
    exact_mod_cast this
  have hcm : t.centerMass w z = ∑ i ∈ t, w i • z i := by
    simp only [Finset.centerMass, hw1, inv_one, one_smul]
  have hall : ∀ i ∈ t, w i = 0 ∨ z i = vec B := by
    intro i hi
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hwne, hzne⟩
    have hwpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hwne)
    have hlt : linSum B (t.centerMass w z) < 4 := by
      rw [hcm, map_sum]
      have hle_sum : ∑ j ∈ t, linSum B (w j • z j) < ∑ j ∈ t, w j * 4 := by
        refine Finset.sum_lt_sum ?_ ⟨i, hi, ?_⟩
        · intro j hj
          rw [map_smul, smul_eq_mul]
          have h4j : linSum B (z j) ≤ 4 :=
            linSum_le_four_on_P hB (subset_convexHull ℝ _ (hz j hj))
          exact mul_le_mul_of_nonneg_left h4j (hw0 j hj)
        · rw [map_smul, smul_eq_mul]
          have h3i : linSum B (z i) ≤ 3 := hbound i hi hzne
          nlinarith
      calc ∑ j ∈ t, linSum B (w j • z j) < ∑ j ∈ t, w j * 4 := hle_sum
        _ = (∑ j ∈ t, w j) * 4 := by rw [← Finset.sum_mul]
        _ = 4 := by rw [hw1, one_mul]
    linarith
  rw [hcm]
  calc ∑ i ∈ t, w i • z i = ∑ i ∈ t, w i • vec B := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases hall i hi with h0 | heq
        · simp [h0]
        · rw [heq]
    _ = (∑ i ∈ t, w i) • vec B := by rw [← Finset.sum_smul]
    _ = vec B := by rw [hw1, one_smul]

private lemma vec_mem_extremePoints_P {B : Finset V3} (hB : IsBasis B) :
    vec B ∈ Set.extremePoints ℝ P := by
  refine ⟨subset_convexHull ℝ _ ((mem_points_iff _).mpr ⟨B, hB, rfl⟩), ?_⟩
  intro x hx y hy hseg
  rw [openSegment_eq_image] at hseg
  rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hEq⟩
  have hx4 : linSum B x ≤ 4 := linSum_le_four_on_P hB hx
  have hy4 : linSum B y ≤ 4 := linSum_le_four_on_P hB hy
  have hsum4 : (1 - θ) * linSum B x + θ * linSum B y = 4 := by
    have h := congrArg (linSum B) hEq
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, linSum_vec,
      Finset.inter_self, hB.1] at h
    simpa using h
  have hxeq : linSum B x = 4 := by nlinarith
  exact eq_vec_of_linSum_eq_four hB hx hxeq

private lemma extremePoints_P_eq :
    Set.extremePoints ℝ P = (points : Set (EuclideanSpace ℝ (Fin 8))) := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  rcases (mem_points_iff x).mp hx with ⟨B, hB, rfl⟩
  exact vec_mem_extremePoints_P hB

private lemma vertexTransitive_P : VertexTransitive P := by
  intro x hx y hy
  rw [extremePoints_P_eq, mem_points_iff] at hx hy
  rcases hx with ⟨B1, hB1, rfl⟩
  rcases hy with ⟨B2, hB2, rfl⟩
  rcases exists_affEquiv_map_basis hB1 hB2 with ⟨f, hf, hmap⟩
  refine ⟨(isoOfEquiv f).toIsometryEquiv, isoOfEquiv_image_P hf, ?_⟩
  change isoOfEquiv f (vec B1) = vec B2
  rw [isoOfEquiv_vec, hmap]

private lemma face_eq_convexHull_inter_points {F : Set (EuclideanSpace ℝ (Fin 8))}
    (hF : IsFace P F) :
    F = convexHull ℝ (F ∩ (points : Set (EuclideanSpace ℝ (Fin 8)))) := by
  refine Set.Subset.antisymm ?_ (convexHull_min Set.inter_subset_left hF.1)
  intro z hzF
  have hzP : z ∈ P := hF.2.subset hzF
  rw [P, convexHull_eq] at hzP
  rcases hzP with ⟨ι, t, w, y, hw0, hw1, hy, rfl⟩
  classical
  let t' := t.filter (fun i => 0 < w i)
  have hsum_t' : ∑ i ∈ t', w i = 1 := by
    rw [← hw1]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i hi hnot
    simp only [t', Finset.mem_filter, not_and, not_lt] at hnot
    exact le_antisymm (hnot hi) (hw0 i hi)
  have hcm_t : t.centerMass w y = ∑ i ∈ t, w i • y i := by
    simp only [Finset.centerMass, hw1, inv_one, one_smul]
  have hcm_t' : t'.centerMass w y = ∑ i ∈ t', w i • y i := by
    simp only [Finset.centerMass, hsum_t', inv_one, one_smul]
  have hcm_eq : t'.centerMass w y = t.centerMass w y := by
    rw [hcm_t', hcm_t]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i hi hnot
    simp only [t', Finset.mem_filter, not_and, not_lt] at hnot
    have h0 : w i = 0 := le_antisymm (hnot hi) (hw0 i hi)
    simp [h0]
  have hallF : ∀ i ∈ t', y i ∈ F := by
    intro i hi
    have hi_t : i ∈ t := (Finset.mem_filter.mp hi).1
    have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
    have hwi_le : w i ≤ 1 := by
      rw [← hsum_t']
      exact Finset.single_le_sum (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2) hi
    by_cases hwi1 : w i = 1
    · have her_empty : t'.erase i = ∅ := by
        by_contra hne
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hj' : j ∈ t' := (Finset.mem_erase.mp hj).2
        have hwj : 0 < w j := (Finset.mem_filter.mp hj').2
        have hsum_er : ∑ k ∈ t'.erase i, w k = 0 := by
          have := Finset.add_sum_erase t' w hi
          linarith
        have hle_er : w j ≤ ∑ k ∈ t'.erase i, w k :=
          Finset.single_le_sum
            (fun k hk => le_of_lt (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2) hj
        linarith
      have ht'eq : t' = {i} := by
        rw [← Finset.insert_erase hi, her_empty]
        rfl
      have hyeq : t.centerMass w y = y i := by
        rw [← hcm_eq, hcm_t', ht'eq, Finset.sum_singleton, hwi1, one_smul]
      exact hyeq ▸ hzF
    · have hwi_lt : w i < 1 := lt_of_le_of_ne hwi_le hwi1
      let s := t'.erase i
      have hs_sum : ∑ j ∈ s, w j = 1 - w i := by
        have := Finset.add_sum_erase t' w hi
        linarith
      have hs_pos : 0 < ∑ j ∈ s, w j := by linarith
      let q := s.centerMass w y
      have hqP : q ∈ P := by
        refine (convex_convexHull ℝ _).centerMass_mem ?_ hs_pos ?_
        · intro j hj
          exact le_of_lt (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        · intro j hj
          exact subset_convexHull ℝ _ (hy j (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1)
      have hdecomp : t.centerMass w y = (1 - (1 - w i)) • y i + (1 - w i) • q := by
        rw [← hcm_eq, hcm_t', ← Finset.add_sum_erase t' _ hi]
        have hqdef : (1 - w i) • q = ∑ j ∈ s, w j • y j := by
          simp only [q, Finset.centerMass, hs_sum]
          rw [smul_smul, mul_inv_cancel₀ (by linarith : 1 - w i ≠ 0), one_smul]
        rw [hqdef, sub_sub_cancel]
      have hseg : t.centerMass w y ∈ openSegment ℝ (y i) q := by
        rw [openSegment_eq_image]
        exact ⟨1 - w i, ⟨by linarith, by linarith⟩, hdecomp.symm⟩
      have hyiP : y i ∈ P := subset_convexHull ℝ _ (hy i hi_t)
      exact hF.2.left_mem_of_mem_openSegment hyiP hqP hzF hseg
  rw [← hcm_eq]
  refine (convex_convexHull ℝ _).centerMass_mem ?_ (by linarith) ?_
  · intro i hi; exact le_of_lt (Finset.mem_filter.mp hi).2
  · intro i hi
    exact subset_convexHull ℝ _ ⟨hallF i hi, hy i (Finset.mem_filter.mp hi).1⟩

private lemma norm_sq_affine_comb (x y : EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
    ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs]
  ring

private lemma finrank_affineSpan_pair {x y : EuclideanSpace ℝ (Fin 8)} (hxy : x ≠ y) :
    Module.finrank ℝ (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8)))).direction = 1 := by
  have hdir : (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8)))).direction =
      Submodule.span ℝ {y -ᵥ x} := by
    rw [direction_affineSpan, vectorSpan_def]
    have hv : ({x, y} : Set (EuclideanSpace ℝ (Fin 8))) -ᵥ ({x, y} : Set (EuclideanSpace ℝ (Fin 8))) =
        {0, y -ᵥ x, x -ᵥ y} := by
      ext z
      simp only [Set.mem_vsub, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
        · left; exact vsub_self x
        · right; right; rfl
        · right; left; rfl
        · left; exact vsub_self y
      · rintro (rfl | rfl | rfl)
        · exact ⟨x, Or.inl rfl, x, Or.inl rfl, vsub_self x⟩
        · exact ⟨y, Or.inr rfl, x, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inl rfl, y, Or.inr rfl, rfl⟩
    rw [hv]
    refine le_antisymm ?_ (Submodule.span_mono (by intro z hz; simp_all))
    rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span rfl
    · have : x -ᵥ y = -(y -ᵥ x) := (neg_vsub_eq_vsub_rev y x).symm
      rw [this]
      exact Submodule.neg_mem _ (Submodule.subset_span rfl)
  rw [hdir, finrank_span_singleton (vsub_ne_zero.mpr hxy.symm)]

private lemma edge_eq_segment_adj {E : Set (EuclideanSpace ℝ (Fin 8))} (hE : IsEdge P E) :
    ∃ B1 B2 : Finset V3,
      IsBasis B1 ∧ IsBasis B2 ∧ (B1 ∩ B2).card = 3 ∧ E = segment ℝ (vec B1) (vec B2) := by
  let S := E ∩ (points : Set (EuclideanSpace ℝ (Fin 8)))
  have hE_hull : E = convexHull ℝ S := face_eq_convexHull_inter_points hE.1
  have hspan : affineSpan ℝ S = affineSpan ℝ E := by
    rw [hE_hull, affineSpan_convexHull]
  have hnot_sub : ¬ S.Subsingleton := by
    intro hsub
    have hdir : (affineSpan ℝ S).direction = ⊥ := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_eq_bot]
      intro v hv
      rcases Set.mem_vsub.mp hv with ⟨a, ha, b, hb, rfl⟩
      rw [hsub ha hb, vsub_self]
    have h0 : Module.finrank ℝ (affineSpan ℝ E).direction = 0 := by
      rw [← hspan, hdir, finrank_bot]
    exact absurd (h0.symm.trans hE.2) (by decide)
  rw [Set.not_subsingleton_iff] at hnot_sub
  rcases hnot_sub with ⟨x, hxS, y, hyS, hxy⟩
  have hpair_sub : ({x, y} : Set (EuclideanSpace ℝ (Fin 8))) ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl <;> assumption
  have hspan_eq : affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8))) = affineSpan ℝ E := by
    have hle : affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8))) ≤ affineSpan ℝ E := by
      rw [← hspan]
      exact affineSpan_mono ℝ hpair_sub
    have hdir_eq : (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8)))).direction =
        (affineSpan ℝ E).direction := by
      refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
      rw [finrank_affineSpan_pair hxy, hE.2]
    refine AffineSubspace.ext_of_direction_eq hdir_eq ?_
    exact ⟨x, subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ hxS.1⟩
  have hdir_pair : (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8)))).direction =
      Submodule.span ℝ {y -ᵥ x} := by
    have h1 := finrank_affineSpan_pair hxy
    have hle : Submodule.span ℝ {y -ᵥ x} ≤
        (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8)))).direction := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton (vsub_ne_zero.mpr hxy.symm), h1])).symm
  have hS_eq : S = {x, y} := by
    refine Set.Subset.antisymm ?_ hpair_sub
    intro z hzS
    have hz_span : z ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 8))) := by
      rw [hspan_eq]
      exact subset_affineSpan ℝ _ hzS.1
    have hz_vsub : z -ᵥ x ∈ Submodule.span ℝ {y -ᵥ x} := by
      rw [← hdir_pair]
      exact AffineSubspace.vsub_mem_direction hz_span (subset_affineSpan ℝ _ (by simp))
    rcases Submodule.mem_span_singleton.mp hz_vsub with ⟨t, ht⟩
    have hz_eq : z = (1 - t) • x + t • y := by
      have h1 : z - x = t • (y - x) := ht.symm
      rw [sub_eq_iff_eq_add] at h1
      rw [h1, smul_sub, sub_smul, one_smul]
      abel
    rcases (mem_points_iff x).mp hxS.2 with ⟨Bx, hBx, rfl⟩
    rcases (mem_points_iff y).mp hyS.2 with ⟨By, hBy, rfl⟩
    rcases (mem_points_iff z).mp hzS.2 with ⟨Bz, hBz, rfl⟩
    have hnorm := norm_sq_affine_comb (vec Bx) (vec By) t
    rw [← hz_eq, vec_norm_sq hBx, vec_norm_sq hBy, vec_norm_sq hBz] at hnorm
    have hmul0 : t * (1 - t) * ‖vec Bx - vec By‖ ^ 2 = 0 := by linarith
    have hdist_ne : ‖vec Bx - vec By‖ ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    have ht01 : t * (1 - t) = 0 := (mul_eq_zero.mp hmul0).resolve_right hdist_ne
    rcases mul_eq_zero.mp ht01 with ht0 | ht1
    · left; rw [hz_eq, ht0]; simp
    · right; have : t = 1 := by linarith
      rw [hz_eq, this]; simp
  have hE_seg : E = segment ℝ x y := by
    rw [hE_hull, hS_eq, convexHull_pair]
  rcases (mem_points_iff x).mp hxS.2 with ⟨B1, hB1, rfl⟩
  rcases (mem_points_iff y).mp hyS.2 with ⟨B2, hB2, rfl⟩
  have hBne : B1 ≠ B2 := fun h => hxy (congrArg vec h)
  refine ⟨B1, B2, hB1, hB2, ?_, hE_seg⟩
  by_contra hinter
  rcases exists_swap_pair hB1 hB2 hBne hinter with ⟨C1, C2, hC1, hC2, hC1ne1, hC1ne2, hind⟩
  have hmid_eq : (1 / 2 : ℝ) • vec B1 + (1 / 2 : ℝ) • vec B2 =
      (1 / 2 : ℝ) • vec C1 + (1 / 2 : ℝ) • vec C2 := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec_ofLp]
    have hi := hind (e8.symm i)
    linarith
  have hmid_E : (1 / 2 : ℝ) • vec B1 + (1 / 2 : ℝ) • vec B2 ∈ E := by
    rw [hE_seg]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmid_seg : (1 / 2 : ℝ) • vec B1 + (1 / 2 : ℝ) • vec B2 ∈ openSegment ℝ (vec C1) (vec C2) := by
    rw [hmid_eq, openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  have hC1P : vec C1 ∈ P := subset_convexHull ℝ _ ((mem_points_iff _).mpr ⟨C1, hC1, rfl⟩)
  have hC2P : vec C2 ∈ P := subset_convexHull ℝ _ ((mem_points_iff _).mpr ⟨C2, hC2, rfl⟩)
  have hC1E : vec C1 ∈ E := hE.1.2.left_mem_of_mem_openSegment hC1P hC2P hmid_E hmid_seg
  have hC1S : vec C1 ∈ S := ⟨hC1E, (mem_points_iff _).mpr ⟨C1, hC1, rfl⟩⟩
  rw [hS_eq] at hC1S
  rcases hC1S with h1 | h2
  · exact hC1ne1 (vec_injective h1)
  · exact hC1ne2 (vec_injective h2)

private lemma edgeTransitive_P : EdgeTransitive P := by
  intro E F hE hF
  rcases edge_eq_segment_adj hE with ⟨B1, B2, hB1, hB2, hi, rfl⟩
  rcases edge_eq_segment_adj hF with ⟨B1', B2', hB1', hB2', hi', rfl⟩
  rcases exists_affEquiv_map_pair hB1 hB2 hi hB1' hB2' hi' with ⟨f, hf, h1, h2⟩
  refine ⟨(isoOfEquiv f).toIsometryEquiv, isoOfEquiv_image_P hf, ?_⟩
  rw [← convexHull_pair, ← convexHull_pair, isoOfEquiv_image_convexHull, Set.image_pair,
    isoOfEquiv_vec, isoOfEquiv_vec, h1, h2]

private noncomputable def pyrLin : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] ℝ where
  toFun x := x.ofLp 3 + x.ofLp 5 - x.ofLp 6 - x.ofLp 7
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma pyrLin_ge_neg_two_points {p : EuclideanSpace ℝ (Fin 8)}
    (hp : p ∈ (points : Set (EuclideanSpace ℝ (Fin 8)))) :
    -2 ≤ pyrLin p := by
  rcases (mem_points_iff p).mp hp with ⟨B, _, rfl⟩
  simp only [pyrLin, LinearMap.coe_mk, AddHom.coe_mk, vec_ofLp]
  split_ifs <;> norm_num

private lemma pyrLin_ge_neg_two_P {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ P) :
    -2 ≤ pyrLin x := by
  have hsub : P ⊆ {y | -2 ≤ pyrLin y} := by
    refine convexHull_min ?_ ?_
    · intro p hp; exact pyrLin_ge_neg_two_points hp
    · intro y1 hy1 y2 hy2 a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hy1 hy2 ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith
  exact hsub hx

private def Fpyr : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x ∈ P | pyrLin x = -2}

private lemma isFace_Fpyr : IsFace P Fpyr := by
  refine ⟨?_, ⟨fun x hx => hx.1, ?_⟩⟩
  · intro x hx y hy a b ha hb hab
    have hP : a • x + b • y ∈ P := convex_convexHull ℝ _ hx.1 hy.1 ha hb hab
    have hL : pyrLin (a • x + b • y) = -2 := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2]
      linarith
    exact ⟨hP, hL⟩
  · intro x hx y hy z hz hseg
    rw [openSegment_eq_image] at hseg
    rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hEq⟩
    have hxge := pyrLin_ge_neg_two_P hx
    have hyge := pyrLin_ge_neg_two_P hy
    have hsum : (1 - θ) * pyrLin x + θ * pyrLin y = -2 := by
      have h := congrArg pyrLin hEq
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hz.2] at h
      exact h
    exact ⟨hx, by nlinarith⟩

private def Bapex : Finset V3 := {(0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)}
private def Bbase1 : Finset V3 := {(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1)}
private def Bbase4 : Finset V3 := {(1, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)}

private lemma isBasis_Bapex : IsBasis Bapex := by decide
private lemma isBasis_Bbase1 : IsBasis Bbase1 := by decide
private lemma isBasis_Bbase4 : IsBasis Bbase4 := by decide

private lemma vec_Bapex_mem_Fpyr : vec Bapex ∈ Fpyr := by
  refine ⟨subset_convexHull ℝ _ ((mem_points_iff _).mpr ⟨Bapex, isBasis_Bapex, rfl⟩), ?_⟩
  simp only [pyrLin, LinearMap.coe_mk, AddHom.coe_mk, vec_ofLp]
  have h3 : e8.symm 3 ∉ Bapex := by decide
  have h5 : e8.symm 5 ∉ Bapex := by decide
  have h6 : e8.symm 6 ∈ Bapex := by decide
  have h7 : e8.symm 7 ∈ Bapex := by decide
  simp [h3, h5, h6, h7]
  norm_num

private lemma vec_Bbase1_mem_Fpyr : vec Bbase1 ∈ Fpyr := by
  refine ⟨subset_convexHull ℝ _ ((mem_points_iff _).mpr ⟨Bbase1, isBasis_Bbase1, rfl⟩), ?_⟩
  simp only [pyrLin, LinearMap.coe_mk, AddHom.coe_mk, vec_ofLp]
  have h3 : e8.symm 3 ∉ Bbase1 := by decide
  have h5 : e8.symm 5 ∉ Bbase1 := by decide
  have h6 : e8.symm 6 ∈ Bbase1 := by decide
  have h7 : e8.symm 7 ∈ Bbase1 := by decide
  simp [h3, h5, h6, h7]
  norm_num

private lemma vec_Bbase4_mem_Fpyr : vec Bbase4 ∈ Fpyr := by
  refine ⟨subset_convexHull ℝ _ ((mem_points_iff _).mpr ⟨Bbase4, isBasis_Bbase4, rfl⟩), ?_⟩
  simp only [pyrLin, LinearMap.coe_mk, AddHom.coe_mk, vec_ofLp]
  have h3 : e8.symm 3 ∉ Bbase4 := by decide
  have h5 : e8.symm 5 ∉ Bbase4 := by decide
  have h6 : e8.symm 6 ∈ Bbase4 := by decide
  have h7 : e8.symm 7 ∈ Bbase4 := by decide
  simp [h3, h5, h6, h7]
  norm_num

private lemma extremePoints_mono_mem {x : EuclideanSpace ℝ (Fin 8)}
    (hxF : x ∈ Fpyr) (hxP : x ∈ Set.extremePoints ℝ P) :
    x ∈ Set.extremePoints ℝ Fpyr := by
  refine ⟨hxF, ?_⟩
  intro y hy z hz hseg
  exact hxP.2 hy.1 hz.1 hseg

private lemma pyr_vertex_dist_le {B : Finset V3} (hB : IsBasis B)
    (h3 : e8.symm 3 ∉ B) (h5 : e8.symm 5 ∉ B) (h6 : e8.symm 6 ∈ B) (h7 : e8.symm 7 ∈ B) :
    dist (vec Bapex) (vec B) ≤ Real.sqrt 2 := by
  have he3 : e8.symm 3 = (1, 1, 0) := by decide
  have he5 : e8.symm 5 = (1, 0, 1) := by decide
  have he6 : e8.symm 6 = (0, 1, 1) := by decide
  have he7 : e8.symm 7 = (1, 1, 1) := by decide
  have h3' : (1, 1, 0) ∉ B := he3 ▸ h3
  have h5' : (1, 0, 1) ∉ B := he5 ▸ h5
  have h6' : (0, 1, 1) ∈ B := he6 ▸ h6
  have h7' : (1, 1, 1) ∈ B := he7 ▸ h7
  have hcard : (Bapex ∩ B).card ≥ 3 := by
    have hsub : B ⊆ {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)} := by
      intro v hv
      rcases v with ⟨a, b, c⟩
      rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact absurd hv h5'
      · exact absurd hv h3'
      · simp
    by_cases h2 : (0, 1, 0) ∈ B
    · have hsub3 : ({(0, 1, 0), (0, 1, 1), (1, 1, 1)} : Finset V3) ⊆ Bapex ∩ B := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [Bapex, h2, h6', h7']
      calc (Bapex ∩ B).card ≥ ({(0, 1, 0), (0, 1, 1), (1, 1, 1)} : Finset V3).card :=
            Finset.card_le_card hsub3
        _ = 3 := by decide
    · by_cases h4 : (0, 0, 1) ∈ B
      · have hsub3 : ({(0, 0, 1), (0, 1, 1), (1, 1, 1)} : Finset V3) ⊆ Bapex ∩ B := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [Bapex, h4, h6', h7']
        calc (Bapex ∩ B).card ≥ ({(0, 0, 1), (0, 1, 1), (1, 1, 1)} : Finset V3).card :=
              Finset.card_le_card hsub3
          _ = 3 := by decide
      · exfalso
        have hsub4 : B ⊆ {(0, 0, 0), (1, 0, 0), (0, 1, 1), (1, 1, 1)} := by
          intro v hv
          have := hsub hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hv h2
          · exact absurd hv h4
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hEq : B = {(0, 0, 0), (1, 0, 0), (0, 1, 1), (1, 1, 1)} :=
          Finset.eq_of_subset_of_card_le hsub4 (by rw [hB.1]; decide)
        have hsum0 : ∑ v ∈ B, v = 0 := by rw [hEq]; decide
        exact hB.2 hsum0
  have hsq : dist (vec Bapex) (vec B) ^ 2 ≤ 2 := by
    rw [vec_dist_sq_eq]
    have h1 : (∑ v : V3, if (v ∈ Bapex ↔ v ∈ B) then (0 : ℝ) else 1) =
        ((Bapex \ B).card + (B \ Bapex).card : ℝ) := by
      have hsplit : ∀ v : V3, (if (v ∈ Bapex ↔ v ∈ B) then (0 : ℝ) else 1) =
          (if v ∈ Bapex \ B then (1 : ℝ) else 0) + (if v ∈ B \ Bapex then (1 : ℝ) else 0) := by
        intro v
        by_cases h1 : v ∈ Bapex <;> by_cases h2 : v ∈ B <;> simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1]
    have hc1 : (Bapex \ B).card = 4 - (Bapex ∩ B).card := by
      have := Finset.card_sdiff_add_card_inter Bapex B
      have ha : Bapex.card = 4 := isBasis_Bapex.1
      omega
    have hc2 : (B \ Bapex).card = 4 - (Bapex ∩ B).card := by
      have := Finset.card_sdiff_add_card_inter B Bapex
      rw [Finset.inter_comm] at this
      have hb : B.card = 4 := hB.1
      omega
    have hnat : (Bapex \ B).card + (B \ Bapex).card ≤ 2 := by omega
    exact_mod_cast hnat
  have hle : dist (vec Bapex) (vec B) ≤ Real.sqrt (dist (vec Bapex) (vec B) ^ 2) := by
    rw [Real.sqrt_sq dist_nonneg]
  exact hle.trans (Real.sqrt_le_sqrt hsq)

private lemma Fpyr_subset_closedBall :
    Fpyr ⊆ Metric.closedBall (vec Bapex) (Real.sqrt 2) := by
  rw [face_eq_convexHull_inter_points isFace_Fpyr]
  refine convexHull_min ?_ (convex_closedBall (vec Bapex) (Real.sqrt 2))
  intro p hp
  rcases (mem_points_iff p).mp hp.2 with ⟨B, hB, rfl⟩
  have hpyr := hp.1.2
  simp only [pyrLin, LinearMap.coe_mk, AddHom.coe_mk, vec_ofLp] at hpyr
  have h3 : e8.symm 3 ∉ B := by
    by_contra h
    simp only [h, ↓reduceIte] at hpyr
    split_ifs at hpyr <;> norm_num at hpyr
  have h5 : e8.symm 5 ∉ B := by
    by_contra h
    simp only [h, ↓reduceIte] at hpyr
    split_ifs at hpyr <;> norm_num at hpyr
  have h6 : e8.symm 6 ∈ B := by
    by_contra h
    simp only [h, ↓reduceIte] at hpyr
    split_ifs at hpyr <;> norm_num at hpyr
  have h7 : e8.symm 7 ∈ B := by
    by_contra h
    simp only [h, ↓reduceIte] at hpyr
    split_ifs at hpyr <;> norm_num at hpyr
  rw [Metric.mem_closedBall, dist_comm]
  exact pyr_vertex_dist_le hB h3 h5 h6 h7

private lemma dist_base1_base4 : dist (vec Bbase1) (vec Bbase4) ^ 2 = 4 := by
  rw [vec_dist_sq_eq]
  have h : (∑ v : V3, if (v ∈ Bbase1 ↔ v ∈ Bbase4) then (0 : ℝ) else 1) =
      ((Finset.univ.filter (fun v : V3 => ¬ (v ∈ Bbase1 ↔ v ∈ Bbase4))).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ Bbase1 ↔ v ∈ Bbase4 <;> simp [hv]
  rw [h]
  have hc : (Finset.univ.filter (fun v : V3 => ¬ (v ∈ Bbase1 ↔ v ∈ Bbase4))).card = 4 := by decide
  rw [hc]
  norm_num

private lemma not_uniform_P : ¬ Uniform P := by
  intro hunif
  have hvt : VertexTransitive Fpyr := (hunif Fpyr isFace_Fpyr ⟨vec Bapex, vec_Bapex_mem_Fpyr⟩).1
  have hapex : vec Bapex ∈ Set.extremePoints ℝ Fpyr :=
    extremePoints_mono_mem vec_Bapex_mem_Fpyr (vec_mem_extremePoints_P isBasis_Bapex)
  have hbase1 : vec Bbase1 ∈ Set.extremePoints ℝ Fpyr :=
    extremePoints_mono_mem vec_Bbase1_mem_Fpyr (vec_mem_extremePoints_P isBasis_Bbase1)
  rcases hvt (vec Bapex) hapex (vec Bbase1) hbase1 with ⟨g, hgF, hgapex⟩
  have hb4_in : vec Bbase4 ∈ g '' Fpyr := hgF.symm ▸ vec_Bbase4_mem_Fpyr
  rcases hb4_in with ⟨z, hzF, hgz⟩
  have hdist_eq : dist (vec Bbase1) (vec Bbase4) = dist (vec Bapex) z := by
    rw [← hgapex, ← hgz, g.dist_eq]
  have hle : dist (vec Bapex) z ≤ Real.sqrt 2 := by
    have hzball := Fpyr_subset_closedBall hzF
    rw [Metric.mem_closedBall, dist_comm] at hzball
    exact hzball
  have hsq : dist (vec Bbase1) (vec Bbase4) ^ 2 ≤ 2 := by
    rw [hdist_eq]
    calc dist (vec Bapex) z ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hle 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  linarith [dist_base1_base4]

end MO322045Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322045.main) := by
  intro hmain
  have hunif := hmain 8 MO322045Proof.points MO322045Proof.points_nonempty
    ⟨MO322045Proof.vertexTransitive_P, MO322045Proof.edgeTransitive_P⟩
  exact MO322045Proof.not_uniform_P hunif
