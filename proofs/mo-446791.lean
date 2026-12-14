-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_446791

namespace MO446791Disproof

private def AdmissibleG {G : Type*} [AddCommGroup G] [DecidableEq G] (A B C : Finset G) : Prop :=
  (∀ a' ∈ A, ∀ b' ∈ B,
      (A.image (· + b') ∩ B.image (· + a') ∩ C.image (fun c => -c)).card ≤ 1) ∧
  (∀ a' ∈ A, ∀ c' ∈ C,
      (A.image (· + c') ∩ B.image (fun b => -b) ∩ C.image (· + a')).card ≤ 1) ∧
  (∀ b' ∈ B, ∀ c' ∈ C,
      (A.image (fun a => -a) ∩ B.image (· + c') ∩ C.image (· + b')).card ≤ 1)

private def numSolutionsG {G : Type*} [AddCommGroup G] [DecidableEq G] (A B C : Finset G) : ℕ :=
  ((A ×ˢ B ×ˢ C).filter fun t => t.1 + t.2.1 + t.2.2 = 0).card

private lemma admissibleG_map {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (e : G ≃+ H) {A B C : Finset G}
    (h : AdmissibleG A B C) :
    AdmissibleG (A.image e) (B.image e) (C.image e) := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a' ha' b' hb'
    rcases Finset.mem_image.mp ha' with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b0, hb0, rfl⟩
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have pull : ∀ z, z ∈ (A.image e).image (· + e b0) ∩ (B.image e).image (· + e a0) ∩
        (C.image e).image (fun c => -c) →
        e.symm z ∈ A.image (· + b0) ∩ B.image (· + a0) ∩ C.image (fun c => -c) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image] at hz ⊢
      rcases hz with ⟨⟨⟨_, ⟨a, ha, rfl⟩, hza⟩, ⟨_, ⟨b, hb, rfl⟩, hzb⟩⟩, ⟨_, ⟨c, hc, rfl⟩, hzc⟩⟩
      refine ⟨⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩, ⟨c, hc, ?_⟩⟩
      · apply e.injective; simpa [map_add] using hza
      · apply e.injective; simpa [map_add] using hzb
      · apply e.injective; simpa [map_neg] using hzc
    have hxy := Finset.card_le_one.mp (h1 a0 ha0 b0 hb0) (e.symm x) (pull x hx) (e.symm y) (pull y hy)
    exact e.symm.injective hxy
  · intro a' ha' c' hc'
    rcases Finset.mem_image.mp ha' with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨c0, hc0, rfl⟩
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have pull : ∀ z, z ∈ (A.image e).image (· + e c0) ∩ (B.image e).image (fun b => -b) ∩
        (C.image e).image (· + e a0) →
        e.symm z ∈ A.image (· + c0) ∩ B.image (fun b => -b) ∩ C.image (· + a0) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image] at hz ⊢
      rcases hz with ⟨⟨⟨_, ⟨a, ha, rfl⟩, hza⟩, ⟨_, ⟨b, hb, rfl⟩, hzb⟩⟩, ⟨_, ⟨c, hc, rfl⟩, hzc⟩⟩
      refine ⟨⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩, ⟨c, hc, ?_⟩⟩
      · apply e.injective; simpa [map_add] using hza
      · apply e.injective; simpa [map_neg] using hzb
      · apply e.injective; simpa [map_add] using hzc
    have hxy := Finset.card_le_one.mp (h2 a0 ha0 c0 hc0) (e.symm x) (pull x hx) (e.symm y) (pull y hy)
    exact e.symm.injective hxy
  · intro b' hb' c' hc'
    rcases Finset.mem_image.mp hb' with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨c0, hc0, rfl⟩
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have pull : ∀ z, z ∈ (A.image e).image (fun a => -a) ∩ (B.image e).image (· + e c0) ∩
        (C.image e).image (· + e b0) →
        e.symm z ∈ A.image (fun a => -a) ∩ B.image (· + c0) ∩ C.image (· + b0) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image] at hz ⊢
      rcases hz with ⟨⟨⟨_, ⟨a, ha, rfl⟩, hza⟩, ⟨_, ⟨b, hb, rfl⟩, hzb⟩⟩, ⟨_, ⟨c, hc, rfl⟩, hzc⟩⟩
      refine ⟨⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩, ⟨c, hc, ?_⟩⟩
      · apply e.injective; simpa [map_neg] using hza
      · apply e.injective; simpa [map_add] using hzb
      · apply e.injective; simpa [map_add] using hzc
    have hxy := Finset.card_le_one.mp (h3 b0 hb0 c0 hc0) (e.symm x) (pull x hx) (e.symm y) (pull y hy)
    exact e.symm.injective hxy

private lemma numSolutionsG_map_ge {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (e : G ≃+ H) (A B C : Finset G) :
    numSolutionsG A B C ≤ numSolutionsG (A.image e) (B.image e) (C.image e) := by
  unfold numSolutionsG
  refine Finset.card_le_card_of_injOn (fun t => (e t.1, e t.2.1, e t.2.2)) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at ht ⊢
    rcases ht with ⟨⟨ha, hb, hc⟩, hsum⟩
    refine ⟨⟨⟨t.1, ha, rfl⟩, ⟨t.2.1, hb, rfl⟩, ⟨t.2.2, hc, rfl⟩⟩, ?_⟩
    rw [← map_add, ← map_add, hsum, map_zero]
  · intro t1 _ t2 _ h
    simp only [Prod.mk.injEq] at h
    ext
    · exact e.injective h.1
    · exact e.injective h.2.1
    · exact e.injective h.2.2

private lemma admissibleG_prod {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H]
    {A1 B1 C1 : Finset G} {A2 B2 C2 : Finset H}
    (h1 : AdmissibleG A1 B1 C1) (h2 : AdmissibleG A2 B2 C2) :
    AdmissibleG (A1 ×ˢ A2) (B1 ×ˢ B2) (C1 ×ˢ C2) := by
  rcases h1 with ⟨h1a, h1b, h1c⟩
  rcases h2 with ⟨h2a, h2b, h2c⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a' ha' b' hb'
    rw [Finset.mem_product] at ha' hb'
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have proj1 : ∀ z : G × H,
        z ∈ (A1 ×ˢ A2).image (· + b') ∩ (B1 ×ˢ B2).image (· + a') ∩ (C1 ×ˢ C2).image (fun c => -c) →
        z.1 ∈ A1.image (· + b'.1) ∩ B1.image (· + a'.1) ∩ C1.image (fun c => -c) ∧
        z.2 ∈ A2.image (· + b'.2) ∩ B2.image (· + a'.2) ∩ C2.image (fun c => -c) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product] at hz ⊢
      rcases hz with ⟨⟨⟨a, ⟨ha1, ha2⟩, hza⟩, ⟨b, ⟨hb1, hb2⟩, hzb⟩⟩, ⟨c, ⟨hc1, hc2⟩, hzc⟩⟩
      exact ⟨⟨⟨⟨a.1, ha1, congrArg Prod.fst hza⟩, ⟨b.1, hb1, congrArg Prod.fst hzb⟩⟩,
              ⟨c.1, hc1, congrArg Prod.fst hzc⟩⟩,
             ⟨⟨⟨a.2, ha2, congrArg Prod.snd hza⟩, ⟨b.2, hb2, congrArg Prod.snd hzb⟩⟩,
              ⟨c.2, hc2, congrArg Prod.snd hzc⟩⟩⟩
    have hx' := proj1 x hx
    have hy' := proj1 y hy
    ext
    · exact Finset.card_le_one.mp (h1a a'.1 ha'.1 b'.1 hb'.1) x.1 hx'.1 y.1 hy'.1
    · exact Finset.card_le_one.mp (h2a a'.2 ha'.2 b'.2 hb'.2) x.2 hx'.2 y.2 hy'.2
  · intro a' ha' c' hc'
    rw [Finset.mem_product] at ha' hc'
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have proj2 : ∀ z : G × H,
        z ∈ (A1 ×ˢ A2).image (· + c') ∩ (B1 ×ˢ B2).image (fun b => -b) ∩ (C1 ×ˢ C2).image (· + a') →
        z.1 ∈ A1.image (· + c'.1) ∩ B1.image (fun b => -b) ∩ C1.image (· + a'.1) ∧
        z.2 ∈ A2.image (· + c'.2) ∩ B2.image (fun b => -b) ∩ C2.image (· + a'.2) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product] at hz ⊢
      rcases hz with ⟨⟨⟨a, ⟨ha1, ha2⟩, hza⟩, ⟨b, ⟨hb1, hb2⟩, hzb⟩⟩, ⟨c, ⟨hc1, hc2⟩, hzc⟩⟩
      exact ⟨⟨⟨⟨a.1, ha1, congrArg Prod.fst hza⟩, ⟨b.1, hb1, congrArg Prod.fst hzb⟩⟩,
              ⟨c.1, hc1, congrArg Prod.fst hzc⟩⟩,
             ⟨⟨⟨a.2, ha2, congrArg Prod.snd hza⟩, ⟨b.2, hb2, congrArg Prod.snd hzb⟩⟩,
              ⟨c.2, hc2, congrArg Prod.snd hzc⟩⟩⟩
    have hx' := proj2 x hx
    have hy' := proj2 y hy
    ext
    · exact Finset.card_le_one.mp (h1b a'.1 ha'.1 c'.1 hc'.1) x.1 hx'.1 y.1 hy'.1
    · exact Finset.card_le_one.mp (h2b a'.2 ha'.2 c'.2 hc'.2) x.2 hx'.2 y.2 hy'.2
  · intro b' hb' c' hc'
    rw [Finset.mem_product] at hb' hc'
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have proj3 : ∀ z : G × H,
        z ∈ (A1 ×ˢ A2).image (fun a => -a) ∩ (B1 ×ˢ B2).image (· + c') ∩ (C1 ×ˢ C2).image (· + b') →
        z.1 ∈ A1.image (fun a => -a) ∩ B1.image (· + c'.1) ∩ C1.image (· + b'.1) ∧
        z.2 ∈ A2.image (fun a => -a) ∩ B2.image (· + c'.2) ∩ C2.image (· + b'.2) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product] at hz ⊢
      rcases hz with ⟨⟨⟨a, ⟨ha1, ha2⟩, hza⟩, ⟨b, ⟨hb1, hb2⟩, hzb⟩⟩, ⟨c, ⟨hc1, hc2⟩, hzc⟩⟩
      exact ⟨⟨⟨⟨a.1, ha1, congrArg Prod.fst hza⟩, ⟨b.1, hb1, congrArg Prod.fst hzb⟩⟩,
              ⟨c.1, hc1, congrArg Prod.fst hzc⟩⟩,
             ⟨⟨⟨a.2, ha2, congrArg Prod.snd hza⟩, ⟨b.2, hb2, congrArg Prod.snd hzb⟩⟩,
              ⟨c.2, hc2, congrArg Prod.snd hzc⟩⟩⟩
    have hx' := proj3 x hx
    have hy' := proj3 y hy
    ext
    · exact Finset.card_le_one.mp (h1c b'.1 hb'.1 c'.1 hc'.1) x.1 hx'.1 y.1 hy'.1
    · exact Finset.card_le_one.mp (h2c b'.2 hb'.2 c'.2 hc'.2) x.2 hx'.2 y.2 hy'.2

private lemma numSolutionsG_prod_ge {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H]
    (A1 B1 C1 : Finset G) (A2 B2 C2 : Finset H) :
    numSolutionsG A1 B1 C1 * numSolutionsG A2 B2 C2 ≤
      numSolutionsG (A1 ×ˢ A2) (B1 ×ˢ B2) (C1 ×ˢ C2) := by
  unfold numSolutionsG
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p => ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp ⊢
    rcases hp with ⟨⟨⟨ha1, hb1, hc1⟩, hs1⟩, ⟨⟨ha2, hb2, hc2⟩, hs2⟩⟩
    refine ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, ?_⟩
    ext
    · exact hs1
    · exact hs2
  · intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
    rcases p2 with ⟨⟨a1', b1', c1'⟩, ⟨a2', b2', c2'⟩⟩
    simp only [Prod.mk.injEq] at h ⊢
    tauto

private def setA (G1 G2 G3 : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    [Fintype G1] [Fintype G2] [Fintype G3] [DecidableEq G1] [DecidableEq G2] [DecidableEq G3] :
    Finset (G1 × G2 × G3) :=
  Finset.univ.filter fun p =>
    (p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 = 0) ∨ (p.1 = 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0)

private def setB (G1 G2 G3 : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    [Fintype G1] [Fintype G2] [Fintype G3] [DecidableEq G1] [DecidableEq G2] [DecidableEq G3] :
    Finset (G1 × G2 × G3) :=
  Finset.univ.filter fun p =>
    (p.1 = 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0) ∨ (p.1 ≠ 0 ∧ p.2.1 = 0 ∧ p.2.2 ≠ 0)

private def setC (G1 G2 G3 : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    [Fintype G1] [Fintype G2] [Fintype G3] [DecidableEq G1] [DecidableEq G2] [DecidableEq G3] :
    Finset (G1 × G2 × G3) :=
  Finset.univ.filter fun p =>
    (p.1 ≠ 0 ∧ p.2.1 = 0 ∧ p.2.2 ≠ 0) ∨ (p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 = 0)

private lemma base_cond1 {G1 G2 G3 : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    [Fintype G1] [Fintype G2] [Fintype G3] [DecidableEq G1] [DecidableEq G2] [DecidableEq G3] :
    ∀ a' ∈ setA G1 G2 G3, ∀ b' ∈ setB G1 G2 G3,
      ((setA G1 G2 G3).image (· + b') ∩ (setB G1 G2 G3).image (· + a') ∩
        (setC G1 G2 G3).image (fun c => -c)).card ≤ 1 := by
  intro a' ha' b' hb'
  have hchar : ∀ x ∈ (setA G1 G2 G3).image (· + b') ∩ (setB G1 G2 G3).image (· + a') ∩
      (setC G1 G2 G3).image (fun c => -c),
      (a'.2.2 = 0 ∧ x = (a'.1, 0, b'.2.2)) ∨ (a'.1 = 0 ∧ x = (b'.1, a'.2.1, 0)) := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_image, setA, setB, setC,
      Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb' hx
    rcases hx with ⟨⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩, ⟨c, hc, hxc⟩⟩
    have hx1a : a.1 + b'.1 = x.1 := congrArg Prod.fst hxa
    have hx2a : a.2.1 + b'.2.1 = x.2.1 := congrArg (fun p => p.2.1) hxa
    have hx3a : a.2.2 + b'.2.2 = x.2.2 := congrArg (fun p => p.2.2) hxa
    have hx1b : b.1 + a'.1 = x.1 := congrArg Prod.fst hxb
    have hx2b : b.2.1 + a'.2.1 = x.2.1 := congrArg (fun p => p.2.1) hxb
    have hx3b : b.2.2 + a'.2.2 = x.2.2 := congrArg (fun p => p.2.2) hxb
    have hx1c : -c.1 = x.1 := congrArg Prod.fst hxc
    have hx2c : -c.2.1 = x.2.1 := congrArg (fun p => p.2.1) hxc
    have hx3c : -c.2.2 = x.2.2 := congrArg (fun p => p.2.2) hxc
    rcases hc with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
    · left
      have hx2 : x.2.1 = 0 := by rw [← hx2c, hc2, neg_zero]
      have hx1ne : x.1 ≠ 0 := by rw [← hx1c]; exact neg_ne_zero.mpr hc1
      have ha2ne : a.2.1 ≠ 0 := by rcases ha with h | h <;> exact h.2.1
      have hb'2ne : b'.2.1 ≠ 0 := by
        intro h0; rw [h0, add_zero] at hx2a; exact ha2ne (hx2a.trans hx2)
      have hb'1 : b'.1 = 0 := by
        rcases hb' with h | h
        · exact h.1
        · exact absurd h.2.1 hb'2ne
      have ha1ne : a.1 ≠ 0 := by
        intro h0; rw [h0, hb'1, add_zero] at hx1a; exact hx1ne hx1a.symm
      have ha3 : a.2.2 = 0 := by
        rcases ha with h | h
        · exact h.2.2
        · exact absurd h.1 ha1ne
      have hx3 : x.2.2 = b'.2.2 := by rw [← hx3a, ha3, zero_add]
      have ha'2ne : a'.2.1 ≠ 0 := by rcases ha' with h | h <;> exact h.2.1
      have hb2ne : b.2.1 ≠ 0 := by
        intro h0; rw [h0, zero_add] at hx2b; exact ha'2ne (hx2b.trans hx2)
      have hb1 : b.1 = 0 := by
        rcases hb with h | h
        · exact h.1
        · exact absurd h.2.1 hb2ne
      have hx1 : x.1 = a'.1 := by rw [← hx1b, hb1, zero_add]
      have ha'1ne : a'.1 ≠ 0 := by rw [← hx1]; exact hx1ne
      have ha'3 : a'.2.2 = 0 := by
        rcases ha' with h | h
        · exact h.2.2
        · exact absurd h.1 ha'1ne
      refine ⟨ha'3, ?_⟩
      ext
      · exact hx1
      · exact hx2
      · exact hx3
    · right
      have hx3 : x.2.2 = 0 := by rw [← hx3c, hc3, neg_zero]
      have hx1ne : x.1 ≠ 0 := by rw [← hx1c]; exact neg_ne_zero.mpr hc1
      have hb3ne : b.2.2 ≠ 0 := by rcases hb with h | h <;> exact h.2.2
      have ha'3ne : a'.2.2 ≠ 0 := by
        intro h0; rw [h0, add_zero] at hx3b; exact hb3ne (hx3b.trans hx3)
      have ha'1 : a'.1 = 0 := by
        rcases ha' with h | h
        · exact absurd h.2.2 ha'3ne
        · exact h.1
      have hb1ne : b.1 ≠ 0 := by
        intro h0; rw [h0, ha'1, add_zero] at hx1b; exact hx1ne hx1b.symm
      have hb2 : b.2.1 = 0 := by
        rcases hb with h | h
        · exact absurd h.1 hb1ne
        · exact h.2.1
      have hx2 : x.2.1 = a'.2.1 := by rw [← hx2b, hb2, zero_add]
      have hb'3ne : b'.2.2 ≠ 0 := by rcases hb' with h | h <;> exact h.2.2
      have ha3ne : a.2.2 ≠ 0 := by
        intro h0; rw [h0, zero_add] at hx3a; exact hb'3ne (hx3a.trans hx3)
      have ha1 : a.1 = 0 := by
        rcases ha with h | h
        · exact absurd h.2.2 ha3ne
        · exact h.1
      have hx1 : x.1 = b'.1 := by rw [← hx1a, ha1, zero_add]
      refine ⟨ha'1, ?_⟩
      ext
      · exact hx1
      · exact hx2
      · exact hx3
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
  rcases hchar x hx with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ <;>
    rcases hchar y hy with ⟨hy0, rfl⟩ | ⟨hy0, rfl⟩
  · rfl
  · rcases ha' with h | h
    · exact absurd hy0 h.1
    · exact absurd hx0 h.2.2
  · rcases ha' with h | h
    · exact absurd hx0 h.1
    · exact absurd hy0 h.2.2
  · rfl

private lemma base_admissible {G1 G2 G3 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    [AddCommGroup G3] [Fintype G1] [Fintype G2] [Fintype G3]
    [DecidableEq G1] [DecidableEq G2] [DecidableEq G3] :
    AdmissibleG (setA G1 G2 G3) (setB G1 G2 G3) (setC G1 G2 G3) := by
  refine ⟨base_cond1, ?_, ?_⟩
  · intro a' ha' c' hc'
    let rot : G1 × G2 × G3 ≃+ G3 × G1 × G2 :=
      { toFun := fun p => (p.2.2, p.1, p.2.1)
        invFun := fun q => (q.2.1, q.2.2, q.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have hA : ∀ p, p ∈ setA G1 G2 G3 ↔ rot p ∈ setB G3 G1 G2 := by
      intro p
      simp only [setA, setB, Finset.mem_filter, Finset.mem_univ, true_and, rot]
      tauto
    have hB : ∀ p, p ∈ setB G1 G2 G3 ↔ rot p ∈ setC G3 G1 G2 := by
      intro p
      simp only [setB, setC, Finset.mem_filter, Finset.mem_univ, true_and, rot]
      tauto
    have hC : ∀ p, p ∈ setC G1 G2 G3 ↔ rot p ∈ setA G3 G1 G2 := by
      intro p
      simp only [setC, setA, Finset.mem_filter, Finset.mem_univ, true_and, rot]
      tauto
    have hcond := base_cond1 (rot c') ((hC c').mp hc') (rot a') ((hA a').mp ha')
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have push : ∀ z, z ∈ (setA G1 G2 G3).image (· + c') ∩ (setB G1 G2 G3).image (fun b => -b) ∩
        (setC G1 G2 G3).image (· + a') →
        rot z ∈ (setA G3 G1 G2).image (· + rot a') ∩ (setB G3 G1 G2).image (· + rot c') ∩
          (setC G3 G1 G2).image (fun b => -b) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image] at hz ⊢
      rcases hz with ⟨⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩, ⟨c, hc, hzc⟩⟩
      refine ⟨⟨⟨rot c, (hC c).mp hc, ?_⟩, ⟨rot a, (hA a).mp ha, ?_⟩⟩, ⟨rot b, (hB b).mp hb, ?_⟩⟩
      · rw [← map_add, hzc]
      · rw [← map_add, hza]
      · rw [← map_neg, hzb]
    exact rot.injective (Finset.card_le_one.mp hcond (rot x) (push x hx) (rot y) (push y hy))
  · intro b' hb' c' hc'
    let rot : G1 × G2 × G3 ≃+ G2 × G3 × G1 :=
      { toFun := fun p => (p.2.1, p.2.2, p.1)
        invFun := fun q => (q.2.2, q.1, q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have hA : ∀ p, p ∈ setA G1 G2 G3 ↔ rot p ∈ setC G2 G3 G1 := by
      intro p
      simp only [setA, setC, Finset.mem_filter, Finset.mem_univ, true_and, rot]
      tauto
    have hB : ∀ p, p ∈ setB G1 G2 G3 ↔ rot p ∈ setA G2 G3 G1 := by
      intro p
      simp only [setB, setA, Finset.mem_filter, Finset.mem_univ, true_and, rot]
      tauto
    have hC : ∀ p, p ∈ setC G1 G2 G3 ↔ rot p ∈ setB G2 G3 G1 := by
      intro p
      simp only [setC, setB, Finset.mem_filter, Finset.mem_univ, true_and, rot]
      tauto
    have hcond := base_cond1 (rot b') ((hB b').mp hb') (rot c') ((hC c').mp hc')
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have push : ∀ z, z ∈ (setA G1 G2 G3).image (fun a => -a) ∩ (setB G1 G2 G3).image (· + c') ∩
        (setC G1 G2 G3).image (· + b') →
        rot z ∈ (setA G2 G3 G1).image (· + rot c') ∩ (setB G2 G3 G1).image (· + rot b') ∩
          (setC G2 G3 G1).image (fun a => -a) := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_image] at hz ⊢
      rcases hz with ⟨⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩, ⟨c, hc, hzc⟩⟩
      refine ⟨⟨⟨rot b, (hB b).mp hb, ?_⟩, ⟨rot c, (hC c).mp hc, ?_⟩⟩, ⟨rot a, (hA a).mp ha, ?_⟩⟩
      · rw [← map_add, hzb]
      · rw [← map_add, hzc]
      · rw [← map_neg, hza]
    exact rot.injective (Finset.card_le_one.mp hcond (rot x) (push x hx) (rot y) (push y hy))

private lemma base_numSolutions {G1 G2 G3 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    [AddCommGroup G3] [Fintype G1] [Fintype G2] [Fintype G3]
    [DecidableEq G1] [DecidableEq G2] [DecidableEq G3] :
    2 * (Fintype.card G1 - 1) * (Fintype.card G2 - 1) * (Fintype.card G3 - 1) ≤
      numSolutionsG (setA G1 G2 G3) (setB G1 G2 G3) (setC G1 G2 G3) := by
  let N1 : Finset G1 := Finset.univ.erase 0
  let N2 : Finset G2 := Finset.univ.erase 0
  let N3 : Finset G3 := Finset.univ.erase 0
  have hcard : (Finset.univ ×ˢ N1 ×ˢ N2 ×ˢ N3 : Finset (Bool × G1 × G2 × G3)).card =
      2 * (Fintype.card G1 - 1) * (Fintype.card G2 - 1) * (Fintype.card G3 - 1) := by
    have h1 : N1.card = Fintype.card G1 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G1)), Finset.card_univ]
    have h2 : N2.card = Fintype.card G2 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G2)), Finset.card_univ]
    have h3 : N3.card = Fintype.card G3 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G3)), Finset.card_univ]
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, h1, h2, h3]
    ring
  rw [← hcard]
  unfold numSolutionsG
  refine Finset.card_le_card_of_injOn
    (fun p : Bool × G1 × G2 × G3 =>
      if p.1 then ((0, p.2.2.1, p.2.2.2), (p.2.1, 0, -p.2.2.2), (-p.2.1, -p.2.2.1, 0))
      else ((p.2.1, p.2.2.1, 0), (0, -p.2.2.1, p.2.2.2), (-p.2.1, 0, -p.2.2.2))) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, N1, N2, N3,
      Finset.mem_erase, and_true] at hp
    rcases hp with ⟨hx, hy, hz⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, setA, setB, setC,
      Finset.mem_univ, true_and]
    cases p.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨Or.inl ⟨hx, hy, trivial⟩, Or.inl ⟨trivial, neg_ne_zero.mpr hy, hz⟩,
        Or.inl ⟨neg_ne_zero.mpr hx, trivial, neg_ne_zero.mpr hz⟩⟩, ?_⟩
      ext <;> simp
    · simp only [↓reduceIte]
      refine ⟨⟨Or.inr ⟨trivial, hy, hz⟩, Or.inr ⟨hx, trivial, neg_ne_zero.mpr hz⟩,
        Or.inr ⟨neg_ne_zero.mpr hx, neg_ne_zero.mpr hy, trivial⟩⟩, ?_⟩
      ext <;> simp
  · intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, N1, N2, N3,
      Finset.mem_erase, and_true] at hp hq
    rcases p with ⟨bp, x1, y1, z1⟩
    rcases q with ⟨bq, x2, y2, z2⟩
    cases bp <;> cases bq
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl, _⟩, ⟨_, _, rfl⟩, _⟩
      rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      exact absurd heq.1.2.2.symm hq.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      exact absurd heq.1.2.2 hp.2.2
    · simp only [↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨_, rfl, rfl⟩, ⟨rfl, _, _⟩, _⟩
      rfl

private lemma coprime_of_lt_prime {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hlt : a < p) :
    Nat.Coprime a p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)).symm

private lemma step_arith {p1 p2 p3 : ℕ} (h1 : 7 ≤ p1) (h2 : 7 ≤ p2) (h3 : 7 ≤ p3) :
    5 * (p1 * (p2 * p3)) ≤ 4 * (2 * (p1 - 1) * (p2 - 1) * (p3 - 1)) := by
  have q1 : 6 * p1 ≤ 7 * (p1 - 1) := by omega
  have q2 : 6 * p2 ≤ 7 * (p2 - 1) := by omega
  have q3 : 6 * p3 ≤ 7 * (p3 - 1) := by omega
  have m12 : 6 * p1 * (6 * p2) ≤ 7 * (p1 - 1) * (7 * (p2 - 1)) := Nat.mul_le_mul q1 q2
  have m123 : 6 * p1 * (6 * p2) * (6 * p3) ≤
      7 * (p1 - 1) * (7 * (p2 - 1)) * (7 * (p3 - 1)) := Nat.mul_le_mul m12 q3
  have hmul : 343 * (5 * (p1 * (p2 * p3))) ≤
      343 * (4 * (2 * (p1 - 1) * (p2 - 1) * (p3 - 1))) := by
    calc 343 * (5 * (p1 * (p2 * p3)))
        = 1715 * (p1 * p2 * p3) := by ring
      _ ≤ 1728 * (p1 * p2 * p3) := Nat.mul_le_mul_right _ (by decide)
      _ = 8 * (6 * p1 * (6 * p2) * (6 * p3)) := by ring
      _ ≤ 8 * (7 * (p1 - 1) * (7 * (p2 - 1)) * (7 * (p3 - 1))) := Nat.mul_le_mul_left 8 m123
      _ = 343 * (4 * (2 * (p1 - 1) * (p2 - 1) * (p3 - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private lemma exists_exponential_growth :
    ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ∃ A B C : Finset (ZMod n),
      OMA.S_mo_446791.Admissible n A B C ∧
      5 ^ k * n ≤ 4 ^ k * OMA.S_mo_446791.numSolutions n A B C := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, le_rfl, {0}, {0}, {0}, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        (intro _ _ _ _; exact (Finset.card_le_univ _).trans (by simp))
    · have hsol : OMA.S_mo_446791.numSolutions 1 {0} {0} {0} = 1 := by
        unfold OMA.S_mo_446791.numSolutions
        decide
      rw [hsol]
      simp
  | succ k ih =>
    rcases ih with ⟨n, hn, A, B, C, hadm, hineq⟩
    rcases Nat.exists_infinite_primes (max n 7 + 1) with ⟨p1, hp1ge, hp1⟩
    rcases Nat.exists_infinite_primes (p1 + 1) with ⟨p2, hp2ge, hp2⟩
    rcases Nat.exists_infinite_primes (p2 + 1) with ⟨p3, hp3ge, hp3⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
    have h7p1 : 7 ≤ p1 := by omega
    have h7p2 : 7 ≤ p2 := by omega
    have h7p3 : 7 ≤ p3 := by omega
    have hnp1 : n < p1 := by omega
    have hnp2 : n < p2 := by omega
    have hnp3 : n < p3 := by omega
    have hp1p2 : p1 < p2 := by omega
    have hp1p3 : p1 < p3 := by omega
    have hp2p3 : p2 < p3 := by omega
    have c_p2p3 : Nat.Coprime p2 p3 := coprime_of_lt_prime hp2.pos hp3 hp2p3
    have c_p1_p2p3 : Nat.Coprime p1 (p2 * p3) :=
      (coprime_of_lt_prime hp1.pos hp2 hp1p2).mul_right (coprime_of_lt_prime hp1.pos hp3 hp1p3)
    have c_n_m : Nat.Coprime n (p1 * (p2 * p3)) :=
      (coprime_of_lt_prime hn_pos hp1 hnp1).mul_right
        ((coprime_of_lt_prime hn_pos hp2 hnp2).mul_right (coprime_of_lt_prime hn_pos hp3 hnp3))
    let m : ℕ := p1 * (p2 * p3)
    have : NeZero p1 := ⟨hp1.ne_zero⟩
    have : NeZero p2 := ⟨hp2.ne_zero⟩
    have : NeZero p3 := ⟨hp3.ne_zero⟩
    let e23 : ZMod p2 × ZMod p3 ≃+ ZMod (p2 * p3) :=
      (ZMod.chineseRemainder c_p2p3).toAddEquiv.symm
    let e_m : ZMod p1 × ZMod p2 × ZMod p3 ≃+ ZMod m :=
      ((AddEquiv.refl (ZMod p1)).prodCongr e23).trans
        (ZMod.chineseRemainder c_p1_p2p3).toAddEquiv.symm
    let e_all : ZMod n × (ZMod p1 × ZMod p2 × ZMod p3) ≃+ ZMod (n * m) :=
      ((AddEquiv.refl (ZMod n)).prodCongr e_m).trans
        (ZMod.chineseRemainder c_n_m).toAddEquiv.symm
    let A0 := setA (ZMod p1) (ZMod p2) (ZMod p3)
    let B0 := setB (ZMod p1) (ZMod p2) (ZMod p3)
    let C0 := setC (ZMod p1) (ZMod p2) (ZMod p3)
    have hadm0 : AdmissibleG A0 B0 C0 := base_admissible
    have hsol0 : 2 * (p1 - 1) * (p2 - 1) * (p3 - 1) ≤ numSolutionsG A0 B0 C0 := by
      have h := base_numSolutions (G1 := ZMod p1) (G2 := ZMod p2) (G3 := ZMod p3)
      simpa [ZMod.card] using h
    have h5m : 5 * m ≤ 4 * numSolutionsG A0 B0 C0 :=
      (step_arith h7p1 h7p2 h7p3).trans (Nat.mul_le_mul_left 4 hsol0)
    let A' : Finset (ZMod (n * m)) := (A ×ˢ A0).image e_all
    let B' : Finset (ZMod (n * m)) := (B ×ˢ B0).image e_all
    let C' : Finset (ZMod (n * m)) := (C ×ˢ C0).image e_all
    have hadm' : OMA.S_mo_446791.Admissible (n * m) A' B' C' :=
      admissibleG_map e_all (admissibleG_prod hadm hadm0)
    have hsol' : OMA.S_mo_446791.numSolutions n A B C * numSolutionsG A0 B0 C0 ≤
        OMA.S_mo_446791.numSolutions (n * m) A' B' C' :=
      (numSolutionsG_prod_ge A B C A0 B0 C0).trans (numSolutionsG_map_ge e_all _ _ _)
    have hnm : 1 ≤ n * m := Nat.mul_le_mul hn (Nat.mul_pos hp1.pos (Nat.mul_pos hp2.pos hp3.pos))
    refine ⟨n * m, hnm, A', B', C', hadm', ?_⟩
    calc 5 ^ (k + 1) * (n * m)
        = (5 ^ k * n) * (5 * m) := by ring
      _ ≤ (4 ^ k * OMA.S_mo_446791.numSolutions n A B C) * (4 * numSolutionsG A0 B0 C0) :=
          Nat.mul_le_mul hineq h5m
      _ = 4 ^ (k + 1) * (OMA.S_mo_446791.numSolutions n A B C * numSolutionsG A0 B0 C0) := by ring
      _ ≤ 4 ^ (k + 1) * OMA.S_mo_446791.numSolutions (n * m) A' B' C' :=
          Nat.mul_le_mul_left _ hsol'

end MO446791Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446791.main) := by
  rintro ⟨K, hK⟩
  let m : ℕ := Nat.floor (max K 0) + 1
  let k : ℕ := 4 * m
  rcases MO446791Disproof.exists_exponential_growth k with ⟨n, hn, A, B, C, hadm, hineq⟩
  have hupper : (OMA.S_mo_446791.numSolutions n A B C : ℝ) ≤ K * n := hK n hn A B C hadm
  have hcast : ((5 : ℝ) ^ k) * (n : ℝ) ≤ ((4 : ℝ) ^ k) * (OMA.S_mo_446791.numSolutions n A B C : ℝ) := by
    exact_mod_cast hineq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hpow_le : ((5 : ℝ) / 4) ^ k ≤ K := by
    rw [div_pow]
    rw [div_le_iff₀ h4_pos]
    have h1 : (5 : ℝ) ^ k * (n : ℝ) ≤ (K * (4 : ℝ) ^ k) * (n : ℝ) := by
      calc (5 : ℝ) ^ k * (n : ℝ)
          ≤ (4 : ℝ) ^ k * (OMA.S_mo_446791.numSolutions n A B C : ℝ) := hcast
        _ ≤ (4 : ℝ) ^ k * (K * (n : ℝ)) := mul_le_mul_of_nonneg_left hupper (le_of_lt h4_pos)
        _ = (K * (4 : ℝ) ^ k) * (n : ℝ) := by ring
    exact le_of_mul_le_mul_right h1 hn_pos
  have hbern : 1 + (k : ℝ) * (1 / 4 : ℝ) ≤ ((5 : ℝ) / 4) ^ k := by
    have h54 : (5 : ℝ) / 4 = 1 + (1 / 4 : ℝ) := by norm_num
    rw [h54]
    exact one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 4) k
  have hKm : K < (m : ℝ) := by
    have h1 : max K 0 < (Nat.floor (max K 0) : ℝ) + 1 := Nat.lt_floor_add_one (max K 0)
    have h2 : K ≤ max K 0 := le_max_left K 0
    have h3 : (m : ℝ) = (Nat.floor (max K 0) : ℝ) + 1 := by
      dsimp [m]
      push_cast
      rfl
    linarith
  have hkm : (k : ℝ) * (1 / 4 : ℝ) = (m : ℝ) := by
    dsimp [k]
    push_cast
    ring
  linarith
