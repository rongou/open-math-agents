import OMAReductions.R_arxiv_1811_10503_R2_H1_R1

/-!
Proof of `arxiv-1811.10503.R2.H1.R1.H1`: the `n = 5` blocked case of Sun's Conjecture 4.1.

Every element of the blocked 5-element subset `A` shares its cyclic subgroup with at least one
other element of `A`, so `A` decomposes either into one cyclic class of size 5 or into a class
of size 2 and a class of size 3.
- In the `2 + 3` split, the pair is placed in complementary slots `{1, 5}` using
  `OMA.SunPowerPermutation.either_pair_orientation`, and the triple is placed in slots `{2, 3, 4}`:
  for `order > 12`, every pair has at most 1 collision slot (killing at most `3 < 6` permutations);
  the remaining orders `7` and `11` are checked by finite certificate.
- In the single-class case, every non-identity order satisfies `d ∈ {7, 11, 13, 17, 19, 23}` or
  `24 < d`. For `d ∈ {17, 19, 23}` and `24 < d`, every pair has at most 2 collision slots; if any
  pair has at most 1 collision slot, at most `19 * 6 = 114 < 120` permutations are blocked. For
  `24 < d`, a double-collision pair forces `x = y^2` or `y = x^2`, so a triangle yields `d ∣ 7`,
  contradiction. The remaining cases (`d ∈ {7, 11, 13}` and all-double cliques for
  `d ∈ {17, 19, 23}`) are discharged by small sorted finite certificates in Lean's kernel.
-/

-- Step arxiv-1811.10503.R2.H1.R1.H1: hypothesis H1 of reduction arxiv-1811.10503.R2.H1.R1
-- Credit: @yhay81

namespace OMA.SunFive

open Finset Subgroup OMA.SunPowerPermutation

private def fn5 (p0 p1 p2 p3 p4 : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4

private def permList5 : List (Equiv.Perm (Fin 5)) :=
  [ ⟨fn5 2 0 4 1 3, fn5 1 3 0 4 2, by decide, by decide⟩,
    ⟨fn5 4 3 1 0 2, fn5 3 2 4 1 0, by decide, by decide⟩,
    ⟨fn5 2 0 3 1 4, fn5 1 3 0 2 4, by decide, by decide⟩,
    ⟨fn5 3 0 4 1 2, fn5 1 3 4 0 2, by decide, by decide⟩,
    ⟨fn5 1 4 0 2 3, fn5 2 0 3 4 1, by decide, by decide⟩,
    ⟨fn5 1 3 2 0 4, fn5 3 0 2 1 4, by decide, by decide⟩,
    ⟨fn5 1 0 2 4 3, fn5 1 0 2 4 3, by decide, by decide⟩,
    ⟨fn5 0 1 2 4 3, fn5 0 1 2 4 3, by decide, by decide⟩,
    ⟨fn5 0 3 1 2 4, fn5 0 2 3 1 4, by decide, by decide⟩ ]

private def fn3 (p0 p1 p2 : Fin 3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2

private def permList3 : List (Equiv.Perm (Fin 3)) :=
  [ ⟨fn3 2 1 0, fn3 2 1 0, by decide, by decide⟩,
    ⟨fn3 0 1 2, fn3 0 1 2, by decide, by decide⟩,
    ⟨fn3 0 2 1, fn3 0 2 1, by decide, by decide⟩ ]

private theorem order_cases_five {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 6) {x : G} (hx : x ≠ 1) :
    orderOf x = 7 ∨ orderOf x = 11 ∨ orderOf x = 13 ∨ orderOf x = 17 ∨
      orderOf x = 19 ∨ orderOf x = 23 ∨ 24 < orderOf x := by
  let d := orderOf x
  have hpos : 0 < d := (isOfFinOrder_of_finite x).orderOf_pos
  have hne : d ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  have hgt : 6 < d := by
    by_contra! h
    exact hsmall x (mem_Icc.mpr ⟨by omega, h⟩)
  have h2 : d.Coprime 2 := power_order_coprime_of_no_small (n := 5) hsmall x (by decide) (by decide)
  have h3 : d.Coprime 3 := power_order_coprime_of_no_small (n := 5) hsmall x (by decide) (by decide)
  have h5 : d.Coprime 5 := power_order_coprime_of_no_small (n := 5) hsmall x (by decide) (by decide)
  by_cases hl : 24 < d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl)))))
  have hfin : ∀ u : Fin 25, 6 < u.val → u.val.Coprime 2 → u.val.Coprime 3 → u.val.Coprime 5 →
      u.val = 7 ∨ u.val = 11 ∨ u.val = 13 ∨ u.val = 17 ∨ u.val = 19 ∨ u.val = 23 := by
    decide +kernel
  rcases hfin ⟨d, by omega⟩ hgt h2 h3 h5 with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-! ### Part 1: Split case (2 + 3) -/

private theorem partition_five {X : Type*} [DecidableEq X] (c : Fin 5 → X)
    (hcomp : ∀ i, ∃ j, i ≠ j ∧ c i = c j) (hnonconst : ¬ ∀ i, c i = c 0) :
    ∃ σ : Equiv.Perm (Fin 5),
      c (σ 0) = c (σ 1) ∧ c (σ 2) = c (σ 3) ∧ c (σ 3) = c (σ 4) ∧ c (σ 0) ≠ c (σ 2) := by
  let S₀ : Finset (Fin 5) := univ.filter fun i => c i = c 0
  let S₁ : Finset (Fin 5) := univ.filter fun i => c i ≠ c 0
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
  have hunion : S₀ ∪ S₁ = univ := by
    ext i; simp only [S₀, S₁, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  have hsum_card : S₀.card + S₁.card = 5 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hS0_ge2 : 2 ≤ S₀.card := by
    obtain ⟨j, hj0, hcj⟩ := hcomp 0
    have hsub : ({0, j} : Finset (Fin 5)) ⊆ S₀ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hcj.symm⟩
    have h2 : ({0, j} : Finset (Fin 5)).card = 2 := card_pair hj0
    exact h2 ▸ card_le_card hsub
  have hS1_ge2 : 2 ≤ S₁.card := by
    have hex : ∃ i, c i ≠ c 0 := by
      by_contra! h; exact hnonconst h
    obtain ⟨i, hi⟩ := hex
    obtain ⟨j, hij, hcij⟩ := hcomp i
    have hsub : ({i, j} : Finset (Fin 5)) ⊆ S₁ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _, hi⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hcij ▸ hi⟩
    have h2 : ({i, j} : Finset (Fin 5)).card = 2 := card_pair hij
    exact h2 ▸ card_le_card hsub
  have hconst_of_card_le_3 : ∀ T : Finset (Fin 5), T.card ≤ 3 →
      (∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ c i = c j) → ∀ i ∈ T, ∀ j ∈ T, c i = c j := by
    intro T hT hTc i hi j hj
    by_contra hne
    obtain ⟨i', hi', hii', hcii'⟩ := hTc i hi
    obtain ⟨j', hj', hjj', hcjj'⟩ := hTc j hj
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have hij' : i ≠ j' := fun h => hne (h ▸ hcjj'.symm)
    have hi'j : i' ≠ j := fun h => hne (hcii'.trans (h ▸ rfl))
    have hi'j' : i' ≠ j' := fun h => hne (hcii'.trans ((congrArg c h).trans hcjj'.symm))
    have h4 : ({i, i', j, j'} : Finset (Fin 5)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hjj']
      · simp [hi'j, hi'j']
      · simp [hii', hij, hij']
    have hsub : ({i, i', j, j'} : Finset (Fin 5)) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    omega
  have hS1_comp : ∀ i ∈ S₁, ∃ j ∈ S₁, i ≠ j ∧ c i = c j := by
    intro i hi
    obtain ⟨j, hij, hcij⟩ := hcomp i
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hcij ▸ (mem_filter.mp hi).2⟩, hij, hcij⟩
  have hS1_const : ∀ i ∈ S₁, ∀ j ∈ S₁, c i = c j :=
    hconst_of_card_le_3 S₁ (by omega) hS1_comp
  have build_perm : ∀ (A B : Finset (Fin 5)), Disjoint A B → A.card = 2 → B.card = 3 →
      (∀ i ∈ A, ∀ j ∈ A, c i = c j) → (∀ i ∈ B, ∀ j ∈ B, c i = c j) →
      (∀ i ∈ A, ∀ j ∈ B, c i ≠ c j) →
      ∃ σ : Equiv.Perm (Fin 5),
        c (σ 0) = c (σ 1) ∧ c (σ 2) = c (σ 3) ∧ c (σ 3) = c (σ 4) ∧ c (σ 0) ≠ c (σ 2) := by
    intro A B hAB hA hB hcA hcB hcAB
    let eA : Fin 2 ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB : Fin 3 ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let f : Fin 5 → Fin 5 := fun i =>
      if hi : i.val < 2 then (eA ⟨i.val, hi⟩).val else (eB ⟨i.val - 2, by omega⟩).val
    have hf_inj : Function.Injective f := by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi hj hj
      · have hsub : eA ⟨i.val, hi⟩ = eA ⟨j.val, hj⟩ := Subtype.ext hij
        have hfin := eA.injective hsub
        have hv : i.val = j.val := congrArg (Fin.val : Fin 2 → ℕ) hfin
        exact Fin.ext hv
      · exfalso
        exact (Finset.disjoint_left.mp hAB (eA ⟨i.val, hi⟩).property)
          (hij ▸ (eB ⟨j.val - 2, by omega⟩).property)
      · exfalso
        exact (Finset.disjoint_left.mp hAB (eA ⟨j.val, hj⟩).property)
          (hij.symm ▸ (eB ⟨i.val - 2, by omega⟩).property)
      · have hsub : eB ⟨i.val - 2, by omega⟩ = eB ⟨j.val - 2, by omega⟩ := Subtype.ext hij
        have hfin := eB.injective hsub
        have hval := congrArg Fin.val hfin
        dsimp at hval
        exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine ⟨σ, ?_, ?_, ?_, ?_⟩
    · exact hcA _ (eA 0).property _ (eA 1).property
    · exact hcB _ (eB 0).property _ (eB 1).property
    · exact hcB _ (eB 1).property _ (eB 2).property
    · exact hcAB _ (eA 0).property _ (eB 0).property
  have hS0_const : ∀ i ∈ S₀, ∀ j ∈ S₀, c i = c j := fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hS0_S1_ne : ∀ i ∈ S₀, ∀ j ∈ S₁, c i ≠ c j := fun i hi j hj h =>
    (mem_filter.mp hj).2 (h.symm.trans (mem_filter.mp hi).2)
  rcases (show S₀.card = 2 ∨ S₀.card = 3 by omega) with h2 | h3
  · exact build_perm S₀ S₁ hdisj h2 (by omega) hS0_const hS1_const hS0_S1_ne
  · exact build_perm S₁ S₀ hdisj.symm (by omega) h3 hS1_const hS0_const
      (fun i hi j hj => (hS0_S1_ne j hj i hi).symm)

private theorem ratioSlots3_unique :
    ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (p.1.val + 2) * (q.2.val + 2) = (q.1.val + 2) * (p.2.val + 2) → p = q := by
  decide +kernel

private theorem triple_slots234_certificate :
    ∀ d : Fin 12, (d.val = 7 ∨ d.val = 11) →
    ∀ x y : Fin d.val, 1 < x.val → x.val < y.val →
      let r : Fin 3 → ℕ := fun i => if i = 0 then 1 else if i = 1 then x.val else y.val
      ∃ σ ∈ permList3,
        ∀ i j : Fin 3, (r (σ i) * (i.val + 2)) % d.val = (r (σ j) * (j.val + 2)) % d.val → i = j := by
  decide +kernel

private theorem exists_perm_three_slots234 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 6) (a : Fin 3 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i : Fin 3 => a (σ i) ^ (i.val + 2)) := by
  classical
  have hmem (i : Fin 3) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 3) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig : 12 < orderOf (a 0)
  · let slots (p : Fin 3 × Fin 3) : Finset (Fin 3 × Fin 3) :=
      univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 2) = a p.2 ^ (q.2.val + 2)
    have hcard_le_one (p : Fin 3 × Fin 3) : (slots p).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro q₁ hq₁ q₂ hq₂
      have hq₁' := (mem_filter.mp hq₁).2
      have hq₂' := (mem_filter.mp hq₂).2
      have hpow : a p.1 ^ ((q₁.1.val + 2) * (q₂.2.val + 2)) =
          a p.1 ^ ((q₂.1.val + 2) * (q₁.2.val + 2)) := by
        calc
          _ = (a p.1 ^ (q₁.1.val + 2)) ^ (q₂.2.val + 2) := pow_mul ..
          _ = (a p.2 ^ (q₁.2.val + 2)) ^ (q₂.2.val + 2) := congrArg (· ^ _) hq₁'.2
          _ = (a p.2 ^ (q₂.2.val + 2)) ^ (q₁.2.val + 2) := pow_right_comm ..
          _ = (a p.1 ^ (q₂.1.val + 2)) ^ (q₁.2.val + 2) := congrArg (· ^ _) hq₂'.2.symm
          _ = _ := (pow_mul ..).symm
      have hm := pow_eq_pow_iff_modEq.mp hpow
      have hL : 4 ≤ (q₁.1.val + 2) * (q₂.2.val + 2) ∧ (q₁.1.val + 2) * (q₂.2.val + 2) ≤ 16 := by
        have := q₁.1.isLt; have := q₂.2.isLt; constructor <;> nlinarith
      have hR : 4 ≤ (q₂.1.val + 2) * (q₁.2.val + 2) ∧ (q₂.1.val + 2) * (q₁.2.val + 2) ≤ 16 := by
        have := q₂.1.isLt; have := q₁.2.isLt; constructor <;> nlinarith
      have hord : 12 < orderOf (a p.1) := (hord_eq p.1).symm ▸ hbig
      have hratio : (q₁.1.val + 2) * (q₂.2.val + 2) = (q₂.1.val + 2) * (q₁.2.val + 2) := by
        rcases lt_trichotomy ((q₁.1.val + 2) * (q₂.2.val + 2)) ((q₂.1.val + 2) * (q₁.2.val + 2)) with
          hlt | heq | hgt
        · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'
          omega
        · exact heq
        · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'
          omega
      exact ratioSlots3_unique q₁ q₂ hq₁'.1 hq₂'.1 hratio
    let incPairs : Finset (Fin 3 × Fin 3) := univ.filter fun p => p.1 < p.2
    let fixed3 (p q : Fin 3 × Fin 3) : Finset (Equiv.Perm (Fin 3)) :=
      univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
    have hfix3 : ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 → (fixed3 p q).card = 1 := by
      decide +kernel
    let bad : Finset (Equiv.Perm (Fin 3)) :=
      incPairs.biUnion fun p => (slots p).biUnion (fixed3 p)
    have hbad_le : bad.card ≤ 3 := by
      calc
        bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed3 p)).card := card_biUnion_le
        _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed3 p q).card :=
            sum_le_sum fun p _ => card_biUnion_le
        _ = ∑ p ∈ incPairs, (slots p).card := by
            refine sum_congr rfl fun p hp => ?_
            have hp' : p.1 < p.2 := (mem_filter.mp hp).2
            rw [sum_congr rfl fun q hq => hfix3 p q hp'.ne (mem_filter.mp hq).2.1,
              sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ _p ∈ incPairs, 1 := sum_le_sum fun p _ => hcard_le_one p
        _ = 3 := by simp [incPairs]; decide +kernel
    have hall : (univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    have hsome : ∃ σ : Equiv.Perm (Fin 3), σ ∉ bad := by
      by_contra! hf
      have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 3))) ⊆ bad from fun σ _ => hf σ)
      omega
    obtain ⟨σ, hσ⟩ := hsome
    refine ⟨σ.symm, ?_⟩
    intro i j h
    have hgood (u v : Fin 3) (huv : u < v) : a u ^ ((σ u).val + 2) ≠ a v ^ ((σ v).val + 2) := by
      intro hcol
      apply hσ
      refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
      exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
        mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
    rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
    · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
    · exact σ.symm.injective hij
    · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
  · set d := orderOf (a 0)
    have hde : d = 7 ∨ d = 11 := by
      rcases order_cases_five hsmall hbase with h | h | h | h | h | h | h <;> omega
    have hd1 : 1 < d := by omega
    let e : Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r : Fin 3 → Fin d := fun i => e.symm ⟨a i, hmem i⟩
    have hrep (i : Fin 3) : a 0 ^ (r i).val = a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i, hmem i⟩)
    have hbase_r : (r 0).val = 1 := by
      have : r 0 = ⟨1, hd1⟩ := by
        apply e.injective; apply Subtype.ext
        change a 0 ^ (r 0).val = a 0 ^ (1 : ℕ)
        rw [hrep, pow_one]
      exact congrArg Fin.val this
    have hr_inj : Function.Injective (fun i : Fin 3 => (r i).val) := fun i j h => by
      dsimp only at h
      apply ha; rw [← hrep i, ← hrep j, h]
    have hr_pos (i : Fin 3) : 0 < (r i).val := by
      by_contra h0
      have hv : (r i).val = 0 := by omega
      have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
      have h0mem : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1, zpowers_one_eq_bot, mem_bot] at h0mem
      exact hbase h0mem
    have hne1 : (r 1).val ≠ (r 2).val := hr_inj.ne (by decide)
    have hgt1 (i : Fin 3) (hi : i ≠ 0) : 1 < (r i).val := by
      have hne : (r i).val ≠ 1 := by rw [← hbase_r]; exact hr_inj.ne hi
      have := hr_pos i
      omega
    let τ : Equiv.Perm (Fin 3) := if (r 1).val < (r 2).val then Equiv.refl _ else Equiv.swap 1 2
    have hτ0 : τ 0 = 0 := by dsimp [τ]; split_ifs <;> decide
    have hτ_lt : (r (τ 1)).val < (r (τ 2)).val := by
      dsimp [τ]; split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hτ_gt1 : 1 < (r (τ 1)).val := hgt1 (τ 1) (by
      intro h; exact (by decide : (1 : Fin 3) ≠ 0) (τ.injective (h.trans hτ0.symm)))
    obtain ⟨σ, _, hσ⟩ := triple_slots234_certificate ⟨d, by omega⟩ hde (r (τ 1)) (r (τ 2))
      hτ_gt1 hτ_lt
    refine ⟨σ.trans τ, ?_⟩
    intro i j h
    apply hσ i j
    have hin (k : Fin 3) :
        (if k = 0 then 1 else if k = 1 then (r (τ 1)).val else (r (τ 2)).val) = (r (τ k)).val := by
      fin_cases k
      · simp [hτ0, hbase_r]
      · simp
      · simp
    change (if σ i = 0 then 1 else if σ i = 1 then (r (τ 1)).val else (r (τ 2)).val) *
        (i.val + 2) % d =
      (if σ j = 0 then 1 else if σ j = 1 then (r (τ 1)).val else (r (τ 2)).val) *
        (j.val + 2) % d
    rw [hin (σ i), hin (σ j)]
    change a (τ (σ i)) ^ (i.val + 2) = a (τ (σ j)) ^ (j.val + 2) at h
    rw [← hrep (τ (σ i)), ← hrep (τ (σ j)), ← pow_mul, ← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h

/-! ### Part 2: Single-class case of size 5 -/

private def ratioSlots5 (p : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
  univ.filter fun q => q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)

private theorem ratioSlots5_card_le :
    ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 → (ratioSlots5 p).card ≤ 2 := by
  decide +kernel

private theorem ratioSlots5_double :
    ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 → 2 ≤ (ratioSlots5 p).card →
      ((0, 1) : Fin 5 × Fin 5) ∈ ratioSlots5 p ∨ ((1, 0) : Fin 5 × Fin 5) ∈ ratioSlots5 p := by
  decide +kernel

private theorem fixedSlots5_card :
    let fixedSlots := fun (p q : Fin 5 × Fin 5) =>
      (univ : Finset (Equiv.Perm (Fin 5))).filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
    ∀ p q : Fin 5 × Fin 5, p.1 ≠ p.2 → q.1 ≠ q.2 → (fixedSlots p q).card = 6 := by
  dsimp only
  decide +kernel

private theorem exists_perm_five_of_low_pair {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    (a : Fin 5 → G)
    (hupper : ∀ p : Fin 5 × Fin 5, p.1 < p.2 →
      ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)).card ≤ 2)
    (hlow : ∃ p : Fin 5 × Fin 5, p.1 < p.2 ∧
      ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)).card ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 5), Function.Injective (fun i : Fin 5 => a (σ i) ^ (i.val + 1)) := by
  classical
  let slots (p : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)
  let fixedSlots (p q : Fin 5 × Fin 5) : Finset (Equiv.Perm (Fin 5)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  let incPairs : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2
  obtain ⟨p₀, hp₀_lt, hp₀_le⟩ := hlow
  have hp₀ : p₀ ∈ incPairs := mem_filter.mpr ⟨mem_univ _, hp₀_lt⟩
  have hcount : ∑ p ∈ incPairs, (slots p).card ≤ 19 := by
    have hrest : ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ (incPairs.erase p₀).card * 2 := by
      simpa using (sum_le_sum fun p hp =>
        hupper p (mem_filter.mp (mem_of_mem_erase hp)).2 :
          ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ ∑ _p ∈ incPairs.erase p₀, 2)
    have hc : (incPairs.erase p₀).card = 9 := by
      rw [card_erase_of_mem hp₀, show incPairs.card = 10 by decide +kernel]
    rw [hc] at hrest
    rw [← sum_erase_add _ _ hp₀]
    have hp₀_slots : (slots p₀).card ≤ 1 := hp₀_le
    omega
  let bad : Finset (Equiv.Perm (Fin 5)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixedSlots p)
  have hbad : bad.card ≤ 114 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixedSlots p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixedSlots p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, 6 * (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => fixedSlots5_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_comm]
      _ = 6 * ∑ p ∈ incPairs, (slots p).card := (mul_sum ..).symm
      _ ≤ 114 := by omega
  have hall : (univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 5), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 5))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 5) (huv : u < v) : a u ^ ((σ u).val + 1) ≠ a v ^ ((σ v).val + 1) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

private theorem iterate_triangle5 {X : Type*} (f : X → X) (hf : Function.Injective f)
    {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : f x = y ∨ f y = x) (b : f y = z ∨ f z = y) (c : f x = z ∨ f z = x) :
    f (f (f x)) = x := by
  rcases a with a | a
  · rcases b with b | b
    · rcases c with c | c
      · exact (hyz (a.symm.trans c)).elim
      · rw [a, b, c]
    · exact (hxz (hf (a.trans b.symm))).elim
  · rcases b with b | b
    · exact (hxz (a.symm.trans b)).elim
    · rcases c with c | c
      · rw [c, b, a]
      · exact (hxy (c.symm.trans b)).elim

private theorem exists_perm_five_large {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 6) (a : Fin 5 → G) (ha : Function.Injective a)
    (hlarge : ∀ i, 24 < orderOf (a i)) :
    ∃ σ : Equiv.Perm (Fin 5), Function.Injective (fun i : Fin 5 => a (σ i) ^ (i.val + 1)) := by
  classical
  let slots (p : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)
  have hbound (p : Fin 5 × Fin 5) :
      (slots p).card ≤ 2 ∧ (2 ≤ (slots p).card → a p.1 = a p.2 ^ 2 ∨ a p.2 = a p.1 ^ 2) := by
    let ratioSlots (q₀ : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
      univ.filter fun q =>
        q.1 ≠ q.2 ∧ (q₀.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (q₀.2.val + 1)
    by_cases hne : (slots p).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      have hq₀' := (mem_filter.mp hq₀).2
      have hsub : slots p ⊆ ratioSlots q₀ := by
        intro q hq
        have hq' := (mem_filter.mp hq).2
        refine mem_filter.mpr ⟨mem_univ _, hq'.1, ?_⟩
        have hpow : a p.1 ^ ((q₀.1.val + 1) * (q.2.val + 1)) =
            a p.1 ^ ((q.1.val + 1) * (q₀.2.val + 1)) := by
          calc
            _ = (a p.1 ^ (q₀.1.val + 1)) ^ (q.2.val + 1) := pow_mul ..
            _ = (a p.2 ^ (q₀.2.val + 1)) ^ (q.2.val + 1) := congrArg (· ^ _) hq₀'.2
            _ = (a p.2 ^ (q.2.val + 1)) ^ (q₀.2.val + 1) := pow_right_comm ..
            _ = (a p.1 ^ (q.1.val + 1)) ^ (q₀.2.val + 1) := congrArg (· ^ _) hq'.2.symm
            _ = _ := (pow_mul ..).symm
        have hm := pow_eq_pow_iff_modEq.mp hpow
        have hL : 1 ≤ (q₀.1.val + 1) * (q.2.val + 1) ∧ (q₀.1.val + 1) * (q.2.val + 1) ≤ 25 := by
          have := q₀.1.isLt; have := q.2.isLt; constructor <;> nlinarith
        have hR : 1 ≤ (q.1.val + 1) * (q₀.2.val + 1) ∧ (q.1.val + 1) * (q₀.2.val + 1) ≤ 25 := by
          have := q.1.isLt; have := q₀.2.isLt; constructor <;> nlinarith
        have hord := hlarge p.1
        rcases lt_trichotomy ((q₀.1.val + 1) * (q.2.val + 1)) ((q.1.val + 1) * (q₀.2.val + 1)) with
          hlt | heq | hgt
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
        · exact heq
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
      have hrat := ratioSlots5_card_le q₀ hq₀'.1
      refine ⟨(card_le_card hsub).trans hrat, ?_⟩
      intro h2
      have heq := eq_of_subset_of_card_le hsub (hrat.trans h2)
      rcases ratioSlots5_double q₀ hq₀'.1 (h2.trans (card_le_card hsub)) with h | h
      · change ((0, 1) : Fin 5 × Fin 5) ∈ ratioSlots q₀ at h
        rw [← heq] at h
        exact Or.inl (by simpa using (mem_filter.mp h).2.2)
      · change ((1, 0) : Fin 5 × Fin 5) ∈ ratioSlots q₀ at h
        rw [← heq] at h
        exact Or.inr (by simpa using (mem_filter.mp h).2.2.symm)
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  apply exists_perm_five_of_low_pair a (fun p _ => (hbound p).1)
  by_contra! hall2
  have hsq (i j : Fin 5) (hij : i < j) : a i ^ 2 = a j ∨ a j ^ 2 = a i := by
    rcases (hbound (i, j)).2 (hall2 (i, j) hij) with h₁ | h₂
    · exact Or.inr h₁.symm
    · exact Or.inl h₂.symm
  have hsq_inj : Function.Injective (fun x : G => x ^ 2) := by
    intro x y h
    dsimp only at h
    have hdvd : orderOf (x / y) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [div_pow, h, div_self'])
    have hcop := power_order_coprime_of_no_small (n := 5) hsmall (x / y) (i := 2) (by decide) (by decide)
    exact div_eq_one.mp (orderOf_eq_one_iff.mp ((Nat.gcd_eq_left hdvd).symm.trans hcop.gcd_eq_one))
  have ht := iterate_triangle5 (fun x : G => x ^ 2) hsq_inj
    (ha.ne (by decide)) (ha.ne (show (0 : Fin 5) ≠ 2 by decide))
    (ha.ne (show (1 : Fin 5) ≠ 2 by decide)) (hsq 0 1 (by decide))
    (hsq 1 2 (by decide)) (hsq 0 2 (by decide))
  have hp : a 0 ^ (1 : ℕ) = a 0 ^ 8 := by simpa only [pow_one, ← pow_mul] using ht.symm
  have hdiv : orderOf (a 0) ∣ 7 := (pow_eq_pow_iff_modEq.mp hp).dvd'
  exact (not_le_of_gt (hlarge 0)) ((Nat.le_of_dvd (by decide) hdiv).trans (by decide))

private def sorted5 (x y z w : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => y
  | ⟨3, _⟩ => z
  | ⟨4, _⟩ => w

set_option maxHeartbeats 1600000 in
private theorem five_small_certificate :
    ∀ d : Fin 14, (d.val = 7 ∨ d.val = 11 ∨ d.val = 13) →
    ∀ x y z w : Fin d.val, 1 < x.val → x.val < y.val → y.val < z.val → z.val < w.val →
      ∃ σ ∈ permList5,
        ∀ i j : Fin 5,
          (sorted5 x.val y.val z.val w.val (σ i) * (i.val + 1)) % d.val =
          (sorted5 x.val y.val z.val w.val (σ j) * (j.val + 1)) % d.val → i = j := by
  decide +kernel

private def colCountMod (d u v : ℕ) : ℕ :=
  ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
    q.1 ≠ q.2 ∧ (u * (q.1.val + 1)) % d = (v * (q.2.val + 1)) % d).card

set_option maxHeartbeats 800000 in
private theorem mid_order_colCount_le_two :
    ∀ d : Fin 24, (d.val = 17 ∨ d.val = 19 ∨ d.val = 23) →
    ∀ u v : Fin d.val, 0 < u.val → 0 < v.val → u ≠ v → colCountMod d.val u.val v.val ≤ 2 := by
  decide +kernel

private def doubles17 : List ℕ := [2, 4, 5, 7, 9, 11, 13, 14]
private def doubles19 : List ℕ := [2, 4, 5, 8, 10, 12]
private def doubles23 : List ℕ := [2, 5, 12, 14]

private theorem mid_doubles_mem :
    ∀ d : Fin 24, (d.val = 17 ∨ d.val = 19 ∨ d.val = 23) →
    ∀ u : Fin d.val, 1 < u.val → 2 ≤ colCountMod d.val 1 u.val →
      u.val ∈ (if d.val = 17 then doubles17 else if d.val = 19 then doubles19 else doubles23) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem mid_clique_certificate :
    ∀ d : ℕ, d ∈ ([17, 19, 23] : List ℕ) →
    let L := if d = 17 then doubles17 else if d = 19 then doubles19 else doubles23
    ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ∀ w ∈ L,
      x < y → y < z → z < w →
      (∀ i j : Fin 5, i < j →
        2 ≤ colCountMod d (sorted5 x y z w i) (sorted5 x y z w j)) →
      ∃ σ ∈ permList5,
        ∀ i j : Fin 5,
          (sorted5 x y z w (σ i) * (i.val + 1)) % d =
          (sorted5 x y z w (σ j) * (j.val + 1)) % d → i = j := by
  decide +kernel

private theorem sort_four_residues {d : ℕ} (r : Fin 5 → ℕ)
    (hr0 : r 0 = 1) (hr_gt1 : ∀ i : Fin 5, i ≠ 0 → 1 < r i) (hr_lt : ∀ i : Fin 5, r i < d)
    (hr_inj : Function.Injective r) :
    ∃ (τ : Equiv.Perm (Fin 5)) (x y z w : ℕ),
      1 < x ∧ x < y ∧ y < z ∧ z < w ∧ w < d ∧
      ∀ i : Fin 5, r (τ i) = sorted5 x y z w i := by
  classical
  let S : Finset ℕ := (univ.erase (0 : Fin 5)).image r
  have hScard : S.card = 4 := by
    rw [card_image_of_injective _ hr_inj, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  let emb : Fin 4 ↪o ℕ := S.orderEmbOfFin hScard
  have hemb_mem (k : Fin 4) : emb k ∈ S := Finset.orderEmbOfFin_mem S hScard k
  have hex_pre (k : Fin 4) : ∃ i : Fin 5, i ≠ 0 ∧ r i = emb k := by
    obtain ⟨i, hi, hri⟩ := mem_image.mp (hemb_mem k)
    exact ⟨i, (mem_erase.mp hi).1, hri⟩
  let f : Fin 5 → Fin 5 := fun j =>
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => Classical.choose (hex_pre 0)
    | ⟨2, _⟩ => Classical.choose (hex_pre 1)
    | ⟨3, _⟩ => Classical.choose (hex_pre 2)
    | ⟨4, _⟩ => Classical.choose (hex_pre 3)
  have hf_r : ∀ j : Fin 5, r (f j) = sorted5 (emb 0) (emb 1) (emb 2) (emb 3) j := by
    intro j
    fin_cases j
    · exact hr0
    · exact (Classical.choose_spec (hex_pre 0)).2
    · exact (Classical.choose_spec (hex_pre 1)).2
    · exact (Classical.choose_spec (hex_pre 2)).2
    · exact (Classical.choose_spec (hex_pre 3)).2
  have h1x : 1 < emb 0 := by
    have hsp := Classical.choose_spec (hex_pre 0)
    rw [← hsp.2]; exact hr_gt1 _ hsp.1
  have hxy : emb 0 < emb 1 := emb.strictMono (by decide)
  have hyz : emb 1 < emb 2 := emb.strictMono (by decide)
  have hzw : emb 2 < emb 3 := emb.strictMono (by decide)
  have hwd : emb 3 < d := by
    have hsp := Classical.choose_spec (hex_pre 3)
    rw [← hsp.2]; exact hr_lt _
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hrij := congrArg r hij
    rw [hf_r i, hf_r j] at hrij
    fin_cases i <;> fin_cases j <;> simp [sorted5] at hrij ⊢ <;> omega
  let τ : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  exact ⟨τ, emb 0, emb 1, emb 2, emb 3, h1x, hxy, hyz, hzw, hwd, hf_r⟩

private theorem exists_perm_five_single_class {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 6) (a : Fin 5 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 5), Function.Injective (fun i : Fin 5 => a (σ i) ^ (i.val + 1)) := by
  classical
  have hmem (i : Fin 5) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 5) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  set d := orderOf (a 0)
  by_cases hbig : 24 < d
  · exact exists_perm_five_large hsmall a ha fun i => (hord_eq i).symm ▸ hbig
  have hd_cases : (d = 7 ∨ d = 11 ∨ d = 13) ∨ (d = 17 ∨ d = 19 ∨ d = 23) := by
    rcases order_cases_five hsmall hbase with h | h | h | h | h | h | h <;> omega
  have hd1 : 1 < d := by rcases hd_cases with (h | h | h) | (h | h | h) <;> omega
  let e : Fin d ≃ zpowers (a 0) :=
    (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
  let r : Fin 5 → Fin d := fun i => e.symm ⟨a i, hmem i⟩
  have hrep (i : Fin 5) : a 0 ^ (r i).val = a i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨a i, hmem i⟩)
  have hr0 : (r 0).val = 1 := by
    have : r 0 = ⟨1, hd1⟩ := by
      apply e.injective; apply Subtype.ext
      change a 0 ^ (r 0).val = a 0 ^ (1 : ℕ)
      rw [hrep, pow_one]
    exact congrArg Fin.val this
  have hr_inj : Function.Injective (fun i : Fin 5 => (r i).val) := fun i j h => by
    dsimp only at h
    apply ha; rw [← hrep i, ← hrep j, h]
  have hr_pos (i : Fin 5) : 0 < (r i).val := by
    by_contra h0
    have hv : (r i).val = 0 := by omega
    have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
    have h0mem : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
    rw [ha1, zpowers_one_eq_bot, mem_bot] at h0mem
    exact hbase h0mem
  have hr_gt1 (i : Fin 5) (hi : i ≠ 0) : 1 < (r i).val := by
    have hne : (r i).val ≠ 1 := by rw [← hr0]; exact hr_inj.ne hi
    have := hr_pos i
    omega
  obtain ⟨τ, x, y, z, w, h1x, hxy, hyz, hzw, hwd, hτr⟩ :=
    sort_four_residues (fun i => (r i).val) hr0 hr_gt1 (fun i => (r i).isLt) hr_inj
  have lift_cert : (∃ σ ∈ permList5,
      ∀ i j : Fin 5,
        (sorted5 x y z w (σ i) * (i.val + 1)) % d =
        (sorted5 x y z w (σ j) * (j.val + 1)) % d → i = j) →
      ∃ σ : Equiv.Perm (Fin 5), Function.Injective (fun i : Fin 5 => a (σ i) ^ (i.val + 1)) := by
    rintro ⟨σ, _, hσ⟩
    refine ⟨σ.trans τ, ?_⟩
    intro i j h
    apply hσ i j
    rw [← hτr (σ i), ← hτr (σ j)]
    change a (τ (σ i)) ^ (i.val + 1) = a (τ (σ j)) ^ (j.val + 1) at h
    rw [← hrep (τ (σ i)), ← hrep (τ (σ j)), ← pow_mul, ← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h
  rcases hd_cases with hsmall_d | hmid_d
  · apply lift_cert
    have hd_lt : d < 14 := by rcases hsmall_d with h | h | h <;> omega
    have hxd : x < d := by omega
    have hyd : y < d := by omega
    have hzd : z < d := by omega
    exact five_small_certificate ⟨d, hd_lt⟩ hsmall_d
      ⟨x, hxd⟩ ⟨y, hyd⟩ ⟨z, hzd⟩ ⟨w, hwd⟩ h1x hxy hyz hzw
  · have hd_lt24 : d < 24 := by rcases hmid_d with h | h | h <;> omega
    let a' : Fin 5 → G := a ∘ τ
    have ha'_col (p : Fin 5 × Fin 5) :
        ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1 ≠ q.2 ∧ a' p.1 ^ (q.1.val + 1) = a' p.2 ^ (q.2.val + 1)).card =
        colCountMod d (sorted5 x y z w p.1) (sorted5 x y z w p.2) := by
      dsimp [colCountMod]
      congr 1
      ext q
      simp only [mem_filter, mem_univ, true_and, a', Function.comp_apply]
      apply and_congr_right
      intro _
      rw [← hrep (τ p.1), ← hrep (τ p.2), ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq,
        hτr p.1, hτr p.2]
      rfl
    have hupper (p : Fin 5 × Fin 5) (hp : p.1 < p.2) :
        ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1 ≠ q.2 ∧ a' p.1 ^ (q.1.val + 1) = a' p.2 ^ (q.2.val + 1)).card ≤ 2 := by
      rw [ha'_col p]
      have hu_lt : sorted5 x y z w p.1 < d := by rw [← hτr p.1]; exact (r (τ p.1)).isLt
      have hv_lt : sorted5 x y z w p.2 < d := by rw [← hτr p.2]; exact (r (τ p.2)).isLt
      have hu_pos : 0 < sorted5 x y z w p.1 := by rw [← hτr p.1]; exact hr_pos (τ p.1)
      have hv_pos : 0 < sorted5 x y z w p.2 := by rw [← hτr p.2]; exact hr_pos (τ p.2)
      have huv : (⟨sorted5 x y z w p.1, hu_lt⟩ : Fin d) ≠ ⟨sorted5 x y z w p.2, hv_lt⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        rw [← hτr p.1, ← hτr p.2] at hv
        exact hp.ne (τ.injective (hr_inj hv))
      exact mid_order_colCount_le_two ⟨d, hd_lt24⟩ hmid_d
        ⟨sorted5 x y z w p.1, hu_lt⟩ ⟨sorted5 x y z w p.2, hv_lt⟩ hu_pos hv_pos huv
    by_cases hlow : ∃ p : Fin 5 × Fin 5, p.1 < p.2 ∧
        ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1 ≠ q.2 ∧ a' p.1 ^ (q.1.val + 1) = a' p.2 ^ (q.2.val + 1)).card ≤ 1
    · obtain ⟨σ, hσ⟩ := exists_perm_five_of_low_pair a' hupper hlow
      exact ⟨σ.trans τ, hσ⟩
    · push Not at hlow
      have hall2 : ∀ i j : Fin 5, i < j →
          2 ≤ colCountMod d (sorted5 x y z w i) (sorted5 x y z w j) := fun i j hij => by
        have hgt1 := hlow (i, j) hij
        have heq := ha'_col (i, j)
        dsimp only at heq hgt1
        omega
      let D : List ℕ := if d = 17 then doubles17 else if d = 19 then doubles19 else doubles23
      have hxd : x < d := by omega
      have hyd : y < d := by omega
      have hzd : z < d := by omega
      have hx_mem : x ∈ D :=
        mid_doubles_mem ⟨d, hd_lt24⟩ hmid_d ⟨x, hxd⟩ (by dsimp; omega) (hall2 0 1 (by decide))
      have hy_mem : y ∈ D :=
        mid_doubles_mem ⟨d, hd_lt24⟩ hmid_d ⟨y, hyd⟩ (by dsimp; omega) (hall2 0 2 (by decide))
      have hz_mem : z ∈ D :=
        mid_doubles_mem ⟨d, hd_lt24⟩ hmid_d ⟨z, hzd⟩ (by dsimp; omega) (hall2 0 3 (by decide))
      have hw_mem : w ∈ D :=
        mid_doubles_mem ⟨d, hd_lt24⟩ hmid_d ⟨w, hwd⟩ (by dsimp; omega) (hall2 0 4 (by decide))
      have hd_mem : d ∈ ([17, 19, 23] : List ℕ) := by
        rcases hmid_d with h | h | h <;> simp [h]
      exact lift_cert (mid_clique_certificate d hd_mem x hx_mem y hy_mem z hz_mem w hw_mem
        hxy hyz hzw hall2)

/-! ### Main theorem -/

private theorem main_H1 : OMA.R_arxiv_1811_10503_R2_H1_R1.H1 := by
  intro G _ _ hsmall A hA hblocked
  classical
  let e : A ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa using hA)
  let a : Fin 5 → G := fun i => (e.symm i).val
  have ha : Function.Injective a := fun _ _ h => e.symm.injective (Subtype.ext h)
  have harange : Set.range a = (A : Set G) := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).property
    · intro hg; exact ⟨e ⟨g, hg⟩, by simp [a]⟩
  have hcompanion (i : Fin 5) : ∃ j, i ≠ j ∧ zpowers (a i) = zpowers (a j) := by
    obtain ⟨g, hg, hgi, k, hk, hk5, he⟩ := hblocked (a i) (e.symm i).property
    have hg' : g ∈ Set.range a := harange.symm ▸ hg
    obtain ⟨j, hj⟩ := hg'
    refine ⟨j, ?_, ?_⟩
    · rintro rfl; exact hgi hj.symm
    · apply zpowers_eq_of_small_power_collision (n := 5) hsmall
        (i := 5) (j := k) (by decide) (by decide) (by omega) (by omega)
      rwa [hj]
  by_cases hclass : ∀ i, zpowers (a i) = zpowers (a 0)
  · obtain ⟨σ, hσ⟩ := exists_perm_five_single_class hsmall a ha hclass
    refine ⟨a ∘ σ, ha.comp σ.injective, ?_, hσ⟩
    rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, harange]
  · obtain ⟨σ, hpair, htr1, htr2, hsep⟩ :=
      partition_five (fun i => zpowers (a i)) hcompanion hclass
    let x : G := a (σ 0)
    let y : G := a (σ 1)
    have hxy : x ≠ y := (ha.comp σ.injective).ne (by decide)
    have hor := either_pair_orientation (n := 5) hsmall hxy
      (show (1 : ℕ) < 5 by decide) (show 1 + 5 ≤ 5 + 1 by decide)
    let p0 : G := if x ^ 1 = y ^ 5 then y else x
    let p4 : G := if x ^ 1 = y ^ 5 then x else y
    have hpair_pow : p0 ^ 1 ≠ p4 ^ 5 := by
      simp only [p0, p4]; split_ifs with h
      · exact hor.resolve_left (not_not.mpr h)
      · exact h
    have hpair_ne : p0 ≠ p4 := by
      simp only [p0, p4]; split_ifs with h
      · exact hxy.symm
      · exact hxy
    have hpair_zp0 : zpowers p0 = zpowers (a (σ 0)) := by
      simp only [p0]; split_ifs with h
      · exact hpair.symm
      · rfl
    have hpair_zp4 : zpowers p4 = zpowers (a (σ 0)) := by
      simp only [p4]; split_ifs with h
      · rfl
      · exact hpair.symm
    let tr : Fin 3 → G := fun k => a (σ ⟨k.val + 2, by omega⟩)
    have htr_inj : Function.Injective tr := fun i j hij => by
      have := (ha.comp σ.injective) hij
      have hv := congrArg Fin.val this
      dsimp at hv
      exact Fin.ext (by omega)
    have htr_class (k : Fin 3) : zpowers (tr k) = zpowers (tr 0) := by
      fin_cases k
      · rfl
      · exact htr1.symm
      · exact htr2.symm.trans htr1.symm
    obtain ⟨ρ, hρ⟩ := exists_perm_three_slots234 hsmall tr htr_inj htr_class
    let b : Fin 5 → G := fun i =>
      match i with
      | ⟨0, _⟩ => p0
      | ⟨1, _⟩ => tr (ρ 0)
      | ⟨2, _⟩ => tr (ρ 1)
      | ⟨3, _⟩ => tr (ρ 2)
      | ⟨4, _⟩ => p4
    have hb_zp : ∀ i : Fin 5,
        zpowers (b i) = if i = 0 ∨ i = 4 then zpowers (a (σ 0)) else zpowers (a (σ 2)) := by
      intro i
      fin_cases i
      · simp [b, hpair_zp0]
      · simp [b, htr_class (ρ 0), tr]
      · simp [b, htr_class (ρ 1), tr]
      · simp [b, htr_class (ρ 2), tr]
      · simp [b, hpair_zp4]
    have hb_inj : Function.Injective b := by
      intro i j hij
      have hzp := congrArg zpowers hij
      rw [hb_zp i, hb_zp j] at hzp
      fin_cases i <;> fin_cases j <;> simp at hzp ⊢
      all_goals try exact absurd hzp hsep
      all_goals try exact absurd hzp.symm hsep
      all_goals first
        | exact absurd hij hpair_ne
        | exact absurd hij.symm hpair_ne
        | exact absurd (ρ.injective (htr_inj hij)) (by decide)
    have hb_range : Set.range b = (A : Set G) := by
      have hrange_eq : Set.range (a ∘ σ) = (A : Set G) := by
        rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, harange]
      rw [← hrange_eq]
      ext g
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · simp only [p0, p4, b]; split_ifs
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
        · exact ⟨⟨(ρ 0).val + 2, by omega⟩, rfl⟩
        · exact ⟨⟨(ρ 1).val + 2, by omega⟩, rfl⟩
        · exact ⟨⟨(ρ 2).val + 2, by omega⟩, rfl⟩
        · simp only [p0, p4, b]; split_ifs
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · simp only [p0, p4, b]; split_ifs
          · exact ⟨4, rfl⟩
          · exact ⟨0, rfl⟩
        · simp only [p0, p4, b]; split_ifs
          · exact ⟨0, rfl⟩
          · exact ⟨4, rfl⟩
        · obtain ⟨k, hk⟩ := ρ.surjective 0
          fin_cases k
          · exact ⟨1, congrArg tr hk⟩
          · exact ⟨2, congrArg tr hk⟩
          · exact ⟨3, congrArg tr hk⟩
        · obtain ⟨k, hk⟩ := ρ.surjective 1
          fin_cases k
          · exact ⟨1, congrArg tr hk⟩
          · exact ⟨2, congrArg tr hk⟩
          · exact ⟨3, congrArg tr hk⟩
        · obtain ⟨k, hk⟩ := ρ.surjective 2
          fin_cases k
          · exact ⟨1, congrArg tr hk⟩
          · exact ⟨2, congrArg tr hk⟩
          · exact ⟨3, congrArg tr hk⟩
    have hb_pow_inj : Function.Injective (fun i : Fin 5 => b i ^ (i.val + 1)) := by
      intro i j hij
      have hzp_of (k : Fin 5) : zpowers (b k ^ (k.val + 1)) = zpowers (b k) :=
        zpowers_pow_eq_of_coprime _ _
          (power_order_coprime_of_no_small (n := 5) hsmall _ (by omega) (by omega))
      have hzp_i := hzp_of i
      have hzp_j := hzp_of j
      have hzp : zpowers (b i) = zpowers (b j) := hzp_i.symm.trans ((congrArg zpowers hij).trans hzp_j)
      rw [hb_zp i, hb_zp j] at hzp
      fin_cases i <;> fin_cases j <;> simp at hzp ⊢
      all_goals try exact absurd hzp hsep
      all_goals try exact absurd hzp.symm hsep
      · exact absurd hij hpair_pow
      · exact absurd (hρ (show tr (ρ 0) ^ 2 = tr (ρ 1) ^ 3 from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 0) ^ 2 = tr (ρ 2) ^ 4 from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 1) ^ 3 = tr (ρ 0) ^ 2 from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 1) ^ 3 = tr (ρ 2) ^ 4 from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 2) ^ 4 = tr (ρ 0) ^ 2 from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 2) ^ 4 = tr (ρ 1) ^ 3 from hij)) (by decide)
      · exact absurd hij.symm hpair_pow
    exact ⟨b, hb_inj, hb_range, hb_pow_inj⟩

end OMA.SunFive

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H1_R1.H1 :=
  OMA.SunFive.main_H1
