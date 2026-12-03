import OMAStatements.S_arxiv_2305_11749

-- Credit: @dynamicwebpaige
-- Complete lower bound (1 / 4 <= UniformTuran F via Paley / quadratic character
-- 2-coloring) and lossless reduction of the upper bound via reduced 3-graphs.

namespace OMA.R_arxiv_2305_11749_R1

open OMA.S_arxiv_2305_11749

/-!
### Section 1: Elementary quadratic character orthogonality over `ZMod p`
-/

lemma quadraticChar_cast_real_sq {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    ((quadraticChar (ZMod p) a : ℤ) : ℝ) ^ 2 = 1 := by
  have h := quadraticChar_sq_one (F := ZMod p) ha
  exact_mod_cast h

lemma quadraticChar_cast_real_dichotomy {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    ((quadraticChar (ZMod p) a : ℤ) : ℝ) = 1 ∨
    ((quadraticChar (ZMod p) a : ℤ) : ℝ) = -1 := by
  rcases quadraticChar_dichotomy (F := ZMod p) ha with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

lemma quadraticChar_sum_translate_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) :
    ∑ x : ZMod p, ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) *
      ((quadraticChar (ZMod p) (b - x) : ℤ) : ℝ) =
    if a = b then (p : ℝ) - 1 else -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  split_ifs with hab
  · subst hab
    have hterm : ∀ x : ZMod p,
        ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) *
        ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) =
        if x = a then 0 else 1 := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        simp
      · have hne : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxa)
        rw [if_neg hxa, ← sq, quadraticChar_cast_real_sq hne]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun x : ZMod p => x ≠ a)).card = p - 1 := by
      rw [show Finset.univ.filter (fun x : ZMod p => x ≠ a) = Finset.univ.erase a by
        ext x; simp [and_comm]]
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card]
    rw [hcard, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  · have hne_ab : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hsplit :
        ∑ x : ZMod p, ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) *
          ((quadraticChar (ZMod p) (b - x) : ℤ) : ℝ) =
        ∑ x ∈ Finset.univ.erase a,
          ((quadraticChar (ZMod p) (1 + (b - a) * (a - x)⁻¹) : ℤ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [sub_self, quadraticChar_zero, Int.cast_zero, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro x hx
      have hxa : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hx))
      have hsq : ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) *
          ((quadraticChar (ZMod p) (a - x)⁻¹ : ℤ) : ℝ) = 1 := by
        have h1 : quadraticChar (ZMod p) ((a - x) * (a - x)⁻¹) = 1 := by
          rw [mul_inv_cancel₀ hxa, map_one]
        rw [map_mul] at h1
        exact_mod_cast h1
      have hinv : ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) =
          ((quadraticChar (ZMod p) (a - x)⁻¹ : ℤ) : ℝ) := by
        have h2 := quadraticChar_cast_real_sq hxa
        rcases quadraticChar_cast_real_dichotomy hxa with h | h <;> nlinarith
      rw [hinv]
      have hmul : quadraticChar (ZMod p) ((a - x)⁻¹ * (b - x)) =
          quadraticChar (ZMod p) (a - x)⁻¹ * quadraticChar (ZMod p) (b - x) := map_mul _ _ _
      have halg : (a - x)⁻¹ * (b - x) = 1 + (b - a) * (a - x)⁻¹ := by
        field_simp [hxa]
        ring
      rw [← halg, ← Int.cast_mul, ← hmul]
    rw [hsplit]
    let f : ZMod p → ZMod p := fun x => 1 + (b - a) * (a - x)⁻¹
    have hbij : Finset.sum (Finset.univ.erase a) (fun x => ((quadraticChar (ZMod p) (f x) : ℤ) : ℝ)) =
        Finset.sum (Finset.univ.erase (1 : ZMod p))
          (fun u => ((quadraticChar (ZMod p) u : ℤ) : ℝ)) := by
      apply Finset.sum_bij (fun x _ => f x)
      · intro x hx
        have hxa : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hx))
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, f]
        intro h1
        have h0 : (b - a) * (a - x)⁻¹ = 0 := by
          have := sub_eq_zero.mpr h1
          simpa using this
        exact mul_ne_zero hne_ab (inv_ne_zero hxa) h0
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : (a - x₁)⁻¹ = (a - x₂)⁻¹ := by
          have hsub : (b - a) * (a - x₁)⁻¹ = (b - a) * (a - x₂)⁻¹ := by
            have := congrArg (fun z => z - 1) heq
            simpa [f] using this
          exact mul_left_cancel₀ hne_ab hsub
        have h2 : a - x₁ = a - x₂ := inv_injective h1
        exact sub_right_inj.mp h2
      · intro u hu
        have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu)
        refine ⟨a - (b - a) * (u - 1)⁻¹, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro hEq
          have h0 : (b - a) * (u - 1)⁻¹ = 0 := by
            have := sub_eq_zero.mpr hEq.symm
            simpa using this
          exact mul_ne_zero hne_ab (inv_ne_zero hu1) h0
        · simp only [f, sub_sub_cancel]
          field_simp [hne_ab, hu1]
          ring
      · intro _ _; rfl
    rw [hbij]
    have hsum0 : ∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℤ) : ℝ) = 0 := by
      have h := quadraticChar_sum_zero (F := ZMod p) hchar
      exact_mod_cast h
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun u : ZMod p => ((quadraticChar (ZMod p) u : ℤ) : ℝ)) (Finset.mem_univ (1 : ZMod p))
    have hone : ((quadraticChar (ZMod p) (1 : ZMod p) : ℤ) : ℝ) = 1 := by
      simp
    linarith

lemma sum_sq_psi_right_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (V : Finset (Fin p)) :
    ∑ j : Fin p, (∑ k ∈ V, ((quadraticChar (ZMod p) ((k.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ)) ^ 2 ≤
      (p : ℝ) ^ 2 := by
  have hcast_inj : ∀ a b : Fin p, (a.val : ZMod p) = (b.val : ZMod p) ↔ a = b := by
    intro a b
    constructor
    · intro h
      have hmod : a.val % p = b.val % p := by
        have := congrArg ZMod.val h
        simpa [ZMod.val_natCast] using this
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      exact Fin.ext hmod
    · rintro rfl; rfl
  have hfin_zmod : ∀ g : ZMod p → ℝ, ∑ j : Fin p, g (j.val : ZMod p) = ∑ x : ZMod p, g x := by
    intro g
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have : NeZero p := ⟨hp0.ne'⟩
    apply Finset.sum_bij (fun (j : Fin p) _ => (j.val : ZMod p))
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact (hcast_inj a b).mp h
    · intro x _
      refine ⟨⟨x.val, ZMod.val_lt x⟩, Finset.mem_univ _, ?_⟩
      simp
    · intro _ _; rfl
  calc
    ∑ j : Fin p, (∑ k ∈ V, ((quadraticChar (ZMod p) ((k.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ)) ^ 2
      = ∑ j : Fin p, ∑ k₁ ∈ V, ∑ k₂ ∈ V,
          ((quadraticChar (ZMod p) ((k₁.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ) *
          ((quadraticChar (ZMod p) ((k₂.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [sq, Finset.sum_mul_sum]
    _ = ∑ k₁ ∈ V, ∑ k₂ ∈ V, ∑ j : Fin p,
          ((quadraticChar (ZMod p) ((k₁.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ) *
          ((quadraticChar (ZMod p) ((k₂.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k₁ _
            rw [Finset.sum_comm]
    _ = ∑ k₁ ∈ V, ∑ k₂ ∈ V, if (k₁.val : ZMod p) = (k₂.val : ZMod p) then (p : ℝ) - 1 else -1 := by
            apply Finset.sum_congr rfl
            intro k₁ _
            apply Finset.sum_congr rfl
            intro k₂ _
            rw [hfin_zmod (fun x =>
              ((quadraticChar (ZMod p) ((k₁.val : ZMod p) - x) : ℤ) : ℝ) *
              ((quadraticChar (ZMod p) ((k₂.val : ZMod p) - x) : ℤ) : ℝ))]
            exact quadraticChar_sum_translate_eq hp2 (k₁.val : ZMod p) (k₂.val : ZMod p)
    _ = ∑ k₁ ∈ V, ∑ k₂ ∈ V, if k₁ = k₂ then (p : ℝ) - 1 else -1 := by
            apply Finset.sum_congr rfl
            intro k₁ _
            apply Finset.sum_congr rfl
            intro k₂ _
            simp only [hcast_inj]
    _ ≤ ∑ k₁ ∈ V, ∑ k₂ ∈ V, if k₁ = k₂ then (p : ℝ) else 0 := by
            apply Finset.sum_le_sum
            intro k₁ _
            apply Finset.sum_le_sum
            intro k₂ _
            split_ifs <;> linarith
    _ = (V.card : ℝ) * (p : ℝ) := by
            simp only [Finset.sum_ite_eq]
            have hite : ∑ x ∈ V, (if x ∈ V then (p : ℝ) else 0) = (V.card : ℝ) * (p : ℝ) := by
              rw [Finset.sum_congr rfl (fun x hx => if_pos hx), Finset.sum_const, nsmul_eq_mul]
            exact hite
    _ ≤ (p : ℝ) ^ 2 := by
            have hVp : (V.card : ℝ) ≤ (p : ℝ) := by
              have h1 : V.card ≤ Fintype.card (Fin p) := Finset.card_le_univ V
              simpa using (Nat.cast_le (α := ℝ)).mpr h1
            have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
            nlinarith

lemma sum_sq_psi_left_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (V : Finset (Fin p)) :
    ∑ j : Fin p, (∑ i ∈ V, ((quadraticChar (ZMod p) ((j.val : ZMod p) - (i.val : ZMod p)) : ℤ) : ℝ)) ^ 2 ≤
      (p : ℝ) ^ 2 := by
  have hneg : ∀ j i : Fin p,
      ((quadraticChar (ZMod p) ((j.val : ZMod p) - (i.val : ZMod p)) : ℤ) : ℝ) =
      ((quadraticChar (ZMod p) (-1 : ZMod p) : ℤ) : ℝ) *
      ((quadraticChar (ZMod p) ((i.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ) := by
    intro j i
    have heq : (j.val : ZMod p) - (i.val : ZMod p) = (-1 : ZMod p) * ((i.val : ZMod p) - (j.val : ZMod p)) := by
      ring
    rw [heq, map_mul, Int.cast_mul]
  have hsq1 : ((quadraticChar (ZMod p) (-1 : ZMod p) : ℤ) : ℝ) ^ 2 = 1 :=
    quadraticChar_cast_real_sq (neg_ne_zero.mpr one_ne_zero)
  have hrewrite :
      ∑ j : Fin p, (∑ i ∈ V, ((quadraticChar (ZMod p) ((j.val : ZMod p) - (i.val : ZMod p)) : ℤ) : ℝ)) ^ 2 =
      ∑ j : Fin p, (∑ i ∈ V, ((quadraticChar (ZMod p) ((i.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [hneg j, ← Finset.mul_sum, mul_pow, hsq1, one_mul]
  rw [hrewrite]
  exact sum_sq_psi_right_le hp2 V

/-!
### Section 2: Combinatorial identities for ordered triples and block decomposition
-/

lemma sq_sum_eq_diag_add_two_strict {n : ℕ} (A : Finset (Fin n)) (g : Fin n → ℝ) :
    (∑ x ∈ A, g x) ^ 2 =
      (∑ x ∈ A, (g x) ^ 2) + 2 * ∑ x ∈ A, ∑ y ∈ A.filter (x < ·), g x * g y := by
  have hsplit : ∀ x ∈ A, ∑ y ∈ A, g x * g y =
      g x * g x + (∑ y ∈ A.filter (x < ·), g x * g y) +
      (∑ y ∈ A.filter (· < x), g x * g y) := by
    intro x hx
    have hpart : A = insert x (A.filter (x < ·) ∪ A.filter (· < x)) := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨hy, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hy, hgt⟩)
      · rintro (rfl | ⟨hy, _⟩ | ⟨hy, _⟩) <;> assumption
    have hnotmem : x ∉ A.filter (x < ·) ∪ A.filter (· < x) := by
      simp
    have hdisj : Disjoint (A.filter (x < ·)) (A.filter (· < x)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter] at hy1 hy2
      exact lt_asymm hy1.2 hy2.2
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj, add_assoc]
  have hsym : ∑ x ∈ A, ∑ y ∈ A.filter (· < x), g x * g y =
      ∑ x ∈ A, ∑ y ∈ A.filter (x < ·), g x * g y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [sq, Finset.sum_mul_sum]
  have h1 : ∑ x ∈ A, ∑ y ∈ A, g x * g y =
      (∑ x ∈ A, g x * g x) + (∑ x ∈ A, ∑ y ∈ A.filter (x < ·), g x * g y) +
      (∑ x ∈ A, ∑ y ∈ A.filter (· < x), g x * g y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  rw [h1, hsym]
  simp_rw [← sq]
  ring

lemma triple_eq_iff {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (h1 : i₁ < j₁) (h2 : j₁ < k₁) (h3 : i₂ < j₂) (h4 : j₂ < k₂) :
    ({i₁, j₁, k₁} : Finset (Fin n)) = {i₂, j₂, k₂} ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  constructor
  · intro heq
    have hi1 : i₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
    have hj1 : j₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
    have hk1 : k₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
    have hi2 : i₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := heq.symm ▸ by simp
    have hk2 : k₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := heq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1 hk1 hi2 hk2
    have hlt1 : i₁ < k₁ := lt_trans h1 h2
    have hlt2 : i₂ < k₂ := lt_trans h3 h4
    have hle1 : i₂ ≤ i₁ := by
      rcases hi1 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h3
      · exact le_of_lt hlt2
    have hle2 : i₁ ≤ i₂ := by
      rcases hi2 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h1
      · exact le_of_lt hlt1
    have hi : i₁ = i₂ := le_antisymm hle2 hle1
    have hge1 : k₁ ≤ k₂ := by
      rcases hk1 with rfl | rfl | rfl
      · exact le_of_lt hlt2
      · exact le_of_lt h4
      · exact le_rfl
    have hge2 : k₂ ≤ k₁ := by
      rcases hk2 with rfl | rfl | rfl
      · exact le_of_lt hlt1
      · exact le_of_lt h2
      · exact le_rfl
    have hk : k₁ = k₂ := le_antisymm hge1 hge2
    have hj : j₁ = j₂ := by
      rcases hj1 with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ (hi ▸ h1))
      · rfl
      · exact False.elim (lt_irrefl _ (hk ▸ h2))
    exact ⟨hi, hj, hk⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma card_triple_of_lt {n : ℕ} {i j k : Fin n} (h1 : i < j) (h2 : j < k) :
    ({i, j, k} : Finset (Fin n)).card = 3 := by
  have hij : i ≠ j := ne_of_lt h1
  have hik : i ≠ k := ne_of_lt (lt_trans h1 h2)
  have hjk : j ≠ k := ne_of_lt h2
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]),
      Finset.card_singleton]

lemma card_ordered_triples_eq_choose {n : ℕ} (U : Finset (Fin n)) :
    (((U ×ˢ (U ×ˢ U)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card : ℕ) =
      U.card.choose 3 := by
  rw [← Finset.card_powersetCard 3 U]
  apply Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin n)))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at ht ⊢
    refine ⟨?_, card_triple_of_lt ht.2.1 ht.2.2⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ht.1.1
    · exact ht.1.2.1
    · exact ht.1.2.2
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
    have h := (triple_eq_iff ht₁.2.1 ht₁.2.2 ht₂.2.1 ht₂.2.2).mp heq
    rcases t₁ with ⟨i₁, j₁, k₁⟩
    rcases t₂ with ⟨i₂, j₂, k₂⟩
    dsimp only at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  · intro s hs
    simp only [Finset.mem_powersetCard] at hs
    let o : Fin 3 ≃o s := s.orderIsoOfFin hs.2
    let i : Fin n := (o 0).val
    let j : Fin n := (o 1).val
    let k : Fin n := (o 2).val
    have hij : i < j := o.strictMono (by decide : (0 : Fin 3) < 1)
    have hjk : j < k := o.strictMono (by decide : (1 : Fin 3) < 2)
    refine ⟨(i, j, k), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.1 (o 0).2, hs.1 (o 1).2, hs.1 (o 2).2⟩, hij, hjk⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (o 0).2
        · exact (o 1).2
        · exact (o 2).2
      · rw [hs.2, card_triple_of_lt hij hjk]

lemma block_sum_sq_right_le {p B : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hB : 0 < B)
    (U : Finset (Fin p)) :
    let L := p / B + 1
    ∑ j ∈ U, (∑ k ∈ U.filter (j < ·),
      ((quadraticChar (ZMod p) ((k.val : ZMod p) - (j.val : ZMod p)) : ℤ) : ℝ)) ^ 2 ≤
      2 * (B : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) * (L : ℝ) ^ 2 := by
  intro L
  let ψ : Fin p → Fin p → ℝ := fun a b =>
    ((quadraticChar (ZMod p) ((b.val : ZMod p) - (a.val : ZMod p)) : ℤ) : ℝ)
  have hLpos : 0 < L := Nat.succ_pos _
  have hblk_lt : ∀ j : Fin p, j.val / L < B := by
    intro j
    rw [Nat.div_lt_iff_lt_mul hLpos]
    have hmod : p < B * (p / B + 1) := by
      have := Nat.div_add_mod p B
      have hlt : p % B < B := Nat.mod_lt p hB
      nlinarith
    exact lt_trans j.isLt hmod
  have hsplit_j : ∀ j ∈ U,
      (∑ k ∈ U.filter (j < ·), ψ j k) ^ 2 ≤
        2 * (∑ k ∈ U.filter (fun k => j.val / L < k.val / L), ψ j k) ^ 2 +
        2 * (L : ℝ) ^ 2 := by
    intro j _
    have hpart : U.filter (j < ·) =
        U.filter (fun k => j.val / L < k.val / L) ∪
        U.filter (fun k => j < k ∧ k.val / L = j.val / L) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hk, hjk⟩
        have hle : j.val / L ≤ k.val / L := Nat.div_le_div_right (le_of_lt hjk)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hk, hlt⟩
        · exact Or.inr ⟨hk, hjk, heq.symm⟩
      · rintro (⟨hk, hlt⟩ | ⟨hk, hjk, _⟩)
        · refine ⟨hk, ?_⟩
          by_contra hle
          have hle' : k.val ≤ j.val := not_lt.mp hle
          exact not_le_of_gt hlt (Nat.div_le_div_right hle')
        · exact ⟨hk, hjk⟩
    have hdisj : Disjoint (U.filter (fun k => j.val / L < k.val / L))
        (U.filter (fun k => j < k ∧ k.val / L = j.val / L)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter] at hk1 hk2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have herr_abs : |∑ k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), ψ j k| ≤ (L : ℝ) := by
      have h1 : |∑ k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), ψ j k| ≤
          ∑ k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), |ψ j k| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), |ψ j k| ≤
          ∑ _k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_filter] at hk
        have hne : (k.val : ZMod p) - (j.val : ZMod p) ≠ 0 := by
          intro h0
          have heq : (k.val : ZMod p) = (j.val : ZMod p) := sub_eq_zero.mp h0
          have hmod := congrArg ZMod.val heq
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
          exact (ne_of_gt hk.2.1) (Fin.ext hmod)
        rcases quadraticChar_cast_real_dichotomy hne with h | h <;>
          · dsimp only [ψ]; rw [h]; norm_num
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hcard : (U.filter (fun k => j < k ∧ k.val / L = j.val / L)).card ≤ L := by
        have hsub : (U.filter (fun k => j < k ∧ k.val / L = j.val / L)).image Fin.val ⊆
            Finset.Ico (L * (j.val / L)) (L * (j.val / L) + L) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          simp only [Finset.mem_filter] at hk
          simp only [Finset.mem_Ico]
          have hdiv := Nat.div_add_mod k.val L
          have hmod := Nat.mod_lt k.val hLpos
          rw [hk.2.2] at hdiv
          omega
        calc (U.filter (fun k => j < k ∧ k.val / L = j.val / L)).card
            = ((U.filter (fun k => j < k ∧ k.val / L = j.val / L)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico (L * (j.val / L)) (L * (j.val / L) + L)).card :=
              Finset.card_le_card hsub
          _ = L := by simp
      exact h1.trans (h2.trans (Nat.cast_le.mpr hcard))
    have herr_sq : (∑ k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), ψ j k) ^ 2 ≤ (L : ℝ) ^ 2 := by
      have hsq : |∑ k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), ψ j k| ^ 2 ≤ (L : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) herr_abs 2
      simpa [sq_abs] using hsq
    nlinarith [sq_nonneg ((∑ k ∈ U.filter (fun k => j.val / L < k.val / L), ψ j k) -
      (∑ k ∈ U.filter (fun k => j < k ∧ k.val / L = j.val / L), ψ j k))]
  calc
    ∑ j ∈ U, (∑ k ∈ U.filter (j < ·), ψ j k) ^ 2
      ≤ ∑ j ∈ U, (2 * (∑ k ∈ U.filter (fun k => j.val / L < k.val / L), ψ j k) ^ 2 +
          2 * (L : ℝ) ^ 2) := Finset.sum_le_sum hsplit_j
    _ = 2 * (∑ j ∈ U, (∑ k ∈ U.filter (fun k => j.val / L < k.val / L), ψ j k) ^ 2) +
        2 * (U.card : ℝ) * (L : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ 2 * (∑ r ∈ Finset.range B,
          ∑ j ∈ U.filter (fun j => j.val / L = r),
            (∑ k ∈ U.filter (fun k => r < k.val / L), ψ j k) ^ 2) +
        2 * (p : ℝ) * (L : ℝ) ^ 2 := by
          have hfiber : ∑ j ∈ U, (∑ k ∈ U.filter (fun k => j.val / L < k.val / L), ψ j k) ^ 2 =
              ∑ r ∈ Finset.range B, ∑ j ∈ U.filter (fun j => j.val / L = r),
                (∑ k ∈ U.filter (fun k => r < k.val / L), ψ j k) ^ 2 := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.range B) (g := fun j => j.val / L)]
            · apply Finset.sum_congr rfl
              intro r _
              apply Finset.sum_congr rfl
              intro j hj
              simp only [Finset.mem_filter] at hj
              rw [hj.2]
            · intro j _
              exact Finset.mem_range.mpr (hblk_lt j)
          rw [hfiber]
          have hUp : (U.card : ℝ) ≤ (p : ℝ) := by
            simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ U)
          nlinarith [sq_nonneg (L : ℝ)]
    _ ≤ 2 * (∑ r ∈ Finset.range B, (p : ℝ) ^ 2) + 2 * (p : ℝ) * (L : ℝ) ^ 2 := by
          gcongr with r _
          calc
            ∑ j ∈ U.filter (fun j => j.val / L = r),
                (∑ k ∈ U.filter (fun k => r < k.val / L), ψ j k) ^ 2
              ≤ ∑ j : Fin p, (∑ k ∈ U.filter (fun k => r < k.val / L), ψ j k) ^ 2 := by
                apply Finset.sum_le_univ_sum_of_nonneg
                intro j
                exact sq_nonneg _
            _ ≤ (p : ℝ) ^ 2 := sum_sq_psi_right_le hp2 _
    _ = 2 * (B : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) * (L : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

lemma block_sum_sq_left_le {p B : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hB : 0 < B)
    (U : Finset (Fin p)) :
    let L := p / B + 1
    ∑ j ∈ U, (∑ i ∈ U.filter (· < j),
      ((quadraticChar (ZMod p) ((j.val : ZMod p) - (i.val : ZMod p)) : ℤ) : ℝ)) ^ 2 ≤
      2 * (B : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) * (L : ℝ) ^ 2 := by
  intro L
  let ψ : Fin p → Fin p → ℝ := fun a b =>
    ((quadraticChar (ZMod p) ((b.val : ZMod p) - (a.val : ZMod p)) : ℤ) : ℝ)
  have hLpos : 0 < L := Nat.succ_pos _
  have hblk_lt : ∀ j : Fin p, j.val / L < B := by
    intro j
    rw [Nat.div_lt_iff_lt_mul hLpos]
    have hmod : p < B * (p / B + 1) := by
      have := Nat.div_add_mod p B
      have hlt : p % B < B := Nat.mod_lt p hB
      nlinarith
    exact lt_trans j.isLt hmod
  have hsplit_j : ∀ j ∈ U,
      (∑ i ∈ U.filter (· < j), ψ i j) ^ 2 ≤
        2 * (∑ i ∈ U.filter (fun i => i.val / L < j.val / L), ψ i j) ^ 2 +
        2 * (L : ℝ) ^ 2 := by
    intro j _
    have hpart : U.filter (· < j) =
        U.filter (fun i => i.val / L < j.val / L) ∪
        U.filter (fun i => i < j ∧ i.val / L = j.val / L) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hi, hij⟩
        have hle : i.val / L ≤ j.val / L := Nat.div_le_div_right (le_of_lt hij)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr ⟨hi, hij, heq⟩
      · rintro (⟨hi, hlt⟩ | ⟨hi, hij, _⟩)
        · refine ⟨hi, ?_⟩
          by_contra hle
          have hle' : j.val ≤ i.val := not_lt.mp hle
          exact not_le_of_gt hlt (Nat.div_le_div_right hle')
        · exact ⟨hi, hij⟩
    have hdisj : Disjoint (U.filter (fun i => i.val / L < j.val / L))
        (U.filter (fun i => i < j ∧ i.val / L = j.val / L)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have herr_abs : |∑ i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), ψ i j| ≤ (L : ℝ) := by
      have h1 : |∑ i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), ψ i j| ≤
          ∑ i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), |ψ i j| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), |ψ i j| ≤
          ∑ _i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_filter] at hi
        have hne : (j.val : ZMod p) - (i.val : ZMod p) ≠ 0 := by
          intro h0
          have heq : (j.val : ZMod p) = (i.val : ZMod p) := sub_eq_zero.mp h0
          have hmod := congrArg ZMod.val heq
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
          exact (ne_of_lt hi.2.1) (Fin.ext hmod.symm)
        rcases quadraticChar_cast_real_dichotomy hne with h | h <;>
          · dsimp only [ψ]; rw [h]; norm_num
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hcard : (U.filter (fun i => i < j ∧ i.val / L = j.val / L)).card ≤ L := by
        have hsub : (U.filter (fun i => i < j ∧ i.val / L = j.val / L)).image Fin.val ⊆
            Finset.Ico (L * (j.val / L)) (L * (j.val / L) + L) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter] at hi
          simp only [Finset.mem_Ico]
          have hdiv := Nat.div_add_mod i.val L
          have hmod := Nat.mod_lt i.val hLpos
          rw [hi.2.2] at hdiv
          omega
        calc (U.filter (fun i => i < j ∧ i.val / L = j.val / L)).card
            = ((U.filter (fun i => i < j ∧ i.val / L = j.val / L)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico (L * (j.val / L)) (L * (j.val / L) + L)).card :=
              Finset.card_le_card hsub
          _ = L := by simp
      exact h1.trans (h2.trans (Nat.cast_le.mpr hcard))
    have herr_sq : (∑ i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), ψ i j) ^ 2 ≤ (L : ℝ) ^ 2 := by
      have hsq : |∑ i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), ψ i j| ^ 2 ≤ (L : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) herr_abs 2
      simpa [sq_abs] using hsq
    nlinarith [sq_nonneg ((∑ i ∈ U.filter (fun i => i.val / L < j.val / L), ψ i j) -
      (∑ i ∈ U.filter (fun i => i < j ∧ i.val / L = j.val / L), ψ i j))]
  calc
    ∑ j ∈ U, (∑ i ∈ U.filter (· < j), ψ i j) ^ 2
      ≤ ∑ j ∈ U, (2 * (∑ i ∈ U.filter (fun i => i.val / L < j.val / L), ψ i j) ^ 2 +
          2 * (L : ℝ) ^ 2) := Finset.sum_le_sum hsplit_j
    _ = 2 * (∑ j ∈ U, (∑ i ∈ U.filter (fun i => i.val / L < j.val / L), ψ i j) ^ 2) +
        2 * (U.card : ℝ) * (L : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ 2 * (∑ r ∈ Finset.range B,
          ∑ j ∈ U.filter (fun j => j.val / L = r),
            (∑ i ∈ U.filter (fun i => i.val / L < r), ψ i j) ^ 2) +
        2 * (p : ℝ) * (L : ℝ) ^ 2 := by
          have hfiber : ∑ j ∈ U, (∑ i ∈ U.filter (fun i => i.val / L < j.val / L), ψ i j) ^ 2 =
              ∑ r ∈ Finset.range B, ∑ j ∈ U.filter (fun j => j.val / L = r),
                (∑ i ∈ U.filter (fun i => i.val / L < r), ψ i j) ^ 2 := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.range B) (g := fun j => j.val / L)]
            · apply Finset.sum_congr rfl
              intro r _
              apply Finset.sum_congr rfl
              intro j hj
              simp only [Finset.mem_filter] at hj
              rw [hj.2]
            · intro j _
              exact Finset.mem_range.mpr (hblk_lt j)
          rw [hfiber]
          have hUp : (U.card : ℝ) ≤ (p : ℝ) := by
            simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ U)
          nlinarith [sq_nonneg (L : ℝ)]
    _ ≤ 2 * (∑ r ∈ Finset.range B, (p : ℝ) ^ 2) + 2 * (p : ℝ) * (L : ℝ) ^ 2 := by
          gcongr with r _
          calc
            ∑ j ∈ U.filter (fun j => j.val / L = r),
                (∑ i ∈ U.filter (fun i => i.val / L < r), ψ i j) ^ 2
              ≤ ∑ j : Fin p, (∑ i ∈ U.filter (fun i => i.val / L < r), ψ i j) ^ 2 := by
                apply Finset.sum_le_univ_sum_of_nonneg
                intro j
                exact sq_nonneg _
            _ ≤ (p : ℝ) ^ 2 := sum_sq_psi_left_le hp2 _
    _ = 2 * (B : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) * (L : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-!
### Section 3: Paley 2-coloring 3-graph, F-freeness, and uniform density 1/4
-/

lemma twoColor_not_contains {m n : ℕ} (F : Edges m) (hNotTwo : ¬ FitsTwoColors F)
    (χ : Fin n → Fin n → Bool) :
    let H : Edges n :=
      (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
        (fun t : Fin n × Fin n × Fin n =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ χ t.1 t.2.1 = χ t.2.1 t.2.2 ∧ χ t.1 t.2.1 ≠ χ t.1 t.2.2)).image
        (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))))
    IsTripleSystem H ∧ ¬ Contains F H := by
  intro H
  constructor
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨i, j, k⟩, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    exact card_triple_of_lt ht.1 ht.2.1
  · rintro ⟨emb, hemb⟩
    apply hNotTwo
    let S : Finset (Fin n) := Finset.univ.image emb
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
    let o : Fin m ≃o S := S.orderIsoOfFin hScard
    have hmem : ∀ i : Fin m, ∃ v : Fin m, emb v = (o i).val := by
      intro i
      rcases Finset.mem_image.mp (o i).2 with ⟨v, _, hv⟩
      exact ⟨v, hv⟩
    choose f hf using hmem
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 : (o a).val = (o b).val := by rw [← hf a, ← hf b, hab]
      exact o.injective (Subtype.ext h1)
    let e : Fin m ≃ Fin m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let χ' : Fin m → Fin m → Bool := fun i j => χ (emb (e i)) (emb (e j))
    refine ⟨e, χ', ?_⟩
    intro i j k hij hjk hmemF
    have hmap : ({e i, e j, e k} : Finset (Fin m)).map emb ∈ H := hemb _ hmemF
    have hmap_eq : ({e i, e j, e k} : Finset (Fin m)).map emb = {emb (e i), emb (e j), emb (e k)} := by
      ext x
      simp
    rw [hmap_eq] at hmap
    rcases Finset.mem_image.mp hmap with ⟨⟨u, v, w⟩, huvw, heq⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huvw
    have hlt1 : emb (e i) < emb (e j) := by
      change emb (f i) < emb (f j)
      rw [hf i, hf j]
      exact o.strictMono hij
    have hlt2 : emb (e j) < emb (e k) := by
      change emb (f j) < emb (f k)
      rw [hf j, hf k]
      exact o.strictMono hjk
    have htri := (triple_eq_iff huvw.1 huvw.2.1 hlt1 hlt2).mp heq
    rcases htri with ⟨rfl, rfl, rfl⟩
    exact huvw.2.2

lemma paley_uniformlyDense {p B : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hB : 0 < B)
    {μ : ℝ} (hbound : (B : ℝ) * (p : ℝ) ^ 2 + (p : ℝ) * ((p / B + 1 : ℕ) : ℝ) ^ 2 ≤ μ * (p : ℝ) ^ 3) :
    let χ : Fin p → Fin p → Bool :=
      fun i j => decide (quadraticChar (ZMod p) ((j.val : ZMod p) - (i.val : ZMod p)) = 1)
    let H : Edges p :=
      (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
        (fun t : Fin p × Fin p × Fin p =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ χ t.1 t.2.1 = χ t.2.1 t.2.2 ∧ χ t.1 t.2.1 ≠ χ t.1 t.2.2)).image
        (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin p))))
    UniformlyDense H ((1 : ℝ) / 4) μ := by
  intro χ H
  classical
  intro U
  let ψ : Fin p → Fin p → ℝ := fun a b =>
    ((quadraticChar (ZMod p) ((b.val : ZMod p) - (a.val : ZMod p)) : ℤ) : ℝ)
  let T : Finset (Fin p × Fin p × Fin p) :=
    (U ×ˢ (U ×ˢ U)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have hcard_eq : (H.filter (fun s => s ⊆ U)).card =
      (T.filter (fun t => χ t.1 t.2.1 = χ t.2.1 t.2.2 ∧ χ t.1 t.2.1 ≠ χ t.1 t.2.2)).card := by
    symm
    apply Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin p)))
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product] at ht
      simp only [H, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨⟨t, ⟨ht.1.2.1, ht.1.2.2, ht.2.1, ht.2.2⟩, rfl⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ht.1.1.1
      · exact ht.1.1.2.1
      · exact ht.1.1.2.2
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [T, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
      have h := (triple_eq_iff ht₁.1.2.1 ht₁.1.2.2 ht₂.1.2.1 ht₂.1.2.2).mp heq
      rcases t₁ with ⟨i₁, j₁, k₁⟩
      rcases t₂ with ⟨i₂, j₂, k₂⟩
      dsimp only at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    · intro s hs
      simp only [H, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨⟨⟨i, j, k⟩, hijk, rfl⟩, hsub⟩
      refine ⟨(i, j, k), ?_, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hsub (by simp), hsub (by simp), hsub (by simp)⟩, hijk.1, hijk.2.1⟩, hijk.2.2⟩
  have hind : ∀ t ∈ T,
      (if χ t.1 t.2.1 = χ t.2.1 t.2.2 ∧ χ t.1 t.2.1 ≠ χ t.1 t.2.2 then (1 : ℝ) else 0) =
      (1 / 4 : ℝ) * (1 + ψ t.1 t.2.1 * ψ t.2.1 t.2.2 -
        ψ t.1 t.2.1 * ψ t.1 t.2.2 - ψ t.2.1 t.2.2 * ψ t.1 t.2.2) := by
    intro ⟨i, j, k⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_product] at ht
    have hne : ∀ a b : Fin p, a < b → (b.val : ZMod p) - (a.val : ZMod p) ≠ 0 := by
      intro a b hab h0
      have heq : (b.val : ZMod p) = (a.val : ZMod p) := sub_eq_zero.mp h0
      have hmod := congrArg ZMod.val heq
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      exact (ne_of_lt hab) (Fin.ext hmod.symm)
    have h1 := quadraticChar_dichotomy (F := ZMod p) (hne i j ht.2.1)
    have h2 := quadraticChar_dichotomy (F := ZMod p) (hne j k ht.2.2)
    have h3 := quadraticChar_dichotomy (F := ZMod p) (hne i k (lt_trans ht.2.1 ht.2.2))
    have hgen : ∀ a b c : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
        (if decide (a = 1) = decide (b = 1) ∧ decide (a = 1) ≠ decide (c = 1) then (1 : ℝ) else 0) =
        (1 / 4 : ℝ) * (1 + (a : ℝ) * (b : ℝ) - (a : ℝ) * (c : ℝ) - (b : ℝ) * (c : ℝ)) := by
      rintro a b c (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> norm_num
    exact hgen _ _ _ h1 h2 h3
  have hsum_card : ((H.filter (fun s => s ⊆ U)).card : ℝ) =
      ∑ t ∈ T, (1 / 4 : ℝ) * (1 + ψ t.1 t.2.1 * ψ t.2.1 t.2.2 -
        ψ t.1 t.2.1 * ψ t.1 t.2.2 - ψ t.2.1 t.2.2 * ψ t.1 t.2.2) := by
    rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← hind t ht]
    split_ifs <;> simp
  let S_r : Fin p → ℝ := fun j => ∑ k ∈ U.filter (j < ·), ψ j k
  let T_l : Fin p → ℝ := fun j => ∑ i ∈ U.filter (· < j), ψ i j
  have hsum1 : ∑ t ∈ T, ψ t.1 t.2.1 * ψ t.2.1 t.2.2 = ∑ j ∈ U, T_l j * S_r j := by
    have hrew : ∑ t ∈ T, ψ t.1 t.2.1 * ψ t.2.1 t.2.2 =
        ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, if i < j ∧ j < k then ψ i j * ψ j k else 0 := by
      simp only [T, Finset.sum_filter, Finset.sum_product]
    rw [hrew, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [T_l, S_r, Finset.sum_mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h1 : i < j <;> by_cases h2 : j < k <;> simp [h1, h2]
  have hsum2 : ∑ t ∈ T, ψ t.1 t.2.1 * ψ t.1 t.2.2 ≤ (1 / 2 : ℝ) * ∑ i ∈ U, (S_r i) ^ 2 := by
    have hrew : ∑ t ∈ T, ψ t.1 t.2.1 * ψ t.1 t.2.2 =
        ∑ i ∈ U, ∑ j ∈ U.filter (i < ·), ∑ k ∈ (U.filter (i < ·)).filter (j < ·),
          ψ i j * ψ i k := by
      simp only [T, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · simp only [hij, true_and, if_true]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hjk : j < k
        · simp [hjk, lt_trans hij hjk]
        · simp [hjk]
      · simp [hij]
    rw [hrew, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hsq := sq_sum_eq_diag_add_two_strict (U.filter (i < ·)) (fun x => ψ i x)
    have hdiag_nonneg : 0 ≤ ∑ x ∈ U.filter (i < ·), (ψ i x) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    change ∑ j ∈ U.filter (i < ·), ∑ k ∈ (U.filter (i < ·)).filter (j < ·), ψ i j * ψ i k ≤
      (1 / 2 : ℝ) * (∑ x ∈ U.filter (i < ·), ψ i x) ^ 2
    linarith
  have hsum3 : ∑ t ∈ T, ψ t.2.1 t.2.2 * ψ t.1 t.2.2 ≤ (1 / 2 : ℝ) * ∑ k ∈ U, (T_l k) ^ 2 := by
    have hrew : ∑ t ∈ T, ψ t.2.1 t.2.2 * ψ t.1 t.2.2 =
        ∑ k ∈ U, ∑ i ∈ U.filter (· < k), ∑ j ∈ (U.filter (· < k)).filter (i < ·),
          ψ i k * ψ j k := by
      simp only [T, Finset.sum_filter, Finset.sum_product]
      calc
        ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, (if i < j ∧ j < k then ψ j k * ψ i k else 0)
          = ∑ i ∈ U, ∑ k ∈ U, ∑ j ∈ U, (if i < j ∧ j < k then ψ j k * ψ i k else 0) := by
            apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
        _ = ∑ k ∈ U, ∑ i ∈ U, ∑ j ∈ U, (if i < j ∧ j < k then ψ j k * ψ i k else 0) := by
            rw [Finset.sum_comm]
        _ = ∑ k ∈ U, ∑ i ∈ U, (if i < k then ∑ j ∈ U, (if j < k then if i < j then ψ i k * ψ j k else 0 else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro i _
            by_cases hik : i < k
            · simp only [hik, if_true]
              apply Finset.sum_congr rfl
              intro j _
              by_cases hij : i < j <;> by_cases hjk : j < k <;> simp [hij, hjk, mul_comm]
            · simp only [hik, if_false]
              apply Finset.sum_eq_zero
              intro j _
              split_ifs with h
              · exact False.elim (hik (lt_trans h.1 h.2))
              · rfl
    rw [hrew, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hsq := sq_sum_eq_diag_add_two_strict (U.filter (· < k)) (fun x => ψ x k)
    have hdiag_nonneg : 0 ≤ ∑ x ∈ U.filter (· < k), (ψ x k) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    change ∑ i ∈ U.filter (· < k), ∑ j ∈ (U.filter (· < k)).filter (i < ·), ψ i k * ψ j k ≤
      (1 / 2 : ℝ) * (∑ x ∈ U.filter (· < k), ψ x k) ^ 2
    linarith
  have hTcard : (T.card : ℝ) = (U.card.choose 3 : ℝ) := by
    exact_mod_cast card_ordered_triples_eq_choose U
  have hexpand : ((H.filter (fun s => s ⊆ U)).card : ℝ) =
      (1 / 4 : ℝ) * (U.card.choose 3 : ℝ) +
      (1 / 4 : ℝ) * (∑ t ∈ T, ψ t.1 t.2.1 * ψ t.2.1 t.2.2) -
      (1 / 4 : ℝ) * (∑ t ∈ T, ψ t.1 t.2.1 * ψ t.1 t.2.2) -
      (1 / 4 : ℝ) * (∑ t ∈ T, ψ t.2.1 t.2.2 * ψ t.1 t.2.2) := by
    rw [hsum_card, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hTcard]
    ring
  have hquad :
      (1 / 4 : ℝ) * (∑ j ∈ U, T_l j * S_r j) -
      (1 / 8 : ℝ) * (∑ j ∈ U, (S_r j) ^ 2) -
      (1 / 8 : ℝ) * (∑ j ∈ U, (T_l j) ^ 2) ≥
      -(1 / 4 : ℝ) * (∑ j ∈ U, (S_r j) ^ 2) - (1 / 4 : ℝ) * (∑ j ∈ U, (T_l j) ^ 2) := by
    have hpt : ∑ j ∈ U, ((1 / 4 : ℝ) * (T_l j * S_r j) + (1 / 8 : ℝ) * (S_r j) ^ 2 +
        (1 / 8 : ℝ) * (T_l j) ^ 2) ≥ 0 := by
      apply Finset.sum_nonneg
      intro j _
      nlinarith [sq_nonneg (T_l j + S_r j)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
    linarith
  have hSr : ∑ j ∈ U, (S_r j) ^ 2 ≤ 2 * (B : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) * ((p / B + 1 : ℕ) : ℝ) ^ 2 :=
    block_sum_sq_right_le hp2 hB U
  have hTl : ∑ j ∈ U, (T_l j) ^ 2 ≤ 2 * (B : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) * ((p / B + 1 : ℕ) : ℝ) ^ 2 :=
    block_sum_sq_left_le hp2 hB U
  linarith

theorem uniformTuran_ge_quarter {m : ℕ} (F : Edges m) (hNotTwo : ¬ FitsTwoColors F) :
    (1 : ℝ) / 4 ≤ UniformTuran F := by
  unfold UniformTuran
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro d ⟨hd, _⟩
    exact hd.2
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    intro μ hμ n₀
    let B : ℕ := Nat.ceil (8 / μ) + 1
    have hB_pos : 0 < B := Nat.succ_pos _
    have hB_ge : (8 / μ : ℝ) ≤ (B : ℝ) := by
      have h1 : (8 / μ : ℝ) ≤ (Nat.ceil (8 / μ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 / μ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    let M : ℕ := max (max n₀ (max B 3)) (Nat.ceil (2 * (B : ℝ) / μ) + 1)
    obtain ⟨p, hpM, hpPrime⟩ := Nat.exists_infinite_primes M
    have : Fact p.Prime := ⟨hpPrime⟩
    have hp_ge_n0 : n₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpM
    have hp_ge_B : B ≤ p := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hpM
    have hp_ge_3 : 3 ≤ p := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hpM
    have hp2 : p ≠ 2 := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
    have hp_ge_ceil : (2 * (B : ℝ) / μ : ℝ) ≤ (p : ℝ) := by
      have h1 : (2 * (B : ℝ) / μ : ℝ) ≤ (Nat.ceil (2 * (B : ℝ) / μ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 * (B : ℝ) / μ) ≤ p :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hpM)
      exact h1.trans (Nat.cast_le.mpr h2)
    have h1 : (B : ℝ) * (p : ℝ) ^ 2 ≤ (μ / 2) * (p : ℝ) ^ 3 := by
      have hBp : 2 * (B : ℝ) ≤ (p : ℝ) * μ := (div_le_iff₀ hμ).mp hp_ge_ceil
      nlinarith [sq_nonneg (p : ℝ)]
    have hL_le : ((p / B + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) / (B : ℝ) := by
      have hdiv1 : 1 ≤ p / B := Nat.div_pos hp_ge_B hB_pos
      have hdiv2 : ((p / B : ℕ) : ℝ) ≤ (p : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ hB_real_pos]
        exact_mod_cast Nat.div_mul_le_self p B
      have h1le : (1 : ℝ) ≤ ((p / B : ℕ) : ℝ) := by exact_mod_cast hdiv1
      have h2eq : 2 * ((p : ℝ) / (B : ℝ)) = 2 * (p : ℝ) / (B : ℝ) := by ring
      push_cast
      linarith
    have h2 : (p : ℝ) * ((p / B + 1 : ℕ) : ℝ) ^ 2 ≤ (μ / 2) * (p : ℝ) ^ 3 := by
      have hLsq : ((p / B + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (p : ℝ) / (B : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 2
      have hBsq : (4 : ℝ) / ((B : ℝ) ^ 2) ≤ μ / 2 := by
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
        have h8 : 8 ≤ (B : ℝ) * μ := (div_le_iff₀ hμ).mp hB_ge
        rw [div_le_iff₀ (pow_pos hB_real_pos 2)]
        nlinarith
      calc
        (p : ℝ) * ((p / B + 1 : ℕ) : ℝ) ^ 2
          ≤ (p : ℝ) * (2 * (p : ℝ) / (B : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hLsq hp_pos.le
        _ = (4 / (B : ℝ) ^ 2) * (p : ℝ) ^ 3 := by ring
        _ ≤ (μ / 2) * (p : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hBsq (pow_nonneg hp_pos.le 3)
    let χ : Fin p → Fin p → Bool :=
      fun i j => decide (quadraticChar (ZMod p) ((j.val : ZMod p) - (i.val : ZMod p)) = 1)
    let H : Edges p :=
      (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
        (fun t : Fin p × Fin p × Fin p =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ χ t.1 t.2.1 = χ t.2.1 t.2.2 ∧ χ t.1 t.2.1 ≠ χ t.1 t.2.2)).image
        (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin p))))
    have hTC := twoColor_not_contains F hNotTwo χ
    have hUD := paley_uniformlyDense (p := p) (B := B) hp2 hB_pos (μ := μ) (by linarith)
    exact ⟨p, hp_ge_n0, H, hTC.1, hTC.2, hUD⟩

/-!
### Section 4: Upper bound reduction via reduced 3-graphs
-/

/-- Reduced 3-graph transfer (Reiher-Rodl-Schacht): if every sufficiently large
    reduced 3-graph of density at least d + eps / 2 embeds F, then every
    sufficiently large uniformly (d + eps)-dense triple system contains F. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : Edges m), IsTripleSystem F →
    ∀ (d ε : ℝ), 0 ≤ d → 0 < ε →
      (∃ N : ℕ, ∀ (t : ℕ), 0 < t →
        ∀ A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t),
          (∀ i j k : Fin N, i < j → j < k →
            (d + ε / 2) * (t : ℝ) ^ 3 ≤ ((A i j k).card : ℝ)) →
          ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin N) (c : Fin m → Fin m → Fin t),
            StrictMono φ ∧
            ∀ i j k : Fin m, i < j → j < k →
              ({e i, e j, e k} : Finset (Fin m)) ∈ F →
              (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k)) →
      ∃ μ : ℝ, 0 < μ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ H : Edges n,
        IsTripleSystem H → UniformlyDense H (d + ε) μ → Contains F H

/-- Quarter-density reduced 3-graph embedding for the six-color layered palette:
    every triple system fitting the six-color palette embeds into every
    sufficiently large reduced 3-graph of density strictly above 1 / 4. -/
def H2 : Prop :=
  ∀ (m : ℕ) (F : Edges m), IsTripleSystem F → FitsSixColors F →
    ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ (t : ℕ), 0 < t →
        ∀ A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t),
          (∀ i j k : Fin N, i < j → j < k →
            ((1 : ℝ) / 4 + δ) * (t : ℝ) ^ 3 ≤ ((A i j k).card : ℝ)) →
          ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin N) (c : Fin m → Fin m → Fin t),
            StrictMono φ ∧
            ∀ i j k : Fin m, i < j → j < k →
              ({e i, e j, e k} : Finset (Fin m)) ∈ F →
              (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k)

lemma uniformTuran_le_of_forbid {m : ℕ} (F : Edges m) (d₀ : ℝ) (hd₀ : 0 ≤ d₀)
    (hforbid : ∀ ε : ℝ, 0 < ε → ∃ μ : ℝ, 0 < μ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ H : Edges n,
      IsTripleSystem H → UniformlyDense H (d₀ + ε) μ → Contains F H) :
    UniformTuran F ≤ d₀ := by
  unfold UniformTuran
  by_cases hne : ({d : ℝ | d ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ μ : ℝ, 0 < μ → ∀ n₀ : ℕ,
      ∃ n ≥ n₀, ∃ H : Edges n, IsTripleSystem H ∧ ¬ Contains F H ∧ UniformlyDense H d μ}).Nonempty
  · apply csSup_le hne
    rintro d ⟨_, hd⟩
    by_contra hgt
    push Not at hgt
    have hε : 0 < d - d₀ := sub_pos.mpr hgt
    obtain ⟨μ, hμ, n₀, hno⟩ := hforbid (d - d₀) hε
    obtain ⟨n, hn, H, hT, hNotC, hUD⟩ := hd μ hμ n₀
    have hdeq : d₀ + (d - d₀) = d := add_sub_cancel d₀ d
    rw [hdeq] at hno
    exact hNotC (hno n hn H hT hUD)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hd₀

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_11749.main := by
  intro h1 h2 m F hT hNotTwo hSix
  apply le_antisymm
  · apply uniformTuran_le_of_forbid F ((1 : ℝ) / 4) (by norm_num)
    intro ε hε
    exact h1 m F hT ((1 : ℝ) / 4) ε (by norm_num) hε (h2 m F hT hSix (ε / 2) (by linarith))
  · exact uniformTuran_ge_quarter F hNotTwo

end OMA.R_arxiv_2305_11749_R1
