import OMAReductions.R_oeis_a002106_R1

-- Credit: @longvvy

open OMA.S_oeis_a002106
open Equiv

private lemma card_conj_eq {n : ℕ} (g : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) :
    Nat.card (H.map (MulAut.conj g : Perm (Fin n) →* Perm (Fin n))) = Nat.card H :=
  Nat.card_congr (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv.symm

private lemma card_eq_of_conjRel {n : ℕ} {p q : T n} (h : conjRel n p q) :
    Nat.card p.1 = Nat.card q.1 := by
  obtain ⟨g, hg⟩ := h
  rw [← hg]
  exact (card_conj_eq g p.1).symm

private lemma card_eq_n_mul_stab {n : ℕ} [NeZero n] (H : T n) :
    Nat.card H.1 = n * Nat.card (MulAction.stabilizer H.1 (0 : Fin n)) := by
  have horb : MulAction.orbit H.1 (0 : Fin n) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    obtain ⟨h, hh, hxy⟩ := H.2 0 y
    exact ⟨⟨h, hh⟩, hxy⟩
  have e1 : (H.1 ⧸ MulAction.stabilizer H.1 (0 : Fin n)) ≃ MulAction.orbit H.1 (0 : Fin n) :=
    (MulAction.orbitEquivQuotientStabilizer H.1 (0 : Fin n)).symm
  have e2 : MulAction.orbit H.1 (0 : Fin n) ≃ Fin n := by
    rw [horb]
    exact Equiv.Set.univ (Fin n)
  have hidx : (MulAction.stabilizer H.1 (0 : Fin n)).index = n := by
    rw [Subgroup.index_eq_card, Nat.card_congr (e1.trans e2), Nat.card_fin]
  have hmul := (MulAction.stabilizer H.1 (0 : Fin n)).card_mul_index
  rw [hidx, mul_comm] at hmul
  exact hmul.symm

private lemma conj_transitive {n : ℕ} (H : T n) (g : Perm (Fin n)) :
    TransitiveSubgroup n (H.1.map (MulAut.conj g : Perm (Fin n) →* Perm (Fin n))) := by
  intro x y
  obtain ⟨h, hh, hxy⟩ := H.2 (g⁻¹ x) (g⁻¹ y)
  refine ⟨MulAut.conj g h, Subgroup.mem_map_of_mem _ hh, ?_⟩
  simp only [MulAut.conj_apply, Perm.mul_apply]
  change g (h (g⁻¹ x)) = y
  rw [hxy]
  exact g.apply_symm_apply y

private lemma map_conj_one {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    H.map (MulAut.conj (1 : Perm (Fin n)) : Perm (Fin n) →* Perm (Fin n)) = H := by
  ext x
  simp [Subgroup.mem_map]

private lemma a_eq_five_of_reps {n : ℕ} (reps : Fin 5 → T n)
    (hdiff : ∀ i j : Fin 5, i ≠ j → ¬ conjRel n (reps i) (reps j))
    (hcov : ∀ p : T n, ∃ i : Fin 5, conjRel n p (reps i)) :
    a n = 5 := by
  classical
  let pick (p : T n) : Fin 5 := Classical.choose (hcov p)
  have hpick (p : T n) : conjRel n p (reps (pick p)) := Classical.choose_spec (hcov p)
  have hwd : ∀ p q : T n, (conjSetoid n).r p q → pick p = pick q := by
    intro p q hpq
    by_contra hne
    have hp := (conjSetoid n).iseqv.symm (hpick p)
    have hq := hpick q
    exact hdiff _ _ hne ((conjSetoid n).iseqv.trans hp ((conjSetoid n).iseqv.trans hpq hq))
  let e : Quotient (conjSetoid n) ≃ Fin 5 :=
    { toFun := Quotient.lift pick hwd
      invFun := fun i => Quotient.mk (conjSetoid n) (reps i)
      left_inv := Quotient.ind fun p => Quotient.sound ((conjSetoid n).iseqv.symm (hpick p))
      right_inv := fun i => by
        change pick (reps i) = i
        by_contra hne
        exact hdiff i (pick (reps i)) (Ne.symm hne) (hpick (reps i)) }
  unfold a
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ### Degree 4: `a 4 = 5` -/

private def s4_c4 : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
private def s4_v1 : Perm (Fin 4) := swap 0 1 * swap 2 3
private def s4_v2 : Perm (Fin 4) := swap 0 2 * swap 1 3
private def s4_r : Perm (Fin 4) := swap 0 2

private lemma s4_c4_pow4 : s4_c4 ^ 4 = 1 := by decide
private lemma s4_c4_pow2_ne : s4_c4 ^ 2 ≠ 1 := by decide

private lemma s4_order_c4 : orderOf s4_c4 = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨s4_c4_pow4, fun m hm0 hm4 => ?_⟩
  interval_cases m <;> decide

private def G4_C4_sub : Subgroup (Perm (Fin 4)) := Subgroup.zpowers s4_c4

private lemma G4_C4_trans : TransitiveSubgroup 4 G4_C4_sub := by
  intro x y
  have h0 : ∀ z : Fin 4, ∃ h ∈ G4_C4_sub, h 0 = z := by
    intro z
    fin_cases z
    · exact ⟨1, G4_C4_sub.one_mem, rfl⟩
    · exact ⟨s4_c4, Subgroup.mem_zpowers s4_c4, by decide⟩
    · exact ⟨s4_c4 ^ 2, G4_C4_sub.pow_mem (Subgroup.mem_zpowers s4_c4) 2, by decide⟩
    · exact ⟨s4_c4 ^ 3, G4_C4_sub.pow_mem (Subgroup.mem_zpowers s4_c4) 3, by decide⟩
  obtain ⟨hx, hxM, hx0⟩ := h0 x
  obtain ⟨hy, hyM, hy0⟩ := h0 y
  exact ⟨hy * hx⁻¹, G4_C4_sub.mul_mem hyM (G4_C4_sub.inv_mem hxM), by
    simp [Perm.mul_apply, ← hx0, hy0]⟩

private lemma G4_C4_card : Nat.card G4_C4_sub = 4 := by
  rw [G4_C4_sub, Nat.card_zpowers, s4_order_c4]

private def G4_V4_sub : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = s4_v1 ∨ x = s4_v2 ∨ x = s4_v1 * s4_v2}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private lemma G4_V4_trans : TransitiveSubgroup 4 G4_V4_sub := by
  intro x y
  have h0 : ∀ z : Fin 4, ∃ h ∈ G4_V4_sub, h 0 = z := by
    intro z
    fin_cases z
    · exact ⟨1, G4_V4_sub.one_mem, rfl⟩
    · exact ⟨s4_v1, Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨s4_v2, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨s4_v1 * s4_v2, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  obtain ⟨hx, hxM, hx0⟩ := h0 x
  obtain ⟨hy, hyM, hy0⟩ := h0 y
  exact ⟨hy * hx⁻¹, G4_V4_sub.mul_mem hyM (G4_V4_sub.inv_mem hxM), by
    simp [Perm.mul_apply, ← hx0, hy0]⟩

private lemma G4_V4_card : Nat.card G4_V4_sub = 4 := by
  let f : Fin 4 → G4_V4_sub := ![
    ⟨1, G4_V4_sub.one_mem⟩,
    ⟨s4_v1, Or.inr (Or.inl rfl)⟩,
    ⟨s4_v2, Or.inr (Or.inr (Or.inl rfl))⟩,
    ⟨s4_v1 * s4_v2, Or.inr (Or.inr (Or.inr rfl))⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
    · rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_fin]

private lemma G4_V4_sq : ∀ x ∈ G4_V4_sub, x ^ 2 = 1 := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

private def G4_D4_sub : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = s4_c4 ∨ x = s4_c4 ^ 2 ∨ x = s4_c4 ^ 3 ∨
    x = s4_r ∨ x = s4_c4 * s4_r ∨ x = s4_c4 ^ 2 * s4_r ∨ x = s4_c4 ^ 3 * s4_r}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma G4_D4_trans : TransitiveSubgroup 4 G4_D4_sub := by
  intro x y
  have hsub : G4_C4_sub ≤ G4_D4_sub := by
    rw [G4_C4_sub, Subgroup.zpowers_le]
    exact Or.inr (Or.inl rfl)
  exact let ⟨h, hh, hxy⟩ := G4_C4_trans x y; ⟨h, hsub hh, hxy⟩

private lemma G4_D4_card : Nat.card G4_D4_sub = 8 := by
  let f : Fin 8 → G4_D4_sub := ![
    ⟨1, by simp [G4_D4_sub]⟩,
    ⟨s4_c4, by simp [G4_D4_sub]⟩,
    ⟨s4_c4 ^ 2, by simp [G4_D4_sub]⟩,
    ⟨s4_c4 ^ 3, by simp [G4_D4_sub]⟩,
    ⟨s4_r, by simp [G4_D4_sub]⟩,
    ⟨s4_c4 * s4_r, by simp [G4_D4_sub]⟩,
    ⟨s4_c4 ^ 2 * s4_r, by simp [G4_D4_sub]⟩,
    ⟨s4_c4 ^ 3 * s4_r, by simp [G4_D4_sub]⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
    · rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_fin]

private lemma G4_A4_trans : TransitiveSubgroup 4 (alternatingGroup (Fin 4)) := by
  intro x y
  have hsub : G4_V4_sub ≤ alternatingGroup (Fin 4) := by
    intro g hg
    rw [Perm.mem_alternatingGroup]
    rcases hg with rfl | rfl | rfl | rfl <;> decide
  exact let ⟨h, hh, hxy⟩ := G4_V4_trans x y; ⟨h, hsub hh, hxy⟩

private lemma G4_A4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  have hm := (alternatingGroup (Fin 4)).card_mul_index
  rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hm
  have h24 : Nat.factorial 4 = 24 := by decide
  omega

private lemma G4_S4_trans : TransitiveSubgroup 4 (⊤ : Subgroup (Perm (Fin 4))) := by
  intro x y; exact ⟨swap x y, trivial, swap_apply_left x y⟩

private lemma G4_S4_card : Nat.card (⊤ : Subgroup (Perm (Fin 4))) = 24 := by
  rw [Nat.card_congr (Subgroup.topEquiv.toEquiv), Nat.card_perm, Nat.card_fin]
  decide

private def G4_reps : Fin 5 → T 4 :=
  ![⟨G4_C4_sub, G4_C4_trans⟩,
    ⟨G4_V4_sub, G4_V4_trans⟩,
    ⟨G4_D4_sub, G4_D4_trans⟩,
    ⟨alternatingGroup (Fin 4), G4_A4_trans⟩,
    ⟨⊤, G4_S4_trans⟩]

private lemma G4_reps_card (i : Fin 5) :
    Nat.card (G4_reps i).1 = (![4, 4, 8, 12, 24] : Fin 5 → ℕ) i := by
  fin_cases i
  · exact G4_C4_card
  · exact G4_V4_card
  · exact G4_D4_card
  · exact G4_A4_card
  · exact G4_S4_card

private lemma G4_reps_diff : ∀ i j : Fin 5, i ≠ j → ¬ conjRel 4 (G4_reps i) (G4_reps j) := by
  intro i j hij hrel
  have hcard := card_eq_of_conjRel hrel
  rw [G4_reps_card i, G4_reps_card j] at hcard
  have h01 : ¬ conjRel 4 (G4_reps 0) (G4_reps 1) := by
    rintro ⟨g, hg⟩
    have hmem : MulAut.conj g s4_c4 ∈ G4_V4_sub := by
      change MulAut.conj g s4_c4 ∈ (G4_reps 1).1
      rw [← hg]
      exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers s4_c4)
    have hsq := G4_V4_sq _ hmem
    rw [← map_pow] at hsq
    have hc4 : s4_c4 ^ 2 = 1 := (MulAut.conj g).injective (by simpa using hsq)
    exact s4_c4_pow2_ne hc4
  have hne : ∀ a b : Fin 5, (![4, 4, 8, 12, 24] : Fin 5 → ℕ) a = (![4, 4, 8, 12, 24] : Fin 5 → ℕ) b →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ a = b := by decide
  rcases hne i j hcard with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · exact h01 hrel
  · exact h01 ((conjSetoid 4).iseqv.symm hrel)
  · exact hij rfl

private lemma s4_inv_sq_of_sq_zero (x : Perm (Fin 4))
    (hx20 : (x ^ 2) 0 = 0) (hx0 : x 0 ≠ 0) : x ^ 2 = 1 := by
  let y0 := x 0
  have hxy0 : x y0 = 0 := by
    simpa [y0, sq, Perm.mul_apply] using hx20
  ext i
  by_cases hi0 : i = 0
  · subst hi0; exact congrArg Fin.val hx20
  · by_cases hiy : i = y0
    · subst hiy
      change ((x ^ 2) (x 0)).val = (x 0).val
      rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hx20]
    · by_cases hfix : x i = i
      · change (x (x i)).val = i.val
        rw [hfix, hfix]
      · have hxi0 : x i ≠ 0 := fun e => hiy (x.injective (e.trans hxy0.symm))
        have hxiy : x i ≠ y0 := fun e => hi0 (x.injective e)
        have hx20' : x (x i) ≠ 0 := fun e => hxiy (x.injective (e.trans hxy0.symm))
        have hx2y : x (x i) ≠ y0 := fun e => hxi0 (x.injective e)
        have hx2x : x (x i) ≠ x i := fun e => hfix (x.injective e)
        have heq : x (x i) = i := by
          have ha : ∀ a b c d : Fin 4, a ≠ 0 → a ≠ b → a ≠ c → b ≠ 0 → c ≠ 0 → c ≠ b →
              d ≠ 0 → d ≠ b → d ≠ c → a = d := by
            intro a b c d
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
          exact ha (x (x i)) y0 (x i) i hx20' hx2y hx2x hx0 hxi0 hxiy hi0 hiy (Ne.symm hfix)
        exact congrArg Fin.val heq

private lemma s4_four_cycle_conj (x : Perm (Fin 4)) (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) :
    ∃ g : Perm (Fin 4), MulAut.conj g x = s4_c4 := by
  have hdiff : ∀ i j : Fin 4, (x ^ i.val) 0 = (x ^ j.val) 0 → i = j := by
    suffices h : ∀ a b : ℕ, a < b → b < 4 → (x ^ a) 0 ≠ (x ^ b) 0 by
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd hij.symm (h i.val j.val hlt j.isLt).symm
      · exact Fin.ext heq
      · exact absurd hij (h j.val i.val hgt i.isLt).symm
    intro a b hab hb4 heq
    have hdvd_pow : (x ^ (b - a)) 0 = 0 := by
      have hmul : (x ^ a)⁻¹ * x ^ b = x ^ (b - a) := by
        have hba : a + (b - a) = b := Nat.add_sub_of_le hab.le
        conv_lhs => rw [← hba, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
      have h1 := congrArg (fun z : Fin 4 => (x ^ a)⁻¹ z) heq
      change ((x ^ a)⁻¹ * x ^ a) 0 = ((x ^ a)⁻¹ * x ^ b) 0 at h1
      rw [inv_mul_cancel, Perm.one_apply, hmul] at h1
      exact h1.symm
    have hx_fix : x 0 = 0 ∨ (x ^ 2) 0 = 0 := by
      have hd0 : 0 < b - a := by omega
      have hd4 : b - a < 4 := by omega
      interval_cases hba : (b - a)
      · exact Or.inl hdvd_pow
      · exact Or.inr hdvd_pow
      · left
        have h1 : (x * x ^ 3) 0 = 0 := by rw [← pow_succ', h4]; rfl
        rw [Perm.mul_apply, hdvd_pow] at h1
        exact h1
    rcases hx_fix with hx0 | hx20
    · have hx_sub : ∀ k : ℕ, (x ^ k) 0 = 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hx0]
      let x' : Perm {i : Fin 4 // i ≠ 0} :=
        { toFun := fun ⟨i, hi⟩ => ⟨x i, fun h0 => hi (x.injective (h0.trans hx0.symm))⟩
          invFun := fun ⟨i, hi⟩ => ⟨x⁻¹ i, fun h0 => hi (by
            have := congrArg x h0
            simpa [hx0] using this)⟩
          left_inv := fun ⟨i, hi⟩ => Subtype.ext (x.left_inv i)
          right_inv := fun ⟨i, hi⟩ => Subtype.ext (x.right_inv i) }
      have hx'6 : x' ^ 6 = 1 := by
        have hcard : Fintype.card (Perm {i : Fin 4 // i ≠ 0}) = 6 := by
          rw [Fintype.card_perm]
          have hc3 : Fintype.card {i : Fin 4 // i ≠ 0} = 3 := by decide
          rw [hc3]; decide
        rw [← hcard]
        exact pow_card_eq_one
      have hx6 : x ^ 6 = 1 := by
        ext i
        by_cases hi : i = 0
        · subst hi; exact congrArg Fin.val (hx_sub 6)
        · have hcoe : ∀ m : ℕ, (x ^ m) i = ((x' ^ m) ⟨i, hi⟩).1 := by
            intro m
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ', Perm.mul_apply, ih, pow_succ' x' m, Perm.mul_apply]
              rfl
          rw [hcoe 6, hx'6]; rfl
      apply h2
      have h8 : x ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, h4, one_pow]
      rw [show 8 = 6 + 2 by decide, pow_add, hx6, one_mul] at h8
      exact h8
    · by_cases hx0 : x 0 = 0
      · have hx_sub : ∀ k : ℕ, (x ^ k) 0 = 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hx0]
        let x' : Perm {i : Fin 4 // i ≠ 0} :=
          { toFun := fun ⟨i, hi⟩ => ⟨x i, fun h0 => hi (x.injective (h0.trans hx0.symm))⟩
            invFun := fun ⟨i, hi⟩ => ⟨x⁻¹ i, fun h0 => hi (by
              have := congrArg x h0
              simpa [hx0] using this)⟩
            left_inv := fun ⟨i, hi⟩ => Subtype.ext (x.left_inv i)
            right_inv := fun ⟨i, hi⟩ => Subtype.ext (x.right_inv i) }
        have hx'6 : x' ^ 6 = 1 := by
          have hcard : Fintype.card (Perm {i : Fin 4 // i ≠ 0}) = 6 := by
            rw [Fintype.card_perm]
            have hc3 : Fintype.card {i : Fin 4 // i ≠ 0} = 3 := by decide
            rw [hc3]; decide
          rw [← hcard]
          exact pow_card_eq_one
        have hx6 : x ^ 6 = 1 := by
          ext i
          by_cases hi : i = 0
          · subst hi; exact congrArg Fin.val (hx_sub 6)
          · have hcoe : ∀ m : ℕ, (x ^ m) i = ((x' ^ m) ⟨i, hi⟩).1 := by
              intro m
              induction m with
              | zero => rfl
              | succ m ih =>
                rw [pow_succ', Perm.mul_apply, ih, pow_succ' x' m, Perm.mul_apply]
                rfl
            rw [hcoe 6, hx'6]; rfl
        apply h2
        have h8 : x ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, h4, one_pow]
        rw [show 8 = 6 + 2 by decide, pow_add, hx6, one_mul] at h8
        exact h8
      · exact h2 (s4_inv_sq_of_sq_zero x hx20 hx0)
  have hbij : Function.Bijective (fun i : Fin 4 => (x ^ i.val) 0) :=
    Finite.injective_iff_bijective.mp hdiff
  let e : Perm (Fin 4) := Equiv.ofBijective _ hbij
  refine ⟨e⁻¹, ?_⟩
  ext i
  rw [MulAut.conj_apply]
  have hs4 : ∀ j : Fin 4, s4_c4 j = j + 1 := by decide
  rw [hs4, Perm.mul_apply, Perm.mul_apply]
  change ((e⁻¹) (x (e i))).val = (i + 1).val
  have heq : (e⁻¹) (x (e i)) = i + 1 := by
    change e.symm (x (e i)) = i + 1
    rw [Equiv.symm_apply_eq]
    change x ((x ^ i.val) 0) = (x ^ (i + 1).val) 0
    rw [← Perm.mul_apply, ← pow_succ']
    have hmod : i.val + 1 = (i + 1).val ∨ (i.val + 1 = 4 ∧ (i + 1).val = 0) := by
      fin_cases i <;> decide
    rcases hmod with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2, h4]; rfl
  rw [heq]

private lemma s4_involution_classify (x : Perm (Fin 4)) (h2 : x ^ 2 = 1) (hx : x ∉ G4_V4_sub) :
    ∃ a b : Fin 4, a ≠ b ∧ x = swap a b := by
  change ¬ (x = 1 ∨ x = s4_v1 ∨ x = s4_v2 ∨ x = s4_v1 * s4_v2) at hx
  decide +revert

private lemma a_four_eq : a 4 = 5 := by
  apply a_eq_five_of_reps G4_reps G4_reps_diff
  intro H
  have hdvd : Nat.card H.1 ∣ 24 := by
    have h := Subgroup.card_subgroup_dvd_card H.1
    rw [Nat.card_perm, Nat.card_fin] at h
    exact h
  have hmul := card_eq_n_mul_stab H
  have hpos : 0 < Nat.card H.1 := Nat.card_pos
  have h4dvd : 4 ∣ Nat.card H.1 := ⟨_, hmul⟩
  have hcases : Nat.card H.1 = 4 ∨ Nat.card H.1 = 8 ∨ Nat.card H.1 = 12 ∨ Nat.card H.1 = 24 := by
    obtain ⟨k, hk⟩ := h4dvd
    rw [hk] at hdvd hpos
    have hk6 : k ∣ 6 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdvd
    have hkle : k ≤ 6 := Nat.le_of_dvd (by omega) hk6
    interval_cases k
    · exfalso; omega
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exfalso; revert hk6; decide
    · exfalso; revert hk6; decide
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  rcases hcases with h4 | h8 | h12 | h24
  · by_cases hsq : ∀ x ∈ H.1, x ^ 2 = 1
    · refine ⟨1, ⟨1, ?_⟩⟩
      change H.1.map (MulAut.conj (1 : Perm (Fin 4)) : Perm (Fin 4) →* Perm (Fin 4)) = G4_V4_sub
      rw [map_conj_one]
      have hle : H.1 ≤ G4_V4_sub := by
        intro x hx
        by_contra hnot
        obtain ⟨a, b, hab, rfl⟩ := s4_involution_classify x (hsq x hx) hnot
        have hex : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
        obtain ⟨c, hca, hcb⟩ := hex
        obtain ⟨y, hy, hyac⟩ := H.2 a c
        have hy2 : y ^ 2 = 1 := hsq y hy
        have hyca : y c = a := by
          have := congrArg (fun f : Perm (Fin 4) => f a) hy2
          simpa [sq, Perm.mul_apply, hyac] using this
        have hxy2 : (swap a b * y) ^ 2 = 1 := hsq _ (H.1.mul_mem hx hy)
        have hxy_a : (swap a b * y) a = c := by
          simp [Perm.mul_apply, hyac, swap_apply_of_ne_of_ne hca hcb]
        have hxy_c : (swap a b * y) c = b := by
          simp [Perm.mul_apply, hyca, swap_apply_left]
        have hbad : ((swap a b * y) ^ 2) a = b := by
          simp [sq, Perm.mul_apply, hxy_a, hxy_c]
        rw [hxy2] at hbad
        exact hab (by simpa using hbad)
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [h4, G4_V4_card])
    · push Not at hsq
      obtain ⟨x, hx, hx2⟩ := hsq
      have hx4 : x ^ 4 = 1 := by
        have hord : orderOf (⟨x, hx⟩ : H.1) ∣ Nat.card H.1 := orderOf_dvd_natCard _
        rw [h4] at hord
        have hp : (⟨x, hx⟩ : H.1) ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
        exact congrArg Subtype.val hp
      obtain ⟨g, hgx⟩ := s4_four_cycle_conj x hx4 hx2
      refine ⟨0, ⟨g, ?_⟩⟩
      change H.1.map (MulAut.conj g : Perm (Fin 4) →* Perm (Fin 4)) = G4_C4_sub
      have hle : G4_C4_sub ≤ H.1.map (MulAut.conj g : Perm (Fin 4) →* Perm (Fin 4)) := by
        rw [G4_C4_sub, Subgroup.zpowers_le, ← hgx]
        exact Subgroup.mem_map_of_mem _ hx
      exact (Subgroup.eq_of_le_of_card_ge hle (by rw [card_conj_eq, h4, G4_C4_card])).symm
  · have hP : IsPGroup 2 H.1 := IsPGroup.of_card (by rw [h8]; decide : Nat.card H.1 = 2 ^ 3)
    have hQ : IsPGroup 2 G4_D4_sub := IsPGroup.of_card (by rw [G4_D4_card]; decide : Nat.card G4_D4_sub = 2 ^ 3)
    have hIdxP : H.1.index = 3 := by
      have hm := H.1.card_mul_index
      rw [h8, Nat.card_perm, Nat.card_fin] at hm
      have h24 : (4 : ℕ).factorial = 24 := by decide
      rw [h24] at hm
      omega
    have hIdxQ : G4_D4_sub.index = 3 := by
      have hm := G4_D4_sub.card_mul_index
      rw [G4_D4_card, Nat.card_perm, Nat.card_fin] at hm
      have h24 : (4 : ℕ).factorial = 24 := by decide
      rw [h24] at hm
      omega
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let P : Sylow 2 (Perm (Fin 4)) := hP.toSylow (by rw [hIdxP]; decide)
    let Q : Sylow 2 (Perm (Fin 4)) := hQ.toSylow (by rw [hIdxQ]; decide)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Perm (Fin 4)) P Q
    refine ⟨2, ⟨g, ?_⟩⟩
    change H.1.map (MulAut.conj g : Perm (Fin 4) →* Perm (Fin 4)) = G4_D4_sub
    ext y
    have hy : y ∈ ((Q : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) ↔
        y ∈ ((g • P : Sylow 2 (Perm (Fin 4))) : Set (Perm (Fin 4))) := by
      rw [hg]; rfl
    change y ∈ G4_D4_sub ↔ y ∈ ((g • P : Sylow 2 (Perm (Fin 4))) : Set (Perm (Fin 4))) at hy
    rw [Sylow.coe_smul, Set.mem_smul_set] at hy
    rw [Subgroup.mem_map]
    exact hy.symm
  · refine ⟨3, ⟨1, ?_⟩⟩
    have hidx : H.1.index = 2 := by
      have hm := H.1.card_mul_index
      rw [h12, Nat.card_perm, Nat.card_fin] at hm
      have h24 : (4 : ℕ).factorial = 24 := by decide
      rw [h24] at hm
      omega
    change H.1.map (MulAut.conj (1 : Perm (Fin 4)) : Perm (Fin 4) →* Perm (Fin 4)) = alternatingGroup (Fin 4)
    rw [map_conj_one]
    exact Perm.eq_alternatingGroup_of_index_eq_two hidx
  · refine ⟨4, ⟨1, ?_⟩⟩
    have htop : H.1 = ⊤ := Subgroup.eq_top_of_card_eq H.1 (by
      rw [h24, Nat.card_perm, Nat.card_fin]; decide)
    change H.1.map (MulAut.conj (1 : Perm (Fin 4)) : Perm (Fin 4) →* Perm (Fin 4)) = ⊤
    rw [map_conj_one, htop]

/-! ### Degree 5: `a 5 = 5` -/

private def s5_c5 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
private def s5_tau : Perm (Fin 5) := swap 1 4 * swap 2 3
private def s5_rho : Perm (Fin 5) := swap 1 2 * swap 2 4 * swap 4 3
private def s5_c012 : Perm (Fin 5) := swap 0 1 * swap 1 2

private lemma s5_c5_pow5 : s5_c5 ^ 5 = 1 := by decide
private lemma s5_tau_sq : s5_tau ^ 2 = 1 := by decide
private lemma s5_rho_pow4 : s5_rho ^ 4 = 1 := by decide
private lemma s5_tau_conj : s5_tau * s5_c5 = s5_c5 ^ 4 * s5_tau := by decide
private lemma s5_rho_conj : s5_rho * s5_c5 = s5_c5 ^ 2 * s5_rho := by decide
private lemma s5_c5_even : s5_c5 ∈ alternatingGroup (Fin 5) := by
  rw [Perm.mem_alternatingGroup]; decide
private lemma s5_c012_even : s5_c012 ∈ alternatingGroup (Fin 5) := by
  rw [Perm.mem_alternatingGroup]; decide

private lemma s5_order_c5 : orderOf s5_c5 = 5 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨s5_c5_pow5, fun m hm0 hm5 => ?_⟩
  interval_cases m <;> decide

private lemma s5_c5_pow_apply0 (k : ℕ) : ((s5_c5 ^ k) 0).val = k % 5 := by
  have hk : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  have hmod : s5_c5 ^ k = s5_c5 ^ (k % 5) := by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, s5_c5_pow5, one_pow, one_mul]
  rw [hmod]
  rcases hk with h | h | h | h | h <;> rw [h] <;> decide

private def K5_C5_sub : Subgroup (Perm (Fin 5)) := Subgroup.zpowers s5_c5

private lemma K5_C5_trans : TransitiveSubgroup 5 K5_C5_sub := by
  intro x y
  have h0 : ∀ z : Fin 5, ∃ h ∈ K5_C5_sub, h 0 = z := by
    intro z
    exact ⟨s5_c5 ^ z.val, K5_C5_sub.pow_mem (Subgroup.mem_zpowers s5_c5) z.val, by
      ext; rw [s5_c5_pow_apply0, Nat.mod_eq_of_lt z.isLt]⟩
  obtain ⟨hx, hxM, hx0⟩ := h0 x
  obtain ⟨hy, hyM, hy0⟩ := h0 y
  exact ⟨hy * hx⁻¹, K5_C5_sub.mul_mem hyM (K5_C5_sub.inv_mem hxM), by
    simp [Perm.mul_apply, ← hx0, hy0]⟩

private lemma K5_C5_card : Nat.card K5_C5_sub = 5 := by
  rw [K5_C5_sub, Nat.card_zpowers, s5_order_c5]

private lemma s5_tau_mul_pow (a : ℕ) : s5_tau * s5_c5 ^ a = s5_c5 ^ (4 * a) * s5_tau := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      s5_tau * s5_c5 ^ (a + 1) = (s5_tau * s5_c5 ^ a) * s5_c5 := by rw [pow_succ, mul_assoc]
      _ = s5_c5 ^ (4 * a) * (s5_tau * s5_c5) := by rw [ih, mul_assoc]
      _ = s5_c5 ^ (4 * a) * (s5_c5 ^ 4 * s5_tau) := by rw [s5_tau_conj]
      _ = s5_c5 ^ (4 * (a + 1)) * s5_tau := by
        rw [← mul_assoc, ← pow_add, show 4 * a + 4 = 4 * (a + 1) by ring]

private lemma s5_c5_mod (k : ℕ) : s5_c5 ^ k = s5_c5 ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, s5_c5_pow5, one_pow, one_mul]

private lemma s5_rho_mod (k : ℕ) : s5_rho ^ k = s5_rho ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, s5_rho_pow4, one_pow, one_mul]

private def K5_D5_sub : Subgroup (Perm (Fin 5)) where
  carrier := {x | ∃ (a : Fin 5) (b : Fin 2), x = s5_c5 ^ a.val * s5_tau ^ b.val}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    fin_cases b1
    · refine ⟨a1 + a2, b2, ?_⟩
      simp only [pow_zero, mul_one, ← mul_assoc, ← pow_add]
      rw [s5_c5_mod]
      have ha : (a1.val + a2.val) % 5 = (a1 + a2).val := rfl
      rw [ha]
    · refine ⟨a1 + (4 : Fin 5) * a2, 1 + b2, ?_⟩
      simp only [pow_one]
      have hmid : (s5_c5 ^ a1.val * s5_tau) * (s5_c5 ^ a2.val * s5_tau ^ b2.val) =
          s5_c5 ^ (a1.val + 4 * a2.val) * s5_tau ^ (1 + b2.val) := by
        calc
          s5_c5 ^ a1.val * s5_tau * (s5_c5 ^ a2.val * s5_tau ^ b2.val)
            = s5_c5 ^ a1.val * (s5_tau * s5_c5 ^ a2.val) * s5_tau ^ b2.val := by simp only [mul_assoc]
          _ = s5_c5 ^ a1.val * (s5_c5 ^ (4 * a2.val) * s5_tau) * s5_tau ^ b2.val := by rw [s5_tau_mul_pow]
          _ = (s5_c5 ^ a1.val * s5_c5 ^ (4 * a2.val)) * (s5_tau * s5_tau ^ b2.val) := by simp only [mul_assoc]
          _ = s5_c5 ^ (a1.val + 4 * a2.val) * s5_tau ^ (1 + b2.val) := by
              rw [← pow_add, ← pow_succ', show 1 + b2.val = b2.val + 1 by omega]
      rw [hmid, s5_c5_mod]
      have ha : (a1.val + 4 * a2.val) % 5 = (a1 + (4 : Fin 5) * a2).val := by
        fin_cases a1 <;> fin_cases a2 <;> decide
      have hb : s5_tau ^ (1 + b2.val) = s5_tau ^ (1 + b2).val := by
        fin_cases b2 <;> simp [s5_tau_sq]
      rw [ha, hb]
  inv_mem' := by
    rintro x ⟨a, b, rfl⟩
    fin_cases b
    · refine ⟨-a, 0, ?_⟩
      simp only [Fin.val_zero, pow_zero, mul_one]
      rw [inv_eq_iff_mul_eq_one, ← pow_add]
      have h : a.val + (-a).val = 0 ∨ a.val + (-a).val = 5 := by
        fin_cases a <;> decide
      rcases h with h | h <;> rw [h] <;> simp [s5_c5_pow5]
    · refine ⟨(4 : Fin 5) * (-a), 1, ?_⟩
      simp only [Fin.val_one, pow_one]
      rw [inv_eq_iff_mul_eq_one]
      have h1 : s5_c5 ^ a.val * s5_tau * (s5_c5 ^ ((4 : Fin 5) * (-a)).val * s5_tau) =
          s5_c5 ^ (a.val + 4 * ((4 : Fin 5) * (-a)).val) * s5_tau ^ 2 := by
        calc
          s5_c5 ^ a.val * s5_tau * (s5_c5 ^ ((4 : Fin 5) * (-a)).val * s5_tau)
            = s5_c5 ^ a.val * (s5_tau * s5_c5 ^ ((4 : Fin 5) * (-a)).val) * s5_tau := by simp only [mul_assoc]
          _ = s5_c5 ^ a.val * (s5_c5 ^ (4 * ((4 : Fin 5) * (-a)).val) * s5_tau) * s5_tau := by rw [s5_tau_mul_pow]
          _ = (s5_c5 ^ a.val * s5_c5 ^ (4 * ((4 : Fin 5) * (-a)).val)) * (s5_tau * s5_tau) := by simp only [mul_assoc]
          _ = s5_c5 ^ (a.val + 4 * ((4 : Fin 5) * (-a)).val) * s5_tau ^ 2 := by rw [← pow_add, ← pow_two]
      rw [h1, s5_tau_sq, mul_one]
      have hdiv : 5 ∣ a.val + 4 * ((4 : Fin 5) * (-a)).val := by
        fin_cases a <;> decide
      obtain ⟨k, hk⟩ := hdiv
      rw [hk, pow_mul, s5_c5_pow5, one_pow]

private lemma K5_D5_trans : TransitiveSubgroup 5 K5_D5_sub := by
  intro x y
  have hsub : K5_C5_sub ≤ K5_D5_sub := by
    rw [K5_C5_sub, Subgroup.zpowers_le]
    exact ⟨1, 0, by simp⟩
  exact let ⟨h, hh, hxy⟩ := K5_C5_trans x y; ⟨h, hsub hh, hxy⟩

private lemma K5_D5_card : Nat.card K5_D5_sub = 10 := by
  let f : Fin 5 × Fin 2 → K5_D5_sub := fun ⟨a, b⟩ => ⟨s5_c5 ^ a.val * s5_tau ^ b.val, ⟨a, b, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      have heq : s5_c5 ^ a1.val * s5_tau ^ b1.val = s5_c5 ^ a2.val * s5_tau ^ b2.val :=
        congrArg Subtype.val h
      have h0 : ((s5_c5 ^ a1.val * s5_tau ^ b1.val) 0).val =
          ((s5_c5 ^ a2.val * s5_tau ^ b2.val) 0).val :=
        congrArg (fun g : Perm (Fin 5) => (g 0).val) heq
      have htau0 (b : Fin 2) : (s5_tau ^ b.val) 0 = 0 := by fin_cases b <;> decide
      simp only [Perm.mul_apply, htau0, s5_c5_pow_apply0] at h0
      have ha : a1 = a2 := by
        ext
        simpa [Nat.mod_eq_of_lt a1.isLt, Nat.mod_eq_of_lt a2.isLt] using h0
      subst ha
      have htb := mul_left_cancel heq
      have hb : b1 = b2 := by
        fin_cases b1 <;> fin_cases b2 <;> first | rfl | (exfalso; revert htb; decide)
      rw [hb]
    · rintro ⟨x, a, b, rfl⟩
      exact ⟨⟨a, b⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private lemma s5_rho_mul_pow (a : ℕ) : s5_rho * s5_c5 ^ a = s5_c5 ^ (2 * a) * s5_rho := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      s5_rho * s5_c5 ^ (a + 1) = (s5_rho * s5_c5 ^ a) * s5_c5 := by rw [pow_succ, mul_assoc]
      _ = s5_c5 ^ (2 * a) * (s5_rho * s5_c5) := by rw [ih, mul_assoc]
      _ = s5_c5 ^ (2 * a) * (s5_c5 ^ 2 * s5_rho) := by rw [s5_rho_conj]
      _ = s5_c5 ^ (2 * (a + 1)) * s5_rho := by
        rw [← mul_assoc, ← pow_add, show 2 * a + 2 = 2 * (a + 1) by ring]

private lemma s5_rho_pow_mul_pow (b a : ℕ) :
    s5_rho ^ b * s5_c5 ^ a = s5_c5 ^ (2 ^ b * a) * s5_rho ^ b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    calc
      s5_rho ^ (b + 1) * s5_c5 ^ a = s5_rho ^ b * (s5_rho * s5_c5 ^ a) := by rw [pow_succ, mul_assoc]
      _ = s5_rho ^ b * (s5_c5 ^ (2 * a) * s5_rho) := by rw [s5_rho_mul_pow]
      _ = (s5_rho ^ b * s5_c5 ^ (2 * a)) * s5_rho := by rw [← mul_assoc]
      _ = s5_c5 ^ (2 ^ b * (2 * a)) * s5_rho ^ b * s5_rho := by rw [ih]
      _ = s5_c5 ^ (2 ^ (b + 1) * a) * s5_rho ^ (b + 1) := by
        rw [mul_assoc, ← pow_succ, show 2 ^ b * (2 * a) = 2 ^ (b + 1) * a by ring]

private def K5_F20_sub : Subgroup (Perm (Fin 5)) where
  carrier := {x | ∃ (a : Fin 5) (b : Fin 4), x = s5_c5 ^ a.val * s5_rho ^ b.val}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    let c : Fin 5 := ⟨(2 ^ b1.val) % 5, Nat.mod_lt _ (by decide)⟩
    refine ⟨a1 + c * a2, b1 + b2, ?_⟩
    have hmid : (s5_c5 ^ a1.val * s5_rho ^ b1.val) * (s5_c5 ^ a2.val * s5_rho ^ b2.val) =
        s5_c5 ^ (a1.val + 2 ^ b1.val * a2.val) * s5_rho ^ (b1.val + b2.val) := by
      calc
        s5_c5 ^ a1.val * s5_rho ^ b1.val * (s5_c5 ^ a2.val * s5_rho ^ b2.val)
          = s5_c5 ^ a1.val * (s5_rho ^ b1.val * s5_c5 ^ a2.val) * s5_rho ^ b2.val := by simp only [mul_assoc]
        _ = s5_c5 ^ a1.val * (s5_c5 ^ (2 ^ b1.val * a2.val) * s5_rho ^ b1.val) * s5_rho ^ b2.val := by
            rw [s5_rho_pow_mul_pow]
        _ = (s5_c5 ^ a1.val * s5_c5 ^ (2 ^ b1.val * a2.val)) * (s5_rho ^ b1.val * s5_rho ^ b2.val) := by
            simp only [mul_assoc]
        _ = s5_c5 ^ (a1.val + 2 ^ b1.val * a2.val) * s5_rho ^ (b1.val + b2.val) := by
            rw [← pow_add, ← pow_add]
    rw [hmid, s5_c5_mod, s5_rho_mod]
    have ha : (a1.val + 2 ^ b1.val * a2.val) % 5 = (a1 + c * a2).val := by
      dsimp [c]
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> decide
    have hb : (b1.val + b2.val) % 4 = (b1 + b2).val := rfl
    rw [ha, hb]
  inv_mem' := by
    rintro x ⟨a, b, rfl⟩
    let c : Fin 5 := ⟨(2 ^ (-b).val) % 5, Nat.mod_lt _ (by decide)⟩
    refine ⟨-(c * a), -b, ?_⟩
    rw [inv_eq_iff_mul_eq_one]
    have h1 : s5_c5 ^ a.val * s5_rho ^ b.val *
        (s5_c5 ^ (-(c * a)).val * s5_rho ^ (-b).val) =
        s5_c5 ^ (a.val + 2 ^ b.val * (-(c * a)).val) * s5_rho ^ (b.val + (-b).val) := by
      calc
        s5_c5 ^ a.val * s5_rho ^ b.val * (s5_c5 ^ (-(c * a)).val * s5_rho ^ (-b).val)
          = s5_c5 ^ a.val * (s5_rho ^ b.val * s5_c5 ^ (-(c * a)).val) * s5_rho ^ (-b).val := by
              simp only [mul_assoc]
        _ = s5_c5 ^ a.val * (s5_c5 ^ (2 ^ b.val * (-(c * a)).val) * s5_rho ^ b.val) * s5_rho ^ (-b).val := by
              rw [s5_rho_pow_mul_pow]
        _ = (s5_c5 ^ a.val * s5_c5 ^ (2 ^ b.val * (-(c * a)).val)) * (s5_rho ^ b.val * s5_rho ^ (-b).val) := by
              simp only [mul_assoc]
        _ = s5_c5 ^ (a.val + 2 ^ b.val * (-(c * a)).val) * s5_rho ^ (b.val + (-b).val) := by
              rw [← pow_add, ← pow_add]
    rw [h1]
    have hb : 4 ∣ b.val + (-b).val := by fin_cases b <;> decide
    obtain ⟨kb, hkb⟩ := hb
    rw [hkb, pow_mul, s5_rho_pow4, one_pow, mul_one]
    have ha : 5 ∣ a.val + 2 ^ b.val * (-(c * a)).val := by
      dsimp [c]
      fin_cases a <;> fin_cases b <;> decide
    obtain ⟨ka, hka⟩ := ha
    rw [hka, pow_mul, s5_c5_pow5, one_pow]

private lemma K5_F20_trans : TransitiveSubgroup 5 K5_F20_sub := by
  intro x y
  have hsub : K5_C5_sub ≤ K5_F20_sub := by
    rw [K5_C5_sub, Subgroup.zpowers_le]
    exact ⟨1, 0, by simp⟩
  exact let ⟨h, hh, hxy⟩ := K5_C5_trans x y; ⟨h, hsub hh, hxy⟩

private lemma K5_F20_card : Nat.card K5_F20_sub = 20 := by
  let f : Fin 5 × Fin 4 → K5_F20_sub := fun ⟨a, b⟩ => ⟨s5_c5 ^ a.val * s5_rho ^ b.val, ⟨a, b, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      have heq : s5_c5 ^ a1.val * s5_rho ^ b1.val = s5_c5 ^ a2.val * s5_rho ^ b2.val :=
        congrArg Subtype.val h
      have h0 : ((s5_c5 ^ a1.val * s5_rho ^ b1.val) 0).val =
          ((s5_c5 ^ a2.val * s5_rho ^ b2.val) 0).val :=
        congrArg (fun g : Perm (Fin 5) => (g 0).val) heq
      have hrho0 (b : Fin 4) : (s5_rho ^ b.val) 0 = 0 := by fin_cases b <;> decide
      simp only [Perm.mul_apply, hrho0, s5_c5_pow_apply0] at h0
      have ha : a1 = a2 := by
        ext
        simpa [Nat.mod_eq_of_lt a1.isLt, Nat.mod_eq_of_lt a2.isLt] using h0
      subst ha
      have hrb := mul_left_cancel heq
      have hb : b1 = b2 := by
        fin_cases b1 <;> fin_cases b2 <;> first | rfl | (exfalso; revert hrb; decide)
      rw [hb]
    · rintro ⟨x, a, b, rfl⟩
      exact ⟨⟨a, b⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private lemma K5_A5_trans : TransitiveSubgroup 5 (alternatingGroup (Fin 5)) := by
  intro x y
  have hsub : K5_C5_sub ≤ alternatingGroup (Fin 5) := by
    rw [K5_C5_sub, Subgroup.zpowers_le]
    exact s5_c5_even
  exact let ⟨h, hh, hxy⟩ := K5_C5_trans x y; ⟨h, hsub hh, hxy⟩

private lemma K5_A5_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have hm := (alternatingGroup (Fin 5)).card_mul_index
  rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hm
  have h120 : Nat.factorial 5 = 120 := by decide
  omega

private lemma K5_S5_trans : TransitiveSubgroup 5 (⊤ : Subgroup (Perm (Fin 5))) := by
  intro x y; exact ⟨swap x y, trivial, swap_apply_left x y⟩

private lemma K5_S5_card : Nat.card (⊤ : Subgroup (Perm (Fin 5))) = 120 := by
  rw [Nat.card_congr (Subgroup.topEquiv.toEquiv), Nat.card_perm, Nat.card_fin]
  decide

private def K5_reps : Fin 5 → T 5 :=
  ![⟨K5_C5_sub, K5_C5_trans⟩,
    ⟨K5_D5_sub, K5_D5_trans⟩,
    ⟨K5_F20_sub, K5_F20_trans⟩,
    ⟨alternatingGroup (Fin 5), K5_A5_trans⟩,
    ⟨⊤, K5_S5_trans⟩]

private lemma K5_reps_card (i : Fin 5) :
    Nat.card (K5_reps i).1 = (![5, 10, 20, 60, 120] : Fin 5 → ℕ) i := by
  fin_cases i
  · exact K5_C5_card
  · exact K5_D5_card
  · exact K5_F20_card
  · exact K5_A5_card
  · exact K5_S5_card

private lemma K5_reps_diff : ∀ i j : Fin 5, i ≠ j → ¬ conjRel 5 (K5_reps i) (K5_reps j) := by
  intro i j hij hrel
  have hcard := card_eq_of_conjRel hrel
  rw [K5_reps_card i, K5_reps_card j] at hcard
  have hne : ∀ a b : Fin 5, (![5, 10, 20, 60, 120] : Fin 5 → ℕ) a = (![5, 10, 20, 60, 120] : Fin 5 → ℕ) b → a = b := by
    decide
  exact hij (hne i j hcard)

private lemma s5_five_cycle_conj (x : Perm (Fin 5)) (hord : orderOf x = 5) :
    ∃ g : Perm (Fin 5), MulAut.conj g x = s5_c5 := by
  have hx5 : x ^ 5 = 1 := by
    calc
      x ^ 5 = x ^ orderOf x := by rw [hord]
      _ = 1 := pow_orderOf_eq_one x
  have hdiff : ∀ i j : Fin 5, (x ^ i.val) 0 = (x ^ j.val) 0 → i = j := by
    suffices h : ∀ a b : ℕ, a < b → b < 5 → (x ^ a) 0 ≠ (x ^ b) 0 by
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd hij.symm (h i.val j.val hlt j.isLt).symm
      · exact Fin.ext heq
      · exact absurd hij (h j.val i.val hgt i.isLt).symm
    intro a b hab hb5 heq
    have hdvd_pow : (x ^ (b - a)) 0 = 0 := by
      have hmul : (x ^ a)⁻¹ * x ^ b = x ^ (b - a) := by
        have hba : a + (b - a) = b := Nat.add_sub_of_le hab.le
        conv_lhs => rw [← hba, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
      have h1 := congrArg (fun z : Fin 5 => (x ^ a)⁻¹ z) heq
      change ((x ^ a)⁻¹ * x ^ a) 0 = ((x ^ a)⁻¹ * x ^ b) 0 at h1
      rw [inv_mul_cancel, Perm.one_apply, hmul] at h1
      exact h1.symm
    have hpow_fix : ∀ k : ℕ, (x ^ ((b - a) * k)) 0 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, Perm.mul_apply, hdvd_pow, ih]
    have hx_fix : x 0 = 0 := by
      have hex : ∃ k : ℕ, k < 5 ∧ ((b - a) * k) % 5 = 1 := by
        have hd0 : 0 < b - a := by omega
        have hd5 : b - a < 5 := by omega
        interval_cases (b - a)
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨4, by decide, by decide⟩
      obtain ⟨k, _, hk⟩ := hex
      have hmod : x ^ ((b - a) * k) = x := by
        conv_lhs => rw [← Nat.div_add_mod ((b - a) * k) 5, pow_add, pow_mul, hx5, one_pow, one_mul, hk, pow_one]
      simpa [hmod] using hpow_fix k
    have hx_sub : ∀ k : ℕ, (x ^ k) 0 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hx_fix]
    let x' : Perm {i : Fin 5 // i ≠ 0} :=
      { toFun := fun ⟨i, hi⟩ => ⟨x i, fun h0 => hi (x.injective (h0.trans hx_fix.symm))⟩
        invFun := fun ⟨i, hi⟩ => ⟨x⁻¹ i, fun h0 => hi (by
          have := congrArg x h0
          simpa [hx_fix] using this)⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext (x.left_inv i)
        right_inv := fun ⟨i, hi⟩ => Subtype.ext (x.right_inv i) }
    have hx'24 : x' ^ 24 = 1 := by
      have hcard : Fintype.card (Perm {i : Fin 5 // i ≠ 0}) = 24 := by
        rw [Fintype.card_perm]
        have hc4 : Fintype.card {i : Fin 5 // i ≠ 0} = 4 := by decide
        rw [hc4]; decide
      rw [← hcard]
      exact pow_card_eq_one
    have hx24 : x ^ 24 = 1 := by
      ext i
      by_cases hi : i = 0
      · subst hi
        exact congrArg Fin.val (hx_sub 24)
      · have hcoe : ∀ m : ℕ, (x ^ m) i = ((x' ^ m) ⟨i, hi⟩).1 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply, ih, pow_succ' x' m, Perm.mul_apply]
            rfl
        rw [hcoe 24, hx'24]
        rfl
    have hx1 : x = 1 := by
      have h25 : x ^ 25 = 1 := by
        rw [show 25 = 5 * 5 by decide, pow_mul, hx5, one_pow]
      rw [show 25 = 24 + 1 by decide, pow_add, hx24, one_mul, pow_one] at h25
      exact h25
    rw [hx1, orderOf_one] at hord
    omega
  have hbij : Function.Bijective (fun i : Fin 5 => (x ^ i.val) 0) :=
    Finite.injective_iff_bijective.mp hdiff
  let e : Perm (Fin 5) := Equiv.ofBijective _ hbij
  refine ⟨e⁻¹, ?_⟩
  ext i
  rw [MulAut.conj_apply]
  have hs5 : ∀ j : Fin 5, s5_c5 j = j + 1 := by decide
  rw [hs5, Perm.mul_apply, Perm.mul_apply]
  change ((e⁻¹) (x (e i))).val = (i + 1).val
  have heq : (e⁻¹) (x (e i)) = i + 1 := by
    change e.symm (x (e i)) = i + 1
    rw [Equiv.symm_apply_eq]
    change x ((x ^ i.val) 0) = (x ^ (i + 1).val) 0
    rw [← Perm.mul_apply, ← pow_succ']
    have hmod : i.val + 1 = (i + 1).val ∨ (i.val + 1 = 5 ∧ (i + 1).val = 0) := by
      fin_cases i <;> decide
    rcases hmod with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2, hx5]; rfl
  rw [heq]

private def liftFin4 (p : Perm (Fin 4)) : Perm (Fin 5) where
  toFun i := if h : i = 0 then 0 else (p (i.pred h)).succ
  invFun i := if h : i = 0 then 0 else (p⁻¹ (i.pred h)).succ
  left_inv i := by
    by_cases h : i = 0
    · simp [h]
    · simp [h, Fin.succ_ne_zero]
  right_inv i := by
    by_cases h : i = 0
    · simp [h]
    · simp [h, Fin.succ_ne_zero]

private def restrictFin4 (h : Perm (Fin 5)) (h0 : h 0 = 0) : Perm (Fin 4) where
  toFun i := (h i.succ).pred (fun e => Fin.succ_ne_zero i (h.injective (e.trans h0.symm)))
  invFun i := (h⁻¹ i.succ).pred (fun e => by
    have := congrArg h e
    rw [show h (h⁻¹ i.succ) = i.succ from h.apply_symm_apply i.succ, h0] at this
    exact Fin.succ_ne_zero i this)
  left_inv i := by
    apply Fin.succ_injective
    rw [Fin.succ_pred, Fin.succ_pred]
    exact h.left_inv i.succ
  right_inv i := by
    apply Fin.succ_injective
    rw [Fin.succ_pred, Fin.succ_pred]
    exact h.right_inv i.succ

private lemma lift_restrictFin4 (h : Perm (Fin 5)) (h0 : h 0 = 0) :
    liftFin4 (restrictFin4 h h0) = h := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [liftFin4, h0]
  · simp [liftFin4, restrictFin4, hi]

private lemma liftFin4_cases (p : Perm (Fin 4))
    (h1 : liftFin4 p ≠ 1) (ht : liftFin4 p ≠ s5_tau)
    (hr : liftFin4 p ≠ s5_rho) (hri : liftFin4 p ≠ s5_rho⁻¹) :
    liftFin4 p = swap 3 4 ∨
    liftFin4 p = swap 2 3 ∨
    liftFin4 p = swap 2 3 * swap 3 4 ∨
    liftFin4 p = swap 2 4 * swap 4 3 ∨
    liftFin4 p = swap 2 4 ∨
    liftFin4 p = swap 1 2 ∨
    liftFin4 p = swap 1 2 * swap 3 4 ∨
    liftFin4 p = swap 1 2 * swap 2 3 ∨
    liftFin4 p = swap 1 2 * swap 2 3 * swap 3 4 ∨
    liftFin4 p = swap 1 2 * swap 2 4 ∨
    liftFin4 p = swap 1 3 * swap 3 2 ∨
    liftFin4 p = swap 1 3 ∨
    liftFin4 p = swap 1 3 * swap 3 4 ∨
    liftFin4 p = swap 1 3 * swap 2 4 ∨
    liftFin4 p = swap 1 3 * swap 3 2 * swap 2 4 ∨
    liftFin4 p = swap 1 4 * swap 4 3 * swap 3 2 ∨
    liftFin4 p = swap 1 4 * swap 4 2 ∨
    liftFin4 p = swap 1 4 * swap 4 3 ∨
    liftFin4 p = swap 1 4 ∨
    liftFin4 p = swap 1 4 * swap 4 2 * swap 2 3 := by
  decide +revert

private lemma s5_stab_cases (h : Perm (Fin 5)) (h0 : h 0 = 0)
    (h1 : h ≠ 1) (ht : h ≠ s5_tau) (hr : h ≠ s5_rho) (hri : h ≠ s5_rho⁻¹) :
    h = swap 3 4 ∨
    h = swap 2 3 ∨
    h = swap 2 3 * swap 3 4 ∨
    h = swap 2 4 * swap 4 3 ∨
    h = swap 2 4 ∨
    h = swap 1 2 ∨
    h = swap 1 2 * swap 3 4 ∨
    h = swap 1 2 * swap 2 3 ∨
    h = swap 1 2 * swap 2 3 * swap 3 4 ∨
    h = swap 1 2 * swap 2 4 ∨
    h = swap 1 3 * swap 3 2 ∨
    h = swap 1 3 ∨
    h = swap 1 3 * swap 3 4 ∨
    h = swap 1 3 * swap 2 4 ∨
    h = swap 1 3 * swap 3 2 * swap 2 4 ∨
    h = swap 1 4 * swap 4 3 * swap 3 2 ∨
    h = swap 1 4 * swap 4 2 ∨
    h = swap 1 4 * swap 4 3 ∨
    h = swap 1 4 ∨
    h = swap 1 4 * swap 4 2 * swap 2 3 := by
  have he := lift_restrictFin4 h h0
  have hc := liftFin4_cases (restrictFin4 h h0) (he.symm ▸ h1) (he.symm ▸ ht)
    (he.symm ▸ hr) (he.symm ▸ hri)
  rwa [he] at hc

private lemma s5_stab_c012_of_not_f20 (h : Perm (Fin 5)) (h0 : h 0 = 0)
    (h1 : h ≠ 1) (ht : h ≠ s5_tau) (hr : h ≠ s5_rho) (hri : h ≠ s5_rho⁻¹) :
    s5_c012 ∈ Subgroup.closure ({s5_c5, h} : Set (Perm (Fin 5))) := by
  have hs : s5_c5 ∈ Subgroup.closure ({s5_c5, h} : Set (Perm (Fin 5))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hh : h ∈ Subgroup.closure ({s5_c5, h} : Set (Perm (Fin 5))) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hsi : s5_c5⁻¹ ∈ Subgroup.closure ({s5_c5, h} : Set (Perm (Fin 5))) :=
    Subgroup.inv_mem _ hs
  have hhi : h⁻¹ ∈ Subgroup.closure ({s5_c5, h} : Set (Perm (Fin 5))) :=
    Subgroup.inv_mem _ hh
  rcases s5_stab_cases h h0 h1 ht hr hri with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show s5_c012 = s5_c5 * (swap 3 4) * s5_c5⁻¹ * (swap 3 4) * s5_c5 by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hh) hsi) hh) hs
  · rw [show s5_c012 = s5_c5 * s5_c5 * (swap 2 3) * s5_c5⁻¹ * (swap 2 3) by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hs) hh) hsi) hh
  · rw [show s5_c012 = s5_c5 * (swap 2 3 * swap 3 4)⁻¹ by decide]
    exact Subgroup.mul_mem _ hs hhi
  · rw [show s5_c012 = s5_c5 * (swap 2 4 * swap 4 3) by decide]
    exact Subgroup.mul_mem _ hs hh
  · rw [show s5_c012 = (swap 2 4) * s5_c5⁻¹ * (swap 2 4) * s5_c5⁻¹ by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hsi) hh) hsi
  · rw [show s5_c012 = s5_c5⁻¹ * (swap 1 2) * s5_c5 * (swap 1 2) by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hsi hh) hs) hh
  · rw [show s5_c012 = s5_c5 * s5_c5 * (swap 1 2 * swap 3 4) * s5_c5⁻¹ * s5_c5⁻¹ * (swap 1 2 * swap 3 4) by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hs) hh) hsi) hsi) hh
  · rw [show s5_c012 = s5_c5⁻¹ * (swap 1 2 * swap 2 3) * s5_c5 by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hsi hh) hs
  · rw [show s5_c012 = (swap 1 2 * swap 2 3 * swap 3 4) * s5_c5 * (swap 1 2 * swap 2 3 * swap 3 4)⁻¹ * s5_c5⁻¹ by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hs) hhi) hsi
  · rw [show s5_c012 = (swap 1 2 * swap 2 4) * s5_c5 * s5_c5 * (swap 1 2 * swap 2 4) * s5_c5 by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hs) hs) hh) hs
  · rw [show s5_c012 = s5_c5⁻¹ * (swap 1 3 * swap 3 2)⁻¹ * s5_c5 by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hsi hhi) hs
  · rw [show s5_c012 = (swap 1 3) * s5_c5 * (swap 1 3) * s5_c5 * s5_c5 by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hs) hh) hs) hs
  · rw [show s5_c012 = (swap 1 3 * swap 3 4)⁻¹ * s5_c5⁻¹ * s5_c5⁻¹ * (swap 1 3 * swap 3 4)⁻¹ by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hhi hsi) hsi) hhi
  · rw [show s5_c012 = (swap 1 3 * swap 2 4) * s5_c5⁻¹ * s5_c5⁻¹ by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hsi) hsi
  · rw [show s5_c012 = s5_c5⁻¹ * (swap 1 3 * swap 3 2 * swap 2 4)⁻¹ * s5_c5⁻¹ * (swap 1 3 * swap 3 2 * swap 2 4) by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hsi hhi) hsi) hh
  · rw [show s5_c012 = (swap 1 4 * swap 4 3 * swap 3 2) * (swap 1 4 * swap 4 3 * swap 3 2) * s5_c5⁻¹ * s5_c5⁻¹ by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hh) hsi) hsi
  · rw [show s5_c012 = (swap 1 4 * swap 4 2)⁻¹ * s5_c5 * s5_c5 * (swap 1 4 * swap 4 2)⁻¹ * s5_c5 by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hhi hs) hs) hhi) hs
  · rw [show s5_c012 = (swap 1 4 * swap 4 3) * s5_c5⁻¹ * s5_c5⁻¹ * (swap 1 4 * swap 4 3) by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hsi) hsi) hh
  · rw [show s5_c012 = s5_c5 * s5_c5 * (swap 1 4) * s5_c5 * (swap 1 4) by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hs) hh) hs) hh
  · rw [show s5_c012 = s5_c5⁻¹ * (swap 1 4 * swap 4 2 * swap 2 3) * s5_c5⁻¹ * (swap 1 4 * swap 4 2 * swap 2 3)⁻¹ by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hsi hh) hsi) hhi

private lemma s5_alt_le_closure_c5_c012 :
    alternatingGroup (Fin 5) ≤ Subgroup.closure ({s5_c5, s5_c012} : Set (Perm (Fin 5))) := by
  let K := Subgroup.closure ({s5_c5, s5_c012} : Set (Perm (Fin 5))) ⊓ alternatingGroup (Fin 5)
  have hK_le : K ≤ alternatingGroup (Fin 5) := inf_le_right
  have hs5 : s5_c5 ∈ K := ⟨Subgroup.subset_closure (Set.mem_insert _ _), s5_c5_even⟩
  have hc012 : s5_c012 ∈ K :=
    ⟨Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)), s5_c012_even⟩
  have hK_trans : TransitiveSubgroup 5 K := by
    intro x y
    have hsub : K5_C5_sub ≤ K := by rw [K5_C5_sub, Subgroup.zpowers_le]; exact hs5
    exact let ⟨h, hh, hxy⟩ := K5_C5_trans x y; ⟨h, hsub hh, hxy⟩
  have hmul := card_eq_n_mul_stab ⟨K, hK_trans⟩
  let S := MulAction.stabilizer K (0 : Fin 5)
  let w1 : Perm (Fin 5) := 1
  let w2 : Perm (Fin 5) := s5_c5 * s5_c012 * s5_c5⁻¹
  let w3 : Perm (Fin 5) := w2 * w2
  let w4 : Perm (Fin 5) := s5_c5 * w2 * s5_c5⁻¹
  let w5 : Perm (Fin 5) := w4 * w4
  let w6 : Perm (Fin 5) := w2 * w4
  let w7 : Perm (Fin 5) := w4 * w2
  have hw1 : w1 ∈ K := K.one_mem
  have hw2 : w2 ∈ K := K.mul_mem (K.mul_mem hs5 hc012) (K.inv_mem hs5)
  have hw3 : w3 ∈ K := K.mul_mem hw2 hw2
  have hw4 : w4 ∈ K := K.mul_mem (K.mul_mem hs5 hw2) (K.inv_mem hs5)
  have hw5 : w5 ∈ K := K.mul_mem hw4 hw4
  have hw6 : w6 ∈ K := K.mul_mem hw2 hw4
  have hw7 : w7 ∈ K := K.mul_mem hw4 hw2
  have h01 : w1 0 = 0 := rfl
  have h02 : w2 0 = 0 := by dsimp [w2]; decide
  have h03 : w3 0 = 0 := by dsimp [w3, w2]; decide
  have h04 : w4 0 = 0 := by dsimp [w4, w2]; decide
  have h05 : w5 0 = 0 := by dsimp [w5, w4, w2]; decide
  have h06 : w6 0 = 0 := by dsimp [w6, w4, w2]; decide
  have h07 : w7 0 = 0 := by dsimp [w7, w4, w2]; decide
  let ws : Fin 7 → S := ![
    ⟨⟨w1, hw1⟩, h01⟩,
    ⟨⟨w2, hw2⟩, h02⟩,
    ⟨⟨w3, hw3⟩, h03⟩,
    ⟨⟨w4, hw4⟩, h04⟩,
    ⟨⟨w5, hw5⟩, h05⟩,
    ⟨⟨w6, hw6⟩, h06⟩,
    ⟨⟨w7, hw7⟩, h07⟩]
  have hinj : Function.Injective ws := by
    intro i j hij
    have hval : ((ws i : S) : Perm (Fin 5)) = ((ws j : S) : Perm (Fin 5)) :=
      congrArg (fun z : S => (z.1 : Perm (Fin 5))) hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; revert hval; dsimp [ws, w1, w2, w3, w4, w5, w6, w7]; decide)
  have h7le : 7 ≤ Nat.card S := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective ws hinj
  have h35le : 35 ≤ Nat.card K := by
    have hmul' : Nat.card K = 5 * Nat.card S := hmul
    omega
  have hdvd60 : Nat.card K ∣ 60 := by
    simpa only [K5_A5_card] using Subgroup.card_dvd_of_le hK_le
  have hK60 : Nat.card K = 60 := by
    have h5dvd : 5 ∣ Nat.card K := by
      have hmul' : Nat.card K = 5 * Nat.card S := hmul
      exact ⟨Nat.card S, hmul'⟩
    obtain ⟨k, hk⟩ := h5dvd
    rw [hk] at hdvd60 h35le
    have hk12 : k ∣ 12 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hdvd60
    have hkle : k ≤ 12 := Nat.le_of_dvd (by decide) hk12
    have hk_eq : k = 12 := by
      interval_cases k <;> simp_all
    omega
  have hKA5 : K = alternatingGroup (Fin 5) :=
    Subgroup.eq_of_le_of_card_ge hK_le (by rw [hK60, K5_A5_card])
  rw [← hKA5]
  exact inf_le_left

private lemma a_five_eq : a 5 = 5 := by
  classical
  apply a_eq_five_of_reps K5_reps K5_reps_diff
  intro H
  have hmul := card_eq_n_mul_stab H
  have h5dvd : 5 ∣ Nat.card H.1 := ⟨_, hmul⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fintype H.1 := Fintype.ofFinite H.1
  have h5fintype : 5 ∣ Fintype.card H.1 := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨⟨x, hx⟩, hord⟩ := exists_prime_orderOf_dvd_card 5 h5fintype
  have hord' : orderOf x = 5 :=
    (orderOf_injective H.1.subtype Subtype.coe_injective ⟨x, hx⟩).trans hord
  obtain ⟨g, hgx⟩ := s5_five_cycle_conj x hord'
  let H' : T 5 := ⟨H.1.map (MulAut.conj g : Perm (Fin 5) →* Perm (Fin 5)), conj_transitive H g⟩
  have hc5 : s5_c5 ∈ H'.1 := hgx ▸ Subgroup.mem_map_of_mem _ hx
  by_cases hex : ∃ h ∈ H'.1, h 0 = 0 ∧ h ≠ 1 ∧ h ≠ s5_tau ∧ h ≠ s5_rho ∧ h ≠ s5_rho⁻¹
  · obtain ⟨h, hh, hh0, hh1, hht, hhr, hhri⟩ := hex
    have hc012 : s5_c012 ∈ H'.1 := by
      have hsub : Subgroup.closure ({s5_c5, h} : Set (Perm (Fin 5))) ≤ H'.1 := by
        rw [Subgroup.closure_le]
        exact Set.insert_subset_iff.mpr ⟨hc5, Set.singleton_subset_iff.mpr hh⟩
      exact hsub (s5_stab_c012_of_not_f20 h hh0 hh1 hht hhr hhri)
    have hA5 : alternatingGroup (Fin 5) ≤ H'.1 := by
      have hsub : Subgroup.closure ({s5_c5, s5_c012} : Set (Perm (Fin 5))) ≤ H'.1 := by
        rw [Subgroup.closure_le]
        exact Set.insert_subset_iff.mpr ⟨hc5, Set.singleton_subset_iff.mpr hc012⟩
      exact s5_alt_le_closure_c5_c012.trans hsub
    have h60dvd : 60 ∣ Nat.card H'.1 := by
      simpa only [K5_A5_card] using Subgroup.card_dvd_of_le hA5
    have h120dvd : Nat.card H'.1 ∣ 120 := by
      have h := Subgroup.card_subgroup_dvd_card H'.1
      rwa [Nat.card_perm, Nat.card_fin] at h
    have hpos : 0 < Nat.card H'.1 := Nat.card_pos
    have hcases : Nat.card H'.1 = 60 ∨ Nat.card H'.1 = 120 := by
      obtain ⟨k, hk⟩ := h60dvd
      rw [hk] at h120dvd hpos
      have hk2 : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 60) h120dvd
      have hkle : k ≤ 2 := Nat.le_of_dvd (by decide) hk2
      interval_cases k
      · exfalso; omega
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases hcases with h60 | h120
    · refine ⟨3, ⟨g, ?_⟩⟩
      change H'.1 = alternatingGroup (Fin 5)
      exact (Subgroup.eq_of_le_of_card_ge hA5 (by rw [h60, K5_A5_card])).symm
    · refine ⟨4, ⟨g, ?_⟩⟩
      change H'.1 = ⊤
      exact Subgroup.eq_top_of_card_eq H'.1 (by rw [h120, Nat.card_perm, Nat.card_fin]; decide)
  · push Not at hex
    have hstab : ∀ h ∈ H'.1, h 0 = 0 → h = 1 ∨ h = s5_tau ∨ h = s5_rho ∨ h = s5_rho⁻¹ := by
      intro h hh hh0
      by_cases h1 : h = 1
      · exact Or.inl h1
      by_cases ht : h = s5_tau
      · exact Or.inr (Or.inl ht)
      by_cases hr : h = s5_rho
      · exact Or.inr (Or.inr (Or.inl hr))
      exact Or.inr (Or.inr (Or.inr (hex h hh hh0 h1 ht hr)))
    have hmul' := card_eq_n_mul_stab H'
    by_cases hrho : s5_rho ∈ H'.1 ∨ s5_rho⁻¹ ∈ H'.1
    · have hrho_mem : s5_rho ∈ H'.1 := by
        rcases hrho with hr | hr
        · exact hr
        · simpa using H'.1.inv_mem hr
      have hF20 : K5_F20_sub ≤ H'.1 := by
        rintro y ⟨a, b, rfl⟩
        exact H'.1.mul_mem (H'.1.pow_mem hc5 a.val) (H'.1.pow_mem hrho_mem b.val)
      let f : MulAction.stabilizer H'.1 (0 : Fin 5) → Fin 4 := fun x =>
        if (x.1 : Perm (Fin 5)) = 1 then 0
        else if (x.1 : Perm (Fin 5)) = s5_tau then 1
        else if (x.1 : Perm (Fin 5)) = s5_rho then 2 else 3
      have hinj : Function.Injective f := by
        intro x y hxy
        have hx0 := hstab x.1.1 x.1.2 x.2
        have hy0 := hstab y.1.1 y.1.2 y.2
        have hne : (1 : Perm (Fin 5)) ≠ s5_tau ∧ (1 : Perm (Fin 5)) ≠ s5_rho ∧
            (1 : Perm (Fin 5)) ≠ s5_rho⁻¹ ∧ s5_tau ≠ s5_rho ∧ s5_tau ≠ s5_rho⁻¹ ∧
            s5_rho ≠ s5_rho⁻¹ := by decide
        rcases hx0 with hx' | hx' | hx' | hx' <;> rcases hy0 with hy' | hy' | hy' | hy' <;>
          simp only [f, hx', hy', ↓reduceIte] at hxy ⊢
        all_goals first
          | exact Subtype.ext (Subtype.ext (hx'.trans hy'.symm))
          | (exfalso; revert hxy; simp [hne.1.symm, hne.2.1.symm, hne.2.2.1.symm,
              hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm])
      have hcard_le : Nat.card (MulAction.stabilizer H'.1 (0 : Fin 5)) ≤ 4 := by
        simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hinj
      refine ⟨2, ⟨g, ?_⟩⟩
      change H'.1 = K5_F20_sub
      exact (Subgroup.eq_of_le_of_card_ge hF20 (by rw [K5_F20_card, hmul']; omega)).symm
    · push Not at hrho
      by_cases htau : s5_tau ∈ H'.1
      · have hD5 : K5_D5_sub ≤ H'.1 := by
          rintro y ⟨a, b, rfl⟩
          exact H'.1.mul_mem (H'.1.pow_mem hc5 a.val) (H'.1.pow_mem htau b.val)
        let f : MulAction.stabilizer H'.1 (0 : Fin 5) → Fin 2 := fun x =>
          if (x.1 : Perm (Fin 5)) = 1 then 0 else 1
        have hinj : Function.Injective f := by
          intro x y hxy
          have hx0 : (x.1 : Perm (Fin 5)) = 1 ∨ (x.1 : Perm (Fin 5)) = s5_tau := by
            rcases hstab x.1.1 x.1.2 x.2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (h ▸ x.1.2) hrho.1
            · exact absurd (h ▸ x.1.2) hrho.2
          have hy0 : (y.1 : Perm (Fin 5)) = 1 ∨ (y.1 : Perm (Fin 5)) = s5_tau := by
            rcases hstab y.1.1 y.1.2 y.2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (h ▸ y.1.2) hrho.1
            · exact absurd (h ▸ y.1.2) hrho.2
          have hne : (1 : Perm (Fin 5)) ≠ s5_tau := by decide
          rcases hx0 with hx' | hx' <;> rcases hy0 with hy' | hy' <;>
            simp only [f, hx', hy', ↓reduceIte, hne.symm] at hxy ⊢
          all_goals first
            | exact Subtype.ext (Subtype.ext (hx'.trans hy'.symm))
            | cases hxy
        have hcard_le : Nat.card (MulAction.stabilizer H'.1 (0 : Fin 5)) ≤ 2 := by
          simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hinj
        refine ⟨1, ⟨g, ?_⟩⟩
        change H'.1 = K5_D5_sub
        exact (Subgroup.eq_of_le_of_card_ge hD5 (by rw [K5_D5_card, hmul']; omega)).symm
      · have hC5 : K5_C5_sub ≤ H'.1 := by
          rw [K5_C5_sub, Subgroup.zpowers_le]
          exact hc5
        have hsub : Subsingleton (MulAction.stabilizer H'.1 (0 : Fin 5)) := by
          refine ⟨fun x y => ?_⟩
          have h1 (z : MulAction.stabilizer H'.1 (0 : Fin 5)) : (z.1 : Perm (Fin 5)) = 1 := by
            rcases hstab z.1.1 z.1.2 z.2 with h | h | h | h
            · exact h
            · exact absurd (h ▸ z.1.2) htau
            · exact absurd (h ▸ z.1.2) hrho.1
            · exact absurd (h ▸ z.1.2) hrho.2
          exact Subtype.ext (Subtype.ext ((h1 x).trans (h1 y).symm))
        have hcard_le : Nat.card (MulAction.stabilizer H'.1 (0 : Fin 5)) ≤ 1 := by
          let f : MulAction.stabilizer H'.1 (0 : Fin 5) → Fin 1 := fun _ => 0
          have hinj : Function.Injective f := fun x y _ => hsub.elim x y
          simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hinj
        refine ⟨0, ⟨g, ?_⟩⟩
        change H'.1 = K5_C5_sub
        exact (Subgroup.eq_of_le_of_card_ge hC5 (by rw [K5_C5_card, hmul']; omega)).symm

theorem OMA.solution : OMA.R_oeis_a002106_R1.H1 :=
  ⟨a_four_eq, a_five_eq⟩
