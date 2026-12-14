import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1

/-!
# Doubling the Larger Side of a Heart-Triangle Chain

We prove `OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1.H3`:
given a 209-vertex positively curved spherical map `G` with a closed orbit `C` of
marked heart-triangle darts, every dart in `C` sits between two `[3,3,5,7]`-triangles
forming an even-length cycle of `k` diamonds joined at `k` degree-4 bow-tie tips.
Deleting the `k` heart edges and splitting each tip into two degree-2 vertices raises
the combinatorial Euler characteristic `V - E + F` from `2` to `4`, forcing the cut
map to disconnect into two spherical halves of sizes summing to `209 + k` (odd).
Doubling the strictly larger half with reversed orientation shifted by one step along
the necklace yields a simple positively curved spherical map on `m ≥ 210` vertices
that is neither a prism nor an antiprism.
-/

namespace PosCurvDouble

open Classical
open Finset
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

section EulerInequality

variable {α : Type*} [Fintype α]

private noncomputable def cycleCount (π : Equiv.Perm α) : ℕ :=
  Nat.card (Quot π.SameCycle)

omit [Fintype α] in
private lemma sameCycle_of_quot_eq {π : Equiv.Perm α} {x y : α}
    (h : Quot.mk π.SameCycle x = Quot.mk π.SameCycle y) : π.SameCycle x y := by
  have h1 := Quot.eq.mp h
  clear h
  induction h1 with
  | rel _ _ hr => exact hr
  | refl _ => exact Equiv.Perm.SameCycle.refl π _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma exists_pos_pow_eq_of_sameCycle {π : Equiv.Perm α} {a b : α}
    (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
  obtain ⟨z, rfl⟩ := h
  have hord : 0 < orderOf π := orderOf_pos π
  let m : ℕ := Int.toNat (z % (orderOf π : ℤ) + (orderOf π : ℤ))
  have hm_pos : 0 < m := by
    have h0 : 0 ≤ z % (orderOf π : ℤ) := Int.emod_nonneg z (by omega)
    dsimp only [m]; omega
  refine ⟨m, hm_pos, ?_⟩
  have hcast : (m : ℤ) = z % (orderOf π : ℤ) + (orderOf π : ℤ) := by
    dsimp only [m]
    have h0 : 0 ≤ z % (orderOf π : ℤ) := Int.emod_nonneg z (by omega)
    omega
  rw [← zpow_natCast, hcast, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  have hdiv : z = (orderOf π : ℤ) * (z / (orderOf π : ℤ)) + z % (orderOf π : ℤ) :=
    (Int.mul_ediv_add_emod z (orderOf π : ℤ)).symm
  conv_rhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

private lemma sameCycle_iff_exists_nat_pow {π : Equiv.Perm α} {a b : α} :
    π.SameCycle a b ↔ ∃ k : ℕ, (π ^ k) a = b := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq_of_sameCycle h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩

private lemma sameCycle_of_closed {π : Equiv.Perm α} {S : Set α}
    (hclosed : ∀ x ∈ S, π x ∈ S) {a x : α} (ha : a ∈ S) (h : π.SameCycle a x) : x ∈ S := by
  obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
  clear h
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hclosed _ ih

private lemma swap_mul_sameCycle_split [DecidableEq α] {π : Equiv.Perm α} {a b : α} (hab : a ≠ b)
    (hcyc : π.SameCycle a b) :
    let π' := Equiv.swap a b * π
    ¬ π'.SameCycle a b ∧
    (∀ x, π.SameCycle a x ↔ π'.SameCycle a x ∨ π'.SameCycle b x) ∧
    (∀ x y, ¬ π.SameCycle a x → (π'.SameCycle x y ↔ π.SameCycle x y)) := by
  intro π'
  have hex1 : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := exists_pos_pow_eq_of_sameCycle hcyc
  have hex2 : ∃ k : ℕ, 0 < k ∧ (π ^ k) b = a := exists_pos_pow_eq_of_sameCycle hcyc.symm
  let n1 := Nat.find hex1
  let n2 := Nat.find hex2
  have hn1_pos : 0 < n1 := (Nat.find_spec hex1).1
  have hn1_eq : (π ^ n1) a = b := (Nat.find_spec hex1).2
  have hn1_min : ∀ k, 0 < k → k < n1 → (π ^ k) a ≠ b := fun k hk1 hk2 h =>
    Nat.find_min hex1 hk2 ⟨hk1, h⟩
  have hn2_pos : 0 < n2 := (Nat.find_spec hex2).1
  have hn2_eq : (π ^ n2) b = a := (Nat.find_spec hex2).2
  have hn2_min : ∀ k, 0 < k → k < n2 → (π ^ k) b ≠ a := fun k hk1 hk2 h =>
    Nat.find_min hex2 hk2 ⟨hk1, h⟩
  have ha_ne_a : ∀ i, 0 < i → i < n1 → (π ^ i) a ≠ a := by
    intro i hi1 hi2 heq
    have h1 : (π ^ (n1 - i)) a = b := by
      have : (π ^ (n1 - i)) ((π ^ i) a) = (π ^ n1) a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hi2.le]
      rw [heq] at this
      exact this.trans hn1_eq
    exact hn1_min (n1 - i) (by omega) (by omega) h1
  have hb_ne_b : ∀ j, 0 < j → j < n2 → (π ^ j) b ≠ b := by
    intro j hj1 hj2 heq
    have h1 : (π ^ (n2 - j)) b = a := by
      have : (π ^ (n2 - j)) ((π ^ j) b) = (π ^ n2) b := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hj2.le]
      rw [heq] at this
      exact this.trans hn2_eq
    exact hn2_min (n2 - j) (by omega) (by omega) h1
  let Sa : Set α := {x | ∃ i < n1, (π ^ i) a = x}
  let Sb : Set α := {x | ∃ j < n2, (π ^ j) b = x}
  have ha_Sa : a ∈ Sa := ⟨0, hn1_pos, rfl⟩
  have hb_Sb : b ∈ Sb := ⟨0, hn2_pos, rfl⟩
  have hdisj : Disjoint Sa Sb := by
    rw [Set.disjoint_left]
    rintro x ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at heq
      by_cases hj0 : j = 0
      · subst hj0; exact hab (by simpa using heq.symm)
      · exact hn2_min j (by omega) hj heq
    · by_cases hj0 : j = 0
      · subst hj0
        exact hn1_min i (by omega) hi (by simpa using heq.symm)
      · by_cases hij : i ≤ j
        · have : (π ^ (j - i)) b = a := by
            apply (π ^ i).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
            exact heq
          by_cases hji : j = i
          · subst hji; exact hab (by simpa using this.symm)
          · exact hn2_min (j - i) (by omega) (by omega) this
        · have : (π ^ (i - j)) a = b := by
            apply (π ^ j).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ i)]
            exact heq.symm
          exact hn1_min (i - j) (by omega) (by omega) this
  have hSa_step : ∀ i < n1, π' ((π ^ i) a) = if i + 1 < n1 then (π ^ (i + 1)) a else a := by
    intro i hi
    dsimp only [π']
    have hstep : π ((π ^ i) a) = (π ^ (i + 1)) a := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [Equiv.Perm.mul_apply, hstep]
    by_cases hlt : i + 1 < n1
    · rw [if_pos hlt]
      have hne_a : (π ^ (i + 1)) a ≠ a := ha_ne_a (i + 1) (by omega) hlt
      have hne_b : (π ^ (i + 1)) a ≠ b := hn1_min (i + 1) (by omega) hlt
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
    · rw [if_neg hlt]
      have heq : i + 1 = n1 := by omega
      rw [heq, hn1_eq, Equiv.swap_apply_right]
  have hSb_step : ∀ j < n2, π' ((π ^ j) b) = if j + 1 < n2 then (π ^ (j + 1)) b else b := by
    intro j hj
    dsimp only [π']
    have hstep : π ((π ^ j) b) = (π ^ (j + 1)) b := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [Equiv.Perm.mul_apply, hstep]
    by_cases hlt : j + 1 < n2
    · rw [if_pos hlt]
      have hne_a : (π ^ (j + 1)) b ≠ a := hn2_min (j + 1) (by omega) hlt
      have hne_b : (π ^ (j + 1)) b ≠ b := hb_ne_b (j + 1) (by omega) hlt
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
    · rw [if_neg hlt]
      have heq : j + 1 = n2 := by omega
      rw [heq, hn2_eq, Equiv.swap_apply_left]
  have hSa_closed : ∀ x ∈ Sa, π' x ∈ Sa := by
    rintro x ⟨i, hi, rfl⟩
    rw [hSa_step i hi]
    split_ifs with hlt
    · exact ⟨i + 1, hlt, rfl⟩
    · exact ha_Sa
  have hSb_closed : ∀ x ∈ Sb, π' x ∈ Sb := by
    rintro x ⟨j, hj, rfl⟩
    rw [hSb_step j hj]
    split_ifs with hlt
    · exact ⟨j + 1, hlt, rfl⟩
    · exact hb_Sb
  have hSa_pow : ∀ i < n1, (π' ^ i) a = (π ^ i) a := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hSa_step i (by omega), if_pos hi]
  have hSb_pow : ∀ j < n2, (π' ^ j) b = (π ^ j) b := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hSb_step j (by omega), if_pos hj]
  have hSa_iff : ∀ x, π'.SameCycle a x ↔ x ∈ Sa := by
    intro x
    constructor
    · exact sameCycle_of_closed hSa_closed ha_Sa
    · rintro ⟨i, hi, rfl⟩
      exact sameCycle_iff_exists_nat_pow.mpr ⟨i, hSa_pow i hi⟩
  have hSb_iff : ∀ x, π'.SameCycle b x ↔ x ∈ Sb := by
    intro x
    constructor
    · exact sameCycle_of_closed hSb_closed hb_Sb
    · rintro ⟨j, hj, rfl⟩
      exact sameCycle_iff_exists_nat_pow.mpr ⟨j, hSb_pow j hj⟩
  have hnot_ab : ¬ π'.SameCycle a b := by
    rw [hSa_iff]
    exact Set.disjoint_right.mp hdisj hb_Sb
  have hunion_closed : ∀ x ∈ Sa ∪ Sb, π x ∈ Sa ∪ Sb := by
    rintro x (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · have hstep : π ((π ^ i) a) = (π ^ (i + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      by_cases hlt : i + 1 < n1
      · exact Or.inl ⟨i + 1, hlt, rfl⟩
      · have heq : i + 1 = n1 := by omega
        rw [heq, hn1_eq]; exact Or.inr hb_Sb
    · have hstep : π ((π ^ j) b) = (π ^ (j + 1)) b := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      by_cases hlt : j + 1 < n2
      · exact Or.inr ⟨j + 1, hlt, rfl⟩
      · have heq : j + 1 = n2 := by omega
        rw [heq, hn2_eq]; exact Or.inl ha_Sa
  have hunion_iff : ∀ x, π.SameCycle a x ↔ x ∈ Sa ∪ Sb := by
    intro x
    constructor
    · exact sameCycle_of_closed hunion_closed (Or.inl ha_Sa)
    · rintro (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩)
      · exact sameCycle_iff_exists_nat_pow.mpr ⟨i, rfl⟩
      · exact hcyc.trans (sameCycle_iff_exists_nat_pow.mpr ⟨j, rfl⟩)
  have hsplit : ∀ x, π.SameCycle a x ↔ π'.SameCycle a x ∨ π'.SameCycle b x := by
    intro x
    rw [hunion_iff, hSa_iff, hSb_iff]
    rfl
  have hout : ∀ x, ¬ π.SameCycle a x → π' x = π x := by
    intro x hx
    dsimp only [π']
    rw [Equiv.Perm.mul_apply]
    have hna : π x ≠ a := fun h => hx (sameCycle_iff_exists_nat_pow.mpr ⟨1, by simpa using h⟩).symm
    have hnb : π x ≠ b := fun h => hx (hcyc.trans (sameCycle_iff_exists_nat_pow.mpr ⟨1, by simpa using h⟩).symm)
    exact Equiv.swap_apply_of_ne_of_ne hna hnb
  have hout_pow : ∀ x, ¬ π.SameCycle a x → ∀ k : ℕ, (π' ^ k) x = (π ^ k) x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      apply hout
      intro hax
      exact hx (hax.trans (sameCycle_iff_exists_nat_pow.mpr ⟨k, rfl⟩).symm)
  refine ⟨hnot_ab, hsplit, fun x y hx => ?_⟩
  simp only [sameCycle_iff_exists_nat_pow, hout_pow x hx]

private lemma cycleCount_swap_mul_of_sameCycle [DecidableEq α] {π : Equiv.Perm α} {a b : α}
    (hab : a ≠ b) (hcyc : π.SameCycle a b) :
    cycleCount (Equiv.swap a b * π) = cycleCount π + 1 := by
  let π' := Equiv.swap a b * π
  obtain ⟨hnot_ab, hsplit, hout⟩ := swap_mul_sameCycle_split hab hcyc
  have hsame_imp : ∀ x y, π'.SameCycle x y → π.SameCycle x y := by
    intro x y hxy
    by_cases hx : π.SameCycle a x
    · rcases (hsplit x).mp hx with hax | hbx
      · exact hx.symm.trans ((hsplit y).mpr (Or.inl (hax.trans hxy)))
      · exact hx.symm.trans ((hsplit y).mpr (Or.inr (hbx.trans hxy)))
    · exact (hout x y hx).mp hxy
  let proj : Quot π'.SameCycle → Quot π.SameCycle :=
    Quot.lift (fun x => Quot.mk π.SameCycle x) (fun _ _ h => Quot.sound (hsame_imp _ _ h))
  let target : Quot π'.SameCycle := Quot.mk π'.SameCycle b
  let e : Quot π'.SameCycle ≃ Option (Quot π.SameCycle) :=
    { toFun := fun q => if q = target then none else some (proj q)
      invFun := fun o => match o with
        | none => target
        | some q =>
          q.lift (fun x => if π.SameCycle a x then Quot.mk π'.SameCycle a else Quot.mk π'.SameCycle x)
            (fun x y hxy => by
              by_cases hx : π.SameCycle a x
              · have hy : π.SameCycle a y := hx.trans hxy
                rw [if_pos hx, if_pos hy]
              · have hy : ¬ π.SameCycle a y := fun h => hx (h.trans hxy.symm)
                rw [if_neg hx, if_neg hy]
                exact Quot.sound ((hout x y hx).mpr hxy))
      left_inv := by
        intro q
        refine Quot.inductionOn q fun x => ?_
        by_cases hqt : Quot.mk π'.SameCycle x = target
        · simp [hqt]
        · dsimp only
          rw [if_neg hqt]
          change (if π.SameCycle a x then Quot.mk π'.SameCycle a else Quot.mk π'.SameCycle x) =
            Quot.mk π'.SameCycle x
          by_cases hx : π.SameCycle a x
          · rw [if_pos hx]
            rcases (hsplit x).mp hx with hax | hbx
            · exact Quot.sound hax
            · exact absurd (Quot.sound hbx.symm) hqt
          · rw [if_neg hx]
      right_inv := by
        rintro (rfl | q)
        · simp
        · refine Quot.inductionOn q fun x => ?_
          dsimp only
          by_cases hx : π.SameCycle a x
          · rw [if_pos hx]
            have hne : Quot.mk π'.SameCycle a ≠ target :=
              fun heq => hnot_ab (sameCycle_of_quot_eq heq)
            rw [if_neg hne]
            exact congrArg some (Quot.sound hx)
          · rw [if_neg hx]
            have hne : Quot.mk π'.SameCycle x ≠ target := fun heq =>
              hx (hcyc.trans (hsame_imp x b (sameCycle_of_quot_eq heq)).symm)
            rw [if_neg hne] }
  have : Finite (Quot π.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  have : Fintype (Quot π.SameCycle) := Fintype.ofFinite _
  unfold cycleCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]

private lemma cycleCount_swap_mul_of_not_sameCycle [DecidableEq α] {π : Equiv.Perm α} {a b : α}
    (hab : a ≠ b) (hnot : ¬ π.SameCycle a b) :
    cycleCount (Equiv.swap a b * π) + 1 = cycleCount π := by
  let π' := Equiv.swap a b * π
  have hpi : Equiv.swap a b * π' = π := by
    dsimp only [π']; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hcyc' : π'.SameCycle a b := by
    by_contra hnot'
    have hex1 : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = a :=
      exists_pos_pow_eq_of_sameCycle (Equiv.Perm.SameCycle.refl π a)
    let m := Nat.find hex1
    have hm_pos : 0 < m := (Nat.find_spec hex1).1
    have hm_eq : (π ^ m) a = a := (Nat.find_spec hex1).2
    have hm_min : ∀ k, 0 < k → k < m → (π ^ k) a ≠ a := fun k h1 h2 h =>
      Nat.find_min hex1 h2 ⟨h1, h⟩
    have hpow : ∀ k < m, (π' ^ k) a = (π ^ k) a := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
        change (Equiv.swap a b * π) ((π ^ k) a) = π ((π ^ k) a)
        rw [Equiv.Perm.mul_apply]
        have h1 : π ((π ^ k) a) ≠ a := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          exact hm_min (k + 1) (by omega) hk
        have h2 : π ((π ^ k) a) ≠ b := by
          intro heq
          exact hnot (sameCycle_iff_exists_nat_pow.mpr ⟨k + 1, by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact heq⟩)
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hm_b : (π' ^ m) a = b := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, pow_succ', Equiv.Perm.mul_apply]
      rw [hpow (m - 1) (by omega)]
      dsimp only [π']
      have hstep : π ((π ^ (m - 1)) a) = (π ^ m) a := by
        conv_rhs => rw [hm1, pow_succ', Equiv.Perm.mul_apply]
      rw [Equiv.Perm.mul_apply, hstep, hm_eq, Equiv.swap_apply_left]
    exact hnot' (sameCycle_iff_exists_nat_pow.mpr ⟨m, hm_b⟩)
  have h := cycleCount_swap_mul_of_sameCycle hab hcyc'
  rw [hpi] at h
  exact h.symm

private def mapRel (r σ : Equiv.Perm α) (x y : α) : Prop :=
  r.SameCycle x y ∨ y = σ x

private noncomputable def compCount (r σ : Equiv.Perm α) : ℕ :=
  Nat.card (Quot (mapRel r σ))

private lemma eqvGen_mapRel_of_faceSameCycle {r σ : Equiv.Perm α} {x y : α}
    (h : (r * σ).SameCycle x y) : Relation.EqvGen (mapRel r σ) x y := by
  obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
  clear h
  induction k with
  | zero => exact Relation.EqvGen.refl x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hstep1 : Relation.EqvGen (mapRel r σ) (((r * σ) ^ k) x) (σ (((r * σ) ^ k) x)) :=
      Relation.EqvGen.rel _ _ (Or.inr rfl)
    have hstep2 : Relation.EqvGen (mapRel r σ) (σ (((r * σ) ^ k) x)) (r (σ (((r * σ) ^ k) x))) :=
      Relation.EqvGen.rel _ _ (Or.inl ⟨1, by simp⟩)
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _ _ _ hstep1 hstep2)

private lemma cycleCount_le_card (π : Equiv.Perm α) : cycleCount π ≤ Fintype.card α := by
  have : Fintype (Quot π.SameCycle) := Fintype.ofFinite _
  unfold cycleCount
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (Quot.mk π.SameCycle) Quot.exists_rep

private lemma cycleCount_eq_card_iff_eq_one (π : Equiv.Perm α) :
    cycleCount π = Fintype.card α ↔ π = 1 := by
  have : Fintype (Quot π.SameCycle) := Fintype.ofFinite _
  constructor
  · intro heq
    unfold cycleCount at heq
    rw [Nat.card_eq_fintype_card] at heq
    have hinj : Function.Injective (Quot.mk π.SameCycle) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨Quot.exists_rep, heq.symm⟩ |>.1
    ext x
    exact (hinj (Quot.sound (⟨1, by simp⟩ : π.SameCycle x (π x)))).symm
  · rintro rfl
    let e : Quot (1 : Equiv.Perm α).SameCycle ≃ α :=
      { toFun := Quot.lift id (fun x y h => by obtain ⟨z, rfl⟩ := h; simp)
        invFun := Quot.mk _
        left_inv := fun q => Quot.inductionOn q fun _ => rfl
        right_inv := fun _ => rfl }
    unfold cycleCount
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]

private lemma card_eq_two_mul_cycleCount_of_fpf_invol {σ : Equiv.Perm α}
    (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) :
    Fintype.card α = 2 * cycleCount σ := by
  have : Fintype (Quot σ.SameCycle) := Fintype.ofFinite _
  have hsame : ∀ x y, σ.SameCycle x y ↔ y = x ∨ y = σ x := by
    intro x y
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
      clear h
      have hpow : ∀ n : ℕ, (σ ^ n) x = if n % 2 = 0 then x else σ x := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          by_cases h0 : n % 2 = 0
          · rw [if_pos h0, if_neg (by omega)]
          · rw [if_neg h0, if_pos (by omega), hinv x]
      rw [hpow k]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl σ _
      · exact ⟨1, by simp⟩
  have hfib : ∀ q : Quot σ.SameCycle, Fintype.card {x : α // Quot.mk σ.SameCycle x = q} = 2 := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    let f : Bool ≃ {x : α // Quot.mk σ.SameCycle x = Quot.mk σ.SameCycle a} :=
      { toFun := fun b => if b then ⟨σ a, (Quot.sound ⟨1, by simp⟩).symm⟩ else ⟨a, rfl⟩
        invFun := fun x => if x.1 = a then false else true
        left_inv := by
          intro b; cases b <;> simp [hne a]
        right_inv := by
          rintro ⟨x, hx⟩
          have hax : σ.SameCycle x a := sameCycle_of_quot_eq hx
          rcases (hsame a x).mp hax.symm with rfl | rfl
          · simp
          · simp [hne a] }
    rw [Fintype.card_congr f.symm, Fintype.card_bool]
  have htot := Fintype.card_sigma (α := fun q : Quot σ.SameCycle => {x : α // Quot.mk σ.SameCycle x = q})
  have hbi : Fintype.card α = Fintype.card (Σ q : Quot σ.SameCycle, {x : α // Quot.mk σ.SameCycle x = q}) := by
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨Quot.mk _ x, ⟨x, rfl⟩⟩
        invFun := fun s => s.2.1
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨q, ⟨x, rfl⟩⟩; rfl }
  rw [hbi, htot]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, cycleCount,
    Nat.card_eq_fintype_card]

private lemma compCount_swap_step [DecidableEq α] {r σ : Equiv.Perm α} {d : α} (hd : r d ≠ d) :
    let r' := Equiv.swap d (r d) * r
    (Relation.EqvGen (mapRel r' σ) d (r d) → compCount r' σ = compCount r σ) ∧
    (¬ Relation.EqvGen (mapRel r' σ) d (r d) → compCount r' σ = compCount r σ + 1) := by
  intro r'
  have hcyc : r.SameCycle d (r d) := ⟨1, by simp⟩
  obtain ⟨_, hsplit, hout⟩ := swap_mul_sameCycle_split hd.symm hcyc
  have hsame_imp : ∀ x y, r'.SameCycle x y → r.SameCycle x y := by
    intro x y hxy
    by_cases hx : r.SameCycle d x
    · rcases (hsplit x).mp hx with hdx | hrx
      · exact hx.symm.trans ((hsplit y).mpr (Or.inl (hdx.trans hxy)))
      · exact hx.symm.trans ((hsplit y).mpr (Or.inr (hrx.trans hxy)))
    · exact (hout x y hx).mp hxy
  have hrel_imp : ∀ x y, mapRel r' σ x y → mapRel r σ x y := by
    rintro x y (h | h)
    · exact Or.inl (hsame_imp x y h)
    · exact Or.inr h
  have heqv_imp : ∀ x y, Relation.EqvGen (mapRel r' σ) x y → Relation.EqvGen (mapRel r σ) x y := by
    intro x y h
    induction h with
    | rel _ _ hr => exact Relation.EqvGen.rel _ _ (hrel_imp _ _ hr)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hrel_rev : ∀ x y, mapRel r σ x y →
      Relation.EqvGen (mapRel r' σ) x y ∨
      (Relation.EqvGen (mapRel r' σ) x d ∧ Relation.EqvGen (mapRel r' σ) (r d) y) ∨
      (Relation.EqvGen (mapRel r' σ) x (r d) ∧ Relation.EqvGen (mapRel r' σ) d y) := by
    rintro x y (hr | hσ)
    · by_cases hx : r.SameCycle d x
      · have hy : r.SameCycle d y := hx.trans hr
        rcases (hsplit x).mp hx with hdx | hrx <;> rcases (hsplit y).mp hy with hdy | hry
        · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl (hdx.symm.trans hdy)))
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.rel _ _ (Or.inl hdx.symm),
            Relation.EqvGen.rel _ _ (Or.inl hry)⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.rel _ _ (Or.inl hrx.symm),
            Relation.EqvGen.rel _ _ (Or.inl hdy)⟩)
        · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl (hrx.symm.trans hry)))
      · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl ((hout x y hx).mpr hr)))
    · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr hσ))
  have hbridge : ∀ x y, Relation.EqvGen (mapRel r σ) x y →
      Relation.EqvGen (mapRel r' σ) x y ∨
      (Relation.EqvGen (mapRel r' σ) x d ∧ Relation.EqvGen (mapRel r' σ) (r d) y) ∨
      (Relation.EqvGen (mapRel r' σ) x (r d) ∧ Relation.EqvGen (mapRel r' σ) d y) := by
    intro x y h
    induction h with
    | rel a b hab => exact hrel_rev a b hab
    | refl a => exact Or.inl (Relation.EqvGen.refl a)
    | symm a b _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
      · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
      · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
      · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
      · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
  constructor
  · intro hconn
    have hiff : ∀ x y, Relation.EqvGen (mapRel r' σ) x y ↔ Relation.EqvGen (mapRel r σ) x y := by
      intro x y
      refine ⟨heqv_imp x y, fun h => ?_⟩
      rcases hbridge x y h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hconn) h2
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hconn.symm) h2
    let e : Quot (mapRel r' σ) ≃ Quot (mapRel r σ) :=
      { toFun := Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound (hrel_imp _ _ h))
        invFun := Quot.lift (Quot.mk _) (fun x y h => Quot.eq.mpr ((hiff x y).mpr (Relation.EqvGen.rel _ _ h)))
        left_inv := fun q => Quot.inductionOn q fun _ => rfl
        right_inv := fun q => Quot.inductionOn q fun _ => rfl }
    unfold compCount
    exact Nat.card_congr e
  · intro hnot
    let proj : Quot (mapRel r' σ) → Quot (mapRel r σ) :=
      Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound (hrel_imp _ _ h))
    let target : Quot (mapRel r' σ) := Quot.mk (mapRel r' σ) (r d)
    let e : Quot (mapRel r' σ) ≃ Option (Quot (mapRel r σ)) :=
      { toFun := fun q => if q = target then none else some (proj q)
        invFun := fun o => match o with
          | none => target
          | some q =>
            q.lift (fun x => if Relation.EqvGen (mapRel r σ) d x then Quot.mk (mapRel r' σ) d
                else Quot.mk (mapRel r' σ) x)
              (fun x y hxy => by
                have hrel := Relation.EqvGen.rel _ _ hxy
                by_cases hx : Relation.EqvGen (mapRel r σ) d x
                · rw [if_pos hx, if_pos (Relation.EqvGen.trans _ _ _ hx hrel)]
                · have hy : ¬ Relation.EqvGen (mapRel r σ) d y :=
                    fun h => hx (Relation.EqvGen.trans _ _ _ h hrel.symm)
                  rw [if_neg hx, if_neg hy]
                  rcases hbridge x y hrel with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Quot.eq.mpr h1
                  · exact absurd (heqv_imp _ _ h1.symm) hx
                  · exact absurd (heqv_imp _ _ h2) hy)
        left_inv := by
          intro q
          refine Quot.inductionOn q fun x => ?_
          by_cases hqt : Quot.mk (mapRel r' σ) x = target
          · simp [hqt]
          · dsimp only
            rw [if_neg hqt]
            change (if Relation.EqvGen (mapRel r σ) d x then Quot.mk (mapRel r' σ) d
              else Quot.mk (mapRel r' σ) x) = Quot.mk (mapRel r' σ) x
            by_cases hx : Relation.EqvGen (mapRel r σ) d x
            · rw [if_pos hx]
              rcases hbridge d x hx with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Quot.eq.mpr h1
              · exact absurd (Quot.eq.mpr h2.symm) hqt
              · exact absurd h1 hnot
            · rw [if_neg hx]
        right_inv := by
          rintro (rfl | q)
          · simp
          · refine Quot.inductionOn q fun x => ?_
            dsimp only
            by_cases hx : Relation.EqvGen (mapRel r σ) d x
            · rw [if_pos hx]
              have hne : Quot.mk (mapRel r' σ) d ≠ target := fun h => hnot (Quot.eq.mp h)
              rw [if_neg hne]
              exact congrArg some (Quot.eq.mpr hx)
            · rw [if_neg hx]
              have hne : Quot.mk (mapRel r' σ) x ≠ target := by
                intro h
                have hxr : Relation.EqvGen (mapRel r' σ) x (r d) := Quot.eq.mp h
                have hd_rd : Relation.EqvGen (mapRel r σ) d (r d) := Relation.EqvGen.rel _ _ (Or.inl hcyc)
                exact hx (Relation.EqvGen.trans _ _ _ hd_rd (heqv_imp _ _ hxr.symm))
              rw [if_neg hne] }
    have : Finite (Quot (mapRel r σ)) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    have : Fintype (Quot (mapRel r σ)) := Fintype.ofFinite _
    unfold compCount
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]

/-- Combinatorial Euler inequality for any finite rotation system `(r, σ)` with fixed-point-free
involution `σ`: `V + F ≤ E + 2 c`. -/
private lemma euler_ineq [DecidableEq α] (r σ : Equiv.Perm α)
    (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) :
    cycleCount r + cycleCount (r * σ) ≤ cycleCount σ + 2 * compCount r σ := by
  suffices ∀ N : ℕ, ∀ r : Equiv.Perm α, Fintype.card α - cycleCount r = N →
      cycleCount r + cycleCount (r * σ) ≤ cycleCount σ + 2 * compCount r σ from
    this (Fintype.card α - cycleCount r) r rfl
  intro N
  induction N with
  | zero =>
    intro r hN
    have hle := cycleCount_le_card r
    have heq : cycleCount r = Fintype.card α := by omega
    have hr1 : r = 1 := (cycleCount_eq_card_iff_eq_one r).mp heq
    subst hr1
    have htr : (1 : Equiv.Perm α) * σ = σ := one_mul σ
    have hcard := card_eq_two_mul_cycleCount_of_fpf_invol hinv hne
    have hcomp : compCount (1 : Equiv.Perm α) σ = cycleCount σ := by
      let e : Quot (mapRel (1 : Equiv.Perm α) σ) ≃ Quot σ.SameCycle :=
        { toFun := Quot.lift (Quot.mk _) (by
            rintro x y (h1 | rfl)
            · obtain ⟨z, rfl⟩ := h1; simp
            · exact Quot.sound ⟨1, by simp⟩)
          invFun := Quot.lift (Quot.mk _) (by
            intro x y h
            obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
            clear h
            apply Quot.eq.mpr
            induction k with
            | zero => exact Relation.EqvGen.refl x
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr rfl)))
          left_inv := fun q => Quot.inductionOn q fun _ => rfl
          right_inv := fun q => Quot.inductionOn q fun _ => rfl }
      unfold compCount cycleCount
      exact Nat.card_congr e
    rw [htr, heq, hcard, hcomp]
    omega
  | succ N ih =>
    intro r hN
    have hle := cycleCount_le_card r
    have hne1 : r ≠ 1 := by
      intro hr1
      have := (cycleCount_eq_card_iff_eq_one r).mpr hr1
      omega
    obtain ⟨d, hd⟩ : ∃ d : α, r d ≠ d := by
      by_contra hall
      push Not at hall
      exact hne1 (Equiv.ext hall)
    let r' := Equiv.swap d (r d) * r
    have hcyc_r : r.SameCycle d (r d) := ⟨1, by simp⟩
    have hcr' : cycleCount r' = cycleCount r + 1 :=
      cycleCount_swap_mul_of_sameCycle hd.symm hcyc_r
    have hN' : Fintype.card α - cycleCount r' = N := by omega
    have hIH := ih r' hN'
    have hp_eq : r' * σ = Equiv.swap d (r d) * (r * σ) := mul_assoc _ _ _
    rw [hp_eq] at hIH
    have hcomp_step := compCount_swap_step (r := r) (σ := σ) hd
    by_cases hconn : Relation.EqvGen (mapRel r' σ) d (r d)
    · have hcc : compCount r' σ = compCount r σ := hcomp_step.1 hconn
      have hcp : cycleCount (r * σ) ≤ cycleCount (Equiv.swap d (r d) * (r * σ)) + 1 := by
        by_cases hp : (r * σ).SameCycle d (r d)
        · have := cycleCount_swap_mul_of_sameCycle hd.symm hp; omega
        · have := cycleCount_swap_mul_of_not_sameCycle hd.symm hp; omega
      omega
    · have hcc : compCount r' σ = compCount r σ + 1 := hcomp_step.2 hconn
      have hnot_p' : ¬ (r' * σ).SameCycle d (r d) :=
        fun h => hconn (eqvGen_mapRel_of_faceSameCycle h)
      have hp_back : Equiv.swap d (r d) * (r' * σ) = r * σ := by
        rw [hp_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hcp := cycleCount_swap_mul_of_not_sameCycle hd.symm hnot_p'
      rw [hp_back] at hcp
      rw [hp_eq] at hcp
      omega

/-- Parity of Euler characteristic: `V + F + E` is always even for any finite rotation system. -/
private lemma euler_parity [DecidableEq α] (r σ : Equiv.Perm α)
    (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) :
    2 ∣ (cycleCount r + cycleCount (r * σ) + cycleCount σ) := by
  suffices ∀ N : ℕ, ∀ r : Equiv.Perm α, Fintype.card α - cycleCount r = N →
      2 ∣ (cycleCount r + cycleCount (r * σ) + cycleCount σ) from
    this (Fintype.card α - cycleCount r) r rfl
  intro N
  induction N with
  | zero =>
    intro r hN
    have hle := cycleCount_le_card r
    have heq : cycleCount r = Fintype.card α := by omega
    have hr1 : r = 1 := (cycleCount_eq_card_iff_eq_one r).mp heq
    subst hr1
    have hcard := card_eq_two_mul_cycleCount_of_fpf_invol hinv hne
    rw [heq, hcard, one_mul]
    exact ⟨2 * cycleCount σ, by ring⟩
  | succ N ih =>
    intro r hN
    have hle := cycleCount_le_card r
    have hne1 : r ≠ 1 := by
      intro hr1
      have := (cycleCount_eq_card_iff_eq_one r).mpr hr1
      omega
    obtain ⟨d, hd⟩ : ∃ d : α, r d ≠ d := by
      by_contra hall
      push Not at hall
      exact hne1 (Equiv.ext hall)
    let r' := Equiv.swap d (r d) * r
    have hcyc_r : r.SameCycle d (r d) := ⟨1, by simp⟩
    have hcr' : cycleCount r' = cycleCount r + 1 :=
      cycleCount_swap_mul_of_sameCycle hd.symm hcyc_r
    have hN' : Fintype.card α - cycleCount r' = N := by omega
    have hIH := ih r' hN'
    have hp_eq : r' * σ = Equiv.swap d (r d) * (r * σ) := mul_assoc _ _ _
    rw [hp_eq] at hIH
    by_cases hp : (r * σ).SameCycle d (r d)
    · have hcp := cycleCount_swap_mul_of_sameCycle hd.symm hp
      omega
    · have hcp := cycleCount_swap_mul_of_not_sameCycle hd.symm hp
      omega

/-- Size of the orbit of `a` under `π`. -/
private noncomputable def orbSize (π : Equiv.Perm α) (a : α) : ℕ :=
  Nat.card {x : α // π.SameCycle a x}

private lemma orbSize_pos (π : Equiv.Perm α) (a : α) : 0 < orbSize π a := by
  have : Nonempty {x : α // π.SameCycle a x} := ⟨⟨a, Equiv.Perm.SameCycle.refl π a⟩⟩
  exact Nat.card_pos

omit [Fintype α] in
private lemma orbSize_eq_of_sameCycle {π : Equiv.Perm α} {a b : α} (h : π.SameCycle a b) :
    orbSize π a = orbSize π b := by
  unfold orbSize
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1, h.symm.trans x.2⟩
      invFun := fun x => ⟨x.1, h.trans x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma pow_orbSize_eq_self (π : Equiv.Perm α) (a : α) :
    (π ^ orbSize π a) a = a ∧
      ∀ i j, i < orbSize π a → j < orbSize π a → (π ^ i) a = (π ^ j) a → i = j := by
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = a :=
    exists_pos_pow_eq_of_sameCycle (Equiv.Perm.SameCycle.refl π a)
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_eq : (π ^ m) a = a := (Nat.find_spec hex).2
  have hm_min : ∀ k, 0 < k → k < m → (π ^ k) a ≠ a :=
    fun k h1 h2 h => Nat.find_min hex h2 ⟨h1, h⟩
  have hpow_mod : ∀ n : ℕ, (π ^ n) a = (π ^ (n % m)) a := by
    intro n
    have hdiv : n = n % m + m * (n / m) := by
      have := Nat.div_add_mod n m
      omega
    have hmul : ∀ q : ℕ, (π ^ (m * q)) a = a := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm_eq, ih]
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (n / m)]
  have hinj : ∀ i j, i < m → j < m → (π ^ i) a = (π ^ j) a → i = j := by
    intro i j hi hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
    have hdiff : (π ^ (j - i)) a = a := by
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), hij]
    exact hm_min (j - i) (by omega) (by omega) hdiff
  let e : Fin m ≃ {x : α // π.SameCycle a x} :=
    { toFun := fun i => ⟨(π ^ i.val) a, sameCycle_iff_exists_nat_pow.mpr ⟨i.val, rfl⟩⟩
      invFun := fun x =>
        let h := sameCycle_iff_exists_nat_pow.mp x.2
        ⟨(Classical.choose h) % m, Nat.mod_lt _ hm_pos⟩
      left_inv := by
        intro i
        ext
        dsimp only
        have hex_i : ∃ k : ℕ, (π ^ k) a = (π ^ i.val) a :=
          sameCycle_iff_exists_nat_pow.mp (sameCycle_iff_exists_nat_pow.mpr ⟨i.val, rfl⟩)
        have hk : (π ^ Classical.choose hex_i) a = (π ^ i.val) a := Classical.choose_spec hex_i
        rw [hpow_mod] at hk
        exact hinj (Classical.choose hex_i % m) i.val (Nat.mod_lt _ hm_pos) i.isLt hk
      right_inv := by
        rintro ⟨x, hx⟩
        ext
        dsimp only
        rw [← hpow_mod]
        exact Classical.choose_spec (sameCycle_iff_exists_nat_pow.mp hx) }
  have hcard : orbSize π a = m := by
    unfold orbSize
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard]
  exact ⟨hm_eq, hinj⟩

private lemma orbSize_eq_of_period {π : Equiv.Perm α} {a : α} {m : ℕ}
    (hm : 0 < m) (hper : (π ^ m) a = a) (hmin : ∀ k, 0 < k → k < m → (π ^ k) a ≠ a) :
    orbSize π a = m := by
  obtain ⟨hpow, hinj⟩ := pow_orbSize_eq_self π a
  have hpos := orbSize_pos π a
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin (orbSize π a) hpos hlt hpow
  · have h0 : (π ^ 0) a = a := rfl
    have heq := hinj m 0 hgt hpos (hper.trans h0.symm)
    omega

end EulerInequality

section Necklace

private structure Setup where
  G : SimpleGraph (Fin 209)
  hPCC : IsPCC G
  r : Equiv.Perm G.Dart
  hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst
  heuler : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2
  hf3 : ∀ d, 3 ≤ faceSize r d
  hcurv : ∀ v, 0 < curvature r v
  x : G.Dart
  hx : ∀ d, Relation.ReflTransGen
      (fun a b : G.Dart => b = a.symm ∨
        b = faceSuccessor r (r (r (faceSuccessor r (faceSuccessor r a))))) x d →
    faceSize r d = 3 ∧ faceSize r d.symm = 3 ∧
      ∀ e, (faceSuccessor r).SameCycle d e →
        (((Finset.univ.filter fun a : G.Dart => a.fst = e.fst).val.map (faceSize r)).sort (· ≤ ·)) = [5, 6, 7] ∨
        (((Finset.univ.filter fun a : G.Dart => a.fst = e.fst).val.map (faceSize r)).sort (· ≤ ·)) = [3, 3, 5, 7]

namespace Setup

variable (S : Setup)

private def σ : Equiv.Perm S.G.Dart :=
  ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
    SimpleGraph.Dart.symm_involutive, SimpleGraph.Dart.symm_involutive⟩

private def p : Equiv.Perm S.G.Dart := faceSuccessor S.r

private lemma p_eq_mul : S.p = S.r * S.σ :=
  Equiv.ext fun _ => rfl

private lemma p_apply (d : S.G.Dart) : S.p d = S.r d.symm := rfl

private lemma r_apply_inv (d : S.G.Dart) : S.r (S.r⁻¹ d) = d := S.r.apply_symm_apply d

private lemma r_inv_apply (d : S.G.Dart) : S.r⁻¹ (S.r d) = d := S.r.symm_apply_apply d

private lemma r_fst (d : S.G.Dart) : (S.r d).fst = d.fst :=
  ((S.hr d (S.r d)).mp ⟨1, by simp⟩).symm

private lemma r_inv_fst (d : S.G.Dart) : (S.r⁻¹ d).fst = d.fst := by
  have h := S.r_fst (S.r⁻¹ d)
  rw [S.r_apply_inv] at h
  exact h.symm

private lemma p_fst (d : S.G.Dart) : (S.p d).fst = d.snd := by
  rw [p_apply, r_fst]; rfl

private lemma faceSize_eq_orbSize (d : S.G.Dart) : faceSize S.r d = orbSize S.p d := rfl

private lemma faceSize_eq_of_sameCycle {d e : S.G.Dart} (h : S.p.SameCycle d e) :
    faceSize S.r d = faceSize S.r e :=
  orbSize_eq_of_sameCycle h

private lemma faceSize_p (d : S.G.Dart) : faceSize S.r (S.p d) = faceSize S.r d :=
  (S.faceSize_eq_of_sameCycle ⟨1, by simp⟩).symm

private lemma p3_of_faceSize3 {d : S.G.Dart} (h : faceSize S.r d = 3) :
    S.p (S.p (S.p d)) = d := by
  have h1 := (pow_orbSize_eq_self S.p d).1
  rw [← S.faceSize_eq_orbSize, h] at h1
  simpa [pow_succ, Equiv.Perm.mul_apply] using h1

private lemma r_inv_eq_pp_symm {d : S.G.Dart} (h : faceSize S.r d = 3) :
    S.r⁻¹ d = (S.p (S.p d)).symm := by
  apply S.r.injective
  rw [S.r_apply_inv, ← S.p_apply, S.p3_of_faceSize3 h]

private lemma r_inv_pp_eq_p_symm {d : S.G.Dart} :
    S.r⁻¹ (S.p (S.p d)) = (S.p d).symm := by
  apply S.r.injective
  rw [S.r_apply_inv, ← S.p_apply]

private noncomputable def vec (v : Fin 209) : List ℕ :=
  ((Finset.univ.filter fun e : S.G.Dart => e.fst = v).val.map (faceSize S.r)).sort (· ≤ ·)

private def τ (d : S.G.Dart) : S.G.Dart :=
  S.p (S.r (S.r (S.p (S.p d))))

private def move (a b : S.G.Dart) : Prop :=
  b = a.symm ∨ b = S.τ a

private def C (d : S.G.Dart) : Prop :=
  Relation.ReflTransGen S.move S.x d

private def ρ (d : S.G.Dart) : S.G.Dart :=
  (S.τ d).symm

private lemma C_x : S.C S.x := Relation.ReflTransGen.refl

private lemma C_symm {d : S.G.Dart} (hd : S.C d) : S.C d.symm :=
  Relation.ReflTransGen.tail hd (Or.inl rfl)

private lemma C_τ {d : S.G.Dart} (hd : S.C d) : S.C (S.τ d) :=
  Relation.ReflTransGen.tail hd (Or.inr rfl)

private lemma C_ρ {d : S.G.Dart} (hd : S.C d) : S.C (S.ρ d) :=
  S.C_symm (S.C_τ hd)

private lemma marked_of_C {d : S.G.Dart} (hd : S.C d) :
    faceSize S.r d = 3 ∧ faceSize S.r d.symm = 3 ∧
      ∀ e, S.p.SameCycle d e →
        S.vec e.fst = [5, 6, 7] ∨ S.vec e.fst = [3, 3, 5, 7] :=
  S.hx d hd

private lemma faceSize_C {d : S.G.Dart} (hd : S.C d) : faceSize S.r d = 3 :=
  (S.marked_of_C hd).1

private lemma faceSize_C_symm {d : S.G.Dart} (hd : S.C d) : faceSize S.r d.symm = 3 :=
  (S.marked_of_C hd).2.1

private lemma vec_of_C_sameCycle {d e : S.G.Dart} (hd : S.C d) (he : S.p.SameCycle d e) :
    S.vec e.fst = [3, 3, 5, 7] := by
  have hve := (S.marked_of_C hd).2.2 e he
  rcases hve with h567 | h3357
  · exfalso
    have hmem : 3 ∈ S.vec e.fst := by
      unfold vec
      rw [Multiset.mem_sort, Multiset.mem_map]
      refine ⟨e, ?_, ?_⟩
      · simp
      · rw [← S.faceSize_eq_of_sameCycle he, S.faceSize_C hd]
    rw [h567] at hmem
    simp at hmem
  · exact h3357

private lemma vec_C_fst {d : S.G.Dart} (hd : S.C d) : S.vec d.fst = [3, 3, 5, 7] :=
  S.vec_of_C_sameCycle hd (Equiv.Perm.SameCycle.refl S.p d)

private lemma vec_C_tip {d : S.G.Dart} (hd : S.C d) : S.vec (S.p (S.p d)).fst = [3, 3, 5, 7] :=
  S.vec_of_C_sameCycle hd ⟨2, by simp [pow_succ, Equiv.Perm.mul_apply]⟩

private lemma multiset_pair_57 {a b : ℕ}
    (h : (a ::ₘ b ::ₘ (0 : Multiset ℕ)) = (5 ::ₘ 7 ::ₘ 0)) :
    (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) := by
  have ha : a ∈ (5 ::ₘ 7 ::ₘ (0 : Multiset ℕ)) := by rw [← h]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
  rcases ha with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have hb : b ::ₘ (0 : Multiset ℕ) = 7 ::ₘ 0 := (Multiset.cons_inj_right 5).mp h
    simpa using hb
  · right
    refine ⟨rfl, ?_⟩
    have h' : (7 ::ₘ b ::ₘ (0 : Multiset ℕ)) = (7 ::ₘ 5 ::ₘ 0) := by
      rw [h, Multiset.cons_swap]
    have hb : b ::ₘ (0 : Multiset ℕ) = 5 ::ₘ 0 := (Multiset.cons_inj_right 7).mp h'
    simpa using hb

private lemma deg4_structure {v : Fin 209} (hv : S.vec v = [3, 3, 5, 7])
    {a : S.G.Dart} (ha : a.fst = v) :
    orbSize S.r a = 4 ∧
    S.r (S.r (S.r (S.r a))) = a ∧
    (a ≠ S.r a ∧ a ≠ S.r (S.r a) ∧ a ≠ S.r (S.r (S.r a)) ∧
      S.r a ≠ S.r (S.r a) ∧ S.r a ≠ S.r (S.r (S.r a)) ∧ S.r (S.r a) ≠ S.r (S.r (S.r a))) ∧
    (∀ e : S.G.Dart, e.fst = v ↔
      e = a ∨ e = S.r a ∨ e = S.r (S.r a) ∨ e = S.r (S.r (S.r a))) ∧
    (faceSize S.r a ::ₘ faceSize S.r (S.r a) ::ₘ faceSize S.r (S.r (S.r a)) ::ₘ
      faceSize S.r (S.r⁻¹ a) ::ₘ (0 : Multiset ℕ)) = (3 ::ₘ 3 ::ₘ 5 ::ₘ 7 ::ₘ 0) := by
  have hlen : (Finset.univ.filter fun e : S.G.Dart => e.fst = v).card = 4 := by
    have h1 := congrArg List.length hv
    unfold vec at h1
    rw [Multiset.length_sort, Multiset.card_map] at h1
    exact h1
  have horb : orbSize S.r a = 4 := by
    unfold orbSize
    have heq : Nat.card {e : S.G.Dart // S.r.SameCycle a e} =
        Nat.card {e : S.G.Dart // e.fst = v} := by
      apply Nat.card_congr
      exact
        { toFun := fun e => ⟨e.1, by rw [← ha, ← (S.hr a e.1).mp e.2]⟩
          invFun := fun e => ⟨e.1, (S.hr a e.1).mpr (ha.trans e.2.symm)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hlen
  obtain ⟨hpow4, hinj4⟩ := pow_orbSize_eq_self S.r a
  rw [horb] at hpow4 hinj4
  have hr4 : S.r (S.r (S.r (S.r a))) = a := by
    simpa [pow_succ, Equiv.Perm.mul_apply] using hpow4
  have hne01 : a ≠ S.r a := fun h => by
    have := hinj4 0 1 (by omega) (by omega) (by simpa [pow_succ, Equiv.Perm.mul_apply] using h)
    omega
  have hne02 : a ≠ S.r (S.r a) := fun h => by
    have := hinj4 0 2 (by omega) (by omega) (by simpa [pow_succ, Equiv.Perm.mul_apply] using h)
    omega
  have hne03 : a ≠ S.r (S.r (S.r a)) := fun h => by
    have := hinj4 0 3 (by omega) (by omega) (by simpa [pow_succ, Equiv.Perm.mul_apply] using h)
    omega
  have hne12 : S.r a ≠ S.r (S.r a) := fun h => by
    have := hinj4 1 2 (by omega) (by omega) (by simpa [pow_succ, Equiv.Perm.mul_apply] using h)
    omega
  have hne13 : S.r a ≠ S.r (S.r (S.r a)) := fun h => by
    have := hinj4 1 3 (by omega) (by omega) (by simpa [pow_succ, Equiv.Perm.mul_apply] using h)
    omega
  have hne23 : S.r (S.r a) ≠ S.r (S.r (S.r a)) := fun h => by
    have := hinj4 2 3 (by omega) (by omega) (by simpa [pow_succ, Equiv.Perm.mul_apply] using h)
    omega
  have hinv_eq : S.r⁻¹ a = S.r (S.r (S.r a)) := by
    apply S.r.injective
    rw [S.r_apply_inv, hr4]
  let m4 : Finset S.G.Dart := {a, S.r a, S.r (S.r a), S.r (S.r (S.r a))}
  let fv : Finset S.G.Dart := Finset.univ.filter (fun e : S.G.Dart => e.fst = v)
  have hfv_card : fv.card = 4 := hlen
  have hm4_sub : m4 ⊆ fv := by
    intro e he
    simp only [m4, Finset.mem_insert, Finset.mem_singleton] at he
    simp only [fv, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with rfl | rfl | rfl | rfl
    · exact ha
    · rw [S.r_fst, ha]
    · rw [S.r_fst, S.r_fst, ha]
    · rw [S.r_fst, S.r_fst, S.r_fst, ha]
  have hm4_card : m4.card = 4 := by
    simp [m4, hne01, hne02, hne03, hne12, hne13, hne23]
  have hm4_eq : fv = m4 :=
    (Finset.eq_of_subset_of_card_le hm4_sub (by omega)).symm
  have hall : ∀ e : S.G.Dart, e.fst = v ↔
      e = a ∨ e = S.r a ∨ e = S.r (S.r a) ∨ e = S.r (S.r (S.r a)) := by
    intro e
    have hmem : e ∈ fv ↔ e ∈ m4 := by rw [hm4_eq]
    simpa [fv, m4] using hmem
  have hmult : (faceSize S.r a ::ₘ faceSize S.r (S.r a) ::ₘ faceSize S.r (S.r (S.r a)) ::ₘ
      faceSize S.r (S.r⁻¹ a) ::ₘ (0 : Multiset ℕ)) = (3 ::ₘ 3 ::ₘ 5 ::ₘ 7 ::ₘ 0) := by
    have hsort : (fv.val.map (faceSize S.r)) = (3 ::ₘ 3 ::ₘ 5 ::ₘ 7 ::ₘ 0) := by
      unfold vec at hv
      have h1 := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hv
      rw [Multiset.sort_eq] at h1
      exact h1
    rw [hm4_eq] at hsort
    have hm4_val : m4.val = a ::ₘ S.r a ::ₘ S.r (S.r a) ::ₘ S.r (S.r (S.r a)) ::ₘ 0 := by
      simp [m4, hne01, hne02, hne03, hne12, hne13, hne23]
    rw [hm4_val] at hsort
    rw [hinv_eq]
    simpa only [Multiset.map_cons, Multiset.map_zero] using hsort
  exact ⟨horb, hr4, ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩, hall, hmult⟩

private lemma r4_C {d : S.G.Dart} (hd : S.C d) : S.r (S.r (S.r (S.r d))) = d :=
  (S.deg4_structure (S.vec_C_fst hd) rfl).2.1

private lemma r_inv_eq_r3_C {d : S.G.Dart} (hd : S.C d) : S.r⁻¹ d = S.r (S.r (S.r d)) := by
  apply S.r.injective
  rw [S.r_apply_inv, S.r4_C hd]

private lemma r4_C_tip {d : S.G.Dart} (hd : S.C d) :
    S.r (S.r (S.r (S.r (S.p (S.p d))))) = S.p (S.p d) :=
  (S.deg4_structure (S.vec_C_tip hd) rfl).2.1

private lemma r_inv_eq_r3_C_tip {d : S.G.Dart} (hd : S.C d) :
    S.r⁻¹ (S.p (S.p d)) = S.r (S.r (S.r (S.p (S.p d)))) := by
  apply S.r.injective
  rw [S.r_apply_inv, S.r4_C_tip hd]

private lemma C_r_eq_p_symm {d : S.G.Dart} : S.r d = S.p d.symm := by
  rw [p_apply, SimpleGraph.Dart.symm_symm]

private lemma C_adj_57 {d : S.G.Dart} (hd : S.C d) :
    (faceSize S.r (S.r (S.r d)) = 5 ∧ faceSize S.r (S.r⁻¹ d) = 7) ∨
    (faceSize S.r (S.r (S.r d)) = 7 ∧ faceSize S.r (S.r⁻¹ d) = 5) := by
  have hm := (S.deg4_structure (S.vec_C_fst hd) rfl).2.2.2.2
  have h0 : faceSize S.r d = 3 := S.faceSize_C hd
  have h1 : faceSize S.r (S.r d) = 3 := by
    rw [S.C_r_eq_p_symm, S.faceSize_p, S.faceSize_C_symm hd]
  rw [h0, h1] at hm
  exact multiset_pair_57 ((Multiset.cons_inj_right 3).mp ((Multiset.cons_inj_right 3).mp hm))

private lemma C_opp_57 {d : S.G.Dart} (hd : S.C d) :
    (faceSize S.r (S.r (S.p (S.p d))) = 5 ∧ faceSize S.r (S.r⁻¹ (S.p (S.p d))) = 7) ∨
    (faceSize S.r (S.r (S.p (S.p d))) = 7 ∧ faceSize S.r (S.r⁻¹ (S.p (S.p d))) = 5) := by
  set e0 := S.p (S.p d)
  have hm := (S.deg4_structure (S.vec_C_tip hd) (rfl : e0.fst = e0.fst)).2.2.2.2
  have h0 : faceSize S.r e0 = 3 := by
    rw [S.faceSize_p, S.faceSize_p, S.faceSize_C hd]
  have h2 : faceSize S.r (S.r (S.r e0)) = 3 := by
    rw [← S.faceSize_p]
    exact S.faceSize_C (S.C_τ hd)
  rw [h0, h2] at hm
  have hm' : (3 ::ₘ 3 ::ₘ faceSize S.r (S.r e0) ::ₘ faceSize S.r (S.r⁻¹ e0) ::ₘ (0 : Multiset ℕ)) =
      (3 ::ₘ 3 ::ₘ 5 ::ₘ 7 ::ₘ 0) := by
    rw [← hm]; simp [Multiset.cons_swap]
  exact multiset_pair_57 ((Multiset.cons_inj_right 3).mp ((Multiset.cons_inj_right 3).mp hm'))

private lemma C_pp_τ {d : S.G.Dart} (hd : S.C d) :
    S.p (S.p (S.τ d)) = S.r (S.r (S.p (S.p d))) := by
  apply S.p.injective
  rw [S.p3_of_faceSize3 (S.faceSize_C (S.C_τ hd))]
  rfl

private lemma C_τ_invol {d : S.G.Dart} (hd : S.C d) : S.τ (S.τ d) = d := by
  change S.p (S.r (S.r (S.p (S.p (S.τ d))))) = d
  rw [S.C_pp_τ hd, S.r4_C_tip hd, S.p3_of_faceSize3 (S.faceSize_C hd)]

private lemma C_τ_ne {d : S.G.Dart} (hd : S.C d) : S.τ d ≠ d := by
  intro h
  have h1 : S.p (S.p (S.τ d)) = S.p (S.p d) := congrArg (fun a => S.p (S.p a)) h
  rw [S.C_pp_τ hd] at h1
  exact (S.deg4_structure (S.vec_C_tip hd) rfl).2.2.1.2.1 h1.symm

private lemma C_τ_ne_symm {d : S.G.Dart} (hd : S.C d) : S.τ d ≠ d.symm := by
  intro h
  set e0 := S.p (S.p d)
  have he2_eq_e3 : S.r (S.r e0) = S.r⁻¹ e0 := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · rw [S.r_fst, S.r_fst, S.r_inv_fst]
    · have hsnd2 : (S.r (S.r e0)).snd = (S.τ d).fst := (S.p_fst (S.r (S.r e0))).symm
      have hsnd3 : (S.r⁻¹ e0).snd = d.snd := by
        rw [S.r_inv_pp_eq_p_symm]
        exact S.p_fst d
      rw [hsnd2, h, hsnd3]; rfl
  rw [S.r_inv_eq_r3_C_tip hd] at he2_eq_e3
  exact (S.deg4_structure (S.vec_C_tip hd) rfl).2.2.1.2.2.2.2.2 he2_eq_e3

private lemma C_tip_ne_heart {d1 d2 : S.G.Dart} (hd1 : S.C d1) (hd2 : S.C d2) :
    (S.p (S.p d1)).fst ≠ d2.fst := by
  intro heq
  set e0 := S.p (S.p d1)
  have hmem := (S.deg4_structure (S.vec_C_tip hd1) rfl).2.2.2.1 d2 |>.mp heq.symm
  have h3a : faceSize S.r d2 = 3 := S.faceSize_C hd2
  have h3b : faceSize S.r (S.r d2) = 3 := by
    rw [S.C_r_eq_p_symm, S.faceSize_p, S.faceSize_C_symm hd2]
  have hopp := S.C_opp_57 hd1
  have hr4 := S.r4_C_tip hd1
  have hinv := S.r_inv_eq_r3_C_tip hd1
  rcases hmem with rfl | rfl | rfl | rfl
  · rcases hopp with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega
  · rcases hopp with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega
  · rw [← hinv] at h3b
    rcases hopp with ⟨_, h7⟩ | ⟨_, h5⟩ <;> omega
  · rw [← hinv] at h3a
    rcases hopp with ⟨_, h7⟩ | ⟨_, h5⟩ <;> omega

private lemma C_eq_of_fst_eq {d1 d2 : S.G.Dart} (hd1 : S.C d1) (hd2 : S.C d2)
    (heq : d1.fst = d2.fst) : d1 = d2 := by
  have hmem := (S.deg4_structure (S.vec_C_fst hd1) rfl).2.2.2.1 d2 |>.mp heq.symm
  have h3a : faceSize S.r d2 = 3 := S.faceSize_C hd2
  have h3b : faceSize S.r (S.r d2) = 3 := by
    rw [S.C_r_eq_p_symm, S.faceSize_p, S.faceSize_C_symm hd2]
  have hadj := S.C_adj_57 hd1
  have hinv := S.r_inv_eq_r3_C hd1
  rcases hmem with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; rcases hadj with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega
  · exfalso; rcases hadj with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega
  · exfalso; rw [← hinv] at h3a; rcases hadj with ⟨_, h7⟩ | ⟨_, h5⟩ <;> omega

private lemma C_tip_eq_iff {d1 d2 : S.G.Dart} (hd1 : S.C d1) (hd2 : S.C d2) :
    (S.p (S.p d1)).fst = (S.p (S.p d2)).fst ↔ d2 = d1 ∨ d2 = S.τ d1 := by
  constructor
  · intro heq
    set e0 := S.p (S.p d1)
    have hmem := (S.deg4_structure (S.vec_C_tip hd1) rfl).2.2.2.1 (S.p (S.p d2)) |>.mp heq.symm
    have h3 : faceSize S.r (S.p (S.p d2)) = 3 := by
      rw [S.faceSize_p, S.faceSize_p, S.faceSize_C hd2]
    have hopp := S.C_opp_57 hd1
    have hinv := S.r_inv_eq_r3_C_tip hd1
    rcases hmem with h0 | h1 | h2 | h3'
    · left; exact S.p.injective (S.p.injective h0)
    · exfalso; rw [h1] at h3; rcases hopp with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega
    · right
      rw [← S.C_pp_τ hd1] at h2
      exact S.p.injective (S.p.injective h2)
    · exfalso; rw [h3', ← hinv] at h3; rcases hopp with ⟨_, h7⟩ | ⟨_, h5⟩ <;> omega
  · rintro (rfl | rfl)
    · rfl
    · rw [S.C_pp_τ hd1, S.r_fst, S.r_fst]

private lemma C_sameFace_iff {d1 d2 : S.G.Dart} (hd1 : S.C d1) (hd2 : S.C d2) :
    S.p.SameCycle d1 d2 ↔ d1 = d2 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp h
    have hmod : ∀ n : ℕ, (S.p ^ n) d1 = (S.p ^ (n % 3)) d1 := by
      intro n
      have hdiv : n = n % 3 + 3 * (n / 3) := by omega
      have h3 : ∀ q : ℕ, (S.p ^ (3 * q)) d1 = d1 := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply]
          have hp3 : (S.p ^ 3) d1 = d1 := by
            simpa [pow_succ, Equiv.Perm.mul_apply] using S.p3_of_faceSize3 (S.faceSize_C hd1)
          rw [hp3, ih]
      conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, h3 (n / 3)]
    rw [hmod k] at hk
    have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
    interval_cases hkm : k % 3
    · simpa using hk
    · exfalso
      simp only [pow_one] at hk
      have h3 : faceSize S.r d2.symm = 3 := S.faceSize_C_symm hd2
      rw [← hk, ← S.r_inv_pp_eq_p_symm] at h3
      rcases S.C_opp_57 hd1 with ⟨_, h7⟩ | ⟨_, h5⟩ <;> omega
    · exfalso
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] at hk
      exact S.C_tip_ne_heart hd1 hd2 (congrArg (fun a : S.G.Dart => a.fst) hk)
  · rintro rfl
    exact Equiv.Perm.SameCycle.refl S.p d1

private lemma C_r_pp_eq {d : S.G.Dart} (hd : S.C d) :
    S.r (S.p (S.p d)) = (S.r (S.ρ d)).symm := by
  have h1 : S.r (S.p (S.p d)) = S.r⁻¹ (S.r (S.r (S.p (S.p d)))) := (S.r_inv_apply _).symm
  rw [h1, ← S.C_pp_τ hd, S.r_inv_pp_eq_p_symm]
  rfl

private lemma C_p_r_inv {d : S.G.Dart} (hd : S.C d) :
    S.p (S.r⁻¹ d) = S.r (S.p (S.p d)) := by
  rw [S.r_inv_eq_pp_symm (S.faceSize_C hd), S.p_apply, SimpleGraph.Dart.symm_symm]

private lemma C_p_r_pp {d : S.G.Dart} (hd : S.C d) :
    S.p (S.r (S.p (S.p d))) = S.r (S.r (S.ρ d)) := by
  rw [S.C_r_pp_eq hd, S.p_apply, SimpleGraph.Dart.symm_symm]

private lemma C_faceSize_ρ_flip {d : S.G.Dart} (hd : S.C d) :
    faceSize S.r (S.r (S.r (S.ρ d))) + faceSize S.r (S.r (S.r d)) = 12 := by
  have heq : faceSize S.r (S.r (S.r (S.ρ d))) = faceSize S.r (S.r⁻¹ d) := by
    rw [← S.C_p_r_pp hd, S.faceSize_p, ← S.C_p_r_inv hd, S.faceSize_p]
  rw [heq]
  rcases S.C_adj_57 hd with ⟨h5, h7⟩ | ⟨h7, h5⟩ <;> omega

private lemma C_faceSize_symm_eq {d : S.G.Dart} (hd : S.C d) :
    faceSize S.r (S.r (S.r d.symm)) = faceSize S.r (S.r (S.r d)) := by
  have h1 : faceSize S.r (S.r⁻¹ (S.p (S.p d))) = faceSize S.r (S.r (S.r d.symm)) := by
    rw [S.r_inv_pp_eq_p_symm, ← S.faceSize_p, S.p_apply,
      SimpleGraph.Dart.symm_symm, S.p_apply]
  have h2 : faceSize S.r (S.r (S.p (S.p d))) = faceSize S.r (S.r⁻¹ d) := by
    rw [← S.C_p_r_inv hd, S.faceSize_p]
  rw [← h1]
  rcases S.C_opp_57 hd with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases S.C_adj_57 hd with ⟨hc, hd'⟩ | ⟨hc, hd'⟩ <;> omega

private def ρC : Equiv.Perm {d : S.G.Dart // S.C d} :=
  { toFun := fun d => ⟨S.ρ d.1, S.C_ρ d.2⟩
    invFun := fun d => ⟨S.τ d.1.symm, S.C_τ (S.C_symm d.2)⟩
    left_inv := fun d => Subtype.ext (by
      change S.τ ((S.τ d.1).symm).symm = d.1
      rw [SimpleGraph.Dart.symm_symm, S.C_τ_invol d.2])
    right_inv := fun d => Subtype.ext (by
      change (S.τ (S.τ d.1.symm)).symm = d.1
      rw [S.C_τ_invol (S.C_symm d.2), SimpleGraph.Dart.symm_symm]) }

private lemma C_faceSize_ρC_pow (a : {d : S.G.Dart // S.C d}) (n : ℕ) :
    faceSize S.r (S.r (S.r ((S.ρC ^ n) a).1)) =
      if n % 2 = 0 then faceSize S.r (S.r (S.r a.1))
      else 12 - faceSize S.r (S.r (S.r a.1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hflip := S.C_faceSize_ρ_flip ((S.ρC ^ n) a).2
    have h57 : faceSize S.r (S.r (S.r a.1)) = 5 ∨ faceSize S.r (S.r (S.r a.1)) = 7 := by
      rcases S.C_adj_57 a.2 with ⟨h5, _⟩ | ⟨h7, _⟩
      · exact Or.inl h5
      · exact Or.inr h7
    change faceSize S.r (S.r (S.r (S.ρ ((S.ρC ^ n) a).1))) = _
    by_cases h0 : n % 2 = 0
    · rw [if_pos h0] at ih
      rw [if_neg (by omega)]
      omega
    · rw [if_neg h0] at ih
      rw [if_pos (by omega)]
      omega

private lemma even_of_ρC_pow_eq (a : {d : S.G.Dart // S.C d}) {n : ℕ}
    (h : (S.ρC ^ n) a = a) : 2 ∣ n := by
  have hfs := congrArg (fun d : {d : S.G.Dart // S.C d} => faceSize S.r (S.r (S.r d.1))) h
  rw [S.C_faceSize_ρC_pow a n] at hfs
  have h57 : faceSize S.r (S.r (S.r a.1)) = 5 ∨ faceSize S.r (S.r (S.r a.1)) = 7 := by
    rcases S.C_adj_57 a.2 with ⟨h5, _⟩ | ⟨h7, _⟩
    · exact Or.inl h5
    · exact Or.inr h7
  by_cases h0 : n % 2 = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [if_neg h0] at hfs
    omega

private lemma even_orbSize_ρC (a : {d : S.G.Dart // S.C d}) : 2 ∣ orbSize S.ρC a :=
  S.even_of_ρC_pow_eq a (pow_orbSize_eq_self S.ρC a).1

private lemma C_orbit_dichotomy (d : {d : S.G.Dart // S.C d}) :
    S.ρC.SameCycle ⟨S.x, S.C_x⟩ d ∨ S.ρC.SameCycle ⟨S.x.symm, S.C_symm S.C_x⟩ d := by
  rcases d with ⟨d, hd⟩
  induction hd with
  | refl => exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
  | tail hd1 hstep ih =>
    have hsymm_ρ : ∀ a : {d : S.G.Dart // S.C d},
        S.ρC ⟨a.1.symm, S.C_symm a.2⟩ = ⟨(S.ρC⁻¹ a).1.symm, S.C_symm (S.ρC⁻¹ a).2⟩ :=
      fun _ => Subtype.ext rfl
    have hsame_symm : ∀ a b : {d : S.G.Dart // S.C d}, S.ρC.SameCycle a b →
        S.ρC.SameCycle ⟨a.1.symm, S.C_symm a.2⟩ ⟨b.1.symm, S.C_symm b.2⟩ := by
      intro a b hab
      obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
      clear hab
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k ihk =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hstep1 : S.ρC.SameCycle ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩
            ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
          refine ⟨-1, ?_⟩
          have h1 := hsymm_ρ (S.ρC ((S.ρC ^ k) a))
          have hinv : S.ρC⁻¹ (S.ρC ((S.ρC ^ k) a)) = (S.ρC ^ k) a := S.ρC.symm_apply_apply _
          rw [hinv] at h1
          have h2 : S.ρC⁻¹ ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩ =
              ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
            apply S.ρC.injective
            rw [h1]
            exact S.ρC.apply_symm_apply _
          simpa using h2
        exact ihk.trans hstep1
    rcases hstep with rfl | rfl
    · rcases ih with h1 | h2
      · exact Or.inr (hsame_symm _ _ h1)
      · left
        have h3 := hsame_symm _ _ h2
        simpa only [SimpleGraph.Dart.symm_symm] using h3
    · rcases ih with h1 | h2
      · right
        have h1' : S.ρC.SameCycle ⟨S.x, S.C_x⟩ ⟨(S.τ _).symm, S.C_symm (S.C_τ hd1)⟩ :=
          h1.trans ⟨1, by rfl⟩
        have h3 := hsame_symm _ _ h1'
        simpa only [SimpleGraph.Dart.symm_symm] using h3
      · left
        have h2' : S.ρC.SameCycle ⟨S.x.symm, S.C_symm S.C_x⟩
            ⟨(S.τ _).symm, S.C_symm (S.C_τ hd1)⟩ := h2.trans ⟨1, by rfl⟩
        have h3 := hsame_symm _ _ h2'
        simpa only [SimpleGraph.Dart.symm_symm] using h3

end Setup

end Necklace

section CutMap

namespace Setup

variable (S : Setup)

private def σC : Equiv.Perm {d : S.G.Dart // S.C d} :=
  { toFun := fun d => ⟨d.1.symm, S.C_symm d.2⟩
    invFun := fun d => ⟨d.1.symm, S.C_symm d.2⟩
    left_inv := fun d => Subtype.ext (SimpleGraph.Dart.symm_symm d.1)
    right_inv := fun d => Subtype.ext (SimpleGraph.Dart.symm_symm d.1) }

private def τC : Equiv.Perm {d : S.G.Dart // S.C d} :=
  { toFun := fun d => ⟨S.τ d.1, S.C_τ d.2⟩
    invFun := fun d => ⟨S.τ d.1, S.C_τ d.2⟩
    left_inv := fun d => Subtype.ext (S.C_τ_invol d.2)
    right_inv := fun d => Subtype.ext (S.C_τ_invol d.2) }

private noncomputable def kNum : ℕ := cycleCount S.σC

private lemma card_C_eq : Fintype.card {d : S.G.Dart // S.C d} = 2 * S.kNum :=
  card_eq_two_mul_cycleCount_of_fpf_invol
    (fun d => Subtype.ext (SimpleGraph.Dart.symm_symm d.1))
    (fun d h => SimpleGraph.Dart.symm_ne d.1 (congrArg Subtype.val h))

private lemma card_τC_eq : cycleCount S.τC = S.kNum := by
  have h1 := card_eq_two_mul_cycleCount_of_fpf_invol (σ := S.τC)
    (fun d => Subtype.ext (S.C_τ_invol d.2))
    (fun d h => S.C_τ_ne d.2 (congrArg Subtype.val h))
  have h2 := S.card_C_eq
  omega

private def isTip (v : Fin 209) : Prop :=
  ∃ c : S.G.Dart, S.C c ∧ (S.p (S.p c)).fst = v

private lemma card_isTip_eq : Fintype.card {v : Fin 209 // S.isTip v} = S.kNum := by
  have hsame : ∀ a b : {d : S.G.Dart // S.C d}, S.τC.SameCycle a b ↔ b = a ∨ b = S.τC a := by
    intro a b
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
      clear h
      have hpow : ∀ m : ℕ, (S.τC ^ m) a = if m % 2 = 0 then a else S.τC a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          by_cases h0 : m % 2 = 0
          · rw [if_pos h0, if_neg (by omega)]
          · rw [if_neg h0, if_pos (by omega)]
            exact Subtype.ext (S.C_τ_invol a.2)
      rw [hpow n]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
  let e : Quot S.τC.SameCycle ≃ {v : Fin 209 // S.isTip v} :=
    { toFun := Quot.lift (fun c => ⟨(S.p (S.p c.1)).fst, ⟨c.1, c.2, rfl⟩⟩) (by
        intro a b hab
        rcases (hsame a b).mp hab with rfl | rfl
        · rfl
        · exact Subtype.ext ((S.C_tip_eq_iff a.2 (S.C_τ a.2)).mpr (Or.inr rfl)))
      invFun := fun v => Quot.mk S.τC.SameCycle ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
      left_inv := by
        intro q
        refine Quot.inductionOn q fun a => ?_
        dsimp only
        have hspec := Classical.choose_spec (⟨a.1, a.2, rfl⟩ : S.isTip (S.p (S.p a.1)).fst)
        have hiff := (S.C_tip_eq_iff a.2 hspec.1).mp hspec.2.symm
        apply Quot.sound
        rw [hsame]
        rcases hiff with heq | heq
        · left; exact Subtype.ext heq.symm
        · right
          apply Subtype.ext
          change a.1 = S.τ (Classical.choose _)
          rw [heq, S.C_τ_invol a.2]
      right_inv := by
        rintro ⟨v, hv⟩
        exact Subtype.ext (Classical.choose_spec hv).2 }
  rw [← S.card_τC_eq]
  unfold cycleCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

private lemma kNum_le_209 : S.kNum ≤ 209 := by
  rw [← S.card_isTip_eq]
  calc Fintype.card {v : Fin 209 // S.isTip v}
      ≤ Fintype.card (Fin 209) := Fintype.card_subtype_le _
    _ = 209 := Fintype.card_fin 209

private abbrev DCut : Type := {d : S.G.Dart // ¬ S.C d}

private def σCut : Equiv.Perm S.DCut :=
  { toFun := fun d => ⟨d.1.symm, fun h => d.2 (by simpa using S.C_symm h)⟩
    invFun := fun d => ⟨d.1.symm, fun h => d.2 (by simpa using S.C_symm h)⟩
    left_inv := fun d => Subtype.ext (SimpleGraph.Dart.symm_symm d.1)
    right_inv := fun d => Subtype.ext (SimpleGraph.Dart.symm_symm d.1) }

private lemma σCut_invol (a : S.DCut) : S.σCut (S.σCut a) = a :=
  Subtype.ext (SimpleGraph.Dart.symm_symm a.1)

private lemma σCut_ne (a : S.DCut) : S.σCut a ≠ a :=
  fun h => SimpleGraph.Dart.symm_ne a.1 (congrArg Subtype.val h)

private lemma not_C_r_of_C {c : S.G.Dart} (hc : S.C c) : ¬ S.C (S.r c) := by
  intro h
  have h1 := S.C_eq_of_fst_eq hc h (S.r_fst c).symm
  exact (S.deg4_structure (S.vec_C_fst hc) rfl).2.2.1.1 h1

private lemma not_C_r2_of_C {c : S.G.Dart} (hc : S.C c) : ¬ S.C (S.r (S.r c)) := by
  intro h
  have h1 := S.C_eq_of_fst_eq hc h (by rw [S.r_fst, S.r_fst])
  exact (S.deg4_structure (S.vec_C_fst hc) rfl).2.2.1.2.1 h1

private lemma not_C_r_inv_of_C {c : S.G.Dart} (hc : S.C c) : ¬ S.C (S.r⁻¹ c) := by
  intro h
  have h1 := S.C_eq_of_fst_eq hc h (S.r_inv_fst c).symm
  rw [S.r_inv_eq_r3_C hc] at h1
  exact (S.deg4_structure (S.vec_C_fst hc) rfl).2.2.1.2.2.1 h1

private lemma not_C_of_isTip {d : S.G.Dart} (ht : S.isTip d.fst) : ¬ S.C d := by
  rintro hd
  obtain ⟨c, hc, hcf⟩ := ht
  exact S.C_tip_ne_heart hc hd hcf

private lemma not_C_pp_of_C {c : S.G.Dart} (hc : S.C c) : ¬ S.C (S.p (S.p c)) :=
  S.not_C_of_isTip ⟨c, hc, rfl⟩

private lemma not_C_r_pp_of_C {c : S.G.Dart} (hc : S.C c) : ¬ S.C (S.r (S.p (S.p c))) :=
  S.not_C_of_isTip ⟨c, hc, (S.r_fst _).symm⟩

private lemma isTip_r_pp {c : S.G.Dart} (hc : S.C c) : S.isTip (S.r (S.p (S.p c))).fst :=
  ⟨c, hc, (S.r_fst _).symm⟩

private lemma not_exists_r_pp_of_faceSize3 {d : S.G.Dart} (h3 : faceSize S.r d = 3) :
    ¬ ∃ c : S.G.Dart, S.C c ∧ d = S.r (S.p (S.p c)) := by
  rintro ⟨c, hc, rfl⟩
  rcases S.C_opp_57 hc with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega

private lemma not_exists_pp_of_r_pp {c : S.G.Dart} (hc : S.C c) :
    ¬ ∃ c' : S.G.Dart, S.C c' ∧ S.r (S.p (S.p c)) = S.p (S.p c') := by
  rintro ⟨c', hc', heq⟩
  have h3 : faceSize S.r (S.r (S.p (S.p c))) = 3 := by
    rw [heq, S.faceSize_p, S.faceSize_p, S.faceSize_C hc']
  rcases S.C_opp_57 hc with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega

private lemma not_C_r_of_isTip {d : S.G.Dart} (ht : S.isTip d.fst) : ¬ S.C (S.r d) :=
  S.not_C_of_isTip (by rwa [S.r_fst])

private lemma not_C_r_inv_of_isTip {d : S.G.Dart} (ht : S.isTip d.fst) : ¬ S.C (S.r⁻¹ d) :=
  S.not_C_of_isTip (by rwa [S.r_inv_fst])

private noncomputable def rCutFun (d : S.G.Dart) : S.G.Dart :=
  if S.C (S.r d) then S.r (S.r d)
  else if ∃ c, S.C c ∧ d = S.r (S.p (S.p c)) then S.r⁻¹ d
  else S.r d

private noncomputable def rCutInvFun (d : S.G.Dart) : S.G.Dart :=
  if S.C (S.r⁻¹ d) then S.r⁻¹ (S.r⁻¹ d)
  else if ∃ c, S.C c ∧ d = S.p (S.p c) then S.r d
  else S.r⁻¹ d

private lemma rCutFun_fst (d : S.G.Dart) : (S.rCutFun d).fst = d.fst := by
  unfold rCutFun
  split_ifs
  · rw [S.r_fst, S.r_fst]
  · exact S.r_inv_fst d
  · exact S.r_fst d

private lemma rCutFun_not_C {d : S.G.Dart} (hd : ¬ S.C d) : ¬ S.C (S.rCutFun d) := by
  unfold rCutFun
  split_ifs with h1 h2
  · exact S.not_C_r_of_C h1
  · obtain ⟨c, hc, rfl⟩ := h2
    rw [S.r_inv_apply]
    exact S.not_C_pp_of_C hc
  · exact h1

private lemma rCutInvFun_not_C {d : S.G.Dart} (hd : ¬ S.C d) : ¬ S.C (S.rCutInvFun d) := by
  unfold rCutInvFun
  split_ifs with h1 h2
  · exact S.not_C_r_inv_of_C h1
  · obtain ⟨c, hc, rfl⟩ := h2
    exact S.not_C_r_pp_of_C hc
  · exact h1

private lemma rCutInvFun_rCutFun {d : S.G.Dart} (hd : ¬ S.C d) :
    S.rCutInvFun (S.rCutFun d) = d := by
  unfold rCutFun rCutInvFun
  by_cases h1 : S.C (S.r d)
  · rw [if_pos h1, S.r_inv_apply, if_pos h1, S.r_inv_apply]
  · rw [if_neg h1]
    by_cases h2 : ∃ c, S.C c ∧ d = S.r (S.p (S.p c))
    · rw [if_pos h2]
      obtain ⟨c, hc, rfl⟩ := h2
      rw [S.r_inv_apply]
      have hnt : ¬ S.C (S.r⁻¹ (S.p (S.p c))) := S.not_C_r_inv_of_isTip ⟨c, hc, rfl⟩
      rw [if_neg hnt, if_pos ⟨c, hc, rfl⟩]
    · rw [if_neg h2, S.r_inv_apply, if_neg hd]
      have h3 : ¬ ∃ c, S.C c ∧ S.r d = S.p (S.p c) := by
        rintro ⟨c, hc, heq⟩
        have hinv : d = S.r⁻¹ (S.p (S.p c)) := by
          apply S.r.injective; rw [S.r_apply_inv]; exact heq
        have h3' : d = S.r (S.p (S.p (S.τ c))) := by
          rw [hinv, S.r_inv_eq_r3_C_tip hc, S.C_pp_τ hc]
        exact h2 ⟨S.τ c, S.C_τ hc, h3'⟩
      rw [if_neg h3]

private lemma rCutFun_rCutInvFun {d : S.G.Dart} (hd : ¬ S.C d) :
    S.rCutFun (S.rCutInvFun d) = d := by
  unfold rCutInvFun rCutFun
  by_cases h1 : S.C (S.r⁻¹ d)
  · rw [if_pos h1, S.r_apply_inv, if_pos h1, S.r_apply_inv]
  · rw [if_neg h1]
    by_cases h2 : ∃ c, S.C c ∧ d = S.p (S.p c)
    · rw [if_pos h2]
      obtain ⟨c, hc, rfl⟩ := h2
      have hnt : ¬ S.C (S.r (S.r (S.p (S.p c)))) := S.not_C_r_of_isTip (S.isTip_r_pp hc)
      rw [if_neg hnt, if_pos ⟨c, hc, rfl⟩, S.r_inv_apply]
    · rw [if_neg h2, S.r_apply_inv, if_neg hd]
      have h3 : ¬ ∃ c, S.C c ∧ S.r⁻¹ d = S.r (S.p (S.p c)) := by
        rintro ⟨c, hc, heq⟩
        have hd_eq : d = S.p (S.p (S.τ c)) := by
          rw [S.C_pp_τ hc]
          have h' := congrArg S.r heq
          rw [S.r_apply_inv] at h'
          exact h'
        exact h2 ⟨S.τ c, S.C_τ hc, hd_eq⟩
      rw [if_neg h3]

private noncomputable def rCut : Equiv.Perm S.DCut :=
  { toFun := fun d => ⟨S.rCutFun d.1, S.rCutFun_not_C d.2⟩
    invFun := fun d => ⟨S.rCutInvFun d.1, S.rCutInvFun_not_C d.2⟩
    left_inv := fun d => Subtype.ext (S.rCutInvFun_rCutFun d.2)
    right_inv := fun d => Subtype.ext (S.rCutFun_rCutInvFun d.2) }

private noncomputable def pCut : Equiv.Perm S.DCut := S.rCut * S.σCut

private lemma rCut_fst (a : S.DCut) : (S.rCut a).1.fst = a.1.fst := S.rCutFun_fst a.1

private lemma rCut_sameCycle_fst {a b : S.DCut} (h : S.rCut.SameCycle a b) : a.1.fst = b.1.fst := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, S.rCut_fst, ih]

private lemma rCut_pp {c : S.G.Dart} (hc : S.C c) :
    (S.rCut ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩).1 = S.r (S.p (S.p c)) := by
  change S.rCutFun (S.p (S.p c)) = S.r (S.p (S.p c))
  unfold rCutFun
  rw [if_neg (S.not_C_r_pp_of_C hc),
    if_neg (S.not_exists_r_pp_of_faceSize3 (by rw [S.faceSize_p, S.faceSize_p, S.faceSize_C hc]))]

private lemma rCut_r_pp {c : S.G.Dart} (hc : S.C c) :
    (S.rCut ⟨S.r (S.p (S.p c)), S.not_C_r_pp_of_C hc⟩).1 = S.p (S.p c) := by
  change S.rCutFun (S.r (S.p (S.p c))) = S.p (S.p c)
  unfold rCutFun
  rw [if_neg (S.not_C_r_of_isTip (S.isTip_r_pp hc)), if_pos ⟨c, hc, rfl⟩, S.r_inv_apply]

private lemma rCut_r_inv_C {c : S.G.Dart} (hc : S.C c) :
    (S.rCut ⟨S.r⁻¹ c, S.not_C_r_inv_of_C hc⟩).1 = S.r c := by
  change S.rCutFun (S.r⁻¹ c) = S.r c
  unfold rCutFun
  rw [S.r_apply_inv, if_pos hc]

private lemma rCut_r_C {c : S.G.Dart} (hc : S.C c) :
    (S.rCut ⟨S.r c, S.not_C_r_of_C hc⟩).1 = S.r (S.r c) := by
  change S.rCutFun (S.r c) = S.r (S.r c)
  unfold rCutFun
  have h1 : ¬ S.C (S.r (S.r c)) := S.not_C_r2_of_C hc
  have h2 : ¬ ∃ c', S.C c' ∧ S.r c = S.r (S.p (S.p c')) := by
    rintro ⟨c', hc', heq⟩
    have hf := congrArg (fun a : S.G.Dart => a.fst) heq
    rw [S.r_fst, S.r_fst] at hf
    exact S.C_tip_ne_heart hc' hc hf.symm
  rw [if_neg h1, if_neg h2]

private lemma rCut_r2_C {c : S.G.Dart} (hc : S.C c) :
    (S.rCut ⟨S.r (S.r c), S.not_C_r2_of_C hc⟩).1 = S.r⁻¹ c := by
  change S.rCutFun (S.r (S.r c)) = S.r⁻¹ c
  unfold rCutFun
  rw [← S.r_inv_eq_r3_C hc]
  have h1 : ¬ S.C (S.r⁻¹ c) := S.not_C_r_inv_of_C hc
  have h2 : ¬ ∃ c', S.C c' ∧ S.r (S.r c) = S.r (S.p (S.p c')) := by
    rintro ⟨c', hc', heq⟩
    have hf := congrArg (fun a : S.G.Dart => a.fst) heq
    rw [S.r_fst, S.r_fst, S.r_fst] at hf
    exact S.C_tip_ne_heart hc' hc hf.symm
  rw [if_neg h1, if_neg h2]

private lemma rCut_sameCycle_of_not_isTip {a b : S.DCut} (hnt : ¬ S.isTip a.1.fst)
    (hfst : a.1.fst = b.1.fst) : S.rCut.SameCycle a b := by
  by_cases hc_ex : ∃ c, S.C c ∧ c.fst = a.1.fst
  · obtain ⟨c, hc, hcf⟩ := hc_ex
    have hmem : ∀ x : S.DCut, x.1.fst = c.fst →
        x = ⟨S.r c, S.not_C_r_of_C hc⟩ ∨ x = ⟨S.r (S.r c), S.not_C_r2_of_C hc⟩ ∨
        x = ⟨S.r⁻¹ c, S.not_C_r_inv_of_C hc⟩ := by
      intro x hx
      have h4 := (S.deg4_structure (S.vec_C_fst hc) rfl).2.2.2.1 x.1 |>.mp hx
      rcases h4 with h | h | h | h
      · exact absurd (h ▸ hc) x.2
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext (h.trans (S.r_inv_eq_r3_C hc).symm)))
    have h01 : S.rCut.SameCycle ⟨S.r c, S.not_C_r_of_C hc⟩ ⟨S.r (S.r c), S.not_C_r2_of_C hc⟩ :=
      ⟨1, by simpa using Subtype.ext (S.rCut_r_C hc)⟩
    have h12 : S.rCut.SameCycle ⟨S.r (S.r c), S.not_C_r2_of_C hc⟩ ⟨S.r⁻¹ c, S.not_C_r_inv_of_C hc⟩ :=
      ⟨1, by simpa using Subtype.ext (S.rCut_r2_C hc)⟩
    have hto : ∀ x : S.DCut, x.1.fst = c.fst →
        S.rCut.SameCycle ⟨S.r c, S.not_C_r_of_C hc⟩ x := by
      intro x hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12
    exact (hto a hcf.symm).symm.trans (hto b (hfst.symm.trans hcf.symm))
  · have hstep : ∀ x : S.DCut, x.1.fst = a.1.fst → (S.rCut x).1 = S.r x.1 := by
      intro x hx
      change S.rCutFun x.1 = S.r x.1
      unfold rCutFun
      have h1 : ¬ S.C (S.r x.1) := fun h => hc_ex ⟨S.r x.1, h, by rw [S.r_fst, hx]⟩
      have h2 : ¬ ∃ c, S.C c ∧ x.1 = S.r (S.p (S.p c)) := by
        rintro ⟨c, hc, heq⟩
        exact hnt ⟨c, hc, by rw [← hx, heq, S.r_fst]⟩
      rw [if_neg h1, if_neg h2]
    have hpow : ∀ n : ℕ, ((S.rCut ^ n) a).1 = (S.r ^ n) a.1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        have hfst_n : ((S.rCut ^ n) a).1.fst = a.1.fst :=
          (S.rCut_sameCycle_fst (sameCycle_iff_exists_nat_pow.mpr ⟨n, rfl⟩)).symm
        rw [hstep _ hfst_n, ih]
    obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp ((S.hr a.1 b.1).mpr hfst)
    exact sameCycle_iff_exists_nat_pow.mpr ⟨n, Subtype.ext ((hpow n).trans hn)⟩

private lemma exists_dcut_at_vertex (v : Fin 209) : ∃ a : S.DCut, a.1.fst = v := by
  have hdeg : 3 ≤ Nat.card (S.G.neighborSet v) := S.hPCC.2.1 v
  have hne : (S.G.neighborSet v).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hdeg
    simp at hdeg
  obtain ⟨u, hu⟩ := hne
  let d : S.G.Dart := ⟨(v, u), hu⟩
  by_cases hd : S.C d
  · exact ⟨⟨S.r d, S.not_C_r_of_C hd⟩, S.r_fst d⟩
  · exact ⟨⟨d, hd⟩, rfl⟩

private lemma cycleCount_σCut : cycleCount S.σCut + S.kNum = Nat.card S.G.edgeSet := by
  have htot : cycleCount S.σ = Nat.card S.G.edgeSet := by
    let e : Quot S.σ.SameCycle ≃ S.G.edgeSet :=
      { toFun := Quot.lift (fun d => ⟨s(d.fst, d.snd), d.adj⟩) (by
          intro a b hab
          obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
          clear hab
          have hpow : ∀ n : ℕ, (S.σ ^ n) a = if n % 2 = 0 then a else a.symm := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih]
              by_cases h0 : n % 2 = 0
              · rw [if_pos h0, if_neg (by omega)]; rfl
              · rw [if_neg h0, if_pos (by omega)]; exact SimpleGraph.Dart.symm_symm a
          rw [hpow k]
          split_ifs
          · rfl
          · exact Subtype.ext (Sym2.eq_swap))
        invFun := fun ed =>
          Quot.mk S.σ.SameCycle ⟨(ed.1.out.1, ed.1.out.2), by
            have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
            have hed : s(ed.1.out.1, ed.1.out.2) ∈ S.G.edgeSet := hout.symm ▸ ed.2
            exact hed⟩
        left_inv := by
          intro q
          refine Quot.inductionOn q fun d => ?_
          dsimp only
          have hout : s(s(d.fst, d.snd).out.1, s(d.fst, d.snd).out.2) = s(d.fst, d.snd) :=
            Quot.out_eq s(d.fst, d.snd)
          rw [Sym2.eq_iff] at hout
          rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · congr 1; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
          · have hsymm : (⟨(s(d.fst, d.snd).out.1, s(d.fst, d.snd).out.2),
                by rw [h1, h2]; exact d.symm.adj⟩ : S.G.Dart) = d.symm :=
              SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
            exact (congrArg (Quot.mk S.σ.SameCycle) hsymm).trans
              (Quot.sound (⟨1, rfl⟩ : S.σ.SameCycle d d.symm)).symm
        right_inv := by
          rintro ⟨ed, hed⟩
          exact Subtype.ext (Quot.out_eq ed) }
    unfold cycleCount
    exact Nat.card_congr e
  have hcard_tot := card_eq_two_mul_cycleCount_of_fpf_invol (σ := S.σ)
    (fun d => SimpleGraph.Dart.symm_symm d) (fun d => SimpleGraph.Dart.symm_ne d)
  have hcard_cut := card_eq_two_mul_cycleCount_of_fpf_invol S.σCut_invol S.σCut_ne
  have hcard_sum : Fintype.card S.DCut + Fintype.card {d : S.G.Dart // S.C d} = Fintype.card S.G.Dart := by
    have h1 : Fintype.card S.DCut = Fintype.card S.G.Dart - Fintype.card {d : S.G.Dart // S.C d} :=
      Fintype.card_subtype_compl (p := S.C)
    have h2 := Fintype.card_subtype_le (p := S.C)
    omega
  have hC := S.card_C_eq
  rw [htot] at hcard_tot
  rw [hcard_cut, hC, hcard_tot] at hcard_sum
  omega

private lemma cycleCount_rCut : cycleCount S.rCut = 209 + S.kNum := by
  have htip_cycle : ∀ a : S.DCut, S.isTip a.1.fst →
      ∃ c : S.G.Dart, S.C c ∧ (a.1 = S.p (S.p c) ∨ a.1 = S.r (S.p (S.p c))) := by
    rintro a ⟨c, hc, hcf⟩
    have h4 := (S.deg4_structure (S.vec_C_tip hc) rfl).2.2.2.1 a.1 |>.mp hcf.symm
    rcases h4 with h | h | h | h
    · exact ⟨c, hc, Or.inl h⟩
    · exact ⟨c, hc, Or.inr h⟩
    · exact ⟨S.τ c, S.C_τ hc, Or.inl (h.trans (S.C_pp_τ hc).symm)⟩
    · exact ⟨S.τ c, S.C_τ hc, Or.inr (h.trans (congrArg S.r (S.C_pp_τ hc).symm))⟩
  have htip_same : ∀ c1 c2 : S.G.Dart, (hc1 : S.C c1) → (hc2 : S.C c2) →
      S.rCut.SameCycle ⟨S.p (S.p c1), S.not_C_pp_of_C hc1⟩ ⟨S.p (S.p c2), S.not_C_pp_of_C hc2⟩ →
      c1 = c2 := by
    intro c1 c2 hc1 hc2 hsc
    obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    have hpow : ∀ m : ℕ, ((S.rCut ^ m) ⟨S.p (S.p c1), S.not_C_pp_of_C hc1⟩).1 =
        if m % 2 = 0 then S.p (S.p c1) else S.r (S.p (S.p c1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases h0 : m % 2 = 0
        · rw [if_pos h0] at ih
          rw [if_neg (by omega)]
          have hsub : (S.rCut ^ m) ⟨S.p (S.p c1), S.not_C_pp_of_C hc1⟩ =
              ⟨S.p (S.p c1), S.not_C_pp_of_C hc1⟩ := Subtype.ext ih
          rw [hsub]
          exact S.rCut_pp hc1
        · rw [if_neg h0] at ih
          rw [if_pos (by omega)]
          have hsub : (S.rCut ^ m) ⟨S.p (S.p c1), S.not_C_pp_of_C hc1⟩ =
              ⟨S.r (S.p (S.p c1)), S.not_C_r_pp_of_C hc1⟩ := Subtype.ext ih
          rw [hsub]
          exact S.rCut_r_pp hc1
    have hval := congrArg Subtype.val hn
    rw [hpow n] at hval
    by_cases h0 : n % 2 = 0
    · rw [if_pos h0] at hval
      exact S.p.injective (S.p.injective hval)
    · rw [if_neg h0] at hval
      exact absurd ⟨c2, hc2, hval⟩ (S.not_exists_pp_of_r_pp hc1)
  let e : Quot S.rCut.SameCycle ≃ {v : Fin 209 // ¬ S.isTip v} ⊕ {c : S.G.Dart // S.C c} :=
    { toFun := Quot.lift (fun a =>
        if hnt : S.isTip a.1.fst then
          let h := htip_cycle a hnt
          Sum.inr ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        else
          Sum.inl ⟨a.1.fst, hnt⟩) (by
        intro a b hab
        have hfst : a.1.fst = b.1.fst := S.rCut_sameCycle_fst hab
        by_cases hnt : S.isTip a.1.fst
        · have hnt' : S.isTip b.1.fst := hfst ▸ hnt
          rw [dif_pos hnt, dif_pos hnt']
          dsimp only
          congr 1
          apply Subtype.ext
          set ca := Classical.choose (htip_cycle a hnt)
          have hca := Classical.choose_spec (htip_cycle a hnt)
          set cb := Classical.choose (htip_cycle b hnt')
          have hcb := Classical.choose_spec (htip_cycle b hnt')
          have ha_sc : S.rCut.SameCycle ⟨S.p (S.p ca), S.not_C_pp_of_C hca.1⟩ a := by
            rcases hca.2 with h | h
            · exact ⟨0, by simpa using Subtype.ext h.symm⟩
            · exact ⟨1, by simpa using Subtype.ext ((S.rCut_pp hca.1).trans h.symm)⟩
          have hb_sc : S.rCut.SameCycle ⟨S.p (S.p cb), S.not_C_pp_of_C hcb.1⟩ b := by
            rcases hcb.2 with h | h
            · exact ⟨0, by simpa using Subtype.ext h.symm⟩
            · exact ⟨1, by simpa using Subtype.ext ((S.rCut_pp hcb.1).trans h.symm)⟩
          exact htip_same ca cb hca.1 hcb.1 (ha_sc.trans (hab.trans hb_sc.symm))
        · have hnt' : ¬ S.isTip b.1.fst := hfst ▸ hnt
          rw [dif_neg hnt, dif_neg hnt']
          congr 1; exact Subtype.ext hfst)
      invFun := fun s => match s with
        | Sum.inl v => Quot.mk S.rCut.SameCycle (Classical.choose (S.exists_dcut_at_vertex v.1))
        | Sum.inr c => Quot.mk S.rCut.SameCycle ⟨S.p (S.p c.1), S.not_C_pp_of_C c.2⟩
      left_inv := by
        intro q
        refine Quot.inductionOn q fun a => ?_
        dsimp only
        by_cases hnt : S.isTip a.1.fst
        · rw [dif_pos hnt]
          dsimp only
          set ca := Classical.choose (htip_cycle a hnt)
          have hca := Classical.choose_spec (htip_cycle a hnt)
          apply Quot.sound
          rcases hca.2 with h | h
          · exact ⟨0, by simpa using Subtype.ext h.symm⟩
          · exact ⟨1, by simpa using Subtype.ext ((S.rCut_pp hca.1).trans h.symm)⟩
        · rw [dif_neg hnt]
          dsimp only
          apply Quot.sound
          have hf := Classical.choose_spec (S.exists_dcut_at_vertex a.1.fst)
          exact S.rCut_sameCycle_of_not_isTip (by rwa [hf]) hf
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨c, hc⟩)
        · dsimp only
          have hf := Classical.choose_spec (S.exists_dcut_at_vertex v)
          have hnt : ¬ S.isTip (Classical.choose (S.exists_dcut_at_vertex v)).1.fst := by
            rwa [hf]
          rw [dif_neg hnt]
          congr 1; exact Subtype.ext hf
        · dsimp only
          have hnt : S.isTip (S.p (S.p c)).fst := ⟨c, hc, rfl⟩
          rw [dif_pos hnt]
          congr 1
          apply Subtype.ext
          set c' := Classical.choose (htip_cycle ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ hnt)
          have hc' := Classical.choose_spec (htip_cycle ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ hnt)
          rcases hc'.2 with h | h
          · exact S.p.injective (S.p.injective h.symm)
          · exact absurd ⟨c, hc, h.symm⟩ (S.not_exists_pp_of_r_pp hc'.1) }
  have hsum : Fintype.card {v : Fin 209 // ¬ S.isTip v} + Fintype.card {v : Fin 209 // S.isTip v} = 209 := by
    have h1 := Fintype.card_subtype_compl (p := S.isTip)
    have h2 := Fintype.card_subtype_le (p := S.isTip)
    rw [Fintype.card_fin] at h1 h2
    omega
  unfold cycleCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, S.card_C_eq]
  have htip := S.card_isTip_eq
  omega

private def isBnd (d : S.G.Dart) : Prop :=
  ∃ c : S.G.Dart, S.C c ∧ (d = S.p (S.p c) ∨ d = S.r c)

private lemma pCut_pp {c : S.G.Dart} (hc : S.C c) :
    (S.pCut ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩).1 = S.r c := by
  change (S.rCut (S.σCut ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩)).1 = S.r c
  have hsymm : S.σCut ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ = ⟨S.r⁻¹ c, S.not_C_r_inv_of_C hc⟩ :=
    Subtype.ext (S.r_inv_eq_pp_symm (S.faceSize_C hc)).symm
  rw [hsymm]
  exact S.rCut_r_inv_C hc

private lemma pCut_r_C {c : S.G.Dart} (hc : S.C c) :
    (S.pCut ⟨S.r c, S.not_C_r_of_C hc⟩).1 = S.p (S.p (S.ρC⁻¹ ⟨c, hc⟩).1) := by
  set c' := (S.ρC⁻¹ ⟨c, hc⟩).1
  have hc' : S.C c' := (S.ρC⁻¹ ⟨c, hc⟩).2
  have hρ : S.ρ c' = c := congrArg Subtype.val (S.ρC.apply_symm_apply ⟨c, hc⟩)
  change (S.rCut (S.σCut ⟨S.r c, S.not_C_r_of_C hc⟩)).1 = S.p (S.p c')
  have hsymm : S.σCut ⟨S.r c, S.not_C_r_of_C hc⟩ = ⟨S.r (S.p (S.p c')), S.not_C_r_pp_of_C hc'⟩ := by
    apply Subtype.ext
    change (S.r c).symm = S.r (S.p (S.p c'))
    rw [← hρ, S.C_r_pp_eq hc']
  rw [hsymm]
  exact S.rCut_r_pp hc'

private lemma pCut_eq_p_of_not_isBnd {a : S.DCut} (hnb : ¬ S.isBnd a.1) :
    (S.pCut a).1 = S.p a.1 := by
  change S.rCutFun a.1.symm = S.r a.1.symm
  unfold rCutFun
  have h1 : ¬ S.C (S.r a.1.symm) := by
    intro hc
    apply hnb
    refine ⟨S.r a.1.symm, hc, Or.inl ?_⟩
    have hinv := S.r_inv_eq_pp_symm (S.faceSize_C hc)
    rw [S.r_inv_apply] at hinv
    have := congrArg SimpleGraph.Dart.symm hinv
    simpa using this
  have h2 : ¬ ∃ c, S.C c ∧ a.1.symm = S.r (S.p (S.p c)) := by
    rintro ⟨c, hc, heq⟩
    apply hnb
    refine ⟨S.ρ c, S.C_ρ hc, Or.inr ?_⟩
    rw [S.C_r_pp_eq hc] at heq
    have := congrArg SimpleGraph.Dart.symm heq
    simpa using this
  rw [if_neg h1, if_neg h2]

private lemma isBnd_iff_sameCycle_C {a : S.DCut} :
    S.isBnd a.1 ↔ ∃ c : S.G.Dart, S.C c ∧ S.p.SameCycle c a.1 := by
  constructor
  · rintro ⟨c, hc, h | h⟩
    · exact ⟨c, hc, h ▸ ⟨2, by simp [pow_succ, Equiv.Perm.mul_apply]⟩⟩
    · exact ⟨c.symm, S.C_symm hc, h ▸ ⟨1, by simp [S.C_r_eq_p_symm]⟩⟩
  · rintro ⟨c, hc, hsc⟩
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    have hmod : ∀ n : ℕ, (S.p ^ n) c = (S.p ^ (n % 3)) c := by
      intro n
      have hdiv : n = n % 3 + 3 * (n / 3) := by omega
      have h3 : ∀ q : ℕ, (S.p ^ (3 * q)) c = c := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply]
          have hp3 : (S.p ^ 3) c = c := by
            simpa [pow_succ, Equiv.Perm.mul_apply] using S.p3_of_faceSize3 (S.faceSize_C hc)
          rw [hp3, ih]
      conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, h3 (n / 3)]
    rw [hmod k] at hk
    have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
    interval_cases hkm : k % 3
    · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
      exact absurd (hk ▸ hc) a.2
    · simp only [pow_one] at hk
      exact ⟨c.symm, S.C_symm hc, Or.inr (hk.symm.trans (by rw [S.p_apply]))⟩
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] at hk
      exact ⟨c, hc, Or.inl hk.symm⟩

private lemma pCut_isBnd_iff (a : S.DCut) : S.isBnd (S.pCut a).1 ↔ S.isBnd a.1 := by
  constructor
  · intro hb
    by_contra hna
    obtain ⟨c, hc, hsc⟩ := S.isBnd_iff_sameCycle_C.mp hb
    rw [S.pCut_eq_p_of_not_isBnd hna] at hsc
    exact hna (S.isBnd_iff_sameCycle_C.mpr ⟨c, hc, hsc.trans ⟨-1, by simp⟩⟩)
  · rintro ⟨c, hc, h | h⟩
    · have ha : a = ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ := Subtype.ext h
      rw [ha]
      exact ⟨c, hc, Or.inr (S.pCut_pp hc)⟩
    · have ha : a = ⟨S.r c, S.not_C_r_of_C hc⟩ := Subtype.ext h
      rw [ha]
      exact ⟨(S.ρC⁻¹ ⟨c, hc⟩).1, (S.ρC⁻¹ ⟨c, hc⟩).2, Or.inl (S.pCut_r_C hc)⟩

private lemma pCut_pp_pow (c : {d : S.G.Dart // S.C d}) (n : ℕ) :
    ((S.pCut ^ (2 * n)) ⟨S.p (S.p c.1), S.not_C_pp_of_C c.2⟩).1 =
      S.p (S.p ((S.ρC⁻¹ ^ n) c).1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    have hsub : (S.pCut ^ (2 * n)) ⟨S.p (S.p c.1), S.not_C_pp_of_C c.2⟩ =
        ⟨S.p (S.p ((S.ρC⁻¹ ^ n) c).1), S.not_C_pp_of_C ((S.ρC⁻¹ ^ n) c).2⟩ := Subtype.ext ih
    rw [hsub]
    have hstep1 : S.pCut ⟨S.p (S.p ((S.ρC⁻¹ ^ n) c).1), S.not_C_pp_of_C ((S.ρC⁻¹ ^ n) c).2⟩ =
        ⟨S.r ((S.ρC⁻¹ ^ n) c).1, S.not_C_r_of_C ((S.ρC⁻¹ ^ n) c).2⟩ :=
      Subtype.ext (S.pCut_pp ((S.ρC⁻¹ ^ n) c).2)
    rw [hstep1, S.pCut_r_C ((S.ρC⁻¹ ^ n) c).2, pow_succ', Equiv.Perm.mul_apply]

private lemma pCut_sameCycle_pp_iff (c1 c2 : {d : S.G.Dart // S.C d}) :
    S.pCut.SameCycle ⟨S.p (S.p c1.1), S.not_C_pp_of_C c1.2⟩
      ⟨S.p (S.p c2.1), S.not_C_pp_of_C c2.2⟩ ↔ S.ρC.SameCycle c1 c2 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := sameCycle_iff_exists_nat_pow.mp h
    by_cases heven : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq] at hm
      have hval := congrArg Subtype.val hm
      rw [S.pCut_pp_pow c1 (m / 2)] at hval
      have hceq : (S.ρC⁻¹ ^ (m / 2)) c1 = c2 := Subtype.ext (S.p.injective (S.p.injective hval))
      exact ⟨-((m / 2 : ℕ) : ℤ), by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hceq⟩
    · exfalso
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      rw [hm_eq, pow_succ', Equiv.Perm.mul_apply] at hm
      have hsub : (S.pCut ^ (2 * (m / 2))) ⟨S.p (S.p c1.1), S.not_C_pp_of_C c1.2⟩ =
          ⟨S.p (S.p ((S.ρC⁻¹ ^ (m / 2)) c1).1), S.not_C_pp_of_C ((S.ρC⁻¹ ^ (m / 2)) c1).2⟩ :=
        Subtype.ext (S.pCut_pp_pow c1 (m / 2))
      rw [hsub] at hm
      have hval := congrArg Subtype.val hm
      rw [S.pCut_pp ((S.ρC⁻¹ ^ (m / 2)) c1).2] at hval
      have hfst := congrArg (fun a : S.G.Dart => a.fst) hval
      rw [S.r_fst] at hfst
      exact S.C_tip_ne_heart c2.2 ((S.ρC⁻¹ ^ (m / 2)) c1).2 hfst.symm
  · intro h
    have hinv : S.ρC⁻¹.SameCycle c1 c2 := by
      obtain ⟨z, rfl⟩ := h
      exact ⟨-z, by simp⟩
    obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hinv
    exact sameCycle_iff_exists_nat_pow.mpr ⟨2 * n, Subtype.ext (by rw [S.pCut_pp_pow c1 n, hn])⟩

private lemma cycleCount_pCut :
    cycleCount S.pCut + 2 * S.kNum = cycleCount S.p + cycleCount S.ρC := by
  have hp_not_bnd : ∀ {a b : S.DCut}, ¬ S.isBnd a.1 →
      (S.pCut.SameCycle a b ↔ S.p.SameCycle a.1 b.1) := by
    intro a b hna
    have hpow : ∀ n : ℕ, ((S.pCut ^ n) a).1 = (S.p ^ n) a.1 ∧ ¬ S.isBnd ((S.pCut ^ n) a).1 := by
      intro n
      induction n with
      | zero => exact ⟨rfl, hna⟩
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        have hnb' : ¬ S.isBnd (S.pCut ((S.pCut ^ n) a)).1 := by
          rw [S.pCut_isBnd_iff]; exact ih.2
        exact ⟨by rw [S.pCut_eq_p_of_not_isBnd ih.2, ih.1], hnb'⟩
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
      exact sameCycle_iff_exists_nat_pow.mpr ⟨n, (hpow n).1.symm⟩
    · intro h
      obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp h
      exact sameCycle_iff_exists_nat_pow.mpr ⟨n, Subtype.ext ((hpow n).1.trans hn)⟩
  let notCface (q : Quot S.p.SameCycle) : Prop :=
    ∀ c : S.G.Dart, S.C c → q ≠ Quot.mk S.p.SameCycle c
  have hnotBnd_iff : ∀ a : S.DCut, ¬ S.isBnd a.1 ↔ notCface (Quot.mk S.p.SameCycle a.1) := by
    intro a
    rw [S.isBnd_iff_sameCycle_C]
    constructor
    · intro h c hc heq
      exact h ⟨c, hc, (sameCycle_of_quot_eq heq).symm⟩
    · rintro h ⟨c, hc, hsc⟩
      exact h c hc (Quot.sound hsc.symm)
  let e : Quot S.pCut.SameCycle ≃ {q : Quot S.p.SameCycle // notCface q} ⊕ Quot S.ρC.SameCycle :=
    { toFun := Quot.lift (fun a =>
        if hb : S.isBnd a.1 then
          Sum.inr (Quot.mk S.ρC.SameCycle ⟨Classical.choose hb, (Classical.choose_spec hb).1⟩)
        else
          Sum.inl ⟨Quot.mk S.p.SameCycle a.1, (hnotBnd_iff a).mp hb⟩) (by
        intro a b hab
        have hsame_b : S.isBnd a.1 ↔ S.isBnd b.1 := by
          obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
          clear hab
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, S.pCut_isBnd_iff]; exact ih
        by_cases hb : S.isBnd a.1
        · have hb' : S.isBnd b.1 := hsame_b.mp hb
          rw [dif_pos hb, dif_pos hb']
          congr 1
          apply Quot.sound
          set ca : {d : S.G.Dart // S.C d} := ⟨Classical.choose hb, (Classical.choose_spec hb).1⟩
          set cb : {d : S.G.Dart // S.C d} := ⟨Classical.choose hb', (Classical.choose_spec hb').1⟩
          have ha_sc : S.pCut.SameCycle ⟨S.p (S.p ca.1), S.not_C_pp_of_C ca.2⟩ a := by
            rcases (Classical.choose_spec hb).2 with h | h
            · have h2 : (⟨S.p (S.p ca.1), S.not_C_pp_of_C ca.2⟩ : S.DCut) = a := Subtype.ext h.symm
              exact h2 ▸ Equiv.Perm.SameCycle.refl _ _
            · exact ⟨1, by simpa using Subtype.ext ((S.pCut_pp ca.2).trans h.symm)⟩
          have hb_sc : S.pCut.SameCycle ⟨S.p (S.p cb.1), S.not_C_pp_of_C cb.2⟩ b := by
            rcases (Classical.choose_spec hb').2 with h | h
            · have h2 : (⟨S.p (S.p cb.1), S.not_C_pp_of_C cb.2⟩ : S.DCut) = b := Subtype.ext h.symm
              exact h2 ▸ Equiv.Perm.SameCycle.refl _ _
            · exact ⟨1, by simpa using Subtype.ext ((S.pCut_pp cb.2).trans h.symm)⟩
          exact (S.pCut_sameCycle_pp_iff ca cb).mp (ha_sc.trans (hab.trans hb_sc.symm))
        · have hb' : ¬ S.isBnd b.1 := fun h => hb (hsame_b.mpr h)
          rw [dif_neg hb, dif_neg hb']
          congr 1
          exact Subtype.ext (Quot.sound ((hp_not_bnd hb).mp hab)))
      invFun := fun s => match s with
        | Sum.inl q =>
          let d := q.1.out
          have hnd : ¬ S.C d := fun hd => q.2 d hd (Quot.out_eq q.1).symm
          Quot.mk S.pCut.SameCycle ⟨d, hnd⟩
        | Sum.inr c =>
          c.lift (fun a => Quot.mk S.pCut.SameCycle ⟨S.p (S.p a.1), S.not_C_pp_of_C a.2⟩)
            (fun a b hab => Quot.sound ((S.pCut_sameCycle_pp_iff a b).mpr hab))
      left_inv := by
        intro q
        refine Quot.inductionOn q fun a => ?_
        dsimp only
        by_cases hb : S.isBnd a.1
        · rw [dif_pos hb]
          dsimp only
          set ca : {d : S.G.Dart // S.C d} := ⟨Classical.choose hb, (Classical.choose_spec hb).1⟩
          apply Quot.sound
          rcases (Classical.choose_spec hb).2 with h | h
          · exact ⟨0, by simpa using Subtype.ext h.symm⟩
          · exact ⟨1, by simpa using Subtype.ext ((S.pCut_pp ca.2).trans h.symm)⟩
        · rw [dif_neg hb]
          dsimp only
          apply Quot.sound
          have hq : Quot.mk S.p.SameCycle (Quot.mk S.p.SameCycle a.1).out =
              Quot.mk S.p.SameCycle a.1 := Quot.out_eq _
          have hsc : S.p.SameCycle (Quot.mk S.p.SameCycle a.1).out a.1 := sameCycle_of_quot_eq hq
          exact ((hp_not_bnd hb).mpr hsc.symm).symm
      right_inv := by
        rintro (⟨q, hq⟩ | c)
        · dsimp only
          set d := q.out
          have hnd : ¬ S.C d := fun hd => hq d hd (Quot.out_eq q).symm
          have hnb : ¬ S.isBnd d := (hnotBnd_iff ⟨d, hnd⟩).mpr (by rw [Quot.out_eq q]; exact hq)
          rw [dif_neg hnb]
          congr 1; exact Subtype.ext (Quot.out_eq q)
        · refine Quot.inductionOn c fun a => ?_
          dsimp only
          have hb : S.isBnd (S.p (S.p a.1)) := ⟨a.1, a.2, Or.inl rfl⟩
          rw [dif_pos hb]
          congr 1
          apply Quot.sound
          set ca : {d : S.G.Dart // S.C d} := ⟨Classical.choose hb, (Classical.choose_spec hb).1⟩
          rcases (Classical.choose_spec hb).2 with h | h
          · have heq : ca = a := Subtype.ext (S.p.injective (S.p.injective h.symm))
            exact heq ▸ Equiv.Perm.SameCycle.refl _ _
          · exfalso
            have hfst := congrArg (fun d : S.G.Dart => d.fst) h
            rw [S.r_fst] at hfst
            exact S.C_tip_ne_heart a.2 ca.2 hfst }
  have : Fintype (Quot S.p.SameCycle) := Fintype.ofFinite _
  have : Fintype (Quot S.ρC.SameCycle) := Fintype.ofFinite _
  have hCFaces : Fintype.card {q : Quot S.p.SameCycle // ¬ notCface q} = 2 * S.kNum := by
    let f : {d : S.G.Dart // S.C d} ≃ {q : Quot S.p.SameCycle // ¬ notCface q} :=
      { toFun := fun c => ⟨Quot.mk S.p.SameCycle c.1, fun h => h c.1 c.2 rfl⟩
        invFun := fun q =>
          have hex : ∃ c : S.G.Dart, S.C c ∧ q.1 = Quot.mk S.p.SameCycle c := by
            by_contra h
            push Not at h
            exact q.2 h
          ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
        left_inv := by
          intro c
          apply Subtype.ext
          dsimp only
          set hex : ∃ c' : S.G.Dart, S.C c' ∧ Quot.mk S.p.SameCycle c.1 = Quot.mk S.p.SameCycle c' :=
            ⟨c.1, c.2, rfl⟩
          have hspec := Classical.choose_spec hex
          exact (S.C_sameFace_iff hspec.1 c.2).mp (sameCycle_of_quot_eq hspec.2.symm)
        right_inv := by
          intro q
          apply Subtype.ext
          dsimp only
          have hex : ∃ c : S.G.Dart, S.C c ∧ q.1 = Quot.mk S.p.SameCycle c := by
            by_contra h; push Not at h; exact q.2 h
          exact (Classical.choose_spec hex).2.symm }
    rw [← Fintype.card_congr f, S.card_C_eq]
  have hsum : Fintype.card {q : Quot S.p.SameCycle // notCface q} +
      Fintype.card {q : Quot S.p.SameCycle // ¬ notCface q} = Fintype.card (Quot S.p.SameCycle) := by
    have h1 := Fintype.card_subtype_compl (p := notCface)
    have h2 := Fintype.card_subtype_le (p := notCface)
    omega
  unfold cycleCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

private lemma cycleCount_ρC_eq_two : cycleCount S.ρC = 2 := by
  have hle2 : cycleCount S.ρC ≤ 2 := by
    have : Fintype (Quot S.ρC.SameCycle) := Fintype.ofFinite _
    unfold cycleCount
    rw [Nat.card_eq_fintype_card]
    let f : Bool → Quot S.ρC.SameCycle := fun b =>
      if b then Quot.mk _ ⟨S.x.symm, S.C_symm S.C_x⟩ else Quot.mk _ ⟨S.x, S.C_x⟩
    have hsurj : Function.Surjective f := by
      intro q
      refine Quot.inductionOn q fun d => ?_
      rcases S.C_orbit_dichotomy d with h1 | h2
      · exact ⟨false, Quot.sound h1⟩
      · exact ⟨true, Quot.sound h2⟩
    calc Fintype.card (Quot S.ρC.SameCycle)
        ≤ Fintype.card Bool := Fintype.card_le_of_surjective f hsurj
      _ = 2 := Fintype.card_bool
  have hpos : 0 < cycleCount S.ρC := by
    have : Nonempty (Quot S.ρC.SameCycle) := ⟨Quot.mk _ ⟨S.x, S.C_x⟩⟩
    exact Nat.card_pos
  have hpar := euler_parity S.rCut S.σCut S.σCut_invol S.σCut_ne
  change 2 ∣ (cycleCount S.rCut + cycleCount S.pCut + cycleCount S.σCut) at hpar
  have hV := S.cycleCount_rCut
  have hF := S.cycleCount_pCut
  have hE := S.cycleCount_σCut
  have hEu : 209 + cycleCount S.p = Nat.card S.G.edgeSet + 2 := S.heuler
  omega

private lemma not_ρC_sameCycle_symm :
    ¬ S.ρC.SameCycle ⟨S.x, S.C_x⟩ ⟨S.x.symm, S.C_symm S.C_x⟩ := by
  intro hsame
  have h1 : cycleCount S.ρC = 1 := by
    have : Fintype (Quot S.ρC.SameCycle) := Fintype.ofFinite _
    unfold cycleCount
    rw [Nat.card_eq_fintype_card]
    let e : Quot S.ρC.SameCycle ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => Quot.mk _ ⟨S.x, S.C_x⟩
        left_inv := fun q => Quot.inductionOn q fun d => by
          apply Quot.sound
          rcases S.C_orbit_dichotomy d with h | h
          · exact h
          · exact hsame.trans h
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_unit]
  have h2 := S.cycleCount_ρC_eq_two
  omega

private lemma orbSize_ρC_eq_kNum : orbSize S.ρC ⟨S.x, S.C_x⟩ = S.kNum := by
  have hsame_symm : ∀ a b : {d : S.G.Dart // S.C d}, S.ρC.SameCycle a b ↔
      S.ρC.SameCycle ⟨a.1.symm, S.C_symm a.2⟩ ⟨b.1.symm, S.C_symm b.2⟩ := by
    have himp : ∀ a b : {d : S.G.Dart // S.C d}, S.ρC.SameCycle a b →
        S.ρC.SameCycle ⟨a.1.symm, S.C_symm a.2⟩ ⟨b.1.symm, S.C_symm b.2⟩ := by
      intro a b hab
      obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
      clear hab
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k ihk =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hstep1 : S.ρC.SameCycle ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩
            ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
          refine ⟨-1, ?_⟩
          have h1 : S.ρC ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ =
              ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩ := by
            have hinv : S.ρC⁻¹ (S.ρC ((S.ρC ^ k) a)) = (S.ρC ^ k) a := S.ρC.symm_apply_apply _
            have hdef : S.ρC ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ =
                ⟨(S.ρC⁻¹ (S.ρC ((S.ρC ^ k) a))).1.symm, _⟩ := Subtype.ext rfl
            rw [hdef]; exact Subtype.ext (congrArg (fun d : {d : S.G.Dart // S.C d} => d.1.symm) hinv)
          have h2 : S.ρC⁻¹ ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩ =
              ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
            apply S.ρC.injective
            rw [h1]
            exact S.ρC.apply_symm_apply _
          simpa using h2
        exact ihk.trans hstep1
    intro a b
    exact ⟨himp a b, fun h => by
      have h' := himp _ _ h
      simpa only [SimpleGraph.Dart.symm_symm] using h'⟩
  have heq_orb : orbSize S.ρC ⟨S.x.symm, S.C_symm S.C_x⟩ = orbSize S.ρC ⟨S.x, S.C_x⟩ := by
    unfold orbSize
    apply Nat.card_congr
    exact
      { toFun := fun d => ⟨⟨d.1.1.symm, S.C_symm d.1.2⟩, by
          have h := (hsame_symm _ _).mp d.2
          simpa only [SimpleGraph.Dart.symm_symm] using h⟩
        invFun := fun d => ⟨⟨d.1.1.symm, S.C_symm d.1.2⟩, (hsame_symm _ _).mp d.2⟩
        left_inv := fun d => Subtype.ext (Subtype.ext (SimpleGraph.Dart.symm_symm d.1.1))
        right_inv := fun d => Subtype.ext (Subtype.ext (SimpleGraph.Dart.symm_symm d.1.1)) }
  have hsum : orbSize S.ρC ⟨S.x, S.C_x⟩ + orbSize S.ρC ⟨S.x.symm, S.C_symm S.C_x⟩ =
      Fintype.card {d : S.G.Dart // S.C d} := by
    let e : {d : {d : S.G.Dart // S.C d} // S.ρC.SameCycle ⟨S.x, S.C_x⟩ d} ⊕
        {d : {d : S.G.Dart // S.C d} // S.ρC.SameCycle ⟨S.x.symm, S.C_symm S.C_x⟩ d} ≃
        {d : S.G.Dart // S.C d} :=
      { toFun := fun s => match s with | Sum.inl d => d.1 | Sum.inr d => d.1
        invFun := fun d =>
          if h : S.ρC.SameCycle ⟨S.x, S.C_x⟩ d then Sum.inl ⟨d, h⟩
          else Sum.inr ⟨d, (S.C_orbit_dichotomy d).resolve_left h⟩
        left_inv := by
          rintro (⟨d, hd⟩ | ⟨d, hd⟩)
          · dsimp only; rw [dif_pos hd]
          · dsimp only
            have hnot : ¬ S.ρC.SameCycle ⟨S.x, S.C_x⟩ d :=
              fun h => S.not_ρC_sameCycle_symm (h.trans hd.symm)
            rw [dif_neg hnot]
        right_inv := by
          intro d; dsimp only; split_ifs <;> rfl }
    unfold orbSize
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_sum, Fintype.card_congr e]
  have hC := S.card_C_eq
  omega

private lemma even_kNum : 2 ∣ S.kNum := by
  rw [← S.orbSize_ρC_eq_kNum]
  exact S.even_orbSize_ρC ⟨S.x, S.C_x⟩

private lemma kNum_ge_two : 2 ≤ S.kNum := by
  have hpos : 0 < S.kNum := by
    rw [← S.orbSize_ρC_eq_kNum]
    exact orbSize_pos S.ρC ⟨S.x, S.C_x⟩
  have hev := S.even_kNum
  omega

private def eL : S.DCut := ⟨S.p (S.p S.x), S.not_C_pp_of_C S.C_x⟩

private def eR : S.DCut := ⟨S.p (S.p S.x.symm), S.not_C_pp_of_C (S.C_symm S.C_x)⟩

private lemma eqvGen_of_isBnd {a : S.DCut} (hb : S.isBnd a.1) :
    Relation.EqvGen (mapRel S.rCut S.σCut) S.eL a ∨
    Relation.EqvGen (mapRel S.rCut S.σCut) S.eR a := by
  obtain ⟨c, hc, h⟩ := hb
  have hpp_a : S.pCut.SameCycle ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ a := by
    rcases h with h | h
    · exact ⟨0, by simpa using Subtype.ext h.symm⟩
    · exact ⟨1, by simpa using Subtype.ext ((S.pCut_pp hc).trans h.symm)⟩
  rcases S.C_orbit_dichotomy ⟨c, hc⟩ with h1 | h2
  · left
    have hsc := ((S.pCut_sameCycle_pp_iff ⟨S.x, S.C_x⟩ ⟨c, hc⟩).mpr h1).trans hpp_a
    exact eqvGen_mapRel_of_faceSameCycle hsc
  · right
    have hsc := ((S.pCut_sameCycle_pp_iff ⟨S.x.symm, S.C_symm S.C_x⟩ ⟨c, hc⟩).mpr h2).trans hpp_a
    exact eqvGen_mapRel_of_faceSameCycle hsc

private lemma mapRel_cut_dichotomy (a : S.DCut) :
    Relation.EqvGen (mapRel S.rCut S.σCut) S.eL a ∨
    Relation.EqvGen (mapRel S.rCut S.σCut) S.eR a := by
  have hwalk : ∀ {u v : Fin 209} (w : S.G.Walk u v) (a : S.DCut), a.1.fst = u →
      (∃ b : S.DCut, b.1.fst = v ∧ Relation.EqvGen (mapRel S.rCut S.σCut) a b) ∨
      Relation.EqvGen (mapRel S.rCut S.σCut) S.eL a ∨
      Relation.EqvGen (mapRel S.rCut S.σCut) S.eR a := by
    intro u v w
    induction w with
    | nil =>
      intro a ha
      exact Or.inl ⟨a, ha, Relation.EqvGen.refl a⟩
    | @cons u u' v hadj w' ih =>
      intro a ha
      by_cases htip : S.isTip u
      · right
        obtain ⟨c, hc, hcf⟩ := htip
        have h4 := (S.deg4_structure (S.vec_C_tip hc) rfl).2.2.2.1 a.1 |>.mp (ha.trans hcf.symm)
        have ha_rel : ∃ c' : {c : S.G.Dart // S.C c},
            Relation.EqvGen (mapRel S.rCut S.σCut) a ⟨S.p (S.p c'.1), S.not_C_pp_of_C c'.2⟩ := by
          rcases h4 with h | h | h | h
          · exact ⟨⟨c, hc⟩, by
              have hsub : a = ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ := Subtype.ext h
              rw [hsub]; exact Relation.EqvGen.refl _⟩
          · exact ⟨⟨c, hc⟩, Relation.EqvGen.rel _ _ (Or.inl ⟨1, by
              have hsub : a = ⟨S.r (S.p (S.p c)), S.not_C_r_pp_of_C hc⟩ := Subtype.ext h
              rw [hsub]; simpa using Subtype.ext (S.rCut_r_pp hc)⟩)⟩
          · exact ⟨⟨S.τ c, S.C_τ hc⟩, by
              have hsub : a = ⟨S.p (S.p (S.τ c)), S.not_C_pp_of_C (S.C_τ hc)⟩ :=
                Subtype.ext (h.trans (S.C_pp_τ hc).symm)
              rw [hsub]; exact Relation.EqvGen.refl _⟩
          · exact ⟨⟨S.τ c, S.C_τ hc⟩, Relation.EqvGen.rel _ _ (Or.inl ⟨1, by
              have hsub : a = ⟨S.r (S.p (S.p (S.τ c))), S.not_C_r_pp_of_C (S.C_τ hc)⟩ :=
                Subtype.ext (h.trans (congrArg S.r (S.C_pp_τ hc).symm))
              rw [hsub]; simpa using Subtype.ext (S.rCut_r_pp (S.C_τ hc))⟩)⟩
        obtain ⟨⟨c', hc'⟩, hrel⟩ := ha_rel
        rcases S.eqvGen_of_isBnd (a := ⟨S.p (S.p c'), S.not_C_pp_of_C hc'⟩) ⟨c', hc', Or.inl rfl⟩ with hL | hR
        · exact Or.inl (Relation.EqvGen.trans _ _ _ hL hrel.symm)
        · exact Or.inr (Relation.EqvGen.trans _ _ _ hR hrel.symm)
      · let e : S.G.Dart := ⟨(u, u'), hadj⟩
        by_cases heC : S.C e
        · right
          have hsc : S.rCut.SameCycle a ⟨S.r e, S.not_C_r_of_C heC⟩ :=
            S.rCut_sameCycle_of_not_isTip (by rwa [ha]) (by rw [ha, S.r_fst])
          have hrel : Relation.EqvGen (mapRel S.rCut S.σCut) a ⟨S.r e, S.not_C_r_of_C heC⟩ :=
            Relation.EqvGen.rel _ _ (Or.inl hsc)
          rcases S.eqvGen_of_isBnd (a := ⟨S.r e, S.not_C_r_of_C heC⟩) ⟨e, heC, Or.inr rfl⟩ with hL | hR
          · exact Or.inl (Relation.EqvGen.trans _ _ _ hL hrel.symm)
          · exact Or.inr (Relation.EqvGen.trans _ _ _ hR hrel.symm)
        · let eD : S.DCut := ⟨e, heC⟩
          have hsc : S.rCut.SameCycle a eD :=
            S.rCut_sameCycle_of_not_isTip (by rwa [ha]) ha
          have ha_esymm : Relation.EqvGen (mapRel S.rCut S.σCut) a (S.σCut eD) :=
            Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.rel _ _ (Or.inl hsc))
              (Relation.EqvGen.rel _ _ (Or.inr rfl))
          rcases ih (S.σCut eD) rfl with ⟨b, hbv, hrel⟩ | hL | hR
          · exact Or.inl ⟨b, hbv, Relation.EqvGen.trans _ _ _ ha_esymm hrel⟩
          · exact Or.inr (Or.inl (Relation.EqvGen.trans _ _ _ hL ha_esymm.symm))
          · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _ hR ha_esymm.symm))
  have hreach : S.G.Reachable a.1.fst S.x.fst := S.hPCC.1 a.1.fst S.x.fst
  obtain ⟨w⟩ := hreach
  rcases hwalk w a rfl with ⟨b, hbv, hab⟩ | hL | hR
  · have hnt : ¬ S.isTip S.x.fst := by
      rintro ⟨c, hc, hcf⟩
      exact S.C_tip_ne_heart hc S.C_x hcf
    have hsc : S.rCut.SameCycle b ⟨S.r S.x, S.not_C_r_of_C S.C_x⟩ :=
      S.rCut_sameCycle_of_not_isTip (by rwa [hbv]) (by rw [hbv, S.r_fst])
    have ha_rx : Relation.EqvGen (mapRel S.rCut S.σCut) a ⟨S.r S.x, S.not_C_r_of_C S.C_x⟩ :=
      Relation.EqvGen.trans _ _ _ hab (Relation.EqvGen.rel _ _ (Or.inl hsc))
    rcases S.eqvGen_of_isBnd (a := ⟨S.r S.x, S.not_C_r_of_C S.C_x⟩) ⟨S.x, S.C_x, Or.inr rfl⟩ with hL | hR
    · exact Or.inl (Relation.EqvGen.trans _ _ _ hL ha_rx.symm)
    · exact Or.inr (Relation.EqvGen.trans _ _ _ hR ha_rx.symm)
  · exact Or.inl hL
  · exact Or.inr hR

private lemma compCount_cut_eq_two : compCount S.rCut S.σCut = 2 := by
  have hle2 : compCount S.rCut S.σCut ≤ 2 := by
    have : Fintype (Quot (mapRel S.rCut S.σCut)) := Fintype.ofFinite _
    unfold compCount
    rw [Nat.card_eq_fintype_card]
    let f : Bool → Quot (mapRel S.rCut S.σCut) := fun b =>
      if b then Quot.mk _ S.eR else Quot.mk _ S.eL
    have hsurj : Function.Surjective f := by
      intro q
      refine Quot.inductionOn q fun a => ?_
      rcases S.mapRel_cut_dichotomy a with hL | hR
      · exact ⟨false, Quot.eq.mpr hL⟩
      · exact ⟨true, Quot.eq.mpr hR⟩
    calc Fintype.card (Quot (mapRel S.rCut S.σCut))
        ≤ Fintype.card Bool := Fintype.card_le_of_surjective f hsurj
      _ = 2 := Fintype.card_bool
  have hineq := euler_ineq S.rCut S.σCut S.σCut_invol S.σCut_ne
  change cycleCount S.rCut + cycleCount S.pCut ≤
    cycleCount S.σCut + 2 * compCount S.rCut S.σCut at hineq
  have hV := S.cycleCount_rCut
  have hF := S.cycleCount_pCut
  have hE := S.cycleCount_σCut
  have hρ := S.cycleCount_ρC_eq_two
  have hEu : 209 + cycleCount S.p = Nat.card S.G.edgeSet + 2 := S.heuler
  omega

private lemma not_eqvGen_eL_eR : ¬ Relation.EqvGen (mapRel S.rCut S.σCut) S.eL S.eR := by
  intro hconn
  have h1 : compCount S.rCut S.σCut = 1 := by
    have : Fintype (Quot (mapRel S.rCut S.σCut)) := Fintype.ofFinite _
    unfold compCount
    rw [Nat.card_eq_fintype_card]
    let e : Quot (mapRel S.rCut S.σCut) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => Quot.mk _ S.eL
        left_inv := fun q => Quot.inductionOn q fun a => by
          apply Quot.eq.mpr
          rcases S.mapRel_cut_dichotomy a with hL | hR
          · exact hL
          · exact Relation.EqvGen.trans _ _ _ hconn hR
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_unit]
  have h2 := S.compCount_cut_eq_two
  omega

private def inLeft (a : S.DCut) : Prop :=
  Relation.EqvGen (mapRel S.rCut S.σCut) S.eL a

private def inRight (a : S.DCut) : Prop :=
  Relation.EqvGen (mapRel S.rCut S.σCut) S.eR a

private lemma inLeft_iff_not_inRight (a : S.DCut) : S.inLeft a ↔ ¬ S.inRight a := by
  constructor
  · intro hL hR
    exact S.not_eqvGen_eL_eR (Relation.EqvGen.trans _ _ _ hL hR.symm)
  · intro hnR
    exact (S.mapRel_cut_dichotomy a).resolve_right hnR

private lemma inLeft_rCut_iff (a : S.DCut) : S.inLeft (S.rCut a) ↔ S.inLeft a := by
  have hstep : Relation.EqvGen (mapRel S.rCut S.σCut) a (S.rCut a) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨1, by simp⟩)
  exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hstep.symm,
    fun h => Relation.EqvGen.trans _ _ _ h hstep⟩

private lemma inLeft_σCut_iff (a : S.DCut) : S.inLeft (S.σCut a) ↔ S.inLeft a := by
  have hstep : Relation.EqvGen (mapRel S.rCut S.σCut) a (S.σCut a) :=
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hstep.symm,
    fun h => Relation.EqvGen.trans _ _ _ h hstep⟩

private abbrev DLeft : Type := {a : S.DCut // S.inLeft a}
private abbrev DRight : Type := {a : S.DCut // ¬ S.inLeft a}

private noncomputable def rL : Equiv.Perm S.DLeft :=
  { toFun := fun a => ⟨S.rCut a.1, (S.inLeft_rCut_iff a.1).mpr a.2⟩
    invFun := fun a => ⟨S.rCut⁻¹ a.1, by
      have h := (S.inLeft_rCut_iff (S.rCut⁻¹ a.1)).mp
      have hinv : S.rCut (S.rCut⁻¹ a.1) = a.1 := S.rCut.apply_symm_apply a.1
      rw [hinv] at h; exact h a.2⟩
    left_inv := fun a => Subtype.ext (S.rCut.symm_apply_apply a.1)
    right_inv := fun a => Subtype.ext (S.rCut.apply_symm_apply a.1) }

private def σL : Equiv.Perm S.DLeft :=
  { toFun := fun a => ⟨S.σCut a.1, (S.inLeft_σCut_iff a.1).mpr a.2⟩
    invFun := fun a => ⟨S.σCut a.1, (S.inLeft_σCut_iff a.1).mpr a.2⟩
    left_inv := fun a => Subtype.ext (S.σCut_invol a.1)
    right_inv := fun a => Subtype.ext (S.σCut_invol a.1) }

private noncomputable def pL : Equiv.Perm S.DLeft := S.rL * S.σL

private noncomputable def rR : Equiv.Perm S.DRight :=
  { toFun := fun a => ⟨S.rCut a.1, mt (S.inLeft_rCut_iff a.1).mp a.2⟩
    invFun := fun a => ⟨S.rCut⁻¹ a.1, fun h => a.2 (by
      have h' := (S.inLeft_rCut_iff (S.rCut⁻¹ a.1)).mpr h
      have hinv : S.rCut (S.rCut⁻¹ a.1) = a.1 := S.rCut.apply_symm_apply a.1
      rwa [hinv] at h')⟩
    left_inv := fun a => Subtype.ext (S.rCut.symm_apply_apply a.1)
    right_inv := fun a => Subtype.ext (S.rCut.apply_symm_apply a.1) }

private def σR : Equiv.Perm S.DRight :=
  { toFun := fun a => ⟨S.σCut a.1, mt (S.inLeft_σCut_iff a.1).mp a.2⟩
    invFun := fun a => ⟨S.σCut a.1, mt (S.inLeft_σCut_iff a.1).mp a.2⟩
    left_inv := fun a => Subtype.ext (S.σCut_invol a.1)
    right_inv := fun a => Subtype.ext (S.σCut_invol a.1) }

private noncomputable def pR : Equiv.Perm S.DRight := S.rR * S.σR

private lemma cycleCount_split {α : Type*} [Fintype α] (π : Equiv.Perm α) (P : α → Prop)
    (hP : ∀ x, P (π x) ↔ P x)
    (π1 : Equiv.Perm {x : α // P x}) (h1 : ∀ x, (π1 x).1 = π x.1)
    (π2 : Equiv.Perm {x : α // ¬ P x}) (h2 : ∀ x, (π2 x).1 = π x.1) :
    cycleCount π1 + cycleCount π2 = cycleCount π := by
  have hpow1 : ∀ (n : ℕ) (x : {x : α // P x}), ((π1 ^ n) x).1 = (π ^ n) x.1 := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih, pow_succ', Equiv.Perm.mul_apply]
  have hpow2 : ∀ (n : ℕ) (x : {x : α // ¬ P x}), ((π2 ^ n) x).1 = (π ^ n) x.1 := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h2, ih, pow_succ', Equiv.Perm.mul_apply]
  have hsc1 : ∀ x y : {x : α // P x}, π1.SameCycle x y ↔ π.SameCycle x.1 y.1 := by
    intro x y
    simp only [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, (hpow1 n x).symm⟩
    · rintro ⟨n, hn⟩; exact ⟨n, Subtype.ext ((hpow1 n x).trans hn)⟩
  have hsc2 : ∀ x y : {x : α // ¬ P x}, π2.SameCycle x y ↔ π.SameCycle x.1 y.1 := by
    intro x y
    simp only [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, (hpow2 n x).symm⟩
    · rintro ⟨n, hn⟩; exact ⟨n, Subtype.ext ((hpow2 n x).trans hn)⟩
  have hP_sc : ∀ {x y : α}, π.SameCycle x y → (P x ↔ P y) := by
    intro x y h
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hP]; exact ih
  let e : Quot π1.SameCycle ⊕ Quot π2.SameCycle ≃ Quot π.SameCycle :=
    { toFun := fun s => match s with
        | Sum.inl q => q.lift (fun x => Quot.mk π.SameCycle x.1)
            (fun _ _ h => Quot.sound ((hsc1 _ _).mp h))
        | Sum.inr q => q.lift (fun x => Quot.mk π.SameCycle x.1)
            (fun _ _ h => Quot.sound ((hsc2 _ _).mp h))
      invFun := Quot.lift (fun x =>
        if hx : P x then Sum.inl (Quot.mk π1.SameCycle ⟨x, hx⟩)
        else Sum.inr (Quot.mk π2.SameCycle ⟨x, hx⟩)) (by
          intro x y hxy
          by_cases hx : P x
          · have hy : P y := (hP_sc hxy).mp hx
            rw [dif_pos hx, dif_pos hy]
            congr 1; exact Quot.sound ((hsc1 _ _).mpr hxy)
          · have hy : ¬ P y := mt (hP_sc hxy).mpr hx
            rw [dif_neg hx, dif_neg hy]
            congr 1; exact Quot.sound ((hsc2 _ _).mpr hxy))
      left_inv := by
        rintro (q | q)
        · refine Quot.inductionOn q fun x => ?_
          dsimp only; rw [dif_pos x.2]
        · refine Quot.inductionOn q fun x => ?_
          dsimp only; rw [dif_neg x.2]
      right_inv := by
        intro q
        refine Quot.inductionOn q fun x => ?_
        dsimp only
        by_cases hx : P x
        · rw [dif_pos hx]
        · rw [dif_neg hx] }
  have : Fintype (Quot π1.SameCycle) := Fintype.ofFinite _
  have : Fintype (Quot π2.SameCycle) := Fintype.ofFinite _
  have : Fintype (Quot π.SameCycle) := Fintype.ofFinite _
  unfold cycleCount
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sum]

private lemma compCount_L_eq_one : compCount S.rL S.σL = 1 := by
  have hsc : ∀ a b : S.DLeft, S.rL.SameCycle a b ↔ S.rCut.SameCycle a.1 b.1 := by
    intro a b
    have hpow : ∀ n : ℕ, ((S.rL ^ n) a).1 = (S.rCut ^ n) a.1 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg S.rCut ih
    simp only [sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨n, h⟩ => ⟨n, h ▸ (hpow n).symm⟩, fun ⟨n, h⟩ => ⟨n, Subtype.ext ((hpow n).trans h)⟩⟩
  have heqv : ∀ a b : S.DLeft, Relation.EqvGen (mapRel S.rCut S.σCut) a.1 b.1 →
      Relation.EqvGen (mapRel S.rL S.σL) a b := by
    intro a b h
    have hmain : ∀ x y : S.DCut, Relation.EqvGen (mapRel S.rCut S.σCut) x y →
        ∀ (hx : S.inLeft x) (hy : S.inLeft y),
          Relation.EqvGen (mapRel S.rL S.σL) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        intro hx hy
        rcases hr with h1 | h2
        · exact Relation.EqvGen.rel _ _ (Or.inl ((hsc ⟨x, hx⟩ ⟨y, hy⟩).mpr h1))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Subtype.ext h2))
      | refl x => intro hx hy; exact Relation.EqvGen.refl _
      | symm x y _ ih => intro hx hy; exact (ih hy hx).symm
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz
        have hy : S.inLeft y := Relation.EqvGen.trans _ _ _ hx hxy
        exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)
    exact hmain a.1 b.1 h a.2 b.2
  have : Fintype (Quot (mapRel S.rL S.σL)) := Fintype.ofFinite _
  unfold compCount
  rw [Nat.card_eq_fintype_card]
  let eL' : S.DLeft := ⟨S.eL, Relation.EqvGen.refl _⟩
  let e : Quot (mapRel S.rL S.σL) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Quot.mk _ eL'
      left_inv := fun q => Quot.inductionOn q fun a => Quot.eq.mpr (heqv eL' a a.2)
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_unit]

private lemma compCount_R_eq_one : compCount S.rR S.σR = 1 := by
  have hsc : ∀ a b : S.DRight, S.rR.SameCycle a b ↔ S.rCut.SameCycle a.1 b.1 := by
    intro a b
    have hpow : ∀ n : ℕ, ((S.rR ^ n) a).1 = (S.rCut ^ n) a.1 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg S.rCut ih
    simp only [sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨n, h⟩ => ⟨n, h ▸ (hpow n).symm⟩, fun ⟨n, h⟩ => ⟨n, Subtype.ext ((hpow n).trans h)⟩⟩
  have heqv : ∀ a b : S.DRight, Relation.EqvGen (mapRel S.rCut S.σCut) a.1 b.1 →
      Relation.EqvGen (mapRel S.rR S.σR) a b := by
    intro a b h
    have hmain : ∀ x y : S.DCut, Relation.EqvGen (mapRel S.rCut S.σCut) x y →
        ∀ (hx : ¬ S.inLeft x) (hy : ¬ S.inLeft y),
          Relation.EqvGen (mapRel S.rR S.σR) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        intro hx hy
        rcases hr with h1 | h2
        · exact Relation.EqvGen.rel _ _ (Or.inl ((hsc ⟨x, hx⟩ ⟨y, hy⟩).mpr h1))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Subtype.ext h2))
      | refl x => intro hx hy; exact Relation.EqvGen.refl _
      | symm x y _ ih => intro hx hy; exact (ih hy hx).symm
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz
        have hy : ¬ S.inLeft y := fun hy' => hx (Relation.EqvGen.trans _ _ _ hy' hxy.symm)
        exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)
    exact hmain a.1 b.1 h a.2 b.2
  have : Fintype (Quot (mapRel S.rR S.σR)) := Fintype.ofFinite _
  unfold compCount
  rw [Nat.card_eq_fintype_card]
  let eR' : S.DRight := ⟨S.eR, fun h => S.not_eqvGen_eL_eR h⟩
  let e : Quot (mapRel S.rR S.σR) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Quot.mk _ eR'
      left_inv := fun q => Quot.inductionOn q fun a =>
        Quot.eq.mpr (heqv eR' a ((S.inLeft_iff_not_inRight a.1).not_left.mp a.2))
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_unit]

private lemma euler_Left_Right :
    cycleCount S.rL + cycleCount S.rR = 209 + S.kNum ∧
    cycleCount S.rL + cycleCount S.pL = cycleCount S.σL + 2 ∧
    cycleCount S.rR + cycleCount S.pR = cycleCount S.σR + 2 := by
  have hVsum : cycleCount S.rL + cycleCount S.rR = cycleCount S.rCut :=
    cycleCount_split S.rCut S.inLeft S.inLeft_rCut_iff S.rL (fun _ => rfl) S.rR (fun _ => rfl)
  have hEsum : cycleCount S.σL + cycleCount S.σR = cycleCount S.σCut :=
    cycleCount_split S.σCut S.inLeft S.inLeft_σCut_iff S.σL (fun _ => rfl) S.σR (fun _ => rfl)
  have hP_p : ∀ a : S.DCut, S.inLeft (S.pCut a) ↔ S.inLeft a := fun a => by
    change S.inLeft (S.rCut (S.σCut a)) ↔ S.inLeft a
    rw [S.inLeft_rCut_iff, S.inLeft_σCut_iff]
  have hFsum : cycleCount S.pL + cycleCount S.pR = cycleCount S.pCut :=
    cycleCount_split S.pCut S.inLeft hP_p S.pL (fun _ => rfl) S.pR (fun _ => rfl)
  have hL := euler_ineq S.rL S.σL
    (fun a => Subtype.ext (S.σCut_invol a.1))
    (fun a h => S.σCut_ne a.1 (congrArg Subtype.val h))
  have hR := euler_ineq S.rR S.σR
    (fun a => Subtype.ext (S.σCut_invol a.1))
    (fun a h => S.σCut_ne a.1 (congrArg Subtype.val h))
  change cycleCount S.rL + cycleCount S.pL ≤ cycleCount S.σL + 2 * compCount S.rL S.σL at hL
  change cycleCount S.rR + cycleCount S.pR ≤ cycleCount S.σR + 2 * compCount S.rR S.σR at hR
  rw [S.compCount_L_eq_one] at hL
  rw [S.compCount_R_eq_one] at hR
  have hV := S.cycleCount_rCut
  have hF := S.cycleCount_pCut
  have hE := S.cycleCount_σCut
  have hρ := S.cycleCount_ρC_eq_two
  have hEu : 209 + cycleCount S.p = Nat.card S.G.edgeSet + 2 := S.heuler
  omega

private abbrev flip : Setup :=
  { G := S.G
    hPCC := S.hPCC
    r := S.r
    hr := S.hr
    heuler := S.heuler
    hf3 := S.hf3
    hcurv := S.hcurv
    x := S.x.symm
    hx := fun d hd => S.hx d (Relation.ReflTransGen.head (Or.inl rfl) hd) }

private lemma flip_C_iff (d : S.G.Dart) : S.flip.C d ↔ S.C d := by
  constructor
  · exact fun h => Relation.ReflTransGen.head (Or.inl rfl) h
  · exact fun h => Relation.ReflTransGen.head (Or.inl (SimpleGraph.Dart.symm_symm S.x).symm) h

private lemma flip_kNum_eq : S.flip.kNum = S.kNum := by
  have h1 := S.flip.card_C_eq
  have h2 := S.card_C_eq
  have heq : Fintype.card {d : S.G.Dart // S.flip.C d} = Fintype.card {d : S.G.Dart // S.C d} := by
    apply Fintype.card_congr
    exact
      { toFun := fun d => ⟨d.1, (S.flip_C_iff d.1).mp d.2⟩
        invFun := fun d => ⟨d.1, (S.flip_C_iff d.1).mpr d.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, h2] at heq
  omega
private lemma flip_rL_eq_rR : cycleCount S.flip.rL = cycleCount S.rR := by
  have hfun : ∀ d : S.G.Dart, S.flip.rCutFun d = S.rCutFun d := by
    intro d
    unfold rCutFun
    have h1 : S.flip.C (S.flip.r d) ↔ S.C (S.r d) := S.flip_C_iff (S.r d)
    have h2 : (∃ c, S.flip.C c ∧ d = S.flip.r (S.flip.p (S.flip.p c))) ↔
        (∃ c, S.C c ∧ d = S.r (S.p (S.p c))) := by
      constructor <;> rintro ⟨c, hc, heq⟩
      · exact ⟨c, (S.flip_C_iff c).mp hc, heq⟩
      · exact ⟨c, (S.flip_C_iff c).mpr hc, heq⟩
    by_cases ha : S.C (S.r d)
    · rw [if_pos (h1.mpr ha), if_pos ha]
    · rw [if_neg (mt h1.mp ha), if_neg ha]
      by_cases hb : ∃ c, S.C c ∧ d = S.r (S.p (S.p c))
      · rw [if_pos (h2.mpr hb), if_pos hb]
      · rw [if_neg (mt h2.mp hb), if_neg hb]
  let φ : S.flip.DCut ≃ S.DCut :=
    { toFun := fun a => ⟨a.1, mt (S.flip_C_iff a.1).mpr a.2⟩
      invFun := fun a => ⟨a.1, mt (S.flip_C_iff a.1).mp a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hφ_r : ∀ a : S.flip.DCut, φ (S.flip.rCut a) = S.rCut (φ a) :=
    fun a => Subtype.ext (hfun a.1)
  have hφ_σ : ∀ a : S.flip.DCut, φ (S.flip.σCut a) = S.σCut (φ a) :=
    fun _ => Subtype.ext rfl
  have hφ_sc : ∀ a b : S.flip.DCut, S.flip.rCut.SameCycle a b ↔ S.rCut.SameCycle (φ a) (φ b) := by
    have hpow : ∀ (n : ℕ) (a : S.flip.DCut), φ ((S.flip.rCut ^ n) a) = (S.rCut ^ n) (φ a) := by
      intro n a; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hφ_r, ih, pow_succ', Equiv.Perm.mul_apply]
    intro a b
    simp only [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, (hpow n a).symm⟩
    · rintro ⟨n, hn⟩; exact ⟨n, φ.injective ((hpow n a).trans hn)⟩
  have hφ_eqv : ∀ a b : S.flip.DCut,
      Relation.EqvGen (mapRel S.flip.rCut S.flip.σCut) a b ↔
      Relation.EqvGen (mapRel S.rCut S.σCut) (φ a) (φ b) := by
    intro a b
    constructor
    · intro h
      induction h with
      | rel x y hr =>
        rcases hr with h1 | h2
        · exact Relation.EqvGen.rel _ _ (Or.inl ((hφ_sc x y).mp h1))
        · exact Relation.EqvGen.rel _ _ (Or.inr (by rw [h2, hφ_σ]))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      have hback : ∀ x y : S.DCut, Relation.EqvGen (mapRel S.rCut S.σCut) x y →
          Relation.EqvGen (mapRel S.flip.rCut S.flip.σCut) (φ.symm x) (φ.symm y) := by
        intro x y hxy
        induction hxy with
        | rel x y hr =>
          rcases hr with h1 | h2
          · exact Relation.EqvGen.rel _ _ (Or.inl ((hφ_sc _ _).mpr (by simpa using h1)))
          · exact Relation.EqvGen.rel _ _ (Or.inr (φ.injective (by simp [hφ_σ, h2])))
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      simpa using hback (φ a) (φ b) h
  have hφ_eL : φ S.flip.eL = S.eR := Subtype.ext rfl
  have hφ_inL : ∀ a : S.flip.DCut, S.flip.inLeft a ↔ ¬ S.inLeft (φ a) := by
    intro a
    change Relation.EqvGen (mapRel S.flip.rCut S.flip.σCut) S.flip.eL a ↔ ¬ S.inLeft (φ a)
    rw [hφ_eqv, hφ_eL]
    exact (S.inLeft_iff_not_inRight (φ a)).not_left.symm
  let ψ : S.flip.DLeft ≃ S.DRight :=
    { toFun := fun a => ⟨φ a.1, (hφ_inL a.1).mp a.2⟩
      invFun := fun a => ⟨φ.symm a.1, (hφ_inL (φ.symm a.1)).mpr (by simpa using a.2)⟩
      left_inv := fun a => Subtype.ext (φ.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (φ.apply_symm_apply a.1) }
  have hψ_r : ∀ a : S.flip.DLeft, ψ (S.flip.rL a) = S.rR (ψ a) :=
    fun a => Subtype.ext (hφ_r a.1)
  have hψ_sc : ∀ a b : S.flip.DLeft, S.flip.rL.SameCycle a b ↔ S.rR.SameCycle (ψ a) (ψ b) := by
    have hpow : ∀ (n : ℕ) (a : S.flip.DLeft), ψ ((S.flip.rL ^ n) a) = (S.rR ^ n) (ψ a) := by
      intro n a; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hψ_r, ih, pow_succ', Equiv.Perm.mul_apply]
    intro a b
    simp only [sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨n, h⟩ => ⟨n, h ▸ (hpow n a).symm⟩,
      fun ⟨n, h⟩ => ⟨n, ψ.injective ((hpow n a).trans h)⟩⟩
  let eqQ : Quot S.flip.rL.SameCycle ≃ Quot S.rR.SameCycle :=
    { toFun := Quot.lift (fun a => Quot.mk _ (ψ a)) (fun _ _ h => Quot.sound ((hψ_sc _ _).mp h))
      invFun := Quot.lift (fun a => Quot.mk _ (ψ.symm a))
        (fun _ _ h => Quot.sound ((hψ_sc _ _).mpr (by simpa using h)))
      left_inv := fun q => Quot.inductionOn q fun a => by simp
      right_inv := fun q => Quot.inductionOn q fun a => by simp }
  unfold cycleCount
  exact Nat.card_congr eqQ

private lemma exists_larger_side (S : Setup) :
    ∃ S' : Setup, 2 * cycleCount S'.rL ≥ 210 + S'.kNum := by
  have hsum := S.euler_Left_Right.1
  have hev := S.even_kNum
  by_cases h : cycleCount S.rR < cycleCount S.rL
  · exact ⟨S, by omega⟩
  · refine ⟨S.flip, ?_⟩
    rw [S.flip_rL_eq_rR, S.flip_kNum_eq]
    omega

end Setup

end CutMap

section DoubleMap

namespace Setup

variable (S : Setup)

private instance kNum_neZero : NeZero S.kNum :=
  ⟨by have := S.kNum_ge_two; omega⟩

private noncomputable def dL (j : ZMod S.kNum) : {d : S.G.Dart // S.C d} :=
  (S.ρC ^ j.val) ⟨S.x, S.C_x⟩

private lemma dL_natCast (n : ℕ) : S.dL (n : ZMod S.kNum) = (S.ρC ^ n) ⟨S.x, S.C_x⟩ := by
  unfold dL
  rw [ZMod.val_natCast]
  have hper : (S.ρC ^ S.kNum) ⟨S.x, S.C_x⟩ = ⟨S.x, S.C_x⟩ := by
    have h := (pow_orbSize_eq_self S.ρC ⟨S.x, S.C_x⟩).1
    rwa [S.orbSize_ρC_eq_kNum] at h
  have hmul : ∀ q : ℕ, (S.ρC ^ (S.kNum * q)) ⟨S.x, S.C_x⟩ = ⟨S.x, S.C_x⟩ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hdiv : n = n % S.kNum + S.kNum * (n / S.kNum) := by
    have := Nat.div_add_mod n S.kNum; omega
  conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (n / S.kNum)]

private instance kNum_fact : Fact (1 < S.kNum) :=
  ⟨by have := S.kNum_ge_two; omega⟩

private lemma dL_add_one (j : ZMod S.kNum) : S.dL (j + 1) = S.ρC (S.dL j) := by
  have h1 : (j.val + 1 : ℕ) = (j + 1 : ZMod S.kNum) := by simp
  rw [← h1, S.dL_natCast (j.val + 1), pow_succ', Equiv.Perm.mul_apply]
  rfl

private lemma dL_sub_one (j : ZMod S.kNum) : S.dL (j - 1) = S.ρC⁻¹ (S.dL j) := by
  apply S.ρC.injective
  rw [← S.dL_add_one, sub_add_cancel]
  exact (S.ρC.apply_symm_apply _).symm

private lemma dL_injective : Function.Injective S.dL := by
  intro i j hij
  have hinj := (pow_orbSize_eq_self S.ρC ⟨S.x, S.C_x⟩).2
  rw [S.orbSize_ρC_eq_kNum] at hinj
  have hval : i.val = j.val := hinj i.val j.val i.val_lt j.val_lt hij
  have hi : (i.val : ZMod S.kNum) = i := ZMod.natCast_zmod_val i
  have hj : (j.val : ZMod S.kNum) = j := ZMod.natCast_zmod_val j
  rw [← hi, ← hj, hval]

private lemma dL_sameCycle (j : ZMod S.kNum) :
    S.ρC.SameCycle ⟨S.x, S.C_x⟩ (S.dL j) :=
  sameCycle_iff_exists_nat_pow.mpr ⟨j.val, rfl⟩

private lemma exists_dL_of_sameCycle {c : {d : S.G.Dart // S.C d}}
    (h : S.ρC.SameCycle ⟨S.x, S.C_x⟩ c) : ∃ j : ZMod S.kNum, S.dL j = c := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
  exact ⟨(n : ZMod S.kNum), S.dL_natCast n⟩

private noncomputable def uL (j : ZMod S.kNum) : Fin 209 := (S.dL j).1.fst

private noncomputable def wL (j : ZMod S.kNum) : Fin 209 := (S.p (S.p (S.dL j).1)).fst

private lemma uL_injective : Function.Injective S.uL := by
  intro i j hij
  exact S.dL_injective (Subtype.ext (S.C_eq_of_fst_eq (S.dL i).2 (S.dL j).2 hij))

private lemma wL_ne_uL (i j : ZMod S.kNum) : S.wL i ≠ S.uL j :=
  S.C_tip_ne_heart (S.dL i).2 (S.dL j).2

private lemma dL_ne_τ_dL (i j : ZMod S.kNum) : (S.dL j).1 ≠ S.τ (S.dL i).1 := by
  intro h
  have hτ : (⟨S.τ (S.dL i).1, S.C_τ (S.dL i).2⟩ : {d : S.G.Dart // S.C d}) =
      ⟨(S.dL (i + 1)).1.symm, S.C_symm (S.dL (i + 1)).2⟩ := by
    apply Subtype.ext
    rw [S.dL_add_one i]
    exact (SimpleGraph.Dart.symm_symm _).symm
  have hsymm_orb : ∀ a b : {d : S.G.Dart // S.C d}, S.ρC.SameCycle a b →
      S.ρC.SameCycle ⟨a.1.symm, S.C_symm a.2⟩ ⟨b.1.symm, S.C_symm b.2⟩ := by
    intro a b hab
    obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
    clear hab
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ihk =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hstep1 : S.ρC.SameCycle ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩
          ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
        refine ⟨-1, ?_⟩
        have hinv : S.ρC⁻¹ (S.ρC ((S.ρC ^ k) a)) = (S.ρC ^ k) a := S.ρC.symm_apply_apply _
        have h1 : S.ρC ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ =
            ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩ :=
          Subtype.ext (congrArg (fun d : {d : S.G.Dart // S.C d} => d.1.symm) hinv)
        have h2 : S.ρC⁻¹ ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩ =
            ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
          apply S.ρC.injective
          rw [h1]
          exact S.ρC.apply_symm_apply _
        simpa using h2
      exact ihk.trans hstep1
  have hR : S.ρC.SameCycle ⟨S.x.symm, S.C_symm S.C_x⟩ (S.dL j) := by
    have h1 := hsymm_orb _ _ (S.dL_sameCycle (i + 1))
    have h2 : (⟨(S.dL (i + 1)).1.symm, S.C_symm (S.dL (i + 1)).2⟩ : {d : S.G.Dart // S.C d}) =
        S.dL j := hτ.symm.trans (Subtype.ext h.symm)
    rwa [h2] at h1
  exact S.not_ρC_sameCycle_symm ((S.dL_sameCycle j).trans hR.symm)

private lemma wL_injective : Function.Injective S.wL := by
  intro i j hij
  rcases (S.C_tip_eq_iff (S.dL i).2 (S.dL j).2).mp hij with h | h
  · exact S.dL_injective (Subtype.ext h.symm)
  · exact absurd h (S.dL_ne_τ_dL i j)

private lemma isTip_iff_exists_wL (v : Fin 209) : S.isTip v ↔ ∃ j : ZMod S.kNum, S.wL j = v := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases S.C_orbit_dichotomy ⟨c, hc⟩ with h1 | h2
    · obtain ⟨j, hj⟩ := S.exists_dL_of_sameCycle h1
      exact ⟨j, by unfold wL; rw [hj]⟩
    · have hτ_orb : S.ρC.SameCycle ⟨S.x, S.C_x⟩ ⟨S.τ c, S.C_τ hc⟩ := by
        have h1 : S.ρC.SameCycle ⟨S.x.symm, S.C_symm S.C_x⟩ ⟨(S.τ c).symm, S.C_symm (S.C_τ hc)⟩ :=
          h2.trans ⟨1, rfl⟩
        have hsymm_orb : ∀ a b : {d : S.G.Dart // S.C d}, S.ρC.SameCycle a b →
            S.ρC.SameCycle ⟨a.1.symm, S.C_symm a.2⟩ ⟨b.1.symm, S.C_symm b.2⟩ := by
          intro a b hab
          obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
          clear hab
          induction k with
          | zero => exact Equiv.Perm.SameCycle.refl _ _
          | succ k ihk =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            have hstep1 : S.ρC.SameCycle ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩
                ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
              refine ⟨-1, ?_⟩
              have hinv : S.ρC⁻¹ (S.ρC ((S.ρC ^ k) a)) = (S.ρC ^ k) a := S.ρC.symm_apply_apply _
              have h1' : S.ρC ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ =
                  ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩ :=
                Subtype.ext (congrArg (fun d : {d : S.G.Dart // S.C d} => d.1.symm) hinv)
              have h2' : S.ρC⁻¹ ⟨((S.ρC ^ k) a).1.symm, S.C_symm ((S.ρC ^ k) a).2⟩ =
                  ⟨(S.ρC ((S.ρC ^ k) a)).1.symm, S.C_symm (S.ρC ((S.ρC ^ k) a)).2⟩ := by
                apply S.ρC.injective
                rw [h1']
                exact S.ρC.apply_symm_apply _
              simpa using h2'
            exact ihk.trans hstep1
        have h3 := hsymm_orb _ _ h1
        simpa only [SimpleGraph.Dart.symm_symm] using h3
      obtain ⟨j, hj⟩ := S.exists_dL_of_sameCycle hτ_orb
      refine ⟨j, ?_⟩
      unfold wL
      rw [hj]
      exact ((S.C_tip_eq_iff hc (S.C_τ hc)).mpr (Or.inr rfl)).symm
  · rintro ⟨j, rfl⟩
    exact ⟨(S.dL j).1, (S.dL j).2, rfl⟩

private noncomputable def e0L (j : ZMod S.kNum) : S.DLeft :=
  ⟨⟨S.p (S.p (S.dL j).1), S.not_C_pp_of_C (S.dL j).2⟩,
    eqvGen_mapRel_of_faceSameCycle ((S.pCut_sameCycle_pp_iff ⟨S.x, S.C_x⟩ (S.dL j)).mpr (S.dL_sameCycle j))⟩

private noncomputable def e1L (j : ZMod S.kNum) : S.DLeft :=
  S.rL (S.e0L j)

private noncomputable def f0L (j : ZMod S.kNum) : S.DLeft :=
  S.σL (S.e0L j)

private noncomputable def f1L (j : ZMod S.kNum) : S.DLeft :=
  S.σL (S.e1L (j - 1))

private noncomputable def gL (j : ZMod S.kNum) : S.DLeft :=
  S.rL (S.f1L j)

private lemma e0L_val (j : ZMod S.kNum) : (S.e0L j).1.1 = S.p (S.p (S.dL j).1) := rfl

private lemma e1L_val (j : ZMod S.kNum) : (S.e1L j).1.1 = S.r (S.p (S.p (S.dL j).1)) :=
  S.rCut_pp (S.dL j).2

private lemma f0L_val (j : ZMod S.kNum) : (S.f0L j).1.1 = S.r⁻¹ (S.dL j).1 :=
  (S.r_inv_eq_pp_symm (S.faceSize_C (S.dL j).2)).symm

private lemma f1L_val (j : ZMod S.kNum) : (S.f1L j).1.1 = S.r (S.dL j).1 := by
  change ((S.e1L (j - 1)).1.1).symm = S.r (S.dL j).1
  rw [S.e1L_val, S.C_r_pp_eq (S.dL (j - 1)).2, SimpleGraph.Dart.symm_symm]
  have h1 : S.ρ (S.dL (j - 1)).1 = (S.dL j).1 := by
    have := S.dL_add_one (j - 1)
    rw [sub_add_cancel] at this
    exact (congrArg Subtype.val this).symm
  rw [h1]

private lemma gL_val (j : ZMod S.kNum) : (S.gL j).1.1 = S.r (S.r (S.dL j).1) := by
  change (S.rCut (S.f1L j).1).1 = S.r (S.r (S.dL j).1)
  have hsub : (S.f1L j).1 = ⟨S.r (S.dL j).1, S.not_C_r_of_C (S.dL j).2⟩ :=
    Subtype.ext (S.f1L_val j)
  rw [hsub]
  exact S.rCut_r_C (S.dL j).2

private lemma rL_e0L (j : ZMod S.kNum) : S.rL (S.e0L j) = S.e1L j := rfl

private lemma rL_e1L (j : ZMod S.kNum) : S.rL (S.e1L j) = S.e0L j := by
  apply Subtype.ext; apply Subtype.ext
  change (S.rCut (S.e1L j).1).1 = S.p (S.p (S.dL j).1)
  have hsub : (S.e1L j).1 = ⟨S.r (S.p (S.p (S.dL j).1)), S.not_C_r_pp_of_C (S.dL j).2⟩ :=
    Subtype.ext (S.e1L_val j)
  rw [hsub]
  exact S.rCut_r_pp (S.dL j).2

private lemma rL_f1L (j : ZMod S.kNum) : S.rL (S.f1L j) = S.gL j := rfl

private lemma rL_gL (j : ZMod S.kNum) : S.rL (S.gL j) = S.f0L j := by
  apply Subtype.ext; apply Subtype.ext
  change (S.rCut (S.gL j).1).1 = (S.f0L j).1.1
  have hsub : (S.gL j).1 = ⟨S.r (S.r (S.dL j).1), S.not_C_r2_of_C (S.dL j).2⟩ :=
    Subtype.ext (S.gL_val j)
  rw [hsub, S.f0L_val]
  exact S.rCut_r2_C (S.dL j).2

private lemma rL_f0L (j : ZMod S.kNum) : S.rL (S.f0L j) = S.f1L j := by
  apply Subtype.ext; apply Subtype.ext
  change (S.rCut (S.f0L j).1).1 = (S.f1L j).1.1
  have hsub : (S.f0L j).1 = ⟨S.r⁻¹ (S.dL j).1, S.not_C_r_inv_of_C (S.dL j).2⟩ :=
    Subtype.ext (S.f0L_val j)
  rw [hsub, S.f1L_val]
  exact S.rCut_r_inv_C (S.dL j).2

private lemma e0L_fst (j : ZMod S.kNum) : (S.e0L j).1.1.fst = S.wL j := rfl

private lemma e0L_snd (j : ZMod S.kNum) : (S.e0L j).1.1.snd = S.uL j := by
  rw [← S.p_fst, S.e0L_val, S.p3_of_faceSize3 (S.faceSize_C (S.dL j).2)]; rfl

private lemma e1L_fst (j : ZMod S.kNum) : (S.e1L j).1.1.fst = S.wL j := by
  rw [S.e1L_val, S.r_fst]; rfl

private lemma e1L_snd (j : ZMod S.kNum) : (S.e1L j).1.1.snd = S.uL (j + 1) := by
  have h := S.f1L_val (j + 1)
  have h1 : (S.e1L j).1.1.snd = ((S.f1L (j + 1)).1.1).fst := by
    change (S.e1L j).1.1.snd = ((S.e1L (j + 1 - 1)).1.1).symm.fst
    rw [add_sub_cancel_right]; rfl
  rw [h1, h, S.r_fst]; rfl

private lemma f0L_fst (j : ZMod S.kNum) : (S.f0L j).1.1.fst = S.uL j := by
  rw [S.f0L_val, S.r_inv_fst]; rfl

private lemma f0L_snd (j : ZMod S.kNum) : (S.f0L j).1.1.snd = S.wL j :=
  S.e0L_fst j

private lemma f1L_fst (j : ZMod S.kNum) : (S.f1L j).1.1.fst = S.uL j := by
  rw [S.f1L_val, S.r_fst]; rfl

private lemma f1L_snd (j : ZMod S.kNum) : (S.f1L j).1.1.snd = S.wL (j - 1) :=
  S.e1L_fst (j - 1)

private lemma gL_fst (j : ZMod S.kNum) : (S.gL j).1.1.fst = S.uL j := by
  rw [S.gL_val, S.r_fst, S.r_fst]; rfl

private lemma DLeft_at_wL (a : S.DLeft) (j : ZMod S.kNum) (hfst : a.1.1.fst = S.wL j) :
    a = S.e0L j ∨ a = S.e1L j := by
  have h4 := (S.deg4_structure (S.vec_C_tip (S.dL j).2) rfl).2.2.2.1 a.1.1 |>.mp hfst
  rcases h4 with h | h | h | h
  · left; exact Subtype.ext (Subtype.ext h)
  · right; exact Subtype.ext (Subtype.ext (h.trans (S.e1L_val j).symm))
  · exfalso
    have hτ : S.τ (S.dL j).1 = (S.dL (j + 1)).1.symm := by
      rw [S.dL_add_one j]; exact (SimpleGraph.Dart.symm_symm _).symm
    have ha_eq : a.1 = ⟨S.p (S.p (S.dL (j + 1)).1.symm), S.not_C_pp_of_C (S.C_symm (S.dL (j + 1)).2)⟩ := by
      apply Subtype.ext; rw [h, ← S.C_pp_τ (S.dL j).2, hτ]
    have hR : S.inRight a.1 := by
      rw [ha_eq]
      have hsymm_orb : S.ρC.SameCycle ⟨S.x.symm, S.C_symm S.C_x⟩
          ⟨(S.dL (j + 1)).1.symm, S.C_symm (S.dL (j + 1)).2⟩ := by
        have hdic := S.C_orbit_dichotomy ⟨(S.dL (j + 1)).1.symm, S.C_symm (S.dL (j + 1)).2⟩
        refine hdic.resolve_left (fun hL => ?_)
        obtain ⟨i, hi⟩ := S.exists_dL_of_sameCycle hL
        have hτi : (S.dL i).1 = S.τ (S.dL j).1 := (congrArg Subtype.val hi).trans hτ.symm
        exact S.dL_ne_τ_dL j i hτi
      exact eqvGen_mapRel_of_faceSameCycle ((S.pCut_sameCycle_pp_iff _ _).mpr hsymm_orb)
    exact (S.inLeft_iff_not_inRight a.1).mp a.2 hR
  · exfalso
    have hτ : S.τ (S.dL j).1 = (S.dL (j + 1)).1.symm := by
      rw [S.dL_add_one j]; exact (SimpleGraph.Dart.symm_symm _).symm
    have ha_eq : a.1 = ⟨S.r (S.p (S.p (S.dL (j + 1)).1.symm)),
        S.not_C_r_pp_of_C (S.C_symm (S.dL (j + 1)).2)⟩ := by
      apply Subtype.ext; rw [h, ← S.C_pp_τ (S.dL j).2, hτ]
    have hstep : S.rCut.SameCycle ⟨S.p (S.p (S.dL (j + 1)).1.symm),
        S.not_C_pp_of_C (S.C_symm (S.dL (j + 1)).2)⟩ a.1 :=
      ⟨1, by rw [ha_eq]; simpa using Subtype.ext (S.rCut_pp (S.C_symm (S.dL (j + 1)).2))⟩
    have hR : S.inRight a.1 := by
      have hsymm_orb : S.ρC.SameCycle ⟨S.x.symm, S.C_symm S.C_x⟩
          ⟨(S.dL (j + 1)).1.symm, S.C_symm (S.dL (j + 1)).2⟩ := by
        have hdic := S.C_orbit_dichotomy ⟨(S.dL (j + 1)).1.symm, S.C_symm (S.dL (j + 1)).2⟩
        refine hdic.resolve_left (fun hL => ?_)
        obtain ⟨i, hi⟩ := S.exists_dL_of_sameCycle hL
        have hτi : (S.dL i).1 = S.τ (S.dL j).1 := (congrArg Subtype.val hi).trans hτ.symm
        exact S.dL_ne_τ_dL j i hτi
      have hR0 : S.inRight ⟨S.p (S.p (S.dL (j + 1)).1.symm),
          S.not_C_pp_of_C (S.C_symm (S.dL (j + 1)).2)⟩ :=
        eqvGen_mapRel_of_faceSameCycle ((S.pCut_sameCycle_pp_iff _ _).mpr hsymm_orb)
      exact Relation.EqvGen.trans _ _ _ hR0 (Relation.EqvGen.rel _ _ (Or.inl hstep))
    exact (S.inLeft_iff_not_inRight a.1).mp a.2 hR

private lemma DLeft_at_uL (a : S.DLeft) (j : ZMod S.kNum) (hfst : a.1.1.fst = S.uL j) :
    a = S.f1L j ∨ a = S.gL j ∨ a = S.f0L j := by
  have h4 := (S.deg4_structure (S.vec_C_fst (S.dL j).2) rfl).2.2.2.1 a.1.1 |>.mp hfst
  rcases h4 with h | h | h | h
  · exact absurd (h ▸ (S.dL j).2) a.1.2
  · left; exact Subtype.ext (Subtype.ext (h.trans (S.f1L_val j).symm))
  · right; left; exact Subtype.ext (Subtype.ext (h.trans (S.gL_val j).symm))
  · right; right
    exact Subtype.ext (Subtype.ext (h.trans ((S.r_inv_eq_r3_C (S.dL j).2).symm.trans (S.f0L_val j).symm)))

private def inIL (v : Fin 209) : Prop :=
  ¬ S.isTip v ∧ ∀ a : S.DCut, a.1.fst = v → S.inLeft a

private abbrev IL : Type := {v : Fin 209 // S.inIL v}

private lemma inIL_of_DLeft {a : S.DLeft} (hnt : ¬ S.isTip a.1.1.fst) : S.inIL a.1.1.fst := by
  refine ⟨hnt, fun b hb => ?_⟩
  have hsc : S.rCut.SameCycle a.1 b := S.rCut_sameCycle_of_not_isTip hnt hb.symm
  exact Relation.EqvGen.trans _ _ _ a.2 (Relation.EqvGen.rel _ _ (Or.inl hsc))

private lemma inIL_uL (j : ZMod S.kNum) : S.inIL (S.uL j) := by
  have hnt : ¬ S.isTip (S.uL j) := by
    rw [S.isTip_iff_exists_wL]; rintro ⟨i, hi⟩; exact S.wL_ne_uL i j hi
  have hfst : (S.f1L j).1.1.fst = S.uL j := S.f1L_fst j
  exact hfst ▸ S.inIL_of_DLeft (a := S.f1L j) (by rwa [hfst])

private lemma not_C_of_inIL_inIL {v w : Fin 209} (hv : S.inIL v) (hw : S.inIL w)
    (hadj : S.G.Adj v w) : ¬ S.C ⟨(v, w), hadj⟩ := by
  intro hc
  let d : S.G.Dart := ⟨(v, w), hadj⟩
  have hL : S.inLeft ⟨S.r d, S.not_C_r_of_C hc⟩ := hv.2 _ (S.r_fst d)
  have hR_inL : S.inLeft ⟨S.r d.symm, S.not_C_r_of_C (S.C_symm hc)⟩ := hw.2 _ (S.r_fst d.symm)
  have horb1 : S.ρC.SameCycle ⟨S.x, S.C_x⟩ ⟨d, hc⟩ := by
    rcases S.C_orbit_dichotomy ⟨d, hc⟩ with h1 | h2
    · exact h1
    · exfalso
      have hR : S.inRight ⟨S.r d, S.not_C_r_of_C hc⟩ := by
        have h0 : S.pCut.SameCycle S.eR ⟨S.p (S.p d), S.not_C_pp_of_C hc⟩ :=
          (S.pCut_sameCycle_pp_iff _ _).mpr h2
        have h1 : S.pCut.SameCycle ⟨S.p (S.p d), S.not_C_pp_of_C hc⟩ ⟨S.r d, S.not_C_r_of_C hc⟩ :=
          ⟨1, by simpa using Subtype.ext (S.pCut_pp hc)⟩
        exact eqvGen_mapRel_of_faceSameCycle (h0.trans h1)
      exact (S.inLeft_iff_not_inRight _).mp hL hR
  have horb2 : S.ρC.SameCycle ⟨S.x, S.C_x⟩ ⟨d.symm, S.C_symm hc⟩ := by
    rcases S.C_orbit_dichotomy ⟨d.symm, S.C_symm hc⟩ with h1 | h2
    · exact h1
    · exfalso
      have hR : S.inRight ⟨S.r d.symm, S.not_C_r_of_C (S.C_symm hc)⟩ := by
        have h0 : S.pCut.SameCycle S.eR ⟨S.p (S.p d.symm), S.not_C_pp_of_C (S.C_symm hc)⟩ :=
          (S.pCut_sameCycle_pp_iff _ _).mpr h2
        have h1 : S.pCut.SameCycle ⟨S.p (S.p d.symm), S.not_C_pp_of_C (S.C_symm hc)⟩
            ⟨S.r d.symm, S.not_C_r_of_C (S.C_symm hc)⟩ :=
          ⟨1, by simpa using Subtype.ext (S.pCut_pp (S.C_symm hc))⟩
        exact eqvGen_mapRel_of_faceSameCycle (h0.trans h1)
      exact (S.inLeft_iff_not_inRight _).mp hR_inL hR
  obtain ⟨j, hj⟩ := S.exists_dL_of_sameCycle horb1
  obtain ⟨i, hi⟩ := S.exists_dL_of_sameCycle horb2
  have hτ : (S.dL i).1 = S.τ (S.dL (j - 1)).1 := by
    have hsub := S.dL_add_one (j - 1)
    rw [sub_add_cancel] at hsub
    have hval := congrArg Subtype.val hsub
    change (S.dL j).1 = (S.τ (S.dL (j - 1)).1).symm at hval
    have := congrArg SimpleGraph.Dart.symm hval
    rw [SimpleGraph.Dart.symm_symm] at this
    calc (S.dL i).1 = d.symm := congrArg Subtype.val hi
      _ = (S.dL j).1.symm := congrArg (fun a : {d : S.G.Dart // S.C d} => a.1.symm) hj.symm
      _ = S.τ (S.dL (j - 1)).1 := this
  exact S.dL_ne_τ_dL (j - 1) i hτ

private lemma card_IL_add_kNum : Fintype.card S.IL + S.kNum = cycleCount S.rL := by
  let e : Quot S.rL.SameCycle ≃ S.IL ⊕ ZMod S.kNum :=
    { toFun := Quot.lift (fun a =>
        if htip : S.isTip a.1.1.fst then
          Sum.inr (Classical.choose ((S.isTip_iff_exists_wL a.1.1.fst).mp htip))
        else
          Sum.inl ⟨a.1.1.fst, S.inIL_of_DLeft htip⟩) (by
        intro a b hab
        have hfst : a.1.1.fst = b.1.1.fst := by
          obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
          clear hab
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (S.rCut_fst _).symm
        by_cases htip : S.isTip a.1.1.fst
        · have htip' : S.isTip b.1.1.fst := hfst ▸ htip
          rw [dif_pos htip, dif_pos htip']
          congr 1
          apply S.wL_injective
          have h1 := Classical.choose_spec ((S.isTip_iff_exists_wL a.1.1.fst).mp htip)
          have h2 := Classical.choose_spec ((S.isTip_iff_exists_wL b.1.1.fst).mp htip')
          exact h1.trans (hfst.trans h2.symm)
        · have htip' : ¬ S.isTip b.1.1.fst := hfst ▸ htip
          rw [dif_neg htip, dif_neg htip']
          congr 1; exact Subtype.ext hfst)
      invFun := fun s => match s with
        | Sum.inl v =>
          let d := Classical.choose (S.exists_dcut_at_vertex v.1)
          have hd := Classical.choose_spec (S.exists_dcut_at_vertex v.1)
          Quot.mk S.rL.SameCycle ⟨d, v.2.2 d hd⟩
        | Sum.inr j => Quot.mk S.rL.SameCycle (S.e0L j)
      left_inv := by
        intro q
        refine Quot.inductionOn q fun a => ?_
        dsimp only
        by_cases htip : S.isTip a.1.1.fst
        · rw [dif_pos htip]
          dsimp only
          set j := Classical.choose ((S.isTip_iff_exists_wL a.1.1.fst).mp htip)
          have hj : S.wL j = a.1.1.fst := Classical.choose_spec ((S.isTip_iff_exists_wL a.1.1.fst).mp htip)
          apply Quot.sound
          rcases S.DLeft_at_wL a j hj.symm with h | h
          · exact ⟨0, by simpa using h.symm⟩
          · exact ⟨1, by simpa [S.rL_e0L] using h.symm⟩
        · rw [dif_neg htip]
          dsimp only
          apply Quot.sound
          have hd := Classical.choose_spec (S.exists_dcut_at_vertex a.1.1.fst)
          have hsc : S.rCut.SameCycle (Classical.choose (S.exists_dcut_at_vertex a.1.1.fst)) a.1 :=
            S.rCut_sameCycle_of_not_isTip (by rwa [hd]) hd
          obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc
          have hpow : ∀ m : ℕ, ∀ x : S.DLeft, ((S.rL ^ m) x).1 = (S.rCut ^ m) x.1 := by
            intro m x; induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg S.rCut ih
          exact sameCycle_iff_exists_nat_pow.mpr ⟨n, Subtype.ext ((hpow n _).trans hn)⟩
      right_inv := by
        rintro (⟨v, hv⟩ | j)
        · dsimp only
          have hd := Classical.choose_spec (S.exists_dcut_at_vertex v)
          have hnt : ¬ S.isTip (Classical.choose (S.exists_dcut_at_vertex v)).1.fst := by
            rw [hd]; exact hv.1
          rw [dif_neg hnt]
          congr 1; exact Subtype.ext hd
        · dsimp only
          have htip : S.isTip (S.e0L j).1.1.fst := (S.isTip_iff_exists_wL _).mpr ⟨j, rfl⟩
          rw [dif_pos htip]
          congr 1
          apply S.wL_injective
          exact Classical.choose_spec ((S.isTip_iff_exists_wL _).mp htip) }
  unfold cycleCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, ZMod.card]

private lemma not_adj_uL_succ (j : ZMod S.kNum) : ¬ S.G.Adj (S.uL j) (S.uL (j + 1)) := by
  intro hadj
  let d : S.G.Dart := ⟨(S.uL j, S.uL (j + 1)), hadj⟩
  have hnd : ¬ S.C d := S.not_C_of_inIL_inIL (S.inIL_uL j) (S.inIL_uL (j + 1)) hadj
  let dL0 : S.DLeft := ⟨⟨d, hnd⟩, (S.inIL_uL j).2 ⟨d, hnd⟩ rfl⟩
  have hd_g0 : dL0 = S.gL j := by
    rcases S.DLeft_at_uL dL0 j rfl with h | h | h
    · exfalso
      have hsnd : dL0.1.1.snd = (S.f1L j).1.1.snd := congrArg (fun a : S.DLeft => a.1.1.snd) h
      rw [S.f1L_snd] at hsnd
      exact S.wL_ne_uL (j - 1) (j + 1) hsnd.symm
    · exact h
    · exfalso
      have hsnd : dL0.1.1.snd = (S.f0L j).1.1.snd := congrArg (fun a : S.DLeft => a.1.1.snd) h
      rw [S.f0L_snd] at hsnd
      exact S.wL_ne_uL j (j + 1) hsnd.symm
  have hd_g1 : S.σL dL0 = S.gL (j + 1) := by
    rcases S.DLeft_at_uL (S.σL dL0) (j + 1) rfl with h | h | h
    · exfalso
      have hsnd : (S.σL dL0).1.1.snd = (S.f1L (j + 1)).1.1.snd :=
        congrArg (fun a : S.DLeft => a.1.1.snd) h
      rw [S.f1L_snd, add_sub_cancel_right] at hsnd
      exact S.wL_ne_uL j j hsnd.symm
    · exact h
    · exfalso
      have hsnd : (S.σL dL0).1.1.snd = (S.f0L (j + 1)).1.1.snd :=
        congrArg (fun a : S.DLeft => a.1.1.snd) h
      rw [S.f0L_snd] at hsnd
      exact S.wL_ne_uL (j + 1) j hsnd.symm
  have hg1_symm : (S.gL (j + 1)).1.1.symm = (S.gL j).1.1 := by
    have h1 := congrArg (fun a : S.DLeft => a.1.1.symm) hd_g1
    have h2 := congrArg (fun a : S.DLeft => a.1.1) hd_g0
    simpa only [SimpleGraph.Dart.symm_symm] using h1.symm.trans h2
  have hp1 : S.p (S.r (S.p (S.p (S.dL j).1))) = (S.gL (j + 1)).1.1 := by
    rw [S.C_p_r_pp (S.dL j).2, S.gL_val]
    have hρ : S.ρ (S.dL j).1 = (S.dL (j + 1)).1 := (congrArg Subtype.val (S.dL_add_one j)).symm
    rw [hρ]
  have hp2 : S.p (S.gL (j + 1)).1.1 = S.r⁻¹ (S.dL j).1 := by
    rw [S.p_apply, hg1_symm, S.gL_val, S.r_inv_eq_r3_C (S.dL j).2]
  have hp3 : S.p (S.r⁻¹ (S.dL j).1) = S.r (S.p (S.p (S.dL j).1)) :=
    S.C_p_r_inv (S.dL j).2
  set e1 := S.r (S.p (S.p (S.dL j).1))
  have hp_cube : (S.p ^ 3) e1 = e1 := by
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
    rw [hp1, hp2, hp3]
  have hle3 : faceSize S.r e1 ≤ 3 := by
    rw [S.faceSize_eq_orbSize]
    by_contra hgt
    have hinj := (pow_orbSize_eq_self S.p e1).2
    have h0 := hinj 3 0 (by omega) (orbSize_pos S.p e1) hp_cube
    omega
  dsimp only [e1] at hle3
  rcases S.C_opp_57 (S.dL j).2 with ⟨h5, _⟩ | ⟨h7, _⟩ <;> omega

private abbrev V' : Type := (S.IL × Bool) ⊕ ZMod S.kNum

private lemma card_V'_eq (hbig : 2 * cycleCount S.rL ≥ 210 + S.kNum) :
    Fintype.card S.V' = 2 * cycleCount S.rL - S.kNum ∧ 210 ≤ Fintype.card S.V' := by
  have h1 := S.card_IL_add_kNum
  have hcard : Fintype.card S.V' = 2 * Fintype.card S.IL + S.kNum := by
    unfold V'
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, ZMod.card]
    ring
  omega

private def G'Adj : S.V' → S.V' → Prop
  | Sum.inl (v, false), Sum.inl (w, false) => S.G.Adj v.1 w.1
  | Sum.inl (v, true), Sum.inl (w, true) => S.G.Adj v.1 w.1
  | Sum.inl (v, false), Sum.inl (w, true) => ∃ j : ZMod S.kNum, v.1 = S.uL j ∧ w.1 = S.uL (j + 1)
  | Sum.inl (v, true), Sum.inl (w, false) => ∃ j : ZMod S.kNum, w.1 = S.uL j ∧ v.1 = S.uL (j + 1)
  | Sum.inr j, Sum.inl (v, false) => v.1 = S.uL j ∨ v.1 = S.uL (j + 1)
  | Sum.inl (v, false), Sum.inr j => v.1 = S.uL j ∨ v.1 = S.uL (j + 1)
  | Sum.inr j, Sum.inl (v, true) => v.1 = S.uL (j + 1) ∨ v.1 = S.uL (j + 2)
  | Sum.inl (v, true), Sum.inr j => v.1 = S.uL (j + 1) ∨ v.1 = S.uL (j + 2)
  | Sum.inr _, Sum.inr _ => False

private noncomputable def G' : SimpleGraph S.V' :=
  { Adj := S.G'Adj
    symm := ⟨by
      rintro (⟨v, b1⟩ | j1) (⟨w, b2⟩ | j2) h
      · cases b1 <;> cases b2
        · exact S.G.symm.symm _ _ h
        · exact h
        · exact h
        · exact S.G.symm.symm _ _ h
      · cases b1 <;> exact h
      · cases b2 <;> exact h
      · exact h⟩
    loopless := ⟨by
      rintro (⟨v, b⟩ | j) h
      · cases b <;> exact S.G.loopless.irrefl v.1 h
      · exact h⟩ }

private abbrev D' : Type := (S.DLeft × Bool) ⊕ (ZMod S.kNum × Bool)

private noncomputable def embV (b : Bool) (v : Fin 209) (hv : S.inIL v ∨ S.isTip v) : S.V' :=
  if htip : S.isTip v then
    let j := Classical.choose ((S.isTip_iff_exists_wL v).mp htip)
    Sum.inr (if b then j - 1 else j)
  else
    Sum.inl (⟨v, hv.resolve_right htip⟩, b)

private lemma embV_inIL (b : Bool) (v : Fin 209) (hv : S.inIL v) :
    S.embV b v (Or.inl hv) = Sum.inl (⟨v, hv⟩, b) := by
  unfold embV
  rw [dif_neg hv.1]

private lemma embV_wL (b : Bool) (j : ZMod S.kNum) :
    S.embV b (S.wL j) (Or.inr ((S.isTip_iff_exists_wL _).mpr ⟨j, rfl⟩)) =
      Sum.inr (if b then j - 1 else j) := by
  unfold embV
  have htip : S.isTip (S.wL j) := (S.isTip_iff_exists_wL _).mpr ⟨j, rfl⟩
  rw [dif_pos htip]
  have hch : Classical.choose ((S.isTip_iff_exists_wL (S.wL j)).mp htip) = j :=
    S.wL_injective (Classical.choose_spec ((S.isTip_iff_exists_wL (S.wL j)).mp htip))
  rw [hch]

private lemma DLeft_fst_mem (a : S.DLeft) : S.inIL a.1.1.fst ∨ S.isTip a.1.1.fst := by
  by_cases h : S.isTip a.1.1.fst
  · exact Or.inr h
  · exact Or.inl (S.inIL_of_DLeft h)

private lemma DLeft_snd_mem (a : S.DLeft) : S.inIL a.1.1.snd ∨ S.isTip a.1.1.snd :=
  S.DLeft_fst_mem (S.σL a)

private lemma G'_adj_emb (b : Bool) (a : S.DLeft) :
    S.G'.Adj (S.embV b a.1.1.fst (S.DLeft_fst_mem a))
      (S.embV b a.1.1.snd (S.DLeft_snd_mem a)) := by
  by_cases hf : S.isTip a.1.1.fst
  · obtain ⟨j, hj⟩ := (S.isTip_iff_exists_wL _).mp hf
    rcases S.DLeft_at_wL a j hj.symm with rfl | rfl
    · have h1 : S.embV b (S.e0L j).1.1.fst (S.DLeft_fst_mem (S.e0L j)) =
          Sum.inr (if b then j - 1 else j) := S.embV_wL b j
      have h2 : S.embV b (S.e0L j).1.1.snd (S.DLeft_snd_mem (S.e0L j)) =
          Sum.inl (⟨S.uL j, S.inIL_uL j⟩, b) := by
        have hs := S.e0L_snd j
        unfold embV
        have hnt : ¬ S.isTip (S.e0L j).1.1.snd := by rw [hs]; exact (S.inIL_uL j).1
        rw [dif_neg hnt]
        congr 1; exact Prod.ext (Subtype.ext hs) rfl
      rw [h1, h2]
      cases b
      · exact Or.inl rfl
      · change S.uL j = S.uL (j - 1 + 1) ∨ _
        left; rw [sub_add_cancel]
    · have h1 : S.embV b (S.e1L j).1.1.fst (S.DLeft_fst_mem (S.e1L j)) =
          Sum.inr (if b then j - 1 else j) := by
        have hf1 := S.e1L_fst j
        unfold embV
        have ht : S.isTip (S.e1L j).1.1.fst := (S.isTip_iff_exists_wL _).mpr ⟨j, hf1.symm⟩
        rw [dif_pos ht]
        have hch : Classical.choose ((S.isTip_iff_exists_wL _).mp ht) = j :=
          S.wL_injective ((Classical.choose_spec ((S.isTip_iff_exists_wL _).mp ht)).trans hf1)
        rw [hch]
      have h2 : S.embV b (S.e1L j).1.1.snd (S.DLeft_snd_mem (S.e1L j)) =
          Sum.inl (⟨S.uL (j + 1), S.inIL_uL (j + 1)⟩, b) := by
        have hs := S.e1L_snd j
        unfold embV
        have hnt : ¬ S.isTip (S.e1L j).1.1.snd := by rw [hs]; exact (S.inIL_uL (j + 1)).1
        rw [dif_neg hnt]
        congr 1; exact Prod.ext (Subtype.ext hs) rfl
      rw [h1, h2]
      cases b
      · exact Or.inr rfl
      · change _ ∨ S.uL (j + 1) = S.uL (j - 1 + 2)
        right; congr 1; ring
  · by_cases hs : S.isTip a.1.1.snd
    · obtain ⟨j, hj⟩ := (S.isTip_iff_exists_wL _).mp hs
      have hσ : (S.σL a).1.1.fst = S.wL j := hj.symm
      rcases S.DLeft_at_wL (S.σL a) j hσ with h | h
      · have ha : a = S.f0L j := by
          have := congrArg S.σL h
          simpa [σL, f0L, S.σCut_invol] using this
        subst ha
        have h1 : S.embV b (S.f0L j).1.1.fst (S.DLeft_fst_mem (S.f0L j)) =
            Sum.inl (⟨S.uL j, S.inIL_uL j⟩, b) := by
          have hf0 := S.f0L_fst j
          unfold embV
          have hnt : ¬ S.isTip (S.f0L j).1.1.fst := by rw [hf0]; exact (S.inIL_uL j).1
          rw [dif_neg hnt]
          congr 1; exact Prod.ext (Subtype.ext hf0) rfl
        have h2 : S.embV b (S.f0L j).1.1.snd (S.DLeft_snd_mem (S.f0L j)) =
            Sum.inr (if b then j - 1 else j) := S.embV_wL b j
        rw [h1, h2]
        cases b
        · exact Or.inl rfl
        · change S.uL j = S.uL (j - 1 + 1) ∨ _
          left; rw [sub_add_cancel]
      · have ha : a = S.f1L (j + 1) := by
          have := congrArg S.σL h
          have ha' : a = S.σL (S.e1L j) := by simpa [σL, S.σCut_invol] using this
          simpa [f1L, add_sub_cancel_right] using ha'
        subst ha
        have h1 : S.embV b (S.f1L (j + 1)).1.1.fst (S.DLeft_fst_mem (S.f1L (j + 1))) =
            Sum.inl (⟨S.uL (j + 1), S.inIL_uL (j + 1)⟩, b) := by
          have hf1 := S.f1L_fst (j + 1)
          unfold embV
          have hnt : ¬ S.isTip (S.f1L (j + 1)).1.1.fst := by rw [hf1]; exact (S.inIL_uL (j + 1)).1
          rw [dif_neg hnt]
          congr 1; exact Prod.ext (Subtype.ext hf1) rfl
        have h2 : S.embV b (S.f1L (j + 1)).1.1.snd (S.DLeft_snd_mem (S.f1L (j + 1))) =
            Sum.inr (if b then j - 1 else j) := by
          have hs1 : (S.f1L (j + 1)).1.1.snd = S.wL j := by
            rw [S.f1L_snd, add_sub_cancel_right]
          unfold embV
          have ht : S.isTip (S.f1L (j + 1)).1.1.snd := (S.isTip_iff_exists_wL _).mpr ⟨j, hs1.symm⟩
          rw [dif_pos ht]
          have hch : Classical.choose ((S.isTip_iff_exists_wL _).mp ht) = j :=
            S.wL_injective ((Classical.choose_spec ((S.isTip_iff_exists_wL _).mp ht)).trans hs1)
          rw [hch]
        rw [h1, h2]
        cases b
        · exact Or.inr rfl
        · change _ ∨ S.uL (j + 1) = S.uL (j - 1 + 2)
          right; congr 1; ring
    · have h1 : S.embV b a.1.1.fst (S.DLeft_fst_mem a) =
          Sum.inl (⟨a.1.1.fst, S.inIL_of_DLeft hf⟩, b) := by unfold embV; rw [dif_neg hf]
      have h2 : S.embV b a.1.1.snd (S.DLeft_snd_mem a) =
          Sum.inl (⟨a.1.1.snd, S.inIL_of_DLeft (a := S.σL a) hs⟩, b) := by unfold embV; rw [dif_neg hs]
      rw [h1, h2]
      cases b <;> exact a.1.1.adj

private noncomputable def dartToG' : S.D' → S.G'.Dart
  | Sum.inl (a, b) =>
    ⟨(S.embV b a.1.1.fst (S.DLeft_fst_mem a), S.embV b a.1.1.snd (S.DLeft_snd_mem a)),
      S.G'_adj_emb b a⟩
  | Sum.inr (j, false) =>
    ⟨(Sum.inl (⟨S.uL j, S.inIL_uL j⟩, false), Sum.inl (⟨S.uL (j + 1), S.inIL_uL (j + 1)⟩, true)),
      ⟨j, rfl, rfl⟩⟩
  | Sum.inr (j, true) =>
    ⟨(Sum.inl (⟨S.uL (j + 1), S.inIL_uL (j + 1)⟩, true), Sum.inl (⟨S.uL j, S.inIL_uL j⟩, false)),
      ⟨j, rfl, rfl⟩⟩

private lemma embV_injective (b : Bool) {v w : Fin 209}
    {hv : S.inIL v ∨ S.isTip v} {hw : S.inIL w ∨ S.isTip w}
    (h : S.embV b v hv = S.embV b w hw) : v = w := by
  unfold embV at h
  by_cases htv : S.isTip v <;> by_cases htw : S.isTip w
  · rw [dif_pos htv, dif_pos htw] at h
    have hinj := Sum.inr.inj h
    have hch : Classical.choose ((S.isTip_iff_exists_wL v).mp htv) =
        Classical.choose ((S.isTip_iff_exists_wL w).mp htw) := by
      cases b
      · simpa using hinj
      · simpa using hinj
    have h1 := Classical.choose_spec ((S.isTip_iff_exists_wL v).mp htv)
    have h2 := Classical.choose_spec ((S.isTip_iff_exists_wL w).mp htw)
    rw [← h1, ← h2, hch]
  · rw [dif_pos htv, dif_neg htw] at h; cases h
  · rw [dif_neg htv, dif_pos htw] at h; cases h
  · rw [dif_neg htv, dif_neg htw] at h
    exact congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj h))

private lemma embV_eq_inl_bool {b : Bool} {v : Fin 209} {hv : S.inIL v ∨ S.isTip v}
    {w : S.IL} {b' : Bool} (h : S.embV b v hv = Sum.inl (w, b')) : b = b' := by
  unfold embV at h
  by_cases htv : S.isTip v
  · rw [dif_pos htv] at h; cases h
  · rw [dif_neg htv] at h; exact congrArg Prod.snd (Sum.inl.inj h)

private lemma embV_not_both_inr (a : S.DLeft) :
    ¬ (S.isTip a.1.1.fst ∧ S.isTip a.1.1.snd) := by
  rintro ⟨hf, hs⟩
  obtain ⟨j, hj⟩ := (S.isTip_iff_exists_wL _).mp hf
  rcases S.DLeft_at_wL a j hj.symm with rfl | rfl
  · rw [S.e0L_snd] at hs; exact (S.inIL_uL j).1 hs
  · rw [S.e1L_snd] at hs; exact (S.inIL_uL (j + 1)).1 hs

private lemma dartToG'_injective : Function.Injective S.dartToG' := by
  intro x y hxy
  have hfst := congrArg (fun d : S.G'.Dart => d.fst) hxy
  have hsnd := congrArg (fun d : S.G'.Dart => d.snd) hxy
  rcases x with ⟨a1, b1⟩ | ⟨j1, b1⟩ <;> rcases y with ⟨a2, b2⟩ | ⟨j2, b2⟩
  · have hb : b1 = b2 := by
      by_cases hf1 : S.isTip a1.1.1.fst
      · have hs1 : ¬ S.isTip a1.1.1.snd := fun hs => S.embV_not_both_inr a1 ⟨hf1, hs⟩
        have hs1_eq : S.embV b1 a1.1.1.snd (S.DLeft_snd_mem a1) =
            Sum.inl (⟨a1.1.1.snd, S.inIL_of_DLeft (a := S.σL a1) hs1⟩, b1) := by
          unfold embV; rw [dif_neg hs1]
        exact (S.embV_eq_inl_bool (hv := S.DLeft_snd_mem a2) (hsnd.symm.trans hs1_eq)).symm
      · have hf1_eq : S.embV b1 a1.1.1.fst (S.DLeft_fst_mem a1) =
            Sum.inl (⟨a1.1.1.fst, S.inIL_of_DLeft hf1⟩, b1) := by
          unfold embV; rw [dif_neg hf1]
        exact (S.embV_eq_inl_bool (hv := S.DLeft_fst_mem a2) (hfst.symm.trans hf1_eq)).symm
    subst hb
    have h1 := S.embV_injective b1 (hv := S.DLeft_fst_mem a1) (hw := S.DLeft_fst_mem a2) hfst
    have h2 := S.embV_injective b1 (hv := S.DLeft_snd_mem a1) (hw := S.DLeft_snd_mem a2) hsnd
    have ha : a1 = a2 := Subtype.ext (Subtype.ext (SimpleGraph.Dart.ext a1.1.1 a2.1.1 (Prod.ext h1 h2)))
    rw [ha]
  · exfalso
    cases b2
    · have hb1 := S.embV_eq_inl_bool (hv := S.DLeft_fst_mem a1) hfst
      have hb2 := S.embV_eq_inl_bool (hv := S.DLeft_snd_mem a1) hsnd
      rw [hb1] at hb2; cases hb2
    · have hb1 := S.embV_eq_inl_bool (hv := S.DLeft_fst_mem a1) hfst
      have hb2 := S.embV_eq_inl_bool (hv := S.DLeft_snd_mem a1) hsnd
      rw [hb1] at hb2; cases hb2
  · exfalso
    cases b1
    · have hb1 := S.embV_eq_inl_bool (hv := S.DLeft_fst_mem a2) hfst.symm
      have hb2 := S.embV_eq_inl_bool (hv := S.DLeft_snd_mem a2) hsnd.symm
      rw [hb1] at hb2; cases hb2
    · have hb1 := S.embV_eq_inl_bool (hv := S.DLeft_fst_mem a2) hfst.symm
      have hb2 := S.embV_eq_inl_bool (hv := S.DLeft_snd_mem a2) hsnd.symm
      rw [hb1] at hb2; cases hb2
  · cases b1 <;> cases b2
    · congr 1
      exact Prod.ext (S.uL_injective (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hfst)))) rfl
    · cases (congrArg Prod.snd (Sum.inl.inj hfst))
    · cases (congrArg Prod.snd (Sum.inl.inj hfst))
    · congr 1
      exact Prod.ext (S.uL_injective (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hsnd)))) rfl

private lemma dartToG'_surjective : Function.Surjective S.dartToG' := by
  intro d
  cases h1 : d.fst with
  | inl p1 =>
    rcases p1 with ⟨v, b1⟩
    cases h2 : d.snd with
    | inl p2 =>
      rcases p2 with ⟨w, b2⟩
      cases b1 <;> cases b2
      · have hadj : S.G.Adj v.1 w.1 := by have ha := d.adj; rw [h1, h2] at ha; exact ha
        let a : S.G.Dart := ⟨(v.1, w.1), hadj⟩
        have hnd : ¬ S.C a := S.not_C_of_inIL_inIL v.2 w.2 hadj
        let aL : S.DLeft := ⟨⟨a, hnd⟩, v.2.2 ⟨a, hnd⟩ rfl⟩
        refine ⟨Sum.inl (aL, false), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
        · rw [h1]; exact S.embV_inIL false v.1 v.2
        · rw [h2]; exact S.embV_inIL false w.1 w.2
      · have hex : ∃ j : ZMod S.kNum, v.1 = S.uL j ∧ w.1 = S.uL (j + 1) := by
          have ha := d.adj; rw [h1, h2] at ha; exact ha
        obtain ⟨j, hv, hw⟩ := hex
        refine ⟨Sum.inr (j, false), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
        · rw [h1]; change Sum.inl (⟨S.uL j, _⟩, false) = Sum.inl (v, false)
          congr 1; exact Prod.ext (Subtype.ext hv.symm) rfl
        · rw [h2]; change Sum.inl (⟨S.uL (j + 1), _⟩, true) = Sum.inl (w, true)
          congr 1; exact Prod.ext (Subtype.ext hw.symm) rfl
      · have hex : ∃ j : ZMod S.kNum, w.1 = S.uL j ∧ v.1 = S.uL (j + 1) := by
          have ha := d.adj; rw [h1, h2] at ha; exact ha
        obtain ⟨j, hw, hv⟩ := hex
        refine ⟨Sum.inr (j, true), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
        · rw [h1]; change Sum.inl (⟨S.uL (j + 1), _⟩, true) = Sum.inl (v, true)
          congr 1; exact Prod.ext (Subtype.ext hv.symm) rfl
        · rw [h2]; change Sum.inl (⟨S.uL j, _⟩, false) = Sum.inl (w, false)
          congr 1; exact Prod.ext (Subtype.ext hw.symm) rfl
      · have hadj : S.G.Adj v.1 w.1 := by have ha := d.adj; rw [h1, h2] at ha; exact ha
        let a : S.G.Dart := ⟨(v.1, w.1), hadj⟩
        have hnd : ¬ S.C a := S.not_C_of_inIL_inIL v.2 w.2 hadj
        let aL : S.DLeft := ⟨⟨a, hnd⟩, v.2.2 ⟨a, hnd⟩ rfl⟩
        refine ⟨Sum.inl (aL, true), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
        · rw [h1]; exact S.embV_inIL true v.1 v.2
        · rw [h2]; exact S.embV_inIL true w.1 w.2
    | inr j =>
      cases b1
      · have hor : v.1 = S.uL j ∨ v.1 = S.uL (j + 1) := by
          have ha := d.adj; rw [h1, h2] at ha; exact ha
        rcases hor with hv | hv
        · refine ⟨Sum.inl (S.f0L j, false), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; change S.embV false (S.f0L j).1.1.fst (S.DLeft_fst_mem _) = Sum.inl (v, false)
            have hf0 := S.f0L_fst j
            unfold embV; rw [dif_neg (by rw [hf0]; exact (S.inIL_uL j).1)]
            congr 1; exact Prod.ext (Subtype.ext (hf0.trans hv.symm)) rfl
          · rw [h2]; exact S.embV_wL false j
        · refine ⟨Sum.inl (S.f1L (j + 1), false), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; change S.embV false (S.f1L (j + 1)).1.1.fst (S.DLeft_fst_mem _) = Sum.inl (v, false)
            have hf1 := S.f1L_fst (j + 1)
            unfold embV; rw [dif_neg (by rw [hf1]; exact (S.inIL_uL (j + 1)).1)]
            congr 1; exact Prod.ext (Subtype.ext (hf1.trans hv.symm)) rfl
          · rw [h2]; change S.embV false (S.f1L (j + 1)).1.1.snd (S.DLeft_snd_mem _) = Sum.inr j
            have hs1 : (S.f1L (j + 1)).1.1.snd = S.wL j := by rw [S.f1L_snd, add_sub_cancel_right]
            unfold embV
            have ht : S.isTip (S.f1L (j + 1)).1.1.snd := (S.isTip_iff_exists_wL _).mpr ⟨j, hs1.symm⟩
            rw [dif_pos ht]
            have hch := S.wL_injective ((Classical.choose_spec ((S.isTip_iff_exists_wL _).mp ht)).trans hs1)
            rw [hch]; rfl
      · have hor : v.1 = S.uL (j + 1) ∨ v.1 = S.uL (j + 2) := by
          have ha := d.adj; rw [h1, h2] at ha; exact ha
        rcases hor with hv | hv
        · refine ⟨Sum.inl (S.f0L (j + 1), true), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; change S.embV true (S.f0L (j + 1)).1.1.fst (S.DLeft_fst_mem _) = Sum.inl (v, true)
            have hf0 := S.f0L_fst (j + 1)
            unfold embV; rw [dif_neg (by rw [hf0]; exact (S.inIL_uL (j + 1)).1)]
            congr 1; exact Prod.ext (Subtype.ext (hf0.trans hv.symm)) rfl
          · rw [h2]; exact (S.embV_wL true (j + 1)).trans (by simp)
        · refine ⟨Sum.inl (S.f1L (j + 2), true), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; change S.embV true (S.f1L (j + 2)).1.1.fst (S.DLeft_fst_mem _) = Sum.inl (v, true)
            have hf1 := S.f1L_fst (j + 2)
            unfold embV; rw [dif_neg (by rw [hf1]; exact (S.inIL_uL (j + 2)).1)]
            congr 1; exact Prod.ext (Subtype.ext (hf1.trans hv.symm)) rfl
          · rw [h2]; change S.embV true (S.f1L (j + 2)).1.1.snd (S.DLeft_snd_mem _) = Sum.inr j
            have hs1 : (S.f1L (j + 2)).1.1.snd = S.wL (j + 1) := by rw [S.f1L_snd]; congr 1; ring
            unfold embV
            have ht : S.isTip (S.f1L (j + 2)).1.1.snd := (S.isTip_iff_exists_wL _).mpr ⟨j + 1, hs1.symm⟩
            rw [dif_pos ht]
            have hch := S.wL_injective ((Classical.choose_spec ((S.isTip_iff_exists_wL _).mp ht)).trans hs1)
            rw [hch]; simp
  | inr j =>
    cases h2 : d.snd with
    | inl p2 =>
      rcases p2 with ⟨v, b2⟩
      cases b2
      · have hor : v.1 = S.uL j ∨ v.1 = S.uL (j + 1) := by
          have ha := d.adj; rw [h1, h2] at ha; exact ha
        rcases hor with hv | hv
        · refine ⟨Sum.inl (S.e0L j, false), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; exact S.embV_wL false j
          · rw [h2]; change S.embV false (S.e0L j).1.1.snd (S.DLeft_snd_mem _) = Sum.inl (v, false)
            have hs0 := S.e0L_snd j
            unfold embV; rw [dif_neg (by rw [hs0]; exact (S.inIL_uL j).1)]
            congr 1; exact Prod.ext (Subtype.ext (hs0.trans hv.symm)) rfl
        · refine ⟨Sum.inl (S.e1L j, false), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; change S.embV false (S.e1L j).1.1.fst (S.DLeft_fst_mem _) = Sum.inr j
            have hf1 := S.e1L_fst j
            unfold embV
            have ht : S.isTip (S.e1L j).1.1.fst := (S.isTip_iff_exists_wL _).mpr ⟨j, hf1.symm⟩
            rw [dif_pos ht]
            have hch := S.wL_injective ((Classical.choose_spec ((S.isTip_iff_exists_wL _).mp ht)).trans hf1)
            rw [hch]; rfl
          · rw [h2]; change S.embV false (S.e1L j).1.1.snd (S.DLeft_snd_mem _) = Sum.inl (v, false)
            have hs1 := S.e1L_snd j
            unfold embV; rw [dif_neg (by rw [hs1]; exact (S.inIL_uL (j + 1)).1)]
            congr 1; exact Prod.ext (Subtype.ext (hs1.trans hv.symm)) rfl
      · have hor : v.1 = S.uL (j + 1) ∨ v.1 = S.uL (j + 2) := by
          have ha := d.adj; rw [h1, h2] at ha; exact ha
        rcases hor with hv | hv
        · refine ⟨Sum.inl (S.e0L (j + 1), true), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; exact (S.embV_wL true (j + 1)).trans (by simp)
          · rw [h2]; change S.embV true (S.e0L (j + 1)).1.1.snd (S.DLeft_snd_mem _) = Sum.inl (v, true)
            have hs0 := S.e0L_snd (j + 1)
            unfold embV; rw [dif_neg (by rw [hs0]; exact (S.inIL_uL (j + 1)).1)]
            congr 1; exact Prod.ext (Subtype.ext (hs0.trans hv.symm)) rfl
        · refine ⟨Sum.inl (S.e1L (j + 1), true), SimpleGraph.Dart.ext _ d (Prod.ext ?_ ?_)⟩
          · rw [h1]; change S.embV true (S.e1L (j + 1)).1.1.fst (S.DLeft_fst_mem _) = Sum.inr j
            have hf1 := S.e1L_fst (j + 1)
            unfold embV
            have ht : S.isTip (S.e1L (j + 1)).1.1.fst := (S.isTip_iff_exists_wL _).mpr ⟨j + 1, hf1.symm⟩
            rw [dif_pos ht]
            have hch := S.wL_injective ((Classical.choose_spec ((S.isTip_iff_exists_wL _).mp ht)).trans hf1)
            rw [hch]; simp
          · rw [h2]; change S.embV true (S.e1L (j + 1)).1.1.snd (S.DLeft_snd_mem _) = Sum.inl (v, true)
            have hs1 : (S.e1L (j + 1)).1.1.snd = S.uL (j + 2) := by rw [S.e1L_snd]; congr 1; ring
            unfold embV; rw [dif_neg (by rw [hs1]; exact (S.inIL_uL (j + 2)).1)]
            congr 1; exact Prod.ext (Subtype.ext (hs1.trans hv.symm)) rfl
    | inr j2 =>
      exfalso; have ha := d.adj; rw [h1, h2] at ha; exact ha

private noncomputable def dartEquiv : S.D' ≃ S.G'.Dart :=
  Equiv.ofBijective S.dartToG' ⟨S.dartToG'_injective, S.dartToG'_surjective⟩

private lemma e0L_inj : Function.Injective S.e0L := fun _ _ h =>
  S.wL_injective (congrArg (fun a : S.DLeft => a.1.1.fst) h)

private lemma embV_eq_inl_iff {b : Bool} {v : Fin 209} {hv : S.inIL v ∨ S.isTip v}
    {w : S.IL} {b' : Bool} (h : S.embV b v hv = Sum.inl (w, b')) : v = w.1 ∧ b = b' := by
  unfold embV at h
  by_cases htv : S.isTip v
  · rw [dif_pos htv] at h; cases h
  · rw [dif_neg htv] at h
    have hp := Sum.inl.inj h
    exact ⟨congrArg Subtype.val (congrArg Prod.fst hp), congrArg Prod.snd hp⟩

private lemma dartToG'_fst_inl_eq_inl {a : S.DLeft} {b b' : Bool} {w : S.IL}
    (h : (S.dartToG' (Sum.inl (a, b))).fst = Sum.inl (w, b')) : a.1.1.fst = w.1 ∧ b = b' :=
  S.embV_eq_inl_iff (hv := S.DLeft_fst_mem a) h

private lemma e1L_inj : Function.Injective S.e1L := fun i j h =>
  S.wL_injective (by
    have := congrArg (fun a : S.DLeft => a.1.1.fst) h
    rwa [S.e1L_fst, S.e1L_fst] at this)

private lemma f0L_inj : Function.Injective S.f0L := fun i j h =>
  S.uL_injective (by
    have := congrArg (fun a : S.DLeft => a.1.1.fst) h
    rwa [S.f0L_fst, S.f0L_fst] at this)

private lemma f1L_inj : Function.Injective S.f1L := fun i j h =>
  S.uL_injective (by
    have := congrArg (fun a : S.DLeft => a.1.1.fst) h
    rwa [S.f1L_fst, S.f1L_fst] at this)

private lemma f0L_ne_e1L (i j : ZMod S.kNum) : S.f0L i ≠ S.e1L j := fun h => by
  have := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.f0L_fst, S.e1L_fst] at this
  exact S.wL_ne_uL j i this.symm

private lemma f1L_ne_e0L (i j : ZMod S.kNum) : S.f1L i ≠ S.e0L j := fun h => by
  have := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.f1L_fst, S.e0L_fst] at this
  exact S.wL_ne_uL j i this.symm

private lemma f0L_ne_f1L (i j : ZMod S.kNum) : S.f0L i ≠ S.f1L j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.f0L_fst, S.f1L_fst] at hf
  have hij := S.uL_injective hf
  subst hij
  have hv := congrArg (fun a : S.DLeft => a.1.1) h
  rw [S.f0L_val, S.f1L_val, S.r_inv_eq_r3_C (S.dL i).2] at hv
  exact (S.deg4_structure (S.vec_C_fst (S.dL i).2) rfl).2.2.1.2.2.2.2.1 hv.symm

private lemma f0L_ne_gL (i j : ZMod S.kNum) : S.f0L i ≠ S.gL j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.f0L_fst, S.gL_fst] at hf
  have hij := S.uL_injective hf
  subst hij
  have hv := congrArg (fun a : S.DLeft => a.1.1) h
  rw [S.f0L_val, S.gL_val, S.r_inv_eq_r3_C (S.dL i).2] at hv
  exact (S.deg4_structure (S.vec_C_fst (S.dL i).2) rfl).2.2.1.2.2.2.2.2 hv.symm

private lemma f1L_ne_gL (i j : ZMod S.kNum) : S.f1L i ≠ S.gL j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.f1L_fst, S.gL_fst] at hf
  have hij := S.uL_injective hf
  subst hij
  have hv := congrArg (fun a : S.DLeft => a.1.1) h
  rw [S.f1L_val, S.gL_val] at hv
  exact (S.deg4_structure (S.vec_C_fst (S.dL i).2) rfl).2.2.1.2.2.2.1 hv

private lemma e0L_ne_e1L (i j : ZMod S.kNum) : S.e0L i ≠ S.e1L j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.e0L_fst, S.e1L_fst] at hf
  have hij := S.wL_injective hf
  subst hij
  have hv := congrArg (fun a : S.DLeft => a.1.1) h
  rw [S.e0L_val, S.e1L_val] at hv
  exact (S.deg4_structure (S.vec_C_tip (S.dL i).2) rfl).2.2.1.1 hv

private lemma e0L_ne_f0L (i j : ZMod S.kNum) : S.e0L i ≠ S.f0L j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.e0L_fst, S.f0L_fst] at hf
  exact S.wL_ne_uL i j hf

private lemma e1L_ne_f1L (i j : ZMod S.kNum) : S.e1L i ≠ S.f1L j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.e1L_fst, S.f1L_fst] at hf
  exact S.wL_ne_uL i j hf

private lemma e0L_ne_gL (i j : ZMod S.kNum) : S.e0L i ≠ S.gL j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.e0L_fst, S.gL_fst] at hf
  exact S.wL_ne_uL i j hf

private lemma e1L_ne_gL (i j : ZMod S.kNum) : S.e1L i ≠ S.gL j := fun h => by
  have hf := congrArg (fun a : S.DLeft => a.1.1.fst) h
  rw [S.e1L_fst, S.gL_fst] at hf
  exact S.wL_ne_uL i j hf

private def σ' : Equiv.Perm S.D' :=
  { toFun := fun x => match x with
      | Sum.inl (a, b) => Sum.inl (S.σL a, b)
      | Sum.inr (j, b) => Sum.inr (j, !b)
    invFun := fun x => match x with
      | Sum.inl (a, b) => Sum.inl (S.σL a, b)
      | Sum.inr (j, b) => Sum.inr (j, !b)
    left_inv := by
      rintro (⟨a, b⟩ | ⟨j, b⟩)
      · exact congrArg Sum.inl (Prod.ext (Subtype.ext (S.σCut_invol a.1)) rfl)
      · cases b <;> rfl
    right_inv := by
      rintro (⟨a, b⟩ | ⟨j, b⟩)
      · exact congrArg Sum.inl (Prod.ext (Subtype.ext (S.σCut_invol a.1)) rfl)
      · cases b <;> rfl }

private lemma dartToG'_σ' (x : S.D') : S.dartToG' (S.σ' x) = (S.dartToG' x).symm := by
  rcases x with ⟨a, b⟩ | ⟨j, b⟩
  · apply SimpleGraph.Dart.ext _ _
    apply Prod.ext <;> rfl
  · cases b <;> apply SimpleGraph.Dart.ext _ _ <;> apply Prod.ext <;> rfl

private lemma cycleCount_σ' : cycleCount S.σ' = 2 * cycleCount S.σL + S.kNum := by
  have hinv' : ∀ x : S.D', S.σ' (S.σ' x) = x := by
    rintro (⟨a, b⟩ | ⟨j, b⟩)
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext (S.σCut_invol a.1)) rfl)
    · cases b <;> rfl
  have hne' : ∀ x : S.D', S.σ' x ≠ x := by
    rintro (⟨a, b⟩ | ⟨j, b⟩) h
    · exact S.σCut_ne a.1 (congrArg (fun d : S.DLeft => d.1) (congrArg Prod.fst (Sum.inl.inj h)))
    · cases b <;> cases h
  have h1 := card_eq_two_mul_cycleCount_of_fpf_invol (σ := S.σ') hinv' hne'
  have h2 := card_eq_two_mul_cycleCount_of_fpf_invol (σ := S.σL)
    (fun a => Subtype.ext (S.σCut_invol a.1))
    (fun a h => S.σCut_ne a.1 (congrArg Subtype.val h))
  have hcard : Fintype.card S.D' = 2 * Fintype.card S.DLeft + 2 * S.kNum := by
    unfold D'
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ZMod.card]
    ring
  omega

private noncomputable def r'Fun : S.D' → S.D'
  | Sum.inr (j, false) => Sum.inl (S.f1L j, false)
  | Sum.inr (j, true) => Sum.inl (S.f0L (j + 1), true)
  | Sum.inl (a, false) =>
    if h1 : ∃ j, a = S.f0L j then Sum.inr (Classical.choose h1, false)
    else if h2 : ∃ j, a = S.e1L j then Sum.inl (S.e1L (Classical.choose h2 + 1), true)
    else Sum.inl (S.rL a, false)
  | Sum.inl (a, true) =>
    if h1 : ∃ j, a = S.f1L j then Sum.inr (Classical.choose h1 - 1, true)
    else if h2 : ∃ j, a = S.e0L j then Sum.inl (S.e0L (Classical.choose h2 - 1), false)
    else Sum.inl (S.rL⁻¹ a, true)

private noncomputable def r'InvFun : S.D' → S.D'
  | Sum.inr (j, false) => Sum.inl (S.f0L j, false)
  | Sum.inr (j, true) => Sum.inl (S.f1L (j + 1), true)
  | Sum.inl (a, false) =>
    if h1 : ∃ j, a = S.f1L j then Sum.inr (Classical.choose h1, false)
    else if h2 : ∃ j, a = S.e0L j then Sum.inl (S.e0L (Classical.choose h2 + 1), true)
    else Sum.inl (S.rL⁻¹ a, false)
  | Sum.inl (a, true) =>
    if h1 : ∃ j, a = S.f0L j then Sum.inr (Classical.choose h1 - 1, true)
    else if h2 : ∃ j, a = S.e1L j then Sum.inl (S.e1L (Classical.choose h2 - 1), false)
    else Sum.inl (S.rL a, true)

private lemma r'Fun_f0_false (j : ZMod S.kNum) : S.r'Fun (Sum.inl (S.f0L j, false)) = Sum.inr (j, false) := by
  dsimp only [r'Fun]; rw [dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (S.f0L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.f0L j = S.f0L i)).symm) rfl

private lemma r'Fun_e1_false (j : ZMod S.kNum) : S.r'Fun (Sum.inl (S.e1L j, false)) = Sum.inl (S.e1L (j + 1), true) := by
  dsimp only [r'Fun]
  have hn1 : ¬ ∃ i, S.e1L j = S.f0L i := by rintro ⟨i, hi⟩; exact S.f0L_ne_e1L i j hi.symm
  rw [dif_neg hn1, dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (congrArg (fun t => S.e1L (t + 1))
    (S.e1L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.e1L j = S.e1L i)).symm)) rfl

private lemma r'Fun_f1_true (j : ZMod S.kNum) : S.r'Fun (Sum.inl (S.f1L j, true)) = Sum.inr (j - 1, true) := by
  dsimp only [r'Fun]; rw [dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (congrArg (· - 1)
    (S.f1L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.f1L j = S.f1L i)).symm)) rfl

private lemma r'Fun_e0_true (j : ZMod S.kNum) : S.r'Fun (Sum.inl (S.e0L j, true)) = Sum.inl (S.e0L (j - 1), false) := by
  dsimp only [r'Fun]
  have hn1 : ¬ ∃ i, S.e0L j = S.f1L i := by rintro ⟨i, hi⟩; exact S.f1L_ne_e0L i j hi.symm
  rw [dif_neg hn1, dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (congrArg (fun t => S.e0L (t - 1))
    (S.e0L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.e0L j = S.e0L i)).symm)) rfl

private lemma r'InvFun_f1_false (j : ZMod S.kNum) : S.r'InvFun (Sum.inl (S.f1L j, false)) = Sum.inr (j, false) := by
  dsimp only [r'InvFun]; rw [dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (S.f1L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.f1L j = S.f1L i)).symm) rfl

private lemma r'InvFun_e0_false (j : ZMod S.kNum) : S.r'InvFun (Sum.inl (S.e0L j, false)) = Sum.inl (S.e0L (j + 1), true) := by
  dsimp only [r'InvFun]
  have hn1 : ¬ ∃ i, S.e0L j = S.f1L i := by rintro ⟨i, hi⟩; exact S.f1L_ne_e0L i j hi.symm
  rw [dif_neg hn1, dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (congrArg (fun t => S.e0L (t + 1))
    (S.e0L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.e0L j = S.e0L i)).symm)) rfl

private lemma r'InvFun_f0_true (j : ZMod S.kNum) : S.r'InvFun (Sum.inl (S.f0L j, true)) = Sum.inr (j - 1, true) := by
  dsimp only [r'InvFun]; rw [dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (congrArg (· - 1)
    (S.f0L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.f0L j = S.f0L i)).symm)) rfl

private lemma r'InvFun_e1_true (j : ZMod S.kNum) : S.r'InvFun (Sum.inl (S.e1L j, true)) = Sum.inl (S.e1L (j - 1), false) := by
  dsimp only [r'InvFun]
  have hn1 : ¬ ∃ i, S.e1L j = S.f0L i := by rintro ⟨i, hi⟩; exact S.f0L_ne_e1L i j hi.symm
  rw [dif_neg hn1, dif_pos ⟨j, rfl⟩]
  congr 1; exact Prod.ext (congrArg (fun t => S.e1L (t - 1))
    (S.e1L_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ i, S.e1L j = S.e1L i)).symm)) rfl

private lemma rL_apply_inv (a : S.DLeft) : S.rL (S.rL⁻¹ a) = a := S.rL.apply_symm_apply a

private lemma rL_inv_apply (a : S.DLeft) : S.rL⁻¹ (S.rL a) = a := S.rL.symm_apply_apply a

private lemma r'InvFun_r'Fun (x : S.D') : S.r'InvFun (S.r'Fun x) = x := by
  rcases x with ⟨a, ⟨⟩⟩ | ⟨j, ⟨⟩⟩
  · by_cases h1 : ∃ j, a = S.f0L j
    · obtain ⟨j, rfl⟩ := h1; rw [S.r'Fun_f0_false]; rfl
    · by_cases h2 : ∃ j, a = S.e1L j
      · obtain ⟨j, rfl⟩ := h2; rw [S.r'Fun_e1_false, S.r'InvFun_e1_true, add_sub_cancel_right]
      · have hr : S.r'Fun (Sum.inl (a, false)) = Sum.inl (S.rL a, false) := by
          dsimp only [r'Fun]; rw [dif_neg h1, dif_neg h2]
        rw [hr]
        have hn1 : ¬ ∃ j, S.rL a = S.f1L j := by
          rintro ⟨j, hj⟩
          apply h1; refine ⟨j, S.rL.injective ?_⟩; rw [hj, S.rL_f0L]
        have hn2 : ¬ ∃ j, S.rL a = S.e0L j := by
          rintro ⟨j, hj⟩
          apply h2; refine ⟨j, S.rL.injective ?_⟩; rw [hj, S.rL_e1L]
        dsimp only [r'InvFun]; rw [dif_neg hn1, dif_neg hn2, S.rL_inv_apply]
  · by_cases h1 : ∃ j, a = S.f1L j
    · obtain ⟨j, rfl⟩ := h1; rw [S.r'Fun_f1_true]; change Sum.inl (S.f1L (j - 1 + 1), true) = _
      rw [sub_add_cancel]
    · by_cases h2 : ∃ j, a = S.e0L j
      · obtain ⟨j, rfl⟩ := h2; rw [S.r'Fun_e0_true, S.r'InvFun_e0_false, sub_add_cancel]
      · have hr : S.r'Fun (Sum.inl (a, true)) = Sum.inl (S.rL⁻¹ a, true) := by
          dsimp only [r'Fun]; rw [dif_neg h1, dif_neg h2]
        rw [hr]
        have hn1 : ¬ ∃ j, S.rL⁻¹ a = S.f0L j := by
          rintro ⟨j, hj⟩
          apply h1; refine ⟨j, ?_⟩
          have := congrArg S.rL hj; rw [S.rL_apply_inv, S.rL_f0L] at this; exact this
        have hn2 : ¬ ∃ j, S.rL⁻¹ a = S.e1L j := by
          rintro ⟨j, hj⟩
          apply h2; refine ⟨j, ?_⟩
          have := congrArg S.rL hj; rw [S.rL_apply_inv, S.rL_e1L] at this; exact this
        dsimp only [r'InvFun]; rw [dif_neg hn1, dif_neg hn2, S.rL_apply_inv]
  · exact S.r'InvFun_f1_false j
  · rw [show S.r'Fun (Sum.inr (j, true)) = Sum.inl (S.f0L (j + 1), true) from rfl,
      S.r'InvFun_f0_true, add_sub_cancel_right]

private lemma r'Fun_r'InvFun (x : S.D') : S.r'Fun (S.r'InvFun x) = x := by
  rcases x with ⟨a, ⟨⟩⟩ | ⟨j, ⟨⟩⟩
  · by_cases h1 : ∃ j, a = S.f1L j
    · obtain ⟨j, rfl⟩ := h1; rw [S.r'InvFun_f1_false]; rfl
    · by_cases h2 : ∃ j, a = S.e0L j
      · obtain ⟨j, rfl⟩ := h2; rw [S.r'InvFun_e0_false, S.r'Fun_e0_true, add_sub_cancel_right]
      · have hr : S.r'InvFun (Sum.inl (a, false)) = Sum.inl (S.rL⁻¹ a, false) := by
          dsimp only [r'InvFun]; rw [dif_neg h1, dif_neg h2]
        rw [hr]
        have hn1 : ¬ ∃ j, S.rL⁻¹ a = S.f0L j := by
          rintro ⟨j, hj⟩
          apply h1; refine ⟨j, ?_⟩
          have := congrArg S.rL hj; rw [S.rL_apply_inv, S.rL_f0L] at this; exact this
        have hn2 : ¬ ∃ j, S.rL⁻¹ a = S.e1L j := by
          rintro ⟨j, hj⟩
          apply h2; refine ⟨j, ?_⟩
          have := congrArg S.rL hj; rw [S.rL_apply_inv, S.rL_e1L] at this; exact this
        dsimp only [r'Fun]; rw [dif_neg hn1, dif_neg hn2, S.rL_apply_inv]
  · by_cases h1 : ∃ j, a = S.f0L j
    · obtain ⟨j, rfl⟩ := h1; rw [S.r'InvFun_f0_true]; change Sum.inl (S.f0L (j - 1 + 1), true) = _
      rw [sub_add_cancel]
    · by_cases h2 : ∃ j, a = S.e1L j
      · obtain ⟨j, rfl⟩ := h2; rw [S.r'InvFun_e1_true, S.r'Fun_e1_false, sub_add_cancel]
      · have hr : S.r'InvFun (Sum.inl (a, true)) = Sum.inl (S.rL a, true) := by
          dsimp only [r'InvFun]; rw [dif_neg h1, dif_neg h2]
        rw [hr]
        have hn1 : ¬ ∃ j, S.rL a = S.f1L j := by
          rintro ⟨j, hj⟩
          apply h1; refine ⟨j, S.rL.injective ?_⟩; rw [hj, S.rL_f0L]
        have hn2 : ¬ ∃ j, S.rL a = S.e0L j := by
          rintro ⟨j, hj⟩
          apply h2; refine ⟨j, S.rL.injective ?_⟩; rw [hj, S.rL_e1L]
        dsimp only [r'Fun]; rw [dif_neg hn1, dif_neg hn2, S.rL_inv_apply]
  · exact S.r'Fun_f0_false j
  · rw [show S.r'InvFun (Sum.inr (j, true)) = Sum.inl (S.f1L (j + 1), true) from rfl,
      S.r'Fun_f1_true, add_sub_cancel_right]

private noncomputable def r' : Equiv.Perm S.D' :=
  { toFun := S.r'Fun
    invFun := S.r'InvFun
    left_inv := S.r'InvFun_r'Fun
    right_inv := S.r'Fun_r'InvFun }

private lemma r'_apply (x : S.D') : S.r' x = S.r'Fun x := rfl

private noncomputable def p' : Equiv.Perm S.D' := S.r' * S.σ'

private lemma dartToG'_fst_e0L (b : Bool) (j : ZMod S.kNum) :
    (S.dartToG' (Sum.inl (S.e0L j, b))).fst = Sum.inr (if b then j - 1 else j) :=
  S.embV_wL b j

private lemma dartToG'_fst_e1L (b : Bool) (j : ZMod S.kNum) :
    (S.dartToG' (Sum.inl (S.e1L j, b))).fst = Sum.inr (if b then j - 1 else j) := by
  change S.embV b (S.e1L j).1.1.fst (S.DLeft_fst_mem _) = _
  have hf1 := S.e1L_fst j
  unfold embV
  have ht : S.isTip (S.e1L j).1.1.fst := (S.isTip_iff_exists_wL _).mpr ⟨j, hf1.symm⟩
  rw [dif_pos ht]
  have hch := S.wL_injective ((Classical.choose_spec ((S.isTip_iff_exists_wL _).mp ht)).trans hf1)
  rw [hch]

private lemma dartToG'_fst_f0L (b : Bool) (j : ZMod S.kNum) :
    (S.dartToG' (Sum.inl (S.f0L j, b))).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, b) := by
  change S.embV b (S.f0L j).1.1.fst (S.DLeft_fst_mem _) = _
  have hf0 := S.f0L_fst j
  unfold embV; rw [dif_neg (by rw [hf0]; exact (S.inIL_uL j).1)]
  congr 1; exact Prod.ext (Subtype.ext hf0) rfl

private lemma dartToG'_fst_f1L (b : Bool) (j : ZMod S.kNum) :
    (S.dartToG' (Sum.inl (S.f1L j, b))).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, b) := by
  change S.embV b (S.f1L j).1.1.fst (S.DLeft_fst_mem _) = _
  have hf1 := S.f1L_fst j
  unfold embV; rw [dif_neg (by rw [hf1]; exact (S.inIL_uL j).1)]
  congr 1; exact Prod.ext (Subtype.ext hf1) rfl

private lemma dartToG'_fst_gL (b : Bool) (j : ZMod S.kNum) :
    (S.dartToG' (Sum.inl (S.gL j, b))).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, b) := by
  change S.embV b (S.gL j).1.1.fst (S.DLeft_fst_mem _) = _
  have hg := S.gL_fst j
  unfold embV; rw [dif_neg (by rw [hg]; exact (S.inIL_uL j).1)]
  congr 1; exact Prod.ext (Subtype.ext hg) rfl

private lemma r'_fst (x : S.D') : (S.dartToG' (S.r' x)).fst = (S.dartToG' x).fst := by
  rcases x with ⟨a, ⟨⟩⟩ | ⟨j, ⟨⟩⟩
  · by_cases h1 : ∃ j, a = S.f0L j
    · obtain ⟨j, rfl⟩ := h1
      rw [S.r'_apply, S.r'Fun_f0_false, S.dartToG'_fst_f0L]; rfl
    · by_cases h2 : ∃ j, a = S.e1L j
      · obtain ⟨j, rfl⟩ := h2
        rw [S.r'_apply, S.r'Fun_e1_false, S.dartToG'_fst_e1L, S.dartToG'_fst_e1L]
        simp
      · have hr : S.r' (Sum.inl (a, false)) = Sum.inl (S.rL a, false) := by
          rw [S.r'_apply]; dsimp only [r'Fun]; rw [dif_neg h1, dif_neg h2]
        rw [hr]
        change S.embV false (S.rL a).1.1.fst (S.DLeft_fst_mem _) =
          S.embV false a.1.1.fst (S.DLeft_fst_mem _)
        have hfeq : (S.rL a).1.1.fst = a.1.1.fst := S.rCut_fst a.1
        congr 1
  · by_cases h1 : ∃ j, a = S.f1L j
    · obtain ⟨j, rfl⟩ := h1
      rw [S.r'_apply, S.r'Fun_f1_true, S.dartToG'_fst_f1L]
      dsimp only [dartToG']
      congr 1; exact Prod.ext (Subtype.ext (congrArg S.uL (sub_add_cancel j 1))) rfl
    · by_cases h2 : ∃ j, a = S.e0L j
      · obtain ⟨j, rfl⟩ := h2
        rw [S.r'_apply, S.r'Fun_e0_true, S.dartToG'_fst_e0L, S.dartToG'_fst_e0L]
        simp
      · have hr : S.r' (Sum.inl (a, true)) = Sum.inl (S.rL⁻¹ a, true) := by
          rw [S.r'_apply]; dsimp only [r'Fun]; rw [dif_neg h1, dif_neg h2]
        rw [hr]
        change S.embV true (S.rL⁻¹ a).1.1.fst (S.DLeft_fst_mem _) =
          S.embV true a.1.1.fst (S.DLeft_fst_mem _)
        have hfeq : (S.rL⁻¹ a).1.1.fst = a.1.1.fst := by
          have := S.rCut_fst (S.rL⁻¹ a).1
          have hinv : S.rCut (S.rL⁻¹ a).1 = a.1 := congrArg Subtype.val (S.rL.apply_symm_apply a)
          rw [hinv] at this; exact this.symm
        congr 1
  · change (S.dartToG' (Sum.inl (S.f1L j, false))).fst = _
    rw [S.dartToG'_fst_f1L]; rfl
  · change (S.dartToG' (Sum.inl (S.f0L (j + 1), true))).fst = _
    rw [S.dartToG'_fst_f0L]; rfl

private lemma r'_sameCycle_iff (x y : S.D') :
    S.r'.SameCycle x y ↔ (S.dartToG' x).fst = (S.dartToG' y).fst := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, S.r'_fst, ih]
  · intro hfst
    have h4_tip : ∀ j : ZMod S.kNum, ∀ z : S.D', (S.dartToG' z).fst = Sum.inr j →
        S.r'.SameCycle (Sum.inl (S.e0L j, false)) z := by
      intro j z hz
      have h01 : S.r' (Sum.inl (S.e0L j, false)) = Sum.inl (S.e1L j, false) := by
        rw [S.r'_apply]; dsimp only [r'Fun]
        rw [dif_neg (by rintro ⟨i, hi⟩; exact S.e0L_ne_f0L j i hi),
          dif_neg (by rintro ⟨i, hi⟩; exact S.e0L_ne_e1L j i hi), S.rL_e0L]
      have h12 : S.r' (Sum.inl (S.e1L j, false)) = Sum.inl (S.e1L (j + 1), true) :=
        S.r'Fun_e1_false j
      have h23 : S.r' (Sum.inl (S.e1L (j + 1), true)) = Sum.inl (S.e0L (j + 1), true) := by
        rw [S.r'_apply]; dsimp only [r'Fun]
        rw [dif_neg (by rintro ⟨i, hi⟩; exact S.e1L_ne_f1L (j + 1) i hi),
          dif_neg (by rintro ⟨i, hi⟩; exact S.e0L_ne_e1L i (j + 1) hi.symm)]
        congr 1; exact Prod.ext (by apply S.rL.injective; rw [S.rL_apply_inv, S.rL_e0L]) rfl
      have hs01 : S.r'.SameCycle (Sum.inl (S.e0L j, false)) (Sum.inl (S.e1L j, false)) :=
        ⟨1, by simpa using h01⟩
      have hs12 : S.r'.SameCycle (Sum.inl (S.e1L j, false)) (Sum.inl (S.e1L (j + 1), true)) :=
        ⟨1, by simpa using h12⟩
      have hs23 : S.r'.SameCycle (Sum.inl (S.e1L (j + 1), true)) (Sum.inl (S.e0L (j + 1), true)) :=
        ⟨1, by simpa using h23⟩
      rcases z with ⟨a, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
      · have ht : S.isTip a.1.1.fst := by
          by_contra hnt
          have hf : (S.dartToG' (Sum.inl (a, false))).fst = Sum.inl (⟨a.1.1.fst, S.inIL_of_DLeft hnt⟩, false) := by
            change S.embV false a.1.1.fst (S.DLeft_fst_mem a) = _; unfold embV; rw [dif_neg hnt]
          rw [hf] at hz; cases hz
        obtain ⟨i, hi⟩ := (S.isTip_iff_exists_wL _).mp ht
        have hij : i = j := by
          have hw := S.embV_wL false i
          change S.embV false a.1.1.fst (S.DLeft_fst_mem a) = Sum.inr j at hz
          have heq : S.embV false (S.wL i) (Or.inr ((S.isTip_iff_exists_wL _).mpr ⟨i, rfl⟩)) =
              S.embV false a.1.1.fst (S.DLeft_fst_mem a) := by
            congr 1
          rw [← heq, hw] at hz
          exact Sum.inr.inj hz
        subst hij
        rcases S.DLeft_at_wL a i hi.symm with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact hs01
      · have ht : S.isTip a.1.1.fst := by
          by_contra hnt
          have hf : (S.dartToG' (Sum.inl (a, true))).fst = Sum.inl (⟨a.1.1.fst, S.inIL_of_DLeft hnt⟩, true) := by
            change S.embV true a.1.1.fst (S.DLeft_fst_mem a) = _; unfold embV; rw [dif_neg hnt]
          rw [hf] at hz; cases hz
        obtain ⟨i, hi⟩ := (S.isTip_iff_exists_wL _).mp ht
        have hij : i = j + 1 := by
          have hw := S.embV_wL true i
          change S.embV true a.1.1.fst (S.DLeft_fst_mem a) = Sum.inr j at hz
          have heq : S.embV true (S.wL i) (Or.inr ((S.isTip_iff_exists_wL _).mpr ⟨i, rfl⟩)) =
              S.embV true a.1.1.fst (S.DLeft_fst_mem a) := by congr 1
          rw [← heq, hw] at hz
          have hsub : i - 1 = j := Sum.inr.inj hz
          rw [← hsub, sub_add_cancel]
        subst hij
        rcases S.DLeft_at_wL a (j + 1) hi.symm with rfl | rfl
        · exact hs01.trans (hs12.trans hs23)
        · exact hs01.trans hs12
      · cases hz
      · cases hz
    have h4_uL0 : ∀ j : ZMod S.kNum, ∀ z : S.D',
        (S.dartToG' z).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, false) →
        S.r'.SameCycle (Sum.inr (j, false)) z := by
      intro j z hz
      have h01 : S.r' (Sum.inr (j, false)) = Sum.inl (S.f1L j, false) := rfl
      have h12 : S.r' (Sum.inl (S.f1L j, false)) = Sum.inl (S.gL j, false) := by
        rw [S.r'_apply]; dsimp only [r'Fun]
        rw [dif_neg (by rintro ⟨i, hi⟩; exact S.f0L_ne_f1L i j hi.symm),
          dif_neg (by rintro ⟨i, hi⟩; exact S.e1L_ne_f1L i j hi.symm), S.rL_f1L]
      have h23 : S.r' (Sum.inl (S.gL j, false)) = Sum.inl (S.f0L j, false) := by
        rw [S.r'_apply]; dsimp only [r'Fun]
        rw [dif_neg (by rintro ⟨i, hi⟩; exact S.f0L_ne_gL i j hi.symm),
          dif_neg (by rintro ⟨i, hi⟩; exact S.e1L_ne_gL i j hi.symm), S.rL_gL]
      have hs01 : S.r'.SameCycle (Sum.inr (j, false)) (Sum.inl (S.f1L j, false)) := ⟨1, by simpa using h01⟩
      have hs12 : S.r'.SameCycle (Sum.inl (S.f1L j, false)) (Sum.inl (S.gL j, false)) := ⟨1, by simpa using h12⟩
      have hs23 : S.r'.SameCycle (Sum.inl (S.gL j, false)) (Sum.inl (S.f0L j, false)) := ⟨1, by simpa using h23⟩
      rcases z with ⟨a, b⟩ | ⟨i, b⟩
      · obtain ⟨hf, hb⟩ := S.dartToG'_fst_inl_eq_inl hz
        subst hb
        rcases S.DLeft_at_uL a j hf with rfl | rfl | rfl
        · exact hs01
        · exact hs01.trans hs12
        · exact hs01.trans (hs12.trans hs23)
      · cases b
        · have hij : i = j := S.uL_injective (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hz)))
          subst hij; exact Equiv.Perm.SameCycle.refl _ _
        · cases (congrArg Prod.snd (Sum.inl.inj hz))
    have h4_uL1 : ∀ t : ZMod S.kNum, ∀ z : S.D',
        (S.dartToG' z).fst = Sum.inl (⟨S.uL t, S.inIL_uL t⟩, true) →
        S.r'.SameCycle (Sum.inr (t - 1, true)) z := by
      intro t z hz
      have h01 : S.r' (Sum.inr (t - 1, true)) = Sum.inl (S.f0L t, true) := by
        change Sum.inl (S.f0L (t - 1 + 1), true) = _; rw [sub_add_cancel]
      have h12 : S.r' (Sum.inl (S.f0L t, true)) = Sum.inl (S.gL t, true) := by
        rw [S.r'_apply]; dsimp only [r'Fun]
        rw [dif_neg (by rintro ⟨i, hi⟩; exact S.f0L_ne_f1L t i hi),
          dif_neg (by rintro ⟨i, hi⟩; exact S.e0L_ne_f0L i t hi.symm)]
        congr 1; exact Prod.ext (by apply S.rL.injective; rw [S.rL_apply_inv, S.rL_gL]) rfl
      have h23 : S.r' (Sum.inl (S.gL t, true)) = Sum.inl (S.f1L t, true) := by
        rw [S.r'_apply]; dsimp only [r'Fun]
        rw [dif_neg (by rintro ⟨i, hi⟩; exact S.f1L_ne_gL i t hi.symm),
          dif_neg (by rintro ⟨i, hi⟩; exact S.e0L_ne_gL i t hi.symm)]
        congr 1; exact Prod.ext (by apply S.rL.injective; rw [S.rL_apply_inv, S.rL_f1L]) rfl
      have hs01 : S.r'.SameCycle (Sum.inr (t - 1, true)) (Sum.inl (S.f0L t, true)) := ⟨1, by simpa using h01⟩
      have hs12 : S.r'.SameCycle (Sum.inl (S.f0L t, true)) (Sum.inl (S.gL t, true)) := ⟨1, by simpa using h12⟩
      have hs23 : S.r'.SameCycle (Sum.inl (S.gL t, true)) (Sum.inl (S.f1L t, true)) := ⟨1, by simpa using h23⟩
      rcases z with ⟨a, b⟩ | ⟨i, b⟩
      · obtain ⟨hf, hb⟩ := S.dartToG'_fst_inl_eq_inl hz
        subst hb
        rcases S.DLeft_at_uL a t hf with rfl | rfl | rfl
        · exact hs01.trans (hs12.trans hs23)
        · exact hs01.trans hs12
        · exact hs01
      · cases b
        · cases (congrArg Prod.snd (Sum.inl.inj hz))
        · have hij : i + 1 = t := S.uL_injective (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hz)))
          have hi : i = t - 1 := by rw [← hij, add_sub_cancel_right]
          subst hi; exact Equiv.Perm.SameCycle.refl _ _
    cases hv : (S.dartToG' x).fst with
    | inr j => exact (h4_tip j x hv).symm.trans (h4_tip j y (hfst.symm.trans hv))
    | inl p =>
      rcases p with ⟨v, b⟩
      by_cases hu : ∃ j, v.1 = S.uL j
      · obtain ⟨j, hj⟩ := hu
        have hv_eq : v = ⟨S.uL j, S.inIL_uL j⟩ := Subtype.ext hj
        subst hv_eq
        cases b
        · exact (h4_uL0 j x hv).symm.trans (h4_uL0 j y (hfst.symm.trans hv))
        · exact (h4_uL1 j x hv).symm.trans (h4_uL1 j y (hfst.symm.trans hv))
      · rcases x with ⟨a1, b1⟩ | ⟨j1, b1⟩
        · rcases y with ⟨a2, b2⟩ | ⟨j2, b2⟩
          · obtain ⟨ha1_v, hb1⟩ := S.dartToG'_fst_inl_eq_inl hv
            obtain ⟨ha2_v, hb2⟩ := S.dartToG'_fst_inl_eq_inl (hfst.symm.trans hv)
            subst hb1; subst hb2
            have hnt1 : ¬ S.isTip a1.1.1.fst := by rw [ha1_v]; exact v.2.1
            have hsc_cut : S.rCut.SameCycle a1.1 a2.1 :=
              S.rCut_sameCycle_of_not_isTip hnt1 (ha1_v.trans ha2_v.symm)
            have hsc_L : S.rL.SameCycle a1 a2 := by
              obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc_cut
              have hpow : ∀ m : ℕ, ((S.rL ^ m) a1).1 = (S.rCut ^ m) a1.1 := by
                intro m; induction m with
                | zero => rfl
                | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg S.rCut ih
              exact sameCycle_iff_exists_nat_pow.mpr ⟨n, Subtype.ext ((hpow n).trans hn)⟩
            have hstep : ∀ a : S.DLeft, a.1.1.fst = v.1 →
                S.r' (Sum.inl (a, b2)) = Sum.inl (if b2 then S.rL⁻¹ a else S.rL a, b2) := by
              intro a ha
              cases b2
              · rw [S.r'_apply]; dsimp only [r'Fun]
                rw [dif_neg (by rintro ⟨j, rfl⟩; exact hu ⟨j, ha.symm.trans (S.f0L_fst j)⟩),
                  dif_neg (by rintro ⟨j, rfl⟩; exact v.2.1 (ha ▸ (S.isTip_iff_exists_wL _).mpr ⟨j, (S.e1L_fst j).symm⟩))]
                rfl
              · rw [S.r'_apply]; dsimp only [r'Fun]
                rw [dif_neg (by rintro ⟨j, rfl⟩; exact hu ⟨j, ha.symm.trans (S.f1L_fst j)⟩),
                  dif_neg (by rintro ⟨j, rfl⟩; exact v.2.1 (ha ▸ (S.isTip_iff_exists_wL _).mpr ⟨j, rfl⟩))]
                rfl
            cases b2
            · obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc_L
              have hpow : ∀ m : ℕ, (S.r' ^ m) (Sum.inl (a1, false)) = Sum.inl ((S.rL ^ m) a1, false) := by
                intro m; induction m with
                | zero => rfl
                | succ m ih =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
                  have hf_m : ((S.rL ^ m) a1).1.1.fst = v.1 := by
                    have h1 : S.rCut.SameCycle a1.1 ((S.rL ^ m) a1).1 := by
                      have hp : ∀ k : ℕ, ((S.rL ^ k) a1).1 = (S.rCut ^ k) a1.1 := by
                        intro k; induction k with
                        | zero => rfl
                        | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg S.rCut ihk
                      exact sameCycle_iff_exists_nat_pow.mpr ⟨m, (hp m).symm⟩
                    exact (S.rCut_sameCycle_fst h1).symm.trans ha1_v
                  exact hstep _ hf_m
              exact sameCycle_iff_exists_nat_pow.mpr ⟨n, by rw [hpow n, hn]⟩
            · have hsc_inv : S.rL⁻¹.SameCycle a1 a2 := by
                obtain ⟨z, rfl⟩ := hsc_L; exact ⟨-z, by simp⟩
              obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc_inv
              have hpow : ∀ m : ℕ, (S.r' ^ m) (Sum.inl (a1, true)) = Sum.inl ((S.rL⁻¹ ^ m) a1, true) := by
                intro m; induction m with
                | zero => rfl
                | succ m ih =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
                  have hf_m : ((S.rL⁻¹ ^ m) a1).1.1.fst = v.1 := by
                    have h1 : S.rL.SameCycle a1 ((S.rL⁻¹ ^ m) a1) :=
                      ⟨-(m : ℤ), by rw [zpow_neg, zpow_natCast, ← inv_pow]⟩
                    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp h1
                    have hp : ∀ q : ℕ, ((S.rL ^ q) a1).1 = (S.rCut ^ q) a1.1 := by
                      intro q; induction q with
                      | zero => rfl
                      | succ q ihq => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg S.rCut ihq
                    have hsc' : S.rCut.SameCycle a1.1 ((S.rL⁻¹ ^ m) a1).1 :=
                      sameCycle_iff_exists_nat_pow.mpr ⟨k, (hp k).symm.trans (congrArg Subtype.val hk)⟩
                    exact (S.rCut_sameCycle_fst hsc').symm.trans ha1_v
                  exact hstep _ hf_m
              exact sameCycle_iff_exists_nat_pow.mpr ⟨n, by rw [hpow n, hn]⟩
          · exfalso; have hv2 := hfst.symm.trans hv
            cases b2
            · exact hu ⟨j2, (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hv2))).symm⟩
            · exact hu ⟨j2 + 1, (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hv2))).symm⟩
        · exfalso
          cases b1
          · exact hu ⟨j1, (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hv))).symm⟩
          · exact hu ⟨j1 + 1, (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hv))).symm⟩

private def inΩ (a : S.DLeft) : Prop :=
  ∃ j : ZMod S.kNum, a = S.e0L j ∨ a = S.f1L j

private lemma pL_e0L (j : ZMod S.kNum) : S.pL (S.e0L j) = S.f1L j :=
  S.rL_f0L j

private lemma pL_f1L (j : ZMod S.kNum) : S.pL (S.f1L j) = S.e0L (j - 1) := by
  change S.rL (S.σL (S.σL (S.e1L (j - 1)))) = S.e0L (j - 1)
  have hinv : S.σL (S.σL (S.e1L (j - 1))) = S.e1L (j - 1) := Subtype.ext (S.σCut_invol _)
  rw [hinv, S.rL_e1L]

private lemma inΩ_iff_sameCycle (a : S.DLeft) : S.inΩ a ↔ S.pL.SameCycle (S.e0L 0) a := by
  have hstep : ∀ n : ℕ, (S.pL ^ (2 * n)) (S.e0L 0) = S.e0L (-(n : ZMod S.kNum)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ih, S.pL_e0L, S.pL_f1L]
      congr 1; push_cast; ring
  constructor
  · rintro ⟨j, rfl | rfl⟩
    · refine sameCycle_iff_exists_nat_pow.mpr ⟨2 * (-j).val, ?_⟩
      rw [hstep (-j).val, ZMod.natCast_zmod_val, neg_neg]
    · refine sameCycle_iff_exists_nat_pow.mpr ⟨2 * (-j).val + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hstep (-j).val, ZMod.natCast_zmod_val, neg_neg, S.pL_e0L]
  · intro h
    obtain ⟨m, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
    clear h
    by_cases h0 : m % 2 = 0
    · have hm : m = 2 * (m / 2) := by omega
      rw [hm, hstep (m / 2)]
      exact ⟨-((m / 2 : ℕ) : ZMod S.kNum), Or.inl rfl⟩
    · have hm : m = 2 * (m / 2) + 1 := by omega
      rw [hm, pow_succ', Equiv.Perm.mul_apply, hstep (m / 2), S.pL_e0L]
      exact ⟨-((m / 2 : ℕ) : ZMod S.kNum), Or.inr rfl⟩

private lemma inΩ_iff_isBnd (a : S.DLeft) : S.inΩ a ↔ S.isBnd a.1.1 := by
  constructor
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨(S.dL j).1, (S.dL j).2, Or.inl rfl⟩
    · exact ⟨(S.dL j).1, (S.dL j).2, Or.inr (S.f1L_val j)⟩
  · rintro ⟨c, hc, h | h⟩
    · rcases S.C_orbit_dichotomy ⟨c, hc⟩ with h1 | h2
      · obtain ⟨j, hj⟩ := S.exists_dL_of_sameCycle h1
        exact ⟨j, Or.inl (Subtype.ext (Subtype.ext (by rw [h, S.e0L_val, hj])))⟩
      · exfalso
        have hR : S.inRight a.1 := by
          have ha_eq : a.1 = ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ := Subtype.ext h
          rw [ha_eq]
          exact eqvGen_mapRel_of_faceSameCycle ((S.pCut_sameCycle_pp_iff _ _).mpr h2)
        exact (S.inLeft_iff_not_inRight a.1).mp a.2 hR
    · rcases S.C_orbit_dichotomy ⟨c, hc⟩ with h1 | h2
      · obtain ⟨j, hj⟩ := S.exists_dL_of_sameCycle h1
        exact ⟨j, Or.inr (Subtype.ext (Subtype.ext (by rw [h, S.f1L_val, hj])))⟩
      · exfalso
        have hR : S.inRight a.1 := by
          have ha_eq : a.1 = ⟨S.r c, S.not_C_r_of_C hc⟩ := Subtype.ext h
          rw [ha_eq]
          have h0 : S.pCut.SameCycle S.eR ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ :=
            (S.pCut_sameCycle_pp_iff _ _).mpr h2
          have h1 : S.pCut.SameCycle ⟨S.p (S.p c), S.not_C_pp_of_C hc⟩ ⟨S.r c, S.not_C_r_of_C hc⟩ :=
            ⟨1, by simpa using Subtype.ext (S.pCut_pp hc)⟩
          exact eqvGen_mapRel_of_faceSameCycle (h0.trans h1)
        exact (S.inLeft_iff_not_inRight a.1).mp a.2 hR

private lemma orbSize_pL_eq_faceSize {a : S.DLeft} (hna : ¬ S.inΩ a) :
    orbSize S.pL a = faceSize S.r a.1.1 := by
  have hnb : ¬ S.isBnd a.1.1 := mt (S.inΩ_iff_isBnd a).mpr hna
  have hpow : ∀ n : ℕ, ((S.pL ^ n) a).1.1 = (S.p ^ n) a.1.1 ∧ ¬ S.isBnd ((S.pL ^ n) a).1.1 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hnb⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      have hnb' : ¬ S.isBnd (S.pCut ((S.pL ^ n) a).1).1 := by
        rw [S.pCut_isBnd_iff]; exact ih.2
      exact ⟨by change (S.pCut ((S.pL ^ n) a).1).1 = _; rw [S.pCut_eq_p_of_not_isBnd ih.2, ih.1], hnb'⟩
  rw [S.faceSize_eq_orbSize]
  obtain ⟨hper, hinj⟩ := pow_orbSize_eq_self S.p a.1.1
  exact orbSize_eq_of_period (orbSize_pos S.p a.1.1)
    (Subtype.ext (Subtype.ext ((hpow _).1.trans hper)))
    (fun k h1 h2 hk => by
      have hv := (hpow k).1.symm.trans (congrArg (fun d : S.DLeft => d.1.1) hk)
      have := hinj k 0 h2 (orbSize_pos S.p a.1.1) hv
      omega)

private noncomputable def qL : Equiv.Perm S.DLeft := S.rL⁻¹ * S.σL

private lemma qL_conj (a : S.DLeft) : S.qL (S.σL a) = S.σL (S.pL⁻¹ a) := by
  change S.rL⁻¹ (S.σL (S.σL a)) = S.σL (S.pL⁻¹ a)
  have hσ2 : ∀ x : S.DLeft, S.σL (S.σL x) = x := fun x => Subtype.ext (S.σCut_invol x.1)
  rw [hσ2]
  apply S.σL.injective
  rw [hσ2]
  apply S.pL.injective
  have hp : S.pL (S.pL⁻¹ a) = a := S.pL.apply_symm_apply a
  rw [hp]
  change S.rL (S.σL (S.σL (S.rL⁻¹ a))) = a
  rw [hσ2, S.rL_apply_inv]

private lemma qL_sameCycle_iff (a b : S.DLeft) :
    S.qL.SameCycle a b ↔ S.pL.SameCycle (S.σL a) (S.σL b) := by
  have hσ2 : ∀ x : S.DLeft, S.σL (S.σL x) = x := fun x => Subtype.ext (S.σCut_invol x.1)
  have hpow : ∀ (n : ℕ) (x : S.DLeft), S.σL ((S.qL ^ n) x) = (S.pL⁻¹ ^ n) (S.σL x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      have h1 := S.qL_conj (S.σL ((S.qL ^ n) x))
      rw [hσ2] at h1
      rw [h1, hσ2]
  have hinv : S.pL⁻¹.SameCycle (S.σL a) (S.σL b) ↔ S.pL.SameCycle (S.σL a) (S.σL b) :=
    ⟨fun ⟨z, hz⟩ => ⟨-z, by simpa using hz⟩, fun ⟨z, hz⟩ => ⟨-z, by simpa using hz⟩⟩
  rw [← hinv]
  simp only [sameCycle_iff_exists_nat_pow]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, (hpow n a).symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, S.σL.injective ((hpow n a).trans hn)⟩

private lemma orbSize_qL (a : S.DLeft) : orbSize S.qL a = orbSize S.pL (S.rL a) := by
  have h1 : orbSize S.qL a = orbSize S.pL (S.σL a) := by
    unfold orbSize
    exact Nat.card_congr
      { toFun := fun x => ⟨S.σL x.1, (S.qL_sameCycle_iff a x.1).mp x.2⟩
        invFun := fun x => ⟨S.σL x.1, (S.qL_sameCycle_iff a (S.σL x.1)).mpr (by
          have hσ2 : S.σL (S.σL x.1) = x.1 := Subtype.ext (S.σCut_invol x.1.1)
          rw [hσ2]; exact x.2)⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (S.σCut_invol x.1.1))
        right_inv := fun x => Subtype.ext (Subtype.ext (S.σCut_invol x.1.1)) }
  have h2 : S.pL (S.σL a) = S.rL a := by
    change S.rL (S.σL (S.σL a)) = S.rL a
    have hσ2 : S.σL (S.σL a) = a := Subtype.ext (S.σCut_invol a.1)
    rw [hσ2]
  rw [h1, ← h2]
  exact orbSize_eq_of_sameCycle ⟨1, by simp⟩

private lemma p'_tri0 (j : ZMod S.kNum) :
    S.p' (Sum.inr (j, false)) = Sum.inl (S.f0L (j + 1), true) ∧
    S.p' (Sum.inl (S.f0L (j + 1), true)) = Sum.inl (S.e0L j, false) ∧
    S.p' (Sum.inl (S.e0L j, false)) = Sum.inr (j, false) := by
  refine ⟨rfl, ?_, ?_⟩
  · change S.r'Fun (Sum.inl (S.σL (S.f0L (j + 1)), true)) = _
    have hσ : S.σL (S.f0L (j + 1)) = S.e0L (j + 1) := Subtype.ext (S.σCut_invol _)
    rw [hσ, S.r'Fun_e0_true, add_sub_cancel_right]
  · change S.r'Fun (Sum.inl (S.σL (S.e0L j), false)) = _
    exact S.r'Fun_f0_false j

private lemma p'_tri1 (j : ZMod S.kNum) :
    S.p' (Sum.inr (j, true)) = Sum.inl (S.f1L j, false) ∧
    S.p' (Sum.inl (S.f1L j, false)) = Sum.inl (S.e1L j, true) ∧
    S.p' (Sum.inl (S.e1L j, true)) = Sum.inr (j, true) := by
  refine ⟨rfl, ?_, ?_⟩
  · change S.r'Fun (Sum.inl (S.σL (S.f1L j), false)) = _
    have hσ : S.σL (S.f1L j) = S.e1L (j - 1) := Subtype.ext (S.σCut_invol _)
    rw [hσ, S.r'Fun_e1_false, sub_add_cancel]
  · change S.r'Fun (Sum.inl (S.σL (S.e1L j), true)) = _
    have hσ : S.σL (S.e1L j) = S.f1L (j + 1) := by
      unfold f1L; rw [add_sub_cancel_right]
    rw [hσ, S.r'Fun_f1_true, add_sub_cancel_right]

private lemma p'_inl_false_of_not_inΩ {a : S.DLeft} (hna : ¬ S.inΩ a) :
    S.p' (Sum.inl (a, false)) = Sum.inl (S.pL a, false) := by
  change S.r'Fun (Sum.inl (S.σL a, false)) = Sum.inl (S.rL (S.σL a), false)
  dsimp only [r'Fun]
  have h1 : ¬ ∃ j, S.σL a = S.f0L j := by
    rintro ⟨j, hj⟩
    apply hna; refine ⟨j, Or.inl ?_⟩
    have := congrArg S.σL hj
    simpa [σL, f0L, S.σCut_invol] using this
  have h2 : ¬ ∃ j, S.σL a = S.e1L j := by
    rintro ⟨j, hj⟩
    apply hna; refine ⟨j + 1, Or.inr ?_⟩
    have := congrArg S.σL hj
    have ha : a = S.σL (S.e1L j) := by simpa [σL, S.σCut_invol] using this
    simpa [f1L, add_sub_cancel_right] using ha
  rw [dif_neg h1, dif_neg h2]

private lemma p'_inl_true_of_not_inΩ {a : S.DLeft} (hna : ¬ S.inΩ (S.σL a)) :
    S.p' (Sum.inl (a, true)) = Sum.inl (S.qL a, true) := by
  change S.r'Fun (Sum.inl (S.σL a, true)) = Sum.inl (S.rL⁻¹ (S.σL a), true)
  dsimp only [r'Fun]
  have h1 : ¬ ∃ j, S.σL a = S.f1L j := by rintro ⟨j, hj⟩; exact hna ⟨j, Or.inr hj⟩
  have h2 : ¬ ∃ j, S.σL a = S.e0L j := by rintro ⟨j, hj⟩; exact hna ⟨j, Or.inl hj⟩
  rw [dif_neg h1, dif_neg h2]

private lemma orbSize_p'_tri0 (j : ZMod S.kNum) :
    orbSize S.p' (Sum.inr (j, false)) = 3 ∧
    orbSize S.p' (Sum.inl (S.f0L (j + 1), true)) = 3 ∧
    orbSize S.p' (Sum.inl (S.e0L j, false)) = 3 := by
  obtain ⟨h0, h1, h2⟩ := S.p'_tri0 j
  have ho : orbSize S.p' (Sum.inr (j, false)) = 3 := by
    refine orbSize_eq_of_period (by omega) ?_ ?_
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]; rw [h0, h1, h2]
    · intro k hk1 hk2
      interval_cases k
      · simp [h0]
      · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]; rw [h0, h1]; simp
  refine ⟨ho, ?_, ?_⟩
  · rw [← ho]; exact (orbSize_eq_of_sameCycle ⟨1, by simpa using h0⟩).symm
  · rw [← ho]; exact (orbSize_eq_of_sameCycle ⟨2, by simp [pow_succ, Equiv.Perm.mul_apply, h0, h1]⟩).symm

private lemma orbSize_p'_tri1 (j : ZMod S.kNum) :
    orbSize S.p' (Sum.inr (j, true)) = 3 ∧
    orbSize S.p' (Sum.inl (S.f1L j, false)) = 3 ∧
    orbSize S.p' (Sum.inl (S.e1L j, true)) = 3 := by
  obtain ⟨h0, h1, h2⟩ := S.p'_tri1 j
  have ho : orbSize S.p' (Sum.inr (j, true)) = 3 := by
    refine orbSize_eq_of_period (by omega) ?_ ?_
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]; rw [h0, h1, h2]
    · intro k hk1 hk2
      interval_cases k
      · simp [h0]
      · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]; rw [h0, h1]; simp
  refine ⟨ho, ?_, ?_⟩
  · rw [← ho]; exact (orbSize_eq_of_sameCycle ⟨1, by simpa using h0⟩).symm
  · rw [← ho]; exact (orbSize_eq_of_sameCycle ⟨2, by simp [pow_succ, Equiv.Perm.mul_apply, h0, h1]⟩).symm

private lemma orbSize_p'_inl_false {a : S.DLeft} (hna : ¬ S.inΩ a) :
    orbSize S.p' (Sum.inl (a, false)) = faceSize S.r a.1.1 := by
  have hpow : ∀ n : ℕ, (S.p' ^ n) (Sum.inl (a, false)) = Sum.inl ((S.pL ^ n) a, false) ∧
      ¬ S.inΩ ((S.pL ^ n) a) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hna⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih.1, pow_succ', Equiv.Perm.mul_apply]
      have hna' : ¬ S.inΩ (S.pL ((S.pL ^ n) a)) := by
        rw [S.inΩ_iff_sameCycle]
        intro h; exact ih.2 ((S.inΩ_iff_sameCycle _).mpr (h.trans ⟨-1, by simp⟩))
      exact ⟨S.p'_inl_false_of_not_inΩ ih.2, hna'⟩
  rw [← S.orbSize_pL_eq_faceSize hna]
  obtain ⟨hper, hinj⟩ := pow_orbSize_eq_self S.pL a
  exact orbSize_eq_of_period (orbSize_pos S.pL a)
    (by rw [(hpow _).1, hper])
    (fun k h1 h2 hk => by
      rw [(hpow k).1] at hk
      have := hinj k 0 h2 (orbSize_pos S.pL a) (congrArg Prod.fst (Sum.inl.inj hk))
      omega)

private lemma orbSize_p'_inl_true {a : S.DLeft} (hna : ¬ S.inΩ (S.σL a)) :
    orbSize S.p' (Sum.inl (a, true)) = faceSize S.r (S.rL a).1.1 := by
  have hpow : ∀ n : ℕ, (S.p' ^ n) (Sum.inl (a, true)) = Sum.inl ((S.qL ^ n) a, true) ∧
      ¬ S.inΩ (S.σL ((S.qL ^ n) a)) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hna⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih.1, pow_succ', Equiv.Perm.mul_apply]
      have hna' : ¬ S.inΩ (S.σL (S.qL ((S.qL ^ n) a))) := by
        rw [S.inΩ_iff_sameCycle]
        intro h
        have hsc : S.qL.SameCycle ((S.qL ^ n) a) (S.qL ((S.qL ^ n) a)) := ⟨1, by simp⟩
        have hsc' := (S.qL_sameCycle_iff _ _).mp hsc
        exact ih.2 ((S.inΩ_iff_sameCycle _).mpr (h.trans hsc'.symm))
      exact ⟨S.p'_inl_true_of_not_inΩ ih.2, hna'⟩
  have hnr : ¬ S.inΩ (S.rL a) := by
    rw [S.inΩ_iff_sameCycle]
    intro h
    have hpr : S.pL (S.σL a) = S.rL a := by
      change S.rL (S.σL (S.σL a)) = S.rL a
      have hσ2 : S.σL (S.σL a) = a := Subtype.ext (S.σCut_invol a.1)
      rw [hσ2]
    exact hna ((S.inΩ_iff_sameCycle _).mpr (h.trans (hpr ▸ ⟨-1, by simp⟩)))
  rw [← S.orbSize_pL_eq_faceSize hnr, ← S.orbSize_qL a]
  obtain ⟨hper, hinj⟩ := pow_orbSize_eq_self S.qL a
  exact orbSize_eq_of_period (orbSize_pos S.qL a)
    (by rw [(hpow _).1, hper])
    (fun k h1 h2 hk => by
      rw [(hpow k).1] at hk
      have := hinj k 0 h2 (orbSize_pos S.qL a) (congrArg Prod.fst (Sum.inl.inj hk))
      omega)

private lemma orbSize_p'_ge_three (x : S.D') : 3 ≤ orbSize S.p' x := by
  rcases x with ⟨a, ⟨⟩⟩ | ⟨j, ⟨⟩⟩
  · by_cases h : S.inΩ a
    · obtain ⟨j, rfl | rfl⟩ := h
      · rw [(S.orbSize_p'_tri0 j).2.2]
      · rw [(S.orbSize_p'_tri1 j).2.1]
    · rw [S.orbSize_p'_inl_false h]; exact S.hf3 a.1.1
  · by_cases h : S.inΩ (S.σL a)
    · obtain ⟨j, h1 | h1⟩ := h
      · have ha : a = S.f0L j := by
          have := congrArg S.σL h1; simpa [σL, f0L, S.σCut_invol] using this
        subst ha
        have h3 := (S.orbSize_p'_tri0 (j - 1)).2.1
        rw [sub_add_cancel] at h3; omega
      · have ha : a = S.e1L (j - 1) := by
          have := congrArg S.σL h1; simpa [σL, f1L, S.σCut_invol] using this
        subst ha
        rw [(S.orbSize_p'_tri1 (j - 1)).2.2]
    · rw [S.orbSize_p'_inl_true h]; exact S.hf3 (S.rL a).1.1
  · rw [(S.orbSize_p'_tri0 j).1]
  · rw [(S.orbSize_p'_tri1 j).1]

private lemma cycleCount_p' : cycleCount S.p' + 2 = 2 * cycleCount S.pL + 2 * S.kNum := by
  let q0 : Quot S.pL.SameCycle := Quot.mk S.pL.SameCycle (S.e0L 0)
  have hp'_false_sc : ∀ {a b : S.DLeft}, ¬ S.inΩ a →
      (S.p'.SameCycle (Sum.inl (a, false)) (Sum.inl (b, false)) ↔ S.pL.SameCycle a b) := by
    intro a b hna
    have hpow : ∀ n : ℕ, (S.p' ^ n) (Sum.inl (a, false)) = Sum.inl ((S.pL ^ n) a, false) ∧
        ¬ S.inΩ ((S.pL ^ n) a) := by
      intro n; induction n with
      | zero => exact ⟨rfl, hna⟩
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih.1, pow_succ', Equiv.Perm.mul_apply]
        have hna' : ¬ S.inΩ (S.pL ((S.pL ^ n) a)) := by
          rw [S.inΩ_iff_sameCycle]; intro h; exact ih.2 ((S.inΩ_iff_sameCycle _).mpr (h.trans ⟨-1, by simp⟩))
        exact ⟨S.p'_inl_false_of_not_inΩ ih.2, hna'⟩
    simp only [sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, congrArg Prod.fst (Sum.inl.inj ((hpow n).1.symm.trans hn))⟩,
      fun ⟨n, hn⟩ => ⟨n, by rw [(hpow n).1, hn]⟩⟩
  have hp'_true_sc : ∀ {a b : S.DLeft}, ¬ S.inΩ (S.σL a) →
      (S.p'.SameCycle (Sum.inl (a, true)) (Sum.inl (b, true)) ↔ S.pL.SameCycle (S.σL a) (S.σL b)) := by
    intro a b hna
    rw [← S.qL_sameCycle_iff a b]
    have hpow : ∀ n : ℕ, (S.p' ^ n) (Sum.inl (a, true)) = Sum.inl ((S.qL ^ n) a, true) ∧
        ¬ S.inΩ (S.σL ((S.qL ^ n) a)) := by
      intro n; induction n with
      | zero => exact ⟨rfl, hna⟩
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih.1, pow_succ', Equiv.Perm.mul_apply]
        have hna' : ¬ S.inΩ (S.σL (S.qL ((S.qL ^ n) a))) := by
          rw [S.inΩ_iff_sameCycle]; intro h
          have hsc' := (S.qL_sameCycle_iff ((S.qL ^ n) a) (S.qL ((S.qL ^ n) a))).mp ⟨1, by simp⟩
          exact ih.2 ((S.inΩ_iff_sameCycle _).mpr (h.trans hsc'.symm))
        exact ⟨S.p'_inl_true_of_not_inΩ ih.2, hna'⟩
    simp only [sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, congrArg Prod.fst (Sum.inl.inj ((hpow n).1.symm.trans hn))⟩,
      fun ⟨n, hn⟩ => ⟨n, by rw [(hpow n).1, hn]⟩⟩
  let classify : S.D' → {q : Quot S.pL.SameCycle // q ≠ q0} ⊕
      {q : Quot S.pL.SameCycle // q ≠ q0} ⊕ (ZMod S.kNum × Bool)
    | Sum.inr (j, b) => Sum.inr (Sum.inr (j, b))
    | Sum.inl (a, false) =>
      if h : S.inΩ a then
        let j := Classical.choose h
        if a = S.e0L j then Sum.inr (Sum.inr (j, false))
        else Sum.inr (Sum.inr (j, true))
      else Sum.inl ⟨Quot.mk S.pL.SameCycle a, fun heq => h ((S.inΩ_iff_sameCycle a).mpr (sameCycle_of_quot_eq heq.symm))⟩
    | Sum.inl (a, true) =>
      if h : S.inΩ (S.σL a) then
        let j := Classical.choose h
        if S.σL a = S.e0L j then Sum.inr (Sum.inr (j - 1, false))
        else Sum.inr (Sum.inr (j - 1, true))
      else Sum.inr (Sum.inl ⟨Quot.mk S.pL.SameCycle (S.σL a),
        fun heq => h ((S.inΩ_iff_sameCycle (S.σL a)).mpr (sameCycle_of_quot_eq heq.symm))⟩)
  have hcl_step : ∀ x : S.D', classify (S.p' x) = classify x := by
    intro x
    rcases x with ⟨a, ⟨⟩⟩ | ⟨j, ⟨⟩⟩
    · by_cases h : S.inΩ a
      · obtain ⟨j, rfl | rfl⟩ := h
        · rw [(S.p'_tri0 j).2.2]
          change Sum.inr (Sum.inr (j, false)) = _
          dsimp only [classify]
          have h' : S.inΩ (S.e0L j) := ⟨j, Or.inl rfl⟩
          rw [dif_pos h']
          set i := Classical.choose h'
          rcases Classical.choose_spec h' with heq | heq
          · have hij : j = i := S.e0L_inj heq
            rw [if_pos heq, hij]
          · exact absurd heq (S.f1L_ne_e0L i j).symm
        · rw [(S.p'_tri1 j).2.1]
          dsimp only [classify]
          have h1 : S.inΩ (S.σL (S.e1L j)) := ⟨j + 1, Or.inr (by unfold f1L; rw [add_sub_cancel_right])⟩
          have h2 : S.inΩ (S.f1L j) := ⟨j, Or.inr rfl⟩
          rw [dif_pos h1, dif_pos h2]
          have hσ1 : S.σL (S.e1L j) = S.f1L (j + 1) := by unfold f1L; rw [add_sub_cancel_right]
          set i1 := Classical.choose h1
          set i2 := Classical.choose h2
          rcases Classical.choose_spec h1 with heq1 | heq1
          · exact absurd (hσ1.symm.trans heq1) (S.f1L_ne_e0L (j + 1) i1)
          · have hi1 : i1 = j + 1 := (S.f1L_inj (hσ1.symm.trans heq1)).symm
            rw [if_neg (fun he => S.f1L_ne_e0L (j + 1) i1 (hσ1.symm.trans he))]
            rcases Classical.choose_spec h2 with heq2 | heq2
            · exact absurd heq2 (S.f1L_ne_e0L j i2)
            · have hi2 : i2 = j := (S.f1L_inj heq2).symm
              rw [if_neg (fun he => S.f1L_ne_e0L j i2 he), hi1, hi2, add_sub_cancel_right]
      · rw [S.p'_inl_false_of_not_inΩ h]
        have h' : ¬ S.inΩ (S.pL a) := by
          rw [S.inΩ_iff_sameCycle]; intro hp; exact h ((S.inΩ_iff_sameCycle a).mpr (hp.trans ⟨-1, by simp⟩))
        dsimp only [classify]
        rw [dif_neg h', dif_neg h]
        congr 1; exact Subtype.ext (Quot.sound ⟨-1, by simp⟩)
    · by_cases h : S.inΩ (S.σL a)
      · obtain ⟨j, hj | hj⟩ := h
        · have ha : a = S.f0L j := by
            have := congrArg S.σL hj; simpa [σL, f0L, S.σCut_invol] using this
          subst ha
          have hp0 : S.p' (Sum.inl (S.f0L j, true)) = Sum.inl (S.e0L (j - 1), false) := by
            have := (S.p'_tri0 (j - 1)).2.1; rwa [sub_add_cancel] at this
          rw [hp0]
          dsimp only [classify]
          have h1 : S.inΩ (S.e0L (j - 1)) := ⟨j - 1, Or.inl rfl⟩
          have h2 : S.inΩ (S.σL (S.f0L j)) := ⟨j, Or.inl (Subtype.ext (S.σCut_invol _))⟩
          rw [dif_pos h1, dif_pos h2]
          set i1 := Classical.choose h1
          set i2 := Classical.choose h2
          rcases Classical.choose_spec h1 with heq1 | heq1
          · have hi1 : i1 = j - 1 := (S.e0L_inj heq1).symm
            rw [if_pos heq1]
            have hσ2 : S.σL (S.f0L j) = S.e0L j := Subtype.ext (S.σCut_invol _)
            rcases Classical.choose_spec h2 with heq2 | heq2
            · have hi2 : i2 = j := (S.e0L_inj (hσ2.symm.trans heq2)).symm
              rw [if_pos heq2, hi1, hi2]
            · exact absurd (hσ2.symm.trans heq2) (S.f1L_ne_e0L i2 j).symm
          · exact absurd heq1 (S.f1L_ne_e0L i1 (j - 1)).symm
        · have ha : a = S.e1L (j - 1) := by
            have := congrArg S.σL hj; simpa [σL, f1L, S.σCut_invol] using this
          subst ha
          rw [(S.p'_tri1 (j - 1)).2.2]
          dsimp only [classify]
          have h2 : S.inΩ (S.σL (S.e1L (j - 1))) := ⟨j, Or.inr rfl⟩
          rw [dif_pos h2]
          set i2 := Classical.choose h2
          have hσ2 : S.σL (S.e1L (j - 1)) = S.f1L j := rfl
          rcases Classical.choose_spec h2 with heq2 | heq2
          · exact absurd (hσ2.symm.trans heq2) (S.f1L_ne_e0L j i2)
          · have hi2 : i2 = j := (S.f1L_inj (hσ2.symm.trans heq2)).symm
            rw [if_neg (fun he => S.f1L_ne_e0L j i2 (hσ2.symm.trans he)), hi2]
      · rw [S.p'_inl_true_of_not_inΩ h]
        have h' : ¬ S.inΩ (S.σL (S.qL a)) := by
          rw [S.inΩ_iff_sameCycle]; intro hp
          have hsc' := (S.qL_sameCycle_iff a (S.qL a)).mp ⟨1, by simp⟩
          exact h ((S.inΩ_iff_sameCycle _).mpr (hp.trans hsc'.symm))
        dsimp only [classify]
        rw [dif_neg h', dif_neg h]
        congr 2; apply Subtype.ext; apply Quot.sound
        exact ((S.qL_sameCycle_iff a (S.qL a)).mp ⟨1, by simp⟩).symm
    · rw [(S.p'_tri0 j).1]
      dsimp only [classify]
      have h1 : S.inΩ (S.σL (S.f0L (j + 1))) := ⟨j + 1, Or.inl (Subtype.ext (S.σCut_invol _))⟩
      rw [dif_pos h1]
      set i1 := Classical.choose h1
      have hσ1 : S.σL (S.f0L (j + 1)) = S.e0L (j + 1) := Subtype.ext (S.σCut_invol _)
      rcases Classical.choose_spec h1 with heq1 | heq1
      · have hi1 : i1 = j + 1 := (S.e0L_inj (hσ1.symm.trans heq1)).symm
        rw [if_pos heq1, hi1, add_sub_cancel_right]
      · exact absurd (hσ1.symm.trans heq1) (S.f1L_ne_e0L i1 (j + 1)).symm
    · rw [(S.p'_tri1 j).1]
      dsimp only [classify]
      have h1 : S.inΩ (S.f1L j) := ⟨j, Or.inr rfl⟩
      rw [dif_pos h1]
      set i1 := Classical.choose h1
      rcases Classical.choose_spec h1 with heq1 | heq1
      · exact absurd heq1 (S.f1L_ne_e0L j i1)
      · have hi1 : i1 = j := (S.f1L_inj heq1).symm
        rw [if_neg (fun he => S.f1L_ne_e0L j i1 he), hi1]
  have hcl_sc : ∀ x y : S.D', S.p'.SameCycle x y → classify x = classify y := by
    intro x y h
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hcl_step, ih]
  let inv : {q : Quot S.pL.SameCycle // q ≠ q0} ⊕
      {q : Quot S.pL.SameCycle // q ≠ q0} ⊕ (ZMod S.kNum × Bool) → Quot S.p'.SameCycle
    | Sum.inl q => Quot.mk S.p'.SameCycle (Sum.inl (q.1.out, false))
    | Sum.inr (Sum.inl q) => Quot.mk S.p'.SameCycle (Sum.inl (S.σL q.1.out, true))
    | Sum.inr (Sum.inr jb) => Quot.mk S.p'.SameCycle (Sum.inr jb)
  let e : Quot S.p'.SameCycle ≃ {q : Quot S.pL.SameCycle // q ≠ q0} ⊕
      {q : Quot S.pL.SameCycle // q ≠ q0} ⊕ (ZMod S.kNum × Bool) :=
    { toFun := Quot.lift classify hcl_sc
      invFun := inv
      left_inv := by
        intro q
        refine Quot.inductionOn q fun x => ?_
        dsimp only
        rcases x with ⟨a, ⟨⟩⟩ | ⟨j, ⟨⟩⟩
        · by_cases h : S.inΩ a
          · obtain ⟨j, rfl | rfl⟩ := h
            · have h1 : S.inΩ (S.e0L j) := ⟨j, Or.inl rfl⟩
              dsimp only [classify]; rw [dif_pos h1]
              set i := Classical.choose h1
              rcases Classical.choose_spec h1 with heq | heq
              · have hij : i = j := (S.e0L_inj heq).symm
                rw [if_pos heq, hij]
                exact Quot.sound ⟨2, by simp [pow_succ, Equiv.Perm.mul_apply, (S.p'_tri0 j).1, (S.p'_tri0 j).2.1]⟩
              · exact absurd heq (S.f1L_ne_e0L i j).symm
            · have h1 : S.inΩ (S.f1L j) := ⟨j, Or.inr rfl⟩
              dsimp only [classify]; rw [dif_pos h1]
              set i := Classical.choose h1
              rcases Classical.choose_spec h1 with heq | heq
              · exact absurd heq (S.f1L_ne_e0L j i)
              · have hij : i = j := (S.f1L_inj heq).symm
                rw [if_neg (fun he => S.f1L_ne_e0L j i he), hij]
                exact Quot.sound ⟨1, by simpa using (S.p'_tri1 j).1⟩
          · dsimp only [classify]; rw [dif_neg h]
            dsimp only [inv]
            apply Quot.sound
            have hsc : S.pL.SameCycle (Quot.mk S.pL.SameCycle a).out a := sameCycle_of_quot_eq (Quot.out_eq _)
            exact ((hp'_false_sc h).mpr hsc.symm).symm
        · by_cases h : S.inΩ (S.σL a)
          · obtain ⟨j, hj | hj⟩ := h
            · have ha : a = S.f0L j := by
                have := congrArg S.σL hj; simpa [σL, f0L, S.σCut_invol] using this
              subst ha
              have h1 : S.inΩ (S.σL (S.f0L j)) := ⟨j, Or.inl (Subtype.ext (S.σCut_invol _))⟩
              dsimp only [classify]; rw [dif_pos h1]
              set i := Classical.choose h1
              have hσ1 : S.σL (S.f0L j) = S.e0L j := Subtype.ext (S.σCut_invol _)
              rcases Classical.choose_spec h1 with heq | heq
              · have hij : i = j := (S.e0L_inj (hσ1.symm.trans heq)).symm
                rw [if_pos heq, hij]
                have h0 := (S.p'_tri0 (j - 1)).1
                rw [sub_add_cancel] at h0
                exact Quot.sound ⟨1, by simpa using h0⟩
              · exact absurd (hσ1.symm.trans heq) (S.f1L_ne_e0L i j).symm
            · have ha : a = S.e1L (j - 1) := by
                have := congrArg S.σL hj; simpa [σL, f1L, S.σCut_invol] using this
              subst ha
              have h1 : S.inΩ (S.σL (S.e1L (j - 1))) := ⟨j, Or.inr rfl⟩
              dsimp only [classify]; rw [dif_pos h1]
              set i := Classical.choose h1
              have hσ1 : S.σL (S.e1L (j - 1)) = S.f1L j := rfl
              rcases Classical.choose_spec h1 with heq | heq
              · exact absurd (hσ1.symm.trans heq) (S.f1L_ne_e0L j i)
              · have hij : i = j := (S.f1L_inj (hσ1.symm.trans heq)).symm
                rw [if_neg (fun he => S.f1L_ne_e0L j i (hσ1.symm.trans he)), hij]
                exact Quot.sound ⟨2, by simp [pow_succ, Equiv.Perm.mul_apply, (S.p'_tri1 (j - 1)).1, (S.p'_tri1 (j - 1)).2.1]⟩
          · dsimp only [classify]; rw [dif_neg h]
            dsimp only [inv]
            apply Quot.sound
            have hsc : S.pL.SameCycle (Quot.mk S.pL.SameCycle (S.σL a)).out (S.σL a) :=
              sameCycle_of_quot_eq (Quot.out_eq _)
            have hσ2 : S.σL (S.σL (Quot.mk S.pL.SameCycle (S.σL a)).out) =
                (Quot.mk S.pL.SameCycle (S.σL a)).out := Subtype.ext (S.σCut_invol _)
            exact ((hp'_true_sc h).mpr (by rw [hσ2]; exact hsc.symm)).symm
        · rfl
        · rfl
      right_inv := by
        rintro (⟨q, hq⟩ | ⟨q, hq⟩ | ⟨j, b⟩)
        · dsimp only [inv, classify]
          have hna : ¬ S.inΩ q.out := fun h => hq ((Quot.out_eq q).symm.trans (Quot.sound ((S.inΩ_iff_sameCycle _).mp h).symm))
          rw [dif_neg hna]; congr 1; exact Subtype.ext (Quot.out_eq q)
        · dsimp only [inv, classify]
          have hσ2 : S.σL (S.σL q.out) = q.out := Subtype.ext (S.σCut_invol _)
          rw [hσ2]
          have hna : ¬ S.inΩ q.out := fun h => hq ((Quot.out_eq q).symm.trans (Quot.sound ((S.inΩ_iff_sameCycle _).mp h).symm))
          rw [dif_neg hna]; congr 2; exact Subtype.ext (Quot.out_eq q)
        · rfl }
  have : Fintype (Quot S.pL.SameCycle) := Fintype.ofFinite _
  have hsub : Fintype.card {q : Quot S.pL.SameCycle // q ≠ q0} + 1 = Fintype.card (Quot S.pL.SameCycle) := by
    have h1 : Fintype.card {q : Quot S.pL.SameCycle // q ≠ q0} =
        Fintype.card (Quot S.pL.SameCycle) - Fintype.card {q : Quot S.pL.SameCycle // q = q0} :=
      Fintype.card_subtype_compl (p := fun q : Quot S.pL.SameCycle => q = q0)
    have h2 : Fintype.card {q : Quot S.pL.SameCycle // q = q0} = 1 := Fintype.card_unique
    have h3 := Fintype.card_subtype_le (p := fun q : Quot S.pL.SameCycle => q = q0)
    omega
  unfold cycleCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, ZMod.card, Fintype.card_bool, Nat.card_eq_fintype_card]
  omega

private lemma euler_G' : Fintype.card S.V' + cycleCount S.p' = cycleCount S.σ' + 2 := by
  have hV : Fintype.card S.V' = 2 * Fintype.card S.IL + S.kNum := by
    unfold V'; rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, ZMod.card]; ring
  have hIL := S.card_IL_add_kNum
  have hE := S.cycleCount_σ'
  have hF := S.cycleCount_p'
  have hEu := S.euler_Left_Right.2.1
  omega

private lemma sum_filter_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (e : {a : α // p a} ≃ {b : β // q b}) (f : α → ℚ) (g : β → ℚ)
    (hfg : ∀ a : {a : α // p a}, g (e a).1 = f a.1) :
    ∑ b ∈ Finset.univ.filter q, g b = ∑ a ∈ Finset.univ.filter p, f a := by
  have h1 : ∑ b ∈ Finset.univ.filter q, g b = ∑ b : {b : β // q b}, g b.1 :=
    Finset.sum_subtype (Finset.univ.filter q) (fun _ => by simp) g
  have h2 : ∑ a ∈ Finset.univ.filter p, f a = ∑ a : {a : α // p a}, f a.1 :=
    Finset.sum_subtype (Finset.univ.filter p) (fun _ => by simp) f
  rw [h1, h2]
  symm
  exact Fintype.sum_equiv e _ _ (fun a => (hfg a).symm)

private lemma curvature_D'_pos (v : S.V') :
    (0 : ℚ) < 1 - (Fintype.card {x : S.D' // (S.dartToG' x).fst = v} : ℚ) / 2 +
      ∑ x ∈ Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = v), (orbSize S.p' x : ℚ)⁻¹ := by
  have h4_curv : ∀ (s : Finset S.D') (a b c d : S.D'),
      s = {a, b, c, d} →
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      orbSize S.p' a = 3 → orbSize S.p' b = 3 →
      ((orbSize S.p' c = 5 ∧ orbSize S.p' d = 7) ∨ (orbSize S.p' c = 7 ∧ orbSize S.p' d = 5)) →
      (0 : ℚ) < 1 - (s.card : ℚ) / 2 + ∑ x ∈ s, (orbSize S.p' x : ℚ)⁻¹ := by
    rintro s a b c d rfl ⟨hab, hac, had, hbc, hbd, hcd⟩ ha hb hcd57
    have hcard : ({a, b, c, d} : Finset S.D').card = 4 := by
      simp [hab, hac, had, hbc, hbd, hcd]
    rw [hcard]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, had,
      hbc, hbd, hcd, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [ha, hb]
    rcases hcd57 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [hc, hd] <;> norm_num
  have hcard_eq : (Fintype.card {x : S.D' // (S.dartToG' x).fst = v} : ℚ) =
      ((Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = v)).card : ℚ) := by
    rw [Fintype.card_subtype]
  rw [hcard_eq]
  rcases v with ⟨v, b⟩ | j
  · by_cases hu : ∃ j : ZMod S.kNum, v.1 = S.uL j
    · obtain ⟨j, hj⟩ := hu
      have hv_eq : v = ⟨S.uL j, S.inIL_uL j⟩ := Subtype.ext hj
      subst hv_eq
      cases b
      · let s0 : Finset S.D' :=
          {Sum.inr (j, false), Sum.inl (S.f1L j, false), Sum.inl (S.gL j, false), Sum.inl (S.f0L j, false)}
        have hs : Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, false)) = s0 := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s0, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            rcases x with ⟨a, b1⟩ | ⟨i, b1⟩
            · obtain ⟨hf, hb1⟩ := S.dartToG'_fst_inl_eq_inl hx
              subst hb1
              rcases S.DLeft_at_uL a j hf with rfl | rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            · cases b1
              · have hij := S.uL_injective (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hx)))
                subst hij; exact Or.inl rfl
              · cases (congrArg Prod.snd (Sum.inl.inj hx))
          · rintro (rfl | rfl | rfl | rfl)
            · rfl
            · exact S.dartToG'_fst_f1L false j
            · exact S.dartToG'_fst_gL false j
            · exact S.dartToG'_fst_f0L false j
        have hng : ¬ S.inΩ (S.gL j) := by
          rintro ⟨i, hi | hi⟩
          · exact S.e0L_ne_gL i j hi.symm
          · exact S.f1L_ne_gL i j hi.symm
        have hnf0 : ¬ S.inΩ (S.f0L j) := by
          rintro ⟨i, hi | hi⟩
          · exact S.e0L_ne_f0L i j hi.symm
          · exact S.f0L_ne_f1L j i hi
        refine h4_curv _ _ _ _ _ hs ?_ (S.orbSize_p'_tri0 j).1 (S.orbSize_p'_tri1 j).2.1 ?_
        · refine ⟨by simp, by simp, by simp,
            fun h => S.f1L_ne_gL j j (congrArg Prod.fst (Sum.inl.inj h)),
            fun h => S.f0L_ne_f1L j j (congrArg Prod.fst (Sum.inl.inj h)).symm,
            fun h => S.f0L_ne_gL j j (congrArg Prod.fst (Sum.inl.inj h)).symm⟩
        · rw [S.orbSize_p'_inl_false hng, S.orbSize_p'_inl_false hnf0, S.gL_val, S.f0L_val]
          exact S.C_adj_57 (S.dL j).2
      · let s1 : Finset S.D' :=
          {Sum.inr (j - 1, true), Sum.inl (S.f0L j, true), Sum.inl (S.gL j, true), Sum.inl (S.f1L j, true)}
        have hs : Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, true)) = s1 := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            rcases x with ⟨a, b1⟩ | ⟨i, b1⟩
            · obtain ⟨hf, hb1⟩ := S.dartToG'_fst_inl_eq_inl hx
              subst hb1
              rcases S.DLeft_at_uL a j hf with rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inl rfl)
            · cases b1
              · cases (congrArg Prod.snd (Sum.inl.inj hx))
              · have hij := S.uL_injective (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hx)))
                have hi : i = j - 1 := by rw [← hij, add_sub_cancel_right]
                subst hi; exact Or.inl rfl
          · rintro (rfl | rfl | rfl | rfl)
            · dsimp only [dartToG']; congr 1
              exact Prod.ext (Subtype.ext (congrArg S.uL (sub_add_cancel j 1))) rfl
            · exact S.dartToG'_fst_f0L true j
            · exact S.dartToG'_fst_gL true j
            · exact S.dartToG'_fst_f1L true j
        have hng : ¬ S.inΩ (S.σL (S.gL j)) := by
          rw [S.inΩ_iff_sameCycle]
          intro h
          have hpr : S.pL (S.σL (S.gL j)) = S.f0L j := by
            change S.rL (S.σL (S.σL (S.gL j))) = S.f0L j
            have hσ2 : S.σL (S.σL (S.gL j)) = S.gL j := Subtype.ext (S.σCut_invol _)
            rw [hσ2, S.rL_gL]
          have hf0_in : S.inΩ (S.f0L j) := (S.inΩ_iff_sameCycle _).mpr (h.trans ⟨1, by simpa using hpr⟩)
          rcases hf0_in with ⟨i, hi | hi⟩
          · exact S.e0L_ne_f0L i j hi.symm
          · exact S.f0L_ne_f1L j i hi
        have hnf1 : ¬ S.inΩ (S.σL (S.f1L j)) := by
          rw [S.inΩ_iff_sameCycle]
          intro h
          have hpr : S.pL (S.σL (S.f1L j)) = S.gL j := by
            change S.rL (S.σL (S.σL (S.f1L j))) = S.gL j
            have hσ2 : S.σL (S.σL (S.f1L j)) = S.f1L j := Subtype.ext (S.σCut_invol _)
            rw [hσ2, S.rL_f1L]
          have hg_in : S.inΩ (S.gL j) := (S.inΩ_iff_sameCycle _).mpr (h.trans ⟨1, by simpa using hpr⟩)
          rcases hg_in with ⟨i, hi | hi⟩
          · exact S.e0L_ne_gL i j hi.symm
          · exact S.f1L_ne_gL i j hi.symm
        have htri0 : orbSize S.p' (Sum.inl (S.f0L j, true)) = 3 := by
          have := (S.orbSize_p'_tri0 (j - 1)).2.1; rwa [sub_add_cancel] at this
        refine h4_curv _ _ _ _ _ hs ?_ (S.orbSize_p'_tri1 (j - 1)).1 htri0 ?_
        · refine ⟨by simp, by simp, by simp,
            fun h => S.f0L_ne_gL j j (congrArg Prod.fst (Sum.inl.inj h)),
            fun h => S.f0L_ne_f1L j j (congrArg Prod.fst (Sum.inl.inj h)),
            fun h => S.f1L_ne_gL j j (congrArg Prod.fst (Sum.inl.inj h)).symm⟩
        · rw [S.orbSize_p'_inl_true hng, S.orbSize_p'_inl_true hnf1, S.rL_gL, S.rL_f1L,
            S.f0L_val, S.gL_val]
          rcases S.C_adj_57 (S.dL j).2 with ⟨h5, h7⟩ | ⟨h7, h5⟩
          · exact Or.inr ⟨h7, h5⟩
          · exact Or.inl ⟨h5, h7⟩
    · have hv_curv := S.hcurv v.1
      unfold curvature at hv_curv
      have hnotC : ∀ d : S.G.Dart, d.fst = v.1 → ¬ S.C d := by
        intro d hd hc
        rcases S.C_orbit_dichotomy ⟨d, hc⟩ with h1 | h2
        · obtain ⟨j, hj⟩ := S.exists_dL_of_sameCycle h1
          exact hu ⟨j, by rw [← hd]; exact (congrArg (fun a : {d : S.G.Dart // S.C d} => a.1.fst) hj).symm⟩
        · have hL : S.inLeft ⟨S.r d, S.not_C_r_of_C hc⟩ := v.2.2 _ (by rw [S.r_fst, hd])
          have hR : S.inRight ⟨S.r d, S.not_C_r_of_C hc⟩ := by
            have h0 := (S.pCut_sameCycle_pp_iff _ _).mpr h2
            have h1 : S.pCut.SameCycle ⟨S.p (S.p d), S.not_C_pp_of_C hc⟩ ⟨S.r d, S.not_C_r_of_C hc⟩ :=
              ⟨1, by simpa using Subtype.ext (S.pCut_pp hc)⟩
            exact eqvGen_mapRel_of_faceSameCycle (h0.trans h1)
          exact (S.inLeft_iff_not_inRight _).mp hL hR
      have hcurv_of_eV :
          ∀ (eV : {d : S.G.Dart // d.fst = v.1} ≃ {x : S.D' // (S.dartToG' x).fst = Sum.inl (v, b)}),
          (∀ d : {d : S.G.Dart // d.fst = v.1}, orbSize S.p' (eV d).1 = faceSize S.r d.1) →
          (0 : ℚ) < 1 - ((Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (v, b))).card : ℚ) / 2 +
            ∑ x ∈ Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (v, b)), (orbSize S.p' x : ℚ)⁻¹ := by
        intro eV heV_sz
        let en : {d : S.G.Dart // d.fst = v.1} ≃ S.G.neighborSet v.1 :=
          { toFun := fun d => ⟨d.1.snd, by rcases d with ⟨d, hd⟩; change S.G.Adj v.1 d.snd; rw [← hd]; exact d.adj⟩
            invFun := fun w => ⟨⟨(v.1, w.1), w.2⟩, rfl⟩
            left_inv := fun d => Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.2.symm rfl))
            right_inv := fun _ => rfl }
        have hdeg_nat : (Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (v, b))).card =
            Nat.card (S.G.neighborSet v.1) := by
          rw [← Fintype.card_subtype, ← Fintype.card_congr eV, ← Nat.card_eq_fintype_card, Nat.card_congr en]
        have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (v, b)),
            (orbSize S.p' x : ℚ)⁻¹ =
            ∑ d ∈ Finset.univ.filter (fun d : S.G.Dart => d.fst = v.1), (faceSize S.r d : ℚ)⁻¹ :=
          sum_filter_eq_of_equiv eV (fun d => (faceSize S.r d : ℚ)⁻¹)
            (fun x => (orbSize S.p' x : ℚ)⁻¹) (fun d => by rw [heV_sz d])
        rw [hdeg_nat, hsum_eq]
        exact hv_curv
      cases b
      · let fV0 : {d : S.G.Dart // d.fst = v.1} → {x : S.D' // (S.dartToG' x).fst = Sum.inl (v, false)} :=
          fun d =>
            let hnd := hnotC d.1 d.2
            let a : S.DLeft := ⟨⟨d.1, hnd⟩, v.2.2 ⟨d.1, hnd⟩ d.2⟩
            ⟨Sum.inl (a, false), by
              change S.embV false a.1.1.fst (S.DLeft_fst_mem a) = Sum.inl (v, false)
              unfold embV; rw [dif_neg (by rw [d.2]; exact v.2.1)]
              congr 1; exact Prod.ext (Subtype.ext d.2) rfl⟩
        have hfV0_bij : Function.Bijective fV0 := by
          constructor
          · intro d1 d2 h
            exact Subtype.ext (congrArg (fun a : S.DLeft => a.1.1)
              (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h))))
          · rintro ⟨x, hx⟩
            rcases x with ⟨a, ⟨⟩⟩ | ⟨j1, ⟨⟩⟩
            · exact ⟨⟨a.1.1, (S.dartToG'_fst_inl_eq_inl hx).1⟩, rfl⟩
            · exfalso; exact absurd (S.dartToG'_fst_inl_eq_inl hx).2 (by decide)
            · exfalso; exact hu ⟨j1, (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hx))).symm⟩
            · exfalso; have h := congrArg Prod.snd (Sum.inl.inj hx); cases h
        refine hcurv_of_eV (Equiv.ofBijective fV0 hfV0_bij) (fun d => ?_)
        have hna : ¬ S.inΩ ⟨⟨d.1, hnotC d.1 d.2⟩, v.2.2 ⟨d.1, hnotC d.1 d.2⟩ d.2⟩ := by
          rintro ⟨j, hj | hj⟩
          · have hf := congrArg (fun a : S.DLeft => a.1.1.fst) hj
            exact v.2.1 (d.2 ▸ hf ▸ (S.isTip_iff_exists_wL _).mpr ⟨j, rfl⟩)
          · have hf := congrArg (fun a : S.DLeft => a.1.1.fst) hj
            rw [S.f1L_fst] at hf; exact hu ⟨j, d.2.symm.trans hf⟩
        exact S.orbSize_p'_inl_false hna
      · let fV1 : {d : S.G.Dart // d.fst = v.1} → {x : S.D' // (S.dartToG' x).fst = Sum.inl (v, true)} :=
          fun d =>
            let hnd := hnotC d.1 d.2
            let a : S.DLeft := ⟨⟨d.1, hnd⟩, v.2.2 ⟨d.1, hnd⟩ d.2⟩
            ⟨Sum.inl (S.rL⁻¹ a, true), by
              have hrf : (S.rL⁻¹ a).1.1.fst = v.1 := by
                have h1 := S.rCut_fst (S.rL⁻¹ a).1
                have h2 : S.rCut (S.rL⁻¹ a).1 = a.1 := congrArg Subtype.val (S.rL.apply_symm_apply a)
                rw [h2] at h1; exact h1.symm.trans d.2
              change S.embV true (S.rL⁻¹ a).1.1.fst (S.DLeft_fst_mem _) = Sum.inl (v, true)
              unfold embV; rw [dif_neg (by rw [hrf]; exact v.2.1)]
              congr 1; exact Prod.ext (Subtype.ext hrf) rfl⟩
        have hfV1_bij : Function.Bijective fV1 := by
          constructor
          · intro d1 d2 h
            exact Subtype.ext (congrArg (fun a : S.DLeft => a.1.1)
              (S.rL⁻¹.injective (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h)))))
          · rintro ⟨x, hx⟩
            rcases x with ⟨a, ⟨⟩⟩ | ⟨j1, ⟨⟩⟩
            · exfalso; exact absurd (S.dartToG'_fst_inl_eq_inl hx).2 (by decide)
            · refine ⟨⟨(S.rL a).1.1, (S.rCut_fst a.1).trans (S.dartToG'_fst_inl_eq_inl hx).1⟩,
                Subtype.ext ?_⟩
              dsimp only [fV1]
              congr 1; exact Prod.ext (S.rL_inv_apply a) rfl
            · exfalso; have h := congrArg Prod.snd (Sum.inl.inj hx); cases h
            · exfalso; exact hu ⟨j1 + 1, (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj hx))).symm⟩
        refine hcurv_of_eV (Equiv.ofBijective fV1 hfV1_bij) (fun d => ?_)
        set a : S.DLeft := ⟨⟨d.1, hnotC d.1 d.2⟩, v.2.2 _ d.2⟩
        have hna : ¬ S.inΩ (S.σL (S.rL⁻¹ a)) := by
          rw [S.inΩ_iff_sameCycle]; intro h
          have hpr : S.pL (S.σL (S.rL⁻¹ a)) = a := by
            change S.rL (S.σL (S.σL (S.rL⁻¹ a))) = a
            have hσ2 : S.σL (S.σL (S.rL⁻¹ a)) = S.rL⁻¹ a := Subtype.ext (S.σCut_invol _)
            rw [hσ2, S.rL_apply_inv]
          have ha_in : S.inΩ a := (S.inΩ_iff_sameCycle _).mpr (h.trans ⟨1, by simpa using hpr⟩)
          rcases ha_in with ⟨j, hj | hj⟩
          · have hf := congrArg (fun x : S.DLeft => x.1.1.fst) hj
            exact v.2.1 (d.2 ▸ hf ▸ (S.isTip_iff_exists_wL _).mpr ⟨j, rfl⟩)
          · have hf := congrArg (fun x : S.DLeft => x.1.1.fst) hj
            rw [S.f1L_fst] at hf; exact hu ⟨j, d.2.symm.trans hf⟩
        change orbSize S.p' (Sum.inl (S.rL⁻¹ a, true)) = faceSize S.r d.1
        rw [S.orbSize_p'_inl_true hna, S.rL_apply_inv]
  · let st : Finset S.D' :=
      {Sum.inl (S.e0L j, false), Sum.inl (S.e1L (j + 1), true),
       Sum.inl (S.e1L j, false), Sum.inl (S.e0L (j + 1), true)}
    have hs : Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inr j) = st := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, st, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases x with ⟨a, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
        · have ht : S.isTip a.1.1.fst := by
            by_contra hnt
            have hf : (S.dartToG' (Sum.inl (a, false))).fst = Sum.inl (⟨a.1.1.fst, S.inIL_of_DLeft hnt⟩, false) := by
              change S.embV false a.1.1.fst (S.DLeft_fst_mem a) = _; unfold embV; rw [dif_neg hnt]
            rw [hf] at hx; cases hx
          obtain ⟨i, hi⟩ := (S.isTip_iff_exists_wL _).mp ht
          have hij : i = j := by
            have hw := S.embV_wL false i
            change S.embV false a.1.1.fst (S.DLeft_fst_mem a) = Sum.inr j at hx
            have heq : S.embV false (S.wL i) (Or.inr ((S.isTip_iff_exists_wL _).mpr ⟨i, rfl⟩)) =
                S.embV false a.1.1.fst (S.DLeft_fst_mem a) := by congr 1
            rw [← heq, hw] at hx; exact Sum.inr.inj hx
          subst hij
          rcases S.DLeft_at_wL a i hi.symm with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
        · have ht : S.isTip a.1.1.fst := by
            by_contra hnt
            have hf : (S.dartToG' (Sum.inl (a, true))).fst = Sum.inl (⟨a.1.1.fst, S.inIL_of_DLeft hnt⟩, true) := by
              change S.embV true a.1.1.fst (S.DLeft_fst_mem a) = _; unfold embV; rw [dif_neg hnt]
            rw [hf] at hx; cases hx
          obtain ⟨i, hi⟩ := (S.isTip_iff_exists_wL _).mp ht
          have hij : i = j + 1 := by
            have hw := S.embV_wL true i
            change S.embV true a.1.1.fst (S.DLeft_fst_mem a) = Sum.inr j at hx
            have heq : S.embV true (S.wL i) (Or.inr ((S.isTip_iff_exists_wL _).mpr ⟨i, rfl⟩)) =
                S.embV true a.1.1.fst (S.DLeft_fst_mem a) := by congr 1
            rw [← heq, hw] at hx
            have hsub : i - 1 = j := Sum.inr.inj hx
            rw [← hsub, sub_add_cancel]
          subst hij
          rcases S.DLeft_at_wL a (j + 1) hi.symm with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl rfl)
        · cases hx
        · cases hx
      · rintro (rfl | rfl | rfl | rfl)
        · exact S.dartToG'_fst_e0L false j
        · rw [S.dartToG'_fst_e1L]; simp
        · exact S.dartToG'_fst_e1L false j
        · rw [S.dartToG'_fst_e0L]; simp
    have hne1 : ¬ S.inΩ (S.e1L j) := by
      rintro ⟨i, hi | hi⟩
      · exact S.e0L_ne_e1L i j hi.symm
      · exact S.e1L_ne_f1L j i hi
    have hne0t : ¬ S.inΩ (S.σL (S.e0L (j + 1))) := by
      rw [S.inΩ_iff_sameCycle]; intro h
      have hpr : S.pL (S.σL (S.e0L (j + 1))) = S.e1L (j + 1) := by
        change S.rL (S.σL (S.σL (S.e0L (j + 1)))) = S.e1L (j + 1)
        have hσ2 : S.σL (S.σL (S.e0L (j + 1))) = S.e0L (j + 1) := Subtype.ext (S.σCut_invol _)
        rw [hσ2, S.rL_e0L]
      have h1 : S.inΩ (S.e1L (j + 1)) := (S.inΩ_iff_sameCycle _).mpr (h.trans ⟨1, by simpa using hpr⟩)
      rcases h1 with ⟨i, hi | hi⟩
      · exact S.e0L_ne_e1L i (j + 1) hi.symm
      · exact S.e1L_ne_f1L (j + 1) i hi
    refine h4_curv _ _ _ _ _ hs ?_ (S.orbSize_p'_tri0 j).2.2 (S.orbSize_p'_tri1 (j + 1)).2.2 ?_
    · refine ⟨by simp,
        fun h => S.e0L_ne_e1L j j (congrArg Prod.fst (Sum.inl.inj h)),
        by simp, by simp,
        fun h => S.e0L_ne_e1L (j + 1) (j + 1) (congrArg Prod.fst (Sum.inl.inj h)).symm,
        by simp⟩
    · rw [S.orbSize_p'_inl_false hne1, S.orbSize_p'_inl_true hne0t, S.rL_e0L, S.e1L_val, S.e1L_val]
      have hfs1 : faceSize S.r (S.r (S.p (S.p (S.dL j).1))) = faceSize S.r (S.r (S.r (S.dL (j + 1)).1)) := by
        rw [← S.faceSize_p, S.C_p_r_pp (S.dL j).2]
        have hρ : S.ρ (S.dL j).1 = (S.dL (j + 1)).1 := (congrArg Subtype.val (S.dL_add_one j)).symm
        rw [hρ]
      have hfs2 : faceSize S.r (S.r (S.p (S.p (S.dL (j + 1)).1))) =
          faceSize S.r (S.r⁻¹ (S.dL (j + 1)).1) := by
        rw [← S.C_p_r_inv (S.dL (j + 1)).2, S.faceSize_p]
      rw [hfs1, hfs2]
      exact S.C_adj_57 (S.dL (j + 1)).2

private lemma G'_connected : S.G'.Connected := by
  have hL_eqv : ∀ a : S.DLeft, Relation.EqvGen (mapRel S.rL S.σL) (S.e0L 0) a := by
    have hsc : ∀ a b : S.DLeft, S.rL.SameCycle a b ↔ S.rCut.SameCycle a.1 b.1 := by
      intro a b
      have hpow : ∀ n : ℕ, ((S.rL ^ n) a).1 = (S.rCut ^ n) a.1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg S.rCut ih
      simp only [sameCycle_iff_exists_nat_pow]
      exact ⟨fun ⟨n, h⟩ => ⟨n, h ▸ (hpow n).symm⟩, fun ⟨n, h⟩ => ⟨n, Subtype.ext ((hpow n).trans h)⟩⟩
    have hmain : ∀ x y : S.DCut, Relation.EqvGen (mapRel S.rCut S.σCut) x y →
        ∀ (hx : S.inLeft x) (hy : S.inLeft y),
          Relation.EqvGen (mapRel S.rL S.σL) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        intro hx hy
        rcases hr with h1 | h2
        · exact Relation.EqvGen.rel _ _ (Or.inl ((hsc ⟨x, hx⟩ ⟨y, hy⟩).mpr h1))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Subtype.ext h2))
      | refl x => intro hx hy; exact Relation.EqvGen.refl _
      | symm x y _ ih => intro hx hy; exact (ih hy hx).symm
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz
        have hy : S.inLeft y := Relation.EqvGen.trans _ _ _ hx hxy
        exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)
    intro a
    have he0 : (S.e0L 0).1 = S.eL := by
      apply Subtype.ext
      change S.p (S.p (S.dL 0).1) = S.p (S.p S.x)
      unfold dL; simp
    have h1 : Relation.EqvGen (mapRel S.rCut S.σCut) (S.e0L 0).1 a.1 := he0.symm ▸ a.2
    exact hmain (S.e0L 0).1 a.1 h1 (S.e0L 0).2 a.2
  have hreach_emb : ∀ (b : Bool) (a : S.DLeft),
      S.G'.Reachable (Sum.inr (if b then (0 : ZMod S.kNum) - 1 else 0))
        (S.embV b a.1.1.fst (S.DLeft_fst_mem a)) := by
    intro b a
    have heqv := hL_eqv a
    have hstep : ∀ x y : S.DLeft, Relation.EqvGen (mapRel S.rL S.σL) x y →
        S.G'.Reachable (S.embV b x.1.1.fst (S.DLeft_fst_mem x))
          (S.embV b y.1.1.fst (S.DLeft_fst_mem y)) := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        rcases hr with h1 | h2
        · have hfst : x.1.1.fst = y.1.1.fst := by
            obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h1
            clear h1
            induction n with
            | zero => rfl
            | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (S.rCut_fst _).symm
          have heq : S.embV b x.1.1.fst (S.DLeft_fst_mem x) =
              S.embV b y.1.1.fst (S.DLeft_fst_mem y) := by congr 1
          rw [heq]
        · subst h2
          exact (S.G'_adj_emb b x).reachable
      | refl _ => exact SimpleGraph.Reachable.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have h0 := hstep (S.e0L 0) a heqv
    have he0_emb : S.embV b (S.e0L 0).1.1.fst (S.DLeft_fst_mem (S.e0L 0)) =
        Sum.inr (if b then (0 : ZMod S.kNum) - 1 else 0) := S.embV_wL b 0
    rwa [he0_emb] at h0
  have h0_neg1 : S.G'.Reachable (Sum.inr (0 : ZMod S.kNum)) (Sum.inr ((0 : ZMod S.kNum) - 1)) := by
    have h1 : S.G'.Adj (Sum.inr (0 : ZMod S.kNum)) (Sum.inl (⟨S.uL 0, S.inIL_uL 0⟩, false)) :=
      Or.inl rfl
    have h2 : S.G'.Adj (Sum.inl (⟨S.uL 0, S.inIL_uL 0⟩, false)) (Sum.inr ((0 : ZMod S.kNum) - 1)) :=
      Or.inr (by simp)
    exact h1.reachable.trans h2.reachable
  have hreach_all : ∀ v : S.V', S.G'.Reachable (Sum.inr (0 : ZMod S.kNum)) v := by
    rintro (⟨v, b⟩ | j)
    · let d := Classical.choose (S.exists_dcut_at_vertex v.1)
      have hd := Classical.choose_spec (S.exists_dcut_at_vertex v.1)
      let a : S.DLeft := ⟨d, v.2.2 d hd⟩
      have ha_emb : S.embV b a.1.1.fst (S.DLeft_fst_mem a) = Sum.inl (v, b) := by
        unfold embV; rw [dif_neg (by rw [hd]; exact v.2.1)]
        congr 1; exact Prod.ext (Subtype.ext hd) rfl
      have h1 := hreach_emb b a
      rw [ha_emb] at h1
      cases b
      · exact h1
      · exact h0_neg1.trans h1
    · have h1 := hreach_emb false (S.e0L j)
      have hw : S.embV false (S.e0L j).1.1.fst (S.DLeft_fst_mem (S.e0L j)) = Sum.inr j := S.embV_wL false j
      rw [hw] at h1
      exact h1
  refine ⟨fun u v => (hreach_all u).symm.trans (hreach_all v)⟩

private lemma card_neighborSet_G' (v : S.V') :
    Nat.card (S.G'.neighborSet v) = Fintype.card {x : S.D' // (S.dartToG' x).fst = v} := by
  let e1 : {d : S.G'.Dart // d.fst = v} ≃ S.G'.neighborSet v :=
    { toFun := fun d => ⟨d.1.snd, by rcases d with ⟨d, hd⟩; change S.G'.Adj v d.snd; rw [← hd]; exact d.adj⟩
      invFun := fun w => ⟨⟨(v, w.1), w.2⟩, rfl⟩
      left_inv := fun d => Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.2.symm rfl))
      right_inv := fun _ => rfl }
  let e2 : {x : S.D' // (S.dartToG' x).fst = v} ≃ {d : S.G'.Dart // d.fst = v} :=
    { toFun := fun x => ⟨S.dartEquiv x.1, x.2⟩
      invFun := fun d => ⟨S.dartEquiv.symm d.1, by
        have h := S.dartEquiv.apply_symm_apply d.1
        change S.dartToG' (S.dartEquiv.symm d.1) = d.1 at h
        rw [h]; exact d.2⟩
      left_inv := fun x => Subtype.ext (S.dartEquiv.symm_apply_apply x.1)
      right_inv := fun d => Subtype.ext (S.dartEquiv.apply_symm_apply d.1) }
  rw [Nat.card_congr e1.symm, Nat.card_congr e2.symm, Nat.card_eq_fintype_card]

private lemma card_neighborSet_G'_inr (j : ZMod S.kNum) :
    Nat.card (S.G'.neighborSet (Sum.inr j)) = 4 := by
  rw [S.card_neighborSet_G', Fintype.card_subtype]
  let st : Finset S.D' :=
    {Sum.inl (S.e0L j, false), Sum.inl (S.e1L (j + 1), true),
     Sum.inl (S.e1L j, false), Sum.inl (S.e0L (j + 1), true)}
  have hs : Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inr j) = st := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, st, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases x with ⟨a, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
      · have ht : S.isTip a.1.1.fst := by
          by_contra hnt
          have hf : (S.dartToG' (Sum.inl (a, false))).fst = Sum.inl (⟨a.1.1.fst, S.inIL_of_DLeft hnt⟩, false) := by
            change S.embV false a.1.1.fst (S.DLeft_fst_mem a) = _; unfold embV; rw [dif_neg hnt]
          rw [hf] at hx; cases hx
        obtain ⟨i, hi⟩ := (S.isTip_iff_exists_wL _).mp ht
        have hij : i = j := by
          have hw := S.embV_wL false i
          change S.embV false a.1.1.fst (S.DLeft_fst_mem a) = Sum.inr j at hx
          have heq : S.embV false (S.wL i) (Or.inr ((S.isTip_iff_exists_wL _).mpr ⟨i, rfl⟩)) =
              S.embV false a.1.1.fst (S.DLeft_fst_mem a) := by congr 1
          rw [← heq, hw] at hx; exact Sum.inr.inj hx
        subst hij
        rcases S.DLeft_at_wL a i hi.symm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have ht : S.isTip a.1.1.fst := by
          by_contra hnt
          have hf : (S.dartToG' (Sum.inl (a, true))).fst = Sum.inl (⟨a.1.1.fst, S.inIL_of_DLeft hnt⟩, true) := by
            change S.embV true a.1.1.fst (S.DLeft_fst_mem a) = _; unfold embV; rw [dif_neg hnt]
          rw [hf] at hx; cases hx
        obtain ⟨i, hi⟩ := (S.isTip_iff_exists_wL _).mp ht
        have hij : i = j + 1 := by
          have hw := S.embV_wL true i
          change S.embV true a.1.1.fst (S.DLeft_fst_mem a) = Sum.inr j at hx
          have heq : S.embV true (S.wL i) (Or.inr ((S.isTip_iff_exists_wL _).mpr ⟨i, rfl⟩)) =
              S.embV true a.1.1.fst (S.DLeft_fst_mem a) := by congr 1
          rw [← heq, hw] at hx
          have hsub : i - 1 = j := Sum.inr.inj hx
          rw [← hsub, sub_add_cancel]
        subst hij
        rcases S.DLeft_at_wL a (j + 1) hi.symm with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
      · cases hx
      · cases hx
    · rintro (rfl | rfl | rfl | rfl)
      · exact S.dartToG'_fst_e0L false j
      · rw [S.dartToG'_fst_e1L]; simp
      · exact S.dartToG'_fst_e1L false j
      · rw [S.dartToG'_fst_e0L]; simp
  rw [hs]
  have hne1 : (Sum.inl (S.e0L j, false) : S.D') ≠ Sum.inl (S.e1L j, false) :=
    fun h => S.e0L_ne_e1L j j (congrArg Prod.fst (Sum.inl.inj h))
  have hne2 : (Sum.inl (S.e1L (j + 1), true) : S.D') ≠ Sum.inl (S.e0L (j + 1), true) :=
    fun h => S.e0L_ne_e1L (j + 1) (j + 1) (congrArg Prod.fst (Sum.inl.inj h)).symm
  simp [st, hne1, hne2]

private lemma G'_min_deg (v : S.V') : 3 ≤ Nat.card (S.G'.neighborSet v) := by
  rcases v with ⟨v, b⟩ | j
  · by_cases hu : ∃ j : ZMod S.kNum, v.1 = S.uL j
    · obtain ⟨j, hj⟩ := hu
      have hv_eq : v = ⟨S.uL j, S.inIL_uL j⟩ := Subtype.ext hj
      subst hv_eq
      rw [S.card_neighborSet_G', Fintype.card_subtype]
      cases b
      · let s0 : Finset S.D' :=
          {Sum.inr (j, false), Sum.inl (S.f1L j, false), Sum.inl (S.gL j, false)}
        have hsub : s0 ⊆ Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, false)) := by
          intro x hx
          simp only [s0, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl | rfl
          · rfl
          · exact S.dartToG'_fst_f1L false j
          · exact S.dartToG'_fst_gL false j
        have hc : s0.card = 3 := by
          have hne : (Sum.inl (S.f1L j, false) : S.D') ≠ Sum.inl (S.gL j, false) :=
            fun h => S.f1L_ne_gL j j (congrArg Prod.fst (Sum.inl.inj h))
          simp [s0, hne]
        calc 3 = s0.card := hc.symm
          _ ≤ _ := Finset.card_le_card hsub
      · let s1 : Finset S.D' :=
          {Sum.inr (j - 1, true), Sum.inl (S.f0L j, true), Sum.inl (S.gL j, true)}
        have hsub : s1 ⊆ Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = Sum.inl (⟨S.uL j, S.inIL_uL j⟩, true)) := by
          intro x hx
          simp only [s1, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl | rfl
          · dsimp only [dartToG']; congr 1
            exact Prod.ext (Subtype.ext (congrArg S.uL (sub_add_cancel j 1))) rfl
          · exact S.dartToG'_fst_f0L true j
          · exact S.dartToG'_fst_gL true j
        have hc : s1.card = 3 := by
          have hne : (Sum.inl (S.f0L j, true) : S.D') ≠ Sum.inl (S.gL j, true) :=
            fun h => S.f0L_ne_gL j j (congrArg Prod.fst (Sum.inl.inj h))
          simp [s1, hne]
        calc 3 = s1.card := hc.symm
          _ ≤ _ := Finset.card_le_card hsub
    · have hnotC : ∀ d : S.G.Dart, d.fst = v.1 → ¬ S.C d := by
        intro d hd hc
        rcases S.C_orbit_dichotomy ⟨d, hc⟩ with h1 | h2
        · obtain ⟨j, hj⟩ := S.exists_dL_of_sameCycle h1
          exact hu ⟨j, by rw [← hd]; exact (congrArg (fun a : {d : S.G.Dart // S.C d} => a.1.fst) hj).symm⟩
        · have hL : S.inLeft ⟨S.r d, S.not_C_r_of_C hc⟩ := v.2.2 _ (by rw [S.r_fst, hd])
          have hR : S.inRight ⟨S.r d, S.not_C_r_of_C hc⟩ := by
            have h0 := (S.pCut_sameCycle_pp_iff _ _).mpr h2
            have h1 : S.pCut.SameCycle ⟨S.p (S.p d), S.not_C_pp_of_C hc⟩ ⟨S.r d, S.not_C_r_of_C hc⟩ :=
              ⟨1, by simpa using Subtype.ext (S.pCut_pp hc)⟩
            exact eqvGen_mapRel_of_faceSameCycle (h0.trans h1)
          exact (S.inLeft_iff_not_inRight _).mp hL hR
      let en : {d : S.G.Dart // d.fst = v.1} ≃ S.G.neighborSet v.1 :=
        { toFun := fun d => ⟨d.1.snd, by rcases d with ⟨d, hd⟩; change S.G.Adj v.1 d.snd; rw [← hd]; exact d.adj⟩
          invFun := fun w => ⟨⟨(v.1, w.1), w.2⟩, rfl⟩
          left_inv := fun d => Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.2.symm rfl))
          right_inv := fun _ => rfl }
      let f : {d : S.G.Dart // d.fst = v.1} → {x : S.D' // (S.dartToG' x).fst = Sum.inl (v, b)} :=
        fun d =>
          let hnd := hnotC d.1 d.2
          let a : S.DLeft := ⟨⟨d.1, hnd⟩, v.2.2 ⟨d.1, hnd⟩ d.2⟩
          ⟨Sum.inl (a, b), by
            change S.embV b a.1.1.fst (S.DLeft_fst_mem a) = Sum.inl (v, b)
            unfold embV; rw [dif_neg (by rw [d.2]; exact v.2.1)]
            congr 1; exact Prod.ext (Subtype.ext d.2) rfl⟩
      have hf_inj : Function.Injective f := fun d1 d2 h =>
        Subtype.ext (congrArg (fun a : S.DLeft => a.1.1)
          (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h))))
      rw [S.card_neighborSet_G']
      calc 3 ≤ Nat.card (S.G.neighborSet v.1) := S.hPCC.2.1 v.1
        _ = Fintype.card {d : S.G.Dart // d.fst = v.1} := by
            rw [Nat.card_congr en.symm, Nat.card_eq_fintype_card]
        _ ≤ Fintype.card {x : S.D' // (S.dartToG' x).fst = Sum.inl (v, b)} :=
            Fintype.card_le_of_injective f hf_inj
  · rw [S.card_neighborSet_G'_inr j]; omega

private lemma G'_not_prism (l : ℕ) (hl : 3 ≤ l) :
    ¬ Nonempty (S.G' ≃g (SimpleGraph.cycleGraph l).boxProd (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨φ⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  let P := (SimpleGraph.cycleGraph (m + 2)).boxProd (⊤ : SimpleGraph (Fin 2))
  let w := φ (Sum.inr (0 : ZMod S.kNum))
  have hcard4 : Nat.card (P.neighborSet w) = 4 := by
    let e : S.G'.neighborSet (Sum.inr (0 : ZMod S.kNum)) ≃ P.neighborSet w :=
      { toFun := fun u => ⟨φ u.1, φ.map_adj_iff.mpr u.2⟩
        invFun := fun u => ⟨φ.symm u.1, by
          change S.G'.Adj (Sum.inr 0) (φ.symm u.1)
          have h := φ.symm.map_adj_iff.mpr u.2
          simpa [w] using h⟩
        left_inv := fun u => Subtype.ext (φ.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (φ.apply_symm_apply u.1) }
    rw [Nat.card_congr e.symm, S.card_neighborSet_G'_inr 0]
  have : NeZero (m + 2) := ⟨by omega⟩
  let s3 : Finset (Fin (m + 2) × Fin 2) := {(w.1 - 1, w.2), (w.1 + 1, w.2), (w.1, 1 - w.2)}
  have hsub : ∀ u : Fin (m + 2) × Fin 2, P.Adj w u → u ∈ s3 := by
    rintro ⟨a, b⟩ hab
    simp only [s3, Finset.mem_insert, Finset.mem_singleton]
    rcases hab with ⟨hcyc, hb⟩ | ⟨htop, ha⟩
    · have hb' : w.2 = b := hb
      subst hb'
      change (SimpleGraph.cycleGraph (m + 2)).Adj w.1 a at hcyc
      rw [SimpleGraph.cycleGraph_adj] at hcyc
      rcases hcyc with h1 | h2
      · left
        have hsub' : w.1 - 1 = a := by
          have := eq_add_of_sub_eq' h1
          rw [this, add_sub_cancel_right]
        exact Prod.ext hsub'.symm rfl
      · right; left; exact Prod.ext (eq_add_of_sub_eq' h2) rfl
    · have ha' : w.1 = a := ha
      subst ha'
      right; right
      exact Prod.ext rfl (by
        have hne : w.2 ≠ b := htop
        have hw2 := w.2.isLt
        have hb2 := b.isLt
        apply Fin.ext
        change b.val = (1 - w.2).val
        have hne_val : w.2.val ≠ b.val := fun hv => hne (Fin.ext hv)
        have : w.2.val = 0 ∨ w.2.val = 1 := by omega
        rcases this with h0 | h1
        · have hw0 : w.2 = 0 := Fin.ext h0
          rw [hw0]; simp; omega
        · have hw1 : w.2 = 1 := Fin.ext h1
          rw [hw1]; simp; omega)
  have hle3 : Nat.card (P.neighborSet w) ≤ 3 := by
    have hle : Fintype.card (P.neighborSet w) ≤ s3.card := by
      have hsub' : Finset.univ.filter (fun u => P.Adj w u) ⊆ s3 := fun u hu =>
        hsub u (Finset.mem_filter.mp hu).2
      calc Fintype.card (P.neighborSet w)
          = (Finset.univ.filter (fun u => P.Adj w u)).card := Fintype.card_subtype _
        _ ≤ s3.card := Finset.card_le_card hsub'
    have hs3 : s3.card ≤ 3 := by
      calc s3.card ≤ ({(w.1 + 1, w.2), (w.1, 1 - w.2)} : Finset (Fin (m + 2) × Fin 2)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({(w.1, 1 - w.2)} : Finset (Fin (m + 2) × Fin 2)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    rw [Nat.card_eq_fintype_card]
    omega
  omega

private lemma G'_not_antiprism (hbig : 2 * cycleCount S.rL ≥ 210 + S.kNum) (l : ℕ) (hl : 3 ≤ l) :
    ¬ Nonempty (S.G' ≃g antiprismGraph l) := by
  rintro ⟨φ⟩
  have hcard_eq : Fintype.card S.V' = 2 * l := by
    have h1 := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_fin] at h1
    exact h1
  have hl2 : 210 ≤ 2 * l := by have := (S.card_V'_eq hbig).2; omega
  have : NeZero (2 * l) := ⟨by omega⟩
  let w : Fin (2 * l) := φ (Sum.inr (0 : ZMod S.kNum))
  let oneF : Fin (2 * l) := ⟨1, by omega⟩
  let twoF : Fin (2 * l) := ⟨2, by omega⟩
  let threeF : Fin (2 * l) := ⟨3, by omega⟩
  let x1 : Fin (2 * l) := w - oneF
  let x2 : Fin (2 * l) := w + oneF
  let x3 : Fin (2 * l) := w + twoF
  have hone_add : oneF + oneF = twoF := by
    apply Fin.ext
    change (1 + 1) % (2 * l) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have htwo_sub : twoF - oneF = oneF := sub_eq_of_eq_add hone_add.symm
  have htwo_add : twoF + oneF = threeF := by
    apply Fin.ext
    change (2 + 1) % (2 * l) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hadj_of_diff : ∀ a b : Fin (2 * l), a ≠ b → (b - a).val ≤ 2 → (antiprismGraph l).Adj a b := by
    intro a b hne hle
    unfold antiprismGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl hle⟩
  have hw_x1 : (antiprismGraph l).Adj w x1 := by
    have hd : w - x1 = oneF := sub_sub_cancel w oneF
    have hne : x1 ≠ w := fun h => by
      have : oneF = 0 := by rw [← hd, h, sub_self]
      have := congrArg Fin.val this; simp [oneF] at this
    exact (antiprismGraph l).symm.symm _ _ (hadj_of_diff x1 w hne (by rw [hd]; simp [oneF]))
  have hw_x2 : (antiprismGraph l).Adj w x2 := by
    have hd : x2 - w = oneF := add_sub_cancel_left w oneF
    have hne : w ≠ x2 := fun h => by
      have : oneF = 0 := by rw [← hd, h, sub_self]
      have := congrArg Fin.val this; simp [oneF] at this
    exact hadj_of_diff w x2 hne (by rw [hd]; simp [oneF])
  have hw_x3 : (antiprismGraph l).Adj w x3 := by
    have hd : x3 - w = twoF := add_sub_cancel_left w twoF
    have hne : w ≠ x3 := fun h => by
      have : twoF = 0 := by rw [← hd, h, sub_self]
      have := congrArg Fin.val this; simp [twoF] at this
    exact hadj_of_diff w x3 hne (by rw [hd])
  have hx1_x2 : (antiprismGraph l).Adj x1 x2 := by
    have hd : x2 - x1 = twoF := by
      dsimp only [x1, x2]; rw [← hone_add]; abel
    have hne : x1 ≠ x2 := fun h => by
      have : twoF = 0 := by rw [← hd, h, sub_self]
      have := congrArg Fin.val this; simp [twoF] at this
    exact hadj_of_diff x1 x2 hne (by rw [hd])
  have hx2_x3 : (antiprismGraph l).Adj x2 x3 := by
    have hd : x3 - x2 = oneF := by
      dsimp only [x2, x3]; rw [add_sub_add_left_eq_sub, htwo_sub]
    have hne : x2 ≠ x3 := fun h => by
      have : oneF = 0 := by rw [← hd, h, sub_self]
      have := congrArg Fin.val this; simp [oneF] at this
    exact hadj_of_diff x2 x3 hne (by rw [hd]; simp [oneF])
  have hx1_ne_x3 : x1 ≠ x3 := by
    intro h
    have hd : x3 - x1 = threeF := by
      dsimp only [x1, x3]; rw [← htwo_add]; abel
    have h0 : threeF = 0 := by rw [← hd, h, sub_self]
    have := congrArg Fin.val h0; simp [threeF] at this
  let a1 := φ.symm x1
  let a2 := φ.symm x2
  let a3 := φ.symm x3
  have ha1 : S.G'.Adj (Sum.inr 0) a1 := by
    have := φ.symm.map_adj_iff.mpr hw_x1; simpa [w, a1] using this
  have ha2 : S.G'.Adj (Sum.inr 0) a2 := by
    have := φ.symm.map_adj_iff.mpr hw_x2; simpa [w, a2] using this
  have ha3 : S.G'.Adj (Sum.inr 0) a3 := by
    have := φ.symm.map_adj_iff.mpr hw_x3; simpa [w, a3] using this
  have ha12 : S.G'.Adj a1 a2 := φ.symm.map_adj_iff.mpr hx1_x2
  have ha23 : S.G'.Adj a2 a3 := φ.symm.map_adj_iff.mpr hx2_x3
  have ha13 : a1 ≠ a3 := fun h => hx1_ne_x3 (φ.symm.injective h)
  have h10_ne : (1 : ZMod S.kNum) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  have hnbr : ∀ u : S.V', S.G'.Adj (Sum.inr 0) u →
      u = Sum.inl (⟨S.uL 0, S.inIL_uL 0⟩, false) ∨
      u = Sum.inl (⟨S.uL 1, S.inIL_uL 1⟩, false) ∨
      u = Sum.inl (⟨S.uL 1, S.inIL_uL 1⟩, true) ∨
      u = Sum.inl (⟨S.uL 2, S.inIL_uL 2⟩, true) := by
    rintro (⟨v, ⟨⟩⟩ | j) hu
    · change v.1 = S.uL 0 ∨ v.1 = S.uL (0 + 1) at hu
      rw [zero_add] at hu
      rcases hu with h | h
      · exact Or.inl (congrArg Sum.inl (Prod.ext (Subtype.ext h) rfl))
      · exact Or.inr (Or.inl (congrArg Sum.inl (Prod.ext (Subtype.ext h) rfl)))
    · change v.1 = S.uL (0 + 1) ∨ v.1 = S.uL (0 + 2) at hu
      rw [zero_add, zero_add] at hu
      rcases hu with h | h
      · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inl (Prod.ext (Subtype.ext h) rfl))))
      · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inl (Prod.ext (Subtype.ext h) rfl))))
    · exact False.elim hu
  have huniq : ∀ x y : S.V', S.G'.Adj (Sum.inr 0) x → S.G'.Adj (Sum.inr 0) y →
      S.G'.Adj x a2 → S.G'.Adj a2 y → x = y := by
    intro x y hx hy hxa hay
    have hax : S.G'.Adj a2 x := S.G'.symm.symm _ _ hxa
    rcases hnbr a2 ha2 with ha2_eq | ha2_eq | ha2_eq | ha2_eq
    · rw [ha2_eq] at hax hay
      have honly : ∀ u : S.V', S.G'.Adj (Sum.inr 0) u →
          S.G'.Adj (Sum.inl (⟨S.uL 0, S.inIL_uL 0⟩, false)) u →
          u = Sum.inl (⟨S.uL 1, S.inIL_uL 1⟩, true) := by
        intro u hu hau
        rcases hnbr u hu with rfl | rfl | rfl | rfl
        · exact False.elim (S.G'.loopless.irrefl _ hau)
        · exact False.elim (S.not_adj_uL_succ 0 (by rw [zero_add]; exact hau))
        · rfl
        · exfalso
          obtain ⟨j, hj1, hj2⟩ := hau
          have hj0 := S.uL_injective hj1
          have hj1' := S.uL_injective hj2
          subst hj0
          have : (1 : ZMod S.kNum) = 0 := by linear_combination hj1'
          exact h10_ne this
      exact (honly x hx hax).trans (honly y hy hay).symm
    · rw [ha2_eq] at hax hay
      have honly : ∀ u : S.V', S.G'.Adj (Sum.inr 0) u →
          S.G'.Adj (Sum.inl (⟨S.uL 1, S.inIL_uL 1⟩, false)) u →
          u = Sum.inl (⟨S.uL 2, S.inIL_uL 2⟩, true) := by
        intro u hu hau
        rcases hnbr u hu with rfl | rfl | rfl | rfl
        · exact False.elim (S.not_adj_uL_succ 0 (by rw [zero_add]; exact S.G.symm.symm _ _ hau))
        · exact False.elim (S.G'.loopless.irrefl _ hau)
        · exfalso
          obtain ⟨j, hj1, hj2⟩ := hau
          have hj0 := S.uL_injective hj1
          have hj1' := S.uL_injective hj2
          subst hj0
          have : (1 : ZMod S.kNum) = 0 := by linear_combination -hj1'
          exact h10_ne this
        · rfl
      exact (honly x hx hax).trans (honly y hy hay).symm
    · rw [ha2_eq] at hax hay
      have honly : ∀ u : S.V', S.G'.Adj (Sum.inr 0) u →
          S.G'.Adj (Sum.inl (⟨S.uL 1, S.inIL_uL 1⟩, true)) u →
          u = Sum.inl (⟨S.uL 0, S.inIL_uL 0⟩, false) := by
        intro u hu hau
        rcases hnbr u hu with rfl | rfl | rfl | rfl
        · rfl
        · exfalso
          obtain ⟨j, hj1, hj2⟩ := hau
          have hj0 := S.uL_injective hj1
          have hj1' := S.uL_injective hj2
          subst hj0
          have : (1 : ZMod S.kNum) = 0 := by linear_combination -hj1'
          exact h10_ne this
        · exact False.elim (S.G'.loopless.irrefl _ hau)
        · exact False.elim (S.not_adj_uL_succ 1 (by rw [show (1 : ZMod S.kNum) + 1 = 2 by ring]; exact hau))
      exact (honly x hx hax).trans (honly y hy hay).symm
    · rw [ha2_eq] at hax hay
      have honly : ∀ u : S.V', S.G'.Adj (Sum.inr 0) u →
          S.G'.Adj (Sum.inl (⟨S.uL 2, S.inIL_uL 2⟩, true)) u →
          u = Sum.inl (⟨S.uL 1, S.inIL_uL 1⟩, false) := by
        intro u hu hau
        rcases hnbr u hu with rfl | rfl | rfl | rfl
        · exfalso
          obtain ⟨j, hj1, hj2⟩ := hau
          have hj0 := S.uL_injective hj1
          have hj1' := S.uL_injective hj2
          subst hj0
          have : (1 : ZMod S.kNum) = 0 := by linear_combination hj1'
          exact h10_ne this
        · rfl
        · exact False.elim (S.not_adj_uL_succ 1
            (by rw [show (1 : ZMod S.kNum) + 1 = 2 by ring]; exact S.G.symm.symm _ _ hau))
        · exact False.elim (S.G'.loopless.irrefl _ hau)
      exact (honly x hx hax).trans (honly y hy hay).symm
  exact ha13 (huniq a1 a3 ha1 ha3 ha12 ha23)

private noncomputable def eFin : S.V' ≃ Fin (Fintype.card S.V') :=
  Fintype.equivFin S.V'

private noncomputable def GFin : SimpleGraph (Fin (Fintype.card S.V')) :=
  { Adj := fun u v => S.G'.Adj (S.eFin.symm u) (S.eFin.symm v)
    symm := ⟨fun _ _ h => S.G'.symm.symm _ _ h⟩
    loopless := ⟨fun u h => S.G'.loopless.irrefl (S.eFin.symm u) h⟩ }

private noncomputable def isoFin : S.G' ≃g S.GFin :=
  { toEquiv := S.eFin
    map_rel_iff' := by
      intro a b
      change S.G'.Adj (S.eFin.symm (S.eFin a)) (S.eFin.symm (S.eFin b)) ↔ S.G'.Adj a b
      rw [S.eFin.symm_apply_apply, S.eFin.symm_apply_apply] }

private lemma GFin_isPCC (hbig : 2 * cycleCount S.rL ≥ 210 + S.kNum) : IsPCC S.GFin := by
  let eD : S.D' ≃ S.GFin.Dart :=
    { toFun := fun x =>
        ⟨(S.eFin (S.dartToG' x).fst, S.eFin (S.dartToG' x).snd),
          by change S.G'.Adj _ _; rw [S.eFin.symm_apply_apply, S.eFin.symm_apply_apply]; exact (S.dartToG' x).adj⟩
      invFun := fun d =>
        S.dartEquiv.symm ⟨(S.eFin.symm d.fst, S.eFin.symm d.snd), d.adj⟩
      left_inv := fun x => by
        dsimp only
        have h : (⟨(S.eFin.symm (S.eFin (S.dartToG' x).fst), S.eFin.symm (S.eFin (S.dartToG' x).snd)),
            by rw [S.eFin.symm_apply_apply, S.eFin.symm_apply_apply]; exact (S.dartToG' x).adj⟩ : S.G'.Dart) =
            S.dartEquiv x :=
          SimpleGraph.Dart.ext _ (S.dartEquiv x) (Prod.ext (S.eFin.symm_apply_apply _) (S.eFin.symm_apply_apply _))
        rw [h, S.dartEquiv.symm_apply_apply]
      right_inv := fun d => by
        dsimp only
        have h : S.dartToG' (S.dartEquiv.symm ⟨(S.eFin.symm d.fst, S.eFin.symm d.snd), d.adj⟩) =
            ⟨(S.eFin.symm d.fst, S.eFin.symm d.snd), d.adj⟩ :=
          S.dartEquiv.apply_symm_apply _
        apply SimpleGraph.Dart.ext _ _
        apply Prod.ext
        · change S.eFin (S.dartToG' _).fst = d.fst; rw [h]; exact S.eFin.apply_symm_apply d.fst
        · change S.eFin (S.dartToG' _).snd = d.snd; rw [h]; exact S.eFin.apply_symm_apply d.snd }
  have heD_fst : ∀ x : S.D', (eD x).fst = S.eFin (S.dartToG' x).fst := fun _ => rfl
  have heD_symm : ∀ x : S.D', eD (S.σ' x) = (eD x).symm := by
    intro x
    apply SimpleGraph.Dart.ext _ _
    have hσ := S.dartToG'_σ' x
    apply Prod.ext
    · change S.eFin (S.dartToG' (S.σ' x)).fst = S.eFin (S.dartToG' x).snd; rw [hσ]; rfl
    · change S.eFin (S.dartToG' (S.σ' x)).snd = S.eFin (S.dartToG' x).fst; rw [hσ]; rfl
  let rFin : Equiv.Perm S.GFin.Dart := eD.permCongr S.r'
  have hrFin_apply : ∀ x : S.D', rFin (eD x) = eD (S.r' x) := fun x => by
    simp [rFin]
  have hpFin_apply : ∀ x : S.D', faceSuccessor rFin (eD x) = eD (S.p' x) := fun x => by
    change rFin (eD x).symm = eD (S.r' (S.σ' x))
    rw [← heD_symm x, hrFin_apply]
  have hrFin_sc : ∀ x y : S.D', rFin.SameCycle (eD x) (eD y) ↔ S.r'.SameCycle x y := by
    have hpow : ∀ (n : ℕ) (x : S.D'), (rFin ^ n) (eD x) = eD ((S.r' ^ n) x) := by
      intro n x; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hrFin_apply, pow_succ', Equiv.Perm.mul_apply]
    intro x y
    simp only [sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, eD.injective ((hpow n x).symm.trans hn)⟩,
      fun ⟨n, hn⟩ => ⟨n, (hpow n x).trans (congrArg eD hn)⟩⟩
  have hpFin_sc : ∀ x y : S.D', (faceSuccessor rFin).SameCycle (eD x) (eD y) ↔ S.p'.SameCycle x y := by
    have hpow : ∀ (n : ℕ) (x : S.D'), ((faceSuccessor rFin) ^ n) (eD x) = eD ((S.p' ^ n) x) := by
      intro n x; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hpFin_apply, pow_succ', Equiv.Perm.mul_apply]
    intro x y
    simp only [sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, eD.injective ((hpow n x).symm.trans hn)⟩,
      fun ⟨n, hn⟩ => ⟨n, (hpow n x).trans (congrArg eD hn)⟩⟩
  have hfaceSize_eq : ∀ x : S.D', faceSize rFin (eD x) = orbSize S.p' x := by
    intro x
    unfold faceSize orbSize
    apply Nat.card_congr
    exact
      { toFun := fun d => ⟨eD.symm d.1, (hpFin_sc x (eD.symm d.1)).mp (by simpa using d.2)⟩
        invFun := fun y => ⟨eD y.1, (hpFin_sc x y.1).mpr y.2⟩
        left_inv := fun d => Subtype.ext (eD.apply_symm_apply d.1)
        right_inv := fun y => Subtype.ext (eD.symm_apply_apply y.1) }
  have hconn : S.GFin.Connected := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := S.G'_connected (S.eFin.symm u) (S.eFin.symm v)
    have hwalk : ∀ {a b : S.V'}, S.G'.Walk a b → S.GFin.Reachable (S.eFin a) (S.eFin b) := by
      intro a b wk
      induction wk with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih =>
        exact (S.isoFin.map_adj_iff.mpr hadj).reachable.trans ih
    simpa only [Equiv.apply_symm_apply] using hwalk w
  have hdeg_iso : ∀ v : Fin (Fintype.card S.V'),
      Nat.card (S.GFin.neighborSet v) = Nat.card (S.G'.neighborSet (S.eFin.symm v)) := by
    intro v
    apply Nat.card_congr
    exact
      { toFun := fun u => ⟨S.eFin.symm u.1, u.2⟩
        invFun := fun u => ⟨S.eFin u.1, by
          change S.G'.Adj (S.eFin.symm v) (S.eFin.symm (S.eFin u.1))
          rw [S.eFin.symm_apply_apply]; exact u.2⟩
        left_inv := fun u => Subtype.ext (S.eFin.apply_symm_apply u.1)
        right_inv := fun u => Subtype.ext (S.eFin.symm_apply_apply u.1) }
  refine ⟨hconn, fun v => by rw [hdeg_iso]; exact S.G'_min_deg _, ?_, rFin, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact ⟨fun ⟨ψ⟩ => S.G'_not_prism l hl ⟨S.isoFin.trans ψ⟩,
      fun ⟨ψ⟩ => S.G'_not_antiprism hbig l hl ⟨S.isoFin.trans ψ⟩⟩
  · intro d1 d2
    obtain ⟨x1, rfl⟩ := eD.surjective d1
    obtain ⟨x2, rfl⟩ := eD.surjective d2
    rw [hrFin_sc, S.r'_sameCycle_iff, heD_fst, heD_fst]
    exact S.eFin.injective.eq_iff.symm
  · have hfaces : Nat.card (Quot (faceSuccessor rFin).SameCycle) = cycleCount S.p' := by
      unfold cycleCount
      apply Nat.card_congr
      exact
        { toFun := Quot.lift (fun d => Quot.mk S.p'.SameCycle (eD.symm d)) (fun d1 d2 h =>
            Quot.sound ((hpFin_sc _ _).mp (by simpa using h)))
          invFun := Quot.lift (fun x => Quot.mk (faceSuccessor rFin).SameCycle (eD x))
            (fun x1 x2 h => Quot.sound ((hpFin_sc x1 x2).mpr h))
          left_inv := fun q => Quot.inductionOn q fun d => by simp
          right_inv := fun q => Quot.inductionOn q fun x => by simp }
    have hedges : Nat.card S.GFin.edgeSet = cycleCount S.σ' := by
      let σFin : Equiv.Perm S.GFin.Dart :=
        ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
          SimpleGraph.Dart.symm_involutive, SimpleGraph.Dart.symm_involutive⟩
      have hcard_e : cycleCount σFin = Nat.card S.GFin.edgeSet := by
        unfold cycleCount
        apply Nat.card_congr
        exact
          { toFun := Quot.lift (fun d => ⟨s(d.fst, d.snd), d.adj⟩) (by
              intro a b hab
              obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hab
              clear hab
              have hpow : ∀ n : ℕ, (σFin ^ n) a = if n % 2 = 0 then a else a.symm := by
                intro n; induction n with
                | zero => simp
                | succ n ih =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih]
                  by_cases h0 : n % 2 = 0
                  · rw [if_pos h0, if_neg (by omega)]; rfl
                  · rw [if_neg h0, if_pos (by omega)]; exact SimpleGraph.Dart.symm_symm a
              rw [hpow k]; split_ifs
              · rfl
              · exact Subtype.ext Sym2.eq_swap)
            invFun := fun ed =>
              Quot.mk σFin.SameCycle ⟨(ed.1.out.1, ed.1.out.2), by
                have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
                have hed : s(ed.1.out.1, ed.1.out.2) ∈ S.GFin.edgeSet := hout.symm ▸ ed.2
                exact hed⟩
            left_inv := fun q => Quot.inductionOn q fun d => by
              dsimp only
              have hout : s(s(d.fst, d.snd).out.1, s(d.fst, d.snd).out.2) = s(d.fst, d.snd) :=
                Quot.out_eq s(d.fst, d.snd)
              rw [Sym2.eq_iff] at hout
              rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · congr 1; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
              · have hsymm : (⟨(s(d.fst, d.snd).out.1, s(d.fst, d.snd).out.2),
                    by rw [h1, h2]; exact d.symm.adj⟩ : S.GFin.Dart) = d.symm :=
                  SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
                exact (congrArg (Quot.mk σFin.SameCycle) hsymm).trans
                  (Quot.sound (⟨1, rfl⟩ : σFin.SameCycle d d.symm)).symm
            right_inv := fun ⟨ed, _⟩ => Subtype.ext (Quot.out_eq ed) }
      have hcard_d : Fintype.card S.GFin.Dart = 2 * cycleCount σFin :=
        card_eq_two_mul_cycleCount_of_fpf_invol
          (fun d => SimpleGraph.Dart.symm_symm d) (fun d => SimpleGraph.Dart.symm_ne d)
      have hinv' : ∀ x : S.D', S.σ' (S.σ' x) = x := by
        rintro (⟨a, b⟩ | ⟨j, b⟩)
        · exact congrArg Sum.inl (Prod.ext (Subtype.ext (S.σCut_invol a.1)) rfl)
        · cases b <;> rfl
      have hne' : ∀ x : S.D', S.σ' x ≠ x := by
        rintro (⟨a, b⟩ | ⟨j, b⟩) h
        · exact S.σCut_ne a.1 (congrArg (fun d : S.DLeft => d.1) (congrArg Prod.fst (Sum.inl.inj h)))
        · cases b <;> cases h
      have hcard_d' : Fintype.card S.D' = 2 * cycleCount S.σ' :=
        card_eq_two_mul_cycleCount_of_fpf_invol hinv' hne'
      have heq_d : Fintype.card S.D' = Fintype.card S.GFin.Dart := Fintype.card_congr eD
      omega
    rw [hfaces, hedges]
    exact S.euler_G'
  · intro d
    obtain ⟨x, rfl⟩ := eD.surjective d
    rw [hfaceSize_eq x]
    exact S.orbSize_p'_ge_three x
  · intro v
    unfold curvature
    rw [hdeg_iso v, S.card_neighborSet_G' (S.eFin.symm v)]
    let evD : {x : S.D' // (S.dartToG' x).fst = S.eFin.symm v} ≃ {d : S.GFin.Dart // d.fst = v} :=
      { toFun := fun x => ⟨eD x.1, by rw [heD_fst, x.2, S.eFin.apply_symm_apply]⟩
        invFun := fun d => ⟨eD.symm d.1, by
          have h1 := heD_fst (eD.symm d.1)
          rw [eD.apply_symm_apply] at h1
          apply S.eFin.injective
          rw [← h1, d.2, S.eFin.apply_symm_apply]⟩
        left_inv := fun x => Subtype.ext (eD.symm_apply_apply x.1)
        right_inv := fun d => Subtype.ext (eD.apply_symm_apply d.1) }
    have hsum : ∑ d ∈ Finset.univ.filter (fun d : S.GFin.Dart => d.fst = v), (faceSize rFin d : ℚ)⁻¹ =
        ∑ x ∈ Finset.univ.filter (fun x : S.D' => (S.dartToG' x).fst = S.eFin.symm v),
          (orbSize S.p' x : ℚ)⁻¹ :=
      sum_filter_eq_of_equiv evD (fun x => (orbSize S.p' x : ℚ)⁻¹)
        (fun d => (faceSize rFin d : ℚ)⁻¹) (fun x => by
          change (faceSize rFin (eD x.1) : ℚ)⁻¹ = (orbSize S.p' x.1 : ℚ)⁻¹
          rw [hfaceSize_eq x.1])
    rw [hsum]
    exact S.curvature_D'_pos (S.eFin.symm v)

private lemma solve (S0 : Setup) : ∃ m ≥ 210, ∃ G' : SimpleGraph (Fin m), IsPCC G' := by
  obtain ⟨S, hbig⟩ := S0.exists_larger_side
  exact ⟨Fintype.card S.V', (S.card_V'_eq hbig).2, S.GFin, S.GFin_isPCC hbig⟩

end Setup

end DoubleMap

end PosCurvDouble

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1.H3 := by
  intro G hPCC r hr heuler hf3 hcurv vec p move marked hx
  obtain ⟨x, hx⟩ := hx
  let S0 : PosCurvDouble.Setup :=
    { G := G
      hPCC := hPCC
      r := r
      hr := hr
      heuler := heuler
      hf3 := hf3
      hcurv := hcurv
      x := x
      hx := fun d hd => by
        have h1 := hx d (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hd)
        exact ⟨h1.1, h1.2.1, fun e he => h1.2.2 e (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact he)⟩ }
  exact S0.solve
