import OMAStatements.S_mo_480631

/-!
Credit: @bigdegenenergy

The one-generator stratum has an explicit maximum: a finite cyclic presentation
must have a relator with nonzero exponent sum, and the order divides that sum.
The word consisting of `n` positive letters attains the bound at positive `n`.
The remaining strata are split by solvability. In each of them the sentinel `1`
handles empty strata and is already realized by the empty presentation.
-/

namespace OMA.R_mo_480631_R1

/-- The exact maximum for presentations with at most one generator. -/
def H1 : Prop :=
  ∀ n : ℕ, IsGreatest {d : ℕ | ∃ (k : ℕ) (R : List (List (Fin k × Bool))),
    k ≤ 1 ∧ (R.map List.length).sum ≤ n ∧
    let G := PresentedGroup (FreeGroup.mk '' {r | r ∈ R})
    Finite G ∧ Nat.card G = d} (max 1 n)

/-- Computable padded maxima for finite solvable groups with at least two generators
in the given presentation (not necessarily a minimal generating set). -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧
    ∀ n : ℕ, IsGreatest {d : ℕ | d = 1 ∨
      ∃ (k : ℕ) (R : List (List (Fin k × Bool))),
        2 ≤ k ∧ (R.map List.length).sum ≤ n ∧
        let G := PresentedGroup (FreeGroup.mk '' {r | r ∈ R})
        Finite G ∧ IsSolvable G ∧ Nat.card G = d} (f n)

/-- Computable padded maxima for finite nonsolvable groups with at least two
generators in the given presentation. -/
def H3 : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧
    ∀ n : ℕ, IsGreatest {d : ℕ | d = 1 ∨
      ∃ (k : ℕ) (R : List (List (Fin k × Bool))),
        2 ≤ k ∧ (R.map List.length).sum ≤ n ∧
        let G := PresentedGroup (FreeGroup.mk '' {r | r ∈ R})
        Finite G ∧ ¬ IsSolvable G ∧ Nat.card G = d} (f n)

lemma constant_lift_word {A G : Type*} [Group G] (g : G) (w : List (A × Bool)) :
    FreeGroup.lift (fun _ : A => g) (FreeGroup.mk w) =
      g ^ (w.map (fun a => if a.2 then (1 : ℤ) else -1)).sum := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨a, b⟩
    cases b <;> simp [ih, zpow_add]

private lemma abs_exponent_le_length {A : Type*} (w : List (A × Bool)) :
    (w.map (fun a : A × Bool => if a.2 then (1 : ℤ) else -1)).sum.natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine (Int.natAbs_add_le _ _).trans ?_
    have h : (if a.2 then (1 : ℤ) else -1).natAbs = 1 := by
      rcases a with ⟨a, b⟩
      cases b <;> norm_num
    rw [h]
    omega

private lemma one_generator_card (S : Set (FreeGroup (Fin 1))) :
    orderOf (PresentedGroup.of (rels := S) 0) = Nat.card (PresentedGroup S) := by
  apply orderOf_eq_card_of_zpowers_eq_top
  apply top_unique
  rw [← PresentedGroup.closure_range_of S]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  rw [show i = 0 from Subsingleton.elim _ _]
  exact Subgroup.mem_zpowers _

private lemma no_generator_subsingleton (S : Set (FreeGroup (Fin 0))) :
    Subsingleton (PresentedGroup S) :=
  (PresentedGroup.mk_surjective S).subsingleton

private lemma empty_presentation :
    Finite (PresentedGroup (FreeGroup.mk '' {r : List (Fin 0 × Bool) | r ∈ ([] : List _)})) ∧
    Nat.card (PresentedGroup (FreeGroup.mk '' {r : List (Fin 0 × Bool) | r ∈ ([] : List _)})) = 1 := by
  letI := no_generator_subsingleton (FreeGroup.mk '' {r : List (Fin 0 × Bool) | r ∈ ([] : List _)})
  exact ⟨inferInstance, Nat.card_unique⟩

private lemma order_one_mem (n : ℕ) : 1 ∈ OMA.S_mo_480631.orders n := by
  exact ⟨0, [], Nat.zero_le n, empty_presentation⟩

private lemma one_generator_bound (R : List (List (Fin 1 × Bool))) :
    let S := FreeGroup.mk '' {r | r ∈ R}
    Finite (PresentedGroup S) → Nat.card (PresentedGroup S) ≤ (R.map List.length).sum := by
  classical
  dsimp only
  let S := FreeGroup.mk '' {r | r ∈ R}
  let g : PresentedGroup S := PresentedGroup.of 0
  let e := fun w : List (Fin 1 × Bool) =>
    (w.map (fun a => if a.2 then (1 : ℤ) else -1)).sum
  intro hfin
  letI : Finite (PresentedGroup S) := hfin
  obtain ⟨w, hw, he⟩ : ∃ w ∈ R, e w ≠ 0 := by
    by_contra! hall
    have hkill : ∀ r ∈ S,
        FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
      rintro _ ⟨w, hw, rfl⟩
      rw [constant_lift_word]
      change Multiplicative.ofAdd (1 : ℤ) ^ e w = 1
      rw [hall w hw, zpow_zero]
    let q := PresentedGroup.toGroup hkill
    have hq : q g = Multiplicative.ofAdd (1 : ℤ) := PresentedGroup.toGroup.of hkill
    have ht := q.isOfFinOrder (isOfFinOrder_of_finite g)
    rw [hq, isOfFinOrder_iff_eq_one] at ht
    have hz : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd ht
    exact one_ne_zero hz
  have word_image : PresentedGroup.mk S (FreeGroup.mk w) = g ^ e w := by
    have hgen : (fun _ : Fin 1 => FreeGroup.of (0 : Fin 1)) = FreeGroup.of := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
    have h := constant_lift_word (FreeGroup.of (0 : Fin 1)) w
    rw [hgen, FreeGroup.lift_of_apply] at h
    rw [h, map_zpow]
    rfl
  have hpow : g ^ e w = 1 :=
    word_image.symm.trans (PresentedGroup.one_of_mem (show FreeGroup.mk w ∈ S from ⟨w, hw, rfl⟩))
  have hd := Int.natAbs_dvd_natAbs.mpr (orderOf_dvd_iff_zpow_eq_one.mpr hpow)
  rw [Int.natAbs_natCast] at hd
  calc
    Nat.card (PresentedGroup S) = orderOf g := (one_generator_card S).symm
    _ ≤ (e w).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr he) hd
    _ ≤ w.length := abs_exponent_le_length w
    _ ≤ (R.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hw)

private lemma cyclic_presentation (n : ℕ) (hn : 0 < n) :
    ∃ R : List (List (Fin 1 × Bool)), (R.map List.length).sum ≤ n ∧
      let G := PresentedGroup (FreeGroup.mk '' {r | r ∈ R})
      Finite G ∧ Nat.card G = n := by
  let w := List.replicate n ((0 : Fin 1), true)
  let S := FreeGroup.mk '' {r | r ∈ [w]}
  let g : PresentedGroup S := PresentedGroup.of 0
  have he : (w.map (fun a => if a.2 then (1 : ℤ) else -1)).sum = (n : ℤ) := by
    simp [w, List.sum_replicate]
  have hw : FreeGroup.mk w = FreeGroup.of (0 : Fin 1) ^ n := by
    have hgen : (fun _ : Fin 1 => FreeGroup.of (0 : Fin 1)) = FreeGroup.of := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
    have h := constant_lift_word (FreeGroup.of (0 : Fin 1)) w
    simpa only [hgen, FreeGroup.lift_of_apply, he, zpow_natCast] using h
  have hrel := PresentedGroup.one_of_mem (show FreeGroup.mk w ∈ S from
    ⟨w, List.mem_singleton_self w, rfl⟩)
  rw [hw, map_pow] at hrel
  have hd₁ : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hrel
  have hkill : ∀ r ∈ S,
      FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ZMod n)) r = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    change v ∈ [w] at hv
    rw [List.mem_singleton.mp hv, constant_lift_word, he, zpow_natCast]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  let q := PresentedGroup.toGroup hkill
  have hq : q g = Multiplicative.ofAdd (1 : ZMod n) := PresentedGroup.toGroup.of hkill
  have hd₂ := orderOf_map_dvd q g
  rw [hq, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hd₂
  have hc : Nat.card (PresentedGroup S) = n :=
    (one_generator_card S).symm.trans (Nat.dvd_antisymm hd₁ hd₂)
  exact ⟨[w], by simp [w], Nat.finite_of_card_ne_zero (hc.trans_ne hn.ne'), hc⟩

/-- The only hypothesis proved here. -/
lemma one_generator_max : H1 := by
  intro n
  constructor
  · by_cases hn : n = 0
    · subst n
      exact ⟨0, [], Nat.zero_le _, Nat.zero_le _, empty_presentation⟩
    · have hp : 0 < n := Nat.pos_of_ne_zero hn
      have hm : max 1 n = n := max_eq_right hp
      obtain ⟨R, hlen, hR⟩ := cyclic_presentation n hp
      rw [hm]
      exact ⟨1, R, le_rfl, hlen, hR⟩
  · rintro d ⟨k, R, hk, hlen, hfin, rfl⟩
    rcases k with _ | k
    · letI := no_generator_subsingleton (FreeGroup.mk '' {r | r ∈ R})
      rw [Nat.card_unique]
      exact le_max_left _ _
    · have h : k = 0 := by omega
      subst k
      exact ((one_generator_bound R hfin).trans hlen).trans (le_max_right _ _)

private lemma computable_max {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n => max (f n) (g n)) :=
  Primrec.nat_max.to_comp.comp hf hg

private lemma max_mem {s : Set ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) : max a b ∈ s := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using hb
  · simpa only [max_eq_left h] using ha

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_480631.main := by
  classical
  intro h₁ h₂ h₃
  obtain ⟨f, hf, hs⟩ := h₂
  obtain ⟨g, hg, ht⟩ := h₃
  refine ⟨fun n => max (max 1 n) (max (f n) (g n)),
    computable_max (computable_max (Computable.const 1) Computable.id) (computable_max hf hg), ?_⟩
  intro n
  constructor
  · apply max_mem
    · obtain ⟨k, R, _, hlen, hfin, hc⟩ := (h₁ n).1
      exact ⟨k, R, hlen, hfin, hc⟩
    · apply max_mem
      · rcases (hs n).1 with h | ⟨k, R, _, hlen, hfin, _, hc⟩
        · rw [h]
          exact order_one_mem n
        · exact ⟨k, R, hlen, hfin, hc⟩
      · rcases (ht n).1 with h | ⟨k, R, _, hlen, hfin, _, hc⟩
        · rw [h]
          exact order_one_mem n
        · exact ⟨k, R, hlen, hfin, hc⟩
  · rintro d ⟨k, R, hlen, hfin, hc⟩
    by_cases hk : k ≤ 1
    · exact ((h₁ n).2 ⟨k, R, hk, hlen, hfin, hc⟩).trans (le_max_left _ _)
    · have hk' : 2 ≤ k := by omega
      by_cases hsol : IsSolvable (PresentedGroup (FreeGroup.mk '' {r | r ∈ R}))
      · exact ((hs n).2 (Or.inr ⟨k, R, hk', hlen, hfin, hsol, hc⟩)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact ((ht n).2 (Or.inr ⟨k, R, hk', hlen, hfin, hsol, hc⟩)).trans
          ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_mo_480631_R1
