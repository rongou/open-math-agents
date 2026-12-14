import OMAReductions.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1

/-! Separator colorings for two star forests. The forest, separator counting, and blue
cover lemmas come from the merged reductions/Erdos561.erdos_561.R1.H2.R2.lean (Apache-2.0). -/

open Finset SimpleGraph
open private forest fibre avoiding hit_card spoke_adj forest_neighbor without blue_cover copy_budget
  from OMAReductions.R_Erdos561_erdos_561_R1_H2_R2

private theorem largeSeparator {V C : Type} [Fintype V] [Fintype C] {s t : ℕ}
    (G : SimpleGraph V) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (ht : 1 ≤ t) (hn : ∀ i, 2 ≤ n i) (hm : ∀ j, 1 ≤ m j)
    (S : Set V) (f : (Sᶜ : Set V) → C)
    (hf : ∀ u v : (Sᶜ : Set V), G.Adj u v → f u = f v)
    (hb : S.ncard + (∑ c, (fibre f c).ncard / 2) < s + t - 1)
    (hS : t - 1 ≤ S.ncard) : avoiding G n m := by
  classical
  obtain ⟨B, hBS, hBc⟩ := exists_subset_card_eq (s := S.toFinset)
    (n := t - 1) (by rwa [← Set.ncard_eq_toFinset_card'])
  apply blue_cover G m hm B (by omega)
  rintro ⟨e⟩
  let I := univ.filter (fun i : Fin s => ∀ a : Fin (n i + 1), e ⟨i, a⟩ ∉ S)
  let g : (forest n).Copy G :=
    ⟨⟨e, by intro x y h; exact (e.toHom.map_adj h).1⟩, e.injective⟩
  have hc := copy_budget G n S f hf g I (fun i hi => (mem_filter.mp hi).2)
  have hI : I.card ≤ ∑ i ∈ I, (n i + 1) / 2 := by
    calc
      I.card = ∑ _i ∈ I, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by have := hn i; omega
  have hhit : (univ \ I).card ≤ (S.toFinset \ B).card := by
    apply hit_card n e.injective
    intro i hi
    have h := (mem_sdiff.mp hi).2
    simp only [I, mem_filter, mem_univ, true_and, not_forall, not_not] at h
    obtain ⟨a, ha⟩ := h
    obtain ⟨v, hv⟩ := forest_neighbor (fun j => Nat.le_trans (by decide : 1 ≤ 2) (hn j))
      (⟨i, a⟩ : Σ j, Fin (n j + 1))
    exact ⟨a, mem_sdiff.mpr ⟨Set.mem_toFinset.mpr ha, (e.toHom.map_adj hv).2.1⟩⟩
  rw [card_sdiff_of_subset hBS, hBc, ← Set.ncard_eq_toFinset_card'] at hhit
  have htot := card_sdiff_add_card_eq_card (subset_univ I)
  simp only [card_univ, Fintype.card_fin] at htot
  omega

-- Count stars by charging one vertex to the hub set or d vertices to a single class.
private theorem packingBound {V C : Type} [Fintype C] {s d : ℕ}
    (n : Fin s → ℕ) (e : (Σ i, Fin (n i + 1)) → V) (he : Function.Injective e)
    (hub : Finset V) (A : Finset C) (T : C → Finset V) (hd : 0 < d)
    (cut : ∀ i, Fin d → Fin (n i + 1)) (hinj : ∀ i, Function.Injective (cut i))
    (place : ∀ i, (∀ a, e ⟨i, a⟩ ∉ hub) →
      ∃ c ∈ A, ∀ k, e ⟨i, cut i k⟩ ∈ T c) :
    s ≤ hub.card + ∑ c ∈ A, (T c).card / d := by
  classical
  let I := univ.filter (fun i : Fin s => ∀ a : Fin (n i + 1), e ⟨i, a⟩ ∉ hub)
  have hhit : (univ \ I).card ≤ hub.card := by
    apply hit_card n he
    intro i hi
    simpa [I] using (mem_sdiff.mp hi).2
  choose label hA hT using fun i : I => place i ((mem_filter.mp i.2).2)
  let J (c : C) := univ.filter (fun i : I => label i = c)
  have hJ (c : C) : (J c).card ≤ (T c).card / d := by
    let g (p : J c × Fin d) : T c :=
      ⟨e ⟨p.1.val.val, cut _ p.2⟩, by
        have h := hT p.1.val p.2
        rwa [show label p.1.val = c from (mem_filter.mp p.1.2).2] at h⟩
    have hg : Function.Injective g := by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have eqv := he (congrArg Subtype.val h)
      obtain rfl : i = j := Subtype.ext (Subtype.ext (congrArg Sigma.fst eqv))
      exact Prod.ext rfl (hinj _ (Sigma.mk.inj_iff.mp eqv).2.eq)
    apply (Nat.le_div_iff_mul_le hd).mpr
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective g hg
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset I)) (t := A)
    (f := label) (fun i _ => hA i)
  change _ = ∑ c ∈ A, (J c).card at hsum
  simp only [card_univ, Fintype.card_coe] at hsum
  have hI := hsum.le.trans (sum_le_sum (fun c _ => hJ c))
  have htot := card_sdiff_add_card_eq_card (subset_univ I)
  simp only [card_univ, Fintype.card_fin] at htot
  omega

theorem OMA.solution : OMA.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ s t hs ht n m hn hm G hex
  obtain ⟨S, C, iC, dC, f, hf, hb, hS | ha⟩ := hex
  · exact largeSeparator G n m ht hn hm S f hf hb hS
  · obtain ⟨a, A, b, ha, han, hbc, hblue, hred⟩ := ha
    let T (c : C) := (fibre f c).toFinset.image Subtype.val
    have hcard (c : C) : (T c).card = (fibre f c).ncard := by
      dsimp only [T]
      rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
    have hmem {x : V} {c : C} : x ∈ T c ↔ ∃ h : x ∉ S, f ⟨x, h⟩ = c := by
      constructor
      · intro hx
        obtain ⟨⟨y, hy⟩, hc, rfl⟩ := mem_image.mp hx
        exact ⟨hy, (Set.mem_toFinset.mp hc : _ ∈ fibre f c)⟩
      · rintro ⟨h, he⟩
        exact mem_image.mpr ⟨⟨x, h⟩, Set.mem_toFinset.mpr he, rfl⟩
    have uniq {x : V} {c c' : C} (hx : x ∈ T c) (hx' : x ∈ T c') : c = c' := by
      obtain ⟨_, h⟩ := hmem.mp hx
      obtain ⟨_, h'⟩ := hmem.mp hx'
      exact h.symm.trans h'
    choose B hB hcB using fun c => exists_subset_card_eq (s := T c)
      (n := min (b c) (T c).card) (min_le_right ..)
    have hcBA (c : C) (hc : c ∈ A) : (B c).card = b c := by
      rw [hcB, hcard, min_eq_left (hbc c hc)]
    let K (c : C) := T c \ B c
    let hub := S.toFinset ∪ A.biUnion B
    have hhub : hub.card ≤ S.ncard + ∑ c ∈ A, b c := by
      calc
        _ ≤ S.toFinset.card + (A.biUnion B).card := card_union_le ..
        _ ≤ _ := by
          rw [← Set.ncard_eq_toFinset_card', ← sum_congr rfl hcBA]
          exact Nat.add_le_add_left card_biUnion_le _
    let red : SimpleGraph V := {
      Adj := fun x y => G.Adj x y ∧ ∃ c ∈ A, x ∈ K c ∧ y ∈ K c
      symm := ⟨by
        rintro x y ⟨h, c, hc, hx, hy⟩
        exact ⟨h.symm, c, hc, hy, hx⟩⟩
      loopless := ⟨fun x h => G.irrefl h.1⟩ }
    refine ⟨red, fun _ _ h => h.1, ?_, ?_⟩
    · rintro ⟨e⟩
      let cut (i : Fin s) := Fin.castLE (Nat.succ_le_succ (han i))
      have hp := packingBound n e e.injective ∅ A K (Nat.succ_pos a) cut
        (fun _ => Fin.castLE_injective _) (by
          intro i _
          let z : Fin (n i) := ⟨0, by have := hn i; omega⟩
          obtain ⟨_, c, hc, hx, _⟩ := e.toHom.map_adj (spoke_adj n i z)
          refine ⟨c, hc, fun k => ?_⟩
          generalize cut i k = u
          induction u using Fin.cases with
          | zero => exact hx
          | succ u =>
            obtain ⟨_, c', _, hx', hy⟩ := e.toHom.map_adj (spoke_adj n i u)
            exact uniq (mem_sdiff.mp hx').1 (mem_sdiff.mp hx).1 ▸ hy)
      have hk (c : C) (hc : c ∈ A) : (K c).card / (a+1) =
          ((fibre f c).ncard - b c) / (a+1) := by
        dsimp only [K]
        rw [card_sdiff_of_subset (hB c), hcBA c hc, hcard]
      rw [card_empty, zero_add, sum_congr rfl hk] at hp
      omega
    · rintro ⟨e⟩
      let cut (i : Fin t) := Fin.castLE (Nat.succ_le_succ (hm i))
      have hp := packingBound m e e.injective hub (univ \ A) T (by decide : 0 < 2) cut
        (fun _ => Fin.castLE_injective _) (by
          intro i hmiss
          have hout (u : Fin (m i + 1)) : e ⟨i, u⟩ ∉ S := fun h =>
            hmiss u (mem_union_left _ (Set.mem_toFinset.mpr h))
          let z : Fin (m i) := ⟨0, hm i⟩
          let c := f ⟨e ⟨i, 0⟩, hout 0⟩
          have edge := e.toHom.map_adj (spoke_adj m i z)
          have h₀ : e ⟨i, 0⟩ ∈ T c := hmem.mpr ⟨_, rfl⟩
          have h₁ : e ⟨i, z.succ⟩ ∈ T c :=
            hmem.mpr ⟨hout _, (hf ⟨_, hout 0⟩ ⟨_, hout _⟩ edge.1).symm⟩
          have hc : c ∉ A := by
            intro h
            have havoid (u : Fin (m i + 1)) : e ⟨i, u⟩ ∉ B c := fun hB' =>
              hmiss u (mem_union_right _ (mem_biUnion.mpr ⟨c, h, hB'⟩))
            exact edge.2 ⟨edge.1, c, h, mem_sdiff.mpr ⟨h₀, havoid _⟩,
              mem_sdiff.mpr ⟨h₁, havoid _⟩⟩
          refine ⟨c, mem_sdiff.mpr ⟨mem_univ _, hc⟩, fun k => ?_⟩
          fin_cases k
          · exact h₀
          · exact h₁)
      simp only [hcard] at hp
      omega
