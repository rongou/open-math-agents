import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Logic.Relation

/-!
# Complete Analytic Proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3`

Closes the `n = 13`, `55 ≤ L.card`, `4 ≤ |L_{≥3}| ≤ 5`, `b_max ≤ 6`, `12 ≤ |⋃ L_{≥3}|` leaf
completely using Fournier's edge-coloring theorem (`E19FournierProofLocal`), a 15-line matching-covering
lemma, the universal zero-diagonal transport lemma (`exists_offdiag_transport`), and explicit
canonical matching tables for the 7 rigid sunflower / `K_5` configurations:

1. **`color_of_large_block`**: closes all `m + 1 ≤ b_max` (`m = 4, b_max ∈ {5, 6}` and `m = 5, b_max = 6`).
2. **`color_of_le_two_coloring`**: closes all `≤ 2`-colorable `L_{≥3}` (including `m = 4, (3,3,3,3)`).
3. **`color_of_three_coloring`**: closes all `3`-colorable `L_{≥3}` (`m ∈ {4, 5}, b_max ≤ 5`) via
   1 call to `exists_offdiag_transport` + `color_of_hit_schedule`.
4. **`color_of_four_coloring_k4`**: closes all `4`-colorable `K_4`-containing `L_{≥3}` (`m = 4` and
   `m = 5, b_max ≤ 5`, excluding the unique `(3,3,3,3,3)` 4-sunflower + disjoint triple) via
   2 calls to `exists_offdiag_transport` + `color_of_hit_schedule`.
5. **Explicit canonical matchings**: closes the 7 rigid exceptions (3 five-sunflowers, 3 `K_5`
   4-sunflower+transversal spaces, and 1 `(3,3,3,3,3)` 4-sunflower+disjoint-triple space).
-/

section

namespace E19FournierProofLocal

open Finset
open scoped Classical

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapOpt_inj {C : ℕ} (α β : Fin C) :
    Function.Injective (fun o : Option (Fin C) =>
      match o with
      | none => none
      | some γ => some (if γ = α then β else if γ = β then α else γ)) := by
  rintro (a | a) (b | b) h
  · rfl
  · cases h
  · cases h
  · congr 1
    have h1 := Option.some.inj h
    by_cases ha1 : a = α <;> by_cases ha2 : a = β <;>
      by_cases hb1 : b = α <;> by_cases hb2 : b = β <;> simp_all

/-- Shifting a Vizing fan `f : Fin (k + 1) → Fin n` centered at `u` when `β` is free at both `u`
and `f (Fin.last k)` extends a proper coloring of `E'` to `insert {u, v₀} E'`. -/
private lemma vizing_shift_fan {n C : ℕ} (E' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (hnot : ({u, v₀} : Finset (Fin n)) ∉ E')
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀)
    (hfinj : Function.Injective f)
    (hfne : ∀ i : Fin (k + 1), f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C)
    (hβu : ∀ z, col u z ≠ some β)
    (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  have hcol_self : ∀ x, col x x = none := by
    intro x
    by_contra hne
    have hs : (col x x).isSome := Option.isSome_iff_ne_none.mpr hne
    have hmem : ({x, x} : Finset (Fin n)) ∈ E' := (hsupp x x).mp hs
    have hc := h2 _ hmem
    simp at hc
  let col' : Fin n → Fin n → Option (Fin C) := fun x y =>
    if h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i then
      let i := h1.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else if h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i then
      let i := h2.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else col x y
  have hcol'_uf : ∀ i : Fin (k + 1),
      col' u (f i) = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_pos h1]
    have hch : h1.2.choose = i := hfinj h1.2.choose_spec.symm
    simp only [hch]
  have hcol'_fu : ∀ i : Fin (k + 1),
      col' (f i) u = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : ¬ (f i = u ∧ ∃ j : Fin (k + 1), u = f j) := fun h => hfne i h.1
    have h2 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_neg h1, dif_pos h2]
    have hch : h2.2.choose = i := hfinj h2.2.choose_spec.symm
    simp only [hch]
  have hcol'_other : ∀ x y, ¬ (x = u ∧ ∃ i : Fin (k + 1), y = f i) →
      ¬ (y = u ∧ ∃ i : Fin (k + 1), x = f i) → col' x y = col x y := by
    intro x y h1 h2
    dsimp only [col']
    rw [dif_neg h1, dif_neg h2]
  have hsymm' : ∀ x y, col' x y = col' y x := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i, hcol'_fu i]
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i, hcol'_uf i]
      · rw [hcol'_other x y h1 h2, hcol'_other y x h2 h1, hsymm]
  have hfan_some : ∀ i : Fin k, (col u (f i.succ)).isSome := by
    intro i; obtain ⟨γ, hγ, _⟩ := hfan i; rw [hγ]; rfl
  have hfan_mem : ∀ i : Fin (k + 1), 0 < i.val → ({u, f i} : Finset (Fin n)) ∈ E' := by
    intro i hi
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rw [← hsupp u (f i), ← hj]
    exact hfan_some j
  have hsupp' : ∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E' := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i]
      constructor
      · intro _
        rw [Finset.mem_insert]
        by_cases hi0 : i.val = 0
        · left; have : i = 0 := Fin.ext hi0; rw [this, hf0]
        · right; exact hfan_mem i (by omega)
      · intro _
        split_ifs with hik
        · exact hfan_some ⟨i.val, hik⟩
        · rfl
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i]
        constructor
        · intro _
          rw [Finset.mem_insert]
          by_cases hi0 : i.val = 0
          · left; rw [Finset.pair_comm]; have : i = 0 := Fin.ext hi0; rw [this, hf0]
          · right; rw [Finset.pair_comm]; exact hfan_mem i (by omega)
        · intro _
          split_ifs with hik
          · exact hfan_some ⟨i.val, hik⟩
          · rfl
      · rw [hcol'_other x y h1 h2, hsupp x y, Finset.mem_insert]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | hmem)
          · exfalso
            have hx : x ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            have hy : y ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
            · exact h1 ⟨hx, 0, hy.trans hf0.symm⟩
            · exact h2 ⟨hy, 0, hx.trans hf0.symm⟩
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
          · exact hmem
  have hprop' : ∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂ := by
    intro x y₁ y₂ γ hγ1 hγ2
    by_cases hxu : x = u
    · subst hxu
      by_cases hy1 : ∃ i : Fin (k + 1), y₁ = f i <;> by_cases hy2 : ∃ j : Fin (k + 1), y₂ = f j
      · rcases hy1 with ⟨i, rfl⟩; rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf i] at hγ1; rw [hcol'_uf j] at hγ2
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dif_pos hi] at hγ1; rw [dif_pos hj] at hγ2
          have hfeq := hprop x _ _ γ hγ1 hγ2
          have hidx := congrArg Fin.val (hfinj hfeq)
          exact congrArg f (Fin.ext (by dsimp only at hidx; omega))
        · rw [dif_pos hi] at hγ1; rw [dif_neg hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu _ (hβeq ▸ hγ1)).elim
        · rw [dif_neg hi] at hγ1; rw [dif_pos hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu _ (hβeq ▸ hγ2)).elim
        · exact congrArg f (Fin.ext (by omega))
      · rcases hy1 with ⟨i, rfl⟩
        rw [hcol'_uf i] at hγ1
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        split_ifs at hγ1 with hi
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy2 ⟨⟨i.val + 1, by omega⟩, hfeq.symm⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu y₂ (hβeq ▸ hγ2)).elim
      · rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf j] at hγ2
        have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        split_ifs at hγ2 with hj
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy1 ⟨⟨j.val + 1, by omega⟩, hfeq⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu y₁ (hβeq ▸ hγ1)).elim
      · have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
    · by_cases hxf : ∃ i : Fin (k + 1), x = f i
      · rcases hxf with ⟨i, rfl⟩
        by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u
        · exact hy1.trans hy2.symm
        · subst hy1
          rw [hcol'_fu i] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          split_ifs at hγ1 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ1.symm.trans hγ₀)
            exact (hfree y₂ (hγeq ▸ hγ2)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ1).symm
            exact (hβk y₂ (hik ▸ hβeq ▸ hγ2)).elim
        · subst hy2
          rw [hcol'_fu i] at hγ2
          rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          split_ifs at hγ2 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ2.symm.trans hγ₀)
            exact (hfree y₁ (hγeq ▸ hγ1)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ2).symm
            exact (hβk y₁ (hik ▸ hβeq ▸ hγ1)).elim
        · rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          exact hprop (f i) y₁ y₂ γ hγ1 hγ2
      · rw [hcol'_other x y₁ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ1
        rw [hcol'_other x y₂ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
  exact ⟨col', hsymm', hsupp', hprop'⟩

/-- In the `(α, β)`-Kempe component of `u` (where `α` is free at `u`), there is at most one
vertex `z ≠ u` where `β` is free. -/
private lemma kempe_unique_free_endpoint {n C : ℕ}
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (u : Fin n) (α β : Fin C) (_hαβ : α ≠ β)
    (hαu : ∀ w, col u w ≠ some α)
    (z₁ z₂ : Fin n) (hz₁ne : z₁ ≠ u) (hz₂ne : z₂ ≠ u)
    (hz₁r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₁)
    (hz₂r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₂)
    (hβ1 : ∀ w, col z₁ w ≠ some β)
    (hβ2 : ∀ w, col z₂ w ≠ some β) :
    z₁ = z₂ := by
  let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
  have hmin_walk : ∀ z, z ≠ u → Relation.ReflTransGen Hstep u z → (∀ w, col z w ≠ some β) →
      ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = u ∧ p L = z ∧ L % 2 = 0 ∧ 0 < L ∧
        ∀ i < L, (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
                 (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
    intro z hzne hzr hβz
    have hex := exists_walk_of_rtg hzr
    set L := Nat.find hex
    obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
    have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
      intro i hi heq
      apply Nat.find_min hex (show L - 2 < L by omega)
      refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
      · dsimp only
        split_ifs with hji
        · have h1 : L - 2 = i := by omega
          have h2 : i + 2 = L := by omega
          rw [h1, ← heq, h2, hpL]
        · have : L - 2 + 2 = L := by omega
          rw [this, hpL]
      · intro j hj
        by_cases h1 : j < i
        · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
        · by_cases h2 : j = i
          · subst h2
            have hle1 : ¬ j + 1 ≤ j := by omega
            simp only [le_refl, ↓reduceIte, hle1]
            rw [← heq]
            exact hp (j + 2) (by omega)
          · have hle0 : ¬ j ≤ i := by omega
            have hle1 : ¬ j + 1 ≤ i := by omega
            simp only [hle0, hle1, ↓reduceIte]
            have : j + 1 + 2 = (j + 2) + 1 := by omega
            rw [this]
            exact hp (j + 2) (by omega)
    have hstep_col : ∀ i < L,
        (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
        (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
      intro i
      induction i with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases hp 0 h0 with hα | hβ
        · rw [hp0] at hα; exact (hαu _ hα).elim
        · exact hβ
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        constructor
        · intro hmod
          have hprev := hodd (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some α := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) α hα hsym
            exact hnoback i (by omega) heq
          · exact hβ
        · intro hmod
          have hprev := heven (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exact hα
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some β := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) β hβ hsym
            exact hnoback i (by omega) heq
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : Nat.find hex = 0 := by change L = 0; omega
      rw [hL0] at hpL; exact hzne (hpL.symm.trans hp0)
    have hLeven : L % 2 = 0 := by
      by_contra hodd
      have hlast := (hstep_col (L - 1) (by omega)).1 (by omega)
      have hL1 : L - 1 + 1 = L := by omega
      rw [hL1, hpL, hsymm] at hlast
      exact hβz _ hlast
    exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_col⟩
  obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk z₁ hz₁ne hz₁r hβ1
  obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk z₂ hz₂ne hz₂r hβ2
  have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
    intro t
    induction t with
    | zero => intro _ _; exact hp₁0.trans hp₂0.symm
    | succ t ih =>
      intro ht1 ht2
      have heq := ih (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm
      · have h1 := (hp₁ t (by omega)).1 hm
        have h2 := (hp₂ t (by omega)).1 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) β h1 h2
      · have h1 := (hp₁ t (by omega)).2 hm
        have h2 := (hp₂ t (by omega)).2 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) α h1 h2
  by_cases hlt1 : L₁ < L₂
  · exfalso
    have h1 := hagree L₁ le_rfl (by omega)
    have hstep := (hp₂ L₁ hlt1).1 hL₁ev
    rw [← h1, hp₁L] at hstep
    exact hβ1 _ hstep
  · by_cases hlt2 : L₂ < L₁
    · exfalso
      have h2 := hagree L₂ (by omega) le_rfl
      have hstep := (hp₁ L₂ hlt2).1 hL₂ev
      rw [h2, hp₂L] at hstep
      exact hβ2 _ hstep
    · have hLeq : L₁ = L₂ := by omega
      have h3 := hagree L₁ le_rfl (by omega)
      rw [hp₁L, hLeq, hp₂L] at h3
      exact h3


private lemma free_color_of_deg_lt {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (x : Fin n) (hdeg : (E''.filter (fun e => x ∈ e)).card < C) :
    ∃ γ : Fin C, ∀ z, col x z ≠ some γ := by
  classical
  let used : Finset (Fin C) :=
    (Finset.univ : Finset (Fin n)).biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})
  have hcard_le : used.card ≤ (E''.filter (fun e => x ∈ e)).card := by
    let nbrs : Finset (Fin n) := Finset.univ.filter (fun z => (col x z).isSome)
    have hsub : used ⊆ nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ}) := by
      intro γ hγ
      rw [Finset.mem_biUnion] at hγ ⊢
      obtain ⟨z, _, hz⟩ := hγ
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
      cases hcz : col x z with
      | none => rw [hcz] at hz; exact (Finset.notMem_empty _ hz).elim
      | some _ => rfl
    have h1 : used.card ≤ nbrs.card := by
      refine (Finset.card_le_card hsub).trans ?_
      calc (nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})).card
          ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin C)) | some γ => {γ}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ nbrs, (1 : ℕ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          cases col x z <;> simp
        _ = nbrs.card := by simp
    have h2n : nbrs.card ≤ (E''.filter (fun e => x ∈ e)).card := by
      refine Finset.card_le_card_of_injOn (fun z => ({x, z} : Finset (Fin n))) ?_ ?_
      · intro z hz
        have hs := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨(hsupp x z).mp hs, by simp⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        have hne1 : x ≠ z₁ := by
          intro h; subst h
          have := h2'' _ ((hsupp x x).mp (Finset.mem_filter.mp hz₁).2); simp at this
        have hz1m : z₁ ∈ ({x, z₂} : Finset (Fin n)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
        exact hz1m.resolve_left hne1.symm
    exact h1.trans h2n
  have hlt : used.card < (Finset.univ : Finset (Fin C)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, fun z hz => hγ ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩

/-- Single-edge Vizing fan-and-Kempe insertion with `C` colors: requires a free color only at `u`,
`v₀`, and every already-colored neighbor of `u`. -/
lemma vizing_insert_edge {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (he₀ : ({u, v₀} : Finset (Fin n)) ∉ E'')
    (hdeg_u : (E''.filter (fun e => u ∈ e)).card < C)
    (hdeg_v0 : (E''.filter (fun e => v₀ ∈ e)).card < C)
    (hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E'' → (E''.filter (fun e => w ∈ e)).card < C) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E'') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  classical
  let FanP : ℕ → Prop := fun k =>
    ∃ f : Fin (k + 1) → Fin n, f 0 = v₀ ∧ Function.Injective f ∧
      (∀ i : Fin (k + 1), f i ≠ u) ∧
      ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ
  have hFan0 : FanP 0 := ⟨fun _ => v₀, rfl, fun a b _ => Fin.ext (by omega),
    fun _ => huv₀.symm, fun i => Fin.elim0 i⟩
  have hFan_bd : ∀ k, FanP k → k < n := by
    rintro k ⟨f, _, hfinj, _, _⟩
    have hle := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hle; omega
  let validKs : Finset ℕ := (Finset.range n).filter FanP
  have hne_ks : validKs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd 0 hFan0), hFan0⟩⟩
  let k := validKs.max' hne_ks
  have hk_mem : k ∈ validKs := Finset.max'_mem validKs hne_ks
  have hk_fan : FanP k := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ k', FanP k' → k' ≤ k := fun k' hk' =>
    Finset.le_max' validKs k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd k' hk'), hk'⟩)
  obtain ⟨f, hf0, hfinj, hfne, hfan⟩ := hk_fan
  have hdeg_last : (E''.filter (fun e => f (Fin.last k) ∈ e)).card < C := by
    by_cases hk0 : k = 0
    · have hfl : f (Fin.last k) = v₀ := by
        have : Fin.last k = 0 := Fin.ext (by simp [Fin.last, hk0])
        rw [this, hf0]
      rw [hfl]; exact hdeg_v0
    · let ilast : Fin k := ⟨k - 1, by omega⟩
      obtain ⟨γ, hγ, _⟩ := hfan ilast
      have hfl : f ilast.succ = f (Fin.last k) := by
        congr 1; exact Fin.ext (by simp [ilast, Fin.succ, Fin.last]; omega)
      rw [hfl] at hγ
      exact hdeg_nbr (f (Fin.last k)) ((hsupp u (f (Fin.last k))).mp (by rw [hγ]; rfl))
  obtain ⟨β, hβk⟩ := free_color_of_deg_lt E'' col hsupp h2'' (f (Fin.last k)) hdeg_last
  by_cases hβu : ∀ z, col u z ≠ some β
  · exact vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk
  · push Not at hβu
    obtain ⟨w, hwβ⟩ := hβu
    have hw_in_f : ∃ j : Fin (k + 1), f j = w := by
      by_contra hno
      push Not at hno
      have hwu : w ≠ u := by
        intro h; subst h
        have := h2'' _ ((hsupp w w).mp (by rw [hwβ]; rfl)); simp at this
      let f' : Fin (k + 2) → Fin n := fun i =>
        if hi : i.val < k + 1 then f ⟨i.val, hi⟩ else w
      have hFan_succ : FanP (k + 1) := by
        refine ⟨f', by simp [f', hf0], ?_, ?_, ?_⟩
        · intro a b hab
          dsimp only [f'] at hab
          by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
          · rw [dif_pos ha, dif_pos hb] at hab
            have hveq : (⟨a.val, ha⟩ : Fin (k + 1)).val = (⟨b.val, hb⟩ : Fin (k + 1)).val := congrArg Fin.val (hfinj hab)
            exact Fin.ext hveq
          · rw [dif_pos ha, dif_neg hb] at hab; exact (hno ⟨a.val, ha⟩ hab).elim
          · rw [dif_neg ha, dif_pos hb] at hab; exact (hno ⟨b.val, hb⟩ hab.symm).elim
          · exact Fin.ext (by omega)
        · intro i; dsimp only [f']; split_ifs with hi
          · exact hfne ⟨i.val, hi⟩
          · exact hwu
        · intro i
          by_cases hik : i.val < k
          · have h1 : f' i.succ = f ⟨i.val + 1, by omega⟩ := by
              dsimp only [f', Fin.succ]; rw [dif_pos (by omega)]
            have h2 : f' i.castSucc = f ⟨i.val, by omega⟩ := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]; rfl
            rw [h1, h2]; exact hfan ⟨i.val, hik⟩
          · have hik' : i.val = k := by omega
            have h1 : f' i.succ = w := by
              dsimp only [f', Fin.succ]; rw [dif_neg (by omega)]
            have h2 : f' i.castSucc = f (Fin.last k) := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]
              congr 1; exact Fin.ext (by simp [Fin.castSucc, Fin.last, hik'])
            rw [h1, h2]; exact ⟨β, hwβ, hβk⟩
      have := hk_max (k + 1) hFan_succ; omega
    obtain ⟨j, rfl⟩ := hw_in_f
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
      rw [hj0, hf0] at hwβ
      exact he₀ ((hsupp u v₀).mp (by rw [hwβ]; rfl))
    have hj_lt : j.val < k := by
      by_contra hge
      have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hjk, hsymm] at hwβ
      exact hβk u hwβ
    let j_prev : Fin k := ⟨j.val - 1, by omega⟩
    have hjp_succ : j_prev.succ = j := Fin.ext (by dsimp [j_prev]; omega)
    have hβ_jprev : ∀ z, col (f j_prev.castSucc) z ≠ some β := by
      obtain ⟨γ, hγ, hfree⟩ := hfan j_prev
      rw [hjp_succ] at hγ
      have hγβ : γ = β := Option.some.inj (hγ.symm.trans hwβ)
      exact hγβ ▸ hfree
    obtain ⟨α, hαu⟩ := free_color_of_deg_lt E'' col hsupp h2'' u hdeg_u
    have hαβ : α ≠ β := fun h => hαu (f j) (h ▸ hwβ)
    let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
    let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
    have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
      intro x y hxy
      refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
      show col y x = some α ∨ col y x = some β
      rwa [hsymm]
    let swapC : Fin C → Fin C := fun γ => if γ = α then β else if γ = β then α else γ
    let col2 : Fin n → Fin n → Option (Fin C) := fun x y =>
      if Reach x ∧ (col x y = some α ∨ col x y = some β) then
        match col x y with | none => none | some γ => some (swapC γ)
      else col x y
    have hcol2_symm : ∀ x y, col2 x y = col2 y x := by
      intro x y
      dsimp only [col2]
      by_cases hxy : col x y = some α ∨ col x y = some β
      · have hyx : col y x = some α ∨ col y x = some β := by rwa [hsymm]
        rw [hsymm x y]
        by_cases hrx : Reach x
        · have hry : Reach y := (hreach_edge x y hxy).mp hrx
          simp only [hrx, hry, hyx, and_self, ↓reduceIte]
        · have hry : ¬ Reach y := fun h => hrx ((hreach_edge x y hxy).mpr h)
          simp only [hrx, hry, false_and, ↓reduceIte]
      · simp only [hxy, and_false, ↓reduceIte, hsymm]
    have hcol2_supp : ∀ x y, (col2 x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'' := by
      intro x y
      rw [← hsupp x y]
      dsimp only [col2]
      split_ifs with h
      · cases hcz : col x y <;> simp
      · rfl
    have hcol2_prop : ∀ x y₁ y₂ γ, col2 x y₁ = some γ → col2 x y₂ = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h1 h2'
      dsimp only [col2] at h1 h2'
      by_cases hrx : Reach x
      · have hsimp : ∀ y, (if Reach x ∧ (col x y = some α ∨ col x y = some β) then
            match col x y with | none => none | some δ => some (swapC δ) else col x y) =
            (match col x y with | none => none | some δ => some (swapC δ)) := by
          intro y
          by_cases hc : col x y = some α ∨ col x y = some β
          · simp [hrx, hc]
          · simp only [hrx, hc, and_false, ↓reduceIte]
            cases hcy : col x y with
            | none => rfl
            | some δ =>
              have hd1 : δ ≠ α := fun h => hc (Or.inl (by rw [hcy, h]))
              have hd2 : δ ≠ β := fun h => hc (Or.inr (by rw [hcy, h]))
              simp [swapC, hd1, hd2]
        rw [hsimp y₁] at h1; rw [hsimp y₂] at h2'
        have heq : col x y₁ = col x y₂ := by
          cases hcy1 : col x y₁ with
          | none => rw [hcy1] at h1; cases h1
          | some δ₁ =>
            cases hcy2 : col x y₂ with
            | none => rw [hcy2] at h2'; cases h2'
            | some δ₂ =>
              rw [hcy1] at h1; rw [hcy2] at h2'
              have hs := Option.some.inj (h1.trans h2'.symm)
              congr 1
              dsimp only [swapC] at hs
              by_cases h1a : δ₁ = α
              · rw [if_pos h1a] at hs
                by_cases h2a : δ₂ = α
                · exact h1a.trans h2a.symm
                · rw [if_neg h2a] at hs
                  by_cases h2b : δ₂ = β
                  · rw [if_pos h2b] at hs; exact (hαβ hs.symm).elim
                  · rw [if_neg h2b] at hs; exact (h2b hs.symm).elim
              · rw [if_neg h1a] at hs
                by_cases h1b : δ₁ = β
                · rw [if_pos h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (hαβ hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · exact h1b.trans h2b.symm
                    · rw [if_neg h2b] at hs; exact (h2a hs.symm).elim
                · rw [if_neg h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (h1b hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · rw [if_pos h2b] at hs; exact (h1a hs).elim
                    · rw [if_neg h2b] at hs; exact hs
        cases hcy1 : col x y₁ with
        | none => rw [hcy1] at h1; cases h1
        | some δ => exact hprop x y₁ y₂ δ hcy1 (heq.symm.trans hcy1)
      · simp only [hrx, false_and, ↓reduceIte] at h1 h2'
        exact hprop x y₁ y₂ γ h1 h2'
    have hβu2 : ∀ z, col2 u z ≠ some β := by
      intro z hz
      have hru : Reach u := Relation.ReflTransGen.refl
      dsimp only [col2] at hz
      by_cases hc : col u z = some α ∨ col u z = some β
      · rw [if_pos ⟨hru, hc⟩] at hz
        rcases hc with h1 | h2'
        · exact hαu z h1
        · rw [h2'] at hz
          have hval := Option.some.inj hz
          dsimp only [swapC] at hval
          rw [if_neg hαβ.symm, if_pos rfl] at hval
          exact hαβ hval
      · rw [if_neg (by tauto)] at hz
        exact hc (Or.inr hz)
    have hnot_both : ¬ (Reach (f j_prev.castSucc) ∧ Reach (f (Fin.last k))) := by
      rintro ⟨hr1, hr2⟩
      have hne_idx : j_prev.castSucc ≠ Fin.last k := by
        intro heq; have hv := congrArg Fin.val heq; simp [j_prev, Fin.last] at hv; omega
      have heq := kempe_unique_free_endpoint col hsymm hprop u α β hαβ hαu
        (f j_prev.castSucc) (f (Fin.last k)) (hfne _) (hfne _) hr1 hr2 hβ_jprev hβk
      exact hne_idx (hfinj heq)
    have hcol2_not_ab : ∀ x y γ, γ ≠ α → γ ≠ β → col x y = some γ → col2 x y = some γ := by
      intro x y γ h1 h2' hxy
      dsimp only [col2]
      have hnot : ¬ (col x y = some α ∨ col x y = some β) := by
        rintro (h | h) <;> [exact h1 (Option.some.inj (hxy.symm.trans h)); exact h2' (Option.some.inj (hxy.symm.trans h))]
      rw [if_neg (fun h => hnot h.2), hxy]
    have hfree2_not_ab : ∀ x γ, γ ≠ α → γ ≠ β → (∀ z, col x z ≠ some γ) → ∀ z, col2 x z ≠ some γ := by
      intro x γ h1 h2' hfree z hz
      dsimp only [col2] at hz
      split_ifs at hz with h
      · rcases h.2 with ha | hb
        · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact h2' this.symm
        · rw [hb] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_neg hαβ.symm, if_pos rfl] at this; exact h1 this.symm
      · exact hfree z hz
    by_cases hr_jp : Reach (f j_prev.castSucc)
    · have hnr_k : ¬ Reach (f (Fin.last k)) := fun hrk => hnot_both ⟨hr_jp, hrk⟩
      have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
        intro z hz; dsimp only [col2] at hz; simp only [hnr_k, false_and, ↓reduceIte] at hz; exact hβk z hz
      have hfan2 : ∀ i : Fin k, ∃ γ : Fin C, col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
        intro i
        by_cases hij : i = j_prev
        · subst hij
          refine ⟨α, ?_, ?_⟩
          · rw [hjp_succ]
            dsimp only [col2]
            rw [if_pos ⟨Relation.ReflTransGen.refl, Or.inr hwβ⟩, hwβ]
            simp [swapC, hαβ.symm]
          · intro z hz
            dsimp only [col2] at hz
            by_cases hcz : col (f j_prev.castSucc) z = some α ∨ col (f j_prev.castSucc) z = some β
            · rw [if_pos ⟨hr_jp, hcz⟩] at hz
              rcases hcz with ha | hb
              · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact hαβ this.symm
              · exact hβ_jprev z hb
            · rw [if_neg (by tauto)] at hz; exact hcz (Or.inl hz)
        · obtain ⟨γ, hγ, hfree⟩ := hfan i
          have hγα : γ ≠ α := fun h => hαu (f i.succ) (h ▸ hγ)
          have hγβ : γ ≠ β := by
            intro h
            have hfeq := hprop u (f i.succ) (f j) β (h ▸ hγ) hwβ
            have hseq : i.succ = j := hfinj hfeq
            have := congrArg Fin.val hseq
            have hjpv := congrArg Fin.val hjp_succ
            exact hij (Fin.ext (by simp [Fin.succ] at this hjpv; omega))
          exact ⟨γ, hcol2_not_ab u (f i.succ) γ hγα hγβ hγ, hfree2_not_ab (f i.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan2 β hβu2 hβk2
    · let k' := j_prev.val
      let f' : Fin (k' + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
      have hf'0 : f' 0 = v₀ := by dsimp [f']; exact hf0
      have hf'inj : Function.Injective f' := fun a b hab => by
        have hveq : (⟨a.val, by omega⟩ : Fin (k + 1)).val = (⟨b.val, by omega⟩ : Fin (k + 1)).val :=
          congrArg Fin.val (hfinj hab)
        exact Fin.ext hveq
      have hf'ne : ∀ i : Fin (k' + 1), f' i ≠ u := fun i => hfne ⟨i.val, by omega⟩
      have hf'last : f' (Fin.last k') = f j_prev.castSucc := rfl
      have hβk'2 : ∀ z, col2 (f' (Fin.last k')) z ≠ some β := by
        rw [hf'last]; intro z hz; dsimp only [col2] at hz
        simp only [hr_jp, false_and, ↓reduceIte] at hz; exact hβ_jprev z hz
      have hfan'2 : ∀ i : Fin k', ∃ γ : Fin C, col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
        intro i
        let i' : Fin k := ⟨i.val, by omega⟩
        obtain ⟨γ, hγ, hfree⟩ := hfan i'
        have hsucc_eq : f' i.succ = f i'.succ := rfl
        have hcast_eq : f' i.castSucc = f i'.castSucc := rfl
        have hγα : γ ≠ α := fun h => hαu (f i'.succ) (h ▸ hγ)
        have hγβ : γ ≠ β := by
          intro h
          have hfeq := hprop u (f i'.succ) (f j) β (h ▸ hγ) hwβ
          have hseq := congrArg Fin.val (hfinj hfeq)
          have hi_lt : i.val < j_prev.val := i.isLt
          have hjp_val : j_prev.val = j.val - 1 := rfl
          simp [i', Fin.succ] at hseq
          omega
        rw [hsucc_eq, hcast_eq]
        exact ⟨γ, hcol2_not_ab u (f i'.succ) γ hγα hγβ hγ, hfree2_not_ab (f i'.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k' f' hf'0 hf'inj hf'ne hfan'2 β hβu2 hβk'2

/-- **Fournier's Theorem (1973)**: If `E` is a simple graph on `Fin n` with max degree `≤ C`,
and the vertices of degree `C` induce a forest (every nonempty subset `B ⊆ M` has a vertex incident
to at most one edge of `E` inside `B`), then `E` admits a proper `C`-edge-coloring. -/
theorem fournier_edge_coloring {n : ℕ} (E : Finset (Finset (Fin n))) (C : ℕ)
    (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ C)
    (hforest : ∀ B : Finset (Fin n),
      B ⊆ Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C) →
      B.Nonempty →
      ∃ x ∈ B, (E.filter (fun e => x ∈ e ∧ e ⊆ B)).card ≤ 1) :
    ∃ c : E → Fin C, ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂ := by
  classical
  let M : Finset (Fin n) := Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C)
  have hnotM : ∀ v : Fin n, v ∉ M → (E.filter (fun e => v ∈ e)).card < C := fun v hv => by
    have hne : (E.filter (fun e => v ∈ e)).card ≠ C := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hle := hdeg v; omega
  let E0 : Finset (Finset (Fin n)) := E.filter (fun e => Disjoint e M)
  let E1 : Finset (Finset (Fin n)) := E.filter (fun e => (e ∩ M).card = 1)
  let E2 : Finset (Finset (Fin n)) := E.filter (fun e => e ⊆ M)
  have hE_part : E0 ∪ E1 ∪ E2 = E := by
    ext e; simp only [Finset.mem_union, E0, E1, E2, Finset.mem_filter]
    constructor
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · intro he
      have hcard : (e ∩ M).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (h2 e he))
      have hcases : (e ∩ M).card = 0 ∨ (e ∩ M).card = 1 ∨ (e ∩ M).card = 2 := by omega
      rcases hcases with h0 | h1 | h2m
      · left; left; exact ⟨he, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
      · left; right; exact ⟨he, h1⟩
      · right; refine ⟨he, ?_⟩
        have heq : e ∩ M = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2 e he, h2m])
        intro x hx; exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
  have hdeg_lt_of_missing : ∀ (E'' : Finset (Finset (Fin n))) (e₀ : Finset (Fin n)) (x : Fin n),
      E'' ⊆ E → e₀ ∈ E → e₀ ∉ E'' → x ∈ e₀ → (E''.filter (fun e => x ∈ e)).card < C := by
    intro E'' e₀ x hsub he₀E he₀not hx
    have hss : E''.filter (fun e => x ∈ e) ⊂ E.filter (fun e => x ∈ e) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ hsub, ?_⟩
      intro heq
      have : e₀ ∈ E''.filter (fun e => x ∈ e) := heq ▸ Finset.mem_filter.mpr ⟨he₀E, hx⟩
      exact he₀not (Finset.mem_filter.mp this).1
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hdeg x)
  -- Step 1: Color E0
  have hstep1 : ∀ S : Finset (Finset (Fin n)), S ⊆ E0 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E0 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀0 : e₀ ∈ E0 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀0).1
      obtain ⟨u, v₀, huv₀, he₀eq⟩ := Finset.card_eq_two.mp (h2 e₀ he₀E)
      subst he₀eq
      have hS'E : S' ⊆ E := hS'sub.trans (Finset.filter_subset _ _)
      have h2' : ∀ e ∈ S', e.card = 2 := fun e he => h2 e (hS'E he)
      have hdeg_all : ∀ w, ({u, w} : Finset (Fin n)) ∈ S' → (S'.filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw0 : ({u, w} : Finset (Fin n)) ∈ E0 := hS'sub hw
        have hdisj := (Finset.mem_filter.mp hw0).2
        have hwNotM : w ∉ M := Finset.disjoint_left.mp hdisj (by simp)
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hS'E)) (hnotM w hwNotM)
      exact vizing_insert_edge S' col hsymm hsupp hprop h2' u v₀ huv₀ he₀
        (hdeg_lt_of_missing S' {u, v₀} u hS'E he₀E he₀ (by simp))
        (hdeg_lt_of_missing S' {u, v₀} v₀ hS'E he₀E he₀ (by simp)) hdeg_all
  -- Step 2: Color E0 ∪ S for S ⊆ E1
  have hstep2 : ∀ S : Finset (Finset (Fin n)), S ⊆ E1 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simpa using hstep1 E0 (Subset.refl _)
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E1 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀1 : e₀ ∈ E1 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀1).1
      have hcard1 : (e₀ ∩ M).card = 1 := (Finset.mem_filter.mp he₀1).2
      obtain ⟨u, huM_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu_in : u ∈ e₀ ∩ M := huM_eq ▸ Finset.mem_singleton_self u
      have hu_e0 : u ∈ e₀ := (Finset.mem_inter.mp hu_in).1
      have hu_M : u ∈ M := (Finset.mem_inter.mp hu_in).2
      have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_e0, h2 e₀ he₀E]
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp herase
      have hv₀_mem : v₀ ∈ e₀.erase u := hv₀_eq ▸ Finset.mem_singleton_self v₀
      have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp hv₀_mem).1.symm
      have he₀eq : e₀ = {u, v₀} := by rw [← Finset.insert_erase hu_e0, hv₀_eq]
      have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hu_e0 hu_M
      have hnotU : e₀ ∉ E0 ∪ S' := by simp [hnotE0, he₀]
      have hUE : E0 ∪ S' ⊆ E := Finset.union_subset (Finset.filter_subset _ _) (hS'sub.trans (Finset.filter_subset _ _))
      have h2' : ∀ e ∈ E0 ∪ S', e.card = 2 := fun e he => h2 e (hUE he)
      have hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E0 ∪ S' → ((E0 ∪ S').filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw1 : ({u, w} : Finset (Fin n)) ∈ E1 := by
          rcases Finset.mem_union.mp hw with h0 | h1
          · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hu_M).elim
          · exact hS'sub h1
        have hw_notM : w ∉ M := by
          intro hwM
          have hwu : w ≠ u := by
            intro h; subst h; have := h2' _ hw; simp at this
          have hsub2 : ({u, w} : Finset (Fin n)) ⊆ ({u, w} : Finset (Fin n)) ∩ M := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
          have hc2 : 2 ≤ (({u, w} : Finset (Fin n)) ∩ M).card :=
            (Finset.card_pair hwu.symm).symm ▸ Finset.card_le_card hsub2
          have := (Finset.mem_filter.mp hw1).2; omega
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
      have hres := vizing_insert_edge (E0 ∪ S') col hsymm hsupp hprop h2' u v₀ huv₀ (he₀eq ▸ hnotU)
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} u hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} v₀ hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
      simpa [← he₀eq, Finset.union_insert] using hres
  -- Step 3: Strong induction on F ⊆ E2
  have hstep3 : ∀ (k : ℕ) (F : Finset (Finset (Fin n))), F.card = k → F ⊆ E2 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hFk hFsub
      by_cases hFemp : F = ∅
      · subst hFemp; simpa using hstep2 E1 (Subset.refl _)
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFemp
        let B : Finset (Fin n) := F.biUnion id
        have hBM : B ⊆ M := by
          intro x hx; obtain ⟨e, heF, hxe⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp (hFsub heF)).2 hxe
        have hBne : B.Nonempty := by
          obtain ⟨e, heF⟩ := hFne
          have he2 : e.card = 2 := h2 e (Finset.mem_filter.mp (hFsub heF)).1
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
          exact ⟨x, Finset.mem_biUnion.mpr ⟨e, heF, hx⟩⟩
        obtain ⟨x, hxB, hxdeg⟩ := hforest B hBM hBne
        obtain ⟨e₀, he₀F, hxe₀⟩ := Finset.mem_biUnion.mp hxB
        dsimp only [id] at hxe₀
        have he₀2 : e₀ ∈ E2 := hFsub he₀F
        have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀2).1
        have hxM : x ∈ M := hBM hxB
        have he₀_uniq : ∀ e ∈ F, x ∈ e → e = e₀ := by
          intro e heF hxe
          by_contra hne
          have hsub_pair : ({e, e₀} : Finset (Finset (Fin n))) ⊆ E.filter (fun f => x ∈ f ∧ f ⊆ B) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with hfe | hfe0
            · subst hfe
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hFsub heF)).1, hxe,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, heF, hz⟩⟩
            · subst hfe0
              exact Finset.mem_filter.mpr ⟨he₀E, hxe₀,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, he₀F, hz⟩⟩
          have hc2 : 2 ≤ (E.filter (fun f => x ∈ f ∧ f ⊆ B)).card :=
            (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub_pair
          omega
        let F' := F.erase e₀
        have hF'lt : F'.card < k := by rw [← hFk]; exact Finset.card_erase_lt_of_mem he₀F
        obtain ⟨col, hsymm, hsupp, hprop⟩ := ih F'.card hF'lt F' rfl ((Finset.erase_subset _ _).trans hFsub)
        have herase : (e₀.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe₀, h2 e₀ he₀E]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp herase
        have hy_mem : y ∈ e₀.erase x := hy_eq ▸ Finset.mem_singleton_self y
        have hxy : x ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
        have he₀eq : e₀ = {x, y} := by rw [← Finset.insert_erase hxe₀, hy_eq]
        have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hxe₀ hxM
        have hnotE1 : e₀ ∉ E1 := fun h => by
          have hsubM : e₀ ⊆ M := (Finset.mem_filter.mp he₀2).2
          have hinter : e₀ ∩ M = e₀ := Finset.inter_eq_left.mpr hsubM
          have hc1 := (Finset.mem_filter.mp h).2
          rw [hinter, h2 e₀ he₀E] at hc1; omega
        have hnotU : e₀ ∉ E0 ∪ E1 ∪ F' := by
          simp [hnotE0, hnotE1, F']
        have hUE : E0 ∪ E1 ∪ F' ⊆ E := Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (((Finset.erase_subset _ _).trans hFsub).trans (Finset.filter_subset _ _))
        have h2' : ∀ e ∈ E0 ∪ E1 ∪ F', e.card = 2 := fun e he => h2 e (hUE he)
        have hdeg_nbr : ∀ w, ({x, w} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F' →
            ((E0 ∪ E1 ∪ F').filter (fun e => w ∈ e)).card < C := by
          intro w hw
          have hw1 : ({x, w} : Finset (Fin n)) ∈ E1 := by
            rcases Finset.mem_union.mp hw with h01 | hF'
            · rcases Finset.mem_union.mp h01 with h0 | h1
              · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hxM).elim
              · exact h1
            · obtain ⟨hne0, hmemF⟩ := Finset.mem_erase.mp hF'
              exact (hne0 (he₀_uniq _ hmemF (by simp))).elim
          have hw_notM : w ∉ M := by
            intro hwM
            have hwx : w ≠ x := by
              intro h; subst h; have := h2' _ hw; simp at this
            have hsub2 : ({x, w} : Finset (Fin n)) ⊆ ({x, w} : Finset (Fin n)) ∩ M := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
            have hc2 : 2 ≤ (({x, w} : Finset (Fin n)) ∩ M).card :=
              (Finset.card_pair hwx.symm).symm ▸ Finset.card_le_card hsub2
            have := (Finset.mem_filter.mp hw1).2; omega
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
        have hres := vizing_insert_edge (E0 ∪ E1 ∪ F') col hsymm hsupp hprop h2' x y hxy (he₀eq ▸ hnotU)
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} x hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} y hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
        have hins : insert ({x, y} : Finset (Fin n)) (E0 ∪ E1 ∪ F') = E0 ∪ E1 ∪ F := by
          rw [← he₀eq, ← Finset.union_insert, Finset.insert_erase he₀F]
        rw [hins] at hres; exact hres
  obtain ⟨col, hsymm, hsupp, hprop⟩ := hstep3 E2.card E2 rfl (Subset.refl _)
  rw [hE_part] at hsupp
  let c : E → Fin C := fun e =>
    let ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    (col ex.choose ex.choose_spec.choose).get ((hsupp _ _).mpr (by rw [← ex.choose_spec.choose_spec.2]; exact e.2))
  have hc_pair : ∀ (e : E) (x y : Fin n), e.1 = {x, y} → col x y = some (c e) := by
    intro e x y heq
    dsimp only [c]
    set ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    obtain ⟨hne, hex⟩ := ex.choose_spec.choose_spec
    have hpair : ({ex.choose, ex.choose_spec.choose} : Finset (Fin n)) = {x, y} := hex.symm.trans heq
    have hm1 : ex.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    have hm2 : ex.choose_spec.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hget := Option.some_get ((hsupp ex.choose ex.choose_spec.choose).mpr (by rw [← hex]; exact e.2))
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · rw [← h1, ← h2']; exact hget.symm
    · rw [hsymm, ← h2', ← h1]; exact hget.symm
    · exact (hne (h1.trans h2'.symm)).elim
  refine ⟨c, fun e₁ e₂ hne hmeet hceq => ?_⟩
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨u1, v1, huv1, he1⟩ := Finset.card_eq_two.mp (h2 e₁.1 e₁.2)
  obtain ⟨u2, v2, huv2, he2⟩ := Finset.card_eq_two.mp (h2 e₂.1 e₂.2)
  have h1 : ∃ y₁, e₁.1 = {x, y₁} := by
    have : x = u1 ∨ x = v1 := by simpa [he1] using hx1
    rcases this with rfl | rfl
    · exact ⟨v1, he1⟩
    · exact ⟨u1, by rw [he1, Finset.pair_comm]⟩
  have h2' : ∃ y₂, e₂.1 = {x, y₂} := by
    have : x = u2 ∨ x = v2 := by simpa [he2] using hx2
    rcases this with rfl | rfl
    · exact ⟨v2, he2⟩
    · exact ⟨u2, by rw [he2, Finset.pair_comm]⟩
  obtain ⟨y₁, hy₁⟩ := h1; obtain ⟨y₂, hy₂⟩ := h2'
  have hc1 := hc_pair e₁ x y₁ hy₁
  have hc2 := hc_pair e₂ x y₂ hy₂
  rw [hceq] at hc1
  have hy := hprop x y₁ y₂ (c e₂) hc1 hc2
  exact hne (Subtype.ext (by rw [hy₁, hy₂, hy]))

/-- Elementary 15-line induction matching lemma: in any simple graph `E` on `U` and subset `T ⊆ U`,
if every vertex `v ∈ T` has at least `T.card` incident edges inside `U`, then `E` contains a
matching (pairwise disjoint subset `M ⊆ E`) whose union covers every vertex of `T`. -/
theorem exists_matching_covering_of_deg_ge_card {n : ℕ}
    (E : Finset (Finset (Fin n))) (h2 : ∀ e ∈ E, e.card = 2) :
    ∀ (k : ℕ) (U T : Finset (Fin n)), T.card = k → T ⊆ U →
      (∀ v ∈ T, T.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card) →
      ∃ M : Finset (Finset (Fin n)), M ⊆ E ∧ (∀ e ∈ M, e ⊆ U) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ v ∈ T, ∃ e ∈ M, v ∈ e := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U T hTk hTU hdeg
    by_cases hTemp : T = ∅
    · subst hTemp
      exact ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    · by_cases hEdgeInT : ∃ e ∈ E, e ⊆ T
      · obtain ⟨e₀, he₀E, he₀T⟩ := hEdgeInT
        have he₀2 : e₀.card = 2 := h2 e₀ he₀E
        let U' := U \ e₀
        let T' := T \ e₀
        have hT'lt : T'.card < k := by
          rw [← hTk, Finset.card_sdiff_of_subset he₀T, he₀2]
          have : 2 ≤ T.card := he₀2 ▸ Finset.card_le_card he₀T
          omega
        have hT'U' : T' ⊆ U' := Finset.sdiff_subset_sdiff hTU (Subset.refl _)
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
          have hvnot : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n))) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨w, hwe, hwe0⟩ := hdisj
              have hvw : v ≠ w := fun h => hvnot (h ▸ hwe0)
              have heeq : e = {v, w} := by
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwe0, heeq.symm⟩)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + (e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_union_le _ _
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + e₀.card := Nat.add_le_add_left Finset.card_image_le _
              _ = (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by rw [he₀2]
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 2 := by rw [Finset.card_sdiff_of_subset he₀T, he₀2]
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀T.trans hTU
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hve0 : v ∈ e₀
          · exact ⟨e₀, Finset.mem_insert_self _ _, hve0⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_sdiff.mpr ⟨hv, hve0⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩
      · -- T is an independent set in E
        push Not at hEdgeInT
        obtain ⟨u, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hTemp
        have hpos : 0 < (E.filter (fun e => u ∈ e ∧ e ⊆ U)).card := by
          have := hdeg u huT
          have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
          omega
        obtain ⟨e₀, he₀f⟩ := Finset.card_pos.mp hpos
        obtain ⟨he₀E, hue₀, he₀U⟩ := Finset.mem_filter.mp he₀f
        have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue₀, h2 e₀ he₀E]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase
        have hw_mem : w ∈ e₀.erase u := hw_eq ▸ Finset.mem_singleton_self w
        have huw : u ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
        have he₀eq : e₀ = {u, w} := by rw [← Finset.insert_erase hue₀, hw_eq]
        have hwNotT : w ∉ T := by
          intro hwT
          apply hEdgeInT e₀ he₀E
          rw [he₀eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        let U' := U \ e₀
        let T' := T.erase u
        have hT'lt : T'.card < k := by rw [← hTk]; exact Finset.card_erase_lt_of_mem huT
        have hT'U' : T' ⊆ U' := by
          intro z hz
          obtain ⟨hzu, hzT⟩ := Finset.mem_erase.mp hz
          refine Finset.mem_sdiff.mpr ⟨hTU hzT, ?_⟩
          rw [he₀eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hzu, fun h => hwNotT (h ▸ hzT)⟩
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          obtain ⟨hvu, hvT⟩ := Finset.mem_erase.mp hv
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U')) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨z, hze, hze0⟩ := hdisj
              rw [he₀eq] at hze0; simp only [Finset.mem_insert, Finset.mem_singleton] at hze0
              rcases hze0 with hzu | hzw
              · exfalso; apply hEdgeInT e heE
                have hue : u ∈ e := hzu ▸ hze
                have hpair_sub : ({v, u} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, u} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvu, h2 e heE])).symm
                rw [heeq]; intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> assumption
              · have hwe : w ∈ e := hzw ▸ hze
                have hvw : v ≠ w := fun h => hwNotT (h ▸ hvT)
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, w} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
                exact Finset.mem_insert.mpr (Or.inl heeq)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U'))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := Finset.card_insert_le _ _
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 1 := Finset.card_erase_of_mem huT
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀U
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hvu : v = u
          · exact ⟨e₀, Finset.mem_insert_self _ _, hvu ▸ hue₀⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩

end E19FournierProofLocal

end


section

open Finset
open scoped Classical

namespace E19H3Proof

/- ## Section 1: Basic Linear-Space Identities on `Fin 13` -/

lemma card_filter_add_not {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, q x ↔ ¬ p x) :
    (s.filter p).card + (s.filter q).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter q) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (hpq x).mp (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter q = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, hpq]; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma sum_choose_two_eq (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = 78 := by
  let P : Finset (Finset (Fin 13)) := (Finset.univ : Finset (Fin 13)).powersetCard 2
  have hP_card : P.card = 78 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl
  have hpw : (L : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card (Finset.subset_inter hpa hpb)
    have := hlin a ha b hb hab; omega
  have hunion : L.biUnion (fun a => a.powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, P, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hc⟩; exact hc
    · intro hc
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      refine ⟨e, heL, ?_, hc⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

lemma sum_excess_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23 := by
  have hsum := sum_choose_two_eq L hlin hcov
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := fun a ha => by
    have h2 : (2 : ℕ).choose 2 = 1 := rfl
    exact h2 ▸ Nat.choose_le_choose 2 (hsize a ha)
  have hadd := Finset.sum_add_distrib (s := L) (f := fun a => a.card.choose 2 - 1) (g := fun _ => 1)
  have hcongr : ∑ a ∈ L, (a.card.choose 2 - 1 + 1) = ∑ a ∈ L, a.card.choose 2 :=
    Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge1 a ha)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : Finset (Fin 13) => a.card.choose 2 - 1)
    (Finset.filter_subset (fun b => 3 ≤ b.card) L) (fun _ _ _ => Nat.zero_le _)
  omega

/-- Exact degree identity in `L_2 = L.filter (card = 2)`:
`d_{L_2}(v) + ∑_{B ∈ L_3, v ∈ B} (|B| - 1) = 12`. -/
lemma deg_L2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card +
      ∑ B ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (B.card - 1) = 12 := by
  let Sv := L.filter (fun a => v ∈ a)
  have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb hab
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]; intro u hua hub
    obtain ⟨huv, hua'⟩ := Finset.mem_erase.mp hua
    obtain ⟨_, hub'⟩ := Finset.mem_erase.mp hub
    have hsub : ({v, u} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      · exact Finset.mem_inter.mpr ⟨hua', hub'⟩
    have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair huv.symm).symm ▸ Finset.card_le_card hsub
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab; omega
  have hunion : Sv.biUnion (fun a => a.erase v) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_biUnion, Sv, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, _, huv, _⟩; exact huv
    · intro huv
      obtain ⟨a, haL, hva, hua⟩ := hcov v u huv.symm
      exact ⟨a, ⟨haL, hva⟩, huv, hua⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hcard12 : ∑ a ∈ Sv, (a.erase v).card = 12 := by omega
  have hsum_tot : ∑ a ∈ Sv, (a.card - 1) = 12 := by
    rw [← hcard12]
    refine Finset.sum_congr rfl fun a ha => (Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2).symm
  let S2 := (L.filter fun e => e.card = 2).filter fun e => v ∈ e
  let S3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    omega
  have hu : S2 ∪ S3 = Sv := by
    ext a; simp only [S2, S3, Sv, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨haL, _⟩, hva⟩ | ⟨⟨haL, _⟩, hva⟩) <;> exact ⟨haL, hva⟩
    · rintro ⟨haL, hva⟩
      have h2 := hsize a haL
      by_cases hc : a.card = 2
      · exact Or.inl ⟨⟨haL, hc⟩, hva⟩
      · exact Or.inr ⟨⟨haL, by omega⟩, hva⟩
  rw [← hu, Finset.sum_union hdisj] at hsum_tot
  have hS2_sum : ∑ a ∈ S2, (a.card - 1) = S2.card := by
    calc ∑ a ∈ S2, (a.card - 1) = ∑ _a ∈ S2, 1 := Finset.sum_congr rfl fun a ha => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2; omega
      _ = S2.card := by simp
  rw [hS2_sum] at hsum_tot
  exact hsum_tot

/-- Double-counting `∑_{B ∈ F} |B| = ∑_{v ∈ Fin 13} d_F(v) = |⋃ F| + ∑_{v ∈ ⋃ F} (d_F(v) - 1)`. -/
lemma sum_card_eq_sum_vdeg (F : Finset (Finset (Fin 13))) :
    ∑ B ∈ F, B.card = ∑ v : Fin 13, (F.filter (fun B => v ∈ B)).card := by
  calc ∑ B ∈ F, B.card
      = ∑ B ∈ F, ∑ v : Fin 13, (if v ∈ B then 1 else 0) :=
          Finset.sum_congr rfl fun B _ => by rw [Finset.sum_boole]; simp
    _ = ∑ v : Fin 13, ∑ B ∈ F, (if v ∈ B then 1 else 0) := Finset.sum_comm
    _ = ∑ v : Fin 13, (F.filter (fun B => v ∈ B)).card :=
          Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]; simp

lemma sum_card_eq_union_add_ov (F : Finset (Finset (Fin 13))) :
    ∑ B ∈ F, B.card = (F.biUnion id).card +
      ∑ v ∈ F.biUnion id, ((F.filter (fun B => v ∈ B)).card - 1) := by
  rw [sum_card_eq_sum_vdeg]
  have hzero : ∀ v ∈ (Finset.univ : Finset (Fin 13)), v ∉ F.biUnion id →
      (F.filter (fun B => v ∈ B)).card = 0 := by
    intro v _ hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B hBF hvB
    exact hv (Finset.mem_biUnion.mpr ⟨B, hBF, hvB⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (F.biUnion id)) hzero]
  have hadd := Finset.sum_add_distrib (s := F.biUnion id)
    (f := fun _ => 1) (g := fun v => (F.filter (fun B => v ∈ B)).card - 1)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  rw [← hadd]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨B, hBF, hvB⟩ := Finset.mem_biUnion.mp hv
  have hpos : 1 ≤ (F.filter (fun B => v ∈ B)).card :=
    Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBF, hvB⟩⟩
  omega

/-- For any pairwise-intersecting linear family `F` (`K_t`), `∑_{v : Fin 13} C(d_F(v), 2) = C(|F|, 2)`. -/
lemma sum_choose_vdeg_of_clique (F : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hclique : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) :
    ∑ v : Fin 13, (F.filter (fun B => v ∈ B)).card.choose 2 = F.card.choose 2 := by
  let P := F.powersetCard 2
  have hP_card : P.card = F.card.choose 2 := Finset.card_powersetCard 2 F
  have hpw : ((Finset.univ : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint
      (fun v => (F.filter (fun B => v ∈ B)).powersetCard 2) := by
    intro u _ v _ huv
    change Disjoint ((F.filter (fun B => u ∈ B)).powersetCard 2)
      ((F.filter (fun B => v ∈ B)).powersetCard 2)
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨h1, hc⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨h2, _⟩ := Finset.mem_powersetCard.mp hp2
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hc
    have hA1 := Finset.mem_filter.mp (h1 (Finset.mem_insert_self A {B}))
    have hB1 := Finset.mem_filter.mp (h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
    have hA2 := Finset.mem_filter.mp (h2 (Finset.mem_insert_self A {B}))
    have hB2 := Finset.mem_filter.mp (h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ A ∩ B := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hA1.2, hB1.2⟩
      · exact Finset.mem_inter.mpr ⟨hA2.2, hB2.2⟩
    have h2le : 2 ≤ (A ∩ B).card := (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub
    have := hlin A hA1.1 B hB1.1 hAB; omega
  have hunion : Finset.univ.biUnion (fun v => (F.filter (fun B => v ∈ B)).powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard, P]
    constructor
    · rintro ⟨v, hsub, hc⟩
      exact ⟨fun B hBp => (Finset.mem_filter.mp (hsub hBp)).1, hc⟩
    · rintro ⟨hsub, hc⟩
      obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hc
      have hAF : A ∈ F := hsub (by simp)
      have hBF : B ∈ F := hsub (by simp)
      obtain ⟨v, hv⟩ := hclique A hAF B hBF hAB
      obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
      refine ⟨v, ?_, hc⟩
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAF, hvA⟩
      · exact Finset.mem_filter.mpr ⟨hBF, hvB⟩
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

/- ## Section 2: Universal Engines (`color_of_hit_schedule`, `exists_offdiag_transport`, `color_of_explicit_matchings`) -/

/-- Helper: removing a matching `M ⊆ E` drops degree of covered vertices by 1 and leaves uncovered
vertices unchanged. -/
lemma deg_sdiff_matching {n : ℕ} (E M : Finset (Finset (Fin n)))
    (hME : M ⊆ E) (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin n) :
    ((E \ M).filter (fun e => v ∈ e)).card + (if ∃ e ∈ M, v ∈ e then 1 else 0) =
      (E.filter (fun e => v ∈ e)).card := by
  have hsub : M.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) := Finset.filter_subset_filter _ hME
  have heq : (E \ M).filter (fun e => v ∈ e) = (E.filter (fun e => v ∈ e)) \ (M.filter (fun e => v ∈ e)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff_of_subset hsub]
  have hMle1 : (M.filter (fun e => v ∈ e)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    by_contra hne
    exact Finset.disjoint_left.mp (hMdisj e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne)
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hle_tot : (M.filter (fun e => v ∈ e)).card ≤ (E.filter (fun e => v ∈ e)).card :=
    Finset.card_le_card hsub
  by_cases hex : ∃ e ∈ M, v ∈ e
  · rw [if_pos hex]
    obtain ⟨e, heM, hve⟩ := hex
    have hpos : 1 ≤ (M.filter (fun e => v ∈ e)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hve⟩⟩
    omega
  · rw [if_neg hex]
    have hzero : (M.filter (fun e => v ∈ e)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e heM hve; exact hex ⟨e, heM, hve⟩
    omega

/-- In any simple 2-graph `E` on `Fin n` and `U = univ \ S`, for any `v ∈ U`,
`deg_{E[U]}(v) + |S| ≥ deg_E(v)`. -/
lemma deg_induced_add_s_ge {n : ℕ} (E : Finset (Finset (Fin n))) (h2 : ∀ e ∈ E, e.card = 2)
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) :
    (E.filter (fun e => v ∈ e)).card ≤
      (E.filter (fun e => v ∈ e ∧ e ⊆ Finset.univ \ S)).card + S.card := by
  have hsub : E.filter (fun e => v ∈ e) ⊆
      E.filter (fun e => v ∈ e ∧ e ⊆ Finset.univ \ S) ∪ S.image (fun w => ({v, w} : Finset (Fin n))) := by
    intro e he
    obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
    by_cases hU : e ⊆ Finset.univ \ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hve, hU⟩)
    · rw [Finset.subset_iff] at hU; push Not at hU
      obtain ⟨w, hwe, hwnot⟩ := hU
      have hwS : w ∈ S := by
        by_contra hns; exact hwnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hns⟩)
      have hvw : v ≠ w := fun h => hv (h ▸ hwS)
      have heq : e = {v, w} := by
        have hp : ({v, w} : Finset (Fin n)) ⊆ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hp (by rw [Finset.card_pair hvw, h2 e heE])).symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwS, heq.symm⟩)
  calc (E.filter (fun e => v ∈ e)).card
      ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ Finset.univ \ S) ∪ S.image (fun w => ({v, w} : Finset (Fin n)))).card :=
        Finset.card_le_card hsub
    _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ Finset.univ \ S)).card + (S.image (fun w => ({v, w} : Finset (Fin n)))).card :=
        Finset.card_union_le _ _
    _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ Finset.univ \ S)).card + S.card :=
        Nat.add_le_add_left Finset.card_image_le _

/-- Combine a proper `k`-coloring of `L_3` with `k` pairwise edge-disjoint matchings `M_0..M_{k-1}`
(where `M_i ⊆ L_2` avoids color support `S_i`) and a `(13 - k)`-edge-coloring of `L_2 \ ⋃ M_i`
into a proper `13`-coloring of `L`! -/
lemma combine_matchings_fournier (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {k : ℕ} (hk : k ≤ 13)
    (colL : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hcolL : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B)
    (M : Fin k → Finset (Finset (Fin 13)))
    (_hML2 : ∀ i, M i ⊆ L.filter fun e => e.card = 2)
    (hMavoid : ∀ i, ∀ e ∈ M i, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), colL A = i → Disjoint e A.1)
    (hMdisj : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (_hMpair : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hrem_col : ∃ cR : ↑((L.filter fun e => e.card = 2) \ Finset.univ.biUnion M) → Fin (13 - k),
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cR A ≠ cR B) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let M_all := (Finset.univ : Finset (Fin k)).biUnion M
  let Erem := L2 \ M_all
  obtain ⟨cR, hcR⟩ := hrem_col
  let c : L → Fin 13 := fun A =>
    if h3 : 3 ≤ A.1.card then
      ⟨(colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h3⟩⟩).1, by have := (colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h3⟩⟩).isLt; omega⟩
    else if hM : ∃ i : Fin k, A.1 ∈ M i then
      ⟨hM.choose.1, by have := hM.choose.isLt; omega⟩
    else
      have hArem : A.1 ∈ Erem := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩, ?_⟩
        intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm; exact hM ⟨i, hi⟩
      ⟨k + (cR ⟨A.1, hArem⟩).1, by have := (cR ⟨A.1, hArem⟩).isLt; omega⟩
  refine ⟨c, fun A B hne hmeet hceq => ?_⟩
  have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval := congrArg Fin.val hceq
  dsimp only [c] at hval
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · rw [dif_pos hA3, dif_pos hB3] at hval
    exact hcolL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩
      (fun h => hne_val (Subtype.mk.inj h)) hmeet (Fin.ext hval)
  · rw [dif_pos hA3, dif_neg hB3] at hval
    by_cases hBM : ∃ i : Fin k, B.1 ∈ M i
    · rw [dif_pos hBM] at hval
      have hi : colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = hBM.choose := Fin.ext hval
      have hd := hMavoid hBM.choose B.1 hBM.choose_spec ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ hi
      exact Finset.not_disjoint_iff_nonempty_inter.mpr (by rwa [Finset.inter_comm]) hd
    · rw [dif_neg hBM] at hval
      dsimp only at hval
      have hlt := (colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩).isLt; omega
  · rw [dif_neg hA3, dif_pos hB3] at hval
    by_cases hAM : ∃ i : Fin k, A.1 ∈ M i
    · rw [dif_pos hAM] at hval
      have hi : colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ = hAM.choose := Fin.ext hval.symm
      have hd := hMavoid hAM.choose A.1 hAM.choose_spec ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ hi
      exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hd
    · rw [dif_neg hAM] at hval
      dsimp only at hval
      have hlt := (colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩).isLt; omega
  · rw [dif_neg hA3, dif_neg hB3] at hval
    by_cases hAM : ∃ i : Fin k, A.1 ∈ M i <;> by_cases hBM : ∃ i : Fin k, B.1 ∈ M i
    · rw [dif_pos hAM, dif_pos hBM] at hval
      have hi : hAM.choose = hBM.choose := Fin.ext hval
      have hBm : B.1 ∈ M hAM.choose := hi ▸ hBM.choose_spec
      exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hMdisj hAM.choose A.1 hAM.choose_spec B.1 hBm hne_val)
    · rw [dif_pos hAM, dif_neg hBM] at hval
      dsimp only at hval
      have hlt := hAM.choose.isLt; omega
    · rw [dif_neg hAM, dif_pos hBM] at hval
      dsimp only at hval
      have hlt := hBM.choose.isLt; omega
    · rw [dif_neg hAM, dif_neg hBM] at hval
      dsimp only at hval
      have hArem : A.1 ∈ Erem := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩,
        fun hm => by obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm; exact hAM ⟨i, hi⟩⟩
      have hBrem : B.1 ∈ Erem := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega⟩,
        fun hm => by obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm; exact hBM ⟨i, hi⟩⟩
      exact hcR ⟨A.1, hArem⟩ ⟨B.1, hBrem⟩ (fun h => hne_val (Subtype.mk.inj h)) hmeet (Fin.ext (by omega))

/-- **UNIVERSAL HIT-SCHEDULE THEOREM (`color_of_hit_schedule`)**:
Given a proper `k`-coloring `colL : L_3 → Fin k` (`1 ≤ k ≤ 12`, supports `S_i`) and target
subsets `T : Fin k → Finset (Fin 13)` with `Disjoint (T i) (S i)` and `(T i).card + (S i).card ≤ 13 - k`,
if every `v : Fin 13` satisfies `deg_{L_2}(v) - hits(v) ≤ 13 - k` AND at most `2` vertices achieve
equality `13 - k`, then `L` is `13`-colorable via `E19FournierProofLocal`! -/
theorem color_of_hit_schedule (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {k : ℕ} (hk : k ≤ 12)
    (colL : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hcolL : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B)
    (S : Fin k → Finset (Fin 13))
    (hS_cov : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)), A.1 ⊆ S (colL A))
    (T : Fin k → Finset (Fin 13))
    (hT_disj : ∀ i, Disjoint (T i) (S i))
    (hT_cap : ∀ i, (T i).Nonempty → (T i).card + (S i).card ≤ 13 - k)
    (hdeg_ub : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card -
        (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ 13 - k)
    (htop_le2 : (Finset.univ.filter fun v : Fin 13 =>
      ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card -
        (Finset.univ.filter fun i : Fin k => v ∈ T i).card = 13 - k).card ≤ 2) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L2 := L.filter fun e => e.card = 2
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  set C := 13 - k
  have hC_pos : 1 ≤ C := by dsimp [C]; omega
  -- Construct matchings M_0, ..., M_{t-1} by induction on t ≤ k
  have hstep : ∀ t ≤ k, ∃ (M : Fin k → Finset (Finset (Fin 13))),
      (∀ i, M i ⊆ L2) ∧
      (∀ i, t ≤ i.1 → M i = ∅) ∧
      (∀ i, ∀ e ∈ M i, e ⊆ Finset.univ \ S i) ∧
      (∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ v : Fin 13,
        ((L2 \ Finset.univ.biUnion M).filter fun e => v ∈ e).card ≤
          max (C - 1) ((L2.filter fun e => v ∈ e).card -
            (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i).card)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, fun v => ?_⟩
      have hbi : (Finset.univ : Finset (Fin k)).biUnion (fun _ => (∅ : Finset (Finset (Fin 13)))) = ∅ := by
        ext e; simp
      have hfilt : (Finset.univ.filter fun i : Fin k => i.1 < 0 ∧ v ∈ T i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h, _⟩; omega
      rw [hbi, Finset.sdiff_empty, hfilt, Finset.card_empty, Nat.sub_zero]
      exact le_max_right _ _
    | succ t ih =>
      intro ht
      obtain ⟨M, hML2, hMzero, hMsub, hMdisj, hMpair, hdeg_prev⟩ := ih (by omega)
      let i0 : Fin k := ⟨t, by omega⟩
      set Ecur := L2 \ Finset.univ.biUnion M
      have hEcur_sub : Ecur ⊆ L2 := Finset.sdiff_subset
      have h2cur : ∀ e ∈ Ecur, e.card = 2 := fun e he => h2L2 e (hEcur_sub he)
      let U0 := (Finset.univ : Finset (Fin 13)) \ S i0
      let T0 := (T i0).filter (fun v => C ≤ (Ecur.filter fun e => v ∈ e).card)
      have hT0_sub : T0 ⊆ U0 := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hT_disj i0) (Finset.mem_filter.mp hv).1⟩
      have hT0_deg : ∀ v ∈ T0, T0.card ≤ (Ecur.filter fun e => v ∈ e ∧ e ⊆ U0).card := by
        intro v hv
        have hvC : C ≤ (Ecur.filter fun e => v ∈ e).card := (Finset.mem_filter.mp hv).2
        have hvNotS : v ∉ S i0 := (Finset.mem_sdiff.mp (hT0_sub hv)).2
        have hind := deg_induced_add_s_ge Ecur h2cur (S i0) v hvNotS
        have hTle : T0.card ≤ (T i0).card := Finset.card_le_card (Finset.filter_subset _ _)
        have hcap := hT_cap i0 ⟨v, (Finset.mem_filter.mp hv).1⟩
        change (T i0).card + (S i0).card ≤ C at hcap
        change (Ecur.filter fun e => v ∈ e).card ≤ (Ecur.filter fun e => v ∈ e ∧ e ⊆ U0).card + (S i0).card at hind
        omega
      obtain ⟨Mi0, hMi0_E, hMi0_U, hMi0_disj, hMi0_cov⟩ :=
        E19FournierProofLocal.exists_matching_covering_of_deg_ge_card Ecur h2cur T0.card U0 T0 rfl hT0_sub hT0_deg
      let M' : Fin k → Finset (Finset (Fin 13)) := fun i => if i = i0 then Mi0 else M i
      have hMi0_disj_prev : ∀ j : Fin k, j ≠ i0 → Disjoint Mi0 (M j) := by
        intro j hne
        rw [Finset.disjoint_left]; intro e heM hej
        have heE := hMi0_E heM
        exact (Finset.mem_sdiff.mp heE).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hej⟩)
      have hbi_eq : Finset.univ.biUnion M' = Finset.univ.biUnion M ∪ Mi0 := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, M']
        constructor
        · rintro ⟨i, hi⟩
          by_cases h : i = i0
          · rw [if_pos h] at hi; exact Or.inr hi
          · rw [if_neg h] at hi; exact Or.inl ⟨i, hi⟩
        · rintro (⟨i, hi⟩ | he)
          · by_cases h : i = i0
            · subst h; rw [hMzero i0 (le_refl t)] at hi; exact (Finset.notMem_empty _ hi).elim
            · exact ⟨i, by rw [if_neg h]; exact hi⟩
          · exact ⟨i0, by rw [if_pos rfl]; exact he⟩
      have hEnew : L2 \ Finset.univ.biUnion M' = Ecur \ Mi0 := by
        rw [hbi_eq]; ext e; simp only [Ecur, Finset.mem_sdiff, Finset.mem_union]; tauto
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [M']; split_ifs
        · exact hMi0_E.trans hEcur_sub
        · exact hML2 i
      · intro i hi; dsimp only [M']
        have hne : i ≠ i0 := fun h => by subst h; dsimp [i0] at hi; omega
        rw [if_neg hne]; exact hMzero i (by omega)
      · intro i; dsimp only [M']; split_ifs with h
        · subst h; exact hMi0_U
        · exact hMsub i
      · intro i; dsimp only [M']; split_ifs
        · exact hMi0_disj
        · exact hMdisj i
      · intro i j hij; dsimp only [M']
        by_cases hi : i = i0
        · subst hi; rw [if_pos rfl, if_neg hij.symm]; exact hMi0_disj_prev j hij.symm
        · by_cases hj : j = i0
          · subst hj; rw [if_neg hi, if_pos rfl]; exact (hMi0_disj_prev i hi).symm
          · rw [if_neg hi, if_neg hj]; exact hMpair i j hij
      · intro v
        rw [hEnew]
        have hdrop := deg_sdiff_matching Ecur Mi0 hMi0_E hMi0_disj v
        have hprev := hdeg_prev v
        by_cases hvT : v ∈ T i0
        · have hcnt : (Finset.univ.filter fun i : Fin k => i.1 < t + 1 ∧ v ∈ T i).card =
              (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i).card + 1 := by
            have heq : (Finset.univ.filter fun i : Fin k => i.1 < t + 1 ∧ v ∈ T i) =
                insert i0 (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hv'⟩
                by_cases h : i.1 = t
                · left; exact Fin.ext h
                · right; exact ⟨by omega, hv'⟩
              · rintro (rfl | ⟨hlt, hv'⟩)
                · exact ⟨by dsimp [i0]; omega, hvT⟩
                · exact ⟨by omega, hv'⟩
            have hnot : i0 ∉ (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i) := by
              simp [i0]
            rw [heq, Finset.card_insert_of_notMem hnot]
          rw [hcnt]
          by_cases hvC : C ≤ (Ecur.filter fun e => v ∈ e).card
          · have hcov_v : ∃ e ∈ Mi0, v ∈ e := hMi0_cov v (Finset.mem_filter.mpr ⟨hvT, hvC⟩)
            rw [if_pos hcov_v] at hdrop
            omega
          · omega
        · have hcnt : (Finset.univ.filter fun i : Fin k => i.1 < t + 1 ∧ v ∈ T i) =
              (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hv'⟩
              refine ⟨?_, hv'⟩
              by_contra hge
              have hieq : i = i0 := Fin.ext (by dsimp [i0]; omega)
              exact hvT (hieq ▸ hv')
            · rintro ⟨hlt, hv'⟩; exact ⟨by omega, hv'⟩
          rw [hcnt]; omega
  obtain ⟨M, hML2, _, hMsub, hMdisj, hMpair, hdeg_final⟩ := hstep k (le_refl k)
  set Erem := L2 \ Finset.univ.biUnion M
  have h2rem : ∀ e ∈ Erem, e.card = 2 := fun e he => h2L2 e (Finset.sdiff_subset he)
  have hfilt_eq : ∀ v : Fin 13,
      (Finset.univ.filter fun i : Fin k => i.1 < k ∧ v ∈ T i) =
      (Finset.univ.filter fun i : Fin k => v ∈ T i) := fun v => by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _; exact i.isLt
  have hdeg_leC : ∀ v : Fin 13, (Erem.filter fun e => v ∈ e).card ≤ C := by
    intro v
    have h1 := hdeg_final v; rw [hfilt_eq v] at h1
    have h2 := hdeg_ub v; change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ C at h2
    omega
  have hforest : ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v => (Erem.filter fun e => v ∈ e).card = C) →
      B.Nonempty → ∃ x ∈ B, (Erem.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hBsub hBne
    have hTop_sub : Finset.univ.filter (fun v => (Erem.filter fun e => v ∈ e).card = C) ⊆
        Finset.univ.filter (fun v => (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin k => v ∈ T i).card = C) := by
      intro v hv
      have hvC := (Finset.mem_filter.mp hv).2
      have h1 := hdeg_final v; rw [hfilt_eq v] at h1
      have h2 := hdeg_ub v; change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ C at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hB_le2 : B.card ≤ 2 := (Finset.card_le_card (hBsub.trans hTop_sub)).trans htop_le2
    obtain ⟨x, hxB⟩ := hBne
    refine ⟨x, hxB, ?_⟩
    have hsub_img : Erem.filter (fun e => x ∈ e ∧ e ⊆ B) ⊆ (B.erase x).image (fun y => ({x, y} : Finset (Fin 13))) := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := Finset.mem_filter.mp he
      have her1 : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe, h2rem e heE]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp her1
      have hy_mem : y ∈ e.erase x := hy_eq ▸ Finset.mem_singleton_self y
      have hye : y ∈ e := (Finset.mem_erase.mp hy_mem).2
      have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
      have heeq : e = {x, y} := by rw [← Finset.insert_erase hxe, hy_eq]
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, heB hye⟩, heeq.symm⟩
    have hle := (Finset.card_le_card hsub_img).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hxB] at hle; omega
  have hrem_col := E19FournierProofLocal.fournier_edge_coloring Erem C h2rem hdeg_leC hforest
  refine combine_matchings_fournier L hsize (by omega) colL hcolL M hML2 ?_ hMdisj hMpair hrem_col
  intro i e heM A hcolA
  have heU := hMsub i e heM
  rw [Finset.disjoint_left]; intro z hze hzA
  exact (Finset.mem_sdiff.mp (heU hze)).2 (hcolA ▸ hS_cov A hzA)

/-- **UNIVERSAL ZERO-DIAGONAL TRANSPORT LEMMA (`exists_offdiag_transport`)**:
For any `k : ℕ` and `a b : Fin k → ℕ` with `∀ j, b j ≤ (∑ i, a i) - a j` and `∑ j, b j ≤ ∑ i, a i`,
there exists `f : Fin k → Fin k → ℕ` with `∀ i, f i i = 0`, `∀ i, ∑ j, f i j ≤ a i`, and `∀ j, ∑ i, f i j = b j`. -/
lemma exists_offdiag_transport {k : ℕ} :
    ∀ (N : ℕ) (a b : Fin k → ℕ),
      ∑ j, b j = N →
      (∀ j, b j ≤ (∑ i, a i) - a j) →
      ∑ j, b j ≤ ∑ i, a i →
      ∃ f : Fin k → Fin k → ℕ,
        (∀ i, f i i = 0) ∧
        (∀ i, ∑ j, f i j ≤ a i) ∧
        (∀ j, ∑ i, f i j = b j) := by
  intro N
  induction N with
  | zero =>
    intro a b hN _ _
    have hb0 : ∀ j, b j = 0 := fun j => by
      have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    exact ⟨fun _ _ => 0, fun _ => rfl, fun _ => by simp, fun j => by simp [hb0 j]⟩
  | succ N ih =>
    intro a b hN hcol htot
    -- Step 1: Pick (i0, j0) with i0 ≠ j0, a i0 > 0, b j0 > 0 preserving all invariants!
    have hex_pair : ∃ i0 j0 : Fin k, i0 ≠ j0 ∧ 0 < a i0 ∧ 0 < b j0 ∧
        ∀ j : Fin k, (if j = j0 then b j - 1 else b j) ≤
          (∑ i, (if i = i0 then a i - 1 else a i)) - (if j = i0 then a j - 1 else a j) := by
      have hsum_dec : ∀ (i0 : Fin k), 0 < a i0 →
          ∑ i, (if i = i0 then a i - 1 else a i) = (∑ i, a i) - 1 := by
        intro i0 ha0
        have h1 := Finset.add_sum_erase Finset.univ (fun i => if i = i0 then a i - 1 else a i) (Finset.mem_univ i0)
        have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i0)
        have h3 : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then a i - 1 else a i) =
            ∑ i ∈ Finset.univ.erase i0, a i :=
          Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]
        rw [if_pos rfl, h3] at h1
        omega
      by_cases htight : ∃ j0 : Fin k, 0 < b j0 ∧ b j0 = (∑ i, a i) - a j0
      · obtain ⟨j0, hbj0, htj0⟩ := htight
        by_cases htight2 : ∃ j1 : Fin k, j1 ≠ j0 ∧ 0 < b j1 ∧ b j1 = (∑ i, a i) - a j1
        · obtain ⟨j1, hne, hbj1, htj1⟩ := htight2
          -- Two tight columns -> sum a ≤ a j0 + a j1 -> all other a = 0 and all other b = 0!
          have hb_pair : b j0 + b j1 ≤ ∑ j, b j := by
            have hsub : ({j0, j1} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := b) hsub (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair hne.symm] at hle
          have ha_pair : a j0 + a j1 ≤ ∑ i, a i := by
            have hsub : ({j0, j1} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := a) hsub (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair hne.symm] at hle
          have ha_eq : a j0 + a j1 = ∑ i, a i := by omega
          have hb_eq : b j0 + b j1 = ∑ j, b j := by omega
          have haj1_pos : 0 < a j1 := by omega
          refine ⟨j1, j0, hne, haj1_pos, hbj0, fun j => ?_⟩
          rw [hsum_dec j1 haj1_pos]
          by_cases hj0 : j = j0
          · rw [hj0, if_pos rfl, if_neg hne.symm]; omega
          · by_cases hj1 : j = j1
            · rw [hj1, if_neg hne, if_pos rfl]; omega
            · rw [if_neg hj0, if_neg hj1]
              have hbj_zero : b j = 0 := by
                have hsub : ({j0, j1, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := b) hsub (fun _ _ _ => Nat.zero_le _)
                rw [Finset.sum_insert (by simp [hne.symm, Ne.symm hj0]), Finset.sum_pair (Ne.symm hj1)] at hle
                omega
              omega
        · push Not at htight2
          -- Unique tight j0: pick any i0 ≠ j0 with a i0 > 0
          have hex_i : ∃ i0 : Fin k, i0 ≠ j0 ∧ 0 < a i0 := by
            by_contra hall; push Not at hall
            have hzero : ∑ i ∈ Finset.univ.erase j0, a i = 0 :=
              Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hall i (Finset.mem_erase.mp hi).1)
            have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j0)
            omega
          obtain ⟨i0, hne, hai0⟩ := hex_i
          refine ⟨i0, j0, hne, hai0, hbj0, fun j => ?_⟩
          rw [hsum_dec i0 hai0]
          by_cases hj0 : j = j0
          · rw [hj0, if_pos rfl, if_neg hne.symm]; omega
          · by_cases hi0 : j = i0
            · rw [hi0, if_neg hne, if_pos rfl]; have := hcol i0; omega
            · rw [if_neg hj0, if_neg hi0]
              by_cases hbj : b j = 0
              · omega
              · have hlt := htight2 j hj0 (by omega); have hle := hcol j; omega
      · push Not at htight
        have hex_j : ∃ j0 : Fin k, 0 < b j0 := by
          by_contra hall; push Not at hall
          have hzero : ∑ j : Fin k, b j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
          omega
        obtain ⟨j0, hbj0⟩ := hex_j
        have hex_i : ∃ i0 : Fin k, i0 ≠ j0 ∧ 0 < a i0 := by
          by_contra hall; push Not at hall
          have hzero : ∑ i ∈ Finset.univ.erase j0, a i = 0 :=
            Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hall i (Finset.mem_erase.mp hi).1)
          have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j0)
          have := hcol j0; omega
        obtain ⟨i0, hne, hai0⟩ := hex_i
        refine ⟨i0, j0, hne, hai0, hbj0, fun j => ?_⟩
        rw [hsum_dec i0 hai0]
        by_cases hj0 : j = j0
        · rw [hj0, if_pos rfl, if_neg hne.symm]; have := hcol j0; omega
        · by_cases hi0 : j = i0
          · rw [hi0, if_neg hne, if_pos rfl]; have := hcol i0; omega
          · rw [if_neg hj0, if_neg hi0]
            by_cases hbj : b j = 0
            · omega
            · have hneq := htight j (by omega); have hle := hcol j; omega
    obtain ⟨i0, j0, hne, hai0, hbj0, hinv⟩ := hex_pair
    let a' : Fin k → ℕ := fun i => if i = i0 then a i - 1 else a i
    let b' : Fin k → ℕ := fun j => if j = j0 then b j - 1 else b j
    have ha'_sum : ∑ i, a' i = (∑ i, a i) - 1 := by
      have h1 := Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i0)
      have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i0)
      have h3 : ∑ i ∈ Finset.univ.erase i0, a' i = ∑ i ∈ Finset.univ.erase i0, a i :=
        Finset.sum_congr rfl fun i hi => by dsimp [a']; rw [if_neg (Finset.mem_erase.mp hi).1]
      have h0 : a' i0 = a i0 - 1 := if_pos rfl
      rw [h0, h3] at h1; omega
    have hb'_sum : ∑ j, b' j = N := by
      have h1 := Finset.add_sum_erase Finset.univ b' (Finset.mem_univ j0)
      have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ j0)
      have h3 : ∑ j ∈ Finset.univ.erase j0, b' j = ∑ j ∈ Finset.univ.erase j0, b j :=
        Finset.sum_congr rfl fun j hj => by dsimp [b']; rw [if_neg (Finset.mem_erase.mp hj).1]
      have h0 : b' j0 = b j0 - 1 := if_pos rfl
      rw [h0, h3] at h1; omega
    obtain ⟨f, hdiag, hrow, hcolf⟩ := ih a' b' hb'_sum hinv (by omega)
    let f' : Fin k → Fin k → ℕ := fun i j => if i = i0 ∧ j = j0 then f i j + 1 else f i j
    refine ⟨f', ?_, ?_, ?_⟩
    · intro i; dsimp only [f']
      have hnot : ¬ (i = i0 ∧ i = j0) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
      rw [if_neg hnot]; exact hdiag i
    · intro i
      by_cases hi : i = i0
      · rw [hi]
        have h1 := Finset.add_sum_erase Finset.univ (f' i0) (Finset.mem_univ j0)
        have h2 := Finset.add_sum_erase Finset.univ (f i0) (Finset.mem_univ j0)
        have h3 : ∑ j ∈ Finset.univ.erase j0, f' i0 j = ∑ j ∈ Finset.univ.erase j0, f i0 j :=
          Finset.sum_congr rfl fun j hj => by
            dsimp [f']; rw [if_neg (fun h => (Finset.mem_erase.mp hj).1 h.2)]
        have h0 : f' i0 j0 = f i0 j0 + 1 := by simp [f']
        have hri := hrow i0; dsimp only [a'] at hri; rw [if_pos rfl] at hri
        omega
      · have h3 : ∑ j, f' i j = ∑ j, f i j :=
          Finset.sum_congr rfl fun j _ => by dsimp [f']; rw [if_neg (fun h => hi h.1)]
        have hri := hrow i; dsimp only [a'] at hri; rw [if_neg hi] at hri
        omega
    · intro j
      by_cases hj : j = j0
      · rw [hj]
        have h1 := Finset.add_sum_erase Finset.univ (fun i => f' i j0) (Finset.mem_univ i0)
        have h2 := Finset.add_sum_erase Finset.univ (fun i => f i j0) (Finset.mem_univ i0)
        have h3 : ∑ i ∈ Finset.univ.erase i0, f' i j0 = ∑ i ∈ Finset.univ.erase i0, f i j0 :=
          Finset.sum_congr rfl fun i hi => by
            dsimp [f']; rw [if_neg (fun h => (Finset.mem_erase.mp hi).1 h.1)]
        have h0 : f' i0 j0 = f i0 j0 + 1 := by simp [f']
        have hcj := hcolf j0; dsimp only [b'] at hcj; rw [if_pos rfl] at hcj
        omega
      · have h3 : ∑ i, f' i j = ∑ i, f i j :=
          Finset.sum_congr rfl fun i _ => by dsimp [f']; rw [if_neg (fun h => hj h.2)]
        have hcj := hcolf j; dsimp only [b'] at hcj; rw [if_neg hj] at hcj
        omega

/-- Partition any `Finset α` into `k` pairwise-disjoint subsets of prescribed sizes `w : Fin k → ℕ`
whenever `∑ j, w j ≤ s.card` (covering all of `s` when `∑ j, w j = s.card`). -/
lemma exists_finset_partition {α : Type*} :
    ∀ (k : ℕ) (s : Finset α) (w : Fin k → ℕ), ∑ j, w j ≤ s.card →
      ∃ P : Fin k → Finset α,
        (∀ j, P j ⊆ s) ∧
        (∀ j, (P j).card = w j) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) := by
  intro k
  induction k with
  | zero =>
    intro s _ _
    exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro s w hsum
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : w (Fin.last k) ≤ s.card := by omega
    obtain ⟨Plast, hPlast_sub, hPlast_card⟩ := Finset.exists_subset_card_eq hlast
    have hrem : ∑ j : Fin k, w j.castSucc ≤ (s \ Plast).card := by
      rw [Finset.card_sdiff_of_subset hPlast_sub, hPlast_card]; omega
    obtain ⟨P', hP'sub, hP'card, hP'disj⟩ := ih (s \ Plast) (fun j => w j.castSucc) hrem
    let P : Fin (k + 1) → Finset α := fun j =>
      if h : j.1 < k then P' ⟨j.1, h⟩ else Plast
    refine ⟨P, ?_, ?_, ?_⟩
    · intro j; dsimp only [P]; split_ifs with h
      · exact (hP'sub ⟨j.1, h⟩).trans Finset.sdiff_subset
      · exact hPlast_sub
    · intro j; dsimp only [P]; split_ifs with h
      · exact hP'card ⟨j.1, h⟩
      · have hj : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        subst hj; exact hPlast_card
    · intro j₁ j₂ hne; dsimp only [P]
      by_cases h1 : j₁.1 < k <;> by_cases h2 : j₂.1 < k
      · rw [dif_pos h1, dif_pos h2]
        exact hP'disj ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))
      · rw [dif_pos h1, dif_neg h2]
        exact Disjoint.mono_left (hP'sub ⟨j₁.1, h1⟩) disjoint_sdiff_self_left
      · rw [dif_neg h1, dif_pos h2]
        exact Disjoint.mono_right (hP'sub ⟨j₂.1, h2⟩) disjoint_sdiff_self_right
      · exfalso; exact hne (Fin.ext (by omega))

/-- Exact partition of `s` when `∑ j, w j = s.card`: every `x ∈ s` belongs to a unique `P j`. -/
lemma mem_biUnion_of_partition_eq {α : Type*} [DecidableEq α] {k : ℕ} {s : Finset α} {w : Fin k → ℕ}
    {P : Fin k → Finset α} (hsub : ∀ j, P j ⊆ s) (hcard : ∀ j, (P j).card = w j)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) (hsum : ∑ j, w j = s.card) :
    Finset.univ.biUnion P = s := by
  refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun j _ => hsub j) ?_
  rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne)]
  simp only [hcard, hsum, le_refl]

/-- Elementary `Fin k` interval allocation: given `lo hi : Fin k → ℕ` with `∀ j, lo j ≤ hi j`
and `∑ j, lo j ≤ S ≤ ∑ j, hi j`, there exists `x : Fin k → ℕ` with `∀ j, lo j ≤ x j ≤ hi j` and `∑ j, x j = S`. -/
lemma exists_vec_between {k : ℕ} :
    ∀ (lo hi : Fin k → ℕ) (S : ℕ),
      (∀ j, lo j ≤ hi j) → ∑ j, lo j ≤ S → S ≤ ∑ j, hi j →
      ∃ x : Fin k → ℕ, (∀ j, lo j ≤ x j ∧ x j ≤ hi j) ∧ ∑ j, x j = S := by
  induction k with
  | zero =>
    intro lo hi S _ _ hhi
    simp at hhi
    exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp [hhi]⟩
  | succ k ih =>
    intro lo hi S hle hlo hhi
    rw [Fin.sum_univ_castSucc] at hlo hhi
    let xlast := min (hi (Fin.last k)) (S - ∑ j : Fin k, lo j.castSucc)
    have hxl_lo : lo (Fin.last k) ≤ xlast := by
      dsimp only [xlast]; exact le_min (hle (Fin.last k)) (by omega)
    have hxl_hi : xlast ≤ hi (Fin.last k) := min_le_left _ _
    have hS'lo : ∑ j : Fin k, lo j.castSucc ≤ S - xlast := by dsimp only [xlast]; omega
    have hS'hi : S - xlast ≤ ∑ j : Fin k, hi j.castSucc := by
      have hsum_le : ∑ j : Fin k, lo j.castSucc ≤ ∑ j : Fin k, hi j.castSucc :=
        Finset.sum_le_sum fun j _ => hle j.castSucc
      dsimp only [xlast]
      by_cases h : hi (Fin.last k) ≤ S - ∑ j : Fin k, lo j.castSucc
      · rw [min_eq_left h]; omega
      · rw [min_eq_right (by omega)]; omega
    obtain ⟨x', hx', hsum'⟩ := ih (fun j => lo j.castSucc) (fun j => hi j.castSucc) (S - xlast)
      (fun j => hle j.castSucc) hS'lo hS'hi
    let x : Fin (k + 1) → ℕ := fun j => if h : j.1 < k then x' ⟨j.1, h⟩ else xlast
    refine ⟨x, ?_, ?_⟩
    · intro j; dsimp only [x]; split_ifs with h
      · exact hx' ⟨j.1, h⟩
      · have hj : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        subst hj; exact ⟨hxl_lo, hxl_hi⟩
    · rw [Fin.sum_univ_castSucc]
      have hcast : ∑ j : Fin k, x j.castSucc = ∑ j : Fin k, x' j :=
        Finset.sum_congr rfl fun j _ => by dsimp only [x]; simp only [Fin.val_castSucc]; rw [dif_pos j.isLt]
      have hlast_eq : x (Fin.last k) = xlast := by dsimp only [x]; rw [dif_neg (by simp)]
      rw [hcast, hlast_eq, hsum']; dsimp only [xlast]; omega

/- ## Section 3: Analytic Branch 1 — Large-Block Peeling (`m + 1 ≤ |B_0|`, `11 ≤ |⋃ L_3|`) -/

theorem color_of_large_block (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hm_le : (L.filter fun b => 3 ≤ b.card).card ≤ 5)
    (hU11 : 11 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hbig : ∃ B0 ∈ L.filter (fun b => 3 ≤ b.card),
      (L.filter fun b => 3 ≤ b.card).card + 1 ≤ B0.card) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun e => e.card = 2
  obtain ⟨B0, hB0, hB0_sz⟩ := hbig
  set m := L3.card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨B0, hB0⟩
  have hm_le5 : m ≤ 5 := hm_le
  -- Index L3 by Fin m with eqv B0 = 0
  let eqv : L3 ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe L3)
  let iB0 : Fin m := eqv ⟨B0, hB0⟩
  let S : Fin m → Finset (Fin 13) := fun i => (eqv.symm i).1
  let W : Finset (Fin 13) := Finset.univ \ B0
  have hW_card : W.card = 13 - B0.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B0), Finset.card_univ, Fintype.card_fin]
  let T : Fin m → Finset (Fin 13) := fun i => if i = iB0 then ∅ else W \ S i
  refine color_of_hit_schedule L hsize (by omega) eqv
    (fun A B hne _ heq => hne (eqv.injective heq)) S
    (fun A => by dsimp only [S]; rw [Equiv.symm_apply_apply]) T ?_ ?_ ?_ ?_
  · intro i; dsimp only [T]; split_ifs
    · exact Finset.disjoint_empty_left _
    · exact disjoint_sdiff_self_left
  · intro i hTi; dsimp only [T] at hTi ⊢; split_ifs with hi
    · rw [if_pos hi] at hTi; exact (Finset.not_nonempty_empty hTi).elim
    · -- i ≠ iB0: |W \ S i| + |S i| = |W| + |S i ∩ B0| ≤ (13 - B0.card) + 1 ≤ 13 - m!
      have hne : S i ≠ B0 := fun h => hi (by
        have h1 : eqv.symm i = ⟨B0, hB0⟩ := Subtype.ext h
        have h2 := congrArg eqv h1
        simpa [iB0] using h2)
      have hinter : (S i ∩ B0).card ≤ 1 :=
        hlin (S i) (Finset.mem_filter.mp (eqv.symm i).2).1 B0 (Finset.mem_filter.mp hB0).1 hne
      have hcap : (W \ S i).card + (S i).card = W.card + (S i ∩ B0).card := by
        have h1 : (W \ S i).card + (W ∩ S i).card = W.card := Finset.card_sdiff_add_card_inter W (S i)
        have h2 : (W ∩ S i).card + (S i ∩ B0).card = (S i).card := by
          have hd : Disjoint (W ∩ S i) (S i ∩ B0) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).1).2 (Finset.mem_inter.mp hz2).2
          have hu : (W ∩ S i) ∪ (S i ∩ B0) = S i := by
            ext z; simp only [W, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        omega
      omega
  · -- Degree upper bound: every v ∈ ⋃ L3 reaches ≤ 12 - m, every v ∉ ⋃ L3 reaches ≤ 13 - m!
    intro v
    change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin m => v ∈ T i).card ≤ 13 - m
    have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
    change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
    by_cases hvB0 : v ∈ B0
    · have hge : B0.card - 1 ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) :=
        Finset.single_le_sum (f := fun B : Finset (Fin 13) => B.card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hB0, hvB0⟩)
      omega
    · have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB0⟩
      have hhits_eq : (Finset.univ.filter fun i : Fin m => v ∈ T i).card +
          (L3.filter fun b => v ∈ b).card + 1 = m := by
        -- Every i ≠ iB0 has v ∈ T i ↔ v ∉ S i!
        have h1 : (Finset.univ.filter fun i : Fin m => v ∈ T i).card +
            (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i).card = m - 1 := by
          have hd : Disjoint (Finset.univ.filter fun i : Fin m => v ∈ T i)
              (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have hT := (Finset.mem_filter.mp h1).2
            obtain ⟨hne, hvS⟩ := (Finset.mem_filter.mp h2).2
            dsimp only [T] at hT; rw [if_neg hne] at hT
            exact (Finset.mem_sdiff.mp hT).2 hvS
          have hu : (Finset.univ.filter fun i : Fin m => v ∈ T i) ∪
              (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i) = Finset.univ.erase iB0 := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T]
            by_cases hi : i = iB0
            · subst hi; simp
            · rw [if_neg hi]; simp only [Finset.mem_sdiff, hvW, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        have h2 : (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i).card =
            (L3.filter fun b => v ∈ b).card := by
          refine Finset.card_bij (fun i _ => S i) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨(eqv.symm i).2, (Finset.mem_filter.mp hi).2.2⟩
          · intro i₁ _ i₂ _ h; exact eqv.symm.injective (Subtype.ext h)
          · intro B hB
            obtain ⟨hBL3, hvB⟩ := Finset.mem_filter.mp hB
            refine ⟨eqv ⟨B, hBL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · intro heq; have : (⟨B, hBL3⟩ : L3) = ⟨B0, hB0⟩ := eqv.injective heq
              exact hvB0 (Subtype.mk.inj this ▸ hvB)
            · dsimp only [S]; rw [Equiv.symm_apply_apply]; exact hvB
            · dsimp only [S]; rw [Equiv.symm_apply_apply]
        omega
      have h2d : 2 * (L3.filter fun b => v ∈ b).card ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := by
        calc 2 * (L3.filter fun b => v ∈ b).card = ∑ _B ∈ L3.filter (fun b => v ∈ b), 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := Finset.sum_le_sum fun B hB => by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2; omega
      omega
  · -- Top set ⊆ univ \ L3.biUnion id (size ≤ 2 since 11 ≤ |⋃ L3|!)
    change (Finset.univ.filter fun v : Fin 13 =>
        (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin m => v ∈ T i).card = 13 - m).card ≤ 2
    have hsub : (Finset.univ.filter fun v : Fin 13 =>
        (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin m => v ∈ T i).card = 13 - m) ⊆
        Finset.univ \ L3.biUnion id := by
      intro v hv
      have hEq := (Finset.mem_filter.mp hv).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvU => ?_⟩
      have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
      change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
      by_cases hvB0 : v ∈ B0
      · have hge : B0.card - 1 ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) :=
          Finset.single_le_sum (f := fun B : Finset (Fin 13) => B.card - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hB0, hvB0⟩)
        omega
      · have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB0⟩
        obtain ⟨B1, hB1L3, hvB1⟩ := Finset.mem_biUnion.mp hvU
        have hpos_d : 1 ≤ (L3.filter fun b => v ∈ b).card :=
          Finset.card_pos.mpr ⟨B1, Finset.mem_filter.mpr ⟨hB1L3, hvB1⟩⟩
        have hhits_eq : (Finset.univ.filter fun i : Fin m => v ∈ T i).card +
            (L3.filter fun b => v ∈ b).card + 1 = m := by
          have h1 : (Finset.univ.filter fun i : Fin m => v ∈ T i).card +
              (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i).card = m - 1 := by
            have hd : Disjoint (Finset.univ.filter fun i : Fin m => v ∈ T i)
                (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              have hT := (Finset.mem_filter.mp h1).2
              obtain ⟨hne, hvS⟩ := (Finset.mem_filter.mp h2).2
              dsimp only [T] at hT; rw [if_neg hne] at hT
              exact (Finset.mem_sdiff.mp hT).2 hvS
            have hu : (Finset.univ.filter fun i : Fin m => v ∈ T i) ∪
                (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i) = Finset.univ.erase iB0 := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T]
              by_cases hi : i = iB0
              · subst hi; simp
              · rw [if_neg hi]; simp only [Finset.mem_sdiff, hvW, true_and]; tauto
            rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
          have h2 : (Finset.univ.filter fun i : Fin m => i ≠ iB0 ∧ v ∈ S i).card =
              (L3.filter fun b => v ∈ b).card := by
            refine Finset.card_bij (fun i _ => S i) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨(eqv.symm i).2, (Finset.mem_filter.mp hi).2.2⟩
            · intro i₁ _ i₂ _ h; exact eqv.symm.injective (Subtype.ext h)
            · intro B hB
              obtain ⟨hBL3, hvB⟩ := Finset.mem_filter.mp hB
              refine ⟨eqv ⟨B, hBL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · intro heq; have : (⟨B, hBL3⟩ : L3) = ⟨B0, hB0⟩ := eqv.injective heq
                exact hvB0 (Subtype.mk.inj this ▸ hvB)
              · dsimp only [S]; rw [Equiv.symm_apply_apply]; exact hvB
              · dsimp only [S]; rw [Equiv.symm_apply_apply]
          omega
        have h2d : 2 * (L3.filter fun b => v ∈ b).card ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := by
          calc 2 * (L3.filter fun b => v ∈ b).card = ∑ _B ∈ L3.filter (fun b => v ∈ b), 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2; omega
        omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega

/- ## Section 3b: Helper Lemmas for Color Supports, `D_10`, `D_9`, and `sum_card_L3 ≤ 19` -/

lemma sum_card_L3_le_19 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (h55 : 55 ≤ L.card)
    (hm5 : (L.filter fun b => 3 ≤ b.card).card ≤ 5) :
    ∑ B ∈ L.filter (fun b => 3 ≤ b.card), B.card ≤ 19 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  have hex := sum_excess_le_23 L hsize hlin hcov h55
  have hpt : ∀ B ∈ L3, 3 * B.card ≤ (B.card.choose 2 - 1) + 7 := by
    intro B hB
    have h3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
    have h5 : B.card ≤ 5 := hle5 B (Finset.mem_filter.mp hB).1
    have hcases : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide
  have hsum_le := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_le
  change ∑ B ∈ L3, (B.card.choose 2 - 1) ≤ 23 at hex
  omega

lemma card_five_blocks_le_one (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hm5 : (L.filter fun b => 3 ≤ b.card).card = 5) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => b.card = 5).card ≤ 1 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set L5 := L3.filter fun b => b.card = 5
  set Lrest := L3.filter fun b => b.card ≠ 5
  have hex := sum_excess_le_23 L hsize hlin hcov h55
  change ∑ B ∈ L3, (B.card.choose 2 - 1) ≤ 23 at hex
  have hd : Disjoint L5 Lrest := by
    rw [Finset.disjoint_left]; intro B h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : L5 ∪ Lrest = L3 := by
    ext B; simp only [L5, Lrest, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard : L5.card + Lrest.card = 5 := by
    rw [← Finset.card_union_of_disjoint hd, hu]; exact hm5
  rw [← hu, Finset.sum_union hd] at hex
  have hsum5 : ∑ B ∈ L5, (B.card.choose 2 - 1) = 9 * L5.card := by
    calc ∑ B ∈ L5, (B.card.choose 2 - 1)
        = ∑ _B ∈ L5, 9 := Finset.sum_congr rfl fun B hB => by
            rw [(Finset.mem_filter.mp hB).2]; decide
      _ = 9 * L5.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumr : 2 * Lrest.card ≤ ∑ B ∈ Lrest, (B.card.choose 2 - 1) := by
    calc 2 * Lrest.card = ∑ _B ∈ Lrest, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ Lrest, (B.card.choose 2 - 1) := Finset.sum_le_sum fun B hB => by
          have h3 : 3 ≤ B.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
          have hch : (3 : ℕ).choose 2 ≤ B.card.choose 2 := Nat.choose_le_choose 2 h3
          have h32 : (3 : ℕ).choose 2 = 3 := rfl
          omega
  omega

/-- Properties of supports `S i = (L3.filter (col = i)).biUnion id` for any proper `k`-coloring of `L3`. -/
lemma color_supports_props (L3 : Finset (Finset (Fin 13)))
    {k : ℕ} (colL : ↑L3 → Fin k)
    (hcolL : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B)
    (C : Fin k → Finset (Finset (Fin 13)))
    (hC : ∀ i, C i = L3.filter (fun B => ∃ h : B ∈ L3, colL ⟨B, h⟩ = i))
    (S : Fin k → Finset (Fin 13))
    (hS : ∀ i, S i = (C i).biUnion id) :
    (∀ A : ↑L3, A.1 ⊆ S (colL A)) ∧
    (∀ i, S i ⊆ L3.biUnion id) ∧
    (∀ i, (S i).card = ∑ B ∈ C i, B.card) ∧
    (∑ i : Fin k, (S i).card = ∑ B ∈ L3, B.card) ∧
    (∀ v : Fin 13, (L3.filter fun B => v ∈ B).card = (Finset.univ.filter fun i : Fin k => v ∈ S i).card) := by
  have hCpw : ∀ i, (C i : Set (Finset (Fin 13))).PairwiseDisjoint id := by
    intro i A hA B hB hne
    change Disjoint A B
    rw [hC i] at hA hB
    obtain ⟨hAL3, _, hcolA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBL3, _, hcolB⟩ := Finset.mem_filter.mp hB
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_i
    have hmeet : (A ∩ B).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_i
    exact hcolL ⟨A, hAL3⟩ ⟨B, hBL3⟩ (fun h => hne (Subtype.mk.inj h)) hmeet (hcolA.trans hcolB.symm)
  have hScard : ∀ i, (S i).card = ∑ B ∈ C i, B.card := fun i => by
    rw [hS i]; simpa using Finset.card_biUnion (hCpw i)
  have hCdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint C := by
    intro i _ j _ hij
    change Disjoint (C i) (C j)
    rw [Finset.disjoint_left]; intro B h1 h2
    rw [hC i] at h1; rw [hC j] at h2
    obtain ⟨_, _, heq1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, heq2⟩ := Finset.mem_filter.mp h2
    exact hij (heq1.symm.trans heq2)
  have hCuni : (Finset.univ : Finset (Fin k)).biUnion C = L3 := by
    ext B; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; rw [hC i] at hi; exact (Finset.mem_filter.mp hi).1
    · intro hBL3; exact ⟨colL ⟨B, hBL3⟩, by rw [hC]; exact Finset.mem_filter.mpr ⟨hBL3, hBL3, rfl⟩⟩
  refine ⟨?_, ?_, hScard, ?_, ?_⟩
  · intro A v hv
    rw [hS, hC]
    exact Finset.mem_biUnion.mpr ⟨A.1, Finset.mem_filter.mpr ⟨A.2, A.2, rfl⟩, hv⟩
  · intro i v hv
    rw [hS i] at hv
    obtain ⟨B, hBC, hvB⟩ := Finset.mem_biUnion.mp hv
    rw [hC i] at hBC
    exact Finset.mem_biUnion.mpr ⟨B, (Finset.mem_filter.mp hBC).1, hvB⟩
  · calc ∑ i : Fin k, (S i).card = ∑ i : Fin k, ∑ B ∈ C i, B.card := Finset.sum_congr rfl fun i _ => hScard i
      _ = ∑ B ∈ (Finset.univ : Finset (Fin k)).biUnion C, B.card := (Finset.sum_biUnion hCdisj).symm
      _ = ∑ B ∈ L3, B.card := by rw [hCuni]
  · intro v
    refine Finset.card_bij (fun B hB => colL ⟨B, (Finset.mem_filter.mp hB).1⟩) ?_ ?_ ?_
    · intro B hB
      obtain ⟨hBL3, hvB⟩ := Finset.mem_filter.mp hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hS, hC]
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hBL3, hBL3, rfl⟩, hvB⟩
    · intro A hA B hB hceq
      by_contra hne
      obtain ⟨hAL3, hvA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBL3, hvB⟩ := Finset.mem_filter.mp hB
      exact hcolL ⟨A, hAL3⟩ ⟨B, hBL3⟩ (fun h => hne (Subtype.mk.inj h))
        ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩ hceq
    · intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      rw [hS i] at hmem
      obtain ⟨B, hBC, hvB⟩ := Finset.mem_biUnion.mp hmem
      rw [hC i] at hBC
      obtain ⟨hBL3, _, hcolB⟩ := Finset.mem_filter.mp hBC
      exact ⟨B, Finset.mem_filter.mpr ⟨hBL3, hvB⟩, hcolB⟩

/-- Characterization of `deg_{L2}(v) = 10` and `deg_{L2}(v) = 9` for `v ∈ ⋃ L3`. -/
lemma deg_L2_ge_nine_unique (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) (hvU : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hge9 : 9 ≤ ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∧
    ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧
      ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card + B.card = 13 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun e => e.card = 2
  have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
  change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
  obtain ⟨B0, hB0, hvB0⟩ := Finset.mem_biUnion.mp hvU
  have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card :=
    Finset.card_pos.mpr ⟨B0, Finset.mem_filter.mpr ⟨hB0, hvB0⟩⟩
  have h2d : 2 * (L3.filter fun b => v ∈ b).card ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := by
    calc 2 * (L3.filter fun b => v ∈ b).card = ∑ _B ∈ L3.filter (fun b => v ∈ b), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := Finset.sum_le_sum fun B hB => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2; omega
  have h1 : (L3.filter fun b => v ∈ b).card = 1 := by omega
  obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp h1
  have hBmem : B ∈ L3.filter (fun b => v ∈ b) := hBeq ▸ Finset.mem_singleton_self B
  obtain ⟨hBL3, hvB⟩ := Finset.mem_filter.mp hBmem
  have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL3).2
  rw [hBeq, Finset.sum_singleton] at hdeg
  exact ⟨h1, B, hBL3, hvB, by omega⟩

/- ## Section 3c: Analytic Branch 2 — `≤ 2`-Colorable `L_3` -/

theorem color_of_le_two_coloring (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsum19 : ∑ B ∈ L.filter (fun b => 3 ≤ b.card), B.card ≤ 19)
    (hU12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (colL : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2)
    (hcolL : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let C0 : Fin 2 → Finset (Finset (Fin 13)) := fun i => L3.filter (fun B => ∃ h : B ∈ L3, colL ⟨B, h⟩ = i)
  let S : Fin 2 → Finset (Fin 13) := fun i => (C0 i).biUnion id
  obtain ⟨hScov, hSsub, _, hSsum, _⟩ := color_supports_props L3 colL hcolL C0 (fun _ => rfl) S (fun _ => rfl)
  have hsum2 : (S 0).card + (S 1).card ≤ 19 := by
    have h1 := hSsum; rw [Fin.sum_univ_two] at h1; exact h1.le.trans hsum19
  -- Swap colors if (S 1).card < (S 0).card so the smaller class is color 0 (size ≤ 9)
  let sw : Fin 2 ≃ Fin 2 := if (S 0).card ≤ (S 1).card then Equiv.refl _ else Equiv.swap 0 1
  let col' : ↑L3 → Fin 2 := fun A => sw (colL A)
  have hcol' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → col' A ≠ col' B :=
    fun A B hne hm heq => hcolL A B hne hm (sw.injective heq)
  let S' : Fin 2 → Finset (Fin 13) := fun i => S (sw.symm i)
  have hS'0 : (S' 0).card ≤ 9 := by
    dsimp only [S', sw]; split_ifs with h
    · simp only [Equiv.refl_symm, Equiv.refl_apply]; omega
    · simp only [Equiv.symm_swap, Equiv.swap_apply_left]; omega
  let Cone : Finset (Fin 13) := Finset.univ \ L3.biUnion id
  have hCone_card : Cone.card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    change 13 - ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 1; omega
  let T : Fin 2 → Finset (Fin 13) := fun i => if i = 0 then Cone else ∅
  refine color_of_hit_schedule L hsize (by omega) col' hcol' S'
    (fun A => by dsimp only [S', col']; rw [Equiv.symm_apply_apply]; exact hScov A) T ?_ ?_ ?_ ?_
  · intro i; dsimp only [T]; split_ifs
    · exact Disjoint.mono_right (hSsub _) disjoint_sdiff_self_left
    · exact Finset.disjoint_empty_left _
  · intro i hTi; dsimp only [T] at hTi ⊢; split_ifs with hi
    · subst hi; omega
    · rw [if_neg hi] at hTi; exact (Finset.not_nonempty_empty hTi).elim
  · intro v
    change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin 2 => v ∈ T i).card ≤ 13 - 2
    have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
    change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
    by_cases hvU : v ∈ L3.biUnion id
    · obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvU
      have hge : B.card - 1 ≤ ∑ B' ∈ L3.filter (fun b => v ∈ b), (B'.card - 1) :=
        Finset.single_le_sum (f := fun B' : Finset (Fin 13) => B'.card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
      have hB3 := (Finset.mem_filter.mp hBL3).2
      omega
    · have hvC : v ∈ Cone := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
      have h1 : 1 ≤ (Finset.univ.filter fun i : Fin 2 => v ∈ T i).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [T, hvC]⟩⟩
      omega
  · change (Finset.univ.filter fun v : Fin 13 =>
        (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin 2 => v ∈ T i).card = 13 - 2).card ≤ 2
    have hsub : (Finset.univ.filter fun v : Fin 13 =>
        (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin 2 => v ∈ T i).card = 13 - 2) ⊆ Cone := by
      intro v hv
      have hEq := (Finset.mem_filter.mp hv).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvU => ?_⟩
      have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
      change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
      obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvU
      have hge : B.card - 1 ≤ ∑ B' ∈ L3.filter (fun b => v ∈ b), (B'.card - 1) :=
        Finset.single_le_sum (f := fun B' : Finset (Fin 13) => B'.card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
      have hB3 := (Finset.mem_filter.mp hBL3).2
      omega
    exact (Finset.card_le_card hsub).trans (by omega)

/- ## Section 3d: Analytic Branch 3 — `3`-Colorable `L_3` (`SPLIT-D10`) -/

/-- Helper: sort a `Fin 3 → ℕ` vector in ascending order via a permutation `σ : Fin 3 ≃ Fin 3`. -/
lemma exists_perm_sort3 (f : Fin 3 → ℕ) :
    ∃ σ : Fin 3 ≃ Fin 3, f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  let p01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let p02 : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  let p12 : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
  have hp12 : p12 0 = 0 ∧ p12 1 = 2 ∧ p12 2 = 1 := by decide
  have hp01 : p01 0 = 1 ∧ p01 1 = 0 ∧ p01 2 = 2 := by decide
  have hp02 : p02 0 = 2 ∧ p02 1 = 1 ∧ p02 2 = 0 := by decide
  have hp0102 : (p01.trans p02) 0 = 1 ∧ (p01.trans p02) 1 = 2 ∧ (p01.trans p02) 2 = 0 := by decide
  have hp0201 : (p02.trans p01) 0 = 2 ∧ (p02.trans p01) 1 = 0 ∧ (p02.trans p01) 2 = 1 := by decide
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨Equiv.refl _, h01, h12⟩
    · by_cases h02 : f 0 ≤ f 2
      · exact ⟨p12, by rw [hp12.1, hp12.2.1]; omega, by rw [hp12.2.1, hp12.2.2]; omega⟩
      · exact ⟨p02.trans p01, by rw [hp0201.1, hp0201.2.1]; omega, by rw [hp0201.2.1, hp0201.2.2]; omega⟩
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨p01, by rw [hp01.1, hp01.2.1]; omega, by rw [hp01.2.1, hp01.2.2]; omega⟩
    · by_cases h12 : f 1 ≤ f 2
      · exact ⟨p01.trans p02, by rw [hp0102.1, hp0102.2.1]; omega, by rw [hp0102.2.1, hp0102.2.2]; omega⟩
      · exact ⟨p02, by rw [hp02.1, hp02.2.1]; omega, by rw [hp02.2.1, hp02.2.2]; omega⟩

theorem color_of_three_coloring (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsum19 : ∑ B ∈ L.filter (fun b => 3 ≤ b.card), B.card ≤ 19)
    (hU12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (colL : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hcolL : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  -- If colL is not surjective, reduce immediately to color_of_le_two_coloring!
  by_cases hsurj : Function.Surjective colL
  · let C0 : Fin 3 → Finset (Finset (Fin 13)) := fun i => L3.filter (fun B => ∃ h : B ∈ L3, colL ⟨B, h⟩ = i)
    let S0 : Fin 3 → Finset (Fin 13) := fun i => (C0 i).biUnion id
    obtain ⟨hScov0, hSsub0, hScard0, hSsum0, hSdeg0⟩ := color_supports_props L3 colL hcolL C0 (fun _ => rfl) S0 (fun _ => rfl)
    obtain ⟨σ, hord01, hord12⟩ := exists_perm_sort3 (fun i => (S0 i).card)
    let col' : ↑L3 → Fin 3 := fun A => σ.symm (colL A)
    have hcol' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → col' A ≠ col' B :=
      fun A B hne hm heq => hcolL A B hne hm (σ.symm.injective heq)
    let S : Fin 3 → Finset (Fin 13) := fun i => S0 (σ i)
    have hSord01 : (S 0).card ≤ (S 1).card := hord01
    have hSord12 : (S 1).card ≤ (S 2).card := hord12
    have hScov : ∀ A : ↑L3, A.1 ⊆ S (col' A) := fun A => by
      dsimp only [S, col']; rw [Equiv.apply_symm_apply]; exact hScov0 A
    have hSsub : ∀ i, S i ⊆ L3.biUnion id := fun i => hSsub0 (σ i)
    have hSge3 : ∀ i : Fin 3, 3 ≤ (S i).card := by
      intro i
      obtain ⟨A, hA⟩ := hsurj (σ i)
      have hsub : A.1 ⊆ S i := by dsimp only [S]; rw [← hA]; exact hScov0 A
      exact le_trans (Finset.mem_filter.mp A.2).2 (Finset.card_le_card hsub)
    have hSsum : (S 0).card + (S 1).card + (S 2).card = ∑ B ∈ L3, B.card := by
      have heq := Equiv.sum_comp σ (fun i => (S0 i).card)
      rw [Fin.sum_univ_three] at heq
      rw [heq]; exact hSsum0
    have hSsum19 : (S 0).card + (S 1).card + (S 2).card ≤ 19 := hSsum.le.trans hsum19
    let U := L3.biUnion id
    have hU12' : 12 ≤ U.card := hU12
    let Cone := (Finset.univ : Finset (Fin 13)) \ U
    have hUle13 : U.card ≤ 13 := by
      calc U.card ≤ (Finset.univ : Finset (Fin 13)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 13 := by rw [Finset.card_univ, Fintype.card_fin]
    have hCone_card : Cone.card = 13 - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hSleU : ∀ i, (S i).card ≤ U.card := fun i => Finset.card_le_card (hSsub i)
    -- Define D10 = {v ∈ U : deg_{L2}(v) = 10}, D i = D10 ∩ S i
    let D10 := U.filter fun v => (L2.filter fun e => v ∈ e).card = 10
    let D : Fin 3 → Finset (Fin 13) := fun i => D10 ∩ S i
    have hD10_deg1 : ∀ v ∈ D10, (Finset.univ.filter fun i : Fin 3 => v ∈ S i).card = 1 := by
      intro v hv
      obtain ⟨hvU, h10⟩ := Finset.mem_filter.mp hv
      have huniq := (deg_L2_ge_nine_unique L hsize hlin hcov v hvU (by change 9 ≤ (L2.filter fun e => v ∈ e).card; omega)).1
      rw [hSdeg0 v] at huniq
      have hbij : (Finset.univ.filter fun i : Fin 3 => v ∈ S i).card =
          (Finset.univ.filter fun i : Fin 3 => v ∈ S0 i).card := by
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h; exact σ.injective h
        · intro j hj; exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [S]; rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2⟩, Equiv.apply_symm_apply σ j⟩
      rw [hbij, huniq]
    have hD_disj_S : ∀ i j : Fin 3, i ≠ j → Disjoint (D i) (S j) := by
      intro i j hij
      rw [Finset.disjoint_left]; intro v hvi hvSj
      obtain ⟨hvD, hvSi⟩ := Finset.mem_inter.mp hvi
      have h1 := hD10_deg1 v hvD
      have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 3 => v ∈ S k).card := by
        have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun k : Fin 3 => v ∈ S k := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvSi⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvSj⟩
        exact (Finset.card_pair hij).symm ▸ Finset.card_le_card hsub
      omega
    have hD_pw : ∀ i j : Fin 3, i ≠ j → Disjoint (D i) (D j) :=
      fun i j hij => Disjoint.mono_right Finset.inter_subset_right (hD_disj_S i j hij)
    have hD_uni : (Finset.univ : Finset (Fin 3)).biUnion D = D10 := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, D, Finset.mem_inter]
      constructor
      · rintro ⟨_, hvD, _⟩; exact hvD
      · intro hvD
        obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hvD).1
        exact ⟨col' ⟨B, hBL3⟩, hvD, hScov ⟨B, hBL3⟩ hvB⟩
    have hDsum : (D 0).card + (D 1).card + (D 2).card = D10.card := by
      have h1 := congrArg Finset.card hD_uni
      rw [Finset.card_biUnion (fun i _ j _ hij => hD_pw i j hij), Fin.sum_univ_three] at h1
      exact h1
    have hD_add_S : ∀ i j : Fin 3, i ≠ j → (D i).card + (S j).card ≤ U.card := by
      intro i j hij
      have hu : D i ∪ S j ⊆ U := Finset.union_subset
        ((Finset.inter_subset_left).trans (Finset.filter_subset _ _)) (hSsub j)
      rw [← Finset.card_union_of_disjoint (hD_disj_S i j hij)]
      exact Finset.card_le_card hu
    have hD_le_S : ∀ i : Fin 3, (D i).card ≤ (S i).card := fun i => Finset.card_le_card Finset.inter_subset_right
    -- 2 * |D10| + ∑ |S| ≤ 3 * |U| since every v ∈ U has d_{L3}(v) ≤ 3 and every v ∈ D10 has d_{L3}(v) = 1!
    have h2D_sum : 2 * D10.card + ((S 0).card + (S 1).card + (S 2).card) ≤ 3 * U.card := by
      have h1 : ∑ B ∈ L3, B.card = ∑ v ∈ U, (L3.filter fun B => v ∈ B).card := by
        rw [sum_card_eq_sum_vdeg]
        refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
        intro v _ hvU
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hBL3 hvB; exact hvU (Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩)
      have hle_sum : ∑ v ∈ U, (L3.filter fun B => v ∈ B).card ≤
          ∑ v ∈ U, (if v ∈ D10 then 1 else 3) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with hvD
        · exact le_of_eq (deg_L2_ge_nine_unique L hsize hlin hcov v
            (Finset.mem_filter.mp hvD).1 (by change 9 ≤ (L2.filter fun e => v ∈ e).card; have := (Finset.mem_filter.mp hvD).2; omega)).1
        · rw [hSdeg0 v]
          calc (Finset.univ.filter fun i : Fin 3 => v ∈ S0 i).card
              ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 3 := by rw [Finset.card_univ, Fintype.card_fin]
      have hsplit : ∑ v ∈ U, (if v ∈ D10 then (1 : ℕ) else 3) + 2 * D10.card = 3 * U.card := by
        have hD10_sub : D10 ⊆ U := Finset.filter_subset _ _
        have hdisj : Disjoint D10 (U \ D10) := disjoint_sdiff_self_right
        have hun : D10 ∪ (U \ D10) = U := Finset.union_sdiff_of_subset hD10_sub
        have hsum_u : ∑ v ∈ U, (if v ∈ D10 then (1 : ℕ) else 3) =
            ∑ v ∈ D10, (if v ∈ D10 then (1 : ℕ) else 3) + ∑ v ∈ U \ D10, (if v ∈ D10 then (1 : ℕ) else 3) := by
          conv_lhs => rw [← hun]
          exact Finset.sum_union hdisj
        have hs1 : ∑ v ∈ D10, (if v ∈ D10 then (1 : ℕ) else 3) = D10.card := by
          calc ∑ v ∈ D10, (if v ∈ D10 then (1 : ℕ) else 3) = ∑ _v ∈ D10, 1 :=
                Finset.sum_congr rfl fun v hv => if_pos hv
            _ = D10.card := by simp
        have hs2 : ∑ v ∈ U \ D10, (if v ∈ D10 then (1 : ℕ) else 3) = 3 * (U \ D10).card := by
          calc ∑ v ∈ U \ D10, (if v ∈ D10 then (1 : ℕ) else 3) = ∑ _v ∈ U \ D10, 3 :=
                Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_sdiff.mp hv).2
            _ = 3 * (U \ D10).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum_u, hs1, hs2, Finset.card_sdiff_of_subset hD10_sub]
        have hDleU : D10.card ≤ U.card := Finset.card_le_card hD10_sub
        omega
      omega
    -- Capacities c_0 = 10 - |S_0| - nc, c_1 = 10 - |S_1| - nc, c_2 = 10 - |S_2|
    let nc := Cone.card
    let cap : Fin 3 → ℕ := fun i =>
      if i.1 < 2 then 10 - (S i).card - nc else 10 - (S i).card
    have hS0_le : (S 0).card + nc ≤ 10 := by
      have := hSge3 0; have := hSge3 1; have := hSge3 2; omega
    have hS1_le : (S 1).card + nc ≤ 10 := by
      have := hSge3 0; have := hSge3 1; have := hSge3 2; omega
    have hc0 : cap 0 = 10 - (S 0).card - nc := if_pos (by decide)
    have hc1 : cap 1 = 10 - (S 1).card - nc := if_pos (by decide)
    have hc2 : cap 2 = 10 - (S 2).card := if_neg (by decide)
    have hcol_cap : ∀ j : Fin 3, (D j).card ≤ (∑ i : Fin 3, cap i) - cap j := by
      intro j
      have h0 := hSge3 0; have h1 := hSge3 1; have h2 := hSge3 2
      have hu0 := hSleU 0; have hu1 := hSleU 1; have hu2 := hSleU 2
      have hd0 := hD_le_S 0; have hd1 := hD_le_S 1; have hd2 := hD_le_S 2
      have h01 := hD_add_S 0 1 (by decide); have h02 := hD_add_S 0 2 (by decide)
      have h10 := hD_add_S 1 0 (by decide); have h12 := hD_add_S 1 2 (by decide)
      have h20 := hD_add_S 2 0 (by decide); have h21 := hD_add_S 2 1 (by decide)
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl <;> (rw [Fin.sum_univ_three, hc0, hc1, hc2]; omega)
    have htot_cap : ∑ j : Fin 3, (D j).card ≤ ∑ i : Fin 3, cap i := by
      have h0 := hSge3 0; have h1 := hSge3 1; have h2 := hSge3 2
      have hu0 := hSleU 0; have hu1 := hSleU 1; have hu2 := hSleU 2
      have hd0 := hD_le_S 0; have hd1 := hD_le_S 1; have hd2 := hD_le_S 2
      have h01 := hD_add_S 0 1 (by decide); have h02 := hD_add_S 0 2 (by decide)
      have h10 := hD_add_S 1 0 (by decide); have h12 := hD_add_S 1 2 (by decide)
      have h20 := hD_add_S 2 0 (by decide); have h21 := hD_add_S 2 1 (by decide)
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hc0, hc1, hc2]; omega
    obtain ⟨f, hf_diag, hf_row, hf_col⟩ :=
      exists_offdiag_transport (∑ j : Fin 3, (D j).card) cap (fun j => (D j).card) rfl hcol_cap htot_cap
    -- Partition each D j into P j : Fin 3 → Finset (Fin 13) of sizes f i j
    have hpart_ex : ∀ j : Fin 3, ∃ Pj : Fin 3 → Finset (Fin 13),
        (∀ i, Pj i ⊆ D j) ∧ (∀ i, (Pj i).card = f i j) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Pj i₁) (Pj i₂)) :=
      fun j => exists_finset_partition 3 (D j) (fun i => f i j) (le_of_eq (hf_col j))
    let P : Fin 3 → Fin 3 → Finset (Fin 13) := fun j => (hpart_ex j).choose
    have hPsub : ∀ j i, P j i ⊆ D j := fun j => (hpart_ex j).choose_spec.1
    have hPcard : ∀ j i, (P j i).card = f i j := fun j => (hpart_ex j).choose_spec.2.1
    have hPdisj : ∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (P j i₁) (P j i₂) := fun j => (hpart_ex j).choose_spec.2.2
    have hPuni : ∀ j, (Finset.univ : Finset (Fin 3)).biUnion (P j) = D j :=
      fun j => mem_biUnion_of_partition_eq (hPsub j) (hPcard j) (hPdisj j) (hf_col j)
    have hPdiag : ∀ j, P j j = ∅ := fun j => by
      rw [← Finset.card_eq_zero, hPcard j j, hf_diag j]
    let T : Fin 3 → Finset (Fin 13) := fun i =>
      (Finset.univ : Finset (Fin 3)).biUnion (fun j => P j i) ∪ (if i.1 < 2 then Cone else ∅)
    refine color_of_hit_schedule L hsize (by omega) col' hcol' S hScov T ?_ ?_ ?_ ?_
    · intro i
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun v hv1 hv2 => by
        obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv1
        by_cases hji : j = i
        · subst hji; rw [hPdiag j] at hvj; exact absurd hvj (Finset.notMem_empty v)
        · exact Finset.disjoint_left.mp (Disjoint.mono_left (hPsub j i) (hD_disj_S j i hji)) hvj hv2, ?_⟩
      · split_ifs
        · exact Disjoint.mono_right (hSsub i) disjoint_sdiff_self_left
        · exact Finset.disjoint_empty_left _
    · intro i hTi
      have hbi_card : ((Finset.univ : Finset (Fin 3)).biUnion (fun j => P j i)).card ≤ cap i := by
        have hpw_j : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (fun j => P j i) :=
          fun j₁ _ j₂ _ hne => Disjoint.mono (hPsub j₁ i) (hPsub j₂ i) (hD_pw j₁ j₂ hne)
        rw [Finset.card_biUnion hpw_j]
        calc ∑ j : Fin 3, (P j i).card = ∑ j : Fin 3, f i j := Finset.sum_congr rfl fun j _ => hPcard j i
          _ ≤ cap i := hf_row i
      dsimp only [T] at hTi ⊢
      by_cases hi2 : i.1 < 2
      · rw [if_pos hi2]
        have hle := Finset.card_union_le ((Finset.univ : Finset (Fin 3)).biUnion (fun j => P j i)) Cone
        have hci : cap i = 10 - (S i).card - nc := if_pos hi2
        have hSi : (S i).card + nc ≤ 10 := by
          fin_cases i
          · exact hS0_le
          · exact hS1_le
          · simp at hi2
        omega
      · rw [if_neg hi2, Finset.union_empty] at hTi ⊢
        have hpos : 0 < ((Finset.univ : Finset (Fin 3)).biUnion (fun j => P j i)).card :=
          Finset.card_pos.mpr hTi
        have hci : cap i = 10 - (S i).card := if_neg hi2
        omega
    · intro v
      change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin 3 => v ∈ T i).card ≤ 13 - 3
      have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
      change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
      by_cases hvU : v ∈ U
      · obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvU
        have hge : B.card - 1 ≤ ∑ B' ∈ L3.filter (fun b => v ∈ b), (B'.card - 1) :=
          Finset.single_le_sum (f := fun B' : Finset (Fin 13) => B'.card - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
        have hB3 := (Finset.mem_filter.mp hBL3).2
        omega
      · have hvC : v ∈ Cone := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
        have h2 : 2 ≤ (Finset.univ.filter fun i : Fin 3 => v ∈ T i).card := by
          have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i : Fin 3 => v ∈ T i := by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;>
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ (by simp [hvC])⟩
          exact (Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)).symm ▸ Finset.card_le_card hsub
        omega
    · have hsub : (Finset.univ.filter fun v : Fin 13 =>
          (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin 3 => v ∈ T i).card = 13 - 3) ⊆ Cone := by
        intro v hv
        have hEq := (Finset.mem_filter.mp hv).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvU => ?_⟩
        have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
        change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
        obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvU
        have hge : B.card - 1 ≤ ∑ B' ∈ L3.filter (fun b => v ∈ b), (B'.card - 1) :=
          Finset.single_le_sum (f := fun B' : Finset (Fin 13) => B'.card - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
        have hB3 := (Finset.mem_filter.mp hBL3).2
        by_cases h10 : (L2.filter fun e => v ∈ e).card = 10
        · have hvD10 : v ∈ D10 := Finset.mem_filter.mpr ⟨hvU, h10⟩
          rw [← hD_uni] at hvD10
          obtain ⟨j, _, hvDj⟩ := Finset.mem_biUnion.mp hvD10
          rw [← hPuni j] at hvDj
          obtain ⟨i, _, hvPji⟩ := Finset.mem_biUnion.mp hvDj
          have h1 : 1 ≤ (Finset.univ.filter fun k : Fin 3 => v ∈ T k).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvPji⟩)⟩⟩
          omega
        · omega
      exact (Finset.card_le_card hsub).trans (by omega)
  · -- Not surjective: some color c0 : Fin 3 is unused -> compress to Fin 2 and call color_of_le_two_coloring!
    rw [Function.Surjective] at hsurj; push Not at hsurj
    obtain ⟨c0, hc0⟩ := hsurj
    let drop : Fin 3 → Fin 2 := fun x =>
      if h : x.1 < c0.1 then ⟨x.1, by omega⟩
      else ⟨x.1 - 1, by have := x.isLt; omega⟩
    refine color_of_le_two_coloring L hsize hlin hcov hsum19 hU12 (fun A => drop (colL A)) ?_
    intro A B hne hmeet heq
    have hne_c : colL A ≠ colL B := hcolL A B hne hmeet
    have hA0 : colL A ≠ c0 := fun h => hc0 A h
    have hB0 : colL B ≠ c0 := fun h => hc0 B h
    have hval := congrArg Fin.val heq
    dsimp only [drop] at hval
    split_ifs at hval with h1 h2
    · exact hne_c (Fin.ext hval)
    · dsimp only at hval
      have : (colL B).1 ≠ c0.1 := fun h => hB0 (Fin.ext h)
      omega
    · dsimp only at hval
      have : (colL A).1 ≠ c0.1 := fun h => hA0 (Fin.ext h)
      omega
    · dsimp only at hval
      have : (colL A).1 ≠ c0.1 := fun h => hA0 (Fin.ext h)
      have : (colL B).1 ≠ c0.1 := fun h => hB0 (Fin.ext h)
      exact hne_c (Fin.ext (by omega))

/- ## Section 3e: Analytic Branch 4 — `4`-Colorable `K_4` (`SPLIT-D9`, Two-Call Zero-Diagonal Transport) -/

/-- Pure linear-arithmetic core for `color_of_four_coloring_k4` (covers both `m = 4 K_4` and `m = 5 K_4`,
excluding only `(3,3,3,3,3)` and the impossible `(5,5,3,3,3)`). -/
private lemma k4_sum_req_le (c0 c1 c2 c3 ap0 ap1 ap2 ap3 : Nat)
    (h2Sa : 2 * (ap0 + ap1 + ap2 + ap3) ≤ c0 + c1 + c2 + c3)
    (hu0 : (ap0 + ap1 + ap2 + ap3) + ap0 + c0 ≤ c0 + c1 + c2 + c3)
    (hu1 : (ap0 + ap1 + ap2 + ap3) + ap1 + c1 ≤ c0 + c1 + c2 + c3)
    (hu2 : (ap0 + ap1 + ap2 + ap3) + ap2 + c2 ≤ c0 + c1 + c2 + c3)
    (hu3 : (ap0 + ap1 + ap2 + ap3) + ap3 + c3 ≤ c0 + c1 + c2 + c3)
    (hp01 : ap2 + ap3 ≤ c0 + c1) (hp02 : ap1 + ap3 ≤ c0 + c2) (hp03 : ap1 + ap2 ≤ c0 + c3)
    (hp12 : ap0 + ap3 ≤ c1 + c2) (hp13 : ap0 + ap2 ≤ c1 + c3) (hp23 : ap0 + ap1 ≤ c2 + c3) :
    let Sa := ap0 + ap1 + ap2 + ap3
    ((Sa - ap0) - c0) + ((Sa - ap1) - c1) + ((Sa - ap2) - c2) + ((Sa - ap3) - c3) ≤ Sa := by
  intro Sa; omega

private lemma k4_le_sum_hi (c0 c1 c2 c3 ap0 ap1 ap2 ap3 bp0 bp1 bp2 bp3 : Nat)
    (h2Sa_Sb : 2 * (ap0 + ap1 + ap2 + ap3) + (bp0 + bp1 + bp2 + bp3) ≤ c0 + c1 + c2 + c3)
    (hu0 : (ap0 + ap1 + ap2 + ap3) + ap0 + bp0 + c0 ≤ c0 + c1 + c2 + c3)
    (hu1 : (ap0 + ap1 + ap2 + ap3) + ap1 + bp1 + c1 ≤ c0 + c1 + c2 + c3)
    (hu2 : (ap0 + ap1 + ap2 + ap3) + ap2 + bp2 + c2 ≤ c0 + c1 + c2 + c3)
    (hu3 : (ap0 + ap1 + ap2 + ap3) + ap3 + bp3 + c3 ≤ c0 + c1 + c2 + c3) :
    let Sa := ap0 + ap1 + ap2 + ap3
    let cs := c0 + c1 + c2 + c3
    Sa ≤ min (Sa - ap0) (cs - c0 - Sa - ap0 - bp0) +
      min (Sa - ap1) (cs - c1 - Sa - ap1 - bp1) +
      min (Sa - ap2) (cs - c2 - Sa - ap2 - bp2) +
      min (Sa - ap3) (cs - c3 - Sa - ap3 - bp3) := by
  intro Sa cs; omega

private lemma k4_hab_single (S a b : Nat) (h3 : 3 ≤ S) (h5 : S ≤ 5)
    (ha : a ≤ if S = 3 then 2 else 0) (hb : b ≤ if S = 4 then 3 else 0) :
    a + b + 1 ≤ S ∧ 2 * a + b + S ≤ 7 ∧ a ≤ 2 ∧ b ≤ 3 ∧
      (S ≠ 5 → a + S ≤ 5) ∧ (S = 4 → a = 0) ∧ (S = 5 → a = 0) := by
  have h : S = 3 ∨ S = 4 ∨ S = 5 := by omega
  rcases h with rfl | rfl | rfl <;> simp at ha hb ⊢ <;> omega

private lemma k4_hab3 (s3a s3b a3 b3 : Nat) (h1 : 3 ≤ s3a) (h2 : s3a ≤ 5)
    (h3 : s3b = 0 ∨ (3 ≤ s3b ∧ s3b ≤ 5)) (h4 : s3b = 0 → s3a = 4) (h5 : s3a + s3b ≤ 9)
    (ha3 : a3 ≤ (if s3a = 3 then 2 else 0) + (if s3b = 3 then 3 else 0))
    (hb3 : b3 ≤ (if s3a = 4 then 3 else 0) + (if s3b = 4 then 4 else 0)) :
    a3 + b3 + (s3a + s3b) ≤ 16 ∧ 2 * a3 + b3 + (s3a + s3b) ≤ 16 ∧
      a3 + b3 + 1 ≤ s3a + s3b ∧ a3 ≤ 5 ∧
      ((s3a = 5 ∨ s3b = 5) → a3 + b3 + 9 ≤ 4 + (s3a + s3b)) ∧
      (s3b = 0 → a3 = 0) ∧ (s3a = 4 ∧ s3b = 4 → a3 = 0) ∧
      (s3a = 4 ∧ s3b = 3 → a3 ≤ 3) ∧ (s3a = 3 ∧ s3b = 4 → a3 ≤ 2) := by
  have ha : s3a = 3 ∨ s3a = 4 ∨ s3a = 5 := by omega
  have hb : s3b = 0 ∨ s3b = 3 ∨ s3b = 4 ∨ s3b = 5 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp at ha3 hb3 h4 h5 ⊢ <;> omega

private lemma k4_no55_extract (S0 S1 S2 s3a s3b : Nat)
    (hS12 : S1 ≤ S2) (hS2_hi : S2 ≤ 5) (hs3a_hi : s3a ≤ 5)
    (hs3b_hi : s3b ≤ 5)
    (hno55 : (if S0 = 5 then 1 else 0) + (if S1 = 5 then 1 else 0) + (if S2 = 5 then 1 else 0) +
        (if s3a = 5 then 1 else 0) + (if s3b = 5 then 1 else 0) ≤ 1) :
    S1 ≤ 4 ∧ (S2 = 5 → s3a ≤ 4 ∧ s3b ≤ 4) := by
  constructor
  · by_cases h1 : S1 = 5
    · have h2 : S2 = 5 := by omega
      simp [h1, h2] at hno55
      omega
    · omega
  · intro h2; simp [h2] at hno55
    constructor
    · by_cases ha : s3a = 5
      · simp [ha] at hno55
        omega
      · omega
    · by_cases hb : s3b = 5
      · simp [hb] at hno55
      · omega

private lemma k4_req_le_hi (csum c Sa ap bp : Nat)
    (h1 : 2 * Sa + bp ≤ csum) (h2 : Sa + ap + bp + c ≤ csum) (h3 : ap ≤ Sa) :
    (Sa - ap) - c ≤ min (Sa - ap) (csum - c - Sa - ap - bp) := by
  omega

private lemma k4_part1_pure (U S0 S1 S2 s3a s3b a0 a1 a2 a3 b0 b1 b2 b3 nc csum : Nat)
    (hU12 : 12 ≤ U) (hU13 : U ≤ 13) (hnc : nc + U = 13)
    (hS0_lo : 3 ≤ S0) (hS01 : S0 ≤ S1) (hS12 : S1 ≤ S2) (hS2_hi : S2 ≤ 5)
    (hs3a_lo : 3 ≤ s3a) (hs3a_hi : s3a ≤ 5)
    (hs3b_cases : s3b = 0 ∨ (3 ≤ s3b ∧ s3b ≤ 5)) (hs3b0 : s3b = 0 → s3a = 4)
    (hsum_hi : S0 + S1 + S2 + (s3a + s3b) ≤ 19)
    (hnot33333 : s3b ≠ 0 → 16 ≤ S0 + S1 + S2 + (s3a + s3b))
    (hcsum_eq : csum + (S0 + S1 + S2 + (s3a + s3b)) + 3 * nc = 36)
    (h0_2 : 2 * a0 + b0 + S0 ≤ 7) (h0_a : a0 ≤ 2)
    (h1_2 : 2 * a1 + b1 + S1 ≤ 7) (h1_4 : S1 = 4 → a1 = 0)
    (h2_2 : 2 * a2 + b2 + S2 ≤ 7) (h2_4 : S2 = 4 → a2 = 0)
    (h3_2 : 2 * a3 + b3 + (s3a + s3b) ≤ 16) (h3_a : a3 ≤ 5)
    (h3_0 : s3b = 0 → a3 = 0) (h3_44 : s3a = 4 ∧ s3b = 4 → a3 = 0)
    (h3_43 : s3a = 4 ∧ s3b = 3 → a3 ≤ 3) (h3_34 : s3a = 3 ∧ s3b = 4 → a3 ≤ 2)
    (hglob : 3 * (a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3) + (S0 + S1 + S2 + (s3a + s3b)) ≤ 4 * U)
    (hhas5 : (S0 = 5 ∨ S1 = 5 ∨ S2 = 5 ∨ s3a = 5 ∨ s3b = 5) → a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3 + 5 ≤ U)
    (hhas4 : (S0 = 4 ∨ S1 = 4 ∨ S2 = 4 ∨ s3a = 4 ∨ s3b = 4) → a0 + a1 + a2 + a3 + 4 ≤ U) :
    2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) + nc ≤ csum + 2 := by
  by_cases hU13' : U = 13
  · clear hs3b_cases hs3b0 hnot33333 h1_4 h2_4 h3_0 h3_44 h3_43 h3_34 hhas5 hhas4
    omega
  · have hU12' : U = 12 := by omega
    by_cases h5 : S0 = 5 ∨ S1 = 5 ∨ S2 = 5 ∨ s3a = 5 ∨ s3b = 5
    · have h5b := hhas5 h5
      clear h5 hs3b_cases hs3b0 hnot33333 h1_4 h2_4 h3_0 h3_44 h3_43 h3_34 hhas5 hhas4
      omega
    · have hno5 : S0 ≤ 4 ∧ S1 ≤ 4 ∧ S2 ≤ 4 ∧ s3a ≤ 4 ∧ s3b ≤ 4 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have : S0 ≠ 5 := fun h => h5 (Or.inl h); omega
        · have : S1 ≠ 5 := fun h => h5 (Or.inr (Or.inl h)); omega
        · have : S2 ≠ 5 := fun h => h5 (Or.inr (Or.inr (Or.inl h))); omega
        · have : s3a ≠ 5 := fun h => h5 (Or.inr (Or.inr (Or.inr (Or.inl h)))); omega
        · have : s3b ≠ 5 := fun h => h5 (Or.inr (Or.inr (Or.inr (Or.inr h))))
          rcases hs3b_cases with hs0 | ⟨_, hs5⟩ <;> omega
      clear h5 hhas5
      rcases hs3b_cases with hs0 | ⟨hs3, hs5⟩
      · have hs3a4 := hs3b0 hs0
        have ha3z := h3_0 hs0
        have h4a := hhas4 (Or.inr (Or.inr (Or.inr (Or.inl hs3a4))))
        clear hs3b0 hnot33333 h1_4 h2_4 h3_0 h3_44 h3_43 h3_34 hhas4
        omega
      · have hsum16 := hnot33333 (by omega)
        have h4 : S0 = 4 ∨ S1 = 4 ∨ S2 = 4 ∨ s3a = 4 ∨ s3b = 4 := by
          by_cases c1 : S2 = 4; · exact Or.inr (Or.inr (Or.inl c1))
          by_cases c2 : s3a = 4; · exact Or.inr (Or.inr (Or.inr (Or.inl c2)))
          by_cases c3 : s3b = 4; · exact Or.inr (Or.inr (Or.inr (Or.inr c3)))
          omega
        have h4a := hhas4 h4
        clear h4 hhas4 hs3b0 hnot33333 h3_0
        have ha_add_S : (a0 + a1 + a2 + a3) + (S0 + S1 + S2 + (s3a + s3b)) ≤ 24 := by
          by_cases ha : s3a = 4 <;> by_cases hb : s3b = 4
          · have := h3_44 ⟨ha, hb⟩
            by_cases h2 : S2 = 4
            · have := h2_4 h2; omega
            · omega
          · have hsb3 : s3b = 3 := by omega
            have := h3_43 ⟨ha, hsb3⟩
            by_cases h2 : S2 = 4
            · have := h2_4 h2
              by_cases h1 : S1 = 4
              · have := h1_4 h1; omega
              · omega
            · omega
          · have hsa3 : s3a = 3 := by omega
            have := h3_34 ⟨hsa3, hb⟩
            by_cases h2 : S2 = 4
            · have := h2_4 h2
              by_cases h1 : S1 = 4
              · have := h1_4 h1; omega
              · omega
            · omega
          · have hsa3 : s3a = 3 := by omega
            have hsb3 : s3b = 3 := by omega
            have h2 : S2 = 4 := by omega
            have := h2_4 h2
            by_cases h1 : S1 = 4
            · have := h1_4 h1; omega
            · omega
        clear h1_4 h2_4 h3_44 h3_43 h3_34
        omega

private lemma k4_u3_pure (U S0 S1 S2 s3a s3b a0 a1 a2 a3 nc csum Sa k3 : Nat)
    (hU12 : 12 ≤ U) (hU13 : U ≤ 13) (hnc : nc + U = 13)
    (hS0_lo : 3 ≤ S0) (hS01 : S0 ≤ S1) (hS12 : S1 ≤ S2) (hS2_hi : S2 ≤ 5)
    (hs3a_lo : 3 ≤ s3a) (hs3a_hi : s3a ≤ 5)
    (hs3b_cases : s3b = 0 ∨ (3 ≤ s3b ∧ s3b ≤ 5)) (hs3b0 : s3b = 0 → s3a = 4)
    (hS23 : S2 ≤ s3a + s3b)
    (hS1_le4 : S1 ≤ 4) (hS2_5_rest : S2 = 5 → s3a ≤ 4 ∧ s3b ≤ 4)
    (hsum_hi : S0 + S1 + S2 + (s3a + s3b) ≤ 19)
    (hcsum_eq : csum + (S0 + S1 + S2 + (s3a + s3b)) + 3 * nc = 36)
    (h2Sa : 2 * Sa ≤ csum) (hk3 : k3 ≤ 8)
    (hSa_le : Sa ≤ a0 + a1 + a2 + a3)
    (h0_a : a0 ≤ 2) (h0_4 : S0 = 4 → a0 = 0)
    (h1_a : a1 ≤ 2) (h1_4 : S1 = 4 → a1 = 0)
    (h2_4 : S2 = 4 → a2 = 0) (h2_5 : S2 = 5 → a2 = 0)
    (h3_a : a3 ≤ 5) (h3_5 : (s3a = 5 ∨ s3b = 5) → k3 ≤ 4)
    (h3_44 : s3a = 4 ∧ s3b = 4 → a3 = 0)
    (h3_43 : s3a = 4 ∧ s3b = 3 → a3 ≤ 3) (h3_34 : s3a = 3 ∧ s3b = 4 → a3 ≤ 2)
    (hhas5 : (S0 = 5 ∨ S1 = 5 ∨ S2 = 5 ∨ s3a = 5 ∨ s3b = 5) → a0 + a1 + a2 + a3 + 5 ≤ U) :
    Sa + k3 ≤ csum := by
  by_cases hU13' : U = 13
  · clear hs3b_cases hs3b0 hS2_5_rest h0_4 h1_4 h2_4 h2_5 h3_5 h3_44 h3_43 h3_34 hhas5; omega
  · have hU12' : U = 12 := by clear hs3b_cases hs3b0 hS2_5_rest h0_4 h1_4 h2_4 h2_5 h3_5 h3_44 h3_43 h3_34 hhas5; omega
    by_cases hcs16 : 16 ≤ csum
    · clear hs3b_cases hs3b0 hS2_5_rest h0_4 h1_4 h2_4 h2_5 h3_5 h3_44 h3_43 h3_34 hhas5; omega
    · have hs3b_ge3 : 3 ≤ s3b ∧ s3b ≤ 5 := by
        rcases hs3b_cases with hs0 | h
        · have := hs3b0 hs0
          clear hs3b0 hS2_5_rest h0_4 h1_4 h2_4 h2_5 h3_5 h3_44 h3_43 h3_34 hhas5; omega
        · exact h
      clear hs3b_cases hs3b0
      by_cases h5a : s3a = 5
      · have := hhas5 (Or.inr (Or.inr (Or.inr (Or.inl h5a))))
        have := h3_5 (Or.inl h5a)
        clear hS2_5_rest h0_4 h1_4 h2_4 h2_5 h3_5 h3_44 h3_43 h3_34 hhas5; omega
      · by_cases h5b' : s3b = 5
        · have := hhas5 (Or.inr (Or.inr (Or.inr (Or.inr h5b'))))
          have := h3_5 (Or.inr h5b')
          clear hS2_5_rest h0_4 h1_4 h2_4 h2_5 h3_5 h3_44 h3_43 h3_34 hhas5; omega
        · by_cases hS2_5 : S2 = 5
          · have h5b := hhas5 (Or.inr (Or.inr (Or.inl hS2_5)))
            have ha2_0 : a2 = 0 := h2_5 hS2_5
            have ⟨hs3a4, hs3b4⟩ := hS2_5_rest hS2_5
            clear hS2_5_rest h2_4 h2_5 h3_5 hhas5
            by_cases ha : s3a = 4 <;> by_cases hb : s3b = 4
            · have := h3_44 ⟨ha, hb⟩; clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
            · have hsb3 : s3b = 3 := by clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              have := h3_43 ⟨ha, hsb3⟩
              by_cases h1 : S1 = 4
              · have := h1_4 h1; clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              · clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
            · have hsa3 : s3a = 3 := by clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              have := h3_34 ⟨hsa3, hb⟩
              by_cases h1 : S1 = 4
              · have := h1_4 h1; clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              · clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
            · have hS14 : S1 = 4 := by clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              have := h1_4 hS14
              by_cases h0 : S0 = 4
              · have := h0_4 h0; clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              · clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
          · have hS2_4 : S2 = 4 := by clear hS2_5_rest h0_4 h1_4 h2_4 h2_5 h3_5 h3_44 h3_43 h3_34 hhas5; omega
            have ha2_0 := h2_4 hS2_4
            clear hS2_5_rest h2_4 h2_5 h3_5 hhas5
            by_cases ha : s3a = 4 <;> by_cases hb : s3b = 4
            · have := h3_44 ⟨ha, hb⟩; clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
            · have hsb3 : s3b = 3 := by clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              have := h3_43 ⟨ha, hsb3⟩
              have h1 : S1 = 4 := by clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              have := h1_4 h1; clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
            · have hsa3 : s3a = 3 := by clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              have := h3_34 ⟨hsa3, hb⟩
              have h1 : S1 = 4 := by clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
              have := h1_4 h1; clear h0_4 h1_4 h3_44 h3_43 h3_34; omega
            · clear h0_4 h1_4 h3_44 h3_43 h3_34; omega

private lemma k4_finish (c0 c1 c2 c3 csum ap0 ap1 ap2 ap3 bp0 bp1 bp2 bp3 : Nat)
    (hcsum : c0 + c1 + c2 + c3 = csum)
    (hc_ord : c2 ≤ c1 ∧ c1 ≤ c0)
    (hc_pairs : 7 ≤ c1 + c2 ∧ 4 ≤ c3 + c2)
    (hap_bnds : ap0 ≤ 2 ∧ ap1 ≤ 2 ∧ ap2 ≤ 2 ∧ ap3 ≤ 5)
    (h2Sa_Sb : 2 * (ap0 + ap1 + ap2 + ap3) + (bp0 + bp1 + bp2 + bp3) ≤ csum)
    (hSa_c0 : (ap0 + ap1 + ap2 + ap3) + ap0 + bp0 + c0 ≤ csum)
    (hSa_c1 : (ap0 + ap1 + ap2 + ap3) + ap1 + bp1 + c1 ≤ csum)
    (hSa_c2 : (ap0 + ap1 + ap2 + ap3) + ap2 + bp2 + c2 ≤ csum)
    (hSa_c3 : (ap0 + ap1 + ap2 + ap3) + ap3 + bp3 + c3 ≤ csum) :
    let Sa := ap0 + ap1 + ap2 + ap3
    let req0 := (Sa - ap0) - c0; let req1 := (Sa - ap1) - c1; let req2 := (Sa - ap2) - c2; let req3 := (Sa - ap3) - c3
    let u0 := csum - c0; let u1 := csum - c1; let u2 := csum - c2; let u3 := csum - c3
    Sa + ap0 + bp0 ≤ u0 ∧ Sa + ap1 + bp1 ≤ u1 ∧ Sa + ap2 + bp2 ≤ u2 ∧ Sa + ap3 + bp3 ≤ u3 ∧
    let hi0 := min (Sa - ap0) (u0 - Sa - ap0 - bp0)
    let hi1 := min (Sa - ap1) (u1 - Sa - ap1 - bp1)
    let hi2 := min (Sa - ap2) (u2 - Sa - ap2 - bp2)
    let hi3 := min (Sa - ap3) (u3 - Sa - ap3 - bp3)
    req0 ≤ hi0 ∧ req1 ≤ hi1 ∧ req2 ≤ hi2 ∧ req3 ≤ hi3 ∧
    req0 + req1 + req2 + req3 ≤ Sa ∧ Sa ≤ hi0 + hi1 + hi2 + hi3 := by
  dsimp only
  have hr0 := k4_req_le_hi csum c0 (ap0 + ap1 + ap2 + ap3) ap0 bp0 (by omega) hSa_c0 (by omega)
  have hr1 := k4_req_le_hi csum c1 (ap0 + ap1 + ap2 + ap3) ap1 bp1 (by omega) hSa_c1 (by omega)
  have hr2 := k4_req_le_hi csum c2 (ap0 + ap1 + ap2 + ap3) ap2 bp2 (by omega) hSa_c2 (by omega)
  have hr3 := k4_req_le_hi csum c3 (ap0 + ap1 + ap2 + ap3) ap3 bp3 (by omega) hSa_c3 (by omega)
  have hreq_sum := k4_sum_req_le c0 c1 c2 c3 ap0 ap1 ap2 ap3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhi_sum := k4_le_sum_hi c0 c1 c2 c3 ap0 ap1 ap2 ap3 bp0 bp1 bp2 bp3
    (by rw [hcsum]; exact h2Sa_Sb) (by rw [hcsum]; exact hSa_c0)
    (by rw [hcsum]; exact hSa_c1) (by rw [hcsum]; exact hSa_c2) (by rw [hcsum]; exact hSa_c3)
  rw [hcsum] at hhi_sum
  exact ⟨by omega, by omega, by omega, by omega, hr0, hr1, hr2, hr3, hreq_sum, hhi_sum⟩

private lemma k4_Sa_ci (Sa S a b da db ap bp c nc csum : Nat)
    (hab : a + b + 1 ≤ S) (hc : c + S + nc = 9)
    (hap : ap + da = a) (hbp : bp + db = b + da)
    (h2Sa : 2 * Sa ≤ csum) (hcsum : 17 ≤ csum + 3 * nc) (hnc : nc ≤ 1) :
    Sa + ap + bp + c ≤ csum := by
  omega

private lemma k4_sub9_eq (S nc : Nat) (hS : S ≤ 5) (hnc : nc ≤ 1) : (9 - S - nc) + S + nc = 9 := by omega
private lemma k4_nc_le1 (U nc : Nat) (hU : 12 ≤ U) (hnc : nc + U = 13) : nc ≤ 1 := by omega
private lemma k4_csum_eq_36 (c0 c1 c2 c3 S0 S1 S2 S3 nc csum : Nat)
    (h0 : c0 + S0 + nc = 9) (h1 : c1 + S1 + nc = 9) (h2 : c2 + S2 + nc = 9) (h3 : c3 + S3 = 9)
    (hcs : c0 + c1 + c2 + c3 = csum) : csum + (S0 + S1 + S2 + S3) + 3 * nc = 36 := by omega
private lemma k4_part1_shift (x nc csum : Nat) (h : x + nc ≤ csum + 2) (hnc : nc ≤ 1) : x ≤ csum + (2 - nc) := by omega
private lemma k4_csum_ge17 (csum Ssum nc : Nat) (h1 : csum + Ssum + 3 * nc = 36) (h2 : Ssum ≤ 19) : 17 ≤ csum + 3 * nc := by omega
private lemma k4_cap3_le8 (ap3 bp3 a3 b3 da3 db3 c3 S3 : Nat)
    (hap : ap3 + da3 = a3) (hbp : bp3 + db3 = b3 + da3) (hab : a3 + b3 + 1 ≤ S3) (hc : c3 + S3 = 9) :
    ap3 + bp3 + c3 ≤ 8 := by omega
private lemma k4_cap3_le4 (ap3 bp3 a3 b3 da3 db3 c3 S3 : Nat)
    (hap : ap3 + da3 = a3) (hbp : bp3 + db3 = b3 + da3) (h5 : a3 + b3 + 9 ≤ 4 + S3) (hc : c3 + S3 = 9) :
    ap3 + bp3 + c3 ≤ 4 := by omega
private lemma k4_hc_pairs_aux (S1 S2 s3a s3b c1 c2 c3 nc : Nat)
    (hS1 : S1 ≤ 4) (hS2 : S2 ≤ 5) (hS3 : s3a + s3b ≤ 9) (h5 : S2 = 5 → s3a ≤ 4 ∧ s3b ≤ 4)
    (hc1 : c1 + S1 + nc = 9) (hc2 : c2 + S2 + nc = 9) (hc3 : c3 + (s3a + s3b) = 9) (hnc : nc ≤ 1) :
    7 ≤ c1 + c2 ∧ 4 ≤ c3 + c2 := by
  by_cases h2 : S2 = 5
  · have ⟨ha, hb⟩ := h5 h2; clear h5; omega
  · clear h5; omega
private lemma k4_hc_ord_aux (S0 S1 S2 c0 c1 c2 nc : Nat)
    (h01 : S0 ≤ S1) (h12 : S1 ≤ S2) (hc0 : c0 + S0 + nc = 9) (hc1 : c1 + S1 + nc = 9) (hc2 : c2 + S2 + nc = 9) :
    c2 ≤ c1 ∧ c1 ≤ c0 := by omega
private lemma k4_drop4_le (ap0 ap1 ap2 ap3 da0 da1 da2 da3 a0 a1 a2 a3 : Nat)
    (h0 : ap0 + da0 = a0) (h1 : ap1 + da1 = a1) (h2 : ap2 + da2 = a2) (h3 : ap3 + da3 = a3)
    (b0 : a0 ≤ 2) (b1 : a1 ≤ 2) (b2 : a2 ≤ 2) (b3 : a3 ≤ 5) :
    (ap0 + ap1 + ap2 + ap3 ≤ a0 + a1 + a2 + a3) ∧ (ap0 ≤ 2 ∧ ap1 ≤ 2 ∧ ap2 ≤ 2 ∧ ap3 ≤ 5) := by omega

private lemma k4_drop_b4 (a0 a1 a2 a3 b0 b1 b2 b3 U : Nat) (h : a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3 + 5 ≤ U) :
    a0 + a1 + a2 + a3 + 5 ≤ U := by omega

private lemma k4_drop_ok (a0 a1 a2 a3 b0 b1 b2 b3 da0 da1 da2 da3 db0 db1 db2 db3 ap0 ap1 ap2 ap3 bp0 bp1 bp2 bp3 csum : Nat)
    (hap0 : ap0 + da0 = a0) (hap1 : ap1 + da1 = a1) (hap2 : ap2 + da2 = a2) (hap3 : ap3 + da3 = a3)
    (hbp0 : bp0 + db0 = b0 + da0) (hbp1 : bp1 + db1 = b1 + da1) (hbp2 : bp2 + db2 = b2 + da2) (hbp3 : bp3 + db3 = b3 + da3)
    (hdrop : da0 + da1 + da2 + da3 + db0 + db1 + db2 + db3 = (2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3)) - csum) :
    2 * (ap0 + ap1 + ap2 + ap3) + (bp0 + bp1 + bp2 + bp3) ≤ csum := by
  omega

private lemma k4_add8 (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) = a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3 := by omega

private lemma k4_topbound_le2 (tb ca nc sa sb need : ℕ)
    (h1 : tb ≤ ca + sb) (h2 : ca ≤ nc + sa) (h3 : sa + sb = need) (h4 : need ≤ 2 - nc) (h5 : nc ≤ 1) :
    tb ≤ 2 := by omega

lemma k4_arith_ok (U S0 S1 S2 s3a s3b a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (hU12 : 12 ≤ U) (hU13 : U ≤ 13)
    (hS0_lo : 3 ≤ S0) (hS01 : S0 ≤ S1) (hS12 : S1 ≤ S2) (hS2_hi : S2 ≤ 5)
    (hs3a_lo : 3 ≤ s3a) (hs3a_hi : s3a ≤ 5)
    (hs3b_cases : s3b = 0 ∨ (3 ≤ s3b ∧ s3b ≤ 5))
    (hs3b0 : s3b = 0 → s3a = 4)
    (hS23 : S2 ≤ s3a + s3b) (hS3_hi : s3a + s3b ≤ 9)
    (_hsum_lo : U + 3 ≤ S0 + S1 + S2 + (s3a + s3b))
    (hsum_hi : S0 + S1 + S2 + (s3a + s3b) ≤ 19)
    (hnot33333 : s3b ≠ 0 → 16 ≤ S0 + S1 + S2 + (s3a + s3b))
    (hno55 : (if S0 = 5 then 1 else 0) + (if S1 = 5 then 1 else 0) + (if S2 = 5 then 1 else 0) +
        (if s3a = 5 then 1 else 0) + (if s3b = 5 then 1 else 0) ≤ 1)
    (ha0 : a0 ≤ if S0 = 3 then 2 else 0) (hb0 : b0 ≤ if S0 = 4 then 3 else 0)
    (ha1 : a1 ≤ if S1 = 3 then 2 else 0) (hb1 : b1 ≤ if S1 = 4 then 3 else 0)
    (ha2 : a2 ≤ if S2 = 3 then 2 else 0) (hb2 : b2 ≤ if S2 = 4 then 3 else 0)
    (ha3 : a3 ≤ (if s3a = 3 then 2 else 0) + (if s3b = 3 then 3 else 0))
    (hb3 : b3 ≤ (if s3a = 4 then 3 else 0) + (if s3b = 4 then 4 else 0))
    (hglob : 3 * (a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3) + (S0 + S1 + S2 + (s3a + s3b)) ≤ 4 * U)
    (hhas5 : (S0 = 5 ∨ S1 = 5 ∨ S2 = 5 ∨ s3a = 5 ∨ s3b = 5) → a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3 + 5 ≤ U)
    (hhas4 : (S0 = 4 ∨ S1 = 4 ∨ S2 = 4 ∨ s3a = 4 ∨ s3b = 4) → a0 + a1 + a2 + a3 + 4 ≤ U) :
    let nc := 13 - U
    let c0 := 9 - S0 - nc
    let c1 := 9 - S1 - nc
    let c2 := 9 - S2 - nc
    let c3 := 9 - (s3a + s3b)
    let csum := c0 + c1 + c2 + c3
    2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) ≤ csum + (2 - nc) ∧
    ∀ (da0 da1 da2 da3 db0 db1 db2 db3 : Nat),
      da0 ≤ a0 → da1 ≤ a1 → da2 ≤ a2 → da3 ≤ a3 →
      db0 ≤ b0 → db1 ≤ b1 → db2 ≤ b2 → db3 ≤ b3 →
      da0 + da1 + da2 + da3 + db0 + db1 + db2 + db3 = (2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3)) - csum →
      let ap0 := a0 - da0; let ap1 := a1 - da1; let ap2 := a2 - da2; let ap3 := a3 - da3
      let bp0 := b0 - db0 + da0; let bp1 := b1 - db1 + da1; let bp2 := b2 - db2 + da2; let bp3 := b3 - db3 + da3
      let Sa := ap0 + ap1 + ap2 + ap3
      let req0 := (Sa - ap0) - c0; let req1 := (Sa - ap1) - c1; let req2 := (Sa - ap2) - c2; let req3 := (Sa - ap3) - c3
      let u0 := csum - c0; let u1 := csum - c1; let u2 := csum - c2; let u3 := csum - c3
      Sa + ap0 + bp0 ≤ u0 ∧ Sa + ap1 + bp1 ≤ u1 ∧ Sa + ap2 + bp2 ≤ u2 ∧ Sa + ap3 + bp3 ≤ u3 ∧
      let hi0 := min (Sa - ap0) (u0 - Sa - ap0 - bp0)
      let hi1 := min (Sa - ap1) (u1 - Sa - ap1 - bp1)
      let hi2 := min (Sa - ap2) (u2 - Sa - ap2 - bp2)
      let hi3 := min (Sa - ap3) (u3 - Sa - ap3 - bp3)
      req0 ≤ hi0 ∧ req1 ≤ hi1 ∧ req2 ≤ hi2 ∧ req3 ≤ hi3 ∧
      req0 + req1 + req2 + req3 ≤ Sa ∧ Sa ≤ hi0 + hi1 + hi2 + hi3 := by
  have ⟨h0_1, h0_2, h0_a, _, _, h0_4, _⟩ := k4_hab_single S0 a0 b0 hS0_lo (Nat.le_trans hS01 (Nat.le_trans hS12 hS2_hi)) ha0 hb0
  have ⟨h1_1, h1_2, h1_a, _, _, h1_4, _⟩ := k4_hab_single S1 a1 b1 (Nat.le_trans hS0_lo hS01) (Nat.le_trans hS12 hS2_hi) ha1 hb1
  have ⟨h2_1, h2_2, h2_a, _, _, h2_4, h2_5⟩ := k4_hab_single S2 a2 b2 (Nat.le_trans (Nat.le_trans hS0_lo hS01) hS12) hS2_hi ha2 hb2
  have ⟨_, h3_2, h3_ab, h3_a, h3_5, h3_0, h3_44, h3_43, h3_34⟩ :=
    k4_hab3 s3a s3b a3 b3 hs3a_lo hs3a_hi hs3b_cases hs3b0 hS3_hi ha3 hb3
  have hs3b_le5 : s3b ≤ 5 := hs3b_cases.elim (fun h => h ▸ Nat.zero_le 5) (fun h => h.2)
  have ⟨hS1_le4, hS2_5_rest⟩ := k4_no55_extract S0 S1 S2 s3a s3b hS12 hS2_hi hs3a_hi hs3b_le5 hno55
  clear hno55 ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3
  dsimp only
  generalize hnc_def : 13 - U = nc
  have hnc : nc + U = 13 := hnc_def ▸ Nat.sub_add_cancel hU13
  clear hnc_def
  have hnc_le1 : nc ≤ 1 := k4_nc_le1 U nc hU12 hnc
  generalize hc0_def : 9 - S0 - nc = c0
  have hc0 : c0 + S0 + nc = 9 := hc0_def ▸ k4_sub9_eq S0 nc (Nat.le_trans hS01 (Nat.le_trans hS12 hS2_hi)) hnc_le1
  clear hc0_def
  generalize hc1_def : 9 - S1 - nc = c1
  have hc1 : c1 + S1 + nc = 9 := hc1_def ▸ k4_sub9_eq S1 nc (Nat.le_trans hS12 hS2_hi) hnc_le1
  clear hc1_def
  generalize hc2_def : 9 - S2 - nc = c2
  have hc2 : c2 + S2 + nc = 9 := hc2_def ▸ k4_sub9_eq S2 nc hS2_hi hnc_le1
  clear hc2_def
  generalize hc3_def : 9 - (s3a + s3b) = c3
  have hc3 : c3 + (s3a + s3b) = 9 := hc3_def ▸ Nat.sub_add_cancel hS3_hi
  clear hc3_def
  generalize hcsum_def : c0 + c1 + c2 + c3 = csum
  have hcsum_eq : csum + (S0 + S1 + S2 + (s3a + s3b)) + 3 * nc = 36 :=
    k4_csum_eq_36 c0 c1 c2 c3 S0 S1 S2 (s3a + s3b) nc csum hc0 hc1 hc2 hc3 hcsum_def
  have hp1 := k4_part1_pure U S0 S1 S2 s3a s3b a0 a1 a2 a3 b0 b1 b2 b3 nc csum
    hU12 hU13 hnc hS0_lo hS01 hS12 hS2_hi hs3a_lo hs3a_hi hs3b_cases hs3b0 hsum_hi hnot33333 hcsum_eq
    h0_2 h0_a h1_2 h1_4 h2_2 h2_4 h3_2 h3_a h3_0 h3_44 h3_43 h3_34 hglob hhas5 hhas4
  refine ⟨k4_part1_shift _ nc csum hp1 hnc_le1,
    fun da0 da1 da2 da3 db0 db1 db2 db3 hda0 hda1 hda2 hda3 hdb0 hdb1 hdb2 hdb3 hdrop => ?_⟩
  generalize hap0_def : a0 - da0 = ap0; have hap0 : ap0 + da0 = a0 := hap0_def ▸ Nat.sub_add_cancel hda0; clear hap0_def
  generalize hap1_def : a1 - da1 = ap1; have hap1 : ap1 + da1 = a1 := hap1_def ▸ Nat.sub_add_cancel hda1; clear hap1_def
  generalize hap2_def : a2 - da2 = ap2; have hap2 : ap2 + da2 = a2 := hap2_def ▸ Nat.sub_add_cancel hda2; clear hap2_def
  generalize hap3_def : a3 - da3 = ap3; have hap3 : ap3 + da3 = a3 := hap3_def ▸ Nat.sub_add_cancel hda3; clear hap3_def
  generalize hbp0_def : b0 - db0 + da0 = bp0; have hbp0 : bp0 + db0 = b0 + da0 := by rw [← hbp0_def, Nat.add_right_comm, Nat.sub_add_cancel hdb0]
  clear hbp0_def
  generalize hbp1_def : b1 - db1 + da1 = bp1; have hbp1 : bp1 + db1 = b1 + da1 := by rw [← hbp1_def, Nat.add_right_comm, Nat.sub_add_cancel hdb1]
  clear hbp1_def
  generalize hbp2_def : b2 - db2 + da2 = bp2; have hbp2 : bp2 + db2 = b2 + da2 := by rw [← hbp2_def, Nat.add_right_comm, Nat.sub_add_cancel hdb2]
  clear hbp2_def
  generalize hbp3_def : b3 - db3 + da3 = bp3; have hbp3 : bp3 + db3 = b3 + da3 := by rw [← hbp3_def, Nat.add_right_comm, Nat.sub_add_cancel hdb3]
  clear hbp3_def
  have h2Sa_Sb := k4_drop_ok a0 a1 a2 a3 b0 b1 b2 b3 da0 da1 da2 da3 db0 db1 db2 db3 ap0 ap1 ap2 ap3 bp0 bp1 bp2 bp3 csum
    hap0 hap1 hap2 hap3 hbp0 hbp1 hbp2 hbp3 hdrop
  clear hdrop
  have hcsum_ge17 : 17 ≤ csum + 3 * nc := k4_csum_ge17 csum _ nc hcsum_eq hsum_hi
  have h2Sa_only : 2 * (ap0 + ap1 + ap2 + ap3) ≤ csum := Nat.le_trans (Nat.le_add_right _ _) h2Sa_Sb
  have hSa_c0 : (ap0 + ap1 + ap2 + ap3) + ap0 + bp0 + c0 ≤ csum :=
    k4_Sa_ci _ S0 a0 b0 da0 db0 ap0 bp0 c0 nc csum h0_1 hc0 hap0 hbp0 h2Sa_only hcsum_ge17 hnc_le1
  have hSa_c1 : (ap0 + ap1 + ap2 + ap3) + ap1 + bp1 + c1 ≤ csum :=
    k4_Sa_ci _ S1 a1 b1 da1 db1 ap1 bp1 c1 nc csum h1_1 hc1 hap1 hbp1 h2Sa_only hcsum_ge17 hnc_le1
  have hSa_c2 : (ap0 + ap1 + ap2 + ap3) + ap2 + bp2 + c2 ≤ csum :=
    k4_Sa_ci _ S2 a2 b2 da2 db2 ap2 bp2 c2 nc csum h2_1 hc2 hap2 hbp2 h2Sa_only hcsum_ge17 hnc_le1
  have hcap3 : ap3 + bp3 + c3 ≤ 8 := k4_cap3_le8 ap3 bp3 a3 b3 da3 db3 c3 (s3a + s3b) hap3 hbp3 h3_ab hc3
  have ⟨hSa_le, hap_bnds⟩ := k4_drop4_le ap0 ap1 ap2 ap3 da0 da1 da2 da3 a0 a1 a2 a3 hap0 hap1 hap2 hap3 h0_a h1_a h2_a h3_a
  have h3_5' : (s3a = 5 ∨ s3b = 5) → ap3 + bp3 + c3 ≤ 4 := fun h =>
    k4_cap3_le4 ap3 bp3 a3 b3 da3 db3 c3 (s3a + s3b) hap3 hbp3 (h3_5 h) hc3
  have hSa_c3 : (ap0 + ap1 + ap2 + ap3) + ap3 + bp3 + c3 ≤ csum := by
    have h5_a : (S0 = 5 ∨ S1 = 5 ∨ S2 = 5 ∨ s3a = 5 ∨ s3b = 5) → a0 + a1 + a2 + a3 + 5 ≤ U := fun h5 =>
      k4_drop_b4 a0 a1 a2 a3 b0 b1 b2 b3 U (hhas5 h5)
    have h := k4_u3_pure U S0 S1 S2 s3a s3b a0 a1 a2 a3 nc csum (ap0 + ap1 + ap2 + ap3) (ap3 + bp3 + c3)
      hU12 hU13 hnc hS0_lo hS01 hS12 hS2_hi hs3a_lo hs3a_hi hs3b_cases hs3b0 hS23 hS1_le4 hS2_5_rest hsum_hi hcsum_eq
      h2Sa_only hcap3 hSa_le h0_a h0_4 h1_a h1_4 h2_4 h2_5 h3_a h3_5'
      h3_44 h3_43 h3_34 h5_a
    rw [← Nat.add_assoc, ← Nat.add_assoc] at h
    exact h
  have hc_pairs : 7 ≤ c1 + c2 ∧ 4 ≤ c3 + c2 :=
    k4_hc_pairs_aux S1 S2 s3a s3b c1 c2 c3 nc hS1_le4 hS2_hi hS3_hi hS2_5_rest hc1 hc2 hc3 hnc_le1
  have hc_ord : c2 ≤ c1 ∧ c1 ≤ c0 := k4_hc_ord_aux S0 S1 S2 c0 c1 c2 nc hS01 hS12 hc0 hc1 hc2
  exact k4_finish c0 c1 c2 c3 csum ap0 ap1 ap2 ap3 bp0 bp1 bp2 bp3 hcsum_def hc_ord hc_pairs hap_bnds
    h2Sa_Sb hSa_c0 hSa_c1 hSa_c2 hSa_c3

/-- Branch 4 (`SPLIT-D9`): Closes any `4`-colorable `L_3` containing a `K_4` (both `m = 4 K_4` and
`m = 5` 4-colorable `K_4`, excluding `(3,3,3,3,3)`), via TWO calls to `exists_offdiag_transport`! -/
theorem color_of_four_coloring_k4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (h55 : 55 ≤ L.card)
    (hm_le5 : (L.filter fun b => 3 ≤ b.card).card ≤ 5)
    (hU12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (F : Finset (Finset (Fin 13))) (hFL3 : F ⊆ L.filter fun b => 3 ≤ b.card)
    (hFcard : F.card = 4)
    (hFclique : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    -- If m = 5, give the 5th block B5 disjoint from some Ba ∈ F (and exclude (3,3,3,3,3))
    (hnot33333 : (L.filter fun b => 3 ≤ b.card).card = 5 → 16 ≤ ∑ B ∈ L.filter (fun b => 3 ≤ b.card), B.card)
    (hm4_le4 : (L.filter fun b => 3 ≤ b.card).card = 4 → ∀ B ∈ L.filter (fun b => 3 ≤ b.card), B.card ≤ 4)
    (h5disj : ∀ B5 ∈ (L.filter fun b => 3 ≤ b.card) \ F, ∃ Ba ∈ F, Disjoint Ba B5) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun e => e.card = 2
  set U := L3.biUnion id
  have hUle13 : U.card ≤ 13 := by
    calc U.card ≤ (Finset.univ : Finset (Fin 13)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 13 := by rw [Finset.card_univ, Fintype.card_fin]
  have hsum19 : ∑ B ∈ L3, B.card ≤ 19 := sum_card_L3_le_19 L hsize hlin hcov hle5 h55 hm_le5
  -- First prove ov ≥ 3 from K_4 F: 6 = ∑ C(d_F, 2) ≤ 2 * ∑ (d_F - 1) ≤ 2 * (∑ |B| - |U|)
  have hov3 : U.card + 3 ≤ ∑ B ∈ L3, B.card := by
    have hcl := sum_choose_vdeg_of_clique F
      (fun a ha b hb => hlin a (Finset.mem_filter.mp (hFL3 ha)).1 b (Finset.mem_filter.mp (hFL3 hb)).1) hFclique
    rw [hFcard] at hcl
    have hch4 : (4 : ℕ).choose 2 = 6 := rfl
    rw [hch4] at hcl
    have hle2 : ∀ v : Fin 13, (F.filter fun B => v ∈ B).card.choose 2 ≤
        2 * ((F.filter fun B => v ∈ B).card - 1) := by
      intro v
      have hle4 : (F.filter fun B => v ∈ B).card ≤ 4 := by
        rw [← hFcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have hc : (F.filter fun B => v ∈ B).card = 0 ∨ (F.filter fun B => v ∈ B).card = 1 ∨
          (F.filter fun B => v ∈ B).card = 2 ∨ (F.filter fun B => v ∈ B).card = 3 ∨
          (F.filter fun B => v ∈ B).card = 4 := by omega
      rcases hc with h | h | h | h | h <;> rw [h] <;> decide
    have hsum_le : 6 ≤ 2 * ∑ v : Fin 13, ((F.filter fun B => v ∈ B).card - 1) := by
      rw [← hcl, Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => hle2 v
    have hmono : ∑ v : Fin 13, ((F.filter fun B => v ∈ B).card - 1) ≤
        ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) := by
      have hzero : ∀ v ∈ (Finset.univ : Finset (Fin 13)), v ∉ U →
          (L3.filter fun B => v ∈ B).card - 1 = 0 := by
        intro v _ hvU
        have h0 : (L3.filter fun B => v ∈ B).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro B hBL3 hvB; exact hvU (Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩)
        omega
      rw [Finset.sum_subset (Finset.subset_univ U) hzero]
      exact Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right
        (Finset.card_le_card (Finset.filter_subset_filter _ hFL3)) 1
    have hov_eq := sum_card_eq_union_add_ov L3
    change ∑ B ∈ L3, B.card = U.card + ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) at hov_eq
    omega
  -- Extract Ba ∈ F (and optional B5 if m = 5) and order the remaining 3 blocks of F \ {Ba} ascending!
  have hF_le : 4 ≤ L3.card := by rw [← hFcard]; exact Finset.card_le_card hFL3
  have hba_ex : ∃ (Ba : Finset (Fin 13)) (hBaF : Ba ∈ F) (s3b : ℕ) (B5opt : Finset (Finset (Fin 13))),
      (L3.card = 4 → B5opt = ∅ ∧ s3b = 0 ∧ ∀ B ∈ F, B.card ≤ Ba.card) ∧
      (L3.card = 5 → ∃ B5 ∈ L3 \ F, B5opt = {B5} ∧ s3b = B5.card ∧ Disjoint Ba B5) := by
    by_cases hm4 : L3.card = 4
    · obtain ⟨Ba, hBaF, hBam⟩ := Finset.exists_max_image F Finset.card (Finset.card_pos.mp (by omega))
      exact ⟨Ba, hBaF, 0, ∅, fun _ => ⟨rfl, rfl, hBam⟩, fun h => by omega⟩
    · have hm5 : L3.card = 5 := by omega
      have hdiff_card : (L3 \ F).card = 1 := by
        rw [Finset.card_sdiff_of_subset hFL3, hm5, hFcard]
      obtain ⟨B5, hB5eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hB5mem : B5 ∈ L3 \ F := hB5eq ▸ Finset.mem_singleton_self B5
      obtain ⟨Ba, hBaF, hdisj⟩ := h5disj B5 hB5mem
      exact ⟨Ba, hBaF, B5.card, {B5}, fun h => by omega, fun _ => ⟨B5, hB5mem, rfl, rfl, hdisj⟩⟩
  obtain ⟨Ba, hBaF, s3b, B5opt, hcase4, hcase5⟩ := hba_ex
  have hFer_card : (F.erase Ba).card = 3 := by rw [Finset.card_erase_of_mem hBaF, hFcard]
  let e3 : Fin 3 ≃ ↑(F.erase Ba) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFer_card])).symm
  obtain ⟨σ, hσ01, hσ12⟩ := exists_perm_sort3 (fun i => (e3 i).1.card)
  let B0 : Finset (Fin 13) := (e3 (σ 0)).1
  let B1 : Finset (Fin 13) := (e3 (σ 1)).1
  let B2 : Finset (Fin 13) := (e3 (σ 2)).1
  have hB0F : B0 ∈ F := Finset.mem_of_mem_erase (e3 (σ 0)).2
  have hB1F : B1 ∈ F := Finset.mem_of_mem_erase (e3 (σ 1)).2
  have hB2F : B2 ∈ F := Finset.mem_of_mem_erase (e3 (σ 2)).2
  have hB0neBa : B0 ≠ Ba := Finset.ne_of_mem_erase (e3 (σ 0)).2
  have hB1neBa : B1 ≠ Ba := Finset.ne_of_mem_erase (e3 (σ 1)).2
  have hB2neBa : B2 ≠ Ba := Finset.ne_of_mem_erase (e3 (σ 2)).2
  have hB01 : B0 ≠ B1 := fun h => by
    have := σ.injective (e3.injective (Subtype.ext h)); exact (by decide : (0 : Fin 3) ≠ 1) this
  have hB02 : B0 ≠ B2 := fun h => by
    have := σ.injective (e3.injective (Subtype.ext h)); exact (by decide : (0 : Fin 3) ≠ 2) this
  have hB12 : B1 ≠ B2 := fun h => by
    have := σ.injective (e3.injective (Subtype.ext h)); exact (by decide : (1 : Fin 3) ≠ 2) this
  have hFeq : F = {B0, B1, B2, Ba} := by
    have hsub : ({B0, B1, B2, Ba} : Finset (Finset (Fin 13))) ⊆ F := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hB01, hB02, hB0neBa]),
        Finset.card_insert_of_notMem (by simp [hB12, hB1neBa]),
        Finset.card_pair hB2neBa, hFcard]
  have hL3eq : L3 = F ∪ B5opt := by
    by_cases hm4 : L3.card = 4
    · rw [(hcase4 hm4).1, Finset.union_empty]
      exact (Finset.eq_of_subset_of_card_le hFL3 (by rw [hm4, hFcard])).symm
    · have hm5 : L3.card = 5 := by omega
      obtain ⟨B5, hB5mem, hB5opt, _, _⟩ := hcase5 hm5
      rw [hB5opt]
      have hsub : F ∪ {B5} ⊆ L3 := Finset.union_subset hFL3 (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hB5mem).1)
      have hnot : B5 ∉ F := (Finset.mem_sdiff.mp hB5mem).2
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot), hFcard, Finset.card_singleton, hm5]
  -- Define proper 4-coloring colL : L3 → Fin 4 with 0 -> B0, 1 -> B1, 2 -> B2, 3 -> {Ba} ∪ B5opt
  let colL : ↑L3 → Fin 4 := fun A =>
    if A.1 = B0 then 0 else if A.1 = B1 then 1 else if A.1 = B2 then 2 else 3
  have hcolL : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B := by
    intro A B hne hmeet hceq
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have h0_iff : ∀ X : ↑L3, colL X = 0 ↔ X.1 = B0 := fun X => by
      dsimp only [colL]; by_cases h0 : X.1 = B0
      · rw [if_pos h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
      · rw [if_neg h0]; by_cases h1 : X.1 = B1
        · rw [if_pos h1]; exact ⟨fun h => ((by decide : (1 : Fin 4) ≠ 0) h).elim, fun h => (h0 h).elim⟩
        · rw [if_neg h1]; by_cases h2 : X.1 = B2
          · rw [if_pos h2]; exact ⟨fun h => ((by decide : (2 : Fin 4) ≠ 0) h).elim, fun h => (h0 h).elim⟩
          · rw [if_neg h2]; exact ⟨fun h => ((by decide : (3 : Fin 4) ≠ 0) h).elim, fun h => (h0 h).elim⟩
    have h1_iff : ∀ X : ↑L3, colL X = 1 ↔ X.1 ≠ B0 ∧ X.1 = B1 := fun X => by
      dsimp only [colL]; by_cases h0 : X.1 = B0
      · rw [if_pos h0]; exact ⟨fun h => ((by decide : (0 : Fin 4) ≠ 1) h).elim, fun h => (h.1 h0).elim⟩
      · rw [if_neg h0]; by_cases h1 : X.1 = B1
        · rw [if_pos h1]; exact ⟨fun _ => ⟨h0, h1⟩, fun _ => rfl⟩
        · rw [if_neg h1]; by_cases h2 : X.1 = B2
          · rw [if_pos h2]; exact ⟨fun h => ((by decide : (2 : Fin 4) ≠ 1) h).elim, fun h => (h1 h.2).elim⟩
          · rw [if_neg h2]; exact ⟨fun h => ((by decide : (3 : Fin 4) ≠ 1) h).elim, fun h => (h1 h.2).elim⟩
    have h2_iff : ∀ X : ↑L3, colL X = 2 ↔ X.1 ≠ B0 ∧ X.1 ≠ B1 ∧ X.1 = B2 := fun X => by
      dsimp only [colL]; by_cases h0 : X.1 = B0
      · rw [if_pos h0]; exact ⟨fun h => ((by decide : (0 : Fin 4) ≠ 2) h).elim, fun h => (h.1 h0).elim⟩
      · rw [if_neg h0]; by_cases h1 : X.1 = B1
        · rw [if_pos h1]; exact ⟨fun h => ((by decide : (1 : Fin 4) ≠ 2) h).elim, fun h => (h.2.1 h1).elim⟩
        · rw [if_neg h1]; by_cases h2 : X.1 = B2
          · rw [if_pos h2]; exact ⟨fun _ => ⟨h0, h1, h2⟩, fun _ => rfl⟩
          · rw [if_neg h2]; exact ⟨fun h => ((by decide : (3 : Fin 4) ≠ 2) h).elim, fun h => (h2 h.2.2).elim⟩
    have h3_iff : ∀ X : ↑L3, colL X = 3 ↔ X.1 ≠ B0 ∧ X.1 ≠ B1 ∧ X.1 ≠ B2 := fun X => by
      dsimp only [colL]; by_cases h0 : X.1 = B0
      · rw [if_pos h0]; exact ⟨fun h => ((by decide : (0 : Fin 4) ≠ 3) h).elim, fun h => (h.1 h0).elim⟩
      · rw [if_neg h0]; by_cases h1 : X.1 = B1
        · rw [if_pos h1]; exact ⟨fun h => ((by decide : (1 : Fin 4) ≠ 3) h).elim, fun h => (h.2.1 h1).elim⟩
        · rw [if_neg h1]; by_cases h2 : X.1 = B2
          · rw [if_pos h2]; exact ⟨fun h => ((by decide : (2 : Fin 4) ≠ 3) h).elim, fun h => (h.2.2 h2).elim⟩
          · rw [if_neg h2]; exact ⟨fun _ => ⟨h0, h1, h2⟩, fun _ => rfl⟩
    have hcA : colL A = 0 ∨ colL A = 1 ∨ colL A = 2 ∨ colL A = 3 := by
      generalize colL A = c; fin_cases c <;> simp
    rcases hcA with hA | hA | hA | hA
    · have hB : colL B = 0 := hceq.symm.trans hA
      exact hne1 (((h0_iff A).mp hA).trans ((h0_iff B).mp hB).symm)
    · have hB : colL B = 1 := hceq.symm.trans hA
      exact hne1 (((h1_iff A).mp hA).2.trans ((h1_iff B).mp hB).2.symm)
    · have hB : colL B = 2 := hceq.symm.trans hA
      exact hne1 (((h2_iff A).mp hA).2.2.trans ((h2_iff B).mp hB).2.2.symm)
    · have hB : colL B = 3 := hceq.symm.trans hA
      obtain ⟨hA0, hA1, hA2⟩ := (h3_iff A).mp hA
      obtain ⟨hB0, hB1, hB2⟩ := (h3_iff B).mp hB
      have hA3 : A.1 = Ba ∨ A.1 ∈ B5opt := by
        have hAm : A.1 ∈ F ∪ B5opt := hL3eq ▸ A.2
        rw [Finset.mem_union, hFeq] at hAm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hAm
        rcases hAm with (h | h | h | h) | h
        · exact (hA0 h).elim
        · exact (hA1 h).elim
        · exact (hA2 h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hB3 : B.1 = Ba ∨ B.1 ∈ B5opt := by
        have hBm : B.1 ∈ F ∪ B5opt := hL3eq ▸ B.2
        rw [Finset.mem_union, hFeq] at hBm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hBm
        rcases hBm with (h | h | h | h) | h
        · exact (hB0 h).elim
        · exact (hB1 h).elim
        · exact (hB2 h).elim
        · exact Or.inl h
        · exact Or.inr h
      by_cases hm4 : L3.card = 4
      · rw [(hcase4 hm4).1] at hA3 hB3
        simp only [Finset.notMem_empty, or_false] at hA3 hB3
        exact hne1 (hA3.trans hB3.symm)
      · have hm5 : L3.card = 5 := by omega
        obtain ⟨B5, _, hB5opt, _, hdisj⟩ := hcase5 hm5
        rw [hB5opt] at hA3 hB3
        simp only [Finset.mem_singleton] at hA3 hB3
        rcases hA3 with rfl | rfl <;> rcases hB3 with h | h
        · exact hne1 h.symm
        · rw [h] at hmeet; exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
        · rw [h] at hmeet; exact Finset.not_disjoint_iff_nonempty_inter.mpr (by rwa [Finset.inter_comm]) hdisj
        · exact hne1 h.symm
  let Ccls : Fin 4 → Finset (Finset (Fin 13)) := fun i => L3.filter (fun B => ∃ h : B ∈ L3, colL ⟨B, h⟩ = i)
  let S : Fin 4 → Finset (Fin 13) := fun i => (Ccls i).biUnion id
  obtain ⟨hScov, hSsub, _, hSsum, hSdeg⟩ := color_supports_props L3 colL hcolL Ccls (fun _ => rfl) S (fun _ => rfl)
  -- Identify S 0 = B0, S 1 = B1, S 2 = B2, S 3 = Ba ∪ (⋃ B5opt)
  have hS0_eq : S 0 = B0 := by
    have hC0 : Ccls 0 = {B0} := by
      ext B; simp only [Ccls, Finset.mem_filter, Finset.mem_singleton, colL]
      constructor
      · rintro ⟨_, _, h⟩; split_ifs at h with h0 h1 h2
        · exact h0
        · exact (by decide : (1 : Fin 4) ≠ 0) h |>.elim
        · exact (by decide : (2 : Fin 4) ≠ 0) h |>.elim
        · exact (by decide : (3 : Fin 4) ≠ 0) h |>.elim
      · rintro rfl; exact ⟨hFL3 hB0F, hFL3 hB0F, by simp⟩
    simp [S, hC0]
  have hS1_eq : S 1 = B1 := by
    have hC1 : Ccls 1 = {B1} := by
      ext B; simp only [Ccls, Finset.mem_filter, Finset.mem_singleton, colL]
      constructor
      · rintro ⟨_, _, h⟩; split_ifs at h with h0 h1 h2
        · exact (by decide : (0 : Fin 4) ≠ 1) h |>.elim
        · exact h1
        · exact (by decide : (2 : Fin 4) ≠ 1) h |>.elim
        · exact (by decide : (3 : Fin 4) ≠ 1) h |>.elim
      · rintro rfl; exact ⟨hFL3 hB1F, hFL3 hB1F, by simp [hB01.symm]⟩
    simp [S, hC1]
  have hS2_eq : S 2 = B2 := by
    have hC2 : Ccls 2 = {B2} := by
      ext B; simp only [Ccls, Finset.mem_filter, Finset.mem_singleton, colL]
      constructor
      · rintro ⟨_, _, h⟩; split_ifs at h with h0 h1 h2
        · exact (by decide : (0 : Fin 4) ≠ 2) h |>.elim
        · exact (by decide : (1 : Fin 4) ≠ 2) h |>.elim
        · exact h2
        · exact (by decide : (3 : Fin 4) ≠ 2) h |>.elim
      · rintro rfl; exact ⟨hFL3 hB2F, hFL3 hB2F, by simp [hB02.symm, hB12.symm]⟩
    simp [S, hC2]
  have hS3_card : (S 3).card = Ba.card + s3b := by
    have hsum4 := hSsum; rw [Fin.sum_univ_four, hS0_eq, hS1_eq, hS2_eq] at hsum4
    have hL3sum : ∑ B ∈ L3, B.card = B0.card + B1.card + B2.card + Ba.card + s3b := by
      rw [hL3eq]
      by_cases hm4 : L3.card = 4
      · obtain ⟨hB5e, hs0, _⟩ := hcase4 hm4
        rw [hB5e, Finset.union_empty, hFeq,
            Finset.sum_insert (by simp [hB01, hB02, hB0neBa]),
            Finset.sum_insert (by simp [hB12, hB1neBa]),
            Finset.sum_pair hB2neBa, hs0]; omega
      · have hm5 : L3.card = 5 := by omega
        obtain ⟨B5, hB5mem, hB5opt, hs5, _⟩ := hcase5 hm5
        rw [hB5opt, Finset.sum_union (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hB5mem).2),
            Finset.sum_singleton, hFeq,
            Finset.sum_insert (by simp [hB01, hB02, hB0neBa]),
            Finset.sum_insert (by simp [hB12, hB1neBa]),
            Finset.sum_pair hB2neBa, hs5]; omega
    omega
  -- Define A_i = D_10 ∩ S_i, B_i = D_9 ∩ S_i
  let D10 := U.filter fun v => (L2.filter fun e => v ∈ e).card = 10
  let D9 := U.filter fun v => (L2.filter fun e => v ∈ e).card = 9
  let A : Fin 4 → Finset (Fin 13) := fun i => D10 ∩ S i
  let Bset : Fin 4 → Finset (Fin 13) := fun i => D9 ∩ S i
  let a : Fin 4 → ℕ := fun i => (A i).card
  let b : Fin 4 → ℕ := fun i => (Bset i).card
  have hD109_disj : Disjoint D10 D9 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdeg9 : ∀ v ∈ U, 9 ≤ (L2.filter fun e => v ∈ e).card →
      (L3.filter fun B => v ∈ B).card = 1 ∧
      ∃ B ∈ L3, v ∈ B ∧ (L2.filter fun e => v ∈ e).card + B.card = 13 :=
    fun v hv h9 => deg_L2_ge_nine_unique L hsize hlin hcov v hv h9
  have hD_deg1 : ∀ v ∈ D10 ∪ D9, (Finset.univ.filter fun i : Fin 4 => v ∈ S i).card = 1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rw [← hSdeg v]
      exact (hdeg9 v (Finset.mem_filter.mp h1).1 (by have := (Finset.mem_filter.mp h1).2; omega)).1
    · rw [← hSdeg v]
      exact (hdeg9 v (Finset.mem_filter.mp h2).1 (by have := (Finset.mem_filter.mp h2).2; omega)).1
  have hAB_disj_S : ∀ i j : Fin 4, i ≠ j → Disjoint (A i ∪ Bset i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro v hvi hvSj
    have hvU12 : v ∈ D10 ∪ D9 ∧ v ∈ S i := by
      rcases Finset.mem_union.mp hvi with h1 | h2
      · exact ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h1).2⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h2).2⟩
    have h1 := hD_deg1 v hvU12.1
    have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => v ∈ S k).card := by
      have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ.filter fun k : Fin 4 => v ∈ S k := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU12.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvSj⟩
      exact (Finset.card_pair hij).symm ▸ Finset.card_le_card hsub
    omega
  have hA_pw : ∀ i j : Fin 4, i ≠ j → Disjoint (A i) (A j) :=
    fun i j hij => Disjoint.mono Finset.subset_union_left Finset.inter_subset_right (hAB_disj_S i j hij)
  have hB_pw : ∀ i j : Fin 4, i ≠ j → Disjoint (Bset i) (Bset j) :=
    fun i j hij => Disjoint.mono Finset.subset_union_right Finset.inter_subset_right (hAB_disj_S i j hij)
  have hA_uni : (Finset.univ : Finset (Fin 4)).biUnion A = D10 := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_inter]
    constructor
    · rintro ⟨_, hvD, _⟩; exact hvD
    · intro hvD
      obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hvD).1
      exact ⟨colL ⟨B, hBL3⟩, hvD, hScov ⟨B, hBL3⟩ hvB⟩
  have hB_uni : (Finset.univ : Finset (Fin 4)).biUnion Bset = D9 := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bset, Finset.mem_inter]
    constructor
    · rintro ⟨_, hvD, _⟩; exact hvD
    · intro hvD
      obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hvD).1
      exact ⟨colL ⟨B, hBL3⟩, hvD, hScov ⟨B, hBL3⟩ hvB⟩
  have hAsum : a 0 + a 1 + a 2 + a 3 = D10.card := by
    have h1 := congrArg Finset.card hA_uni
    rw [Finset.card_biUnion (fun i _ j _ hij => hA_pw i j hij), Fin.sum_univ_four] at h1; exact h1
  have hBsum : b 0 + b 1 + b 2 + b 3 = D9.card := by
    have h1 := congrArg Finset.card hB_uni
    rw [Finset.card_biUnion (fun i _ j _ hij => hB_pw i j hij), Fin.sum_univ_four] at h1; exact h1
  -- Per-block bounds on D10 ∩ X and D9 ∩ X (blocks in K_4 have ≥ 1 overlap vertex not in D10 ∪ D9!)
  have hblk_k4_bound : ∀ X ∈ F,
      (D10 ∩ X).card ≤ (if X.card = 3 then 2 else 0) ∧
      (D9 ∩ X).card ≤ (if X.card = 4 then 3 else 0) := by
    intro X hXF
    -- Pick Y ∈ F with Y ≠ X; X ∩ Y is nonempty, so pick w ∈ X ∩ Y (not in D10 ∪ D9!)
    have hne_ex : ∃ Y ∈ F, Y ≠ X := by
      have hpos : 0 < (F.erase X).card := by rw [Finset.card_erase_of_mem hXF, hFcard]; omega
      obtain ⟨Y, hY⟩ := Finset.card_pos.mp hpos
      exact ⟨Y, Finset.mem_of_mem_erase hY, Finset.ne_of_mem_erase hY⟩
    obtain ⟨Y, hYF, hYX⟩ := hne_ex
    obtain ⟨w, hwXY⟩ := hFclique X hXF Y hYF hYX.symm
    obtain ⟨hwX, hwY⟩ := Finset.mem_inter.mp hwXY
    have hw_deg2 : 2 ≤ (L3.filter fun B => w ∈ B).card := by
      have hsub : ({X, Y} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => w ∈ B := by
        intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hFL3 hXF, hwX⟩
        · exact Finset.mem_filter.mpr ⟨hFL3 hYF, hwY⟩
      exact (Finset.card_pair hYX.symm).symm ▸ Finset.card_le_card hsub
    have hw_not10 : w ∉ D10 := fun hw => by
      have h1 := (hdeg9 w (Finset.mem_filter.mp hw).1
        (by have := (Finset.mem_filter.mp hw).2; omega)).1
      omega
    have hw_not9 : w ∉ D9 := fun hw => by
      have h1 := (hdeg9 w (Finset.mem_filter.mp hw).1
        (by have := (Finset.mem_filter.mp hw).2; omega)).1
      omega
    constructor
    · split_ifs with hX3
      · have hsub : D10 ∩ X ⊆ X.erase w := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => hw_not10 (h ▸ (Finset.mem_inter.mp hv).1), (Finset.mem_inter.mp hv).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hwX, hX3] at hle; exact hle
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hvD, hvX⟩ := Finset.mem_inter.mp hv
        obtain ⟨h1, B, hBL3, hvB, hsum13⟩ := hdeg9 v
          (Finset.mem_filter.mp hvD).1 (by have := (Finset.mem_filter.mp hvD).2; omega)
        have hXB : X = B := Finset.card_le_one.mp (le_of_eq h1)
          X (Finset.mem_filter.mpr ⟨hFL3 hXF, hvX⟩) B (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
        have h10 := (Finset.mem_filter.mp hvD).2
        subst hXB; omega
    · split_ifs with hX4
      · have hsub : D9 ∩ X ⊆ X.erase w := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => hw_not9 (h ▸ (Finset.mem_inter.mp hv).1), (Finset.mem_inter.mp hv).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hwX, hX4] at hle; exact hle
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hvD, hvX⟩ := Finset.mem_inter.mp hv
        obtain ⟨h1, B, hBL3, hvB, hsum13⟩ := hdeg9 v
          (Finset.mem_filter.mp hvD).1 (by have := (Finset.mem_filter.mp hvD).2; omega)
        have hXB : X = B := Finset.card_le_one.mp (le_of_eq h1)
          X (Finset.mem_filter.mpr ⟨hFL3 hXF, hvX⟩) B (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
        have h9 := (Finset.mem_filter.mp hvD).2
        subst hXB; omega
  have hblk_any_bound : ∀ X ∈ L3,
      (D10 ∩ X).card ≤ (if X.card = 3 then 3 else 0) ∧
      (D9 ∩ X).card ≤ (if X.card = 4 then 4 else 0) := by
    intro X hXL3
    constructor
    · split_ifs with hX3
      · rw [← hX3]; exact Finset.card_le_card Finset.inter_subset_right
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hvD, hvX⟩ := Finset.mem_inter.mp hv
        obtain ⟨h1, B, hBL3, hvB, hsum13⟩ := hdeg9 v
          (Finset.mem_filter.mp hvD).1 (by have := (Finset.mem_filter.mp hvD).2; omega)
        have hXB : X = B := Finset.card_le_one.mp (le_of_eq h1)
          X (Finset.mem_filter.mpr ⟨hXL3, hvX⟩) B (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
        have h10 := (Finset.mem_filter.mp hvD).2
        subst hXB; omega
    · split_ifs with hX4
      · rw [← hX4]; exact Finset.card_le_card Finset.inter_subset_right
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hvD, hvX⟩ := Finset.mem_inter.mp hv
        obtain ⟨h1, B, hBL3, hvB, hsum13⟩ := hdeg9 v
          (Finset.mem_filter.mp hvD).1 (by have := (Finset.mem_filter.mp hvD).2; omega)
        have hXB : X = B := Finset.card_le_one.mp (le_of_eq h1)
          X (Finset.mem_filter.mpr ⟨hXL3, hvX⟩) B (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
        have h9 := (Finset.mem_filter.mp hvD).2
        subst hXB; omega
  have hS3_sub : S 3 ⊆ Ba ∪ B5opt.biUnion id := by
    intro v hv
    obtain ⟨X, hXC, hvX⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hXL3, _, hcolX⟩ := Finset.mem_filter.mp hXC
    rw [hL3eq, Finset.mem_union, hFeq] at hXL3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hXL3
    rcases hXL3 with (rfl | rfl | rfl | rfl) | hX5
    · exfalso; dsimp only [colL] at hcolX; simp at hcolX
    · exfalso; dsimp only [colL] at hcolX; simp [hB01.symm] at hcolX
    · exfalso; dsimp only [colL] at hcolX; simp [hB02.symm, hB12.symm] at hcolX
    · exact Finset.mem_union_left _ hvX
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨X, hX5, hvX⟩)
  have ha3_le : a 3 ≤ (if Ba.card = 3 then 2 else 0) + (if s3b = 3 then 3 else 0) := by
    have hBa := (hblk_k4_bound Ba hBaF).1
    by_cases hm4 : L3.card = 4
    · obtain ⟨hB5e, hs0, _⟩ := hcase4 hm4
      rw [hB5e, Finset.biUnion_empty, Finset.union_empty] at hS3_sub
      have hle : a 3 ≤ (D10 ∩ Ba).card := Finset.card_le_card (Finset.inter_subset_inter_left hS3_sub)
      omega
    · have hm5 : L3.card = 5 := by omega
      obtain ⟨B5, hB5mem, hB5opt, hs5, _⟩ := hcase5 hm5
      have hB5u : B5opt.biUnion id = B5 := by rw [hB5opt]; simp
      rw [hB5u] at hS3_sub
      have hsub : A 3 ⊆ (D10 ∩ Ba) ∪ (D10 ∩ B5) := by
        intro v hv; obtain ⟨hvD, hvS⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_union.mp (hS3_sub hvS) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvD, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvD, h2⟩)
      have hB5b := (hblk_any_bound B5 (Finset.mem_sdiff.mp hB5mem).1).1
      rw [← hs5] at hB5b
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hBa hB5b))
  have hb3_le : b 3 ≤ (if Ba.card = 4 then 3 else 0) + (if s3b = 4 then 4 else 0) := by
    have hBa := (hblk_k4_bound Ba hBaF).2
    by_cases hm4 : L3.card = 4
    · obtain ⟨hB5e, hs0, _⟩ := hcase4 hm4
      rw [hB5e, Finset.biUnion_empty, Finset.union_empty] at hS3_sub
      have hle : b 3 ≤ (D9 ∩ Ba).card := Finset.card_le_card (Finset.inter_subset_inter_left hS3_sub)
      omega
    · have hm5 : L3.card = 5 := by omega
      obtain ⟨B5, hB5mem, hB5opt, hs5, _⟩ := hcase5 hm5
      have hB5u : B5opt.biUnion id = B5 := by rw [hB5opt]; simp
      rw [hB5u] at hS3_sub
      have hsub : Bset 3 ⊆ (D9 ∩ Ba) ∪ (D9 ∩ B5) := by
        intro v hv; obtain ⟨hvD, hvS⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_union.mp (hS3_sub hvS) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvD, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvD, h2⟩)
      have hB5b := (hblk_any_bound B5 (Finset.mem_sdiff.mp hB5mem).1).2
      rw [← hs5] at hB5b
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hBa hB5b))
  -- Global bound: 3 * (D10.card + D9.card) + ∑ |B| ≤ 4 * U.card
  have hglob : 3 * (a 0 + a 1 + a 2 + a 3 + b 0 + b 1 + b 2 + b 3) +
      (B0.card + B1.card + B2.card + (Ba.card + s3b)) ≤ 4 * U.card := by
    have hsum_eq : B0.card + B1.card + B2.card + (Ba.card + s3b) = ∑ B ∈ L3, B.card := by
      have h1 := hSsum; rw [Fin.sum_univ_four, hS0_eq, hS1_eq, hS2_eq, hS3_card] at h1; exact h1
    rw [hsum_eq]
    have h1 : ∑ B ∈ L3, B.card = ∑ v ∈ U, (L3.filter fun B => v ∈ B).card := by
      rw [sum_card_eq_sum_vdeg]
      refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
      intro v _ hvU
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hBL3 hvB; exact hvU (Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩)
    let D109 := D10 ∪ D9
    have hD109_card : D109.card = D10.card + D9.card := Finset.card_union_of_disjoint hD109_disj
    have hD109_sub : D109 ⊆ U := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle_sum : ∑ v ∈ U, (L3.filter fun B => v ∈ B).card ≤
        ∑ v ∈ U, (if v ∈ D109 then 1 else 4) := by
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hvD
      · rw [hSdeg v]; exact le_of_eq (hD_deg1 v hvD)
      · rw [hSdeg v]
        calc (Finset.univ.filter fun i : Fin 4 => v ∈ S i).card
            ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 4 := by rw [Finset.card_univ, Fintype.card_fin]
    have hsplit : ∑ v ∈ U, (if v ∈ D109 then (1 : ℕ) else 4) + 3 * D109.card = 4 * U.card := by
      have hdisj : Disjoint D109 (U \ D109) := disjoint_sdiff_self_right
      have hun : D109 ∪ (U \ D109) = U := Finset.union_sdiff_of_subset hD109_sub
      have hsum_u : ∑ v ∈ U, (if v ∈ D109 then (1 : ℕ) else 4) =
          ∑ v ∈ D109, (if v ∈ D109 then (1 : ℕ) else 4) + ∑ v ∈ U \ D109, (if v ∈ D109 then (1 : ℕ) else 4) := by
        conv_lhs => rw [← hun]
        exact Finset.sum_union hdisj
      have hs1 : ∑ v ∈ D109, (if v ∈ D109 then (1 : ℕ) else 4) = D109.card := by
        calc ∑ v ∈ D109, (if v ∈ D109 then (1 : ℕ) else 4) = ∑ _v ∈ D109, 1 :=
              Finset.sum_congr rfl fun v hv => if_pos hv
          _ = D109.card := by simp
      have hs2 : ∑ v ∈ U \ D109, (if v ∈ D109 then (1 : ℕ) else 4) = 4 * (U \ D109).card := by
        calc ∑ v ∈ U \ D109, (if v ∈ D109 then (1 : ℕ) else 4) = ∑ _v ∈ U \ D109, 4 :=
              Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_sdiff.mp hv).2
          _ = 4 * (U \ D109).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum_u, hs1, hs2, Finset.card_sdiff_of_subset hD109_sub]
      have hleU : D109.card ≤ U.card := Finset.card_le_card hD109_sub
      omega
    omega
  -- 5-block disjoint from D10 ∪ D9, 4-block disjoint from D10!
  have hhas5 : (B0.card = 5 ∨ B1.card = 5 ∨ B2.card = 5 ∨ Ba.card = 5 ∨ s3b = 5) →
      a 0 + a 1 + a 2 + a 3 + b 0 + b 1 + b 2 + b 3 + 5 ≤ U.card := by
    intro h5
    have hex5 : ∃ X ∈ L3, X.card = 5 := by
      rcases h5 with h | h | h | h | h
      · exact ⟨B0, hFL3 hB0F, h⟩
      · exact ⟨B1, hFL3 hB1F, h⟩
      · exact ⟨B2, hFL3 hB2F, h⟩
      · exact ⟨Ba, hFL3 hBaF, h⟩
      · by_cases hm4 : L3.card = 4
        · have := (hcase4 hm4).2.1; omega
        · obtain ⟨B5, hB5mem, _, hs5, _⟩ := hcase5 (by omega)
          exact ⟨B5, (Finset.mem_sdiff.mp hB5mem).1, hs5.symm.trans h⟩
    obtain ⟨X, hXL3, hX5⟩ := hex5
    have hdisj : Disjoint (D10 ∪ D9) X := by
      rw [Finset.disjoint_left]; intro v hv hvX
      have hge9 : 9 ≤ (L2.filter fun e => v ∈ e).card := by
        rcases Finset.mem_union.mp hv with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
      change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
      have hge4 : 4 ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := by
        have := Finset.single_le_sum (s := L3.filter fun b => v ∈ b)
          (f := fun B : Finset (Fin 13) => B.card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hXL3, hvX⟩)
        omega
      omega
    have hsub : (D10 ∪ D9) ∪ X ⊆ U := Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (fun v hv => Finset.mem_biUnion.mpr ⟨X, hXL3, hv⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hD109_disj, hX5] at hle
    omega
  have hhas4 : (B0.card = 4 ∨ B1.card = 4 ∨ B2.card = 4 ∨ Ba.card = 4 ∨ s3b = 4) →
      a 0 + a 1 + a 2 + a 3 + 4 ≤ U.card := by
    intro h4
    have hex4 : ∃ X ∈ L3, X.card = 4 := by
      rcases h4 with h | h | h | h | h
      · exact ⟨B0, hFL3 hB0F, h⟩
      · exact ⟨B1, hFL3 hB1F, h⟩
      · exact ⟨B2, hFL3 hB2F, h⟩
      · exact ⟨Ba, hFL3 hBaF, h⟩
      · by_cases hm4 : L3.card = 4
        · have := (hcase4 hm4).2.1; omega
        · obtain ⟨B5, hB5mem, _, hs5, _⟩ := hcase5 (by omega)
          exact ⟨B5, (Finset.mem_sdiff.mp hB5mem).1, hs5.symm.trans h⟩
    obtain ⟨X, hXL3, hX4⟩ := hex4
    have hdisj : Disjoint D10 X := by
      rw [Finset.disjoint_left]; intro v hv hvX
      have h10 := (Finset.mem_filter.mp hv).2
      have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
      change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
      have hge3 : 3 ≤ ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) := by
        have := Finset.single_le_sum (s := L3.filter fun b => v ∈ b)
          (f := fun B : Finset (Fin 13) => B.card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hXL3, hvX⟩)
        omega
      omega
    have hsub : D10 ∪ X ⊆ U := Finset.union_subset (Finset.filter_subset _ _)
      (fun v hv => Finset.mem_biUnion.mpr ⟨X, hXL3, hv⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hX4] at hle
    omega
  -- Verify side conditions for k4_arith_ok
  have hB0_3 : 3 ≤ B0.card := (Finset.mem_filter.mp (hFL3 hB0F)).2
  have hB2_5 : B2.card ≤ 5 := hle5 B2 (Finset.mem_filter.mp (hFL3 hB2F)).1
  have hBa_3 : 3 ≤ Ba.card := (Finset.mem_filter.mp (hFL3 hBaF)).2
  have hBa_5 : Ba.card ≤ 5 := hle5 Ba (Finset.mem_filter.mp (hFL3 hBaF)).1
  have hs3b_c : s3b = 0 ∨ (3 ≤ s3b ∧ s3b ≤ 5) := by
    by_cases hm4 : L3.card = 4
    · exact Or.inl (hcase4 hm4).2.1
    · obtain ⟨B5, hB5mem, _, hs5, _⟩ := hcase5 (by omega)
      have hB5L3 := (Finset.mem_sdiff.mp hB5mem).1
      exact Or.inr ⟨hs5 ▸ (Finset.mem_filter.mp hB5L3).2, hs5 ▸ hle5 B5 (Finset.mem_filter.mp hB5L3).1⟩
  have hs3b0 : s3b = 0 → Ba.card = 4 := by
    intro hs0
    have hm4 : L3.card = 4 := by
      by_contra hne
      obtain ⟨B5, hB5mem, _, hs5, _⟩ := hcase5 (by omega)
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB5mem).1).2; omega
    have hBa4 : Ba.card ≤ 4 := hm4_le4 hm4 Ba (hFL3 hBaF)
    have hmax := (hcase4 hm4).2.2
    have hsum_eq : B0.card + B1.card + B2.card + Ba.card = ∑ B ∈ L3, B.card := by
      have h1 := hSsum; rw [Fin.sum_univ_four, hS0_eq, hS1_eq, hS2_eq, hS3_card, hs0] at h1; omega
    have := hmax B0 hB0F; have := hmax B1 hB1F; have := hmax B2 hB2F
    omega
  have hS23 : B2.card ≤ Ba.card + s3b := by
    by_cases hm4 : L3.card = 4
    · have := (hcase4 hm4).2.2 B2 hB2F; omega
    · obtain ⟨B5, hB5mem, _, hs5, _⟩ := hcase5 (by omega)
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB5mem).1).2; omega
  have hno55 : (if B0.card = 5 then 1 else 0) + (if B1.card = 5 then 1 else 0) + (if B2.card = 5 then 1 else 0) +
      (if Ba.card = 5 then 1 else 0) + (if s3b = 5 then 1 else 0) ≤ 1 := by
    by_cases hm4 : L3.card = 4
    · have := hm4_le4 hm4 B0 (hFL3 hB0F); have := hm4_le4 hm4 B1 (hFL3 hB1F)
      have := hm4_le4 hm4 B2 (hFL3 hB2F); have := hm4_le4 hm4 Ba (hFL3 hBaF)
      have := (hcase4 hm4).2.1
      split_ifs <;> omega
    · have hm5 : L3.card = 5 := by omega
      have hle1 : (L3.filter fun B => B.card = 5).card ≤ 1 := card_five_blocks_le_one L hsize hlin hcov h55 hm5
      obtain ⟨B5, hB5mem, hB5opt, hs5, _⟩ := hcase5 hm5
      have hcnt : (L3.filter fun B => B.card = 5).card =
          (if B0.card = 5 then 1 else 0) + (if B1.card = 5 then 1 else 0) + (if B2.card = 5 then 1 else 0) +
          (if Ba.card = 5 then 1 else 0) + (if s3b = 5 then 1 else 0) := by
        have hsum_b : (L3.filter fun B => B.card = 5).card = ∑ B ∈ L3, (if B.card = 5 then 1 else 0) := by
          rw [Finset.sum_boole]; simp
        rw [hsum_b, hL3eq, hB5opt, Finset.sum_union (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hB5mem).2),
            Finset.sum_singleton, hFeq,
            Finset.sum_insert (by simp [hB01, hB02, hB0neBa]),
            Finset.sum_insert (by simp [hB12, hB1neBa]),
            Finset.sum_pair hB2neBa, ← hs5]; omega
      omega
  have hS3_hi : Ba.card + s3b ≤ 9 := by
    by_cases h5 : Ba.card = 5 ∧ s3b = 5
    · rcases h5 with ⟨h1, h2⟩; rw [if_pos h1, if_pos h2] at hno55; omega
    · rcases hs3b_c with h0 | ⟨_, h5'⟩ <;> omega
  have hsum_eq : B0.card + B1.card + B2.card + (Ba.card + s3b) = ∑ B ∈ L3, B.card := by
    have h1 := hSsum; rw [Fin.sum_univ_four, hS0_eq, hS1_eq, hS2_eq, hS3_card] at h1; exact h1
  have hnot33 : s3b ≠ 0 → 16 ≤ B0.card + B1.card + B2.card + (Ba.card + s3b) := by
    intro hne0
    have hm5 : L3.card = 5 := by
      by_contra hm
      have hm4 : L3.card = 4 := by omega
      exact hne0 (hcase4 hm4).2.1
    rw [hsum_eq]; exact hnot33333 hm5
  -- Apply k4_arith_ok!
  have harith := k4_arith_ok U.card B0.card B1.card B2.card Ba.card s3b
    (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3)
    hU12 hUle13 hB0_3 hσ01 hσ12 hB2_5 hBa_3 hBa_5 hs3b_c hs3b0 hS23 hS3_hi
    (by omega) (by omega) hnot33 hno55
    (by simpa [a, A, hS0_eq] using (hblk_k4_bound B0 hB0F).1)
    (by simpa [b, Bset, hS0_eq] using (hblk_k4_bound B0 hB0F).2)
    (by simpa [a, A, hS1_eq] using (hblk_k4_bound B1 hB1F).1)
    (by simpa [b, Bset, hS1_eq] using (hblk_k4_bound B1 hB1F).2)
    (by simpa [a, A, hS2_eq] using (hblk_k4_bound B2 hB2F).1)
    (by simpa [b, Bset, hS2_eq] using (hblk_k4_bound B2 hB2F).2)
    ha3_le hb3_le hglob hhas5 hhas4
  -- Construct the dropped vectors da, db and subsets dropA_i ⊆ A_i, dropB_i ⊆ Bset_i
  let Cone := (Finset.univ : Finset (Fin 13)) \ U
  have hCone_card : Cone.card = 13 - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let nc := 13 - U.card
  let cap : Fin 4 → ℕ := fun i => if i.1 < 3 then 9 - (S i).card - nc else 9 - (S i).card
  have hSk_le9 : ∀ k : Fin 4, k.1 < 3 → (S k).card + nc ≤ 9 := by
    intro k hk3
    have hnc1 : nc ≤ 1 := by dsimp only [nc]; omega
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · rw [hS0_eq]; exact (Nat.add_le_add (hσ01.trans (hσ12.trans hB2_5)) hnc1).trans (by decide)
    · rw [hS1_eq]; exact (Nat.add_le_add (hσ12.trans hB2_5) hnc1).trans (by decide)
    · rw [hS2_eq]; exact (Nat.add_le_add hB2_5 hnc1).trans (by decide)
    · simp at hk3
  have hcap_vals : cap 0 = 9 - B0.card - nc ∧ cap 1 = 9 - B1.card - nc ∧
      cap 2 = 9 - B2.card - nc ∧ cap 3 = 9 - (Ba.card + s3b) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cap, hS0_eq, hS1_eq, hS2_eq, hS3_card]
  let csum := ∑ i : Fin 4, cap i
  have hcsum_eq : csum = (9 - B0.card - nc) + (9 - B1.card - nc) + (9 - B2.card - nc) + (9 - (Ba.card + s3b)) := by
    dsimp only [csum]; rw [Fin.sum_univ_four, hcap_vals.1, hcap_vals.2.1, hcap_vals.2.2.1, hcap_vals.2.2.2]
  have htot_le : 2 * (a 0 + a 1 + a 2 + a 3) + (b 0 + b 1 + b 2 + b 3) ≤ csum + (2 - nc) := by
    rw [hcsum_eq]; exact harith.1
  let need := (2 * (a 0 + a 1 + a 2 + a 3) + (b 0 + b 1 + b 2 + b 3)) - csum
  have hneed_le_slack : need ≤ 2 - nc := by dsimp only [need]; omega
  have hcsum_ge12 : 12 ≤ csum := by rw [hcsum_eq]; omega
  have hneed_le_ab : need ≤ (a 0 + a 1 + a 2 + a 3) + (b 0 + b 1 + b 2 + b 3) := by
    dsimp only [need]; omega
  let sumB := ∑ i : Fin 4, b i
  let sumA := ∑ i : Fin 4, a i
  have hsumB_eq : sumB = b 0 + b 1 + b 2 + b 3 := Fin.sum_univ_four b
  have hsumA_eq : sumA = a 0 + a 1 + a 2 + a 3 := Fin.sum_univ_four a
  obtain ⟨db, hdb_bnd, hdb_sum⟩ := exists_vec_between (fun _ : Fin 4 => 0) b (min need sumB)
    (fun _ => Nat.zero_le _) (by simp) (min_le_right _ _)
  obtain ⟨da, hda_bnd, hda_sum⟩ := exists_vec_between (fun _ : Fin 4 => 0) a (need - min need sumB)
    (fun _ => Nat.zero_le _) (by simp) (by omega)
  have hdrop_sum : da 0 + da 1 + da 2 + da 3 + db 0 + db 1 + db 2 + db 3 = need := by
    have h1 : da 0 + da 1 + da 2 + da 3 = ∑ i : Fin 4, da i := (Fin.sum_univ_four da).symm
    have h2 : db 0 + db 1 + db 2 + db 3 = ∑ i : Fin 4, db i := (Fin.sum_univ_four db).symm
    omega
  -- Invoke the second part of harith!
  have hflow := harith.2 (da 0) (da 1) (da 2) (da 3) (db 0) (db 1) (db 2) (db 3)
    (hda_bnd 0).2 (hda_bnd 1).2 (hda_bnd 2).2 (hda_bnd 3).2
    (hdb_bnd 0).2 (hdb_bnd 1).2 (hdb_bnd 2).2 (hdb_bnd 3).2 (by rw [← hcsum_eq]; exact hdrop_sum)
  let ap : Fin 4 → ℕ := fun i => a i - da i
  let bp : Fin 4 → ℕ := fun i => b i - db i + da i
  let Sa := ∑ i : Fin 4, ap i
  have hSa_eq : Sa = ap 0 + ap 1 + ap 2 + ap 3 := Fin.sum_univ_four ap
  let req : Fin 4 → ℕ := fun j => (Sa - ap j) - cap j
  let hi : Fin 4 → ℕ := fun j => min (Sa - ap j) ((csum - cap j) - Sa - ap j - bp j)
  have hreq_le_hi : ∀ j : Fin 4, req j ≤ hi j := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · simpa only [req, hi, hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.2.2.2.1
    · simpa only [req, hi, hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.2.2.2.2.1
    · simpa only [req, hi, hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.2.2.2.2.2.1
    · simpa only [req, hi, hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.2.2.2.2.2.2.1
  have hreq_sum : ∑ j : Fin 4, req j ≤ Sa := by
    rw [Fin.sum_univ_four]; simpa only [req, hSa_eq, hcap_vals, ap] using hflow.2.2.2.2.2.2.2.2.1
  have hhi_sum : Sa ≤ ∑ j : Fin 4, hi j := by
    rw [Fin.sum_univ_four]; simpa only [hi, hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.2.2.2.2.2.2.2.2
  have hunc : ∀ j : Fin 4, Sa + ap j + bp j ≤ csum - cap j := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · simpa only [hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.1
    · simpa only [hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.1
    · simpa only [hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.2.1
    · simpa only [hSa_eq, hcap_vals, hcsum_eq, ap, bp] using hflow.2.2.2.1
  clear hflow harith hglob hhas5 hhas4 hno55 hs3b_c hs3b0 hnot33
  obtain ⟨col, hcol_bnd, hcol_sum⟩ := exists_vec_between req hi Sa hreq_le_hi hreq_sum hhi_sum
  -- Transport Call 1 (skips f : Fin 4 → Fin 4 → ℕ for A'_i)
  have hcol_le_off : ∀ j : Fin 4, col j ≤ (∑ i : Fin 4, ap i) - ap j := fun j =>
    (hcol_bnd j).2.trans (min_le_left _ _)
  obtain ⟨f, hf_diag, hf_row, hf_col⟩ :=
    exists_offdiag_transport Sa ap col hcol_sum hcol_le_off (le_of_eq hcol_sum)
  have hf_row_eq : ∀ i : Fin 4, ∑ j : Fin 4, f i j = ap i := by
    have hsum_eq_f : ∑ i : Fin 4, ∑ j : Fin 4, f i j = ∑ i : Fin 4, ap i := by
      rw [Finset.sum_comm]; calc ∑ j, ∑ i, f i j = ∑ j, col j := Finset.sum_congr rfl fun j _ => hf_col j
        _ = Sa := hcol_sum
    intro i; by_contra hne
    have hlt : ∑ j : Fin 4, f i j < ap i := Nat.lt_of_le_of_ne (hf_row i) hne
    have hlt_tot := Finset.sum_lt_sum (fun k _ => hf_row k) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  -- Transport Call 2 (hits g : Fin 4 → Fin 4 → ℕ for B'_i with remaining capacities r' k)
  let r' : Fin 4 → ℕ := fun k => cap k - ((Sa - ap k) - col k)
  have hreq_ok : ∀ k : Fin 4, (Sa - ap k) - col k ≤ cap k := fun k => by
    have := (hcol_bnd k).1; dsimp only [req] at this; omega
  have hr'_sum : ∑ k : Fin 4, r' k = csum - 2 * Sa := by
    have hadd : ∑ k : Fin 4, r' k + ∑ k : Fin 4, ((Sa - ap k) - col k) = csum := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hreq_ok k)
    have hta_sum : ∑ k : Fin 4, ((Sa - ap k) - col k) = 2 * Sa := by
      have h1 : ∀ k : Fin 4, ((Sa - ap k) - col k) + col k + ap k = Sa := fun k => by
        have h1' := hcol_le_off k; have h2' : ap k ≤ Sa := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change col k ≤ Sa - ap k at h1'; omega
      have h2 : ∑ k : Fin 4, (((Sa - ap k) - col k) + col k + ap k) = 4 * Sa := by
        rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcol_sum] at h2
      change ∑ k : Fin 4, ((Sa - ap k) - col k) + Sa + Sa = 4 * Sa at h2
      omega
    omega
  have h2Sa_bp : 2 * Sa + ∑ i : Fin 4, bp i ≤ csum := by
    rw [hSa_eq, Fin.sum_univ_four]
    exact k4_drop_ok (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3)
      (da 0) (da 1) (da 2) (da 3) (db 0) (db 1) (db 2) (db 3)
      (ap 0) (ap 1) (ap 2) (ap 3) (bp 0) (bp 1) (bp 2) (bp 3) csum
      (Nat.sub_add_cancel (hda_bnd 0).2) (Nat.sub_add_cancel (hda_bnd 1).2)
      (Nat.sub_add_cancel (hda_bnd 2).2) (Nat.sub_add_cancel (hda_bnd 3).2)
      (by dsimp only [bp]; rw [Nat.add_right_comm, Nat.sub_add_cancel (hdb_bnd 0).2])
      (by dsimp only [bp]; rw [Nat.add_right_comm, Nat.sub_add_cancel (hdb_bnd 1).2])
      (by dsimp only [bp]; rw [Nat.add_right_comm, Nat.sub_add_cancel (hdb_bnd 2).2])
      (by dsimp only [bp]; rw [Nat.add_right_comm, Nat.sub_add_cancel (hdb_bnd 3).2])
      hdrop_sum
  have hg_col_cap : ∀ j : Fin 4, bp j ≤ (∑ k : Fin 4, r' k) - r' j := by
    intro j
    rw [hr'_sum]
    have hcol_hi : col j ≤ (csum - cap j) - Sa - ap j - bp j := (hcol_bnd j).2.trans (min_le_right _ _)
    have hcol_off := hcol_le_off j; change col j ≤ Sa - ap j at hcol_off
    have hcap_le : cap j ≤ csum := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hreqj := hreq_ok j
    have huncj := hunc j
    have hapj : ap j ≤ Sa := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp only [r']
    omega
  obtain ⟨g, hg_diag, hg_row, hg_col⟩ :=
    exists_offdiag_transport (∑ j : Fin 4, bp j) r' bp rfl hg_col_cap (by rw [hr'_sum]; omega)
  -- Realize dropA_i ⊆ A_i (size da i) and dropB_i ⊆ Bset_i (size db i)
  have hdropA_ex : ∀ i : Fin 4, ∃ dA ⊆ A i, dA.card = da i :=
    fun i => Finset.exists_subset_card_eq (hda_bnd i).2
  have hdropB_ex : ∀ i : Fin 4, ∃ dB ⊆ Bset i, dB.card = db i :=
    fun i => Finset.exists_subset_card_eq (hdb_bnd i).2
  let dropA : Fin 4 → Finset (Fin 13) := fun i => (hdropA_ex i).choose
  let dropB : Fin 4 → Finset (Fin 13) := fun i => (hdropB_ex i).choose
  have hdropA_sub : ∀ i, dropA i ⊆ A i := fun i => (hdropA_ex i).choose_spec.1
  have hdropA_card : ∀ i, (dropA i).card = da i := fun i => (hdropA_ex i).choose_spec.2
  have hdropB_sub : ∀ i, dropB i ⊆ Bset i := fun i => (hdropB_ex i).choose_spec.1
  have hdropB_card : ∀ i, (dropB i).card = db i := fun i => (hdropB_ex i).choose_spec.2
  let Ap : Fin 4 → Finset (Fin 13) := fun i => A i \ dropA i
  let Bp : Fin 4 → Finset (Fin 13) := fun i => (Bset i \ dropB i) ∪ dropA i
  have hAp_card : ∀ i, (Ap i).card = ap i := fun i => by
    rw [Finset.card_sdiff_of_subset (hdropA_sub i), hdropA_card i]
  have hBp_disj_i : ∀ i, Disjoint (Bset i \ dropB i) (dropA i) := fun i =>
    Disjoint.mono (Finset.sdiff_subset.trans Finset.inter_subset_left)
      ((hdropA_sub i).trans Finset.inter_subset_left) hD109_disj.symm
  have hBp_card : ∀ i, (Bp i).card = bp i := fun i => by
    rw [Finset.card_union_of_disjoint (hBp_disj_i i), Finset.card_sdiff_of_subset (hdropB_sub i), hdropB_card i, hdropA_card i]
  -- Partition Ap i by f i j and Bp i by g k i
  have hPA_ex : ∀ i : Fin 4, ∃ P : Fin 4 → Finset (Fin 13),
      (∀ j, P j ⊆ Ap i) ∧ (∀ j, (P j).card = f i j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) :=
    fun i => exists_finset_partition 4 (Ap i) (f i) (by rw [hAp_card i, hf_row_eq i])
  let PA : Fin 4 → Fin 4 → Finset (Fin 13) := fun i => (hPA_ex i).choose
  have hPA_sub : ∀ i j, PA i j ⊆ Ap i := fun i => (hPA_ex i).choose_spec.1
  have hPA_card : ∀ i j, (PA i j).card = f i j := fun i => (hPA_ex i).choose_spec.2.1
  have hPA_disj : ∀ i j₁ j₂, j₁ ≠ j₂ → Disjoint (PA i j₁) (PA i j₂) := fun i => (hPA_ex i).choose_spec.2.2
  have hPA_uni : ∀ i, (Finset.univ : Finset (Fin 4)).biUnion (PA i) = Ap i :=
    fun i => mem_biUnion_of_partition_eq (hPA_sub i) (hPA_card i) (hPA_disj i) (by rw [hf_row_eq i, hAp_card i])
  have hPA_diag : ∀ i, PA i i = ∅ := fun i => by rw [← Finset.card_eq_zero, hPA_card i i, hf_diag i]
  have hPB_ex : ∀ i : Fin 4, ∃ P : Fin 4 → Finset (Fin 13),
      (∀ k, P k ⊆ Bp i) ∧ (∀ k, (P k).card = g k i) ∧ (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) :=
    fun i => exists_finset_partition 4 (Bp i) (fun k => g k i) (by rw [hBp_card i, hg_col i])
  let PB : Fin 4 → Fin 4 → Finset (Fin 13) := fun i => (hPB_ex i).choose
  have hPB_sub : ∀ i k, PB i k ⊆ Bp i := fun i => (hPB_ex i).choose_spec.1
  have hPB_card : ∀ i k, (PB i k).card = g k i := fun i => (hPB_ex i).choose_spec.2.1
  have hPB_disj : ∀ i k₁ k₂, k₁ ≠ k₂ → Disjoint (PB i k₁) (PB i k₂) := fun i => (hPB_ex i).choose_spec.2.2
  have hPB_uni : ∀ i, (Finset.univ : Finset (Fin 4)).biUnion (PB i) = Bp i :=
    fun i => mem_biUnion_of_partition_eq (hPB_sub i) (hPB_card i) (hPB_disj i) (by rw [hg_col i, hBp_card i])
  have hPB_diag : ∀ i, PB i i = ∅ := fun i => by rw [← Finset.card_eq_zero, hPB_card i i, hg_diag i]
  -- Define TA k, TB k, and T k!
  let TA : Fin 4 → Finset (Fin 13) := fun k => (Finset.univ.erase k).biUnion (fun i => Ap i \ PA i k)
  let TB : Fin 4 → Finset (Fin 13) := fun k => (Finset.univ : Finset (Fin 4)).biUnion (fun i => PB i k)
  let T : Fin 4 → Finset (Fin 13) := fun k => TA k ∪ TB k ∪ (if k.1 < 3 then Cone else ∅)
  have hTA_card : ∀ k : Fin 4, (TA k).card = (Sa - ap k) - col k := by
    intro k
    have hpw : (Finset.univ.erase k : Set (Fin 4)).PairwiseDisjoint (fun i => Ap i \ PA i k) :=
      fun i₁ _ i₂ _ hne => Disjoint.mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
        (Finset.sdiff_subset.trans Finset.sdiff_subset) (hA_pw i₁ i₂ hne)
    rw [Finset.card_biUnion hpw]
    have hterm : ∀ i ∈ Finset.univ.erase k, (Ap i \ PA i k).card = ap i - f i k := fun i _ => by
      rw [Finset.card_sdiff_of_subset (hPA_sub i k), hAp_card i, hPA_card i k]
    rw [Finset.sum_congr rfl hterm]
    have hsum_ap : ∑ i ∈ Finset.univ.erase k, ap i = Sa - ap k := by
      have := Finset.add_sum_erase Finset.univ ap (Finset.mem_univ k); omega
    have hsum_f : ∑ i ∈ Finset.univ.erase k, f i k = col k := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => f i k) (Finset.mem_univ k)
      rw [hf_diag k, zero_add, hf_col k] at h1; exact h1
    have hadd : ∑ i ∈ Finset.univ.erase k, (ap i - f i k) + ∑ i ∈ Finset.univ.erase k, f i k =
        ∑ i ∈ Finset.univ.erase k, ap i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
      calc f i k ≤ ∑ j : Fin 4, f i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        _ = ap i := hf_row_eq i
    omega
  have hTB_card : ∀ k : Fin 4, (TB k).card ≤ r' k := by
    intro k
    have hpw : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun i => PB i k) := by
      intro i₁ _ i₂ _ hne
      have h1 : Bp i₁ ⊆ A i₁ ∪ Bset i₁ := Finset.union_subset
        (Finset.sdiff_subset.trans Finset.subset_union_right) ((hdropA_sub i₁).trans Finset.subset_union_left)
      have h2 : Bp i₂ ⊆ S i₂ := Finset.union_subset
        (Finset.sdiff_subset.trans Finset.inter_subset_right) ((hdropA_sub i₂).trans Finset.inter_subset_right)
      exact Disjoint.mono ((hPB_sub i₁ k).trans h1) ((hPB_sub i₂ k).trans h2) (hAB_disj_S i₁ i₂ hne)
    rw [Finset.card_biUnion hpw]
    calc ∑ i : Fin 4, (PB i k).card = ∑ i : Fin 4, g k i := Finset.sum_congr rfl fun i _ => hPB_card i k
      _ ≤ r' k := hg_row k
  refine color_of_hit_schedule L hsize (by omega) colL hcolL S hScov T ?_ ?_ ?_ ?_
  · intro k
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv1
      exact Finset.disjoint_left.mp (Disjoint.mono_left
        (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.subset_union_left))
        (hAB_disj_S i k (Finset.mem_erase.mp hi).1)) hvi hv2
    · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv1
      by_cases hik : i = k
      · subst hik; rw [hPB_diag i] at hvi; exact absurd hvi (Finset.notMem_empty v)
      · have hsub_i : Bp i ⊆ A i ∪ Bset i := Finset.union_subset
          (Finset.sdiff_subset.trans Finset.subset_union_right) ((hdropA_sub i).trans Finset.subset_union_left)
        exact Finset.disjoint_left.mp (Disjoint.mono_left ((hPB_sub i k).trans hsub_i) (hAB_disj_S i k hik)) hvi hv2
    · split_ifs
      · exact Disjoint.mono_right (hSsub k) disjoint_sdiff_self_left
      · exact Finset.disjoint_empty_left _
  · intro k hTk
    have hTAB_le : (TA k ∪ TB k).card ≤ cap k := by
      have h1 := Finset.card_union_le (TA k) (TB k)
      have h2 := hTA_card k; have h3 := hTB_card k; have h4 := hreq_ok k
      dsimp only [r'] at h3; omega
    dsimp only [T] at hTk ⊢
    by_cases hk3 : k.1 < 3
    · rw [if_pos hk3]
      have hle := Finset.card_union_le (TA k ∪ TB k) Cone
      have hck : cap k = 9 - (S k).card - nc := if_pos hk3
      have hSk : (S k).card + nc ≤ 9 := hSk_le9 k hk3
      omega
    · rw [if_neg hk3, Finset.union_empty] at hTk ⊢
      have hpos : 0 < (TA k ∪ TB k).card := Finset.card_pos.mpr hTk
      have hck : cap k = 9 - (S k).card := if_neg hk3
      omega
  · -- Degree upper bound: every v ∈ Fin 13 reaches ≤ 9!
    intro v
    change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun k : Fin 4 => v ∈ T k).card ≤ 13 - 4
    have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
    change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
    by_cases hvU : v ∈ U
    · by_cases h10 : (L2.filter fun e => v ∈ e).card = 10
      · have hvD10 : v ∈ D10 := Finset.mem_filter.mpr ⟨hvU, h10⟩
        rw [← hA_uni] at hvD10
        obtain ⟨i, _, hvAi⟩ := Finset.mem_biUnion.mp hvD10
        by_cases hvd : v ∈ dropA i
        · have hvBpi : v ∈ Bp i := Finset.mem_union_right _ hvd
          rw [← hPB_uni i] at hvBpi
          obtain ⟨k, _, hvPB⟩ := Finset.mem_biUnion.mp hvBpi
          have h1 : 1 ≤ (Finset.univ.filter fun j : Fin 4 => v ∈ T j).card :=
            Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvPB⟩))⟩⟩
          omega
        · have hvApi : v ∈ Ap i := Finset.mem_sdiff.mpr ⟨hvAi, hvd⟩
          rw [← hPA_uni i] at hvApi
          obtain ⟨j0, _, hvPA⟩ := Finset.mem_biUnion.mp hvApi
          have hj0i : j0 ≠ i := fun h => by subst h; rw [hPA_diag j0] at hvPA; exact Finset.notMem_empty _ hvPA
          -- v ∈ TA k for both k ∉ {i, j0} -> at least 2 hits!
          have hsub : ((Finset.univ.erase i).erase j0) ⊆ Finset.univ.filter fun k : Fin 4 => v ∈ T k := by
            intro k hk
            have hkj0 : k ≠ j0 := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hv_not_PAk : v ∉ PA i k := fun h =>
              Finset.disjoint_left.mp (hPA_disj i j0 k hkj0.symm) hvPA h
            have hvTA : v ∈ TA k := Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ _⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvAi, hvd⟩, hv_not_PAk⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_left _ hvTA)⟩
          have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => v ∈ T k).card := by
            have hc : ((Finset.univ.erase i).erase j0).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0i, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            exact hc ▸ Finset.card_le_card hsub
          omega
      · obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvU
        have hge : B.card - 1 ≤ ∑ B' ∈ L3.filter (fun b => v ∈ b), (B'.card - 1) :=
          Finset.single_le_sum (f := fun B' : Finset (Fin 13) => B'.card - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
        have hB3 := (Finset.mem_filter.mp hBL3).2
        omega
    · have hvC : v ∈ Cone := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
      have h3 : 3 ≤ (Finset.univ.filter fun k : Fin 4 => v ∈ T k).card := by
        have hsub : (Finset.univ.erase (3 : Fin 4)) ⊆ Finset.univ.filter fun k : Fin 4 => v ∈ T k := by
          intro k hk
          have hk3 : k.1 < 3 := by have := (Finset.mem_erase.mp hk).1; have := k.isLt; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ (by rw [if_pos hk3]; exact hvC)⟩
        have hc : (Finset.univ.erase (3 : Fin 4)).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact hc ▸ Finset.card_le_card hsub
      omega
  · -- Top set ⊆ Cone ∪ (⋃_i dropA i) ∪ (⋃_i dropB i) (card ≤ nc + need ≤ 2)!
    let TopBound := Cone ∪ (Finset.univ : Finset (Fin 4)).biUnion dropA ∪ (Finset.univ : Finset (Fin 4)).biUnion dropB
    have hsub : (Finset.univ.filter fun v : Fin 13 =>
        (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun k : Fin 4 => v ∈ T k).card = 13 - 4) ⊆ TopBound := by
      intro v hv
      have hEq := (Finset.mem_filter.mp hv).2
      by_cases hvU : v ∈ U
      · have hdeg := deg_L2_add_sum_L3 L hsize hlin hcov v
        change (L2.filter fun e => v ∈ e).card + ∑ B ∈ L3.filter (fun b => v ∈ b), (B.card - 1) = 12 at hdeg
        by_cases h10 : (L2.filter fun e => v ∈ e).card = 10
        · have hvD10 : v ∈ D10 := Finset.mem_filter.mpr ⟨hvU, h10⟩
          rw [← hA_uni] at hvD10
          obtain ⟨i, _, hvAi⟩ := Finset.mem_biUnion.mp hvD10
          by_cases hvd : v ∈ dropA i
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvd⟩))
          · exfalso
            have hvApi : v ∈ Ap i := Finset.mem_sdiff.mpr ⟨hvAi, hvd⟩
            rw [← hPA_uni i] at hvApi
            obtain ⟨j0, _, hvPA⟩ := Finset.mem_biUnion.mp hvApi
            have hj0i : j0 ≠ i := fun h => by subst h; rw [hPA_diag j0] at hvPA; exact Finset.notMem_empty _ hvPA
            have hsub2 : ((Finset.univ.erase i).erase j0) ⊆ Finset.univ.filter fun k : Fin 4 => v ∈ T k := by
              intro k hk
              have hkj0 : k ≠ j0 := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              have hv_not_PAk : v ∉ PA i k := fun h =>
                Finset.disjoint_left.mp (hPA_disj i j0 k hkj0.symm) hvPA h
              have hvTA : v ∈ TA k := Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ _⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvAi, hvd⟩, hv_not_PAk⟩⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_left _ hvTA)⟩
            have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => v ∈ T k).card := by
              have hc : ((Finset.univ.erase i).erase j0).card = 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0i, Finset.mem_univ _⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              exact hc ▸ Finset.card_le_card hsub2
            omega
        · by_cases h9 : (L2.filter fun e => v ∈ e).card = 9
          · have hvD9 : v ∈ D9 := Finset.mem_filter.mpr ⟨hvU, h9⟩
            rw [← hB_uni] at hvD9
            obtain ⟨i, _, hvBi⟩ := Finset.mem_biUnion.mp hvD9
            by_cases hvd : v ∈ dropB i
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvd⟩)
            · exfalso
              have hvBpi : v ∈ Bp i := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvBi, hvd⟩)
              rw [← hPB_uni i] at hvBpi
              obtain ⟨k, _, hvPB⟩ := Finset.mem_biUnion.mp hvBpi
              have h1 : 1 ≤ (Finset.univ.filter fun j : Fin 4 => v ∈ T j).card :=
                Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvPB⟩))⟩⟩
              omega
          · exfalso
            obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvU
            have hge : B.card - 1 ≤ ∑ B' ∈ L3.filter (fun b => v ∈ b), (B'.card - 1) :=
              Finset.single_le_sum (f := fun B' : Finset (Fin 13) => B'.card - 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
            have hB3 := (Finset.mem_filter.mp hBL3).2
            omega
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩))
    have hTB_card_le : TopBound.card ≤ 2 := by
      have h1 := Finset.card_union_le (Cone ∪ (Finset.univ : Finset (Fin 4)).biUnion dropA)
        ((Finset.univ : Finset (Fin 4)).biUnion dropB)
      have h2 := Finset.card_union_le Cone ((Finset.univ : Finset (Fin 4)).biUnion dropA)
      have h3 : ((Finset.univ : Finset (Fin 4)).biUnion dropA).card ≤ ∑ i : Fin 4, da i := by
        calc ((Finset.univ : Finset (Fin 4)).biUnion dropA).card
            ≤ ∑ i : Fin 4, (dropA i).card := Finset.card_biUnion_le
          _ = ∑ i : Fin 4, da i := Finset.sum_congr rfl fun i _ => hdropA_card i
      have h4 : ((Finset.univ : Finset (Fin 4)).biUnion dropB).card ≤ ∑ i : Fin 4, db i := by
        calc ((Finset.univ : Finset (Fin 4)).biUnion dropB).card
            ≤ ∑ i : Fin 4, (dropB i).card := Finset.card_biUnion_le
          _ = ∑ i : Fin 4, db i := Finset.sum_congr rfl fun i _ => hdropB_card i
      rw [Fin.sum_univ_four] at h3 h4
      have hcb : ((Finset.univ : Finset (Fin 4)).biUnion dropB).card ≤ db 0 + db 1 + db 2 + db 3 := h4
      have hca : (Cone ∪ (Finset.univ : Finset (Fin 4)).biUnion dropA).card ≤ nc + (da 0 + da 1 + da 2 + da 3) := by
        exact h2.trans (Nat.add_le_add (le_of_eq hCone_card) h3)
      have hnc1 : nc ≤ 1 := k4_nc_le1 U.card nc hU12 (Nat.sub_add_cancel hUle13)
      have hds : (da 0 + da 1 + da 2 + da 3) + (db 0 + db 1 + db 2 + db 3) = need :=
        (k4_add8 (da 0) (da 1) (da 2) (da 3) (db 0) (db 1) (db 2) (db 3)).trans hdrop_sum
      exact k4_topbound_le2 TopBound.card (Cone ∪ (Finset.univ : Finset (Fin 4)).biUnion dropA).card
        nc (da 0 + da 1 + da 2 + da 3)
        (db 0 + db 1 + db 2 + db 3) need (h1.trans (Nat.add_le_add_left hcb _)) hca hds hneed_le_slack hnc1
    exact (Finset.card_le_card hsub).trans hTB_card_le

end E19H3Proof

end

/- ## Section 3f: Computable Canonical Explicit-Matching Certificates (Non-Classical Section for Fast Kernel `decide`) -/

section

namespace E19H3Canon

private def edgeHitsPair (u v : Fin 13) (p : Fin 13 × Fin 13) : Bool :=
  (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private def inBlockList (blks : List (Finset (Fin 13))) (u v : Fin 13) : Bool :=
  blks.any fun B => decide (u ∈ B) && decide (v ∈ B)

private def inMatchingList (Ms : List (List (Fin 13 × Fin 13))) (u v : Fin 13) : Bool :=
  Ms.any fun M => M.any fun p => edgeHitsPair u v p

private def checkCanon {k : ℕ} (blks : Fin 5 → Finset (Fin 13)) (cols : Fin 5 → Fin k)
    (Ms : Fin k → List (Fin 13 × Fin 13)) : Bool :=
  let blkList := (List.finRange 5).map blks
  let mList := (List.finRange k).map Ms
  -- 1. Coloring of blks is proper (distinct intersecting blocks get distinct colors)
  ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
    (i == j) || (cols i != cols j) || decide (Disjoint (blks i) (blks j))) &&
  -- 2. Every matching edge is an uncovered pair avoiding same-color blocks
  ((List.finRange k).all fun c => (Ms c).all fun p =>
    (p.1 != p.2) &&
    !(inBlockList blkList p.1 p.2) &&
    ((List.finRange 5).all fun j => (cols j != c) || (decide (p.1 ∉ blks j) && decide (p.2 ∉ blks j)))) &&
  -- 3. Each Ms c is a vertex-disjoint matching (no repeated endpoints across distinct list positions)
  ((List.finRange k).all fun c =>
    let vs := (Ms c).flatMap fun p => [p.1, p.2]
    vs.Nodup) &&
  -- 4. Distinct matchings Ms c1, Ms c2 are edge-disjoint
  ((List.finRange k).all fun c1 => (List.finRange k).all fun c2 =>
    (c1 == c2) || (Ms c1).all fun p => !((Ms c2).any fun q => edgeHitsPair p.1 p.2 q)) &&
  -- 5. Remaining degree of EVERY vertex v : Fin 13 is ≤ 13 - k - 1 (ZERO top vertices!)
  ((List.finRange 13).all fun v =>
    let deg := ((List.finRange 13).filter fun u =>
      (u != v) && !(inBlockList blkList u v) && !(inMatchingList mList u v)).length
    deg <= 13 - k - 1)

private def c1_blks : Fin 5 → Finset (Fin 13)
  | 0 => {12, 0, 1, 2, 3}
  | 1 => {12, 4, 5}
  | 2 => {12, 6, 7}
  | 3 => {12, 8, 9}
  | 4 => {12, 10, 11}
private def c1_cols : Fin 5 → Fin 5 := id
private def c1_Ms : Fin 5 → List (Fin 13 × Fin 13)
  | 0 => [(4, 6), (5, 7), (8, 10), (9, 11)]
  | 1 => [(6, 8), (7, 9), (0, 10), (1, 11)]
  | 2 => [(2, 4), (3, 5), (8, 11), (9, 10)]
  | 3 => [(4, 7), (5, 6)]
  | 4 => []

private def c2_blks : Fin 5 → Finset (Fin 13)
  | 0 => {12, 0, 1, 2}
  | 1 => {12, 3, 4, 5}
  | 2 => {12, 6, 7}
  | 3 => {12, 8, 9}
  | 4 => {12, 10, 11}
private def c2_cols : Fin 5 → Fin 5 := id
private def c2_Ms : Fin 5 → List (Fin 13 × Fin 13)
  | 0 => [(6, 8), (7, 9), (3, 10), (4, 11)]
  | 1 => [(0, 6), (1, 7), (2, 8), (9, 10)]
  | 2 => [(5, 11), (0, 3), (1, 4), (2, 9), (8, 10)]
  | 3 => [(5, 6), (7, 11)]
  | 4 => []

private def c3_blks : Fin 5 → Finset (Fin 13)
  | 0 => {12, 0, 1, 2}
  | 1 => {12, 3, 4}
  | 2 => {12, 5, 6}
  | 3 => {12, 7, 8}
  | 4 => {12, 9, 10}
private def c3_cols : Fin 5 → Fin 5 := id
private def c3_Ms : Fin 5 → List (Fin 13 × Fin 13)
  | 0 => [(3, 11), (4, 5), (6, 7), (8, 9)]
  | 1 => [(10, 11), (0, 5), (1, 6), (2, 7)]
  | 2 => [(4, 11), (3, 8), (0, 9), (1, 10)]
  | 3 => [(2, 11), (3, 5), (4, 6), (1, 9), (0, 10)]
  | 4 => [(7, 11), (2, 8)]

private def c4_blks : Fin 5 → Finset (Fin 13)
  | 0 => {12, 0, 1}
  | 1 => {12, 2, 3}
  | 2 => {12, 4, 5}
  | 3 => {12, 6, 7}
  | 4 => {8, 9, 10}
private def c4_cols : Fin 5 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 0
private def c4_Ms : Fin 4 → List (Fin 13 × Fin 13)
  | 0 => [(2, 11), (3, 4), (5, 6)]
  | 1 => [(0, 11), (1, 7), (4, 8), (5, 9), (6, 10)]
  | 2 => [(1, 11), (0, 2), (3, 7), (6, 8)]
  | 3 => [(9, 11), (0, 10)]

private def c5_blks : Fin 5 → Finset (Fin 13)
  | 0 => {12, 0, 1, 2}
  | 1 => {12, 3, 4, 5}
  | 2 => {12, 6, 7}
  | 3 => {12, 8, 9}
  | 4 => {0, 3, 6, 8, 10}
private def c5_cols : Fin 5 → Fin 5 := id
private def c5_Ms : Fin 5 → List (Fin 13 × Fin 13)
  | 0 => [(7, 11), (4, 9), (5, 10)]
  | 1 => [(1, 11), (2, 7), (9, 10)]
  | 2 => [(2, 11), (1, 4), (5, 9)]
  | 3 => [(4, 11), (1, 7)]
  | 4 => [(9, 11)]

private def c6_blks : Fin 5 → Finset (Fin 13)
  | 0 => {12, 0, 1, 2, 10}
  | 1 => {12, 3, 4, 5}
  | 2 => {12, 6, 7}
  | 3 => {12, 8, 9}
  | 4 => {0, 3, 6, 8}
private def c6_cols : Fin 5 → Fin 5 := id
private def c6_Ms : Fin 5 → List (Fin 13 × Fin 13)
  | 0 => [(7, 11), (4, 9), (5, 6)]
  | 1 => [(9, 11), (1, 7), (2, 8), (6, 10)]
  | 2 => [(4, 11), (5, 9)]
  | 3 => [(1, 11), (2, 7)]
  | 4 => [(10, 11)]

private def c7_blks : Fin 5 → Finset (Fin 13)
  | 0 => {12, 0, 1, 2}
  | 1 => {12, 3, 4, 5}
  | 2 => {12, 6, 7, 10}
  | 3 => {12, 8, 9}
  | 4 => {0, 3, 6, 8}
private def c7_cols : Fin 5 → Fin 5 := id
private def c7_Ms : Fin 5 → List (Fin 13 × Fin 13)
  | 0 => [(9, 11), (4, 7), (5, 10)]
  | 1 => [(1, 11), (2, 9), (7, 8), (0, 10)]
  | 2 => [(2, 11), (1, 4), (5, 9)]
  | 3 => [(4, 11)]
  | 4 => [(10, 11)]

lemma c1_ok : checkCanon c1_blks c1_cols c1_Ms = true := by decide
lemma c2_ok : checkCanon c2_blks c2_cols c2_Ms = true := by decide
lemma c3_ok : checkCanon c3_blks c3_cols c3_Ms = true := by decide
lemma c4_ok : checkCanon c4_blks c4_cols c4_Ms = true := by decide
lemma c5_ok : checkCanon c5_blks c5_cols c5_Ms = true := by decide
lemma c6_ok : checkCanon c6_blks c6_cols c6_Ms = true := by decide
lemma c7_ok : checkCanon c7_blks c7_cols c7_Ms = true := by decide

end E19H3Canon

end

section

open Finset
open scoped Classical

namespace E19H3Proof

/-- Transport `13`-colorability along a vertex permutation `e : Fin 13 ≃ Fin 13`. -/
lemma color_of_equiv_image (L : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13)
    (hcol : ∃ c : ↑(L.image fun B => B.map e.toEmbedding) → Fin 13,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := hcol
  let c' : L → Fin 13 := fun A => c ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩
  refine ⟨c', fun A B hne ⟨v, hv⟩ => ?_⟩
  obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
  have hne' : (⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩ :
      ↑(L.image fun B => B.map e.toEmbedding)) ≠
      ⟨B.1.map e.toEmbedding, Finset.mem_image_of_mem _ B.2⟩ := by
    intro h
    have h1 := Subtype.mk.inj h
    apply hne; apply Subtype.ext
    ext x
    have h2 : e x ∈ A.1.map e.toEmbedding ↔ e x ∈ B.1.map e.toEmbedding := by rw [h1]
    simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using h2
  have hmeet' : (A.1.map e.toEmbedding ∩ B.1.map e.toEmbedding).Nonempty :=
    ⟨e v, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨v, hvA, rfl⟩, Finset.mem_map.mpr ⟨v, hvB, rfl⟩⟩⟩
  exact hc _ _ hne' hmeet'

private lemma nodup_flatMap_disj : ∀ (l : List (Fin 13 × Fin 13)), (l.flatMap fun r => [r.1, r.2]).Nodup →
    ∀ r₁ ∈ l, ∀ r₂ ∈ l, r₁ ≠ r₂ → Disjoint ({r₁.1, r₁.2} : Finset (Fin 13)) {r₂.1, r₂.2} := by
  intro l; induction l with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    intro hnd' r₁ hr₁ r₂ hr₂ hne'
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.mem_flatMap, not_or, not_exists, not_and] at hnd'
    obtain ⟨⟨h12, h1tl⟩, h2tl, htl_nd⟩ := hnd'
    rcases List.mem_cons.mp hr₁ with rfl | h1t <;> rcases List.mem_cons.mp hr₂ with rfl | h2t
    · exact (hne' rfl).elim
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl
      · rcases hz2 with h | h
        · exact (h1tl r₂ h2t).1 h
        · exact (h1tl r₂ h2t).2.1 h
      · rcases hz2 with h | h
        · exact (h2tl r₂ h2t).1 h
        · exact (h2tl r₂ h2t).2.1 h
    · rw [Finset.disjoint_right]; intro z hz2 hz1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz2 with rfl | rfl
      · rcases hz1 with h | h
        · exact (h1tl r₁ h1t).1 h
        · exact (h1tl r₁ h1t).2.1 h
      · rcases hz1 with h | h
        · exact (h2tl r₁ h1t).1 h
        · exact (h2tl r₁ h1t).2.1 h
    · exact ih htl_nd r₁ h1t r₂ h2t hne'

private lemma checkCanon_Mpair_aux {k : ℕ} (Ms : Fin k → List (Fin 13 × Fin 13))
    (M : Fin k → Finset (Finset (Fin 13)))
    (hM_eq : ∀ c, M c = ((Ms c).map fun p => ({p.1, p.2} : Finset (Fin 13))).toFinset)
    (h2_ne : ∀ c : Fin k, ∀ p ∈ Ms c, p.1 ≠ p.2)
    (h4_disj : ∀ c1 c2 : Fin k, c1 ≠ c2 → ∀ p ∈ Ms c1, ∀ q ∈ Ms c2, E19H3Canon.edgeHitsPair p.1 p.2 q = false) :
    ∀ c1 c2 : Fin k, c1 ≠ c2 → Disjoint (M c1) (M c2) := by
  intro c1 c2 hne
  rw [Finset.disjoint_left]; intro e he1 he2
  rw [hM_eq c1] at he1; rw [hM_eq c2] at he2
  simp only [List.mem_toFinset, List.mem_map] at he1 he2
  obtain ⟨p, hp1, rfl⟩ := he1
  obtain ⟨q, hq2, hpq⟩ := he2
  have hfalse := h4_disj c1 c2 hne p hp1 q hq2
  have hmem1 : q.1 ∈ ({p.1, p.2} : Finset (Fin 13)) := hpq ▸ Finset.mem_insert_self q.1 {q.2}
  have hmem2 : q.2 ∈ ({p.1, p.2} : Finset (Fin 13)) := hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.2)
  have hqne : q.1 ≠ q.2 := h2_ne c2 q hq2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  unfold E19H3Canon.edgeHitsPair at hfalse
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hfalse
  rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
  · exact hqne (h1.trans h2.symm)
  · rcases hfalse.1 with h | h <;> exact h (by assumption)
  · rcases hfalse.2 with h | h <;> exact h (by assumption)
  · exact hqne (h1.trans h2.symm)

private lemma checkCanon_deg_le_aux {k : ℕ} (L2' : Finset (Finset (Fin 13)))
    (blks : Fin 5 → Finset (Fin 13)) (Ms : Fin k → List (Fin 13 × Fin 13))
    (M : Fin k → Finset (Finset (Fin 13)))
    (hM_eq : ∀ c, M c = ((Ms c).map fun p => ({p.1, p.2} : Finset (Fin 13))).toFinset)
    (h2L2 : ∀ e ∈ L2', e.card = 2)
    (hpair_L2 : ∀ u v : Fin 13, u ≠ v →
      (({u, v} : Finset (Fin 13)) ∈ L2' ↔ ∀ j : Fin 5, ¬ (u ∈ blks j ∧ v ∈ blks j)))
    (h5_deg : ∀ v : Fin 13,
      ((List.finRange 13).filter fun u =>
        (u != v) && !(E19H3Canon.inBlockList ((List.finRange 5).map blks) u v) &&
        !(E19H3Canon.inMatchingList ((List.finRange k).map Ms) u v)).length ≤ 13 - k - 1) :
    ∀ v : Fin 13, ((L2' \ Finset.univ.biUnion M).filter fun e => v ∈ e).card ≤ 13 - k - 1 := by
  intro v
  let Erem := L2' \ Finset.univ.biUnion M
  let Slist := (List.finRange 13).filter fun u =>
    (u != v) && !(E19H3Canon.inBlockList ((List.finRange 5).map blks) u v) &&
    !(E19H3Canon.inMatchingList ((List.finRange k).map Ms) u v)
  have hS_len : Slist.length ≤ 13 - k - 1 := h5_deg v
  have hsub_img : Erem.filter (fun e => v ∈ e) ⊆ Slist.toFinset.image (fun u => ({v, u} : Finset (Fin 13))) := by
    intro e he
    obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨heL2, heNotM⟩ := Finset.mem_sdiff.mp heE
    have he2 : e.card = 2 := h2L2 e heL2
    have her1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, he2]
    obtain ⟨u, hueq⟩ := Finset.card_eq_one.mp her1
    have humem : u ∈ e.erase v := hueq ▸ Finset.mem_singleton_self u
    have huv : u ≠ v := (Finset.mem_erase.mp humem).1
    have he_eq : e = {v, u} := by rw [← Finset.insert_erase hve, hueq]
    refine Finset.mem_image.mpr ⟨u, ?_, he_eq.symm⟩
    simp only [Slist, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    refine ⟨⟨huv, ?_⟩, ?_⟩
    · unfold E19H3Canon.inBlockList
      simp only [List.any_eq_false, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro j huB hvB
      exact (hpair_L2 u v huv).mp (by rwa [Finset.pair_comm, ← he_eq]) j ⟨huB, hvB⟩
    · rw [Bool.eq_false_iff]; intro htr
      unfold E19H3Canon.inMatchingList at htr
      obtain ⟨m, hm_map, hm_any⟩ := List.any_eq_true.mp htr
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm_map
      obtain ⟨p, hpM, hp_hit⟩ := List.any_eq_true.mp hm_any
      unfold E19H3Canon.edgeHitsPair at hp_hit
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp_hit
      have hpe : ({p.1, p.2} : Finset (Fin 13)) = e := by
        rw [he_eq]; rcases hp_hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.pair_comm _ _
        · rfl
      exact heNotM (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
        by rw [hM_eq c]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨p, hpM, hpe⟩⟩)
  calc (Erem.filter fun e => v ∈ e).card
      ≤ (Slist.toFinset.image (fun u => ({v, u} : Finset (Fin 13)))).card := Finset.card_le_card hsub_img
    _ ≤ Slist.toFinset.card := Finset.card_image_le
    _ ≤ Slist.length := List.toFinset_card_le Slist
    _ ≤ 13 - k - 1 := hS_len

private lemma checkCanon_unpack {k : ℕ}
    (blks : Fin 5 → Finset (Fin 13)) (cols : Fin 5 → Fin k)
    (Ms : Fin k → List (Fin 13 × Fin 13))
    (hchk : E19H3Canon.checkCanon blks cols Ms = true) :
    (∀ i j : Fin 5, i = j ∨ cols i ≠ cols j ∨ Disjoint (blks i) (blks j)) ∧
    (∀ c : Fin k, ∀ p ∈ Ms c,
      p.1 ≠ p.2 ∧
      E19H3Canon.inBlockList ((List.finRange 5).map blks) p.1 p.2 = false ∧
      ∀ j : Fin 5, cols j ≠ c ∨ (p.1 ∉ blks j ∧ p.2 ∉ blks j)) ∧
    (∀ c : Fin k, ((Ms c).flatMap fun p => [p.1, p.2]).Nodup) ∧
    (∀ c1 c2 : Fin k, c1 ≠ c2 → ∀ p ∈ Ms c1, ∀ q ∈ Ms c2, E19H3Canon.edgeHitsPair p.1 p.2 q = false) ∧
    (∀ v : Fin 13, ((List.finRange 13).filter fun u =>
      (u != v) && !(E19H3Canon.inBlockList ((List.finRange 5).map blks) u v) &&
      !(E19H3Canon.inMatchingList ((List.finRange k).map Ms) u v)).length ≤ 13 - k - 1) := by
  unfold E19H3Canon.checkCanon at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨h1234, h5⟩
  rcases Bool.and_eq_true_iff.mp h1234 with ⟨h123, h4⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, h3⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hij := List.all_eq_true.mp (List.all_eq_true.mp h1 i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hij
    rcases hij with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro c p hp
    have hcp := List.all_eq_true.mp (List.all_eq_true.mp h2 c (List.mem_finRange c)) p hp
    rcases Bool.and_eq_true_iff.mp hcp with ⟨hpa, hpb⟩
    rcases Bool.and_eq_true_iff.mp hpa with ⟨hne, hnb⟩
    refine ⟨bne_iff_ne.mp hne, Bool.eq_false_of_not_eq_true (fun ht => by rw [ht] at hnb; cases hnb), fun j => ?_⟩
    have hj := List.all_eq_true.mp hpb j (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hj
    exact hj
  · intro c
    exact of_decide_eq_true (List.all_eq_true.mp h3 c (List.mem_finRange c))
  · intro c1 c2 hne p hp q hq
    have hc := List.all_eq_true.mp (List.all_eq_true.mp h4 c1 (List.mem_finRange c1)) c2 (List.mem_finRange c2)
    rcases Bool.or_eq_true_iff.mp hc with heq | hall
    · exact (hne (beq_iff_eq.mp heq)).elim
    · have hp' : ((Ms c2).any fun q => E19H3Canon.edgeHitsPair p.1 p.2 q) = false := by
        have htmp := List.all_eq_true.mp hall p hp
        cases hq : ((Ms c2).any fun q => E19H3Canon.edgeHitsPair p.1 p.2 q) <;> simp_all
      rw [Bool.eq_false_iff]; intro ht
      have := List.any_eq_true.mpr ⟨q, hq, ht⟩
      rw [hp'] at this; cases this
  · intro v
    exact of_decide_eq_true (List.all_eq_true.mp h5 v (List.mem_finRange v))

private lemma fournier_of_deg_lt (Erem : Finset (Finset (Fin 13))) (C : ℕ)
    (h2rem : ∀ e ∈ Erem, e.card = 2)
    (hC : 1 ≤ C)
    (hdeg_le : ∀ v : Fin 13, (Erem.filter fun e => v ∈ e).card ≤ C - 1) :
    ∃ cR : ↑Erem → Fin C, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cR A ≠ cR B := by
  refine E19FournierProofLocal.fournier_edge_coloring Erem C h2rem (fun v => by have := hdeg_le v; omega) ?_
  intro B hBsub ⟨x, hxB⟩
  exfalso
  have hxC := (Finset.mem_filter.mp (hBsub hxB)).2
  have := hdeg_le x; omega

private lemma color_of_canon_core (L' : Finset (Finset (Fin 13)))
    (hsize' : ∀ a ∈ L', 2 ≤ a.card)
    (hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1)
    (hcov' : ∀ i j : Fin 13, i ≠ j → ∃ B ∈ L', i ∈ B ∧ j ∈ B)
    {k : ℕ} (hk : k ≤ 12)
    (blks : Fin 5 → Finset (Fin 13)) (cols : Fin 5 → Fin k)
    (Ms : Fin k → List (Fin 13 × Fin 13))
    (M : Fin k → Finset (Finset (Fin 13)))
    (hM_eq : ∀ c, M c = ((Ms c).map fun p => ({p.1, p.2} : Finset (Fin 13))).toFinset)
    (h1_col : ∀ i j : Fin 5, i = j ∨ cols i ≠ cols j ∨ Disjoint (blks i) (blks j))
    (h2_edg : ∀ c : Fin k, ∀ p ∈ Ms c,
      p.1 ≠ p.2 ∧
      E19H3Canon.inBlockList ((List.finRange 5).map blks) p.1 p.2 = false ∧
      ∀ j : Fin 5, cols j ≠ c ∨ (p.1 ∉ blks j ∧ p.2 ∉ blks j))
    (h3_nodup : ∀ c : Fin k, ((Ms c).flatMap fun p => [p.1, p.2]).Nodup)
    (h4_disj : ∀ c1 c2 : Fin k, c1 ≠ c2 → ∀ p ∈ Ms c1, ∀ q ∈ Ms c2, E19H3Canon.edgeHitsPair p.1 p.2 q = false)
    (h5_deg : ∀ v : Fin 13, ((List.finRange 13).filter fun u =>
      (u != v) && !(E19H3Canon.inBlockList ((List.finRange 5).map blks) u v) &&
      !(E19H3Canon.inMatchingList ((List.finRange k).map Ms) u v)).length ≤ 13 - k - 1)
    (hL3'eq : L'.filter (fun b => 3 ≤ b.card) = Finset.univ.image blks) :
    ∃ c : L' → Fin 13, ∀ A B : L', A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3' : Finset (Finset (Fin 13)) := L'.filter fun b => 3 ≤ b.card
  have hidx_ex : ∀ A : ↑L3', ∃ j : Fin 5, blks j = A.1 := by
    intro A; have hA : A.1 ∈ Finset.univ.image blks := hL3'eq ▸ A.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hA; exact ⟨j, hj⟩
  let colL : ↑L3' → Fin k := fun A => cols (hidx_ex A).choose
  have hcolL : ∀ A B : ↑L3', A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B := by
    intro A B hne hmeet hceq
    let i := (hidx_ex A).choose
    let j := (hidx_ex B).choose
    have hi : blks i = A.1 := (hidx_ex A).choose_spec
    have hj : blks j = B.1 := (hidx_ex B).choose_spec
    have hij : i ≠ j := fun h => hne (Subtype.ext (hi.symm.trans (h ▸ hj)))
    rcases h1_col i j with heq | hne_c | hdisj
    · exact hij heq
    · exact hne_c hceq
    · rw [hi, hj] at hdisj; exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  let L2' := L'.filter fun e => e.card = 2
  have hpair_L2 : ∀ u v : Fin 13, u ≠ v →
      (({u, v} : Finset (Fin 13)) ∈ L2' ↔ ∀ j : Fin 5, ¬ (u ∈ blks j ∧ v ∈ blks j)) := by
    intro u v huv
    constructor
    · intro hmem j ⟨hu, hv⟩
      have hBL3' : blks j ∈ L'.filter fun b => 3 ≤ b.card := by
        rw [hL3'eq]; exact Finset.mem_image_of_mem blks (Finset.mem_univ j)
      have hBL' : blks j ∈ L' := (Finset.mem_filter.mp hBL3').1
      have hB3 : 3 ≤ (blks j).card := (Finset.mem_filter.mp hBL3').2
      have hL2L' : ({u, v} : Finset (Fin 13)) ∈ L' := (Finset.mem_filter.mp hmem).1
      have hne : ({u, v} : Finset (Fin 13)) ≠ blks j := fun h => by
        have := congrArg Finset.card h; rw [Finset.card_pair huv] at this; omega
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ ({u, v} : Finset (Fin 13)) ∩ blks j := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
      have h2 : 2 ≤ (({u, v} : Finset (Fin 13)) ∩ blks j).card :=
        (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub
      have := hlin' {u, v} hL2L' (blks j) hBL' hne; omega
    · intro hnot
      obtain ⟨B, hBL', huB, hvB⟩ := hcov' u v huv
      have hlt3 : B.card < 3 := by
        by_contra hge3
        have hBL3' : B ∈ L'.filter fun b => 3 ≤ b.card := Finset.mem_filter.mpr ⟨hBL', by omega⟩
        rw [hL3'eq] at hBL3'
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hBL3'
        exact hnot j ⟨huB, hvB⟩
      have hB2 : B.card = 2 := by have := hsize' B hBL'; omega
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ B := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hBeq : ({u, v} : Finset (Fin 13)) = B :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hB2])
      rw [hBeq]; exact Finset.mem_filter.mpr ⟨hBL', hB2⟩
  have hnot_blk : ∀ u v : Fin 13, E19H3Canon.inBlockList ((List.finRange 5).map blks) u v = false →
      ∀ j : Fin 5, ¬ (u ∈ blks j ∧ v ∈ blks j) := by
    intro u v hf j ⟨hu, hv⟩
    unfold E19H3Canon.inBlockList at hf
    have hfal := List.any_eq_false.mp hf (blks j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfal
    exact hfal ⟨hu, hv⟩
  have hML2 : ∀ c : Fin k, M c ⊆ L2' := by
    intro c e he
    rw [hM_eq c] at he; simp only [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hpM, rfl⟩ := he
    obtain ⟨hne, hnb, _⟩ := h2_edg c p hpM
    exact (hpair_L2 p.1 p.2 hne).mpr (hnot_blk p.1 p.2 hnb)
  have hMavoid : ∀ c : Fin k, ∀ e ∈ M c, ∀ A : ↑L3', colL A = c → Disjoint e A.1 := by
    intro c e he A hcolA
    rw [hM_eq c] at he; simp only [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hpM, rfl⟩ := he
    let j := (hidx_ex A).choose
    have hj : blks j = A.1 := (hidx_ex A).choose_spec
    have hcj : cols j = c := hcolA
    rcases (h2_edg c p hpM).2.2 j with hne | ⟨h1, h2'⟩
    · exact (hne hcj).elim
    · rw [← hj, Finset.disjoint_left]; intro z hz hzB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> contradiction
  have hMdisj : ∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c e₁ he₁ e₂ he₂ hne
    rw [hM_eq c] at he₁ he₂; simp only [List.mem_toFinset, List.mem_map] at he₁ he₂
    obtain ⟨p, hpM, rfl⟩ := he₁
    obtain ⟨q, hqM, rfl⟩ := he₂
    exact nodup_flatMap_disj (Ms c) (h3_nodup c) p hpM q hqM (fun h => hne (by rw [h]))
  have hMpair : ∀ c1 c2 : Fin k, c1 ≠ c2 → Disjoint (M c1) (M c2) :=
    checkCanon_Mpair_aux Ms M hM_eq (fun c p hp => (h2_edg c p hp).1) h4_disj
  let Erem := L2' \ Finset.univ.biUnion M
  have h2rem : ∀ e ∈ Erem, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.sdiff_subset he)).2
  have hdeg_le : ∀ v : Fin 13, (Erem.filter fun e => v ∈ e).card ≤ 13 - k - 1 :=
    checkCanon_deg_le_aux L2' blks Ms M hM_eq (fun e he => (Finset.mem_filter.mp he).2) hpair_L2 h5_deg
  have hrem_col : ∃ cR : ↑Erem → Fin (13 - k), ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cR A ≠ cR B :=
    fournier_of_deg_lt Erem (13 - k) h2rem (by omega) hdeg_le
  exact combine_matchings_fournier L' hsize' (by omega) colL hcolL M hML2 hMavoid hMdisj hMpair hrem_col

/-- Soundness of `E19H3Canon.checkCanon`: ANY linear space `L` on `Fin 13` whose `L_3` is isomorphic
(via `e : Fin 13 ≃ Fin 13`) to `blks : Fin 5 → Finset (Fin 13)` with `checkCanon blks cols Ms = true`
is `13`-colorable! -/
theorem color_of_checkCanon (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {k : ℕ} (hk : k ≤ 12)
    (blks : Fin 5 → Finset (Fin 13)) (cols : Fin 5 → Fin k)
    (Ms : Fin k → List (Fin 13 × Fin 13))
    (hchk : E19H3Canon.checkCanon blks cols Ms = true)
    (e : Fin 13 ≃ Fin 13)
    (hL3_iso : (L.filter fun b => 3 ≤ b.card).image (fun B => B.map e.toEmbedding) =
      Finset.univ.image blks) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine color_of_equiv_image L e ?_
  let L' : Finset (Finset (Fin 13)) := L.image fun B => B.map e.toEmbedding
  have hsize' : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha; obtain ⟨B, hBL, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.card_map]; exact hsize B hBL
  have hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hBL, rfl⟩ := Finset.mem_image.mp hb
    have hAB : A ≠ B := fun h => hne (by rw [h])
    have hinter : A.map e.toEmbedding ∩ B.map e.toEmbedding = (A ∩ B).map e.toEmbedding := by
      ext x; simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨y, hyA, rfl⟩, ⟨z, hzB, heq⟩⟩
        exact ⟨y, ⟨hyA, (e.injective heq) ▸ hzB⟩, rfl⟩
      · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩; exact ⟨⟨y, hyA, rfl⟩, ⟨y, hyB, rfl⟩⟩
    rw [hinter, Finset.card_map]; exact hlin A hAL B hBL hAB
  have hcov' : ∀ i j : Fin 13, i ≠ j → ∃ B ∈ L', i ∈ B ∧ j ∈ B := by
    intro i j hij
    obtain ⟨B, hBL, hi, hj⟩ := hcov (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
    exact ⟨B.map e.toEmbedding, Finset.mem_image_of_mem _ hBL,
      Finset.mem_map.mpr ⟨e.symm i, hi, Equiv.apply_symm_apply e i⟩,
      Finset.mem_map.mpr ⟨e.symm j, hj, Equiv.apply_symm_apply e j⟩⟩
  have hL3'eq : L'.filter (fun b => 3 ≤ b.card) = Finset.univ.image blks := by
    rw [← hL3_iso]; ext X
    simp only [L', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨B, hBL, rfl⟩, h3⟩
      rw [Finset.card_map] at h3; exact ⟨B, ⟨hBL, h3⟩, rfl⟩
    · rintro ⟨B, ⟨hBL, h3⟩, rfl⟩
      exact ⟨⟨B, hBL, rfl⟩, by rw [Finset.card_map]; exact h3⟩
  obtain ⟨h1_col, h2_edg, h3_nodup, h4_disj, h5_deg⟩ := checkCanon_unpack blks cols Ms hchk
  exact color_of_canon_core L' hsize' hlin' hcov' hk blks cols Ms
    (fun c => ((Ms c).map fun p => ({p.1, p.2} : Finset (Fin 13))).toFinset) (fun _ => rfl)
    h1_col h2_edg h3_nodup h4_disj h5_deg hL3'eq

/-- Construct a vertex equivalence `e : Fin 13 ≃ Fin 13` mapping pairwise-disjoint partition `P`
onto pairwise-disjoint partition `Q` of equal part sizes! -/
lemma exists_equiv_of_partitions {r : ℕ} (P Q : Fin r → Finset (Fin 13))
    (hPdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hPuni : (Finset.univ : Finset (Fin r)).biUnion P = Finset.univ)
    (hQdisj : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hQuni : (Finset.univ : Finset (Fin r)).biUnion Q = Finset.univ)
    (hcard : ∀ i, (P i).card = (Q i).card) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ i, (P i).map e.toEmbedding = Q i := by
  let partEquiv : ∀ i : Fin r, ↑(P i) ≃ ↑(Q i) := fun i =>
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard i])
  have hPex : ∀ x : Fin 13, ∃ i : Fin r, x ∈ P i := fun x => by
    have hx : x ∈ (Finset.univ : Finset (Fin r)).biUnion P := hPuni ▸ Finset.mem_univ x
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx; exact ⟨i, hi⟩
  have hQex : ∀ y : Fin 13, ∃ i : Fin r, y ∈ Q i := fun y => by
    have hy : y ∈ (Finset.univ : Finset (Fin r)).biUnion Q := hQuni ▸ Finset.mem_univ y
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy; exact ⟨i, hi⟩
  have hPuniq : ∀ x i j, x ∈ P i → x ∈ P j → i = j := fun x i j hi hj => by
    by_contra hne; exact Finset.disjoint_left.mp (hPdisj i j hne) hi hj
  have hQuniq : ∀ y i j, y ∈ Q i → y ∈ Q j → i = j := fun y i j hi hj => by
    by_contra hne; exact Finset.disjoint_left.mp (hQdisj i j hne) hi hj
  let toF : Fin 13 → Fin 13 := fun x => (partEquiv (hPex x).choose ⟨x, (hPex x).choose_spec⟩).1
  let invF : Fin 13 → Fin 13 := fun y => ((partEquiv (hQex y).choose).symm ⟨y, (hQex y).choose_spec⟩).1
  have hto_eq : ∀ i (x : Fin 13) (hx : x ∈ P i), toF x = (partEquiv i ⟨x, hx⟩).1 := by
    intro i x hx
    dsimp only [toF]
    have hidx : (hPex x).choose = i := hPuniq x _ _ (hPex x).choose_spec hx
    cases hidx; rfl
  have hinv_eq : ∀ i (y : Fin 13) (hy : y ∈ Q i), invF y = ((partEquiv i).symm ⟨y, hy⟩).1 := by
    intro i y hy
    dsimp only [invF]
    have hidx : (hQex y).choose = i := hQuniq y _ _ (hQex y).choose_spec hy
    cases hidx; rfl
  let e : Fin 13 ≃ Fin 13 := {
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      let i := (hPex x).choose; have hx : x ∈ P i := (hPex x).choose_spec
      have hy : toF x ∈ Q i := by rw [hto_eq i x hx]; exact (partEquiv i ⟨x, hx⟩).2
      rw [hinv_eq i (toF x) hy]
      have hsub : (⟨toF x, hy⟩ : ↑(Q i)) = partEquiv i ⟨x, hx⟩ := Subtype.ext (hto_eq i x hx)
      rw [hsub, Equiv.symm_apply_apply]
    right_inv := fun y => by
      let i := (hQex y).choose; have hy : y ∈ Q i := (hQex y).choose_spec
      have hx : invF y ∈ P i := by rw [hinv_eq i y hy]; exact ((partEquiv i).symm ⟨y, hy⟩).2
      rw [hto_eq i (invF y) hx]
      have hsub : (⟨invF y, hx⟩ : ↑(P i)) = (partEquiv i).symm ⟨y, hy⟩ := Subtype.ext (hinv_eq i y hy)
      rw [hsub, Equiv.apply_symm_apply]
  }
  refine ⟨e, fun i => ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change toF x ∈ Q i; rw [hto_eq i x hx]; exact (partEquiv i ⟨x, hx⟩).2
  · intro hy
    refine ⟨invF y, ?_, e.apply_symm_apply y⟩
    rw [hinv_eq i y hy]; exact ((partEquiv i).symm ⟨y, hy⟩).2

/- ## Section 3g: Graph-Theoretic Dichotomy & Rigid Sunflower / `K_5` Classification -/

/-- Helper: build a proper `3`-coloring of `L3` from three pairwise-disjoint cover classes `C0, C1, C2`. -/
lemma col3_of_three_classes (L3 C0 C1 C2 : Finset (Finset (Fin 13)))
    (hcov : ∀ X ∈ L3, X ∈ C0 ∨ X ∈ C1 ∨ X ∈ C2)
    (h0 : ∀ A ∈ C0, ∀ B ∈ C0, A ≠ B → A ∩ B = ∅)
    (h1 : ∀ A ∈ C1, ∀ B ∈ C1, A ≠ B → A ∩ B = ∅)
    (h2 : ∀ A ∈ C2, ∀ B ∈ C2, A ≠ B → A ∩ B = ∅) :
    ∃ col : ↑L3 → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  let col : ↑L3 → Fin 3 := fun X => if X.1 ∈ C0 then 0 else if X.1 ∈ C1 then 1 else 2
  refine ⟨col, fun A B hne hmeet hceq => ?_⟩
  have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  dsimp only [col] at hceq
  split_ifs at hceq with hA0 hB0 hB1 hA1 hB0' hB1'
  · exact Finset.nonempty_iff_ne_empty.mp hmeet (h0 A.1 hA0 B.1 hB0 hne1)
  · exact (by decide : (0 : Fin 3) ≠ 1) hceq
  · exact (by decide : (0 : Fin 3) ≠ 2) hceq
  · exact (by decide : (1 : Fin 3) ≠ 0) hceq
  · exact Finset.nonempty_iff_ne_empty.mp hmeet (h1 A.1 hA1 B.1 hB1' hne1)
  · exact (by decide : (1 : Fin 3) ≠ 2) hceq
  · exact (by decide : (2 : Fin 3) ≠ 0) hceq
  · exact (by decide : (2 : Fin 3) ≠ 1) hceq
  · have hA2 : A.1 ∈ C2 := by rcases hcov A.1 A.2 with h | h | h <;> first | contradiction | exact h
    have hB2 : B.1 ∈ C2 := by rcases hcov B.1 B.2 with h | h | h <;> first | contradiction | exact h
    exact Finset.nonempty_iff_ne_empty.mp hmeet (h2 A.1 hA2 B.1 hB2 hne1)

/-- Any `4 ≤ |L3| ≤ 5` hypergraph either is `3`-colorable OR contains a `K_4`! -/
lemma exists_k4_or_three_colorable (L3 : Finset (Finset (Fin 13)))
    (hm4 : 4 ≤ L3.card) (hm5 : L3.card ≤ 5) :
    (∃ col : ↑L3 → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) ∨
    (∃ F ⊆ L3, F.card = 4 ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) := by
  have hpair_disj : ∀ (X Y : Finset (Fin 13)), X ∩ Y = ∅ →
      ∀ A ∈ ({X, Y} : Finset (Finset (Fin 13))), ∀ B ∈ ({X, Y} : Finset (Finset (Fin 13))),
        A ≠ B → A ∩ B = ∅ := by
    intro X Y hXY A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · exact hXY
    · rw [Finset.inter_comm]; exact hXY
    · exact (hne rfl).elim
  have hsing_disj : ∀ (X : Finset (Fin 13)),
      ∀ A ∈ ({X} : Finset (Finset (Fin 13))), ∀ B ∈ ({X} : Finset (Finset (Fin 13))),
        A ≠ B → A ∩ B = ∅ := by
    intro X A hA B hB hne
    rw [Finset.mem_singleton] at hA hB; exact (hne (hA.trans hB.symm)).elim
  have htri_disj : ∀ (X Y Z : Finset (Fin 13)), X ∩ Y = ∅ → X ∩ Z = ∅ → Y ∩ Z = ∅ →
      ∀ A ∈ ({X, Y, Z} : Finset (Finset (Fin 13))), ∀ B ∈ ({X, Y, Z} : Finset (Finset (Fin 13))),
        A ≠ B → A ∩ B = ∅ := by
    intro X Y Z hXY hXZ hYZ A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hXY
    · exact hXZ
    · rw [Finset.inter_comm]; exact hXY
    · exact (hne rfl).elim
    · exact hYZ
    · rw [Finset.inter_comm]; exact hXZ
    · rw [Finset.inter_comm]; exact hYZ
    · exact (hne rfl).elim
  by_cases hk4 : ∃ F ⊆ L3, F.card = 4 ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty
  · exact Or.inr hk4
  · left
    by_cases h4 : L3.card = 4
    · have hnot_all : ¬ ∀ A ∈ L3, ∀ B ∈ L3, A ≠ B → (A ∩ B).Nonempty := fun h => hk4 ⟨L3, Subset.rfl, h4, h⟩
      push Not at hnot_all
      obtain ⟨A, hAL, B, hBL, hAB, hdisj⟩ := hnot_all
      have hrem_card : ((L3.erase A).erase B).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, hBL⟩),
            Finset.card_erase_of_mem hAL, h4]
      obtain ⟨C, D, _, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
      refine col3_of_three_classes L3 {A, B} {C} {D} ?_ (hpair_disj A B hdisj) (hsing_disj C) (hsing_disj D)
      intro Z hZ
      by_cases hZA : Z = A; · left; simp [hZA]
      by_cases hZB : Z = B; · left; simp [hZB]
      have hZrem : Z ∈ (L3.erase A).erase B := Finset.mem_erase.mpr ⟨hZB, Finset.mem_erase.mpr ⟨hZA, hZ⟩⟩
      rw [hrem_eq] at hZrem; simp only [Finset.mem_insert, Finset.mem_singleton] at hZrem
      rcases hZrem with rfl | rfl
      · right; left; simp
      · right; right; simp
    · have h5 : L3.card = 5 := by omega
      have hnot_all : ¬ ∀ A ∈ L3, ∀ B ∈ L3, A ≠ B → (A ∩ B).Nonempty := by
        intro hall
        obtain ⟨X0, hX0⟩ := Finset.card_pos.mp (by omega : 0 < L3.card)
        exact hk4 ⟨L3.erase X0, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hX0, h5],
          fun A hA B hB => hall A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)⟩
      push Not at hnot_all
      obtain ⟨A, hAL, B, hBL, hAB, hAB_empty⟩ := hnot_all
      let R := (L3.erase A).erase B
      have hR_card : R.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, hBL⟩), Finset.card_erase_of_mem hAL, h5]
      obtain ⟨C, D, E, hCD, hCE, hDE, hReq⟩ := Finset.card_eq_three.mp hR_card
      have hRsub : R ⊆ L3 := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hCL : C ∈ L3 := hRsub (hReq ▸ by simp)
      have hDL : D ∈ L3 := hRsub (hReq ▸ by simp)
      have hEL : E ∈ L3 := hRsub (hReq ▸ by simp)
      have hC_ne : C ≠ A ∧ C ≠ B := by
        have hm : C ∈ R := hReq ▸ by simp
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
      have hD_ne : D ≠ A ∧ D ≠ B := by
        have hm : D ∈ R := hReq ▸ by simp
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
      have hE_ne : E ≠ A ∧ E ≠ B := by
        have hm : E ∈ R := hReq ▸ by simp
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
      have hmem5 : ∀ Z ∈ L3, Z = A ∨ Z = B ∨ Z = C ∨ Z = D ∨ Z = E := fun Z hZ => by
        by_cases hZA : Z = A; · exact Or.inl hZA
        by_cases hZB : Z = B; · exact Or.inr (Or.inl hZB)
        have hm : Z ∈ R := Finset.mem_erase.mpr ⟨hZB, Finset.mem_erase.mpr ⟨hZA, hZ⟩⟩
        rw [hReq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact Or.inr (Or.inr hm)
      by_cases hR_disj : (C ∩ D) = ∅ ∨ (C ∩ E) = ∅ ∨ (D ∩ E) = ∅
      · rcases hR_disj with h1 | h2 | h3
        · refine col3_of_three_classes L3 {A, B} {C, D} {E} (fun Z hZ => ?_)
            (hpair_disj A B hAB_empty) (hpair_disj C D h1) (hsing_disj E)
          rcases hmem5 Z hZ with rfl | rfl | rfl | rfl | rfl <;> simp
        · refine col3_of_three_classes L3 {A, B} {C, E} {D} (fun Z hZ => ?_)
            (hpair_disj A B hAB_empty) (hpair_disj C E h2) (hsing_disj D)
          rcases hmem5 Z hZ with rfl | rfl | rfl | rfl | rfl <;> simp
        · refine col3_of_three_classes L3 {A, B} {D, E} {C} (fun Z hZ => ?_)
            (hpair_disj A B hAB_empty) (hpair_disj D E h3) (hsing_disj C)
          rcases hmem5 Z hZ with rfl | rfl | rfl | rfl | rfl <;> simp
      · push Not at hR_disj
        obtain ⟨hCDm, hCEm, hDEm⟩ := hR_disj
        have hA_av : (A ∩ C) = ∅ ∨ (A ∩ D) = ∅ ∨ (A ∩ E) = ∅ := by
          by_contra h; push Not at h; obtain ⟨hAC, hAD, hAE⟩ := h
          apply hk4 ⟨{A, C, D, E}, ?_, ?_, ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hC_ne.1.symm, hD_ne.1.symm, hE_ne.1.symm]),
                Finset.card_insert_of_notMem (by simp [hCD, hCE]), Finset.card_pair hDE]
          · intro X hX Y hY hXY
            simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
            rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
              try exact (hXY rfl).elim
            all_goals first | assumption | (rw [Finset.inter_comm]; assumption)
        have hB_av : (B ∩ C) = ∅ ∨ (B ∩ D) = ∅ ∨ (B ∩ E) = ∅ := by
          by_contra h; push Not at h; obtain ⟨hBC, hBD, hBE⟩ := h
          apply hk4 ⟨{B, C, D, E}, ?_, ?_, ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hC_ne.2.symm, hD_ne.2.symm, hE_ne.2.symm]),
                Finset.card_insert_of_notMem (by simp [hCD, hCE]), Finset.card_pair hDE]
          · intro X hX Y hY hXY
            simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
            rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
              try exact (hXY rfl).elim
            all_goals first | assumption | (rw [Finset.inter_comm]; assumption)
        rcases hA_av with hAC | hAD | hAE <;> rcases hB_av with hBC | hBD | hBE
        · refine col3_of_three_classes L3 {A, B, C} {D} {E} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (htri_disj A B C hAB_empty hAC hBC) (hsing_disj D) (hsing_disj E)
        · refine col3_of_three_classes L3 {A, C} {B, D} {E} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (hpair_disj A C hAC) (hpair_disj B D hBD) (hsing_disj E)
        · refine col3_of_three_classes L3 {A, C} {B, E} {D} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (hpair_disj A C hAC) (hpair_disj B E hBE) (hsing_disj D)
        · refine col3_of_three_classes L3 {A, D} {B, C} {E} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (hpair_disj A D hAD) (hpair_disj B C hBC) (hsing_disj E)
        · refine col3_of_three_classes L3 {A, B, D} {C} {E} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (htri_disj A B D hAB_empty hAD hBD) (hsing_disj C) (hsing_disj E)
        · refine col3_of_three_classes L3 {A, D} {B, E} {C} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (hpair_disj A D hAD) (hpair_disj B E hBE) (hsing_disj C)
        · refine col3_of_three_classes L3 {A, E} {B, C} {D} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (hpair_disj A E hAE) (hpair_disj B C hBC) (hsing_disj D)
        · refine col3_of_three_classes L3 {A, E} {B, D} {C} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (hpair_disj A E hAE) (hpair_disj B D hBD) (hsing_disj C)
        · refine col3_of_three_classes L3 {A, B, E} {C} {D} (fun Z hZ => by rcases hmem5 Z hZ with rfl|rfl|rfl|rfl|rfl <;> simp) (htri_disj A B E hAB_empty hAE hBE) (hsing_disj C) (hsing_disj D)

/-- Helper: sort a `Finset (Finset (Fin 13))` of cardinality `n` into a descending-size tuple `Fin n → Finset (Fin 13)`. -/
lemma exists_desc_enum :
    ∀ (n : ℕ) (S : Finset (Finset (Fin 13))), S.card = n →
      ∃ f : Fin n → Finset (Fin 13),
        Function.Injective f ∧
        Finset.univ.image f = S ∧
        ∀ i j : Fin n, i ≤ j → (f j).card ≤ (f i).card := by
  intro n
  induction n with
  | zero =>
    intro S hS
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    rw [Finset.card_eq_zero.mp hS]; simp
  | succ n ih =>
    intro S hS
    obtain ⟨Bmax, hBmaxS, hBmax_ge⟩ := Finset.exists_max_image S Finset.card (Finset.card_pos.mp (by omega))
    have her_card : (S.erase Bmax).card = n := by rw [Finset.card_erase_of_mem hBmaxS, hS]; omega
    obtain ⟨g, hg_inj, hg_img, hg_desc⟩ := ih (S.erase Bmax) her_card
    let f : Fin (n + 1) → Finset (Fin 13) := Fin.cons Bmax g
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
        exfalso
        have hgm : g j' ∈ S.erase Bmax := hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ j')
        exact (Finset.mem_erase.mp hgm).1 h.symm
      · refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
        · exfalso
          have hgm : g i' ∈ S.erase Bmax := hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ i')
          exact (Finset.mem_erase.mp hgm).1 h
        · exact congrArg Fin.succ (hg_inj h)
    · ext X; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases hBmaxS (fun i' => ?_) i
        exact Finset.mem_of_mem_erase (hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ i'))
      · intro hXS
        by_cases hXB : X = Bmax
        · exact ⟨0, hXB.symm⟩
        · have hm : X ∈ S.erase Bmax := Finset.mem_erase.mpr ⟨hXB, hXS⟩
          rw [← hg_img] at hm; obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hm
          exact ⟨i'.succ, hi'⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => le_refl _) (fun j' _ => ?_) j
        exact hBmax_ge (g j') (Finset.mem_of_mem_erase (hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ j')))
      · refine Fin.cases (fun h => by exfalso; exact absurd h (by simp)) (fun j' h => ?_) j
        exact hg_desc i' j' (Fin.succ_le_succ_iff.mp h)

/-- Helper: pairwise disjointness of `P : Fin r → Finset (Fin 13)` from a tagging function `tag : Fin 13 → Fin r`. -/
lemma pairwise_disjoint_of_tag {r : ℕ} (P : Fin r → Finset (Fin 13)) (tag : Fin 13 → Fin r)
    (htag : ∀ i, ∀ v ∈ P i, tag v = i) :
    ∀ i j : Fin r, i ≠ j → Disjoint (P i) (P j) := by
  intro i j hij; rw [Finset.disjoint_left]; intro v hvi hvj
  exact hij ((htag i v hvi).symm.trans (htag j v hvj))

/-- Rigid exception `c4`: `(3, 3, 3, 3, 3)` with a `K_4` and `12 ≤ |⋃ L3|` is the canonical
4-sunflower + disjoint triple (`c4_blks`), hence `13`-colorable! -/
theorem color_of_33333_k4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hm5 : (L.filter fun b => 3 ≤ b.card).card = 5)
    (hsum15 : ∑ B ∈ L.filter (fun b => 3 ≤ b.card), B.card = 15)
    (hU12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (F : Finset (Finset (Fin 13))) (hFL3 : F ⊆ L.filter fun b => 3 ≤ b.card)
    (hFcard : F.card = 4)
    (hFclique : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set U := L3.biUnion id
  have hall3 : ∀ B ∈ L3, B.card = 3 := by
    intro B hBL3
    have h3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL3).2
    by_contra hne
    have hgt : 3 < B.card := by omega
    have hsum_gt : 15 < ∑ X ∈ L3, X.card := by
      have h1 : 15 = ∑ _X ∈ L3, 3 := by rw [Finset.sum_const, smul_eq_mul, hm5]
      rw [h1]
      exact Finset.sum_lt_sum (fun X hX => (Finset.mem_filter.mp hX).2) ⟨B, hBL3, hgt⟩
    omega
  -- ov = ∑_{v ∈ U} (d_L3(v) - 1) = 15 - |U| ≤ 3
  have hov_eq := sum_card_eq_union_add_ov L3
  change ∑ B ∈ L3, B.card = U.card + ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) at hov_eq
  have hov_le3 : ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) ≤ 3 := by omega
  -- Prove ∃ v*, (F.filter (v* ∈ ·)).card = 4 (otherwise 2*6 ≤ 3*3, impossible!)
  have hvstar_ex : ∃ vstar : Fin 13, (F.filter fun B => vstar ∈ B).card = 4 := by
    by_contra hno4; push Not at hno4
    have hcl := sum_choose_vdeg_of_clique F
      (fun a ha b hb => hlin a (Finset.mem_filter.mp (hFL3 ha)).1 b (Finset.mem_filter.mp (hFL3 hb)).1) hFclique
    rw [hFcard] at hcl
    have hch4 : (4 : ℕ).choose 2 = 6 := rfl
    rw [hch4] at hcl
    have hpt : ∀ v : Fin 13, 2 * (F.filter fun B => v ∈ B).card.choose 2 ≤
        3 * ((F.filter fun B => v ∈ B).card - 1) := by
      intro v
      have hle4 : (F.filter fun B => v ∈ B).card ≤ 4 := by
        rw [← hFcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have hne4 := hno4 v
      have hc : (F.filter fun B => v ∈ B).card = 0 ∨ (F.filter fun B => v ∈ B).card = 1 ∨
          (F.filter fun B => v ∈ B).card = 2 ∨ (F.filter fun B => v ∈ B).card = 3 := by omega
      rcases hc with h | h | h | h <;> rw [h] <;> decide
    have hsum_le : 12 ≤ 3 * ∑ v : Fin 13, ((F.filter fun B => v ∈ B).card - 1) := by
      have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
      rw [← Finset.mul_sum, ← Finset.mul_sum, hcl] at this; exact this
    have hmono : ∑ v : Fin 13, ((F.filter fun B => v ∈ B).card - 1) ≤
        ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) := by
      have hzero : ∀ v ∈ (Finset.univ : Finset (Fin 13)), v ∉ U →
          (L3.filter fun B => v ∈ B).card - 1 = 0 := by
        intro v _ hvU
        have h0 : (L3.filter fun B => v ∈ B).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro B hBL3 hvB; exact hvU (Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩)
        omega
      rw [Finset.sum_subset (Finset.subset_univ U) hzero]
      exact Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right
        (Finset.card_le_card (Finset.filter_subset_filter _ hFL3)) 1
    omega
  obtain ⟨vstar, hvstar4⟩ := hvstar_ex
  have hvstar_allF : ∀ B ∈ F, vstar ∈ B := by
    have heq : F.filter (fun B => vstar ∈ B) = F :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    intro B hBF; rw [← heq] at hBF; exact (Finset.mem_filter.mp hBF).2
  have hvstarU : vstar ∈ U := by
    obtain ⟨B0, hB0F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    exact Finset.mem_biUnion.mpr ⟨B0, hFL3 hB0F, hvstar_allF B0 hB0F⟩
  have hdv_ge4 : 4 ≤ (L3.filter fun B => vstar ∈ B).card := by
    rw [← hvstar4]; exact Finset.card_le_card (Finset.filter_subset_filter _ hFL3)
  have hsingle := Finset.single_le_sum (f := fun v => (L3.filter fun B => v ∈ B).card - 1)
    (fun _ _ => Nat.zero_le _) hvstarU
  have hdv_eq4 : (L3.filter fun B => vstar ∈ B).card = 4 := by omega
  have hU12_eq : U.card = 12 := by omega
  have hother_le1 : ∀ v : Fin 13, v ≠ vstar → (L3.filter fun B => v ∈ B).card ≤ 1 := by
    intro v hne
    by_cases hvU : v ∈ U
    · have hadd := Finset.add_sum_erase U (fun u => (L3.filter fun B => u ∈ B).card - 1) hvstarU
      have hv_in : v ∈ U.erase vstar := Finset.mem_erase.mpr ⟨hne, hvU⟩
      have hv_le := Finset.single_le_sum (f := fun u => (L3.filter fun B => u ∈ B).card - 1)
        (fun _ _ => Nat.zero_le _) hv_in
      omega
    · have h0 : (L3.filter fun B => v ∈ B).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hBL3 hvB; exact hvU (Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩)
      omega
  -- Extract the 4 blocks of F as f 0..f 3 and the 5th block B4 = unique element of L3 \ F
  obtain ⟨f, hf_inj, hf_img, _⟩ := exists_desc_enum 4 F hFcard
  have hdiff1 : (L3 \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFL3, hm5, hFcard]
  obtain ⟨B4, hB4eq⟩ := Finset.card_eq_one.mp hdiff1
  have hB4mem : B4 ∈ L3 \ F := hB4eq ▸ Finset.mem_singleton_self B4
  have hB4L3 : B4 ∈ L3 := (Finset.mem_sdiff.mp hB4mem).1
  have hB4notF : B4 ∉ F := (Finset.mem_sdiff.mp hB4mem).2
  have hvstar_notB4 : vstar ∉ B4 := by
    intro hvB4
    have hsub : insert B4 F ⊆ L3.filter fun B => vstar ∈ B := by
      intro X hX; rcases Finset.mem_insert.mp hX with rfl | hXF
      · exact Finset.mem_filter.mpr ⟨hB4L3, hvB4⟩
      · exact Finset.mem_filter.mpr ⟨hFL3 hXF, hvstar_allF X hXF⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hB4notF, hFcard, hdv_eq4] at hle; omega
  -- Build 7-part partition P of Fin 13: {vstar}, f 0 \ {vstar}, ..., f 3 \ {vstar}, B4, univ \ U!
  let Cone := (Finset.univ : Finset (Fin 13)) \ U
  let P : Fin 7 → Finset (Fin 13)
    | 0 => {vstar}
    | 1 => (f 0).erase vstar
    | 2 => (f 1).erase vstar
    | 3 => (f 2).erase vstar
    | 4 => (f 3).erase vstar
    | 5 => B4
    | 6 => Cone
  let Q : Fin 7 → Finset (Fin 13)
    | 0 => {12}
    | 1 => {0, 1}
    | 2 => {2, 3}
    | 3 => {4, 5}
    | 4 => {6, 7}
    | 5 => {8, 9, 10}
    | 6 => {11}
  have hfF : ∀ i : Fin 4, f i ∈ F := fun i => hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hfL3 : ∀ i : Fin 4, f i ∈ L3 := fun i => hFL3 (hfF i)
  have hB4_ne_f : ∀ i : Fin 4, B4 ≠ f i := fun i h => hB4notF (h ▸ hfF i)
  have hPdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j) := by
    have hdisj_other : ∀ X ∈ L3, ∀ Y ∈ L3, X ≠ Y → ∀ v, v ≠ vstar → v ∈ X → v ∉ Y := by
      intro X hXL Y hYL hXY v hvv hvX hvY
      have h2 : 2 ≤ (L3.filter fun B => v ∈ B).card := by
        have hsub : ({X, Y} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => v ∈ B := by
          intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
        exact (Finset.card_pair hXY).symm ▸ Finset.card_le_card hsub
      have := hother_le1 v hvv; omega
    let tag : Fin 13 → Fin 7 := fun v =>
      if v = vstar then 0
      else if v ∈ (f 0).erase vstar then 1
      else if v ∈ (f 1).erase vstar then 2
      else if v ∈ (f 2).erase vstar then 3
      else if v ∈ (f 3).erase vstar then 4
      else if v ∈ B4 then 5 else 6
    refine pairwise_disjoint_of_tag P tag fun i v hv => ?_
    have hfne : ∀ a b : Fin 4, a ≠ b → f a ≠ f b := fun a b hab h => hab (hf_inj h)
    fin_cases i <;> dsimp only [P, tag] at hv ⊢
    · rw [Finset.mem_singleton.mp hv, if_pos rfl]; rfl
    · obtain ⟨hvv, hv0⟩ := Finset.mem_erase.mp hv
      rw [if_neg hvv, if_pos hv]; rfl
    · obtain ⟨hvv, hv1⟩ := Finset.mem_erase.mp hv
      have hn0 : v ∉ (f 0).erase vstar := fun h => hdisj_other (f 1) (hfL3 1) (f 0) (hfL3 0) (hfne 1 0 (by decide)) v hvv hv1 (Finset.mem_erase.mp h).2
      rw [if_neg hvv, if_neg hn0, if_pos hv]; rfl
    · obtain ⟨hvv, hv2⟩ := Finset.mem_erase.mp hv
      have hn0 : v ∉ (f 0).erase vstar := fun h => hdisj_other (f 2) (hfL3 2) (f 0) (hfL3 0) (hfne 2 0 (by decide)) v hvv hv2 (Finset.mem_erase.mp h).2
      have hn1 : v ∉ (f 1).erase vstar := fun h => hdisj_other (f 2) (hfL3 2) (f 1) (hfL3 1) (hfne 2 1 (by decide)) v hvv hv2 (Finset.mem_erase.mp h).2
      rw [if_neg hvv, if_neg hn0, if_neg hn1, if_pos hv]; rfl
    · obtain ⟨hvv, hv3⟩ := Finset.mem_erase.mp hv
      have hn0 : v ∉ (f 0).erase vstar := fun h => hdisj_other (f 3) (hfL3 3) (f 0) (hfL3 0) (hfne 3 0 (by decide)) v hvv hv3 (Finset.mem_erase.mp h).2
      have hn1 : v ∉ (f 1).erase vstar := fun h => hdisj_other (f 3) (hfL3 3) (f 1) (hfL3 1) (hfne 3 1 (by decide)) v hvv hv3 (Finset.mem_erase.mp h).2
      have hn2 : v ∉ (f 2).erase vstar := fun h => hdisj_other (f 3) (hfL3 3) (f 2) (hfL3 2) (hfne 3 2 (by decide)) v hvv hv3 (Finset.mem_erase.mp h).2
      rw [if_neg hvv, if_neg hn0, if_neg hn1, if_neg hn2, if_pos hv]; rfl
    · have hvv : v ≠ vstar := fun h => hvstar_notB4 (h ▸ hv)
      have hn0 : v ∉ (f 0).erase vstar := fun h => hdisj_other B4 hB4L3 (f 0) (hfL3 0) (hB4_ne_f 0) v hvv hv (Finset.mem_erase.mp h).2
      have hn1 : v ∉ (f 1).erase vstar := fun h => hdisj_other B4 hB4L3 (f 1) (hfL3 1) (hB4_ne_f 1) v hvv hv (Finset.mem_erase.mp h).2
      have hn2 : v ∉ (f 2).erase vstar := fun h => hdisj_other B4 hB4L3 (f 2) (hfL3 2) (hB4_ne_f 2) v hvv hv (Finset.mem_erase.mp h).2
      have hn3 : v ∉ (f 3).erase vstar := fun h => hdisj_other B4 hB4L3 (f 3) (hfL3 3) (hB4_ne_f 3) v hvv hv (Finset.mem_erase.mp h).2
      rw [if_neg hvv, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_pos hv]; rfl
    · have hvNotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
      have hvv : v ≠ vstar := fun h => hvNotU (h ▸ hvstarU)
      have hn0 : v ∉ (f 0).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 0, hfL3 0, (Finset.mem_erase.mp h).2⟩)
      have hn1 : v ∉ (f 1).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 1, hfL3 1, (Finset.mem_erase.mp h).2⟩)
      have hn2 : v ∉ (f 2).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 2, hfL3 2, (Finset.mem_erase.mp h).2⟩)
      have hn3 : v ∉ (f 3).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 3, hfL3 3, (Finset.mem_erase.mp h).2⟩)
      have hn4 : v ∉ B4 := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨B4, hB4L3, h⟩)
      rw [if_neg hvv, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]; rfl
  have hPcard : ∀ i : Fin 7, (P i).card = (Q i).card := by
    intro i; fin_cases i <;> dsimp only [P, Q]
    · simp
    · rw [Finset.card_erase_of_mem (hvstar_allF (f 0) (hfF 0)), hall3 (f 0) (hfL3 0)]; decide
    · rw [Finset.card_erase_of_mem (hvstar_allF (f 1) (hfF 1)), hall3 (f 1) (hfL3 1)]; decide
    · rw [Finset.card_erase_of_mem (hvstar_allF (f 2) (hfF 2)), hall3 (f 2) (hfL3 2)]; decide
    · rw [Finset.card_erase_of_mem (hvstar_allF (f 3) (hfF 3)), hall3 (f 3) (hfL3 3)]; decide
    · rw [hall3 B4 hB4L3]; decide
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU12_eq]; decide
  have hQdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (Q i) (Q j) := by decide
  have hQuni : (Finset.univ : Finset (Fin 7)).biUnion Q = Finset.univ := by decide
  have hPuni : (Finset.univ : Finset (Fin 7)).biUnion P = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij), Finset.card_univ, Fintype.card_fin]
    have hsumQ : ∑ i : Fin 7, (Q i).card = 13 := by decide
    rw [Finset.sum_congr rfl fun i _ => hPcard i, hsumQ]
  obtain ⟨e, he⟩ := exists_equiv_of_partitions P Q hPdisj hPuni hQdisj hQuni hPcard
  refine color_of_checkCanon L hsize hlin hcov (by omega) E19H3Canon.c4_blks E19H3Canon.c4_cols
    E19H3Canon.c4_Ms E19H3Canon.c4_ok e ?_
  have hL3_eq : L3 = {f 0, f 1, f 2, f 3, B4} := by
    ext X; constructor
    · intro hX
      by_cases hXF : X ∈ F
      · rw [← hf_img] at hXF; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXF
        fin_cases i <;> simp
      · have hm : X ∈ L3 \ F := Finset.mem_sdiff.mpr ⟨hX, hXF⟩
        rw [hB4eq, Finset.mem_singleton] at hm; simp [hm]
    · intro hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl
      · exact hfL3 0
      · exact hfL3 1
      · exact hfL3 2
      · exact hfL3 3
      · exact hB4L3
  have hmap_petal : ∀ (idx : Fin 4) (pi : Fin 7), P pi = (f idx).erase vstar →
      (f idx).map e.toEmbedding = Q 0 ∪ Q pi := by
    intro idx pi hpi
    have hun : ({vstar} : Finset (Fin 13)) ∪ (f idx).erase vstar = f idx := by
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hz⟩)
        · exact hvstar_allF _ (hfF idx)
        · exact hz
      · intro hz
        by_cases h : z = vstar
        · exact Or.inl h
        · exact Or.inr ⟨h, hz⟩
    rw [← hun, Finset.map_union, ← hpi]; exact congrArg₂ (· ∪ ·) (he 0) (he pi)
  have hm0 : (f 0).map e.toEmbedding = E19H3Canon.c4_blks 0 := by rw [hmap_petal 0 1 rfl]; decide
  have hm1 : (f 1).map e.toEmbedding = E19H3Canon.c4_blks 1 := by rw [hmap_petal 1 2 rfl]; decide
  have hm2 : (f 2).map e.toEmbedding = E19H3Canon.c4_blks 2 := by rw [hmap_petal 2 3 rfl]; decide
  have hm3 : (f 3).map e.toEmbedding = E19H3Canon.c4_blks 3 := by rw [hmap_petal 3 4 rfl]; decide
  have hm4 : B4.map e.toEmbedding = E19H3Canon.c4_blks 4 := by
    have h := he 5; dsimp only [P, Q] at h; rw [h]; decide
  change L3.image (fun B => B.map e.toEmbedding) = Finset.univ.image E19H3Canon.c4_blks
  rw [hL3_eq]
  ext X; simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, hm0, hm1, hm2, hm3, hm4]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp

/-- Complete classification & `13`-coloring of EVERY `K_5` in `H3` (`m = 5, b_max ≤ 5, 55 ≤ |L|, 12 ≤ |U|`):
ONLY the 3 five-sunflowers (`c1, c2, c3`) and 3 four-sunflower+transversals (`c5, c6, c7`) exist! -/
theorem color_of_k5 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (h55 : 55 ≤ L.card)
    (hm5 : (L.filter fun b => 3 ≤ b.card).card = 5)
    (hU12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hk5 : ∀ A ∈ L.filter (fun b => 3 ≤ b.card), ∀ B ∈ L.filter (fun b => 3 ≤ b.card),
      A ≠ B → (A ∩ B).Nonempty) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set U := L3.biUnion id
  have hUle13 : U.card ≤ 13 := by
    calc U.card ≤ (Finset.univ : Finset (Fin 13)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 13 := by rw [Finset.card_univ, Fintype.card_fin]
  have hsum19 : ∑ B ∈ L3, B.card ≤ 19 := sum_card_L3_le_19 L hsize hlin hcov hle5 h55 (le_of_eq hm5)
  have hle1_five : (L3.filter fun B => B.card = 5).card ≤ 1 := card_five_blocks_le_one L hsize hlin hcov h55 hm5
  have hov_eq := sum_card_eq_union_add_ov L3
  change ∑ B ∈ L3, B.card = U.card + ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) at hov_eq
  have hov_le7 : ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) ≤ 7 := by omega
  have hcl := sum_choose_vdeg_of_clique L3
    (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hk5
  rw [hm5] at hcl
  have hch5 : (5 : ℕ).choose 2 = 10 := rfl
  rw [hch5] at hcl
  -- Key step 1: ∃ vstar : Fin 13 with 4 ≤ d(vstar) (if all d ≤ 3, at most 2 vertices have d = 3 -> ∑ C(d,2) ≤ 7 + 2 = 9 < 10!)
  have hvstar_ex : ∃ vstar : Fin 13, 4 ≤ (L3.filter fun B => vstar ∈ B).card := by
    by_contra hall3; push Not at hall3
    set D3 := (Finset.univ : Finset (Fin 13)).filter fun v => (L3.filter fun B => v ∈ B).card = 3
    have hD3_le2 : D3.card ≤ 2 := by
      by_contra hge3
      have h3le : 3 ≤ D3.card := by omega
      obtain ⟨T, hTD3, hT3⟩ := Finset.exists_subset_card_eq h3le
      obtain ⟨v1, v2, v3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hT3
      set F1 := L3.filter fun B => v1 ∈ B
      set F2 := L3.filter fun B => v2 ∈ B
      set F3 := L3.filter fun B => v3 ∈ B
      have hv1 : F1.card = 3 := (Finset.mem_filter.mp (hTD3 (hTeq ▸ by simp))).2
      have hv2 : F2.card = 3 := (Finset.mem_filter.mp (hTD3 (hTeq ▸ by simp))).2
      have hv3 : F3.card = 3 := (Finset.mem_filter.mp (hTD3 (hTeq ▸ by simp))).2
      have hinter_le1 : ∀ u w : Fin 13, u ≠ w →
          ((L3.filter fun B => u ∈ B) ∩ (L3.filter fun B => w ∈ B)).card ≤ 1 := by
        intro u w huw
        refine Finset.card_le_one.mpr fun A hA B hB => ?_
        by_contra hne
        obtain ⟨hA1, hA2⟩ := Finset.mem_inter.mp hA
        obtain ⟨hB1, hB2⟩ := Finset.mem_inter.mp hB
        have hsub : ({u, w} : Finset (Fin 13)) ⊆ A ∩ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA1).2, (Finset.mem_filter.mp hB1).2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA2).2, (Finset.mem_filter.mp hB2).2⟩
        have h2 : 2 ≤ (A ∩ B).card := (Finset.card_pair huw).symm ▸ Finset.card_le_card hsub
        have := hlin A (Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1).1
          B (Finset.mem_filter.mp (Finset.mem_filter.mp hB1).1).1 hne; omega
      have h12_i : (F1 ∩ F2).card ≤ 1 := hinter_le1 v1 v2 h12
      have h13_i : (F1 ∩ F3).card ≤ 1 := hinter_le1 v1 v3 h13
      have h23_i : (F2 ∩ F3).card ≤ 1 := hinter_le1 v2 v3 h23
      have huni5 : (F1 ∪ F2).card = 5 := by
        have hle5' : (F1 ∪ F2).card ≤ 5 := by
          rw [← hm5]; exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hadd := Finset.card_union_add_card_inter F1 F2
        omega
      have huni_eq : F1 ∪ F2 = L3 :=
        Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (by omega)
      have hF3_sub : F3 ⊆ (F1 ∩ F3) ∪ (F2 ∩ F3) := by
        intro B hB
        have hBL3 : B ∈ F1 ∪ F2 := huni_eq.symm ▸ (Finset.mem_filter.mp hB).1
        rcases Finset.mem_union.mp hBL3 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hB⟩)
      have hle := (Finset.card_le_card hF3_sub).trans (Finset.card_union_le _ _)
      omega
    have hpt : ∀ v : Fin 13, (L3.filter fun B => v ∈ B).card.choose 2 ≤
        ((L3.filter fun B => v ∈ B).card - 1) + (if v ∈ D3 then 1 else 0) := by
      intro v
      have hlt4 := hall3 v
      have hc : (L3.filter fun B => v ∈ B).card = 0 ∨ (L3.filter fun B => v ∈ B).card = 1 ∨
          (L3.filter fun B => v ∈ B).card = 2 ∨ (L3.filter fun B => v ∈ B).card = 3 := by omega
      rcases hc with h | h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
      · have hvD : v ∈ D3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [if_pos hvD, h]; decide
    have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [hcl, Finset.sum_add_distrib] at hsum_le
    have hsum_d3 : ∑ v : Fin 13, (if v ∈ D3 then (1 : ℕ) else 0) = D3.card := by
      rw [Finset.sum_boole]; simp
    have hsum_ov : ∑ v : Fin 13, ((L3.filter fun B => v ∈ B).card - 1) =
        ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) := by
      refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
      intro v _ hvU
      have h0 : (L3.filter fun B => v ∈ B).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hBL3 hvB; exact hvU (Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩)
      omega
    rw [hsum_d3, hsum_ov] at hsum_le
    omega
  obtain ⟨vstar, hvstar_ge4⟩ := hvstar_ex
  have hvstar_le5 : (L3.filter fun B => vstar ∈ B).card ≤ 5 := by
    rw [← hm5]; exact Finset.card_le_card (Finset.filter_subset _ _)
  -- Split on d(vstar) = 5 (5-sunflower -> c1, c2, c3) vs d(vstar) = 4 (4-sunflower + transversal -> c5, c6, c7)!
  by_cases hdv5 : (L3.filter fun B => vstar ∈ B).card = 5
  · -- 5-SUNFLOWER!
    have hvstar_all : ∀ B ∈ L3, vstar ∈ B := by
      have heq : L3.filter (fun B => vstar ∈ B) = L3 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      intro B hBL; rw [← heq] at hBL; exact (Finset.mem_filter.mp hBL).2
    have hvstarU : vstar ∈ U := by
      obtain ⟨B0, hB0⟩ := Finset.card_pos.mp (by omega : 0 < L3.card)
      exact Finset.mem_biUnion.mpr ⟨B0, hB0, hvstar_all B0 hB0⟩
    have hother_le1 : ∀ v : Fin 13, v ≠ vstar → (L3.filter fun B => v ∈ B).card ≤ 1 := by
      intro v hne
      have hadd := Finset.add_sum_erase Finset.univ (fun u => (L3.filter fun B => u ∈ B).card.choose 2) (Finset.mem_univ vstar)
      rw [hdv5, hcl] at hadd
      have hvle := Finset.single_le_sum (f := fun u => (L3.filter fun B => u ∈ B).card.choose 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
      have hch5' : (5 : ℕ).choose 2 = 10 := rfl
      have h0 : (L3.filter fun B => v ∈ B).card.choose 2 = 0 := by omega
      by_contra hge2
      have h1 : 1 ≤ (L3.filter fun B => v ∈ B).card.choose 2 := by
        have h22 : (2 : ℕ).choose 2 = 1 := rfl
        exact h22 ▸ Nat.choose_le_choose 2 (by omega)
      omega
    have hov_eq4 : ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) = 4 := by
      have hadd := Finset.add_sum_erase U (fun u => (L3.filter fun B => u ∈ B).card - 1) hvstarU
      have hrest0 : ∑ u ∈ U.erase vstar, ((L3.filter fun B => u ∈ B).card - 1) = 0 :=
        Finset.sum_eq_zero fun u hu => by have := hother_le1 u (Finset.mem_erase.mp hu).1; omega
      rw [hrest0, hdv5] at hadd; omega
    obtain ⟨f, hf_inj, hf_img, hf_desc⟩ := exists_desc_enum 5 L3 hm5
    have hfL3 : ∀ i : Fin 5, f i ∈ L3 := fun i => hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    have hfsum : (f 0).card + (f 1).card + (f 2).card + (f 3).card + (f 4).card = U.card + 4 := by
      have h1 : ∑ B ∈ L3, B.card = ∑ i : Fin 5, (f i).card := by
        rw [← hf_img, Finset.sum_image (fun i _ j _ h => hf_inj h)]
      rw [Fin.sum_univ_five] at h1; omega
    have hdisj_pet : ∀ i j : Fin 5, i ≠ j → Disjoint ((f i).erase vstar) ((f j).erase vstar) := by
      intro i j hij
      rw [Finset.disjoint_left]; intro v hvi hvj
      obtain ⟨hvv, hv1⟩ := Finset.mem_erase.mp hvi
      obtain ⟨_, hv2⟩ := Finset.mem_erase.mp hvj
      have h2 : 2 ≤ (L3.filter fun B => v ∈ B).card := by
        have hsub : ({f i, f j} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => v ∈ B := by
          intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨hfL3 _, by assumption⟩
        exact (Finset.card_pair (fun h => hij (hf_inj h))).symm ▸ Finset.card_le_card hsub
      have := hother_le1 v hvv; omega
    have hsizes : (f 0).card ≤ 5 ∧ 3 ≤ (f 4).card ∧ (f 4).card ≤ (f 3).card ∧ (f 3).card ≤ (f 2).card ∧
        (f 2).card ≤ (f 1).card ∧ (f 1).card ≤ (f 0).card :=
      ⟨hle5 (f 0) (Finset.mem_filter.mp (hfL3 0)).1, (Finset.mem_filter.mp (hfL3 4)).2,
       hf_desc 3 4 (by decide), hf_desc 2 3 (by decide), hf_desc 1 2 (by decide), hf_desc 0 1 (by decide)⟩
    -- 3 exact size profiles: (5,3,3,3,3) [U=13], (4,4,3,3,3) [U=13], (4,3,3,3,3) [U=12]!
    by_cases hU13 : U.card = 13
    · by_cases hf0_5 : (f 0).card = 5
      · -- c1: (5, 3, 3, 3, 3)
        have hcs : (f 1).card = 3 ∧ (f 2).card = 3 ∧ (f 3).card = 3 ∧ (f 4).card = 3 := by omega
        let P : Fin 6 → Finset (Fin 13)
          | 0 => {vstar}
          | 1 => (f 0).erase vstar
          | 2 => (f 1).erase vstar
          | 3 => (f 2).erase vstar
          | 4 => (f 3).erase vstar
          | 5 => (f 4).erase vstar
        let Q : Fin 6 → Finset (Fin 13)
          | 0 => {12}
          | 1 => {0, 1, 2, 3}
          | 2 => {4, 5}
          | 3 => {6, 7}
          | 4 => {8, 9}
          | 5 => {10, 11}
        have hPdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (P i) (P j) := by
          intro i j hij; fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
          all_goals dsimp only [P]
          all_goals try exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
          all_goals try exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)
          all_goals exact hdisj_pet _ _ (by decide)
        have hPcard : ∀ i : Fin 6, (P i).card = (Q i).card := by
          intro i; fin_cases i <;> dsimp only [P, Q]
          · simp
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 0)), hf0_5]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 1)), hcs.1]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 2)), hcs.2.1]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 3)), hcs.2.2.1]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 4)), hcs.2.2.2]; decide
        have hQdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (Q i) (Q j) := by decide
        have hQuni : (Finset.univ : Finset (Fin 6)).biUnion Q = Finset.univ := by decide
        have hPuni : (Finset.univ : Finset (Fin 6)).biUnion P = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij), Finset.card_univ, Fintype.card_fin]
          have hsumQ : ∑ i : Fin 6, (Q i).card = 13 := by decide
          rw [Finset.sum_congr rfl fun i _ => hPcard i, hsumQ]
        obtain ⟨e, he⟩ := exists_equiv_of_partitions P Q hPdisj hPuni hQdisj hQuni hPcard
        refine color_of_checkCanon L hsize hlin hcov (by omega) E19H3Canon.c1_blks E19H3Canon.c1_cols
          E19H3Canon.c1_Ms E19H3Canon.c1_ok e ?_
        have hmap_p : ∀ (idx : Fin 5) (pi : Fin 6), P pi = (f idx).erase vstar →
            (f idx).map e.toEmbedding = Q 0 ∪ Q pi := by
          intro idx pi hpi
          have hun : ({vstar} : Finset (Fin 13)) ∪ (f idx).erase vstar = f idx := by
            ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨_, hz⟩)
              · exact hvstar_all _ (hfL3 idx)
              · exact hz
            · intro hz
              by_cases h : z = vstar
              · exact Or.inl h
              · exact Or.inr ⟨h, hz⟩
          rw [← hun, Finset.map_union, ← hpi]; exact congrArg₂ (· ∪ ·) (he 0) (he pi)
        change L3.image (fun B => B.map e.toEmbedding) = Finset.univ.image E19H3Canon.c1_blks
        rw [← hf_img, Finset.image_image]
        refine Finset.image_congr fun i _ => ?_
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · dsimp only [Function.comp_apply]; rw [hmap_p 0 1 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 1 2 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 2 3 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 3 4 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 4 5 rfl]; decide
      · -- c2: (4, 4, 3, 3, 3)
        have hcs : (f 0).card = 4 ∧ (f 1).card = 4 ∧ (f 2).card = 3 ∧ (f 3).card = 3 ∧ (f 4).card = 3 := by omega
        let P : Fin 6 → Finset (Fin 13)
          | 0 => {vstar}
          | 1 => (f 0).erase vstar
          | 2 => (f 1).erase vstar
          | 3 => (f 2).erase vstar
          | 4 => (f 3).erase vstar
          | 5 => (f 4).erase vstar
        let Q : Fin 6 → Finset (Fin 13)
          | 0 => {12}
          | 1 => {0, 1, 2}
          | 2 => {3, 4, 5}
          | 3 => {6, 7}
          | 4 => {8, 9}
          | 5 => {10, 11}
        have hPdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (P i) (P j) := by
          intro i j hij; fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
          all_goals dsimp only [P]
          all_goals try exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
          all_goals try exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)
          all_goals exact hdisj_pet _ _ (by decide)
        have hPcard : ∀ i : Fin 6, (P i).card = (Q i).card := by
          intro i; fin_cases i <;> dsimp only [P, Q]
          · simp
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 0)), hcs.1]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 1)), hcs.2.1]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 2)), hcs.2.2.1]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 3)), hcs.2.2.2.1]; decide
          · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 4)), hcs.2.2.2.2]; decide
        have hQdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (Q i) (Q j) := by decide
        have hQuni : (Finset.univ : Finset (Fin 6)).biUnion Q = Finset.univ := by decide
        have hPuni : (Finset.univ : Finset (Fin 6)).biUnion P = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij), Finset.card_univ, Fintype.card_fin]
          have hsumQ : ∑ i : Fin 6, (Q i).card = 13 := by decide
          rw [Finset.sum_congr rfl fun i _ => hPcard i, hsumQ]
        obtain ⟨e, he⟩ := exists_equiv_of_partitions P Q hPdisj hPuni hQdisj hQuni hPcard
        refine color_of_checkCanon L hsize hlin hcov (by omega) E19H3Canon.c2_blks E19H3Canon.c2_cols
          E19H3Canon.c2_Ms E19H3Canon.c2_ok e ?_
        have hmap_p : ∀ (idx : Fin 5) (pi : Fin 6), P pi = (f idx).erase vstar →
            (f idx).map e.toEmbedding = Q 0 ∪ Q pi := by
          intro idx pi hpi
          have hun : ({vstar} : Finset (Fin 13)) ∪ (f idx).erase vstar = f idx := by
            ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨_, hz⟩)
              · exact hvstar_all _ (hfL3 idx)
              · exact hz
            · intro hz
              by_cases h : z = vstar
              · exact Or.inl h
              · exact Or.inr ⟨h, hz⟩
          rw [← hun, Finset.map_union, ← hpi]; exact congrArg₂ (· ∪ ·) (he 0) (he pi)
        change L3.image (fun B => B.map e.toEmbedding) = Finset.univ.image E19H3Canon.c2_blks
        rw [← hf_img, Finset.image_image]
        refine Finset.image_congr fun i _ => ?_
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · dsimp only [Function.comp_apply]; rw [hmap_p 0 1 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 1 2 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 2 3 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 3 4 rfl]; decide
        · dsimp only [Function.comp_apply]; rw [hmap_p 4 5 rfl]; decide
    · -- c3: U.card = 12 -> (4, 3, 3, 3, 3) + 1 cone vertex!
      have hU12_eq : U.card = 12 := by omega
      have hcs : (f 0).card = 4 ∧ (f 1).card = 3 ∧ (f 2).card = 3 ∧ (f 3).card = 3 ∧ (f 4).card = 3 := by omega
      let Cone := (Finset.univ : Finset (Fin 13)) \ U
      let P : Fin 7 → Finset (Fin 13)
        | 0 => {vstar}
        | 1 => (f 0).erase vstar
        | 2 => (f 1).erase vstar
        | 3 => (f 2).erase vstar
        | 4 => (f 3).erase vstar
        | 5 => (f 4).erase vstar
        | 6 => Cone
      let Q : Fin 7 → Finset (Fin 13)
        | 0 => {12}
        | 1 => {0, 1, 2}
        | 2 => {3, 4}
        | 3 => {5, 6}
        | 4 => {7, 8}
        | 5 => {9, 10}
        | 6 => {11}
      have hPdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j) := by
        let tag : Fin 13 → Fin 7 := fun v =>
          if v = vstar then 0
          else if v ∈ (f 0).erase vstar then 1
          else if v ∈ (f 1).erase vstar then 2
          else if v ∈ (f 2).erase vstar then 3
          else if v ∈ (f 3).erase vstar then 4
          else if v ∈ (f 4).erase vstar then 5 else 6
        refine pairwise_disjoint_of_tag P tag fun i v hv => ?_
        fin_cases i <;> dsimp only [P, tag] at hv ⊢
        · rw [Finset.mem_singleton.mp hv, if_pos rfl]; rfl
        · rw [if_neg (Finset.mem_erase.mp hv).1, if_pos hv]; rfl
        · have hn0 : v ∉ (f 0).erase vstar := Finset.disjoint_left.mp (hdisj_pet 1 0 (by decide)) hv
          rw [if_neg (Finset.mem_erase.mp hv).1, if_neg hn0, if_pos hv]; rfl
        · have hn0 : v ∉ (f 0).erase vstar := Finset.disjoint_left.mp (hdisj_pet 2 0 (by decide)) hv
          have hn1 : v ∉ (f 1).erase vstar := Finset.disjoint_left.mp (hdisj_pet 2 1 (by decide)) hv
          rw [if_neg (Finset.mem_erase.mp hv).1, if_neg hn0, if_neg hn1, if_pos hv]; rfl
        · have hn0 : v ∉ (f 0).erase vstar := Finset.disjoint_left.mp (hdisj_pet 3 0 (by decide)) hv
          have hn1 : v ∉ (f 1).erase vstar := Finset.disjoint_left.mp (hdisj_pet 3 1 (by decide)) hv
          have hn2 : v ∉ (f 2).erase vstar := Finset.disjoint_left.mp (hdisj_pet 3 2 (by decide)) hv
          rw [if_neg (Finset.mem_erase.mp hv).1, if_neg hn0, if_neg hn1, if_neg hn2, if_pos hv]; rfl
        · have hn0 : v ∉ (f 0).erase vstar := Finset.disjoint_left.mp (hdisj_pet 4 0 (by decide)) hv
          have hn1 : v ∉ (f 1).erase vstar := Finset.disjoint_left.mp (hdisj_pet 4 1 (by decide)) hv
          have hn2 : v ∉ (f 2).erase vstar := Finset.disjoint_left.mp (hdisj_pet 4 2 (by decide)) hv
          have hn3 : v ∉ (f 3).erase vstar := Finset.disjoint_left.mp (hdisj_pet 4 3 (by decide)) hv
          rw [if_neg (Finset.mem_erase.mp hv).1, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_pos hv]; rfl
        · have hvNotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
          have hvv : v ≠ vstar := fun h => hvNotU (h ▸ hvstarU)
          have hn0 : v ∉ (f 0).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 0, hfL3 0, (Finset.mem_erase.mp h).2⟩)
          have hn1 : v ∉ (f 1).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 1, hfL3 1, (Finset.mem_erase.mp h).2⟩)
          have hn2 : v ∉ (f 2).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 2, hfL3 2, (Finset.mem_erase.mp h).2⟩)
          have hn3 : v ∉ (f 3).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 3, hfL3 3, (Finset.mem_erase.mp h).2⟩)
          have hn4 : v ∉ (f 4).erase vstar := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨f 4, hfL3 4, (Finset.mem_erase.mp h).2⟩)
          rw [if_neg hvv, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]; rfl
      have hPcard : ∀ i : Fin 7, (P i).card = (Q i).card := by
        intro i; fin_cases i <;> dsimp only [P, Q]
        · simp
        · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 0)), hcs.1]; decide
        · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 1)), hcs.2.1]; decide
        · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 2)), hcs.2.2.1]; decide
        · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 3)), hcs.2.2.2.1]; decide
        · rw [Finset.card_erase_of_mem (hvstar_all _ (hfL3 4)), hcs.2.2.2.2]; decide
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU12_eq]; decide
      have hQdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (Q i) (Q j) := by decide
      have hQuni : (Finset.univ : Finset (Fin 7)).biUnion Q = Finset.univ := by decide
      have hPuni : (Finset.univ : Finset (Fin 7)).biUnion P = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij), Finset.card_univ, Fintype.card_fin]
        have hsumQ : ∑ i : Fin 7, (Q i).card = 13 := by decide
        rw [Finset.sum_congr rfl fun i _ => hPcard i, hsumQ]
      obtain ⟨e, he⟩ := exists_equiv_of_partitions P Q hPdisj hPuni hQdisj hQuni hPcard
      refine color_of_checkCanon L hsize hlin hcov (by omega) E19H3Canon.c3_blks E19H3Canon.c3_cols
        E19H3Canon.c3_Ms E19H3Canon.c3_ok e ?_
      have hmap_p : ∀ (idx : Fin 5) (pi : Fin 7), P pi = (f idx).erase vstar →
          (f idx).map e.toEmbedding = Q 0 ∪ Q pi := by
        intro idx pi hpi
        have hun : ({vstar} : Finset (Fin 13)) ∪ (f idx).erase vstar = f idx := by
          ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hz⟩)
            · exact hvstar_all _ (hfL3 idx)
            · exact hz
          · intro hz
            by_cases h : z = vstar
            · exact Or.inl h
            · exact Or.inr ⟨h, hz⟩
        rw [← hun, Finset.map_union, ← hpi]; exact congrArg₂ (· ∪ ·) (he 0) (he pi)
      change L3.image (fun B => B.map e.toEmbedding) = Finset.univ.image E19H3Canon.c3_blks
      rw [← hf_img, Finset.image_image]
      refine Finset.image_congr fun i _ => ?_
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · dsimp only [Function.comp_apply]; rw [hmap_p 0 1 rfl]; decide
      · dsimp only [Function.comp_apply]; rw [hmap_p 1 2 rfl]; decide
      · dsimp only [Function.comp_apply]; rw [hmap_p 2 3 rfl]; decide
      · dsimp only [Function.comp_apply]; rw [hmap_p 3 4 rfl]; decide
      · dsimp only [Function.comp_apply]; rw [hmap_p 4 5 rfl]; decide
  · -- d(vstar) = 4: 4-SUNFLOWER + TRANSVERSAL BLOCK B4 (c5, c6, c7)!
    have hdv4 : (L3.filter fun B => vstar ∈ B).card = 4 := by omega
    let F := L3.filter fun B => vstar ∈ B
    have hFL3 : F ⊆ L3 := Finset.filter_subset _ _
    have hdiff1 : (L3 \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFL3, hm5, hdv4]
    obtain ⟨B4, hB4eq⟩ := Finset.card_eq_one.mp hdiff1
    have hB4mem : B4 ∈ L3 \ F := hB4eq ▸ Finset.mem_singleton_self B4
    have hB4L3 : B4 ∈ L3 := (Finset.mem_sdiff.mp hB4mem).1
    have hB4notF : B4 ∉ F := (Finset.mem_sdiff.mp hB4mem).2
    have hvstar_notB4 : vstar ∉ B4 := fun h => hB4notF (Finset.mem_filter.mpr ⟨hB4L3, h⟩)
    -- Every u ≠ vstar has d_L3(u) ≤ 2!
    have hother_le2 : ∀ u : Fin 13, u ≠ vstar → (L3.filter fun B => u ∈ B).card ≤ 2 := by
      intro u hne
      have hF_le1 : (F.filter fun B => u ∈ B).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun A hA B hB => ?_
        by_contra hAB
        obtain ⟨hAF, huA⟩ := Finset.mem_filter.mp hA
        obtain ⟨hBF, huB⟩ := Finset.mem_filter.mp hB
        have hsub : ({vstar, u} : Finset (Fin 13)) ⊆ A ∩ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hAF).2, (Finset.mem_filter.mp hBF).2⟩
          · exact Finset.mem_inter.mpr ⟨huA, huB⟩
        have h2 : 2 ≤ (A ∩ B).card := (Finset.card_pair hne.symm).symm ▸ Finset.card_le_card hsub
        have := hlin A (Finset.mem_filter.mp (hFL3 hAF)).1 B (Finset.mem_filter.mp (hFL3 hBF)).1 hAB; omega
      have hsub : L3.filter (fun B => u ∈ B) ⊆ (F.filter fun B => u ∈ B) ∪ {B4} := by
        intro B hB
        obtain ⟨hBL3, huB⟩ := Finset.mem_filter.mp hB
        by_cases hBF : B ∈ F
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hBF, huB⟩)
        · have hm : B ∈ L3 \ F := Finset.mem_sdiff.mpr ⟨hBL3, hBF⟩
          rw [hB4eq] at hm; exact Finset.mem_union_right _ hm
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at hle; omega
    -- Compute ∑_{u ∈ U} (d(u) - 1) = 7 -> ∑ |B| = 19 and U.card = 12!
    have hvstarU : vstar ∈ U := by
      obtain ⟨B0, hB0F⟩ := Finset.card_pos.mp (by change 0 < (L3.filter fun B => vstar ∈ B).card; omega : 0 < F.card)
      exact Finset.mem_biUnion.mpr ⟨B0, hFL3 hB0F, (Finset.mem_filter.mp hB0F).2⟩
    have hov_eq7 : ∑ v ∈ U, ((L3.filter fun B => v ∈ B).card - 1) = 7 := by
      have hadd1 := Finset.add_sum_erase Finset.univ (fun u => (L3.filter fun B => u ∈ B).card.choose 2) (Finset.mem_univ vstar)
      rw [hdv4, hcl] at hadd1
      have hch4 : (4 : ℕ).choose 2 = 6 := rfl
      have hother_ch : ∑ u ∈ Finset.univ.erase vstar, (L3.filter fun B => u ∈ B).card.choose 2 =
          ∑ u ∈ U.erase vstar, ((L3.filter fun B => u ∈ B).card - 1) := by
        have hzero : ∀ u ∈ Finset.univ.erase vstar, u ∉ U.erase vstar →
            (L3.filter fun B => u ∈ B).card.choose 2 = 0 := by
          intro u hu hnot
          have hnotU : u ∉ U := fun h => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, h⟩)
          have h0 : (L3.filter fun B => u ∈ B).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro B hBL3 huB; exact hnotU (Finset.mem_biUnion.mpr ⟨B, hBL3, huB⟩)
          rw [h0]; decide
        rw [← Finset.sum_subset (Finset.erase_subset_erase vstar (Finset.subset_univ U)) hzero]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hle2 := hother_le2 u (Finset.mem_erase.mp hu).1
        have hc : (L3.filter fun B => u ∈ B).card = 0 ∨ (L3.filter fun B => u ∈ B).card = 1 ∨
            (L3.filter fun B => u ∈ B).card = 2 := by omega
        rcases hc with h | h | h <;> rw [h] <;> decide
      have hadd2 := Finset.add_sum_erase U (fun u => (L3.filter fun B => u ∈ B).card - 1) hvstarU
      rw [hdv4] at hadd2; omega
    have hU12_eq : U.card = 12 := by omega
    have hsum19_eq : ∑ B ∈ L3, B.card = 19 := by omega
    -- Enumerate F descending as f 0..f 3, and pick unique x i ∈ f i ∩ B4!
    obtain ⟨f, hf_inj, hf_img, hf_desc⟩ := exists_desc_enum 4 F hdv4
    have hfF : ∀ i : Fin 4, f i ∈ F := fun i => hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    have hfL3 : ∀ i : Fin 4, f i ∈ L3 := fun i => hFL3 (hfF i)
    have hfvstar : ∀ i : Fin 4, vstar ∈ f i := fun i => (Finset.mem_filter.mp (hfF i)).2
    have hf_ne_B4 : ∀ i : Fin 4, f i ≠ B4 := fun i h => hB4notF (h ▸ hfF i)
    have hx_ex : ∀ i : Fin 4, ∃ x : Fin 13, x ∈ f i ∧ x ∈ B4 := fun i => by
      obtain ⟨x, hx⟩ := hk5 (f i) (hfL3 i) B4 hB4L3 (hf_ne_B4 i)
      exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    let x : Fin 4 → Fin 13 := fun i => (hx_ex i).choose
    have hx_f : ∀ i, x i ∈ f i := fun i => (hx_ex i).choose_spec.1
    have hx_B4 : ∀ i, x i ∈ B4 := fun i => (hx_ex i).choose_spec.2
    have hx_ne_vstar : ∀ i, x i ≠ vstar := fun i h => hvstar_notB4 (h ▸ hx_B4 i)
    have hx_inj : Function.Injective x := by
      intro i j hij
      by_contra hne
      have h3 : 3 ≤ (L3.filter fun B => x i ∈ B).card := by
        have hsub : ({f i, f j, B4} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => x i ∈ B := by
          intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hfL3 i, hx_f i⟩
          · exact Finset.mem_filter.mpr ⟨hfL3 j, hij ▸ hx_f j⟩
          · exact Finset.mem_filter.mpr ⟨hB4L3, hx_B4 i⟩
        have hc : ({f i, f j, B4} : Finset (Finset (Fin 13))).card = 3 := by
          have hfj : f i ≠ f j := fun h => hne (hf_inj h)
          rw [Finset.card_insert_of_notMem (by simp [hfj, hf_ne_B4 i]),
              Finset.card_pair (hf_ne_B4 j)]
        exact hc ▸ Finset.card_le_card hsub
      have := hother_le2 (x i) (hx_ne_vstar i); omega
    -- Also prove NO other vertex outside {vstar, x 0, x 1, x 2, x 3} has d_L3 ≥ 2!
    let Xset : Finset (Fin 13) := Finset.univ.image x
    have hXset_card : Xset.card = 4 := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    have hXset_sub_B4 : Xset ⊆ B4 := fun z hz => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hx_B4 i
    have hB4_ge4 : 4 ≤ B4.card := hXset_card ▸ Finset.card_le_card hXset_sub_B4
    have hB4_le5 : B4.card ≤ 5 := hle5 B4 (Finset.mem_filter.mp hB4L3).1
    have hdx_eq2 : ∀ i : Fin 4, (L3.filter fun B => x i ∈ B).card = 2 := by
      intro i
      have hle := hother_le2 (x i) (hx_ne_vstar i)
      have hge : 2 ≤ (L3.filter fun B => x i ∈ B).card := by
        have hsub : ({f i, B4} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => x i ∈ B := by
          intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hfL3 i, hx_f i⟩
          · exact Finset.mem_filter.mpr ⟨hB4L3, hx_B4 i⟩
        exact (Finset.card_pair (hf_ne_B4 i)).symm ▸ Finset.card_le_card hsub
      omega
    have hrest_le1 : ∀ v : Fin 13, v ≠ vstar → v ∉ Xset → (L3.filter fun B => v ∈ B).card ≤ 1 := by
      intro v hne hvnotX
      by_cases hvU : v ∈ U
      · let S5 := insert vstar Xset
        have hS5_sub : S5 ⊆ U := Finset.insert_subset hvstarU
          (fun z hz => Finset.mem_biUnion.mpr ⟨B4, hB4L3, hXset_sub_B4 hz⟩)
        have hsum_S5 : ∑ u ∈ S5, ((L3.filter fun B => u ∈ B).card - 1) = 7 := by
          have hvnot : vstar ∉ Xset := fun h => hvstar_notB4 (hXset_sub_B4 h)
          rw [Finset.sum_insert hvnot, hdv4]
          have hXsum : ∑ u ∈ Xset, ((L3.filter fun B => u ∈ B).card - 1) = 4 := by
            rw [Finset.sum_image (fun i _ j _ h => hx_inj h)]
            calc ∑ i : Fin 4, ((L3.filter fun B => x i ∈ B).card - 1) = ∑ _i : Fin 4, 1 :=
                  Finset.sum_congr rfl fun i _ => by rw [hdx_eq2 i]
              _ = 4 := by simp
          omega
        have hsplit := Finset.sum_sdiff hS5_sub (f := fun u => (L3.filter fun B => u ∈ B).card - 1)
        have hv_in : v ∈ U \ S5 := Finset.mem_sdiff.mpr ⟨hvU, by simp [S5, hne, hvnotX]⟩
        have hv_le := Finset.single_le_sum (f := fun u => (L3.filter fun B => u ∈ B).card - 1)
          (fun _ _ => Nat.zero_le _) hv_in
        omega
      · have h0 : (L3.filter fun B => v ∈ B).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro B hBL3 hvB; exact hvU (Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩)
        omega
    -- Sum of sizes of f 0..f 3 plus B4 is 19
    have hfsum19 : (f 0).card + (f 1).card + (f 2).card + (f 3).card + B4.card = 19 := by
      have hL3u : L3 = F ∪ {B4} := by
        ext X; simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hX; by_cases hXF : X ∈ F
          · exact Or.inl hXF
          · right; have hm : X ∈ L3 \ F := Finset.mem_sdiff.mpr ⟨hX, hXF⟩
            rwa [hB4eq, Finset.mem_singleton] at hm
        · rintro (hXF | rfl)
          · exact hFL3 hXF
          · exact hB4L3
      have hsumF : ∑ B ∈ F, B.card = (f 0).card + (f 1).card + (f 2).card + (f 3).card := by
        rw [← hf_img, Finset.sum_image (fun i _ j _ h => hf_inj h), Fin.sum_univ_four]
      rw [hL3u, Finset.sum_union (Finset.disjoint_singleton_right.mpr hB4notF), Finset.sum_singleton, hsumF] at hsum19_eq
      exact hsum19_eq
    have hf_bnds : (f 0).card ≤ 5 ∧ 3 ≤ (f 3).card ∧ (f 3).card ≤ (f 2).card ∧
        (f 2).card ≤ (f 1).card ∧ (f 1).card ≤ (f 0).card :=
      ⟨hle5 (f 0) (Finset.mem_filter.mp (hfL3 0)).1, (Finset.mem_filter.mp (hfL3 3)).2,
       hf_desc 2 3 (by decide), hf_desc 1 2 (by decide), hf_desc 0 1 (by decide)⟩
    have hno55 : (if (f 0).card = 5 then 1 else 0) + (if (f 1).card = 5 then 1 else 0) +
        (if (f 2).card = 5 then 1 else 0) + (if (f 3).card = 5 then 1 else 0) +
        (if B4.card = 5 then 1 else 0) ≤ 1 := by
      have hL3u : L3 = F ∪ {B4} := by
        ext X; simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hX; by_cases hXF : X ∈ F
          · exact Or.inl hXF
          · right; have hm : X ∈ L3 \ F := Finset.mem_sdiff.mpr ⟨hX, hXF⟩
            rwa [hB4eq, Finset.mem_singleton] at hm
        · rintro (hXF | rfl)
          · exact hFL3 hXF
          · exact hB4L3
      have hcnt : (L3.filter fun B => B.card = 5).card = ∑ B ∈ L3, (if B.card = 5 then 1 else 0) := by
        rw [Finset.sum_boole]; simp
      have hsum5 : ∑ B ∈ L3, (if B.card = 5 then 1 else 0) =
          (if (f 0).card = 5 then 1 else 0) + (if (f 1).card = 5 then 1 else 0) +
          (if (f 2).card = 5 then 1 else 0) + (if (f 3).card = 5 then 1 else 0) +
          (if B4.card = 5 then 1 else 0) := by
        rw [hL3u, Finset.sum_union (Finset.disjoint_singleton_right.mpr hB4notF), Finset.sum_singleton,
            ← hf_img, Finset.sum_image (fun i _ j _ h => hf_inj h), Fin.sum_univ_four]
      omega
    -- Common disjointness helpers for the 10-part / 11-part partition!
    let R : Fin 4 → Finset (Fin 13) := fun i => ((f i).erase vstar).erase (x i)
    have hR_notX : ∀ i : Fin 4, Disjoint (R i) Xset := by
      intro i; rw [Finset.disjoint_left]; intro v hvR hvX
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvX
      have hvn : x j ≠ x i := (Finset.mem_erase.mp hvR).1
      have hvf : x j ∈ f i := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR).2).2
      have hji : j ≠ i := fun h => hvn (by rw [h])
      have h3 : 3 ≤ (L3.filter fun B => x j ∈ B).card := by
        have hsub : ({f i, f j, B4} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => x j ∈ B := by
          intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hfL3 i, hvf⟩
          · exact Finset.mem_filter.mpr ⟨hfL3 j, hx_f j⟩
          · exact Finset.mem_filter.mpr ⟨hB4L3, hx_B4 j⟩
        have hc : ({f i, f j, B4} : Finset (Finset (Fin 13))).card = 3 := by
          have hfj : f i ≠ f j := fun h => hji (hf_inj h).symm
          rw [Finset.card_insert_of_notMem (by simp [hfj, hf_ne_B4 i]),
              Finset.card_pair (hf_ne_B4 j)]
        exact hc ▸ Finset.card_le_card hsub
      have := hdx_eq2 j; omega
    have hR_disj_R : ∀ i j : Fin 4, i ≠ j → Disjoint (R i) (R j) := by
      intro i j hij; rw [Finset.disjoint_left]; intro v hvi hvj
      have hvv : v ≠ vstar := (Finset.mem_erase.mp (Finset.mem_erase.mp hvi).2).1
      have hvnotX : v ∉ Xset := Finset.disjoint_left.mp (hR_notX i) hvi
      have h2 : 2 ≤ (L3.filter fun B => v ∈ B).card := by
        have hsub : ({f i, f j} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => v ∈ B := by
          intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hfL3 i, (Finset.mem_erase.mp (Finset.mem_erase.mp hvi).2).2⟩
          · exact Finset.mem_filter.mpr ⟨hfL3 j, (Finset.mem_erase.mp (Finset.mem_erase.mp hvj).2).2⟩
        exact (Finset.card_pair (fun h => hij (hf_inj h))).symm ▸ Finset.card_le_card hsub
      have := hrest_le1 v hvv hvnotX; omega
    have hR_disj_B4 : ∀ i : Fin 4, Disjoint (R i) (B4 \ Xset) := by
      intro i; rw [Finset.disjoint_left]; intro v hvi hvB
      have hvv : v ≠ vstar := (Finset.mem_erase.mp (Finset.mem_erase.mp hvi).2).1
      have hvnotX : v ∉ Xset := (Finset.mem_sdiff.mp hvB).2
      have h2 : 2 ≤ (L3.filter fun B => v ∈ B).card := by
        have hsub : ({f i, B4} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => v ∈ B := by
          intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hfL3 i, (Finset.mem_erase.mp (Finset.mem_erase.mp hvi).2).2⟩
          · exact Finset.mem_filter.mpr ⟨hB4L3, (Finset.mem_sdiff.mp hvB).1⟩
        exact (Finset.card_pair (hf_ne_B4 i)).symm ▸ Finset.card_le_card hsub
      have := hrest_le1 v hvv hvnotX; omega
    have hR_card : ∀ i : Fin 4, (R i).card = (f i).card - 2 := fun i => by
      dsimp only [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx_ne_vstar i, hx_f i⟩),
          Finset.card_erase_of_mem (hfvstar i)]; omega
    have hR_sub_U : ∀ i : Fin 4, R i ⊆ U := fun i v hv =>
      Finset.mem_biUnion.mpr ⟨f i, hfL3 i, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2⟩
    have hx_in_U : ∀ i : Fin 4, x i ∈ U := fun i => Finset.mem_biUnion.mpr ⟨B4, hB4L3, hx_B4 i⟩
    have hf_recon : ∀ i : Fin 4, ({vstar} : Finset (Fin 13)) ∪ {x i} ∪ R i = f i := by
      intro i; ext z; simp only [R, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ((rfl | rfl) | ⟨_, _, hz⟩)
        · exact hfvstar i
        · exact hx_f i
        · exact hz
      · intro hz
        by_cases h1 : z = vstar; · exact Or.inl (Or.inl h1)
        by_cases h2 : z = x i; · exact Or.inl (Or.inr h2)
        exact Or.inr ⟨h2, h1, hz⟩
    let Cone := (Finset.univ : Finset (Fin 13)) \ U
    have hCone1 : Cone.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU12_eq]
    have hL3_list : L3 = {f 0, f 1, f 2, f 3, B4} := by
      ext X; constructor
      · intro hX
        by_cases hXF : X ∈ F
        · rw [← hf_img] at hXF; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXF
          fin_cases i <;> simp
        · have hm : X ∈ L3 \ F := Finset.mem_sdiff.mpr ⟨hX, hXF⟩
          rw [hB4eq, Finset.mem_singleton] at hm; simp [hm]
      · intro hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl | rfl
        · exact hfL3 0
        · exact hfL3 1
        · exact hfL3 2
        · exact hfL3 3
        · exact hB4L3
    -- Now split into the EXACT 3 cases: B4.card = 5 (c5), B4.card = 4 ∧ (f 0).card = 5 (c6), B4.card = 4 ∧ (f 0).card = 4 (c7)!
    by_cases hB4_5 : B4.card = 5
    · -- c5: |B4| = 5, f sizes = (4, 4, 3, 3)
      have hcs : (f 0).card = 4 ∧ (f 1).card = 4 ∧ (f 2).card = 3 ∧ (f 3).card = 3 := by
        split_ifs at hno55 <;> omega
      let P : Fin 11 → Finset (Fin 13)
        | 0 => {vstar}
        | 1 => {x 0} | 2 => R 0
        | 3 => {x 1} | 4 => R 1
        | 5 => {x 2} | 6 => R 2
        | 7 => {x 3} | 8 => R 3
        | 9 => B4 \ Xset
        | 10 => Cone
      let Q : Fin 11 → Finset (Fin 13)
        | 0 => {12}
        | 1 => {0} | 2 => {1, 2}
        | 3 => {3} | 4 => {4, 5}
        | 5 => {6} | 6 => {7}
        | 7 => {8} | 8 => {9}
        | 9 => {10}
        | 10 => {11}
      have hPdisj : ∀ i j : Fin 11, i ≠ j → Disjoint (P i) (P j) := by
        let tag : Fin 13 → Fin 11 := fun v =>
          if v = vstar then 0
          else if v = x 0 then 1 else if v ∈ R 0 then 2
          else if v = x 1 then 3 else if v ∈ R 1 then 4
          else if v = x 2 then 5 else if v ∈ R 2 then 6
          else if v = x 3 then 7 else if v ∈ R 3 then 8
          else if v ∈ B4 \ Xset then 9 else 10
        have hxne : ∀ a b : Fin 4, a ≠ b → x a ≠ x b := fun a b hab h => hab (hx_inj h)
        have hxnotR : ∀ a b : Fin 4, x a ∉ R b := fun a b h =>
          Finset.disjoint_left.mp (hR_notX b) h (Finset.mem_image_of_mem x (Finset.mem_univ a))
        have hRne_v : ∀ a : Fin 4, ∀ v ∈ R a, v ≠ vstar := fun a v hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hRne_x : ∀ a b : Fin 4, ∀ v ∈ R a, v ≠ x b := fun a b v hv h => hxnotR b a (h ▸ hv)
        refine pairwise_disjoint_of_tag P tag fun i v hv => ?_
        fin_cases i <;> dsimp only [P, tag] at hv ⊢
        · rw [Finset.mem_singleton.mp hv, if_pos rfl]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 0), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 0 v hv), if_neg (hRne_x 0 0 v hv), if_pos hv]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 1), if_neg (hxne 1 0 (by decide)), if_neg (hxnotR 1 0), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 1 v hv), if_neg (hRne_x 1 0 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 1 0 (by decide)) hv),
              if_neg (hRne_x 1 1 v hv), if_pos hv]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 2), if_neg (hxne 2 0 (by decide)), if_neg (hxnotR 2 0),
              if_neg (hxne 2 1 (by decide)), if_neg (hxnotR 2 1), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 2 v hv), if_neg (hRne_x 2 0 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 2 0 (by decide)) hv),
              if_neg (hRne_x 2 1 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 2 1 (by decide)) hv),
              if_neg (hRne_x 2 2 v hv), if_pos hv]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 3), if_neg (hxne 3 0 (by decide)), if_neg (hxnotR 3 0),
              if_neg (hxne 3 1 (by decide)), if_neg (hxnotR 3 1), if_neg (hxne 3 2 (by decide)), if_neg (hxnotR 3 2), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 3 v hv), if_neg (hRne_x 3 0 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 3 0 (by decide)) hv),
              if_neg (hRne_x 3 1 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 3 1 (by decide)) hv),
              if_neg (hRne_x 3 2 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 3 2 (by decide)) hv),
              if_neg (hRne_x 3 3 v hv), if_pos hv]; rfl
        · have hvB4 : v ∈ B4 := (Finset.mem_sdiff.mp hv).1
          have hvNotX : v ∉ Xset := (Finset.mem_sdiff.mp hv).2
          have hvv : v ≠ vstar := fun h => hvstar_notB4 (h ▸ hvB4)
          have hnx : ∀ a : Fin 4, v ≠ x a := fun a h => hvNotX (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ a))
          have hnR : ∀ a : Fin 4, v ∉ R a := fun a h => Finset.disjoint_left.mp (hR_disj_B4 a) h hv
          rw [if_neg hvv, if_neg (hnx 0), if_neg (hnR 0), if_neg (hnx 1), if_neg (hnR 1),
              if_neg (hnx 2), if_neg (hnR 2), if_neg (hnx 3), if_neg (hnR 3), if_pos hv]; rfl
        · have hvNotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
          have hvv : v ≠ vstar := fun h => hvNotU (h ▸ hvstarU)
          have hnx : ∀ a : Fin 4, v ≠ x a := fun a h => hvNotU (h ▸ hx_in_U a)
          have hnR : ∀ a : Fin 4, v ∉ R a := fun a h => hvNotU (hR_sub_U a h)
          have hnB : v ∉ B4 \ Xset := fun h => hvNotU (Finset.mem_biUnion.mpr ⟨B4, hB4L3, (Finset.mem_sdiff.mp h).1⟩)
          rw [if_neg hvv, if_neg (hnx 0), if_neg (hnR 0), if_neg (hnx 1), if_neg (hnR 1),
              if_neg (hnx 2), if_neg (hnR 2), if_neg (hnx 3), if_neg (hnR 3), if_neg hnB]; rfl
      have hPcard : ∀ i : Fin 11, (P i).card = (Q i).card := by
        intro i; fin_cases i <;> dsimp only [P, Q]
        · simp
        · simp
        · rw [hR_card 0, hcs.1]; decide
        · simp
        · rw [hR_card 1, hcs.2.1]; decide
        · simp
        · rw [hR_card 2, hcs.2.2.1]; decide
        · simp
        · rw [hR_card 3, hcs.2.2.2]; decide
        · rw [Finset.card_sdiff_of_subset hXset_sub_B4, hB4_5, hXset_card]; decide
        · rw [hCone1]; decide
      have hQdisj : ∀ i j : Fin 11, i ≠ j → Disjoint (Q i) (Q j) := by decide
      have hQuni : (Finset.univ : Finset (Fin 11)).biUnion Q = Finset.univ := by decide
      have hPuni : (Finset.univ : Finset (Fin 11)).biUnion P = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij), Finset.card_univ, Fintype.card_fin]
        have hsumQ : ∑ i : Fin 11, (Q i).card = 13 := by decide
        rw [Finset.sum_congr rfl fun i _ => hPcard i, hsumQ]
      obtain ⟨e, he⟩ := exists_equiv_of_partitions P Q hPdisj hPuni hQdisj hQuni hPcard
      refine color_of_checkCanon L hsize hlin hcov (by omega) E19H3Canon.c5_blks E19H3Canon.c5_cols
        E19H3Canon.c5_Ms E19H3Canon.c5_ok e ?_
      have hmf : ∀ (idx : Fin 4) (xi ri : Fin 11), P xi = {x idx} → P ri = R idx →
          (f idx).map e.toEmbedding = Q 0 ∪ Q xi ∪ Q ri := by
        intro idx xi ri hxi hri
        rw [← hf_recon idx, Finset.map_union, Finset.map_union, ← hxi, ← hri]
        exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (he 0) (he xi)) (he ri)
      have hm0 : (f 0).map e.toEmbedding = E19H3Canon.c5_blks 0 := by rw [hmf 0 1 2 rfl rfl]; decide
      have hm1 : (f 1).map e.toEmbedding = E19H3Canon.c5_blks 1 := by rw [hmf 1 3 4 rfl rfl]; decide
      have hm2 : (f 2).map e.toEmbedding = E19H3Canon.c5_blks 2 := by rw [hmf 2 5 6 rfl rfl]; decide
      have hm3 : (f 3).map e.toEmbedding = E19H3Canon.c5_blks 3 := by rw [hmf 3 7 8 rfl rfl]; decide
      have hm4 : B4.map e.toEmbedding = E19H3Canon.c5_blks 4 := by
        have hB4u : ({x 0} : Finset (Fin 13)) ∪ {x 1} ∪ {x 2} ∪ {x 3} ∪ (B4 \ Xset) = B4 := by
          ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Xset, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ((((rfl | rfl) | rfl) | rfl) | ⟨hz, _⟩)
            · exact hx_B4 0
            · exact hx_B4 1
            · exact hx_B4 2
            · exact hx_B4 3
            · exact hz
          · intro hz
            by_cases h : ∃ i : Fin 4, x i = z
            · obtain ⟨i, rfl⟩ := h; fin_cases i <;> simp
            · exact Or.inr ⟨hz, h⟩
        rw [← hB4u, Finset.map_union, Finset.map_union, Finset.map_union, Finset.map_union]
        have e1 := he 1; have e3 := he 3; have e5 := he 5; have e7 := he 7; have e9 := he 9
        dsimp only [P] at e1 e3 e5 e7 e9
        rw [e1, e3, e5, e7, e9]; decide
      change L3.image (fun B => B.map e.toEmbedding) = Finset.univ.image E19H3Canon.c5_blks
      rw [hL3_list]
      ext X; simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, hm0, hm1, hm2, hm3, hm4]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp
    · -- B4.card = 4 -> B4 = Xset! Two subcases: (f 0).card = 5 (c6) vs (f 0).card = 4 (c7)!
      have hB4_4 : B4.card = 4 := by omega
      have hB4_eq_X : B4 = Xset := (Finset.eq_of_subset_of_card_le hXset_sub_B4 (by omega)).symm
      let P : Fin 10 → Finset (Fin 13)
        | 0 => {vstar}
        | 1 => {x 0} | 2 => R 0
        | 3 => {x 1} | 4 => R 1
        | 5 => {x 2} | 6 => R 2
        | 7 => {x 3} | 8 => R 3
        | 9 => Cone
      have hPdisj : ∀ i j : Fin 10, i ≠ j → Disjoint (P i) (P j) := by
        let tag : Fin 13 → Fin 10 := fun v =>
          if v = vstar then 0
          else if v = x 0 then 1 else if v ∈ R 0 then 2
          else if v = x 1 then 3 else if v ∈ R 1 then 4
          else if v = x 2 then 5 else if v ∈ R 2 then 6
          else if v = x 3 then 7 else if v ∈ R 3 then 8 else 9
        have hxne : ∀ a b : Fin 4, a ≠ b → x a ≠ x b := fun a b hab h => hab (hx_inj h)
        have hxnotR : ∀ a b : Fin 4, x a ∉ R b := fun a b h =>
          Finset.disjoint_left.mp (hR_notX b) h (Finset.mem_image_of_mem x (Finset.mem_univ a))
        have hRne_v : ∀ a : Fin 4, ∀ v ∈ R a, v ≠ vstar := fun a v hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hRne_x : ∀ a b : Fin 4, ∀ v ∈ R a, v ≠ x b := fun a b v hv h => hxnotR b a (h ▸ hv)
        refine pairwise_disjoint_of_tag P tag fun i v hv => ?_
        fin_cases i <;> dsimp only [P, tag] at hv ⊢
        · rw [Finset.mem_singleton.mp hv, if_pos rfl]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 0), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 0 v hv), if_neg (hRne_x 0 0 v hv), if_pos hv]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 1), if_neg (hxne 1 0 (by decide)), if_neg (hxnotR 1 0), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 1 v hv), if_neg (hRne_x 1 0 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 1 0 (by decide)) hv),
              if_neg (hRne_x 1 1 v hv), if_pos hv]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 2), if_neg (hxne 2 0 (by decide)), if_neg (hxnotR 2 0),
              if_neg (hxne 2 1 (by decide)), if_neg (hxnotR 2 1), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 2 v hv), if_neg (hRne_x 2 0 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 2 0 (by decide)) hv),
              if_neg (hRne_x 2 1 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 2 1 (by decide)) hv),
              if_neg (hRne_x 2 2 v hv), if_pos hv]; rfl
        · rw [Finset.mem_singleton.mp hv, if_neg (hx_ne_vstar 3), if_neg (hxne 3 0 (by decide)), if_neg (hxnotR 3 0),
              if_neg (hxne 3 1 (by decide)), if_neg (hxnotR 3 1), if_neg (hxne 3 2 (by decide)), if_neg (hxnotR 3 2), if_pos rfl]; rfl
        · rw [if_neg (hRne_v 3 v hv), if_neg (hRne_x 3 0 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 3 0 (by decide)) hv),
              if_neg (hRne_x 3 1 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 3 1 (by decide)) hv),
              if_neg (hRne_x 3 2 v hv), if_neg (Finset.disjoint_left.mp (hR_disj_R 3 2 (by decide)) hv),
              if_neg (hRne_x 3 3 v hv), if_pos hv]; rfl
        · have hvNotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
          have hvv : v ≠ vstar := fun h => hvNotU (h ▸ hvstarU)
          have hnx : ∀ a : Fin 4, v ≠ x a := fun a h => hvNotU (h ▸ hx_in_U a)
          have hnR : ∀ a : Fin 4, v ∉ R a := fun a h => hvNotU (hR_sub_U a h)
          rw [if_neg hvv, if_neg (hnx 0), if_neg (hnR 0), if_neg (hnx 1), if_neg (hnR 1),
              if_neg (hnx 2), if_neg (hnR 2), if_neg (hnx 3), if_neg (hnR 3)]; rfl
      have hB4u4 : ({x 0} : Finset (Fin 13)) ∪ {x 1} ∪ {x 2} ∪ {x 3} = B4 := by
        rw [hB4_eq_X]; ext z
        simp only [Finset.mem_union, Finset.mem_singleton, Xset, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (((rfl | rfl) | rfl) | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      by_cases hf0_5 : (f 0).card = 5
      · -- c6: |B4| = 4, f sizes = (5, 4, 3, 3)
        have hcs : (f 1).card = 4 ∧ (f 2).card = 3 ∧ (f 3).card = 3 := by
          split_ifs at hno55 <;> omega
        let Q : Fin 10 → Finset (Fin 13)
          | 0 => {12}
          | 1 => {0} | 2 => {1, 2, 10}
          | 3 => {3} | 4 => {4, 5}
          | 5 => {6} | 6 => {7}
          | 7 => {8} | 8 => {9}
          | 9 => {11}
        have hPcard : ∀ i : Fin 10, (P i).card = (Q i).card := by
          intro i; fin_cases i <;> dsimp only [P, Q]
          · simp
          · simp
          · rw [hR_card 0, hf0_5]; decide
          · simp
          · rw [hR_card 1, hcs.1]; decide
          · simp
          · rw [hR_card 2, hcs.2.1]; decide
          · simp
          · rw [hR_card 3, hcs.2.2]; decide
          · rw [hCone1]; decide
        have hQdisj : ∀ i j : Fin 10, i ≠ j → Disjoint (Q i) (Q j) := by decide
        have hQuni : (Finset.univ : Finset (Fin 10)).biUnion Q = Finset.univ := by decide
        have hPuni : (Finset.univ : Finset (Fin 10)).biUnion P = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij), Finset.card_univ, Fintype.card_fin]
          have hsumQ : ∑ i : Fin 10, (Q i).card = 13 := by decide
          rw [Finset.sum_congr rfl fun i _ => hPcard i, hsumQ]
        obtain ⟨e, he⟩ := exists_equiv_of_partitions P Q hPdisj hPuni hQdisj hQuni hPcard
        refine color_of_checkCanon L hsize hlin hcov (by omega) E19H3Canon.c6_blks E19H3Canon.c6_cols
          E19H3Canon.c6_Ms E19H3Canon.c6_ok e ?_
        have hmf : ∀ (idx : Fin 4) (xi ri : Fin 10), P xi = {x idx} → P ri = R idx →
            (f idx).map e.toEmbedding = Q 0 ∪ Q xi ∪ Q ri := by
          intro idx xi ri hxi hri
          rw [← hf_recon idx, Finset.map_union, Finset.map_union, ← hxi, ← hri]
          exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (he 0) (he xi)) (he ri)
        have hm0 : (f 0).map e.toEmbedding = E19H3Canon.c6_blks 0 := by rw [hmf 0 1 2 rfl rfl]; decide
        have hm1 : (f 1).map e.toEmbedding = E19H3Canon.c6_blks 1 := by rw [hmf 1 3 4 rfl rfl]; decide
        have hm2 : (f 2).map e.toEmbedding = E19H3Canon.c6_blks 2 := by rw [hmf 2 5 6 rfl rfl]; decide
        have hm3 : (f 3).map e.toEmbedding = E19H3Canon.c6_blks 3 := by rw [hmf 3 7 8 rfl rfl]; decide
        have hm4 : B4.map e.toEmbedding = E19H3Canon.c6_blks 4 := by
          rw [← hB4u4, Finset.map_union, Finset.map_union, Finset.map_union]
          have e1 := he 1; have e3 := he 3; have e5 := he 5; have e7 := he 7
          dsimp only [P] at e1 e3 e5 e7
          rw [e1, e3, e5, e7]; decide
        change L3.image (fun B => B.map e.toEmbedding) = Finset.univ.image E19H3Canon.c6_blks
        rw [hL3_list]
        ext X; simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and, hm0, hm1, hm2, hm3, hm4]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      · -- c7: |B4| = 4, f sizes = (4, 4, 4, 3)
        have hcs : (f 0).card = 4 ∧ (f 1).card = 4 ∧ (f 2).card = 4 ∧ (f 3).card = 3 := by omega
        let Q : Fin 10 → Finset (Fin 13)
          | 0 => {12}
          | 1 => {0} | 2 => {1, 2}
          | 3 => {3} | 4 => {4, 5}
          | 5 => {6} | 6 => {7, 10}
          | 7 => {8} | 8 => {9}
          | 9 => {11}
        have hPcard : ∀ i : Fin 10, (P i).card = (Q i).card := by
          intro i; fin_cases i <;> dsimp only [P, Q]
          · simp
          · simp
          · rw [hR_card 0, hcs.1]; decide
          · simp
          · rw [hR_card 1, hcs.2.1]; decide
          · simp
          · rw [hR_card 2, hcs.2.2.1]; decide
          · simp
          · rw [hR_card 3, hcs.2.2.2]; decide
          · rw [hCone1]; decide
        have hQdisj : ∀ i j : Fin 10, i ≠ j → Disjoint (Q i) (Q j) := by decide
        have hQuni : (Finset.univ : Finset (Fin 10)).biUnion Q = Finset.univ := by decide
        have hPuni : (Finset.univ : Finset (Fin 10)).biUnion P = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij), Finset.card_univ, Fintype.card_fin]
          have hsumQ : ∑ i : Fin 10, (Q i).card = 13 := by decide
          rw [Finset.sum_congr rfl fun i _ => hPcard i, hsumQ]
        obtain ⟨e, he⟩ := exists_equiv_of_partitions P Q hPdisj hPuni hQdisj hQuni hPcard
        refine color_of_checkCanon L hsize hlin hcov (by omega) E19H3Canon.c7_blks E19H3Canon.c7_cols
          E19H3Canon.c7_Ms E19H3Canon.c7_ok e ?_
        have hmf : ∀ (idx : Fin 4) (xi ri : Fin 10), P xi = {x idx} → P ri = R idx →
            (f idx).map e.toEmbedding = Q 0 ∪ Q xi ∪ Q ri := by
          intro idx xi ri hxi hri
          rw [← hf_recon idx, Finset.map_union, Finset.map_union, ← hxi, ← hri]
          exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (he 0) (he xi)) (he ri)
        have hm0 : (f 0).map e.toEmbedding = E19H3Canon.c7_blks 0 := by rw [hmf 0 1 2 rfl rfl]; decide
        have hm1 : (f 1).map e.toEmbedding = E19H3Canon.c7_blks 1 := by rw [hmf 1 3 4 rfl rfl]; decide
        have hm2 : (f 2).map e.toEmbedding = E19H3Canon.c7_blks 2 := by rw [hmf 2 5 6 rfl rfl]; decide
        have hm3 : (f 3).map e.toEmbedding = E19H3Canon.c7_blks 3 := by rw [hmf 3 7 8 rfl rfl]; decide
        have hm4 : B4.map e.toEmbedding = E19H3Canon.c7_blks 4 := by
          rw [← hB4u4, Finset.map_union, Finset.map_union, Finset.map_union]
          have e1 := he 1; have e3 := he 3; have e5 := he 5; have e7 := he 7
          dsimp only [P] at e1 e3 e5 e7
          rw [e1, e3, e5, e7]; decide
        change L3.image (fun B => B.map e.toEmbedding) = Finset.univ.image E19H3Canon.c7_blks
        rw [hL3_list]
        ext X; simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and, hm0, hm1, hm2, hm3, hm4]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp

end E19H3Proof

end

/- ## Section 4: Main Solution for `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3` -/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro L hsize hlin hcov _ h55 hm4 hm5 hU12 _ _ _
  set L3 := L.filter fun b => 3 ≤ b.card
  -- Branch 1: Large block (m + 1 ≤ |B0|) -> color_of_large_block!
  by_cases hbig : ∃ B0 ∈ L3, L3.card + 1 ≤ B0.card
  · exact E19H3Proof.color_of_large_block L hsize hlin hcov hm5 (Nat.le_of_succ_le hU12) hbig
  · push Not at hbig
    have hle5 : ∀ b ∈ L, b.card ≤ 5 := by
      intro b hbL
      by_cases h3 : 3 ≤ b.card
      · have := hbig b (Finset.mem_filter.mpr ⟨hbL, h3⟩); omega
      · omega
    have hm4_le4 : L3.card = 4 → ∀ B ∈ L3, B.card ≤ 4 := by
      intro h4 B hBL3; have := hbig B hBL3; omega
    have hsum19 : ∑ B ∈ L3, B.card ≤ 19 :=
      E19H3Proof.sum_card_L3_le_19 L hsize hlin hcov hle5 h55 hm5
    -- Branch 2 & 3 vs Branch 4 & 5: either 3-colorable OR contains a K_4!
    rcases E19H3Proof.exists_k4_or_three_colorable L3 hm4 hm5 with ⟨colL, hcolL⟩ | ⟨F, hFL3, hFcard, hFclique⟩
    · exact E19H3Proof.color_of_three_coloring L hsize hlin hcov hsum19 hU12 colL hcolL
    · -- Has a K_4 F ⊆ L3! Check if L3 is a K_5 (when m = 5) or 4-colorable!
      by_cases h5disj : ∀ B5 ∈ L3 \ F, ∃ Ba ∈ F, Disjoint Ba B5
      · by_cases h33333 : L3.card = 5 ∧ ∑ B ∈ L3, B.card = 15
        · exact E19H3Proof.color_of_33333_k4 L hsize hlin hcov h33333.1 h33333.2 hU12 F hFL3 hFcard hFclique
        · have hnot33 : L3.card = 5 → 16 ≤ ∑ B ∈ L3, B.card := by
            intro h5
            have hge15 : 15 ≤ ∑ B ∈ L3, B.card := by
              calc 15 = ∑ _B ∈ L3, 3 := by rw [Finset.sum_const, smul_eq_mul, h5]
                _ ≤ ∑ B ∈ L3, B.card := Finset.sum_le_sum fun B hB => (Finset.mem_filter.mp hB).2
            omega
          exact E19H3Proof.color_of_four_coloring_k4 L hsize hlin hcov hle5 h55 hm5 hU12
            F hFL3 hFcard hFclique hnot33 hm4_le4 h5disj
      · -- Not 4-colorable: some B5 ∈ L3 \ F meets EVERY Ba ∈ F -> L3 is a K_5!
        push Not at h5disj
        obtain ⟨B5, hB5mem, hB5meet⟩ := h5disj
        have hm5_eq : L3.card = 5 := by
          have hpos : 0 < (L3 \ F).card := Finset.card_pos.mpr ⟨B5, hB5mem⟩
          rw [Finset.card_sdiff_of_subset hFL3, hFcard] at hpos; omega
        have hdiff1 : (L3 \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFL3, hm5_eq, hFcard]
        have hB5eq : L3 \ F = {B5} := (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr hB5mem) (by rw [Finset.card_singleton, hdiff1])).symm
        have hk5 : ∀ A ∈ L3, ∀ B ∈ L3, A ≠ B → (A ∩ B).Nonempty := by
          intro A hAL B hBL hne
          by_cases hAF : A ∈ F <;> by_cases hBF : B ∈ F
          · exact hFclique A hAF B hBF hne
          · have hB5' : B = B5 := Finset.mem_singleton.mp (hB5eq ▸ Finset.mem_sdiff.mpr ⟨hBL, hBF⟩)
            subst hB5'; exact Finset.not_disjoint_iff_nonempty_inter.mp (hB5meet A hAF)
          · have hA5' : A = B5 := Finset.mem_singleton.mp (hB5eq ▸ Finset.mem_sdiff.mpr ⟨hAL, hAF⟩)
            subst hA5'; rw [Finset.inter_comm]
            exact Finset.not_disjoint_iff_nonempty_inter.mp (hB5meet B hBF)
          · have hA5' : A = B5 := Finset.mem_singleton.mp (hB5eq ▸ Finset.mem_sdiff.mpr ⟨hAL, hAF⟩)
            have hB5' : B = B5 := Finset.mem_singleton.mp (hB5eq ▸ Finset.mem_sdiff.mpr ⟨hBL, hBF⟩)
            exact (hne (hA5'.trans hB5'.symm)).elim
        exact E19H3Proof.color_of_k5 L hsize hlin hcov hle5 h55 hm5_eq hU12 hk5
