import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-!
# Reduction `R1` of `Erdos19.erdos_19.R2.H2.R1.H2`

Separates the dense large-block core according to the local degree of blocks in
the large-block intersection graph. If every large block meets fewer than `n`
other large blocks, descending-size greedy coloring colors the large blocks.
The extension problem is then peeled to a critical core: cores admitting a
Match-Absorb-Fournier witness are closed by the generalized Fournier machinery
ported from the accepted R1 development, while the remaining hypotheses isolate
(1) critical NoMAF cores and (2) high-intersection-degree large-block cores.
-/

section

open Finset
open scoped Classical

namespace E19Fournier

open Finset Classical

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

end E19Fournier

namespace E19H4Core

open Finset
open scoped Classical

/-- Extract a maximal peeled critical core `M` with `S ⊆ M ⊆ L` such that every block in `M`
meets at least `n` other blocks in `M`, and any proper `n`-coloring of `M` lifts greedily to `L`. -/
theorem exists_maximal_peeled_core
    {n : ℕ} (L S : Finset (Finset (Fin n))) (hSL : S ⊆ L)
    (hSdeg : ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) :
    ∃ M ⊆ L, S ⊆ M ∧
      (∀ a ∈ M, n ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ((∃ c : M → Fin n, ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
       (∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)) := by
  suffices h : ∀ k (T : Finset (Finset (Fin n))),
      S ⊆ T → T ⊆ L → (T \ S).card = k →
      ∃ M ⊆ T, S ⊆ M ∧
        (∀ a ∈ M, n ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
        ((∃ c : M → Fin n, ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
         (∃ c : T → Fin n, ∀ A B : T, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)) from
    h (L \ S).card L hSL (Finset.Subset.refl L) rfl
  intro k
  induction k with
  | zero =>
    intro T hST _ hk0
    have hTS : T = S := by
      apply Finset.Subset.antisymm _ hST
      intro x hx; by_contra hxS
      have hpos : 0 < (T \ S).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩
      omega
    rw [hTS]
    exact ⟨S, Finset.Subset.refl S, Finset.Subset.refl S, hSdeg, id⟩
  | succ k ih =>
    intro T hST hTL hk
    by_cases hall : ∀ a ∈ T \ S, n ≤ ((T.erase a).filter fun b => (a ∩ b).Nonempty).card
    · refine ⟨T, Finset.Subset.refl T, hST, ?_, id⟩
      intro a haT
      by_cases haS : a ∈ S
      · have hsub : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
            (T.erase a).filter (fun b => (a ∩ b).Nonempty) :=
          Finset.filter_subset_filter _ (Finset.erase_subset_erase a hST)
        exact (hSdeg a haS).trans (Finset.card_le_card hsub)
      · exact hall a (Finset.mem_sdiff.mpr ⟨haT, haS⟩)
    · push Not at hall
      obtain ⟨a, haTS, hadeg⟩ := hall
      have haT : a ∈ T := (Finset.mem_sdiff.mp haTS).1
      have haNotS : a ∉ S := (Finset.mem_sdiff.mp haTS).2
      let T' := T.erase a
      have hST' : S ⊆ T' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => haNotS (heq ▸ hx), hST hx⟩
      have hT'L : T' ⊆ L := Finset.Subset.trans (Finset.erase_subset a T) hTL
      have hsd : T' \ S = (T \ S).erase a := by
        ext x; simp only [T', Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hk' : (T' \ S).card = k := by
        rw [hsd, Finset.card_erase_of_mem haTS, hk]; rfl
      obtain ⟨M, hMT', hSM, hMdeg, hMext⟩ := ih T' hST' hT'L hk'
      refine ⟨M, Finset.Subset.trans hMT' (Finset.erase_subset a T), hSM, hMdeg, ?_⟩
      intro hcM
      obtain ⟨c', hc'⟩ := hMext hcM
      let Nbrs := T'.filter (fun b => (a ∩ b).Nonempty)
      have hNbr_lt : Nbrs.card < n := hadeg
      let used : Finset (Fin n) :=
        Nbrs.attach.image (fun b => c' ⟨b.1, (Finset.mem_filter.mp b.2).1⟩)
      have hused_lt : used.card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc used.card ≤ Nbrs.attach.card := Finset.card_image_le
          _ = Nbrs.card := Finset.card_attach
          _ < n := hNbr_lt
      obtain ⟨c0, _, hc0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let c : T → Fin n := fun x =>
        if hx : x.1 = a then c0
        else c' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
      refine ⟨c, fun A B hAB hmeet heq => ?_⟩
      dsimp only [c] at heq
      by_cases hA : A.1 = a <;> by_cases hB : B.1 = a
      · exact hAB (Subtype.ext (hA.trans hB.symm))
      · rw [dif_pos hA, dif_neg hB] at heq
        have hBT' : B.1 ∈ T' := Finset.mem_erase.mpr ⟨hB, B.2⟩
        have hmeet' : (a ∩ B.1).Nonempty := hA ▸ hmeet
        have hBN : B.1 ∈ Nbrs := Finset.mem_filter.mpr ⟨hBT', hmeet'⟩
        exact hc0_not (Finset.mem_image.mpr ⟨⟨B.1, hBN⟩, Finset.mem_attach _ _, heq.symm⟩)
      · rw [dif_neg hA, dif_pos hB] at heq
        have hAT' : A.1 ∈ T' := Finset.mem_erase.mpr ⟨hA, A.2⟩
        have hmeet' : (a ∩ A.1).Nonempty := by
          obtain ⟨z, hz⟩ := hmeet
          exact ⟨z, Finset.mem_inter.mpr ⟨hB ▸ (Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩⟩
        have hAN : A.1 ∈ Nbrs := Finset.mem_filter.mpr ⟨hAT', hmeet'⟩
        exact hc0_not (Finset.mem_image.mpr ⟨⟨A.1, hAN⟩, Finset.mem_attach _ _, heq⟩)
      · rw [dif_neg hA, dif_neg hB] at heq
        have hne' : (⟨A.1, Finset.mem_erase.mpr ⟨hA, A.2⟩⟩ : T') ≠
            ⟨B.1, Finset.mem_erase.mpr ⟨hB, B.2⟩⟩ :=
          fun h => hAB (Subtype.ext (congrArg (fun z : T' => z.1) h))
        exact hc' _ _ hne' hmeet heq

/-- **Peeled Match-Absorb-Fournier Theorem **:
Given a core `M ⊆ L`, a proper `k`-coloring `c3 : L₃ → Fin k`, and `k` 2-edge matchings
`N c ⊆ M` (each disjoint from color class `c`) leaving residual 2-edge graph `G_rem = G₂(M) \ ⋃ N`
with `Δ(G_rem) ≤ n - k` and `{v : deg_{G_rem}(v) = n - k}` acyclic, Fournier's 1973 theorem
extends `(c3, N)` to a proper `n`-edge-coloring of `M`. -/
theorem color_of_match_absorb_fournier
    {n : ℕ} (hn : 0 < n) (L M : Finset (Finset (Fin n))) (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (k : ℕ)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (N : Fin k → Finset (Finset (Fin n)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin n)),
      e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v : Fin n,
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ n)
    (hforest : ∀ B : Finset (Fin n),
      B ⊆ Finset.univ.filter (fun v =>
        k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = n) →
      B.Nonempty →
      ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ col : M → Fin n, ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  have hk_le : k ≤ n := by have := hdeg ⟨0, hn⟩; omega
  let G_rem : Finset (Finset (Fin n)) := (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  have hG_inc : ∀ v : Fin n,
      G_rem.filter (fun e => v ∈ e) =
        (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
    intro v; ext e; simp only [G_rem, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hG2 : ∀ e ∈ G_rem, e.card = 2 := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hGdeg : ∀ v : Fin n, (G_rem.filter (fun e => v ∈ e)).card ≤ n - k := by
    intro v; rw [hG_inc v]; have := hdeg v; omega
  have hGforest : ∀ B : Finset (Fin n),
      B ⊆ Finset.univ.filter (fun v => (G_rem.filter (fun e => v ∈ e)).card = n - k) →
      B.Nonempty →
      ∃ x ∈ B, (G_rem.filter (fun e => x ∈ e ∧ e ⊆ B)).card ≤ 1 := by
    intro B hB hBne
    refine hforest B (fun v hv => ?_) hBne
    have hve := (Finset.mem_filter.mp (hB hv)).2
    rw [hG_inc v] at hve
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨colR, hcolR⟩ :=
    E19Fournier.fournier_edge_coloring G_rem (n - k) hG2 hGdeg hGforest
  let col : M → Fin n := fun e =>
    if h3 : 3 ≤ e.1.card then
      ⟨(c3 ⟨e.1, Finset.mem_filter.mpr ⟨hML e.2, h3⟩⟩).1, by
        have := (c3 ⟨e.1, Finset.mem_filter.mpr ⟨hML e.2, h3⟩⟩).2; omega⟩
    else if hN : ∃ c : Fin k, e.1 ∈ N c then
      ⟨(Classical.choose hN).1, by have := (Classical.choose hN).2; omega⟩
    else
      have heG : e.1 ∈ G_rem := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨e.2, ?_⟩, ?_⟩
        · have := hsize e.1 (hML e.2); omega
        · intro hmem
          obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hmem
          exact hN ⟨c, hc⟩
      ⟨k + (colR ⟨e.1, heG⟩).1, by have := (colR ⟨e.1, heG⟩).2; omega⟩
  refine ⟨col, ?_⟩
  intro A B hne ⟨v, hvAB⟩ heq
  have hvA : v ∈ A.1 := (Finset.mem_inter.mp hvAB).1
  have hvB : v ∈ B.1 := (Finset.mem_inter.mp hvAB).2
  have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card
  · rw [dif_pos hA3] at hval
    by_cases hB3 : 3 ≤ B.1.card
    · rw [dif_pos hB3] at hval
      have hc : c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ =
          c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ := Fin.ext hval
      have hneL : (⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ : ↑(L.filter fun b => 3 ≤ b.card)) ≠
          ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ :=
        fun h => hne_val (congrArg (fun z : ↑(L.filter fun b => 3 ≤ b.card) => z.1) h)
      exact hc3 _ _ hneL ⟨v, hvAB⟩ hc
    · rw [dif_neg hB3] at hval
      by_cases hBN : ∃ c : Fin k, B.1 ∈ N c
      · rw [dif_pos hBN] at hval
        have hc : c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ = Classical.choose hBN := Fin.ext hval
        have hdisj := hNL3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ B.1
          (hc ▸ Classical.choose_spec hBN)
        exact Finset.disjoint_left.mp hdisj hvA hvB
      · rw [dif_neg hBN] at hval
        have hlt := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩).2
        dsimp at hval; omega
  · rw [dif_neg hA3] at hval
    by_cases hAN : ∃ c : Fin k, A.1 ∈ N c
    · rw [dif_pos hAN] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have hc : Classical.choose hAN = c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ := Fin.ext hval
        have hdisj := hNL3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ A.1
          (hc ▸ Classical.choose_spec hAN)
        exact Finset.disjoint_left.mp hdisj hvB hvA
      · rw [dif_neg hB3] at hval
        by_cases hBN : ∃ c : Fin k, B.1 ∈ N c
        · rw [dif_pos hBN] at hval
          have hc : Classical.choose hAN = Classical.choose hBN := Fin.ext hval
          have hdisj := hNmatch (Classical.choose hAN) A.1 (Classical.choose_spec hAN)
            B.1 (hc ▸ Classical.choose_spec hBN) hne_val
          exact Finset.disjoint_left.mp hdisj hvA hvB
        · rw [dif_neg hBN] at hval
          have hlt := (Classical.choose hAN).2
          dsimp at hval; omega
    · rw [dif_neg hAN] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have hlt := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩).2
        dsimp at hval; omega
      · rw [dif_neg hB3] at hval
        by_cases hBN : ∃ c : Fin k, B.1 ∈ N c
        · rw [dif_pos hBN] at hval
          have hlt := (Classical.choose hBN).2
          dsimp at hval; omega
        · rw [dif_neg hBN] at hval
          have hAG : A.1 ∈ G_rem := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 (hML A.2); omega⟩, ?_⟩
            intro hm; obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm; exact hAN ⟨c, hc⟩
          have hBG : B.1 ∈ G_rem := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 (hML B.2); omega⟩, ?_⟩
            intro hm; obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm; exact hBN ⟨c, hc⟩
          dsimp at hval
          have hceq : colR ⟨A.1, hAG⟩ = colR ⟨B.1, hBG⟩ := Fin.ext (by omega)
          have hneG : (⟨A.1, hAG⟩ : G_rem) ≠ ⟨B.1, hBG⟩ :=
            fun h => hne_val (congrArg (fun z : G_rem => z.1) h)
          exact hcolR ⟨A.1, hAG⟩ ⟨B.1, hBG⟩ hneG ⟨v, hvAB⟩ hceq

end E19H4Core

namespace E19Critical

open Finset

theorem point_degree_plus_excess {n : ℕ} (_hn : 0 < n)
    (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcovers : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    (L.filter fun b => v ∈ b).card +
      ∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (b.card - 2) = n - 1 := by
  let Iv := L.filter fun b => v ∈ b
  have hpart : Iv.biUnion (fun b => b.erase v) = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Iv]
    constructor
    · rintro ⟨_, _, hxv, _⟩; exact hxv
    · intro hxv
      obtain ⟨e, heL, hxe, hve⟩ := hcovers x v hxv
      exact ⟨e, ⟨heL, hve⟩, hxv, hxe⟩
  have hdisj : (Iv : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have haL : a ∈ L := (Finset.mem_filter.mp ha).1
    have hva : v ∈ a := (Finset.mem_filter.mp ha).2
    have hbL : b ∈ L := (Finset.mem_filter.mp hb).1
    have hvb : v ∈ b := (Finset.mem_filter.mp hb).2
    have hxv : x ≠ v := (Finset.mem_erase.mp hxa).1
    have hxa' : x ∈ a := (Finset.mem_erase.mp hxa).2
    have hxb' : x ∈ b := (Finset.mem_erase.mp hxb).2
    have h2 : 2 ≤ (a ∩ b).card := by
      calc 2 = ({v, x} : Finset (Fin n)).card := (Finset.card_pair hxv.symm).symm
        _ ≤ (a ∩ b).card := Finset.card_le_card (Finset.insert_subset
            (Finset.mem_inter.mpr ⟨hva, hvb⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hxa', hxb'⟩)))
    have hcap := hlin a haL b hbL hab
    omega
  have hcard : n - 1 = ∑ b ∈ Iv, (b.card - 1) := by
    calc n - 1 = (Finset.univ.erase v).card := by simp
      _ = (Iv.biUnion (fun b => b.erase v)).card := by rw [hpart]
      _ = ∑ b ∈ Iv, (b.erase v).card := Finset.card_biUnion hdisj
      _ = ∑ b ∈ Iv, (b.card - 1) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        exact Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2
  have hsplit : ∑ b ∈ Iv, (b.card - 1) = Iv.card + ∑ b ∈ Iv, (b.card - 2) := by
    have hterm : ∀ b ∈ Iv, b.card - 1 = 1 + (b.card - 2) := by
      intro b hb
      have := hsize b (Finset.mem_filter.mp hb).1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : ∑ b ∈ Iv, (b.card - 2) =
      ∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (b.card - 2) := by
    have heq : Iv.filter (fun b => 3 ≤ b.card) = L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) := by
      ext b; simp [Iv]; tauto
    rw [← heq]
    symm
    exact Finset.sum_filter_of_ne fun b _ hne => by omega
  dsimp only [Iv] at hcard hsplit hfilt
  omega

theorem block_degree_eq_sum {n : ℕ}
    (L S : Finset (Finset (Fin n))) (hSL : S ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Finset (Fin n)} (ha : a ∈ S) :
    ((S.erase a).filter fun b => (a ∩ b).Nonempty).card =
      ∑ x ∈ a, ((S.filter fun b => x ∈ b).erase a).card := by
  have hunion : (S.erase a).filter (fun b => (a ∩ b).Nonempty) =
      a.biUnion (fun x => (S.filter fun b => x ∈ b).erase a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_biUnion, Finset.Nonempty,
      Finset.mem_inter]
    constructor
    · rintro ⟨⟨hba, hbS⟩, x, hxa, hxb⟩
      exact ⟨x, hxa, hba, hbS, hxb⟩
    · rintro ⟨x, hxa, hba, hbS, hxb⟩
      exact ⟨⟨hba, hbS⟩, x, hxa, hxb⟩
  have hdisj : (a : Set (Fin n)).PairwiseDisjoint
      (fun x => (S.filter fun b => x ∈ b).erase a) := by
    intro x hx y hy hxy
    change Disjoint ((S.filter fun b => x ∈ b).erase a) ((S.filter fun b => y ∈ b).erase a)
    rw [Finset.disjoint_left]
    intro b hbx hby
    have hba : b ≠ a := (Finset.mem_erase.mp hbx).1
    have hbS : b ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hbx).2).1
    have hxb : x ∈ b := (Finset.mem_filter.mp (Finset.mem_erase.mp hbx).2).2
    have hyb : y ∈ b := (Finset.mem_filter.mp (Finset.mem_erase.mp hby).2).2
    have h2 : 2 ≤ (a ∩ b).card := by
      calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hxy).symm
        _ ≤ (a ∩ b).card := Finset.card_le_card (Finset.insert_subset
            (Finset.mem_inter.mpr ⟨hx, hxb⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hy, hyb⟩)))
    have hcap := hlin a (hSL ha) b (hSL hbS) hba.symm
    omega
  rw [hunion, Finset.card_biUnion hdisj]

/-- Fundamental critical pair-excess and slack inequality for a 2-block `{u, v} ∈ S`. -/
theorem pair_excess_and_slack {n : ℕ} (hn : 0 < n)
    (L S : Finset (Finset (Fin n))) (hSL : S ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcovers : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcrit : ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card)
    {u v : Fin n} (huv : u ≠ v) (he : ({u, v} : Finset (Fin n)) ∈ S) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ u ∈ b), (b.card - 2)) +
      (∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (b.card - 2)) +
      ((L \ S).filter fun b => u ∈ b).card +
      ((L \ S).filter fun b => v ∈ b).card + 4 ≤ n := by
  have hdeg := hcrit _ he
  rw [block_degree_eq_sum L S hSL hlin he, Finset.sum_pair huv] at hdeg
  have hsplit_pt : ∀ x : Fin n, ({u, v} : Finset (Fin n)) ∈ S.filter (fun b => x ∈ b) →
      ((S.filter fun b => x ∈ b).erase {u, v}).card + 1 +
      ((L \ S).filter fun b => x ∈ b).card +
      (∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ x ∈ b), (b.card - 2)) = n - 1 := by
    intro x hxmem
    have hpart : (S.filter fun b => x ∈ b) ∪ ((L \ S).filter fun b => x ∈ b) =
        L.filter fun b => x ∈ b := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hbS, hxb⟩ | ⟨⟨hbL, _⟩, hxb⟩)
        · exact ⟨hSL hbS, hxb⟩
        · exact ⟨hbL, hxb⟩
      · rintro ⟨hbL, hxb⟩
        by_cases hbS : b ∈ S
        · exact Or.inl ⟨hbS, hxb⟩
        · exact Or.inr ⟨⟨hbL, hbS⟩, hxb⟩
    have hdisj : Disjoint (S.filter fun b => x ∈ b) ((L \ S).filter fun b => x ∈ b) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb2).1).2 (Finset.mem_filter.mp hb1).1
    have hcard_union : (S.filter fun b => x ∈ b).card +
        ((L \ S).filter fun b => x ∈ b).card = (L.filter fun b => x ∈ b).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
    have herase : ((S.filter fun b => x ∈ b).erase {u, v}).card + 1 =
        (S.filter fun b => x ∈ b).card := Finset.card_erase_add_one hxmem
    have hpt := point_degree_plus_excess hn L hsize hlin hcovers x
    omega
  have hu := hsplit_pt u (Finset.mem_filter.mpr ⟨he, by simp⟩)
  have hv := hsplit_pt v (Finset.mem_filter.mpr ⟨he, by simp⟩)
  omega

end E19Critical

namespace E19Relabel

open Finset

theorem pullback_support_coloring {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hc : let K := H.image (Finset.map e.toEmbedding)
      ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let K := H.image (Finset.map e.toEmbedding)
  obtain ⟨c,proper⟩ := hc
  let f (A : H) : K := ⟨A.val.map e.toEmbedding,mem_image_of_mem _ A.property⟩
  refine ⟨fun A => c (f A),?_⟩
  intro A B hne hi
  apply proper (f A) (f B)
  · intro eq
    exact hne (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val eq)))
  · obtain ⟨x,hx⟩ := hi
    exact ⟨e x,mem_inter.mpr ⟨mem_map_of_mem _ (mem_inter.mp hx).1,
      mem_map_of_mem _ (mem_inter.mp hx).2⟩⟩

theorem relabel_support_bounds {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (sz : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    let K := H.image (Finset.map e.toEmbedding)
    (∀ A ∈ K, 2 ≤ A.card) ∧ (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) := by
  constructor
  · intro A hA
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    simpa only [card_map] using sz U hu
  · intro A hA B hB hne
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hB
    rw [← Finset.map_inter,card_map]
    exact linear U hu W hw (fun eq => hne (congrArg (Finset.map e.toEmbedding) eq))

end E19Relabel


namespace E19Rank

theorem rank_bound {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {T : Finset (Fin n)} (hT : T ∈ H) (hcard : T.card = r)
    (hmeet : n ≤ ((H.erase T).filter fun A => (T ∩ A).Nonempty).card) :
    r * r ≤ n := by
  classical
  let J := (H.erase T).filter fun A => (T ∩ A).Nonempty
  let through (x : Fin n) := J.filter fun A => x ∈ A
  have rows {x : Fin n} {A : Finset (Fin n)} (h : A ∈ through x) :
      A ∈ H ∧ A ≠ T ∧ x ∈ A := by
    obtain ⟨hJ,hx⟩ := mem_filter.mp h
    obtain ⟨hne,ha⟩ := mem_erase.mp (mem_filter.mp hJ).1
    exact ⟨ha,hne,hx⟩
  have localBound (x : Fin n) (hx : x ∈ T) : (through x).card * (r - 1) ≤ n - r := by
    have dis : (through x : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A \ T) := by
      intro A hA B hB hAB
      apply disjoint_left.mpr
      intro y hyA hyB
      have hxy : x ≠ y := fun heq => (mem_sdiff.mp hyA).2 (heq ▸ hx)
      have both : {x,y} ⊆ A ∩ B := by
        rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_inter.mpr ⟨(rows hA).2.2,(rows hB).2.2⟩,
          mem_inter.mpr ⟨(mem_sdiff.mp hyA).1,(mem_sdiff.mp hyB).1⟩⟩
      have size := (card_le_card both).trans (hlin A (rows hA).1 B (rows hB).1 hAB)
      simp [card_pair hxy] at size
    have lower (A : Finset (Fin n)) (hA : A ∈ through x) : r - 1 ≤ (A \ T).card := by
      have a := rows hA
      have := hlin A a.1 T hT a.2.1
      have := hsize A a.1
      have := card_sdiff_add_card_inter A T
      omega
    have incl : (through x).biUnion (fun A => A \ T) ⊆ univ \ T := by
      intro y hy
      obtain ⟨A,_,hyA⟩ := mem_biUnion.mp hy
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hyA).2⟩
    have bound := card_le_card incl
    rw [card_biUnion dis,card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin,hcard] at bound
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum lower).trans bound
  have incl : J ⊆ T.biUnion through := by
    intro A ha
    obtain ⟨x,hx⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_filter.mpr ⟨ha,(mem_inter.mp hx).2⟩⟩
  have count : n ≤ ∑ x ∈ T, (through x).card :=
    hmeet.trans ((card_le_card incl).trans card_biUnion_le)
  have combined := Nat.mul_le_mul_right (r-1) count
  rw [sum_mul] at combined
  have bound := combined.trans (sum_le_sum localBound)
  rw [sum_const,smul_eq_mul,hcard] at bound
  have hrn : r ≤ n := by simpa [hcard] using card_le_univ T
  have left := congrArg (n * ·) (show r - 1 + 1 = r by omega)
  have right := congrArg (r * ·) (show n - r + r = n by omega)
  simp only [Nat.mul_add,Nat.mul_one] at left right
  rw [Nat.mul_comm r n] at right
  omega

end E19Rank

namespace E19Parallel

private theorem parallel_trans {n : ℕ} {H : Finset (Finset (Fin n))}
    (unique : ∀ T ∈ H, ∀ x : Fin n, x ∉ T → ∀ A ∈ H, ∀ B ∈ H,
      x ∈ A → x ∈ B → Disjoint A T → Disjoint B T → A = B)
    {A B D : Finset (Fin n)} (hA : A ∈ H) (hB : B ∈ H) (hD : D ∈ H)
    (hab : A = B ∨ Disjoint A B) (hbd : B = D ∨ Disjoint B D) :
    A = D ∨ Disjoint A D := by
  rcases hab with rfl|hab
  · exact hbd
  rcases hbd with rfl|hbd
  · exact Or.inr hab
  by_cases h : Disjoint A D
  · exact Or.inr h
  obtain ⟨x,hxA,hxD⟩ := not_disjoint_iff.mp h
  exact Or.inl (unique B hB x (fun hxB => disjoint_left.mp hab hxA hxB)
    A hA D hD hxA hxD hab hbd.symm)

theorem color_parallel {n : ℕ} (H : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (lower : ∀ A ∈ H, 2 ≤ A.card)
    (through : ∀ T ∈ H, ∀ x : Fin n, x ∉ T →
      ∃! U : Finset (Fin n), U ∈ H ∧ x ∈ U ∧ Disjoint U T) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  by_cases empty : H = ∅
  · subst H
    exact ⟨fun A => False.elim (notMem_empty _ A.property),
      fun A => False.elim (notMem_empty _ A.property)⟩
  obtain ⟨T,hT⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by have := lower T hT; omega)
  have unique (T) (hT : T ∈ H) (y : Fin n) (hy : y ∉ T) (A) (hA : A ∈ H)
      (B) (hB : B ∈ H) (hya : y ∈ A) (hyb : y ∈ B) (da : Disjoint A T) (db : Disjoint B T) :
      A = B := (through T hT y hy).unique ⟨hA,hya,da⟩ ⟨hB,hyb,db⟩
  have rep (A : H) : ∃ R ∈ H, x ∈ R ∧ (A.val = R ∨ Disjoint A.val R) := by
    by_cases onLine : x ∈ A.val
    · exact ⟨A.val,A.property,onLine,Or.inl rfl⟩
    obtain ⟨R,⟨hr,hx,dis⟩,_⟩ := through A.val A.property x onLine
    exact ⟨R,hr,hx,Or.inr dis.symm⟩
  choose R line anchor parallel using rep
  have off (A : H) : ∃ y ∈ R A, y ≠ x := by
    by_contra! h
    have sub : R A ⊆ {x} := fun y hy => mem_singleton.mpr (h y hy)
    have small := card_le_card sub
    rw [card_singleton] at small
    have := lower _ (line A)
    omega
  choose c memc distinct using off
  refine ⟨c,?_⟩
  intro A B hne meet eq
  have same : R A = R B := by
    by_contra different
    have h := linear _ (line A) _ (line B) different
    have hx : x ∈ R A ∩ R B := mem_inter.mpr ⟨anchor A,anchor B⟩
    have hc : c A ∈ R A ∩ R B := mem_inter.mpr ⟨memc A,eq ▸ memc B⟩
    exact distinct A (card_le_one.mp h _ hc _ hx)
  have back : R A = B.val ∨ Disjoint (R A) B.val := by
    rw [same]
    exact (parallel B).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  rcases parallel_trans unique A.property (line A) B.property (parallel A) back with equal|dis
  · exact hne (Subtype.ext equal)
  · obtain ⟨y,hy⟩ := meet
    exact disjoint_left.mp dis (mem_inter.mp hy).1 (mem_inter.mp hy).2

end E19Parallel

namespace E19Equality

private theorem saturated {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hn : n = r*r) (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {T : Finset (Fin n)} (hT : T ∈ H) (hcard : T.card = r)
    (hmeet : n ≤ ((H.erase T).filter fun A => (T ∩ A).Nonempty).card) :
    ∀ x ∈ T, let L := (H.erase T).filter (x ∈ ·)
      L.card = r ∧ L.biUnion (fun A => A \ T) = univ \ T ∧ ∀ A ∈ L, A.card = r := by
  classical
  let L (x : Fin n) := (H.erase T).filter (x ∈ ·)
  let outside (A : Finset (Fin n)) := A \ T
  have rows {x : Fin n} {A : Finset (Fin n)} (h : A ∈ L x) : A ∈ H ∧ A ≠ T ∧ x ∈ A := by
    obtain ⟨he,hx⟩ := mem_filter.mp h
    exact ⟨mem_of_mem_erase he,(mem_erase.mp he).1,hx⟩
  have dis (x : Fin n) (hx : x ∈ T) : (L x : Set (Finset (Fin n))).PairwiseDisjoint outside := by
    intro A hA B hB hAB
    apply disjoint_left.mpr
    intro y hyA hyB
    have same := card_le_one.mp (hlin A (rows hA).1 B (rows hB).1 hAB)
      x (mem_inter.mpr ⟨(rows hA).2.2,(rows hB).2.2⟩)
      y (mem_inter.mpr ⟨(mem_sdiff.mp hyA).1,(mem_sdiff.mp hyB).1⟩)
    exact (mem_sdiff.mp hyA).2 (same ▸ hx)
  have lower {x : Fin n} (A : Finset (Fin n)) (hA : A ∈ L x) : r - 1 ≤ (outside A).card := by
    have := hlin A (rows hA).1 T hT (rows hA).2.1
    have := hsize A (rows hA).1
    have := card_sdiff_add_card_inter A T
    dsimp [outside]
    omega
  have sub (x : Fin n) : (L x).biUnion outside ⊆ univ \ T := by
    intro y hy
    obtain ⟨A,_,hyA⟩ := mem_biUnion.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hyA).2⟩
  have complement : (univ \ T).card = r*(r-1) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hcard,hn,Nat.mul_sub_left_distrib,Nat.mul_one]
  have cap (x : Fin n) (hx : x ∈ T) : (∑ A ∈ L x, (outside A).card) ≤ r*(r-1) := by
    rw [← card_biUnion (dis x hx),← complement]
    exact card_le_card (sub x)
  have atMost (x : Fin n) (hx : x ∈ T) : (L x).card ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r-1 by omega)
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum (fun A hA => lower A hA)).trans (cap x hx)
  let J := (H.erase T).filter fun A => (T ∩ A).Nonempty
  have inc : J ⊆ T.biUnion L := by
    intro A hA
    obtain ⟨he,x,hx⟩ := mem_filter.mp hA
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_filter.mpr ⟨he,(mem_inter.mp hx).2⟩⟩
  have count : n ≤ ∑ x ∈ T, (L x).card := hmeet.trans ((card_le_card inc).trans card_biUnion_le)
  intro x hx
  have hEq : (L x).card = r := by
    apply (atMost x hx).antisymm
    by_contra! h
    have z := sum_lt_sum atMost ⟨x,hx,h⟩
    rw [sum_const,smul_eq_mul,hcard,← hn] at z
    omega
  refine ⟨hEq,?_,?_⟩
  · apply eq_of_subset_of_card_le (sub x)
    rw [complement,card_biUnion (dis x hx),← hEq]
    have := sum_le_sum (fun A hA => lower (x := x) A hA)
    simpa only [sum_const,smul_eq_mul,hEq] using this
  · intro A hA
    apply le_antisymm _ (hsize A (rows hA).1)
    have small : (outside A).card ≤ r-1 := by
      by_contra! h
      have z := sum_lt_sum (fun B hB => lower (x := x) B hB) ⟨A,hA,h⟩
      rw [sum_const,smul_eq_mul,hEq] at z
      exact z.not_ge (cap x hx)
    have := hlin A (rows hA).1 T hT (rows hA).2.1
    have := card_sdiff_add_card_inter A T
    change (A \ T).card ≤ r-1 at small
    omega

theorem uniform {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r) (hn : n = r*r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {T : Finset (Fin n)} (hT : T ∈ H) (hcard : T.card = r)
    (hmeet : n ≤ ((H.erase T).filter fun A => (T ∩ A).Nonempty).card) :
    ∀ A ∈ H, A.card = r := by
  classical
  have sat := saturated H hr hn hsize hlin hT hcard hmeet
  intro A hA
  by_cases hAT : A = T
  · exact hAT ▸ hcard
  by_cases hm : (T ∩ A).Nonempty
  · obtain ⟨x,hx⟩ := hm
    exact (sat x (mem_inter.mp hx).1).2.2 A (mem_filter.mpr ⟨mem_erase.mpr ⟨hAT,hA⟩,(mem_inter.mp hx).2⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
  let L := (H.erase T).filter (x ∈ ·)
  obtain ⟨num,covers,_⟩ := sat x hx
  have inc : A ⊆ L.biUnion (fun B => B ∩ A) := by
    intro y hy
    have hyt : y ∉ T := fun h => hm ⟨y,mem_inter.mpr ⟨h,hy⟩⟩
    have hyC : y ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _,hyt⟩
    rw [← covers] at hyC
    obtain ⟨B,hB,hyB⟩ := mem_biUnion.mp hyC
    exact mem_biUnion.mpr ⟨B,hB,mem_inter.mpr ⟨(mem_sdiff.mp hyB).1,hy⟩⟩
  have cap (B : Finset (Fin n)) (hB : B ∈ L) : (B ∩ A).card ≤ 1 := by
    obtain ⟨he,hxb⟩ := mem_filter.mp hB
    exact hlin B (mem_of_mem_erase he) A hA (fun h => hm ⟨x,mem_inter.mpr ⟨hx,h ▸ hxb⟩⟩)
  have ub := (card_le_card inc).trans (card_biUnion_le_card_mul L _ 1 cap)
  change L.card = r at num
  rw [num,mul_one] at ub
  exact ub.antisymm (hsize A hA)

theorem parallel {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r) (hn : n = r*r)
    (sizes : ∀ A ∈ H, A.card = r)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (meets : ∀ T ∈ H, n ≤ ((H.erase T).filter fun A => (T ∩ A).Nonempty).card) :
    ∀ T ∈ H, ∀ y : Fin n, y ∉ T →
      ∃! U : Finset (Fin n), U ∈ H ∧ y ∈ U ∧ Disjoint U T := by
  classical
  have sat (T : Finset (Fin n)) (hT : T ∈ H) :=
    saturated H hr hn (fun A hA => (sizes A hA).ge) hlin hT (sizes T hT) (meets T hT)
  intro T hT y hyt
  let P := H.filter (y ∈ ·)
  let I := P.filter (fun U => ¬ Disjoint U T)
  let L (x : Fin n) := P.filter (x ∈ ·)
  have join (x : Fin n) (hx : x ∈ T) : ∃ U ∈ P, x ∈ U := by
    have hy : y ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _,hyt⟩
    rw [← (sat T hT x hx).2.1] at hy
    obtain ⟨U,hU,hyU⟩ := mem_biUnion.mp hy
    exact ⟨U,mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hU).1,(mem_sdiff.mp hyU).1⟩,(mem_filter.mp hU).2⟩
  have psize : P.card = r+1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (by have := sizes T hT; omega : 0 < T.card)
    obtain ⟨U,hU,_⟩ := join x hx
    have he := (sat U (mem_filter.mp hU).1 y (mem_filter.mp hU).2).1
    rw [filter_erase] at he
    change (P.erase U).card = r at he
    rw [card_erase_of_mem hU] at he
    omega
  have atMost (x : Fin n) (hx : x ∈ T) : (L x).card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨aP,xa⟩ := mem_filter.mp hA
    obtain ⟨bP,xb⟩ := mem_filter.mp hB
    by_contra h
    have same := card_le_one.mp (hlin A (mem_filter.mp aP).1 B (mem_filter.mp bP).1 h)
      x (mem_inter.mpr ⟨xa,xb⟩) y (mem_inter.mpr ⟨(mem_filter.mp aP).2,(mem_filter.mp bP).2⟩)
    exact hyt (same ▸ hx)
  have inc : I ⊆ T.biUnion L := by
    intro U hU
    obtain ⟨up,hm⟩ := mem_filter.mp hU
    obtain ⟨x,hx⟩ := not_disjoint_iff_nonempty_inter.mp hm
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).2,mem_filter.mpr ⟨up,(mem_inter.mp hx).1⟩⟩
  have back : T ⊆ I.biUnion (fun U => U ∩ T) := by
    intro x hx
    obtain ⟨U,up,xu⟩ := join x hx
    have hm : (U ∩ T).Nonempty := ⟨x,mem_inter.mpr ⟨xu,hx⟩⟩
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨up,hm.not_disjoint⟩,mem_inter.mpr ⟨xu,hx⟩⟩
  have each (U : Finset (Fin n)) (hU : U ∈ I) : (U ∩ T).card ≤ 1 := by
    obtain ⟨up,_⟩ := mem_filter.mp hU
    obtain ⟨uh,yu⟩ := mem_filter.mp up
    exact hlin U uh T hT (fun h => hyt (h ▸ yu))
  have one := (card_le_card inc).trans (card_biUnion_le_card_mul T L 1 atMost)
  have two := (card_le_card back).trans (card_biUnion_le_card_mul I _ 1 each)
  simp only [mul_one,sizes T hT] at one two
  have both := P.card_filter_add_card_filter_not (fun U => Disjoint U T)
  change (P.filter (fun U => Disjoint U T)).card + I.card = P.card at both
  obtain ⟨U,hU⟩ := card_eq_one.mp (by omega : (P.filter fun U => Disjoint U T).card = 1)
  have iffMem (A : Finset (Fin n)) : (A ∈ H ∧ y ∈ A ∧ Disjoint A T) ↔ A = U := by
    rw [← mem_singleton,← hU]
    simp [P,and_assoc]
  exact ⟨U,(iffMem U).mpr rfl,fun A hA => (iffMem A).mp hA⟩

end E19Equality

namespace E19DenseCore

/-- Descending-size greedy `n`-coloring of large blocks when every large block
meets fewer than `n` other large blocks. -/
theorem color_large_of_low_interaction (n : ℕ) (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hdeg : ∀ a ∈ L, 3 ≤ a.card →
      (((L.filter fun b => 3 ≤ b.card).erase a).filter fun b => (a ∩ b).Nonempty).card < n) :
    ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  have hmain : ∀ k : ℕ, ∀ S ⊆ L3, S.card = k →
      ∃ cS : Finset (Fin n) → Fin n,
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → cS a ≠ cS b := by
    intro k
    induction k with
    | zero =>
      intro S _ hSc
      have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
      exact ⟨fun _ => ⟨0, hn⟩, fun _ h => False.elim (by rw [hSe] at h; exact Finset.notMem_empty _ h)⟩
    | succ k ih =>
      intro S hSL3 hSc
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₀, ha₀S, hmin⟩ := Finset.exists_min_image S Finset.card hSne
      have ha₀L3 : a₀ ∈ L3 := hSL3 ha₀S
      obtain ⟨ha₀L, ha₀3⟩ := Finset.mem_filter.mp ha₀L3
      have hEr_card : (S.erase a₀).card = k := by
        have := Finset.card_erase_of_mem ha₀S; omega
      obtain ⟨c', hc'⟩ := ih (S.erase a₀) ((Finset.erase_subset _ _).trans hSL3) hEr_card
      let nbrs := (S.erase a₀).filter (fun b => (a₀ ∩ b).Nonempty)
      have hnbrs_lt : nbrs.card < n := by
        have hsub : nbrs ⊆ ((L.filter fun b => 3 ≤ b.card).erase a₀).filter (fun b => (a₀ ∩ b).Nonempty) := by
          intro b hb
          obtain ⟨hbEr, hbmeet⟩ := Finset.mem_filter.mp hb
          obtain ⟨hbne, hbS⟩ := Finset.mem_erase.mp hbEr
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbne, hSL3 hbS⟩, hbmeet⟩
        exact (Finset.card_le_card hsub).trans_lt (hdeg a₀ ha₀L ha₀3)
      let forb : Finset (Fin n) := nbrs.image c'
      have hforb_lt : forb.card < n := Finset.card_image_le.trans_lt hnbrs_lt
      have hex_γ : (Finset.univ \ forb).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
        simp at this; omega
      obtain ⟨γ, hγ⟩ := hex_γ
      have hγ_not : γ ∉ forb := (Finset.mem_sdiff.mp hγ).2
      let cNew : Finset (Fin n) → Fin n := fun a => if a = a₀ then γ else c' a
      refine ⟨cNew, fun a ha b hb hne hmeet hceq => ?_⟩
      dsimp only [cNew] at hceq
      by_cases hA : a = a₀
      · rw [if_pos hA] at hceq
        have hB : b ≠ a₀ := fun h => hne (hA.trans h.symm)
        rw [if_neg hB] at hceq
        exact hγ_not (hceq ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hB, hb⟩, hA ▸ hmeet⟩))
      · rw [if_neg hA] at hceq
        by_cases hB : b = a₀
        · rw [if_pos hB] at hceq
          have hmeet' : (a₀ ∩ a).Nonempty := by rw [← hB, Finset.inter_comm]; exact hmeet
          exact hγ_not (hceq.symm ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hA, ha⟩, hmeet'⟩))
        · rw [if_neg hB] at hceq
          exact hc' a (Finset.mem_erase.mpr ⟨hA, ha⟩) b (Finset.mem_erase.mpr ⟨hB, hb⟩) hne hmeet hceq
  obtain ⟨c3, hc3⟩ := hmain L3.card L3 (Finset.Subset.refl L3) rfl
  exact ⟨c3, fun a haL ha3 b hbL hb3 => hc3 a (Finset.mem_filter.mpr ⟨haL, ha3⟩) b (Finset.mem_filter.mpr ⟨hbL, hb3⟩)⟩

end E19DenseCore

end

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1

open Finset

/-- Critical-core NoMAF extension residual. The core `M` is `n`-critical, contains a
2-edge, and admits no Match-Absorb-Fournier witness; only a proper coloring of `M`
is required. All dense-count arithmetic and maximum-block constraints are retained. -/
def H1 : Prop := ∀ (n k : ℕ) (L M : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter fun a => 3 ≤ a.card).card = k →
  6 ≤ k → n ≤ 4*k+(k-1)/2 →
  2 * (L.filter fun a => a.card = 2).card +
    ∑ a ∈ L.filter (fun a => 3 ≤ a.card), a.card * (a.card - 1) = n * (n - 1) →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  n < 2*k+b.card+1 → b.card < n-b.card+k →
  n < k →
  (∃ c3 : Finset (Fin n) → Fin n,
    ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b) →
  (∃ v : Fin n, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card) →
  M ⊆ L →
  (∀ a ∈ M, n ≤ ((M.erase a).filter fun c => (a ∩ c).Nonempty).card) →
  (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ M.image (Finset.map e.toEmbedding),
    3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
  (¬ ∃ (k₀ : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k₀)
      (N : Fin k₀ → Finset (Finset (Fin n))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ (A : ↑(L.filter fun a => 3 ≤ a.card)) (e : Finset (Fin n)),
      e ∈ N (c3 A) → Disjoint A.1 e) ∧
    (∀ v : Fin n,
      k₀ + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ n) ∧
    ∀ B : Finset (Fin n),
      B ⊆ Finset.univ.filter (fun v =>
        k₀ + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = n) →
      B.Nonempty →
      ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  (∃ e ∈ M, e.card = 2) →
  ∃ c : M → Fin n, ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical large-block structural core. The family `C` consists of large blocks,
has minimum block size `r`, and every member meets at least `n` other members of `C`.
Only a proper coloring of this critical large-block core is required. -/
def H2 : Prop := ∀ (n k r : ℕ) (L C : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter fun a => 3 ≤ a.card).card = k →
  6 ≤ k → n ≤ 4*k+(k-1)/2 →
  2 * (L.filter fun a => a.card = 2).card +
    ∑ a ∈ L.filter (fun a => 3 ≤ a.card), a.card * (a.card - 1) = n * (n - 1) →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  n < 2*k+b.card+1 → b.card < n-b.card+k →
  n < k →
  r*r < n →
  (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ C.image (Finset.map e.toEmbedding),
    3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
  (∃ T ∈ C, T.card = r) → (∀ A ∈ C, r ≤ A.card) →
  C ⊆ L.filter (fun a => 3 ≤ a.card) →
  C.Nonempty →
  (∀ a ∈ C, n ≤ ((C.erase a).filter fun c => (a ∩ c).Nonempty).card) →
  ∃ c : C → Fin n, ∀ A B : C, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1.H2 := by
  intro lowext highcore n k L b hsize hlin hcov hkcount hk6 hdense hpairbudget hbL hb3 hbmax hbwide hbshort hdensek _hgt
  have hn_pos : 0 < n := by
    have hpos : 0 < (L.filter fun a => 3 ≤ a.card).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxL, hx3⟩ := Finset.mem_filter.mp hx
    have hxle : x.card ≤ n := by
      calc x.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    omega
  let L3 := L.filter fun a => 3 ≤ a.card
  obtain ⟨C, hCL3, _hemptyC, hCdeg, hCext⟩ :=
    E19H4Core.exists_maximal_peeled_core L3 ∅ (Finset.empty_subset L3) (by
      intro a ha
      simp at ha)
  have hcCexists : ∃ c : L3 → Fin n,
      ∀ A B : L3, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    by_cases hCempty : C = ∅
    · have hcolCempty : ∃ c : C → Fin n,
          ∀ A B : C, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
        refine ⟨fun x => False.elim ?_, fun A => False.elim ?_⟩
        · exact (Finset.notMem_empty x.1 (hCempty ▸ x.2))
        · exact (Finset.notMem_empty A.1 (hCempty ▸ A.2))
      exact hCext hcolCempty
    · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCempty
      obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image C Finset.card hCne
      have hC2 : ∀ A ∈ C, 2 ≤ A.card := by
        intro A hA
        have hA3 := (Finset.mem_filter.mp (hCL3 hA)).2
        omega
      have hClin : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ 1 := by
        intro A hA B hB hne
        exact hlin A (Finset.mem_filter.mp (hCL3 hA)).1 B (Finset.mem_filter.mp (hCL3 hB)).1 hne
      have hr2 : 2 ≤ T.card := by
        have hT3 := (Finset.mem_filter.mp (hCL3 hT)).2
        omega
      have hrrle : T.card * T.card ≤ n :=
        E19Rank.rank_bound C hr2 hmin hClin hT rfl (hCdeg T hT)
      by_cases hrr : T.card * T.card = n
      · have hunif := E19Equality.uniform C hr2 hrr.symm hmin hClin hT rfl (hCdeg T hT)
        have hpar := E19Equality.parallel C hr2 hrr.symm hunif hClin hCdeg
        exact hCext (E19Parallel.color_parallel C hClin hC2 hpar)
      · have hsquare : T.card * T.card < n := lt_of_le_of_ne hrrle hrr
        by_cases horder : ∃ e : Fin n ≃ Fin n, ∀ A ∈ C.image (Finset.map e.toEmbedding),
            3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r
        · obtain ⟨e, ord⟩ := horder
          apply hCext
          apply E19Relabel.pullback_support_coloring C e
          obtain ⟨szrel, linrel⟩ := E19Relabel.relabel_support_bounds C e hC2 hClin
          exact EFLInterval.color_family hn_pos _ linrel szrel ord
        · exact hCext (highcore n k T.card L C b hsize hlin hcov hkcount hk6 hdense hpairbudget
            hbL hb3 hbmax hbwide hbshort hdensek hsquare horder ⟨T, hT, rfl⟩ hmin hCL3 hCne hCdeg)
  obtain ⟨cC, hcC⟩ := hcCexists
  have hcol3 : ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b := by
    refine ⟨fun a => if ha : a ∈ L3 then cC ⟨a, ha⟩ else ⟨0, hn_pos⟩, ?_⟩
    intro a haL ha3 b hbL hb3 hne hmeet
    have haL3 : a ∈ L3 := Finset.mem_filter.mpr ⟨haL, ha3⟩
    have hbL3 : b ∈ L3 := Finset.mem_filter.mpr ⟨hbL, hb3⟩
    dsimp only
    rw [dif_pos haL3, dif_pos hbL3]
    have hneSub : (⟨a, haL3⟩ : L3) ≠ ⟨b, hbL3⟩ := fun h => hne (congrArg Subtype.val h)
    exact hcC ⟨a, haL3⟩ ⟨b, hbL3⟩ hneSub hmeet
  by_cases hdeg3 : ∀ v : Fin n, (L.filter fun a => a.card = 2 ∧ v ∈ a).card ≤ 3
  · exact E19Agent9.extend_of_deg2_le_three n L hsize hlin hcov hdeg3 hcol3
  · have hdeg4 : ∃ v : Fin n, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card := by
      push Not at hdeg3
      obtain ⟨v, hv⟩ := hdeg3
      exact ⟨v, by omega⟩
    by_cases hslack : ∀ e ∈ L, e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        (L.filter fun a => a.card = 2 ∧ u ∈ a).card +
        (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
        (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card +
        (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ n + 1
    · exact E19Agent9.extend_of_high_slack n L hsize hslack hcol3
    · have hnot_slack : ∃ e ∈ L, e.card = 2 ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
          n + 2 ≤ (L.filter fun a => a.card = 2 ∧ u ∈ a).card +
            (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
            (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card +
            (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card := by
        push Not at hslack
        obtain ⟨e, heL, he2, u, hu, v, hv, huv, hgt⟩ := hslack
        exact ⟨e, heL, he2, u, hu, v, hv, huv, by omega⟩
      obtain ⟨c3raw, hc3raw⟩ := hcol3
      obtain ⟨M, hML, _hemptyM, hMdeg, hMext⟩ :=
        E19H4Core.exists_maximal_peeled_core L ∅ (Finset.empty_subset L) (by
          intro a ha
          simp at ha)
      by_cases horderM : ∃ e : Fin n ≃ Fin n, ∀ A ∈ M.image (Finset.map e.toEmbedding),
          3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r
      · obtain ⟨e, ord⟩ := horderM
        apply hMext
        apply E19Relabel.pullback_support_coloring M e
        have hM2 : ∀ a ∈ M, 2 ≤ a.card := fun a ha => hsize a (hML ha)
        have hMlin : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).card ≤ 1 := by
          intro a ha b hb hne
          exact hlin a (hML ha) b (hML hb) hne
        obtain ⟨szrel, linrel⟩ := E19Relabel.relabel_support_bounds M e hM2 hMlin
        exact EFLInterval.color_family hn_pos _ linrel szrel ord
      · by_cases hno2 : ∀ e ∈ M, e.card ≠ 2
        · have hcolM : ∃ c : M → Fin n,
              ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
            refine ⟨fun e => c3raw e.1, ?_⟩
            intro A B hne hmeet
            have hA3 : 3 ≤ A.1.card := by
              have h2le := hsize A.1 (hML A.2)
              have hne2 := hno2 A.1 A.2
              omega
            have hB3 : 3 ≤ B.1.card := by
              have h2le := hsize B.1 (hML B.2)
              have hne2 := hno2 B.1 B.2
              omega
            have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
            exact hc3raw A.1 (hML A.2) hA3 B.1 (hML B.2) hB3 hne_val hmeet
          exact hMext hcolM
        · have h2core : ∃ e ∈ M, e.card = 2 := by
            push Not at hno2
            obtain ⟨e₀, he₀M, he₀eq⟩ := hno2
            exact ⟨e₀, he₀M, he₀eq⟩
          by_cases hMAF : ∃ (k₀ : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k₀)
              (N : Fin k₀ → Finset (Finset (Fin n))),
            (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
            (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
            (∀ (A : ↑(L.filter fun a => 3 ≤ a.card)) (e : Finset (Fin n)),
              e ∈ N (c3 A) → Disjoint A.1 e) ∧
            (∀ v : Fin n,
              k₀ + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ n) ∧
            ∀ B : Finset (Fin n),
              B ⊆ Finset.univ.filter (fun v =>
                k₀ + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = n) →
              B.Nonempty →
              ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
                fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
          · obtain ⟨k₀, c3f, N, hc3f, hNmatch, hNL3, hdegcore, hforest⟩ := hMAF
            exact hMext (E19H4Core.color_of_match_absorb_fournier hn_pos L M hML hsize
              k₀ c3f N hc3f hNmatch hNL3 hdegcore hforest)
          · exact hMext (lowext n k L M b hsize hlin hcov hkcount hk6 hdense hpairbudget
              hbL hb3 hbmax hbwide hbshort hdensek ⟨c3raw, hc3raw⟩ hdeg4 hML hMdeg horderM hMAF h2core)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1
