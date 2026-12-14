import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-!
# Reduction of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H2` (Theorem C-Sharp-2, Full Theorem A `Δ(G_2) ≤ 3`, and High-Slack Pinch)

For any complete linear space `(Fin n, L)` in the small-block regime (`13 ≤ n`, `∀ b ∈ L, 2 * |b| < n`,
`2 ≤ |L_{≥3}|`), we prove unconditionally:

1. **Vizing's edge-coloring theorem** (`E19Agent9D13.vizing_edge_coloring`) from scratch via maximal
   Vizing fans and Kempe-path uniqueness.
2. **Tutte's `d`-deficiency `T`-covering theorem** (`E19Agent9TutteD13.tutte_cover_with_deficiency`)
   from Mathlib's `SimpleGraph.tutte`, together with **Mendelsohn-Dulmage combination**
   (`E19Agent9TutteD13.mendelsohn_dulmage_one`) and a sharp concave-quadratic Tutte degree bound.
3. **Full Subcubic Edge-List Coloring** (`E19Agent9SubcubicD13.list_color_subcubic_edges`):
   for every 2-graph `E` with `Δ(E) ≤ 3` and list sizes `2 + d_E(u) + d_E(v) ≤ 2 * |avail {u, v}|`,
   `E` admits a proper list-coloring via reverse-BFS peeling, bridgeless leaf-block extraction,
   and Vizing's theorem (requiring zero List-Brooks).
4. **Theorem C-Sharp-2 (Potential-Guided Hybrid Peeling + Vizing)** (`E19Agent9D13.color_of_theorem_c`):
   using the effective-degree potential `Φ_k(v) = d^(k)(v) + r_k(v)` and the exact peeled-degree
   identity `d_{L2 \ E}(v) + t(v) ≤ m - 1`, unconditionally closes every linear space with
   `2 ≤ m = |L_{≥3}|`, upper block-size bound `bmax ≥ 3`, and slack threshold `K ≥ 1`
   (`m ≤ K * (2 * K + 1)` or `Δ(L_{≥3}) ≤ K`) satisfying `∀ b ∈ L_{≥3}, 2 * m + 2 * K ≤ n - |b| + 1`
   and EITHER `(3 * bmax - 4) * (m - 1) < (bmax - 1) * (n - |b|)` (zero `Δ_3` restrictions —
   reaching `5 * m ≤ 2 * n - 2`, i.e. `2n/5` for triples, strictly beating `n/3` for every `bmax ≥ 3`!)
   OR `∀ v ∉ b, 2 * m + ∑_{a ∈ L_{≥3}, v ∈ a} (|a| - 1) ≤ n - |b| + 1` (up to `~n/2`).
5. **Full Theorem A (`Δ(G_2) ≤ 3`), High-Slack List-Greedy Pinch, and `r_min > √n` Descending Greedy**
   (`E19Agent9D13.extend_of_deg2_le_three`, `E19Agent9D13.extend_of_high_slack`,
   `E19Agent9D13.color_large_of_gt_sqrt`): unconditionally extends any proper `n`-coloring of `L_{≥3}`
   whenever `Δ(G_2) ≤ 3` OR every 2-edge `{u, v} ∈ L_2` satisfies `d_2(u) + d_2(v) + t(u) + t(v) ≤ n + 1`
   (equivalently `∑_{B ∋ u} (|B| - 2) + ∑_{B ∋ v} (|B| - 2) ≥ n - 3`, which in the `r_min > √n` regime
   closes all `Δ(G_2) ≤ n/2 - √n`).

Splits the remaining open small-block core into two clean regimes:
- `H1`: Sparse-large-block / Conjecture 9.1 core (`|L_{≥3}| ≤ n`, `Δ(G_2) ≥ 4`, outside High-Slack Pinch and Theorem C-Sharp-2).
- `H2`: Dense-large-block core (`n < |L_{≥3}|`, excluding `r_min > √n` with `Δ(G_2) ≤ 3` or High-Slack Pinch).
-/

section

open Finset
open scoped Classical

namespace E19Agent9D13

/- ## Section 1: Vizing's Edge-Coloring Theorem -/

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

/-- **Vizing's edge-coloring theorem**: any simple graph `E` on `Fin n` (represented as a finset
of 2-element finsets) with maximum degree `≤ D` admits a proper `(D + 1)`-edge-coloring. -/
private theorem vizing_edge_coloring {n : ℕ} (E : Finset (Finset (Fin n))) (D : ℕ)
    (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ D) :
    ∃ c : E → Fin (D + 1), ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂ := by
  have hmain : ∀ E' : Finset (Finset (Fin n)), (∀ e ∈ E', e.card = 2) →
      (∀ v : Fin n, (E'.filter (fun e => v ∈ e)).card ≤ D) →
      ∃ col : Fin n → Fin n → Option (Fin (D + 1)),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E') ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro E'
    induction E' using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    | @insert e₀ E'' he₀ ih =>
      intro h2' hdeg'
      have h2'' : ∀ e ∈ E'', e.card = 2 := fun e he => h2' e (Finset.mem_insert_of_mem he)
      have hdeg'' : ∀ v : Fin n, (E''.filter (fun e => v ∈ e)).card ≤ D := fun v =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hdeg' v)
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih h2'' hdeg''
      obtain ⟨u, v₀, huv₀, he₀eq⟩ := Finset.card_eq_two.mp (h2' e₀ (Finset.mem_insert_self _ _))
      subst he₀eq
      have hex_free : ∀ x : Fin n, ∃ γ : Fin (D + 1), ∀ z, col x z ≠ some γ := by
        intro x
        let used : Finset (Fin (D + 1)) :=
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
                ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin (D + 1))) | some γ => {γ}).card :=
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
        have hlt : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have := hdeg'' x; omega
        obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨γ, fun z hz => hγ ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩
      -- Pick a maximal Vizing fan at u starting from v₀
      let FanP : ℕ → Prop := fun k =>
        ∃ f : Fin (k + 1) → Fin n, f 0 = v₀ ∧ Function.Injective f ∧
          (∀ i : Fin (k + 1), f i ≠ u) ∧
          ∀ i : Fin k, ∃ γ : Fin (D + 1), col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ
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
      obtain ⟨β, hβk⟩ := hex_free (f (Fin.last k))
      by_cases hβu : ∀ z, col u z ≠ some β
      · exact vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk
      · push Not at hβu
        obtain ⟨w, hwβ⟩ := hβu
        -- By maximality of k, w must lie in the range of f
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
        obtain ⟨α, hαu⟩ := hex_free u
        have hαβ : α ≠ β := fun h => hαu (f j) (h ▸ hwβ)
        let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
        let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
        have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
          intro x y hxy
          refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
          show col y x = some α ∨ col y x = some β
          rwa [hsymm]
        let swapC : Fin (D + 1) → Fin (D + 1) := fun γ => if γ = α then β else if γ = β then α else γ
        let col2 : Fin n → Fin n → Option (Fin (D + 1)) := fun x y =>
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
        · -- Case 2: Reach (f j_prev), so ¬ Reach (f (Fin.last k)); keep full fan f!
          have hnr_k : ¬ Reach (f (Fin.last k)) := fun hrk => hnot_both ⟨hr_jp, hrk⟩
          have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
            intro z hz; dsimp only [col2] at hz; simp only [hnr_k, false_and, ↓reduceIte] at hz; exact hβk z hz
          have hfan2 : ∀ i : Fin k, ∃ γ : Fin (D + 1), col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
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
        · -- Case 1: ¬ Reach (f j_prev); shift the prefix sub-fan f' of length j_prev.val!
          let k' := j_prev.val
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
          have hfan'2 : ∀ i : Fin k', ∃ γ : Fin (D + 1), col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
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
  obtain ⟨col, hsymm, hsupp, hprop⟩ := hmain E h2 hdeg
  let c : E → Fin (D + 1) := fun e =>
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

end E19Agent9D13

namespace E19Agent9TutteD13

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

private lemma card_oddComp_parity {W : Type*} [Fintype W] (G : SimpleGraph W) (U : Set W)
    (heven : Even (Fintype.card W)) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard % 2 = U.ncard % 2 := by
  have hodd := SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U).coe)
  have hcard_verts : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
    have hdisj : Disjoint (Set.univ \ U) U := disjoint_sdiff_self_left
    have hunion : (Set.univ \ U) ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
    exact hadd.symm
  rcases heven with ⟨m, hm⟩
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  · have ho2 := hodd.mp ho
    rcases ho with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
    omega
  · have he1 : Even ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard := Nat.not_odd_iff_even.mp ho
    have he2 : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) :=
      Nat.not_odd_iff_even.mp (fun h => ho (hodd.mpr h))
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩
    omega

/-- **Tutte's `d`-deficiency `T`-covering theorem**:
If for every `S : Finset V`, the number of odd connected components of `G - S` whose vertices
all lie in `T` is at most `S.card + d`, then `G` has a matching leaving at most `d` vertices
of `T` uncovered. -/
private theorem tutte_cover_with_deficiency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d : ℕ)
    (htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
  let N := Fintype.card V
  let D := N + 2 + d % 2
  let W := V ⊕ (Fin d ⊕ Fin D)
  have hW_card : Fintype.card W = N + (d + D) := by
    simp [W, N, D, Fintype.card_sum, Fintype.card_fin]
  have hW_even : Even (Fintype.card W) := by
    rw [hW_card]
    refine ⟨N + d / 2 + d % 2 + 1, ?_⟩
    dsimp only [D]; omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => a ≠ b
      | Sum.inr (Sum.inl _), _ => True
      | _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
      | Sum.inl u, Sum.inr (Sum.inr _) => u ∉ T
      | Sum.inr (Sum.inr _), Sum.inl u => u ∉ T
    symm := ⟨by
      rintro (u | (a | a)) (v | (b | b)) h
      · exact G.adj_symm h
      · trivial
      · exact h
      · trivial
      · exact h.symm
      · trivial
      · exact h
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (u | (a | a)) h
      · exact G.loopless.irrefl u h
      · exact h rfl
      · exact h rfl⟩
  }
  have hno_viol : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set H := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hpar : H.oddComponents.ncard % 2 = U.ncard % 2 := card_oddComp_parity Gaux U hW_even
    by_cases hmiss_d : ∃ i : Fin d, Sum.inr (Sum.inl i) ∉ U
    · obtain ⟨i, hi⟩ := hmiss_d
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr (Sum.inl i), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, H.connectedComponentMk x = H.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr (Sum.inl i))
          rcases hx : x.1 with u | (a | a)
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
          · trivial
      have hsub : H.oddComponents ⊆ {H.connectedComponentMk w0} := by
        intro c hc
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = H.connectedComponentMk x := ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard ≤ ({H.connectedComponentMk w0} : Set H.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      omega
    · push Not at hmiss_d
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ U)
      have hU_ge : S.card + d ≤ U.ncard := by
        let A : Set W := (Sum.inl '' (S : Set V)) ∪ ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ)
        have hAU : A ⊆ U := by
          rintro x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
          · exact (Finset.mem_filter.mp hv).2
          · exact hmiss_d i
        have hdisj : Disjoint ((Sum.inl '' (S : Set V)) : Set W) (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W) := by
          rw [Set.disjoint_left]
          rintro _ ⟨v, _, rfl⟩ ⟨i, _, h⟩; cases h
        have hcardA : A.ncard = S.card + d := by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
          rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [← hcardA]
        exact Set.ncard_le_ncard hAU (Set.toFinite _)
      by_cases hmiss_D : ∃ j : Fin D, Sum.inr (Sum.inr j) ∉ U
      · obtain ⟨j0, hj0⟩ := hmiss_D
        let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          ⟨Sum.inr (Sum.inr j0), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hj0⟩⟩
        let c0 : H.ConnectedComponent := H.connectedComponentMk w0
        have hnonT_in_c0 : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
            (∃ u : V, x.1 = Sum.inl u ∧ u ∈ T) ∨ H.connectedComponentMk x = c0 := by
          intro x
          rcases hx : x.1 with u | (a | a)
          · by_cases huT : u ∈ T
            · exact Or.inl ⟨u, rfl, huT⟩
            · right
              apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact huT
          · exfalso; exact x.2.2 (hx ▸ hmiss_d a)
          · right
            by_cases hja : a = j0
            · have : x = w0 := Subtype.ext (by rw [hx, hja])
              rw [this]
            · apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact hja
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        have hc_in_T : ∀ c ∈ H.oddComponents, c ≠ c0 →
            ∀ x ∈ c.supp, ∃ u : V, x.1 = Sum.inl u ∧ u ∈ T ∧ u ∉ S := by
          intro c _ hne x hx
          have hcx : H.connectedComponentMk x = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
          rcases hnonT_in_c0 x with ⟨u, hxu, huT⟩ | hxc0
          · refine ⟨u, hxu, huT, ?_⟩
            intro huS
            exact x.2.2 (hxu ▸ (Finset.mem_filter.mp huS).2)
          · exact (hne (hcx.symm.trans hxc0)).elim
        let emb : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts → ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          fun u => ⟨Sum.inl u.1, ⟨trivial, fun hu => u.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩⟩
        have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        have hlift_reach : ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
            GS.Reachable u v → H.Reachable (emb u) (emb v) := by
          intro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hadj _ ih =>
            refine (SimpleGraph.Adj.reachable ?_).trans ih
            have hg : G.Adj a.1 b.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
            exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, (emb a).2.2, by simp, (emb b).2.2, hg⟩)
        have hproj_walk : ∀ (c : H.ConnectedComponent), c ∈ H.oddComponents → c ≠ c0 →
            ∀ (x y : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              H.Walk x y → x ∈ c.supp →
              ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
                x = emb u → y = emb v → GS.Reachable u v := by
          intro c hc hne x y w
          induction w with
          | nil =>
            intro _ u v hxu hyv
            have : u = v := hemb_inj (hxu.symm.trans hyv)
            subst this; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj w' ih =>
            intro hx₁ u v hxu hyv
            have hx₂ : x₂ ∈ c.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj).symm).trans hx₁
            obtain ⟨z, hx₂z, _, hzS⟩ := hc_in_T c hc hne x₂ hx₂
            let zv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨z, ⟨trivial, hzS⟩⟩
            have hx₂eq : x₂ = emb zv := Subtype.ext hx₂z
            have hstep : GS.Adj u zv := by
              have hgaux : Gaux.Adj x₁.1 x₂.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
              rw [hxu, hx₂eq] at hgaux
              exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, u.2.2, by simp, zv.2.2, hgaux⟩)
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hx₂ zv v hx₂eq hyv)
        let goodGS : Set GS.ConnectedComponent := {c' ∈ GS.oddComponents | ∀ y ∈ c'.supp, y.1 ∈ T}
        have hmap : ∀ c ∈ H.oddComponents \ {c0}, ∃ c' ∈ goodGS,
            ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
          intro c hc
          obtain ⟨hc_odd, hc_ne⟩ := hc
          have hne0 : c ≠ c0 := fun h => hc_ne (Set.mem_singleton_iff.mpr h)
          obtain ⟨x0, hx0⟩ := c.nonempty_supp
          obtain ⟨u0, hxu0, _, hu0S⟩ := hc_in_T c hc_odd hne0 x0 hx0
          let u0v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u0, ⟨trivial, hu0S⟩⟩
          have hx0eq : x0 = emb u0v := Subtype.ext hxu0
          let c' : GS.ConnectedComponent := GS.connectedComponentMk u0v
          have hiff : ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
            intro u
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hc_eq : H.connectedComponentMk x0 = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x0).mp hx0
            constructor
            · intro h
              have hr : GS.Reachable u0v u := (SimpleGraph.ConnectedComponent.eq.mp h).symm
              have hhr := hlift_reach u0v u hr
              rw [← hx0eq] at hhr
              exact (SimpleGraph.ConnectedComponent.eq.mpr hhr.symm).trans hc_eq
            · intro h
              have hhr : H.Reachable x0 (emb u) := SimpleGraph.ConnectedComponent.eq.mp (hc_eq.trans h.symm)
              obtain ⟨w⟩ := hhr
              have hr := hproj_walk c hc_odd hne0 x0 (emb u) w hx0 u0v u hx0eq rfl
              exact SimpleGraph.ConnectedComponent.eq.mpr hr.symm
          have hsupp_eq_card : c'.supp.ncard = c.supp.ncard := by
            have himg : emb '' c'.supp = c.supp := by
              ext y
              constructor
              · rintro ⟨u, hu, rfl⟩; exact (hiff u).mp hu
              · intro hy
                obtain ⟨v, hyv, _, hvS⟩ := hc_in_T c hc_odd hne0 y hy
                let vv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨v, ⟨trivial, hvS⟩⟩
                have hyeq : emb vv = y := Subtype.ext hyv.symm
                exact ⟨vv, (hiff vv).mpr (hyeq.symm ▸ hy), hyeq⟩
            rw [← himg, Set.ncard_image_of_injective _ hemb_inj]
          refine ⟨c', ⟨?_, ?_⟩, hiff⟩
          · change Odd c'.supp.ncard; rw [hsupp_eq_card]; exact hc_odd
          · intro u hu
            obtain ⟨v, hveq, hvT, _⟩ := hc_in_T c hc_odd hne0 (emb u) ((hiff u).mp hu)
            have : u.1 = v := Sum.inl.inj hveq
            exact this ▸ hvT
        let φ : ↑(H.oddComponents \ {c0}) → ↑goodGS := fun c => ⟨(hmap c.1 c.2).choose, (hmap c.1 c.2).choose_spec.1⟩
        have hφ_inj : Function.Injective φ := by
          intro c1 c2 h12
          apply Subtype.ext
          have hiff1 := (hmap c1.1 c1.2).choose_spec.2
          have hiff2 := (hmap c2.1 c2.2).choose_spec.2
          have hceq : (hmap c1.1 c1.2).choose = (hmap c2.1 c2.2).choose := congrArg Subtype.val h12
          obtain ⟨u, hu⟩ := (hmap c1.1 c1.2).choose.nonempty_supp
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp ((hiff1 u).mp hu)
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp ((hiff2 u).mp (hceq ▸ hu))
          exact h1.symm.trans h2
        have hdiff_le : (H.oddComponents \ {c0}).ncard ≤ goodGS.ncard := by
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective φ hφ_inj)
        have htot_le : H.oddComponents.ncard ≤ (H.oddComponents \ {c0}).ncard + 1 := by
          have hsub : H.oddComponents ⊆ (H.oddComponents \ {c0}) ∪ {c0} := fun x hx =>
            by by_cases h : x = c0 <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
          calc H.oddComponents.ncard
              ≤ ((H.oddComponents \ {c0}) ∪ {c0}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ (H.oddComponents \ {c0}).ncard + ({c0} : Set H.ConnectedComponent).ncard := Set.ncard_union_le _ _
            _ = (H.oddComponents \ {c0}).ncard + 1 := by rw [Set.ncard_singleton]
        have hgs_bd : goodGS.ncard ≤ S.card + d := htutte S
        omega
      · push Not at hmiss_D
        have hUD : D ≤ U.ncard := by
          let B : Set W := (fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ
          have hBU : B ⊆ U := by rintro _ ⟨j, _, rfl⟩; exact hmiss_D j
          have hBcard : B.ncard = D := by
            rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inr.inj (Sum.inr.inj h)),
                Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
          rw [← hBcard]
          exact Set.ncard_le_ncard hBU (Set.toFinite _)
        have hHleN : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts ≤ N := by
          have hexV : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, ∃ u : V, x.1 = Sum.inl u := by
            intro x
            rcases hx : x.1 with u | (a | j)
            · exact ⟨u, rfl⟩
            · exact (x.2.2 (hx ▸ hmiss_d a)).elim
            · exact (x.2.2 (hx ▸ hmiss_D j)).elim
          let proj : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → V := fun x => (hexV x).choose
          have hinj : Function.Injective proj := fun x y hxy =>
            Subtype.ext ((hexV x).choose_spec.trans ((congrArg Sum.inl hxy).trans (hexV y).choose_spec.symm))
          simpa [N, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective proj hinj
        have hcomp_le : H.oddComponents.ncard ≤ Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts := by
          let pick : H.oddComponents → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun c => c.1.nonempty_supp.some
          have hinj : Function.Injective pick := by
            intro c1 c2 heq
            apply Subtype.ext
            have h1 : H.connectedComponentMk (pick c1) = c1.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp c1.1.nonempty_supp.some_mem
            have h2 : H.connectedComponentMk (pick c2) = c2.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp c2.1.nonempty_supp.some_mem
            rw [← h1, heq, h2]
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective pick hinj)
        have hND : N ≤ D := by dsimp [D]; omega
        omega
  obtain ⟨Maux, hMaux⟩ := SimpleGraph.tutte.mpr hno_viol
  let M : G.Subgraph := {
    verts := {u : V | ∃ v : V, Maux.Adj (Sum.inl u) (Sum.inl v)}
    Adj := fun u v => Maux.Adj (Sum.inl u) (Sum.inl v)
    adj_sub := fun {u v} hadj => hadj.adj_sub
    edge_vert := fun {u v} hadj => ⟨v, hadj⟩
    symm := ⟨fun _ _ hadj => Maux.adj_symm hadj⟩
  }
  have hMmatch : M.IsMatching := by
    intro u ⟨v, huv⟩
    refine ⟨v, huv, fun w huw => ?_⟩
    exact Sum.inl.inj (hMaux.1.eq_of_adj_left huw huv)
  have huncov : (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
    have hmatch_d : ∀ v ∈ T.filter (fun v => v ∉ M.verts), ∃ i : Fin d, Maux.Adj (Sum.inl v) (Sum.inr (Sum.inl i)) := by
      intro v hv
      obtain ⟨hvT, hvM⟩ := Finset.mem_filter.mp hv
      obtain ⟨w, hvw, _⟩ := hMaux.1 (hMaux.2 (Sum.inl v))
      rcases hw : w with u | (i | j)
      · rw [hw] at hvw; exact (hvM ⟨u, hvw⟩).elim
      · rw [hw] at hvw; exact ⟨i, hvw⟩
      · rw [hw] at hvw
        have hadj : Gaux.Adj (Sum.inl v) (Sum.inr (Sum.inr j)) := hvw.adj_sub
        exact (hadj hvT).elim
    let f : {v : V // v ∈ T.filter (fun v => v ∉ M.verts)} → Fin d :=
      fun x => (hmatch_d x.1 x.2).choose
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hx := (hmatch_d x.1 x.2).choose_spec
      have hy := (hmatch_d y.1 y.2).choose_spec
      change Maux.Adj (Sum.inl x.1) (Sum.inr (Sum.inl (f x))) at hx
      change Maux.Adj (Sum.inl y.1) (Sum.inr (Sum.inl (f y))) at hy
      rw [hxy] at hx
      exact Sum.inl.inj (hMaux.1.eq_of_adj_right hx hy)
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  refine ⟨M, hMmatch, ?_⟩
  convert huncov

/-- Sharp concave-quadratic Tutte degree bound:
If every `v ∈ T` has `G.degree v ≥ |V| - D`, then:
- for `d = 1`: `2 * D ≤ |V| + 1` implies `q_T(G - S) ≤ |S| + 1` for ALL `S : Finset V`;
- for `d = 0`: `2 * D ≤ |V|` implies `q_T(G - S) ≤ |S|` for ALL nonempty `S : Finset V`. -/
private lemma tutte_quad_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (D : ℕ) (S : Finset V)
    (hdeg : ∀ v ∈ T, Fintype.card V ≤ G.degree v + D) :
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let r := ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard
    (2 * D ≤ Fintype.card V + 1 → r ≤ S.card + 1) ∧
    (S.Nonempty → 2 * D ≤ Fintype.card V → r ≤ S.card) := by
  intro GS r
  let bad : Finset GS.ConnectedComponent :=
    (Finset.univ : Finset GS.ConnectedComponent).filter (fun c => Odd c.supp.ncard ∧ ∀ x ∈ c.supp, x.1 ∈ T)
  have hr_eq : r = bad.card := by
    change ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = bad.card
    rw [← Set.ncard_coe_finset bad]
    congr 1; ext c; simp [bad, SimpleGraph.oddComponents]
  -- Lower bound on each component c ∈ bad: |c.supp| + |S| ≥ |V| - D + 1
  have hcomp_lb : ∀ c ∈ bad, Fintype.card V + 1 ≤ c.supp.ncard + S.card + D := by
    intro c hc
    obtain ⟨_, hodd, hcT⟩ := Finset.mem_filter.mp hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxT : x.1 ∈ T := hcT x hx
    have hd := hdeg x.1 hxT
    -- Every neighbor y of x.1 in G either lies in S or lies in c.supp!
    let cVerts : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∉ (S : Set V), (⟨v, ⟨trivial, hv⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp)
    have hcVerts_le : cVerts.card ≤ c.supp.ncard := by
      let f : {v : V // v ∈ cVerts} → ↑c.supp := fun v =>
        let h := (Finset.mem_filter.mp v.2).2
        ⟨⟨v.1, ⟨trivial, h.choose⟩⟩, h.choose_spec⟩
      have hinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab)
      have h1 := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
      exact h1
    have hsub : insert x.1 (G.neighborFinset x.1) ⊆ cVerts ∪ S := by
      intro v hv
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
      rw [Finset.mem_union]
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hvS, ?_⟩
        rcases hv with rfl | hadj
        · exact hx
        · have hadjGS : GS.Adj x ⟨v, ⟨trivial, hvS⟩⟩ :=
            SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, hvS, hadj⟩)
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGS).symm).trans hx
    have hcard_ins : (insert x.1 (G.neighborFinset x.1)).card = G.degree x.1 + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x.1), SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [hcard_ins] at hle
    have hun := Finset.card_union_le cVerts S
    omega
  -- Sum of |c.supp| over c ∈ bad plus |S| is at most |V|!
  have hsum_le : (∑ c ∈ bad, c.supp.ncard) + S.card ≤ Fintype.card V := by
    let allC : Finset ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
      bad.biUnion (fun c => c.supp.toFinset)
    have hdisj : (bad : Set GS.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset) := by
      intro c1 _ c2 _ hne
      exact Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent GS hne)
    have hcard_allC : allC.card = ∑ c ∈ bad, c.supp.ncard := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Set.ncard_eq_toFinset_card']
    have hle_verts : allC.card ≤ Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ allC
    have hverts_eq : Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts + S.card = Fintype.card V := by
      rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
      have h1 := Set.ncard_union_eq (disjoint_sdiff_self_left : Disjoint (Set.univ \ (S : Set V)) (S : Set V))
        (Set.toFinite _) (Set.toFinite _)
      rw [Set.sdiff_union_of_subset (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_coe_finset] at h1
      exact h1.symm
    omega
  have hge1 : ∀ c ∈ bad, 1 ≤ c.supp.ncard := by
    intro c hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
  have hr_sum1 : bad.card ≤ ∑ c ∈ bad, c.supp.ncard := by
    calc bad.card = ∑ _c ∈ bad, 1 := by simp
      _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum hge1
  set h := Fintype.card V
  set s := S.card
  rw [hr_eq]
  constructor
  · intro h2D
    by_contra hgt
    have hr2 : s + 2 ≤ bad.card := by omega
    by_cases hs : h ≤ s + D
    · omega
    · have hsum_lb : bad.card * (h + 1 - s - D) ≤ ∑ c ∈ bad, c.supp.ncard := by
        calc bad.card * (h + 1 - s - D) = ∑ _c ∈ bad, (h + 1 - s - D) := by simp
          _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum fun c hc => by have := hcomp_lb c hc; omega
      have hmul : (s + 2) * (h + 1 - s - D) ≤ bad.card * (h + 1 - s - D) := Nat.mul_le_mul_right _ hr2
      set a := h - s - D
      have ha_eq : h + 1 - s - D = a + 1 := by omega
      have hkey : h < s + (s + 2) * (a + 1) := by
        have hmul2 : (s + 2) * (a + 1) = s * a + s + 2 * a + 2 := by ring
        have hsa : 0 ≤ s * a := Nat.zero_le _
        omega
      rw [ha_eq] at hmul hsum_lb
      omega
  · intro hSne h2D
    have hs1 : 1 ≤ s := Finset.card_pos.mpr hSne
    by_contra hgt
    have hr1 : s + 1 ≤ bad.card := by omega
    by_cases hs : h ≤ s + D
    · omega
    · have hsum_lb : bad.card * (h + 1 - s - D) ≤ ∑ c ∈ bad, c.supp.ncard := by
        calc bad.card * (h + 1 - s - D) = ∑ _c ∈ bad, (h + 1 - s - D) := by simp
          _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum fun c hc => by have := hcomp_lb c hc; omega
      have hmul : (s + 1) * (h + 1 - s - D) ≤ bad.card * (h + 1 - s - D) := Nat.mul_le_mul_right _ hr1
      set a := h - s - D
      have ha_eq : h + 1 - s - D = a + 1 := by omega
      have hkey : h < s + (s + 1) * (a + 1) := by
        have hmul2 : (s + 1) * (a + 1) = s * a + s + a + 1 := by ring
        have hsa : a ≤ s * a := Nat.le_mul_of_pos_left a (by omega)
        omega
      rw [ha_eq] at hmul hsum_lb
      omega

/-- **Mendelsohn-Dulmage combination (deficiency ≤ 1)**:
Given `T ⊆ A` and matchings `M1` covering all of `T` and `M2` leaving at most 1 vertex of `A`
uncovered, there exists a matching `M` covering all of `T` and leaving at most 1 vertex of `A` uncovered. -/
private theorem mendelsohn_dulmage_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T A : Finset V) (hTA : T ⊆ A)
    (M1 M2 : G.Subgraph) (hM1 : M1.IsMatching) (hM2 : M2.IsMatching)
    (hcov1 : ∀ v ∈ T, v ∈ M1.verts)
    (hcov2 : (A.filter (fun v => v ∉ M2.verts)).card ≤ 1) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ v ∈ T, v ∈ M.verts) ∧ (A.filter (fun v => v ∉ M.verts)).card ≤ 1 := by
  by_cases hall2 : ∀ v ∈ T, v ∈ M2.verts
  · exact ⟨M2, hM2, hall2, hcov2⟩
  push Not at hall2
  obtain ⟨x, hxT, hx2⟩ := hall2
  have hxA : x ∈ A := hTA hxT
  -- Every v ∈ A \ {x} is in M2.verts!
  have hA_other : ∀ v ∈ A, v ≠ x → v ∈ M2.verts := by
    intro v hvA hvx
    by_contra hv2
    have hsub : ({x, v} : Finset V) ⊆ A.filter (fun w => w ∉ M2.verts) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxA, hx2⟩
      · exact Finset.mem_filter.mpr ⟨hvA, hv2⟩
    have h2 : 2 ≤ (A.filter (fun w => w ∉ M2.verts)).card :=
      (Finset.card_pair hvx.symm).symm ▸ Finset.card_le_card hsub
    omega
  let Hstep : V → V → Prop := fun u v => M1.Adj u v ∨ M2.Adj u v
  let Reach : V → Prop := Relation.ReflTransGen Hstep x
  have hreach_adj : ∀ u v, Hstep u v → (Reach u ↔ Reach v) := by
    intro u v huv
    refine ⟨fun h => h.tail huv, fun h => h.tail ?_⟩
    rcases huv with h1 | h2
    · exact Or.inl (M1.adj_symm h1)
    · exact Or.inr (M2.adj_symm h2)
  -- Define swapped matching M: M1 on Reach, M2 outside Reach
  let M : G.Subgraph := {
    verts := {u : V | (Reach u ∧ u ∈ M1.verts) ∨ (¬ Reach u ∧ u ∈ M2.verts)}
    Adj := fun u v => (Reach u ∧ M1.Adj u v) ∨ (¬ Reach u ∧ M2.Adj u v)
    adj_sub := by
      rintro u v (⟨_, h1⟩ | ⟨_, h2⟩)
      · exact h1.adj_sub
      · exact h2.adj_sub
    edge_vert := by
      rintro u v (⟨hr, h1⟩ | ⟨hnr, h2⟩)
      · exact Or.inl ⟨hr, M1.edge_vert h1⟩
      · exact Or.inr ⟨hnr, M2.edge_vert h2⟩
    symm := ⟨by
      rintro u v (⟨hr, h1⟩ | ⟨hnr, h2⟩)
      · exact Or.inl ⟨(hreach_adj u v (Or.inl h1)).mp hr, M1.adj_symm h1⟩
      · exact Or.inr ⟨fun h => hnr ((hreach_adj u v (Or.inr h2)).mpr h), M2.adj_symm h2⟩⟩
  }
  have hMmatch : M.IsMatching := by
    rintro u (⟨hr, hu1⟩ | ⟨hnr, hu2⟩)
    · obtain ⟨w, huw, huniq⟩ := hM1 hu1
      refine ⟨w, Or.inl ⟨hr, huw⟩, ?_⟩
      rintro w' (⟨_, h1⟩ | ⟨hnr', _⟩)
      · exact huniq w' h1
      · exact (hnr' hr).elim
    · obtain ⟨w, huw, huniq⟩ := hM2 hu2
      refine ⟨w, Or.inr ⟨hnr, huw⟩, ?_⟩
      rintro w' (⟨hr', _⟩ | ⟨_, h2⟩)
      · exact (hnr hr').elim
      · exact huniq w' h2
  have hcovT : ∀ v ∈ T, v ∈ M.verts := by
    intro v hvT
    by_cases hrv : Reach v
    · exact Or.inl ⟨hrv, hcov1 v hvT⟩
    · have hvx : v ≠ x := fun h => hrv (h ▸ Relation.ReflTransGen.refl)
      exact Or.inr ⟨hrv, hA_other v (hTA hvT) hvx⟩
  -- At most one vertex in Reach can be outside M1.verts (unique alternating path from x!)
  have huniq_miss : ∀ y₁ y₂ : V, Reach y₁ → y₁ ∉ M1.verts → Reach y₂ → y₂ ∉ M1.verts → y₁ = y₂ := by
    have hmin_walk : ∀ y, Reach y → y ∉ M1.verts →
        ∃ L : ℕ, ∃ p : ℕ → V, p 0 = x ∧ p L = y ∧ L % 2 = 0 ∧ 0 < L ∧
          ∀ i < L, (i % 2 = 0 → M1.Adj (p i) (p (i + 1))) ∧
                   (i % 2 = 1 → M2.Adj (p i) (p (i + 1))) := by
      intro y hry hy1
      have hyx : y ≠ x := fun h => hy1 (h ▸ hcov1 x hxT)
      have hex := exists_walk_of_rtg hry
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
      have hstep_m : ∀ i < L,
          (i % 2 = 0 → M1.Adj (p i) (p (i + 1))) ∧
          (i % 2 = 1 → M2.Adj (p i) (p (i + 1))) := by
        intro i
        induction i with
        | zero =>
          intro h0
          refine ⟨fun _ => ?_, fun h => by omega⟩
          rcases hp 0 h0 with h1 | h2
          · exact h1
          · exact (hx2 (hp0 ▸ M2.edge_vert h2)).elim
        | succ i ih =>
          intro hi
          obtain ⟨heven, hodd⟩ := ih (by omega)
          constructor
          · intro hmod
            have hprev := hodd (by omega)
            rcases hp (i + 1) hi with h1 | h2
            · exact h1
            · exfalso
              have heq := hM2.eq_of_adj_left h2 (M2.adj_symm hprev)
              exact hnoback i (by omega) heq
          · intro hmod
            have hprev := heven (by omega)
            rcases hp (i + 1) hi with h1 | h2
            · exfalso
              have heq := hM1.eq_of_adj_left h1 (M1.adj_symm hprev)
              exact hnoback i (by omega) heq
            · exact h2
      have hLpos : 0 < L := by
        by_contra h0
        have hL0 : Nat.find hex = 0 := by change L = 0; omega
        rw [hL0] at hpL; exact hyx (hpL.symm.trans hp0)
      have hLeven : L % 2 = 0 := by
        by_contra hodd
        have hlast := (hstep_m (L - 1) (by omega)).1 (by omega)
        have hL1 : L - 1 + 1 = L := by omega
        rw [hL1, hpL] at hlast
        exact hy1 (M1.edge_vert (M1.adj_symm hlast))
      exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_m⟩
    intro y₁ y₂ hr1 hy1 hr2 hy2
    obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk y₁ hr1 hy1
    obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk y₂ hr2 hy2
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
          exact hM1.eq_of_adj_left h1 h2
        · have h1 := (hp₁ t (by omega)).2 hm
          have h2 := (hp₂ t (by omega)).2 hm
          rw [heq] at h1
          exact hM2.eq_of_adj_left h1 h2
    by_cases hlt1 : L₁ < L₂
    · exfalso
      have h1 := hagree L₁ le_rfl (by omega)
      have hstep := (hp₂ L₁ hlt1).1 hL₁ev
      rw [← h1, hp₁L] at hstep
      exact hy1 (M1.edge_vert hstep)
    · by_cases hlt2 : L₂ < L₁
      · exfalso
        have h2 := hagree L₂ (by omega) le_rfl
        have hstep := (hp₁ L₂ hlt2).1 hL₂ev
        rw [h2, hp₂L] at hstep
        exact hy2 (M1.edge_vert hstep)
      · have hLeq : L₁ = L₂ := by omega
        have h3 := hagree L₁ le_rfl (by omega)
        rw [hp₁L, hLeq, hp₂L] at h3
        exact h3
  have hcovA : (A.filter (fun v => v ∉ M.verts)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨hy₁A, hy₁M⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hy₂A, hy₂M⟩ := Finset.mem_filter.mp hy₂
    have hr1 : Reach y₁ := by
      by_contra hnr
      have hne : y₁ ≠ x := fun h => hnr (h ▸ Relation.ReflTransGen.refl)
      exact hy₁M (Or.inr ⟨hnr, hA_other y₁ hy₁A hne⟩)
    have hr2 : Reach y₂ := by
      by_contra hnr
      have hne : y₂ ≠ x := fun h => hnr (h ▸ Relation.ReflTransGen.refl)
      exact hy₂M (Or.inr ⟨hnr, hA_other y₂ hy₂A hne⟩)
    exact huniq_miss y₁ y₂ hr1 (fun h => hy₁M (Or.inl ⟨hr1, h⟩)) hr2 (fun h => hy₂M (Or.inl ⟨hr2, h⟩))
  refine ⟨M, hMmatch, hcovT, ?_⟩
  convert hcovA

end E19Agent9TutteD13

namespace E19Agent9SubcubicD13

/-- Reverse-BFS list-coloring on a connected line-graph `E'` rooted at `e₂ ∈ E'`:
if `deg_{E'}(e₂) < |avail' e₂|` and `∀ e ∈ E' \ {e₂}, deg_{E'}(e) ≤ |avail' e|`,
then `E'` admits a proper list-coloring from `avail'`. -/
private lemma list_color_connected_rooted {n : ℕ} :
    ∀ k : ℕ, ∀ (E' : Finset (Finset (Fin n))) (avail' : Finset (Fin n) → Finset (Fin n))
      (e₂ : Finset (Fin n)),
      E'.card = k →
      e₂ ∈ E' →
      (∀ e ∈ E', Relation.ReflTransGen
        (fun x y => x ∈ E' ∧ y ∈ E' ∧ x ≠ y ∧ (x ∩ y).Nonempty) e e₂) →
      ((E'.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail' e₂).card →
      (∀ e ∈ E', e ≠ e₂ →
        ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail' e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ E', c e ∈ avail' e) ∧
        (∀ a ∈ E', ∀ b ∈ E', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  intro k
  induction k with
  | zero =>
    intro E' _ e₂ hEc he₂ _ _ _
    have := Finset.card_pos.mpr ⟨e₂, he₂⟩; omega
  | succ k ih =>
    intro E' avail' e₂ hEc he₂ hconn hroot hdeg
    by_cases hE1 : E' = {e₂}
    · have hpos : 0 < (avail' e₂).card := by omega
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
      refine ⟨fun _ => γ, fun e he => ?_, fun a ha b hb hne => ?_⟩
      · rw [hE1, Finset.mem_singleton] at he; rw [he]; exact hγ
      · rw [hE1, Finset.mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim
    · let stepS : Finset (Fin n) → Finset (Fin n) → Prop :=
        fun x y => x ∈ E' ∧ y ∈ E' ∧ x ≠ y ∧ (x ∩ y).Nonempty
      have hwalk : ∀ e ∈ E', ∃ d : ℕ, ∃ p : ℕ → Finset (Fin n),
          p 0 = e ∧ p d = e₂ ∧ ∀ i < d, stepS (p i) (p (i + 1)) := by
        intro e he
        have hr := hconn e he
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨0, fun _ => e₂, rfl, rfl, fun _ hi => by omega⟩
        | @head a c hab _ ihw =>
          obtain ⟨d, p, hp0, hpd, hp⟩ := ihw hab.2.1
          refine ⟨d + 1, fun i => if i = 0 then a else p (i - 1), by simp, by simp [hpd], ?_⟩
          intro i hi
          rcases i with _ | i
          · simpa [hp0] using hab
          · simpa using hp i (by omega)
      let dist : Finset (Fin n) → ℕ := fun e =>
        if h : e ∈ E' then Nat.find (hwalk e h) else 0
      have hdist_spec : ∀ e (he : e ∈ E'),
          ∃ p : ℕ → Finset (Fin n), p 0 = e ∧ p (dist e) = e₂ ∧ ∀ i < dist e, stepS (p i) (p (i + 1)) := by
        intro e he; dsimp only [dist]; rw [dif_pos he]; exact Nat.find_spec (hwalk e he)
      have hdist_min : ∀ e (he : e ∈ E') (d : ℕ),
          (∃ p : ℕ → Finset (Fin n), p 0 = e ∧ p d = e₂ ∧ ∀ i < d, stepS (p i) (p (i + 1))) →
          dist e ≤ d := by
        intro e he d h; dsimp only [dist]; rw [dif_pos he]; exact Nat.find_min' (hwalk e he) h
      have hdist_e2 : dist e₂ = 0 := by
        have := hdist_min e₂ he₂ 0 ⟨fun _ => e₂, rfl, rfl, fun _ hi => by omega⟩
        omega
      obtain ⟨emax, hemaxE, hmax⟩ := Finset.exists_max_image E' dist ⟨e₂, he₂⟩
      have hemax_ne : emax ≠ e₂ := by
        intro heq
        have hother : (E'.erase e₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hE1; ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx; by_contra hne
            have : x ∈ E'.erase e₂ := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [h] at this; exact Finset.notMem_empty _ this
          · rintro rfl; exact he₂
        obtain ⟨y, hy⟩ := hother
        have hyE : y ∈ E' := Finset.mem_of_mem_erase hy
        have hyne : y ≠ e₂ := (Finset.mem_erase.mp hy).1
        have hdy_le : dist y ≤ dist emax := hmax y hyE
        rw [heq, hdist_e2] at hdy_le
        obtain ⟨p, hp0, hpd, _⟩ := hdist_spec y hyE
        have hdy0 : dist y = 0 := by omega
        rw [hdy0] at hpd
        exact hyne (hp0.symm.trans hpd)
      have hdist_pos : 0 < dist emax := by
        by_contra h0
        obtain ⟨p, hp0, hpd, _⟩ := hdist_spec emax hemaxE
        have : dist emax = 0 := by omega
        rw [this] at hpd
        exact hemax_ne (hp0.symm.trans hpd)
      obtain ⟨p, hp0, hpd, hpstep⟩ := hdist_spec emax hemaxE
      have hstep0 : stepS emax (p 1) := hp0 ▸ hpstep 0 hdist_pos
      have hdeg_emax_pos : 1 ≤ ((E'.erase emax).filter (fun e' => (e' ∩ emax).Nonempty)).card :=
        Finset.card_pos.mpr ⟨p 1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hstep0.2.2.1.symm, hstep0.2.1⟩, by rw [Finset.inter_comm]; exact hstep0.2.2.2⟩⟩
      have hav_emax_pos : 0 < (avail' emax).card := by
        have := hdeg emax hemaxE hemax_ne; omega
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hav_emax_pos
      -- Color emax FIRST with γ, then update lists on E'' := E'.erase emax!
      let E'' := E'.erase emax
      let avail'' : Finset (Fin n) → Finset (Fin n) := fun e =>
        if (e ∩ emax).Nonempty then (avail' e).erase γ else avail' e
      have hEr_card : E''.card = k := by
        dsimp only [E'']; have := Finset.card_erase_of_mem hemaxE; omega
      have he₂Er : e₂ ∈ E'' := Finset.mem_erase.mpr ⟨hemax_ne.symm, he₂⟩
      have hEr_conn : ∀ e ∈ E'',
          Relation.ReflTransGen (fun x y => x ∈ E'' ∧ y ∈ E'' ∧ x ≠ y ∧ (x ∩ y).Nonempty) e e₂ := by
        intro e he
        have heE : e ∈ E' := Finset.mem_of_mem_erase he
        obtain ⟨q, hq0, hqd, hqstep⟩ := hdist_spec e heE
        have hq_ne : ∀ i ≤ dist e, q i ≠ emax := by
          intro i hi hqeq
          by_cases hi0 : i = 0
          · subst hi0; rw [hq0] at hqeq
            exact (Finset.mem_erase.mp he).1 hqeq
          · have hsub_walk : ∃ r : ℕ → Finset (Fin n), r 0 = emax ∧ r (dist e - i) = e₂ ∧
                ∀ j < dist e - i, stepS (r j) (r (j + 1)) := by
              refine ⟨fun j => q (i + j), by simpa using hqeq, ?_, ?_⟩
              · dsimp only; have : i + (dist e - i) = dist e := by omega
                rw [this]; exact hqd
              · intro j hj
                dsimp only; have h1 : i + (j + 1) = (i + j) + 1 := by omega
                rw [h1]; exact hqstep (i + j) (by omega)
            have hle1 := hdist_min emax hemaxE (dist e - i) hsub_walk
            have hle2 := hmax e heE
            omega
        have hq_in : ∀ i ≤ dist e, q i ∈ E'' := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨hq_ne i hi, ?_⟩
          by_cases hi_eq : i = dist e
          · rw [hi_eq, hqd]; exact he₂
          · exact (hqstep i (by omega)).1
        have hgo : ∀ m ≤ dist e,
            Relation.ReflTransGen (fun x y => x ∈ E'' ∧ y ∈ E'' ∧ x ≠ y ∧ (x ∩ y).Nonempty) (q (dist e - m)) e₂ := by
          intro m
          induction m with
          | zero => intro _; rw [Nat.sub_zero, hqd]
          | succ m ihm =>
            intro hm
            have hs := hqstep (dist e - (m + 1)) (by omega)
            have hidx : dist e - (m + 1) + 1 = dist e - m := by omega
            rw [hidx] at hs
            exact Relation.ReflTransGen.head
              ⟨hq_in _ (by omega), hq_in _ (by omega), hs.2.2.1, hs.2.2.2⟩
              (ihm (by omega))
        have hfull := hgo (dist e) le_rfl
        rw [Nat.sub_self, hq0] at hfull
        exact hfull
      have hdeg_drop : ∀ e ∈ E'',
          ((E''.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card +
            (if (e ∩ emax).Nonempty then 1 else 0) =
          ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card := by
        intro e he
        have hene : e ≠ emax := (Finset.mem_erase.mp he).1
        have hemax_in : emax ∈ E'.erase e := Finset.mem_erase.mpr ⟨hene.symm, hemaxE⟩
        have heq_er : E''.erase e = (E'.erase e).erase emax := Finset.erase_right_comm
        rw [heq_er]
        by_cases hm : (e ∩ emax).Nonempty
        · rw [if_pos hm]
          have hm' : (emax ∩ e).Nonempty := by rwa [Finset.inter_comm]
          have hmem : emax ∈ (E'.erase e).filter (fun e' => (e' ∩ e).Nonempty) :=
            Finset.mem_filter.mpr ⟨hemax_in, hm'⟩
          have hfeq : ((E'.erase e).erase emax).filter (fun e' => (e' ∩ e).Nonempty) =
              ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).erase emax := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfeq, Finset.card_erase_add_one hmem]
        · rw [if_neg hm, add_zero]
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hx⟩, hxm⟩; exact ⟨hx, hxm⟩
          · rintro ⟨hx, hxm⟩
            refine ⟨⟨?_, hx⟩, hxm⟩
            intro hxeq; subst hxeq
            exact hm (by rwa [Finset.inter_comm])
      have hav_drop : ∀ e : Finset (Fin n),
          (avail' e).card ≤ (avail'' e).card + (if (e ∩ emax).Nonempty then 1 else 0) := by
        intro e
        dsimp only [avail'']
        split_ifs with hm
        · by_cases hγe : γ ∈ avail' e
          · have := Finset.card_erase_add_one hγe; omega
          · rw [Finset.erase_eq_of_notMem hγe]; omega
        · omega
      have hroot'' : ((E''.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail'' e₂).card := by
        have hd := hdeg_drop e₂ he₂Er
        have ha := hav_drop e₂
        omega
      have hdeg'' : ∀ e ∈ E'', e ≠ e₂ →
          ((E''.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail'' e).card := by
        intro e he hne
        have hd := hdeg_drop e he
        have ha := hav_drop e
        have hde := hdeg e (Finset.mem_of_mem_erase he) hne
        omega
      obtain ⟨c'', hc''_mem, hc''_prop⟩ := ih E'' avail'' e₂ hEr_card he₂Er hEr_conn hroot'' hdeg''
      let c : Finset (Fin n) → Fin n := fun e => if e = emax then γ else c'' e
      refine ⟨c, ?_, ?_⟩
      · intro e he
        dsimp only [c]
        split_ifs with heq
        · rw [heq]; exact hγ
        · have he'' : e ∈ E'' := Finset.mem_erase.mpr ⟨heq, he⟩
          have hmem := hc''_mem e he''
          dsimp only [avail''] at hmem
          split_ifs at hmem with hm
          · exact Finset.mem_of_mem_erase hmem
          · exact hmem
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq
        by_cases hae : a = emax
        · rw [if_pos hae] at hceq
          have hbe : b ≠ emax := fun h => hne (hae.trans h.symm)
          rw [if_neg hbe] at hceq
          have hb'' : b ∈ E'' := Finset.mem_erase.mpr ⟨hbe, hb⟩
          have hmem := hc''_mem b hb''
          have hbm : (b ∩ emax).Nonempty := by rw [← hae, Finset.inter_comm]; exact hmeet
          dsimp only [avail''] at hmem
          rw [if_pos hbm] at hmem
          exact (Finset.mem_erase.mp hmem).1 hceq.symm
        · rw [if_neg hae] at hceq
          by_cases hbe : b = emax
          · rw [if_pos hbe] at hceq
            have ha'' : a ∈ E'' := Finset.mem_erase.mpr ⟨hae, ha⟩
            have hmem := hc''_mem a ha''
            have ham : (a ∩ emax).Nonempty := hbe ▸ hmeet
            dsimp only [avail''] at hmem
            rw [if_pos ham] at hmem
            exact (Finset.mem_erase.mp hmem).1 hceq
          · rw [if_neg hbe] at hceq
            exact hc''_prop a (Finset.mem_erase.mpr ⟨hae, ha⟩) b (Finset.mem_erase.mpr ⟨hbe, hb⟩) hne hmeet hceq

/-- **Full Subcubic Edge-List Coloring Theorem (Theorem A Engine)**:
For any 2-graph `E` on `Fin n` with `Δ(E) ≤ 3` and list assignment `avail` satisfying
`2 + deg_E(u) + deg_E(v) ≤ 2 * |avail {u, v}|` for every edge `{u, v} ∈ E`,
`E` admits a proper edge-coloring from `avail` (using Vizing's theorem on 3-regular constant-list
components / bridgeless leaf-blocks, and reverse-BFS greedy on non-constant-list components). -/
private theorem list_color_subcubic_edges {n : ℕ} (hn : 0 < n)
    (hvizing3 : ∀ (E₀ : Finset (Finset (Fin n))),
      (∀ e ∈ E₀, e.card = 2) → (∀ v : Fin n, (E₀.filter (fun e => v ∈ e)).card ≤ 3) →
      ∃ c : E₀ → Fin 4, ∀ e₁ e₂ : E₀, e₁ ≠ e₂ → (e₁.val ∩ e₂.val).Nonempty → c e₁ ≠ c e₂) :
    ∀ k : ℕ, ∀ (E : Finset (Finset (Fin n))) (avail : Finset (Fin n) → Finset (Fin n)),
      E.card = k →
      (∀ e ∈ E, e.card = 2) →
      (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ 3) →
      (∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        2 + (E.filter (fun e' => u ∈ e')).card + (E.filter (fun e' => v ∈ e')).card ≤ 2 * (avail e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ E, c e ∈ avail e) ∧
        (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro E avail hEc h2 hdeg3 hlist
    by_cases hE0 : E = ∅
    · exact ⟨fun _ => ⟨0, hn⟩, fun _ h => False.elim (by rw [hE0] at h; exact Finset.notMem_empty _ h),
        fun _ h => False.elim (by rw [hE0] at h; exact Finset.notMem_empty _ h)⟩
    have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
    -- Helper: line-graph degree of e = {u, v} in E equals deg_E(u) + deg_E(v) - 2!
    have hline_deg : ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card =
          (E.filter (fun e' => u ∈ e')).card + (E.filter (fun e' => v ∈ e')).card - 2 := by
      intro e he u hu v hv huv
      have he_eq : e = {u, v} := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2 e he])).symm
      let Su := (E.erase e).filter (fun e' => u ∈ e')
      let Sv := (E.erase e).filter (fun e' => v ∈ e')
      have hdisj : Disjoint Su Sv := by
        rw [Finset.disjoint_left]; intro e' h1 h2'
        have he'ne : e' ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
        have he'E : e' ∈ E := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e' := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (Finset.mem_filter.mp h1).2
          · exact (Finset.mem_filter.mp h2').2
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2 e' he'E])
        exact he'ne (heq.symm.trans he_eq.symm)
      have hunion : Su ∪ Sv = (E.erase e).filter (fun e' => (e' ∩ e).Nonempty) := by
        ext e'; simp only [Su, Sv, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, h1⟩ | ⟨h, h2'⟩)
          · exact ⟨h, ⟨u, Finset.mem_inter.mpr ⟨h1, hu⟩⟩⟩
          · exact ⟨h, ⟨v, Finset.mem_inter.mpr ⟨h2', hv⟩⟩⟩
        · rintro ⟨h, ⟨x, hx⟩⟩
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          rw [he_eq] at hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact Or.inl ⟨h, hx1⟩
          · exact Or.inr ⟨h, hx1⟩
      have hSu_card : Su.card + 1 = (E.filter (fun e' => u ∈ e')).card := by
        have hfeq : Su = (E.filter (fun e' => u ∈ e')).erase e := by
          ext x; simp only [Su, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hu⟩)]
      have hSv_card : Sv.card + 1 = (E.filter (fun e' => v ∈ e')).card := by
        have hfeq : Sv = (E.filter (fun e' => v ∈ e')).erase e := by
          ext x; simp only [Sv, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hv⟩)]
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hc
      omega
    -- Sub-helper: IH applies to ANY strict subset E₁ ⊂ E automatically!
    have hIH_sub : ∀ E₁ ⊂ E,
        ∃ c : Finset (Fin n) → Fin n,
          (∀ e ∈ E₁, c e ∈ avail e) ∧
          (∀ a ∈ E₁, ∀ b ∈ E₁, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
      intro E₁ hss
      have hsub : E₁ ⊆ E := hss.1
      have hlt : E₁.card < k := hEc ▸ Finset.card_lt_card hss
      refine ih E₁.card hlt E₁ avail rfl (fun e he => h2 e (hsub he))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg3 v)) ?_
      intro e he u hu v hv huv
      have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e' => u ∈ e') hsub)
      have h2' := Finset.card_le_card (Finset.filter_subset_filter (fun e' => v ∈ e') hsub)
      have hl := hlist e (hsub he) u hu v hv huv
      omega
    -- Case 1: There exists an edge e₀ ∈ E with line-degree < (avail e₀).card (greedy peel!)
    by_cases hpeel : ∃ e₀ ∈ E, ((E.erase e₀).filter (fun e' => (e' ∩ e₀).Nonempty)).card < (avail e₀).card
    · obtain ⟨e₀, he₀E, hlt⟩ := hpeel
      have hss : E.erase e₀ ⊂ E := Finset.erase_ssubset he₀E
      obtain ⟨c', hc'_mem, hc'_prop⟩ := hIH_sub (E.erase e₀) hss
      let nbrs := (E.erase e₀).filter (fun e' => (e' ∩ e₀).Nonempty)
      let forb := nbrs.image c'
      have hforb_lt : forb.card < (avail e₀).card := Finset.card_image_le.trans_lt hlt
      have hex_γ : (avail e₀ \ forb).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
        omega
      obtain ⟨γ, hγ⟩ := hex_γ
      obtain ⟨hγ_av, hγ_not⟩ := Finset.mem_sdiff.mp hγ
      let c : Finset (Fin n) → Fin n := fun e => if e = e₀ then γ else c' e
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; split_ifs with heq
        · rw [heq]; exact hγ_av
        · exact hc'_mem e (Finset.mem_erase.mpr ⟨heq, he⟩)
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq
        by_cases ha0 : a = e₀
        · rw [if_pos ha0] at hceq
          have hb0 : b ≠ e₀ := fun h => hne (ha0.trans h.symm)
          rw [if_neg hb0] at hceq
          have hbm : (b ∩ e₀).Nonempty := by rw [← ha0, Finset.inter_comm]; exact hmeet
          exact hγ_not (hceq ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, hb⟩, hbm⟩))
        · rw [if_neg ha0] at hceq
          by_cases hb0 : b = e₀
          · rw [if_pos hb0] at hceq
            exact hγ_not (hceq.symm ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, ha⟩, hb0 ▸ hmeet⟩))
          · rw [if_neg hb0] at hceq
            exact hc'_prop a (Finset.mem_erase.mpr ⟨ha0, ha⟩) b (Finset.mem_erase.mpr ⟨hb0, hb⟩) hne hmeet hceq
    -- Now Case 1 failed: EVERY edge e = {u, v} ∈ E has deg_E(u) = 3, deg_E(v) = 3, line-deg = 4, and (avail e).card = 4!
    push Not at hpeel
    have h4_all : ∀ e ∈ E, ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card = 4 ∧ (avail e).card = 4 ∧
        ∀ v ∈ e, (E.filter (fun e' => v ∈ e')).card = 3 := by
      intro e he
      obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp (h2 e he)
      have hu : u ∈ e := heq ▸ by simp
      have hv : v ∈ e := heq ▸ by simp
      have hld := hline_deg e he u hu v hv huv
      have hl := hlist e he u hu v hv huv
      have hge := hpeel e he
      have hdu := hdeg3 u
      have hdv := hdeg3 v
      have hdu1 : 1 ≤ (E.filter (fun e' => u ∈ e')).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
      have hdv1 : 1 ≤ (E.filter (fun e' => v ∈ e')).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
      refine ⟨by omega, by omega, fun w hw => ?_⟩
      rw [heq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> omega
    -- Helper: Vizing 4-coloring of any subset C ⊆ E with a constant 4-list S
    have hconst_color : ∀ C ⊆ E, ∀ S : Finset (Fin n), S.card = 4 →
        ∃ c : Finset (Fin n) → Fin n,
          (∀ e ∈ C, c e ∈ S) ∧
          (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
      intro C hCE S hSc
      obtain ⟨cV, hcV⟩ := hvizing3 C (fun e he => h2 e (hCE he))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hCE)).trans (hdeg3 v))
      let eS : S ≃ Fin 4 := S.equivFin.trans (finCongr hSc)
      let c : Finset (Fin n) → Fin n := fun e => if h : e ∈ C then (eS.symm (cV ⟨e, h⟩)).1 else ⟨0, hn⟩
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; rw [dif_pos he]; exact (eS.symm (cV ⟨e, he⟩)).2
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq; rw [dif_pos ha, dif_pos hb] at hceq
        have hcVeq : cV ⟨a, ha⟩ = cV ⟨b, hb⟩ := eS.symm.injective (Subtype.ext hceq)
        exact hcV ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (Subtype.mk.inj h)) hmeet hcVeq
    -- Define line-graph step on any subset F
    let adjF : Finset (Finset (Fin n)) → Finset (Fin n) → Finset (Fin n) → Prop :=
      fun F x y => x ∈ F ∧ y ∈ F ∧ x ≠ y ∧ (x ∩ y).Nonempty
    -- Case 2a: E is disconnected in the line graph!
    by_cases hconn : ∀ a ∈ E, ∀ b ∈ E, Relation.ReflTransGen (adjF E) a b
    · -- Connected 3-regular graph!
      -- Case 2b: All lists avail e are equal!
      obtain ⟨e₀, he₀E⟩ := hEne
      by_cases hconst : ∀ e ∈ E, avail e = avail e₀
      · obtain ⟨c, hcm, hcp⟩ := hconst_color E (Finset.Subset.refl E) (avail e₀) (h4_all e₀ he₀E).2.1
        exact ⟨c, fun e he => by rw [hconst e he]; exact hcm e he, hcp⟩
      -- Helper: if e₁, e₂ ∈ E are adjacent, avail e₁ ≠ avail e₂, AND E.erase e₁ is connected, DONE via list_color_connected_rooted!
      have hnoncut_win : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → avail e₁ ≠ avail e₂ →
          (∀ e ∈ E.erase e₁, Relation.ReflTransGen (adjF (E.erase e₁)) e e₂) →
          ∃ c : Finset (Fin n) → Fin n,
            (∀ e ∈ E, c e ∈ avail e) ∧
            (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
        intro e₁ he₁E e₂ he₂E hne12 hmeet12 hdiff hconnEr
        have hγ_ex : (avail e₁ \ avail e₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp h
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [(h4_all e₁ he₁E).2.1, (h4_all e₂ he₂E).2.1])
          exact hdiff heq
        obtain ⟨γ, hγ⟩ := hγ_ex
        obtain ⟨hγ1, hγ2⟩ := Finset.mem_sdiff.mp hγ
        let E' := E.erase e₁
        let avail' : Finset (Fin n) → Finset (Fin n) := fun e =>
          if (e ∩ e₁).Nonempty then (avail e).erase γ else avail e
        have he₂E' : e₂ ∈ E' := Finset.mem_erase.mpr ⟨hne12.symm, he₂E⟩
        have hdrop : ∀ e ∈ E',
            ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card +
              (if (e ∩ e₁).Nonempty then 1 else 0) = 4 := by
          intro e he
          have hene : e ≠ e₁ := (Finset.mem_erase.mp he).1
          have heE : e ∈ E := Finset.mem_of_mem_erase he
          have he₁in : e₁ ∈ E.erase e := Finset.mem_erase.mpr ⟨hene.symm, he₁E⟩
          have heq_er : E'.erase e = (E.erase e).erase e₁ := Finset.erase_right_comm
          rw [heq_er]
          have h4 := (h4_all e heE).1
          by_cases hm : (e ∩ e₁).Nonempty
          · rw [if_pos hm]
            have hm' : (e₁ ∩ e).Nonempty := by rwa [Finset.inter_comm]
            have hmem : e₁ ∈ (E.erase e).filter (fun e' => (e' ∩ e).Nonempty) :=
              Finset.mem_filter.mpr ⟨he₁in, hm'⟩
            have hfeq : ((E.erase e).erase e₁).filter (fun e' => (e' ∩ e).Nonempty) =
                ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).erase e₁ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [hfeq, Finset.card_erase_add_one hmem, h4]
          · rw [if_neg hm, add_zero, ← h4]
            congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hx⟩, hxm⟩; exact ⟨hx, hxm⟩
            · rintro ⟨hx, hxm⟩
              refine ⟨⟨?_, hx⟩, hxm⟩
              intro hxeq; subst hxeq; exact hm (by rwa [Finset.inter_comm])
        have hroot : ((E'.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail' e₂).card := by
          have hd := hdrop e₂ he₂E'
          have hm2 : (e₂ ∩ e₁).Nonempty := by rwa [Finset.inter_comm]
          rw [if_pos hm2] at hd
          have hav2 : avail' e₂ = avail e₂ := by
            dsimp only [avail']; rw [if_pos hm2, Finset.erase_eq_of_notMem hγ2]
          rw [hav2, (h4_all e₂ he₂E).2.1]
          omega
        have hdeg' : ∀ e ∈ E', e ≠ e₂ →
            ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail' e).card := by
          intro e he _
          have hd := hdrop e he
          have h4 := (h4_all e (Finset.mem_of_mem_erase he)).2.1
          dsimp only [avail']
          split_ifs with hm
          · rw [if_pos hm] at hd
            by_cases hγe : γ ∈ avail e
            · have := Finset.card_erase_add_one hγe; omega
            · rw [Finset.erase_eq_of_notMem hγe]; omega
          · rw [if_neg hm] at hd; omega
        obtain ⟨c', hc'_mem, hc'_prop⟩ := list_color_connected_rooted E'.card E' avail' e₂ rfl he₂E' hconnEr hroot hdeg'
        let c : Finset (Fin n) → Fin n := fun e => if e = e₁ then γ else c' e
        refine ⟨c, ?_, ?_⟩
        · intro e he; dsimp only [c]; split_ifs with heq
          · rw [heq]; exact hγ1
          · have hmem := hc'_mem e (Finset.mem_erase.mpr ⟨heq, he⟩)
            dsimp only [avail'] at hmem; split_ifs at hmem
            · exact Finset.mem_of_mem_erase hmem
            · exact hmem
        · intro a ha b hb hne hmeet hceq
          dsimp only [c] at hceq
          by_cases ha1 : a = e₁
          · rw [if_pos ha1] at hceq
            have hb1 : b ≠ e₁ := fun h => hne (ha1.trans h.symm)
            rw [if_neg hb1] at hceq
            have hmem := hc'_mem b (Finset.mem_erase.mpr ⟨hb1, hb⟩)
            have hbm : (b ∩ e₁).Nonempty := by rw [← ha1, Finset.inter_comm]; exact hmeet
            dsimp only [avail'] at hmem; rw [if_pos hbm] at hmem
            exact (Finset.mem_erase.mp hmem).1 hceq.symm
          · rw [if_neg ha1] at hceq
            by_cases hb1 : b = e₁
            · rw [if_pos hb1] at hceq
              have hmem := hc'_mem a (Finset.mem_erase.mpr ⟨ha1, ha⟩)
              have ham : (a ∩ e₁).Nonempty := hb1 ▸ hmeet
              dsimp only [avail'] at hmem; rw [if_pos ham] at hmem
              exact (Finset.mem_erase.mp hmem).1 hceq
            · rw [if_neg hb1] at hceq
              exact hc'_prop a (Finset.mem_erase.mpr ⟨ha1, ha⟩) b (Finset.mem_erase.mpr ⟨hb1, hb⟩) hne hmeet hceq
      -- Helper: on any connected subset F ⊆ E where avail is not constant, there exist adjacent e₁, e₂ ∈ F with avail e₁ ≠ avail e₂!
      have hex_adj_diff : ∀ (F : Finset (Finset (Fin n))),
          (∀ a ∈ F, ∀ b ∈ F, Relation.ReflTransGen (adjF F) a b) →
          (∃ a ∈ F, ∃ b ∈ F, avail a ≠ avail b) →
          ∃ e₁ ∈ F, ∃ e₂ ∈ F, e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty ∧ avail e₁ ≠ avail e₂ := by
        intro F hFc ⟨a, haF, b, hbF, hdiff⟩
        have hr := hFc a haF b hbF
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact (hdiff rfl).elim
        | @head x y hxy _ ihw =>
          by_cases hxy_d : avail x ≠ avail y
          · exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2.1, hxy.2.2.2, hxy_d⟩
          · push Not at hxy_d
            exact ihw hxy.2.1 (hxy_d ▸ hdiff)
      -- Case 2c: Check if E has ANY cut-edge (bridge in the line graph)!
      let cutPairs : Finset (Finset (Fin n) × Finset (Finset (Fin n))) :=
        (E ×ˢ E.powerset).filter (fun p =>
          p.2 ⊆ E.erase p.1 ∧ p.2.Nonempty ∧ ((E.erase p.1) \ p.2).Nonempty ∧
          ∀ x ∈ p.2, ∀ y ∈ (E.erase p.1) \ p.2, Disjoint x y)
      by_cases hnocut : cutPairs = ∅
      · -- E is bridgeless! Pick ANY adjacent pair (e₁, e₂) with avail e₁ ≠ avail e₂!
        push Not at hconst
        obtain ⟨e', he'E, hdiff'⟩ := hconst
        obtain ⟨e₁, he₁E, e₂, he₂E, hne12, hmeet12, hdiff12⟩ :=
          hex_adj_diff E hconn ⟨e', he'E, e₀, he₀E, hdiff'⟩
        have hconnEr : ∀ e ∈ E.erase e₁, Relation.ReflTransGen (adjF (E.erase e₁)) e e₂ := by
          intro e he
          by_contra hnot
          let C₁ := (E.erase e₁).filter (fun x => Relation.ReflTransGen (adjF (E.erase e₁)) x e₂)
          let C₂ := (E.erase e₁) \ C₁
          have hC1_sub : C₁ ⊆ E.erase e₁ := Finset.filter_subset _ _
          have hC1_ne : C₁.Nonempty := ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne12.symm, he₂E⟩, Relation.ReflTransGen.refl⟩⟩
          have hC2_ne : C₂.Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hnot (Finset.mem_filter.mp h).2⟩⟩
          have hdisjC : ∀ x ∈ C₁, ∀ y ∈ C₂, Disjoint x y := by
            intro x hx y hy
            by_contra hnd
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨v, hvx, hvy⟩ := hnd
            have hxEr : x ∈ E.erase e₁ := (Finset.mem_filter.mp hx).1
            have hyEr : y ∈ E.erase e₁ := (Finset.mem_sdiff.mp hy).1
            have hyNot : ¬ Relation.ReflTransGen (adjF (E.erase e₁)) y e₂ :=
              fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
            have hne_xy : y ≠ x := fun h => hyNot (h ▸ (Finset.mem_filter.mp hx).2)
            exact hyNot (Relation.ReflTransGen.head ⟨hyEr, hxEr, hne_xy, ⟨v, Finset.mem_inter.mpr ⟨hvy, hvx⟩⟩⟩
              (Finset.mem_filter.mp hx).2)
          have hmem_cut : (e₁, C₁) ∈ cutPairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁E, Finset.mem_powerset.mpr (hC1_sub.trans (Finset.erase_subset _ _))⟩,
              hC1_sub, hC1_ne, hC2_ne, hdisjC⟩
          rw [hnocut] at hmem_cut
          exact Finset.notMem_empty _ hmem_cut
        exact hnoncut_win e₁ he₁E e₂ he₂E hne12 hmeet12 hdiff12 hconnEr
      · -- E has a cut-edge! Pick (e₁, C₁) ∈ cutPairs minimizing C₁.card!
        have hcut_ne : cutPairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnocut
        obtain ⟨⟨e₁, C₁⟩, hcut_mem, hcut_min⟩ := Finset.exists_min_image cutPairs (fun p => p.2.card) hcut_ne
        obtain ⟨hprod, hC1_sub, hC1_ne, hC2_ne, hC12_disj⟩ := Finset.mem_filter.mp hcut_mem
        have he₁E : e₁ ∈ E := (Finset.mem_product.mp hprod).1
        let C₂ := (E.erase e₁) \ C₁
        have hC1_E : C₁ ⊆ E := hC1_sub.trans (Finset.erase_subset _ _)
        have hC2_E : C₂ ⊆ E := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
        -- Find the unique attachment vertex a ∈ e₁ touching C₁ (and b ∈ e₁ touching C₂)!
        obtain ⟨u₁, v₁, huv₁, he₁_eq⟩ := Finset.card_eq_two.mp (h2 e₁ he₁E)
        have hex_touch_C1 : ∃ x ∈ C₁, (x ∩ e₁).Nonempty := by
          obtain ⟨x0, hx0⟩ := hC1_ne
          have hr := hconn x0 (hC1_E hx0) e₁ he₁E
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact ((Finset.mem_erase.mp (hC1_sub hx0)).1 rfl).elim
          | @head x y hxy _ ihw =>
            by_cases hyC1 : y ∈ C₁
            · exact ihw hyC1
            · have hy_e1 : y = e₁ := by
                by_contra hne
                have hyC2 : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxy.2.1⟩, hyC1⟩
                exact Finset.not_disjoint_iff.mpr (by obtain ⟨w, hw⟩ := hxy.2.2.2; exact ⟨w, Finset.mem_inter.mp hw⟩)
                  (hC12_disj x hx0 y hyC2)
              exact ⟨x, hx0, hy_e1 ▸ hxy.2.2.2⟩
        have hex_touch_C2 : ∃ y ∈ C₂, (y ∩ e₁).Nonempty := by
          obtain ⟨y0, hy0⟩ := hC2_ne
          have hr := hconn y0 (hC2_E hy0) e₁ he₁E
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp hy0).1).1 rfl).elim
          | @head x y hxy _ ihw =>
            by_cases hyC2 : y ∈ C₂
            · exact ihw hyC2
            · have hy_e1 : y = e₁ := by
                by_contra hne
                have hyC1 : y ∈ C₁ := by
                  have hyEr : y ∈ E.erase e₁ := Finset.mem_erase.mpr ⟨hne, hxy.2.1⟩
                  by_contra hnot
                  exact hyC2 (Finset.mem_sdiff.mpr ⟨hyEr, hnot⟩)
                exact Finset.not_disjoint_iff.mpr (by obtain ⟨w, hw⟩ := hxy.2.2.2; exact ⟨w, (Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).1⟩)
                  (hC12_disj y hyC1 x hy0)
              exact ⟨x, hy0, hy_e1 ▸ hxy.2.2.2⟩
        -- Deduce unique vertex a ∈ e₁ touched by C₁ (the other vertex b ∈ e₁ is NOT in any edge of C₁!)
        have hattach : ∃ a b : Fin n, a ≠ b ∧ e₁ = {a, b} ∧
            (∀ x ∈ C₁, b ∉ x) ∧ (∀ y ∈ C₂, a ∉ y) := by
          obtain ⟨x1, hx1C1, ⟨a, ha⟩⟩ := hex_touch_C1
          obtain ⟨hax1, hae1⟩ := Finset.mem_inter.mp ha
          obtain ⟨y2, hy2C2, ⟨b, hb⟩⟩ := hex_touch_C2
          obtain ⟨hby2, hbe1⟩ := Finset.mem_inter.mp hb
          have hab : a ≠ b := by
            intro heq; subst heq
            exact Finset.disjoint_left.mp (hC12_disj x1 hx1C1 y2 hy2C2) hax1 hby2
          have he1_ab : e₁ = {a, b} := by
            have hsub : ({a, b} : Finset (Fin n)) ⊆ e₁ := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, h2 e₁ he₁E])).symm
          exact ⟨a, b, hab, he1_ab,
            fun x hx hbx => Finset.disjoint_left.mp (hC12_disj x hx y2 hy2C2) hbx hby2,
            fun y hy hay => Finset.disjoint_left.mp (hC12_disj x1 hx1C1 y hy) hax1 hay⟩
        obtain ⟨a, b, hab, he1_ab, hC1_nob, hC2_noa⟩ := hattach
        -- Check whether avail is constant on C₁!
        obtain ⟨c₀, hc₀C1⟩ := hC1_ne
        by_cases hC1_const : ∀ e ∈ C₁, avail e = avail c₀
        · -- Case β: avail is CONSTANT (= S, |S| = 4) on C₁!
          -- Color E_rest := E \ C₁ by IH, then Vizing-color C₁ with S and swap c_rest(e₁) away from vertex a!
          let Erest := E \ C₁
          have hErest_ss : Erest ⊂ E := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have hc0_in : c₀ ∈ Erest := heq ▸ hC1_E hc₀C1
            exact (Finset.mem_sdiff.mp hc0_in).2 hc₀C1
          obtain ⟨c_rest, hcr_mem, hcr_prop⟩ := hIH_sub Erest hErest_ss
          let S := avail c₀
          have hSc : S.card = 4 := (h4_all c₀ (hC1_E hc₀C1)).2.1
          obtain ⟨c1, hc1_mem, hc1_prop⟩ := hconst_color C₁ hC1_E S hSc
          -- At vertex a, C₁ has at most 2 edges (since deg_E(a) = 3 and e₁ ∈ E \ C₁ contains a!)
          let used_a : Finset (Fin n) := (C₁.filter (fun e => a ∈ e)).image c1
          have hused_lt : used_a.card < S.card := by
            have he₁_notC1 : e₁ ∉ C₁ := fun h => (Finset.mem_erase.mp (hC1_sub h)).1 rfl
            have hsub_a : C₁.filter (fun e => a ∈ e) ⊆ (E.filter (fun e => a ∈ e)).erase e₁ := by
              intro e he
              obtain ⟨heC1, hae⟩ := Finset.mem_filter.mp he
              exact Finset.mem_erase.mpr ⟨fun h => he₁_notC1 (h ▸ heC1), Finset.mem_filter.mpr ⟨hC1_E heC1, hae⟩⟩
            have hle := Finset.card_le_card hsub_a
            have ha_e1 : a ∈ e₁ := he1_ab ▸ by simp
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₁E, ha_e1⟩), (h4_all e₁ he₁E).2.2 a ha_e1] at hle
            exact Finset.card_image_le.trans_lt (by omega)
          have hδ_ex : (S \ used_a).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
            omega
          obtain ⟨δ, hδ⟩ := hδ_ex
          obtain ⟨hδS, hδ_not⟩ := Finset.mem_sdiff.mp hδ
          let γ₀ := c_rest e₁
          -- Swap γ₀ ↔ δ in c1 (only if γ₀ ∈ S!)
          let c1' : Finset (Fin n) → Fin n := fun e =>
            if γ₀ ∈ S then
              if c1 e = γ₀ then δ else if c1 e = δ then γ₀ else c1 e
            else c1 e
          have hc1'_mem : ∀ e ∈ C₁, c1' e ∈ S := by
            intro e he; dsimp only [c1']
            split_ifs with h1 h2' h3
            · exact hδS
            · exact h1
            · exact hc1_mem e he
            · exact hc1_mem e he
          have hc1'_prop : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → (x ∩ y).Nonempty → c1' x ≠ c1' y := by
            intro x hx y hy hne hmeet heq
            have hne_c := hc1_prop x hx y hy hne hmeet
            dsimp only [c1'] at heq
            by_cases hγS : γ₀ ∈ S
            · rw [if_pos hγS, if_pos hγS] at heq
              apply hne_c
              by_cases hx1 : c1 x = γ₀
              · rw [if_pos hx1] at heq
                by_cases hy1 : c1 y = γ₀
                · exact hx1.trans hy1.symm
                · rw [if_neg hy1] at heq
                  by_cases hy2 : c1 y = δ
                  · rw [if_pos hy2] at heq; exact (hy1 (hy2.trans heq)).elim
                  · rw [if_neg hy2] at heq; exact (hy2 heq.symm).elim
              · rw [if_neg hx1] at heq
                by_cases hx2 : c1 x = δ
                · rw [if_pos hx2] at heq
                  by_cases hy1 : c1 y = γ₀
                  · rw [if_pos hy1] at heq; exact (hx1 (hx2.trans heq.symm)).elim
                  · rw [if_neg hy1] at heq
                    by_cases hy2 : c1 y = δ
                    · exact hx2.trans hy2.symm
                    · rw [if_neg hy2] at heq; exact (hy1 heq.symm).elim
                · rw [if_neg hx2] at heq
                  by_cases hy1 : c1 y = γ₀
                  · rw [if_pos hy1] at heq; exact (hx2 heq).elim
                  · rw [if_neg hy1] at heq
                    by_cases hy2 : c1 y = δ
                    · rw [if_pos hy2] at heq; exact (hx1 heq).elim
                    · rw [if_neg hy2] at heq; exact heq
            · rw [if_neg hγS, if_neg hγS] at heq; exact hne_c heq
          have hc1'_no_γ0 : ∀ e ∈ C₁, a ∈ e → c1' e ≠ γ₀ := by
            intro e he hae hceq
            have hne_δ : c1 e ≠ δ := fun h => hδ_not (h ▸ Finset.mem_image_of_mem c1 (Finset.mem_filter.mpr ⟨he, hae⟩))
            dsimp only [c1'] at hceq
            by_cases hγS : γ₀ ∈ S
            · rw [if_pos hγS] at hceq
              by_cases h1 : c1 e = γ₀
              · rw [if_pos h1] at hceq
                -- δ = γ₀, impossible because h1 says c1 e = γ₀ = δ contradicting hne_δ!
                exact hne_δ (h1.trans hceq.symm)
              · rw [if_neg h1, if_neg hne_δ] at hceq; exact h1 hceq
            · rw [if_neg hγS] at hceq
              exact hγS (hceq ▸ hc1_mem e he)
          -- Combine c1' on C₁ and c_rest on Erest!
          let c : Finset (Fin n) → Fin n := fun e => if e ∈ C₁ then c1' e else c_rest e
          refine ⟨c, ?_, ?_⟩
          · intro e he; dsimp only [c]; split_ifs with h
            · rw [hC1_const e h]; exact hc1'_mem e h
            · exact hcr_mem e (Finset.mem_sdiff.mpr ⟨he, h⟩)
          · intro x hx y hy hne hmeet hceq
            dsimp only [c] at hceq
            by_cases hx1 : x ∈ C₁ <;> by_cases hy1 : y ∈ C₁
            · rw [if_pos hx1, if_pos hy1] at hceq
              exact hc1'_prop x hx1 y hy1 hne hmeet hceq
            · rw [if_pos hx1, if_neg hy1] at hceq
              -- y ∈ Erest = C₂ ∪ {e₁}. Since x ∈ C₁ and y intersects x, y CANNOT be in C₂, so y = e₁!
              have hye1 : y = e₁ := by
                by_contra hney
                have hyC2 : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hney, hy⟩, hy1⟩
                obtain ⟨w, hw⟩ := hmeet
                exact Finset.disjoint_left.mp (hC12_disj x hx1 y hyC2) (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
              -- Since x ∈ C₁ intersects e₁ = {a, b} and b ∉ x, we must have a ∈ x!
              have hax : a ∈ x := by
                obtain ⟨w, hw⟩ := hmeet
                obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
                rw [hye1, he1_ab] at hwy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwy
                rcases hwy with rfl | rfl
                · exact hwx
                · exact (hC1_nob x hx1 hwx).elim
              rw [hye1] at hceq
              exact hc1'_no_γ0 x hx1 hax hceq
            · rw [if_neg hx1, if_pos hy1] at hceq
              have hxe1 : x = e₁ := by
                by_contra hnex
                have hxC2 : x ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hnex, hx⟩, hx1⟩
                obtain ⟨w, hw⟩ := hmeet
                exact Finset.disjoint_left.mp (hC12_disj y hy1 x hxC2) (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
              have hay : a ∈ y := by
                obtain ⟨w, hw⟩ := hmeet
                obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
                rw [hxe1, he1_ab] at hwx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwx
                rcases hwx with rfl | rfl
                · exact hwy
                · exact (hC1_nob y hy1 hwy).elim
              rw [hxe1] at hceq
              exact hc1'_no_γ0 y hy1 hay hceq.symm
            · rw [if_neg hx1, if_neg hy1] at hceq
              exact hcr_prop x (Finset.mem_sdiff.mpr ⟨hx, hx1⟩) y (Finset.mem_sdiff.mpr ⟨hy, hy1⟩) hne hmeet hceq
        · -- Case α: avail is NOT constant on C₁!
          -- First prove C₁ is connected (since a is the unique attachment vertex of C₁ to E \ C₁!)
          have hC1_conn : ∀ x ∈ C₁, ∀ y ∈ C₁, Relation.ReflTransGen (adjF C₁) x y := by
            -- Every x ∈ C₁ reaches some edge of C₁ containing a, and any two edges containing a intersect at a!
            have hreach_a : ∀ x ∈ C₁, ∃ z ∈ C₁, a ∈ z ∧ Relation.ReflTransGen (adjF C₁) x z := by
              intro x hx
              have hr := hconn x (hC1_E hx) e₁ he₁E
              induction hr using Relation.ReflTransGen.head_induction_on with
              | refl => exact ((Finset.mem_erase.mp (hC1_sub hx)).1 rfl).elim
              | @head u' v' huv' _ ihw =>
                by_cases hvC1 : v' ∈ C₁
                · obtain ⟨z, hzC1, haz, hrz⟩ := ihw hvC1
                  exact ⟨z, hzC1, haz, Relation.ReflTransGen.head ⟨hx, hvC1, huv'.2.2.1, huv'.2.2.2⟩ hrz⟩
                · have hve1 : v' = e₁ := by
                    by_contra hne
                    have hvC2 : v' ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, huv'.2.1⟩, hvC1⟩
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    exact Finset.disjoint_left.mp (hC12_disj u' hx v' hvC2) (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
                  have hau' : a ∈ u' := by
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
                    rw [hve1, he1_ab] at hw2; simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
                    rcases hw2 with rfl | rfl
                    · exact hw1
                    · exact (hC1_nob u' hx hw1).elim
                  exact ⟨u', hx, hau', Relation.ReflTransGen.refl⟩
            intro x hx y hy
            obtain ⟨zx, hzx, hazx, hrx⟩ := hreach_a x hx
            obtain ⟨zy, hzy, hazy, hry⟩ := hreach_a y hy
            -- Reverse hry (since adjF C₁ is symmetric!)
            have hsym : ∀ u' v', Relation.ReflTransGen (adjF C₁) u' v' → Relation.ReflTransGen (adjF C₁) v' u' := by
              intro u' v' h
              induction h using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head p q hpq _ ihs =>
                exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
            by_cases hzeq : zx = zy
            · exact hrx.trans (hzeq ▸ hsym y zy hry)
            · exact (hrx.tail ⟨hzx, hzy, hzeq, ⟨a, Finset.mem_inter.mpr ⟨hazx, hazy⟩⟩⟩).trans (hsym y zy hry)
          push Not at hC1_const
          obtain ⟨c1', hc1'C1, hdiff_c1⟩ := hC1_const
          obtain ⟨e₁', he₁'C1, e₂', he₂'C1, hne12', hmeet12', hdiff12'⟩ :=
            hex_adj_diff C₁ hC1_conn ⟨c1', hc1'C1, c₀, hc₀C1, hdiff_c1⟩
          -- Prove E.erase e₁' IS connected (by minimality of C₁.card!)
          have he₁'E : e₁' ∈ E := hC1_E he₁'C1
          have he₂'E : e₂' ∈ E := hC1_E he₂'C1
          have hconnEr' : ∀ e ∈ E.erase e₁', Relation.ReflTransGen (adjF (E.erase e₁')) e e₂' := by
            intro e he
            by_contra hnot
            let D₁ := (E.erase e₁').filter (fun x => Relation.ReflTransGen (adjF (E.erase e₁')) x e₂')
            let D₂ := (E.erase e₁') \ D₁
            have hD1_sub : D₁ ⊆ E.erase e₁' := Finset.filter_subset _ _
            have hD1_ne : D₁.Nonempty := ⟨e₂', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne12'.symm, he₂'E⟩, Relation.ReflTransGen.refl⟩⟩
            have hD2_ne : D₂.Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hnot (Finset.mem_filter.mp h).2⟩⟩
            have hD12_disj : ∀ x ∈ D₁, ∀ y ∈ D₂, Disjoint x y := by
              intro x hx y hy
              by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
              obtain ⟨w, hwx, hwy⟩ := hnd
              have hxEr := (Finset.mem_filter.mp hx).1
              have hyEr := (Finset.mem_sdiff.mp hy).1
              have hyNot : ¬ Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' :=
                fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
              have hne_xy : y ≠ x := fun h => hyNot (h ▸ (Finset.mem_filter.mp hx).2)
              exact hyNot (Relation.ReflTransGen.head ⟨hyEr, hxEr, hne_xy, ⟨w, Finset.mem_inter.mpr ⟨hwy, hwx⟩⟩⟩
                (Finset.mem_filter.mp hx).2)
            -- Every y ∈ C₂ reaches e₁ inside C₂ ∪ {e₁} ⊆ E.erase e₁'
            have hC2_to_e1 : ∀ y ∈ C₂, Relation.ReflTransGen (adjF (E.erase e₁')) y e₁ := by
              intro y hy
              have hr := hconn y (hC2_E hy) e₁ he₁E
              induction hr using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head u' v' huv' _ ihw =>
                have hu'Er : u' ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ he₁'C1), hC2_E hy⟩
                by_cases hvC2 : v' ∈ C₂
                · have hv'Er : v' ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hvC2).2 (h ▸ he₁'C1), hC2_E hvC2⟩
                  exact Relation.ReflTransGen.head ⟨hu'Er, hv'Er, huv'.2.2.1, huv'.2.2.2⟩ (ihw hvC2)
                · have hve1 : v' = e₁ := by
                    by_contra hne
                    have hvC1 : v' ∈ C₁ := by
                      by_contra hnot1; exact hvC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, huv'.2.1⟩, hnot1⟩)
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    exact Finset.disjoint_left.mp (hC12_disj v' hvC1 u' hy) (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
                  have he1Er : e₁ ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC1_sub he₁'C1)).1 h.symm, he₁E⟩
                  exact Relation.ReflTransGen.head ⟨hu'Er, he1Er, hve1 ▸ huv'.2.2.1, hve1 ▸ huv'.2.2.2⟩ Relation.ReflTransGen.refl
            have he1Er : e₁ ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC1_sub he₁'C1)).1 h.symm, he₁E⟩
            -- Whichever of D₁, D₂ does NOT contain e₁ is disjoint from C₂ ∪ {e₁}, hence ⊆ C₁.erase e₁', contradicting hcut_min!
            by_cases he1D1 : e₁ ∈ D₁
            · have hD2_sub_C1 : D₂ ⊆ C₁.erase e₁' := by
                intro y hy
                have hyEr : y ∈ E.erase e₁' := (Finset.mem_sdiff.mp hy).1
                have hyNotD1 : ¬ Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' :=
                  fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
                have hy_ne1 : y ≠ e₁ := fun h => hyNotD1 (h ▸ (Finset.mem_filter.mp he1D1).2)
                have hy_notC2 : y ∉ C₂ := fun hyC2 => hyNotD1 ((hC2_to_e1 y hyC2).trans (Finset.mem_filter.mp he1D1).2)
                have hyC1 : y ∈ C₁ := by
                  by_contra hnot1
                  exact hy_notC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne1, Finset.mem_of_mem_erase hyEr⟩, hnot1⟩)
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyEr).1, hyC1⟩
              have hD2_mem : (e₁', D₂) ∈ cutPairs := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁'E, Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset _ _))⟩,
                  Finset.sdiff_subset, hD2_ne, ?_, ?_⟩
                · have : (E.erase e₁') \ D₂ = D₁ := by
                    ext x; simp only [D₂, Finset.mem_sdiff]; constructor
                    · rintro ⟨hx, hnot⟩; by_contra h; exact hnot ⟨hx, h⟩
                    · intro hx; exact ⟨hD1_sub hx, fun h => h.2 hx⟩
                  rw [this]; exact hD1_ne
                · intro x hx y hy
                  have hyD1 : y ∈ D₁ := by
                    have hyEr := (Finset.mem_sdiff.mp hy).1
                    by_contra hnot1; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hyEr, hnot1⟩)
                  exact (hD12_disj y hyD1 x hx).symm
              have hmin := hcut_min (e₁', D₂) hD2_mem
              have hlt := Finset.card_le_card hD2_sub_C1
              have her := Finset.card_erase_of_mem he₁'C1
              have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨c₀, hc₀C1⟩
              dsimp only at hmin; omega
            · -- e₁ ∉ D₁, so D₁ ⊆ C₁.erase e₁' (since any y ∈ C₂ reaching e₁ reaches D₂, wait: if y ∈ C₂ were in D₁, e₁ would be in D₁!)
              have hD1_sub_C1 : D₁ ⊆ C₁.erase e₁' := by
                intro y hy
                have hyEr : y ∈ E.erase e₁' := (Finset.mem_filter.mp hy).1
                have hy_reach : Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' := (Finset.mem_filter.mp hy).2
                have hy_ne1 : y ≠ e₁ := fun h => he1D1 (h ▸ hy)
                have hy_notC2 : y ∉ C₂ := by
                  intro hyC2
                  -- Reverse hC2_to_e1 y hyC2 to go from e₁ to y, then to e₂'!
                  have hsym : ∀ u' v', Relation.ReflTransGen (adjF (E.erase e₁')) u' v' →
                      Relation.ReflTransGen (adjF (E.erase e₁')) v' u' := by
                    intro u' v' h
                    induction h using Relation.ReflTransGen.head_induction_on with
                    | refl => exact Relation.ReflTransGen.refl
                    | @head p q hpq _ ihs =>
                      exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
                  exact he1D1 (Finset.mem_filter.mpr ⟨he1Er, (hsym y e₁ (hC2_to_e1 y hyC2)).trans hy_reach⟩)
                have hyC1 : y ∈ C₁ := by
                  by_contra hnot1
                  exact hy_notC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne1, Finset.mem_of_mem_erase hyEr⟩, hnot1⟩)
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyEr).1, hyC1⟩
              have hD1_mem : (e₁', D₁) ∈ cutPairs :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁'E, Finset.mem_powerset.mpr (hD1_sub.trans (Finset.erase_subset _ _))⟩,
                  hD1_sub, hD1_ne, hD2_ne, hD12_disj⟩
              have hmin := hcut_min (e₁', D₁) hD1_mem
              have hlt := Finset.card_le_card hD1_sub_C1
              have her := Finset.card_erase_of_mem he₁'C1
              have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨c₀, hc₀C1⟩
              dsimp only at hmin; omega
          exact hnoncut_win e₁' he₁'E e₂' he₂'E hne12' hmeet12' hdiff12' hconnEr'
    · -- Case 2a: E is DISCONNECTED! Split into connected component E₁ and E₂ := E \ E₁!
      push Not at hconn
      obtain ⟨a0, ha0E, b0, hb0E, hnot_reach⟩ := hconn
      let E₁ := E.filter (fun x => Relation.ReflTransGen (adjF E) x a0)
      let E₂ := E \ E₁
      have hE1_ss : E₁ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hb0_in : b0 ∈ E₁ := heq ▸ hb0E
        have hsym : ∀ u' v', Relation.ReflTransGen (adjF E) u' v' → Relation.ReflTransGen (adjF E) v' u' := by
          intro u' v' h
          induction h using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head p q hpq _ ihs =>
            exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
        exact hnot_reach (hsym b0 a0 (Finset.mem_filter.mp hb0_in).2)
      have hE2_ss : E₂ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
        have ha0_in : a0 ∈ E₂ := heq ▸ ha0E
        exact (Finset.mem_sdiff.mp ha0_in).2 (Finset.mem_filter.mpr ⟨ha0E, Relation.ReflTransGen.refl⟩)
      obtain ⟨c1, hc1_mem, hc1_prop⟩ := hIH_sub E₁ hE1_ss
      obtain ⟨c2, hc2_mem, hc2_prop⟩ := hIH_sub E₂ hE2_ss
      let c : Finset (Fin n) → Fin n := fun e => if e ∈ E₁ then c1 e else c2 e
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; split_ifs with h
        · exact hc1_mem e h
        · exact hc2_mem e (Finset.mem_sdiff.mpr ⟨he, h⟩)
      · intro x hx y hy hne hmeet hceq
        dsimp only [c] at hceq
        by_cases hx1 : x ∈ E₁ <;> by_cases hy1 : y ∈ E₁
        · rw [if_pos hx1, if_pos hy1] at hceq; exact hc1_prop x hx1 y hy1 hne hmeet hceq
        · have hy_r : Relation.ReflTransGen (adjF E) y a0 :=
            Relation.ReflTransGen.head ⟨hy, hx, hne.symm, by rw [Finset.inter_comm]; exact hmeet⟩ (Finset.mem_filter.mp hx1).2
          exact hy1 (Finset.mem_filter.mpr ⟨hy, hy_r⟩)
        · have hx_r : Relation.ReflTransGen (adjF E) x a0 :=
            Relation.ReflTransGen.head ⟨hx, hy, hne, hmeet⟩ (Finset.mem_filter.mp hy1).2
          exact hx1 (Finset.mem_filter.mpr ⟨hx, hx_r⟩)
        · rw [if_neg hx1, if_neg hy1] at hceq
          exact hc2_prop x (Finset.mem_sdiff.mpr ⟨hx, hx1⟩) y (Finset.mem_sdiff.mpr ⟨hy, hy1⟩) hne hmeet hceq

end E19Agent9SubcubicD13

/-
## Section 3: Linear-Space Identities and Sharpened Theorem C (Potential-Guided Hybrid Peeling + Vizing)
-/

namespace E19Agent9D13

private lemma pair_unique_block {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Finset (Fin n)} (ha : a ∈ L) (hb : b ∈ L)
    {u v : Fin n} (huv : u ≠ v) (hua : u ∈ a) (hva : v ∈ a) (hub : u ∈ b) (hvb : v ∈ b) :
    a = b := by
  by_contra hne
  have hsub : ({u, v} : Finset (Fin n)) ⊆ a ∩ b := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hua, hub⟩
    · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have hc : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
    exact hc ▸ Finset.card_le_card hsub
  have h1 := hlin a ha b hb hne
  omega

private lemma deg_partition {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ∑ e ∈ L.filter (fun a => v ∈ a), (e.card - 1) = n - 1 := by
  have hdisj : ((L.filter (fun a => v ∈ a)) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun e => e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    show Disjoint (e₁.erase v) (e₂.erase v)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨hwne, hwe₁⟩ := Finset.mem_erase.mp hw₁
    obtain ⟨_, hwe₂⟩ := Finset.mem_erase.mp hw₂
    obtain ⟨he₁L, hve₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂L, hve₂⟩ := Finset.mem_filter.mp he₂
    exact hne (pair_unique_block hlin he₁L he₂L hwne hwe₁ hve₁ hwe₂ hve₂)
  have hunion : (L.filter (fun a => v ∈ a)).biUnion (fun e => e.erase v) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hwne, _⟩; exact hwne
    · intro hwne
      obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwne.symm
      exact ⟨e, ⟨heL, hve⟩, hwne, hwe⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  rw [← hcard]
  refine Finset.sum_congr rfl fun e he => ?_
  exact (Finset.card_erase_of_mem (Finset.mem_filter.mp he).2).symm

private lemma deg2_add_large {n : ℕ} {L : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ((L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)).card +
      ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) = n - 1 := by
  let S := L.filter (fun a => v ∈ a)
  let S2 := (L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)
  let S3 := (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro a ha2 ha3
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
    have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha3).1).2
    omega
  have hunion : S2 ∪ S3 = S := by
    ext a
    simp only [S, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨haL, _⟩, hva⟩ | ⟨⟨haL, _⟩, hva⟩) <;> exact ⟨haL, hva⟩
    · rintro ⟨haL, hva⟩
      have hge := hsize a haL
      by_cases h2 : a.card = 2
      · exact Or.inl ⟨⟨haL, h2⟩, hva⟩
      · exact Or.inr ⟨⟨haL, by omega⟩, hva⟩
  have hpart := deg_partition hlin hcov v
  change ∑ e ∈ S, (e.card - 1) = n - 1 at hpart
  rw [← hunion, Finset.sum_union hdisj] at hpart
  have hS2 : ∑ e ∈ S2, (e.card - 1) = S2.card := by
    calc ∑ e ∈ S2, (e.card - 1) = ∑ _e ∈ S2, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          omega
      _ = S2.card := by simp
  rw [hS2] at hpart
  exact hpart

private lemma deg2_add_two_t_le {n : ℕ} {L : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ((L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)).card +
      2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card ≤ n - 1 := by
  have hpart := deg2_add_large hsize hlin hcov v
  have hge : 2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card ≤
      ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) := by
    calc 2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card
        = ∑ _a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          omega
  omega

/-- Sublinear slack lemma: if `m = |L3| ≥ 2`, `1 ≤ K`, and either `m ≤ K * (2 * K + 1)` or
`∀ v, t(v) ≤ K`, then outside any block `B ∈ L3`, `∑_{v ∉ B} min(t(v), K) ≥ m`. -/
private lemma sum_min_t_ge_m {n : ℕ} {L3 : Finset (Finset (Fin n))}
    (h3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hm2 : 2 ≤ L3.card)
    (K : ℕ) (hK1 : 1 ≤ K)
    (hK : L3.card ≤ K * (2 * K + 1) ∨ ∀ v : Fin n, (L3.filter (fun a => v ∈ a)).card ≤ K)
    {B : Finset (Fin n)} (hB : B ∈ L3) :
    L3.card ≤ ∑ v ∈ (Finset.univ \ B), min ((L3.filter (fun a => v ∈ a)).card) K := by
  let U : Finset (Fin n) := Finset.univ \ B
  let R : Finset (Finset (Fin n)) := L3.erase B
  have hRcard : R.card = L3.card - 1 := Finset.card_erase_of_mem hB
  let t : Fin n → ℕ := fun v => (L3.filter (fun a => v ∈ a)).card
  have ht_eq_R : ∀ v ∈ U, t v = (R.filter (fun a => v ∈ a)).card := by
    intro v hv
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    dsimp only [t, R]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨haL, hva⟩; exact ⟨⟨fun h => hvB (h ▸ hva), haL⟩, hva⟩
    · rintro ⟨⟨_, haL⟩, hva⟩; exact ⟨haL, hva⟩
  have hAU_ge2 : ∀ A ∈ R, 2 ≤ (A ∩ U).card := by
    intro A hA
    obtain ⟨hne, hAL⟩ := Finset.mem_erase.mp hA
    have hA3 := h3 A hAL
    have hAB := hlin A hAL B hB hne
    have hsplit : (A ∩ U).card + (A ∩ B).card = A.card := by
      have hd : Disjoint (A ∩ U) (A ∩ B) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
      have hu : (A ∩ U) ∪ (A ∩ B) = A := by
        ext x; simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    omega
  have hsum_t_S : ∀ S ⊆ U, ∑ v ∈ S, t v = ∑ A ∈ R, (A ∩ S).card := by
    intro S hSU
    calc ∑ v ∈ S, t v = ∑ v ∈ S, (R.filter (fun A => v ∈ A)).card :=
          Finset.sum_congr rfl fun v hv => ht_eq_R v (hSU hv)
      _ = ∑ v ∈ S, ∑ A ∈ R, (if v ∈ A then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ A ∈ R, ∑ v ∈ S, (if v ∈ A then 1 else 0) := Finset.sum_comm
      _ = ∑ A ∈ R, (A ∩ S).card := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext v; simp [Finset.mem_inter, and_comm]
  rcases hK with hKm | hKdeg
  · let H : Finset (Fin n) := U.filter (fun v => K ≤ t v)
    let L_set : Finset (Fin n) := U.filter (fun v => ¬ (K ≤ t v))
    have hHL_disj : Disjoint H L_set := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hHL_union : H ∪ L_set = U := by
      ext v; simp only [H, L_set, Finset.mem_union, Finset.mem_filter]; tauto
    have hsplit_sum : ∑ v ∈ U, min (t v) K = H.card * K + ∑ v ∈ L_set, t v := by
      rw [← hHL_union, Finset.sum_union hHL_disj]
      have h1 : ∑ v ∈ H, min (t v) K = H.card * K := by
        calc ∑ v ∈ H, min (t v) K = ∑ _v ∈ H, K :=
              Finset.sum_congr rfl fun v hv => Nat.min_eq_right (Finset.mem_filter.mp hv).2
          _ = H.card * K := by simp
      have h2 : ∑ v ∈ L_set, min (t v) K = ∑ v ∈ L_set, t v :=
        Finset.sum_congr rfl fun v hv => Nat.min_eq_left (by have := (Finset.mem_filter.mp hv).2; omega)
      rw [h1, h2]
    rw [hsplit_sum]
    by_cases hHbig : 2 * K + 1 ≤ H.card
    · have : K * (2 * K + 1) ≤ H.card * K := by
        rw [mul_comm K (2 * K + 1)]; exact Nat.mul_le_mul_right K hHbig
      omega
    · by_cases hH0 : H.card = 0
      · have hHL_eq : L_set = U := by
          have hHe : H = ∅ := Finset.card_eq_zero.mp hH0
          rw [hHe, Finset.empty_union] at hHL_union; exact hHL_union
        rw [hH0, zero_mul, zero_add, hHL_eq, hsum_t_S U (Finset.Subset.refl U)]
        have hge : 2 * R.card ≤ ∑ A ∈ R, (A ∩ U).card := by
          calc 2 * R.card = ∑ _A ∈ R, 2 := by simp [mul_comm]
            _ ≤ ∑ A ∈ R, (A ∩ U).card := Finset.sum_le_sum hAU_ge2
        omega
      · let R2 := R.filter (fun A => 2 ≤ (A ∩ H).card)
        let R1 := R.filter (fun A => ¬ (2 ≤ (A ∩ H).card))
        have hR12_card : R2.card + R1.card = R.card := by
          have hd : Disjoint R2 R1 := by
            rw [Finset.disjoint_left]; intro A h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hu : R2 ∪ R1 = R := by
            ext A; simp only [R2, R1, Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        -- Bound R2.card ≤ H.card.choose 2 via injective map into H.powersetCard 2
        have hR2_le : R2.card ≤ H.card.choose 2 := by
          have hex : ∀ A ∈ R2, ∃ p ∈ H.powersetCard 2, p ⊆ A := by
            intro A hA
            have h2 := (Finset.mem_filter.mp hA).2
            obtain ⟨p, hpsub, hpcard⟩ := Finset.exists_subset_card_eq h2
            refine ⟨p, Finset.mem_powersetCard.mpr ⟨hpsub.trans Finset.inter_subset_right, hpcard⟩,
              hpsub.trans Finset.inter_subset_left⟩
          let pick : Finset (Fin n) → Finset (Fin n) := fun A =>
            if h : A ∈ R2 then (hex A h).choose else ∅
          have hmaps : Set.MapsTo pick (R2 : Set (Finset (Fin n))) (H.powersetCard 2 : Set (Finset (Fin n))) := by
            intro A hA
            have hA' : A ∈ R2 := hA
            show pick A ∈ H.powersetCard 2
            dsimp only [pick]; rw [dif_pos hA']
            exact (hex A hA').choose_spec.1
          have hinj : Set.InjOn pick (R2 : Set (Finset (Fin n))) := by
            intro A₁ hA₁ A₂ hA₂ heq
            have hA₁' : A₁ ∈ R2 := hA₁
            have hA₂' : A₂ ∈ R2 := hA₂
            dsimp only [pick] at heq
            rw [dif_pos hA₁', dif_pos hA₂'] at heq
            set p₁ := (hex A₁ hA₁').choose
            have hp1_card : p₁.card = 2 := (Finset.mem_powersetCard.mp (hex A₁ hA₁').choose_spec.1).2
            have hp1_A1 : p₁ ⊆ A₁ := (hex A₁ hA₁').choose_spec.2
            have hp1_A2 : p₁ ⊆ A₂ := heq ▸ (hex A₂ hA₂').choose_spec.2
            have hp_inter : p₁ ⊆ A₁ ∩ A₂ := Finset.subset_inter hp1_A1 hp1_A2
            have h2le : 2 ≤ (A₁ ∩ A₂).card := hp1_card ▸ Finset.card_le_card hp_inter
            by_contra hne
            have h1 := hlin A₁ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA₁').1)
              A₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA₂').1) hne
            omega
          calc R2.card ≤ (H.powersetCard 2).card := Finset.card_le_card_of_injOn pick hmaps hinj
            _ = H.card.choose 2 := Finset.card_powersetCard 2 H
        have h2R2 : 2 * R2.card ≤ H.card * (H.card - 1) := by
          have hch := Nat.choose_two_right H.card
          have hdvd : 2 ∣ H.card * (H.card - 1) := Nat.even_mul_pred_self H.card |>.two_dvd
          have h2c : 2 * H.card.choose 2 = H.card * (H.card - 1) := by
            rw [hch]; exact Nat.mul_div_cancel' hdvd
          omega
        -- Lower bound ∑_{v ∈ L_set} t v ≥ R1.card
        have hL_ge_R1 : R1.card ≤ ∑ v ∈ L_set, t v := by
          rw [hsum_t_S L_set (Finset.filter_subset _ _)]
          calc R1.card = ∑ _A ∈ R1, 1 := by simp
            _ ≤ ∑ A ∈ R1, (A ∩ L_set).card := by
                refine Finset.sum_le_sum fun A hA => ?_
                have hAR : A ∈ R := (Finset.mem_filter.mp hA).1
                have hAH1 : (A ∩ H).card ≤ 1 := by have := (Finset.mem_filter.mp hA).2; omega
                have hAU2 := hAU_ge2 A hAR
                have hsplitA : (A ∩ H).card + (A ∩ L_set).card = (A ∩ U).card := by
                  have hd : Disjoint (A ∩ H) (A ∩ L_set) :=
                    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hHL_disj
                  have hu : (A ∩ H) ∪ (A ∩ L_set) = A ∩ U := by
                    rw [← Finset.inter_union_distrib_left, hHL_union]
                  rw [← Finset.card_union_of_disjoint hd, hu]
                omega
            _ ≤ ∑ A ∈ R, (A ∩ L_set).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        -- Concave quadratic: for 1 ≤ h ≤ 2K, 2*K ≤ h*(2*K + 1 - h)
        have hquad : 2 * K + H.card * (H.card - 1) ≤ 2 * (H.card * K) := by
          set h := H.card
          have hpos : 0 ≤ (h - 1) * (2 * K - h) := Nat.zero_le _
          have hexp : (h - 1) * (2 * K - h) + 2 * K + h * (h - 1) = 2 * (h * K) := by
            have hh1 : 1 ≤ h := by omega
            have hh2 : h ≤ 2 * K := by omega
            zify [hh1, hh2]
            ring
          omega
        omega
  · have hall : ∑ v ∈ U, min (t v) K = ∑ v ∈ U, t v :=
      Finset.sum_congr rfl fun v _ => Nat.min_eq_left (hKdeg v)
    rw [hall, hsum_t_S U (Finset.Subset.refl U)]
    have hge : 2 * R.card ≤ ∑ A ∈ R, (A ∩ U).card := by
      calc 2 * R.card = ∑ _A ∈ R, 2 := by simp [mul_comm]
        _ ≤ ∑ A ∈ R, (A ∩ U).card := Finset.sum_le_sum hAU_ge2
    omega

set_option maxHeartbeats 600000 in
/-- **Theorem C-Sharp-2 (Potential-Guided Hybrid Peeling + Vizing, Zero `Δ_3` Dependence up to `2n/5` for Triples)**:
For any complete linear space `(Fin n, L)` with `2 ≤ |L3|`, upper block-size bound `bmax ≥ 3`,
and slack threshold `K ≥ 1` (`|L3| ≤ K * (2 * K + 1)` or `Δ(L3) ≤ K`), if for every `b ∈ L3`:
1. `2 * |L3| + 2 * K ≤ n - |b| + 1`, and
2. EITHER `(3 * bmax - 4) * (|L3| - 1) < (bmax - 1) * (n - |b|)` (completely unrestricted `Δ_3` and
   block intersections — reaching `5 * |L3| ≤ 2 * n - 2` for triples and strictly beating `n/3` for
   every `bmax ≥ 3`!),
   OR `∀ v ∉ b, 2 * |L3| + ∑_{a ∈ L3, v ∈ a} (|a| - 1) ≤ n - |b| + 1`,
then `L` admits a proper `n`-coloring (extending 1-block-per-color on `L3`). -/
private theorem color_of_theorem_c (n : ℕ) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hm2 : 2 ≤ (L.filter (fun a => 3 ≤ a.card)).card)
    (K bmax : ℕ) (hK1 : 1 ≤ K) (hbmax3 : 3 ≤ bmax)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax)
    (hK : (L.filter (fun a => 3 ≤ a.card)).card ≤ K * (2 * K + 1) ∨
      ∀ v : Fin n, (L.filter (fun a => 3 ≤ a.card ∧ v ∈ a)).card ≤ K)
    (hC1 : ∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter (fun a => 3 ≤ a.card)).card + 2 * K ≤ n - b.card + 1)
    (hC2 : ∀ b ∈ L, 3 ≤ b.card →
      (3 * bmax - 4) * ((L.filter (fun a => 3 ≤ a.card)).card - 1) < (bmax - 1) * (n - b.card) ∨
      ∀ v : Fin n, v ∉ b →
        2 * (L.filter (fun a => 3 ≤ a.card)).card +
          ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ n - b.card + 1) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  set m := L3.card
  have hL3_sub : L3 ⊆ L := Finset.filter_subset _ _
  have hL3_3 : ∀ a ∈ L3, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp ha).2
  have hL3_lin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (hL3_sub ha) b (hL3_sub hb)
  have hL2_2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have h2m_lt : 2 * m + 4 ≤ n := by
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < L3.card)
    obtain ⟨hb₀L, hb₀3⟩ := Finset.mem_filter.mp hb₀
    have h1 := hC1 b₀ hb₀L hb₀3
    have hb₀_le : b₀.card ≤ n := by
      calc b₀.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    omega
  have hm_lt_n : m < n := by omega
  let eL3 : L3 ≃ Fin m := L3.equivFin
  let B : Fin m → Finset (Fin n) := fun i => (eL3.symm i).1
  have hB_mem : ∀ i : Fin m, B i ∈ L3 := fun i => (eL3.symm i).2
  have hB_inj : Function.Injective B := fun i j hij => eL3.symm.injective (Subtype.ext hij)
  let t : Fin n → ℕ := fun v => (L3.filter (fun a => v ∈ a)).card
  have hK' : m ≤ K * (2 * K + 1) ∨ ∀ v : Fin n, t v ≤ K := by
    rcases hK with h | h
    · exact Or.inl h
    · right; intro v
      convert h v using 2; ext a; simp [L3, and_assoc]
  let r_rem : ℕ → Fin n → ℕ := fun k v =>
    (Finset.univ.filter (fun i : Fin m => k ≤ i.val ∧ v ∈ B i)).card
  have hr0 : ∀ v : Fin n, r_rem 0 v = t v := by
    intro v
    dsimp only [r_rem, t]
    refine Finset.card_bij (fun i _ => B i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hB_mem i, (Finset.mem_filter.mp hi).2.2⟩
    · intro i₁ _ i₂ _ h; exact hB_inj h
    · intro a ha
      obtain ⟨ha3, hva⟩ := Finset.mem_filter.mp ha
      refine ⟨eL3 ⟨a, ha3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩, ?_⟩
      · show v ∈ (eL3.symm (eL3 ⟨a, ha3⟩)).1; simpa using hva
      · show (eL3.symm (eL3 ⟨a, ha3⟩)).1 = a; simp
  have hrm : ∀ v : Fin n, r_rem m v = 0 := by
    intro v
    dsimp only [r_rem]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; omega
  have hr_step : ∀ (k : ℕ) (hk : k < m) (v : Fin n),
      r_rem k v = r_rem (k + 1) v + (if v ∈ B ⟨k, hk⟩ then 1 else 0) := by
    intro k hk v
    dsimp only [r_rem]
    let S1 := Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val ∧ v ∈ B i)
    let S0 := Finset.univ.filter (fun i : Fin m => k ≤ i.val ∧ v ∈ B i)
    by_cases hv : v ∈ B ⟨k, hk⟩
    · rw [if_pos hv]
      have hnot : (⟨k, hk⟩ : Fin m) ∉ S1 := by simp [S1]
      have heq : S0 = insert ⟨k, hk⟩ S1 := by
        ext i; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hik, hvi⟩
          by_cases hkeq : i.val = k
          · exact Or.inl hkeq
          · exact Or.inr ⟨by omega, hvi⟩
        · rintro (hkeq | ⟨hik, hvi⟩)
          · refine ⟨by omega, ?_⟩
            convert hv using 1; congr 1; exact Fin.ext hkeq
          · exact ⟨by omega, hvi⟩
      change S0.card = S1.card + 1
      rw [heq, Finset.card_insert_of_notMem hnot, add_comm]
    · rw [if_neg hv, add_zero]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hik, hvi⟩
        refine ⟨?_, hvi⟩
        by_contra hlt
        have hkeq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        exact hv (hkeq ▸ hvi)
      · rintro ⟨hik, hvi⟩; exact ⟨by omega, hvi⟩
  have hr_le_rem : ∀ (k : ℕ) (hk : k < m) (v : Fin n), v ∉ B ⟨k, hk⟩ → r_rem k v ≤ m - 1 - k := by
    intro k hk v hv
    have hsub : Finset.univ.filter (fun i : Fin m => k ≤ i.val ∧ v ∈ B i) ⊆
        Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val) := by
      intro i hi
      obtain ⟨_, hik, hvi⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      exact hv ((Fin.ext (by dsimp only; omega) : i = ⟨k, hk⟩) ▸ hvi)
    have hcard_tail : (Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val)).card = m - 1 - k := by
      have hbij : (Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val)).card =
          (Finset.Ico (k + 1) m).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
          exact ⟨⟨x, hx2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_tail)
  -- Main m-step potential peeling induction
  have hind : ∀ (k : ℕ) (hkm : k ≤ m),
      ∃ (E : Finset (Finset (Fin n))) (N : Fin k → Finset (Finset (Fin n))),
        E ⊆ L2 ∧
        (∀ i : Fin k, N i ⊆ L2) ∧
        (∀ i : Fin k, ∀ e ∈ N i, Disjoint e (B ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩)) ∧
        (∀ i : Fin k, ∀ e₁ ∈ N i, ∀ e₂ ∈ N i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ e ∈ L2, e ∈ E ∨ ∃ i : Fin k, e ∈ N i) ∧
        (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card + r_rem k v ≤ n - 1 - k) ∧
        (∀ v : Fin n, (L2.filter (fun e => v ∈ e)).card ≤ (E.filter (fun e => v ∈ e)).card + k) ∧
        (∑ v : Fin n, (min (t v) K - min ((n - 1 - k) - ((E.filter (fun e => v ∈ e)).card + r_rem k v)) K)) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L2, Fin.elim0, Finset.Subset.refl _, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun e he => Or.inl he, ?_, ?_, ?_⟩
      · intro v
        rw [hr0 v, Nat.sub_zero]
        have h2t := deg2_add_two_t_le hsize hlin hcov v
        change (L2.filter (fun e => v ∈ e)).card + 2 * t v ≤ n - 1 at h2t
        omega
      · intro v; omega
      · refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
        rw [hr0 v, Nat.sub_zero]
        have h2t := deg2_add_two_t_le hsize hlin hcov v
        change (L2.filter (fun e => v ∈ e)).card + 2 * t v ≤ n - 1 at h2t
        have hge : t v ≤ (n - 1) - ((L2.filter (fun e => v ∈ e)).card + t v) := by omega
        have hmle : min (t v) K ≤ min ((n - 1) - ((L2.filter (fun e => v ∈ e)).card + t v)) K :=
          min_le_min_right K hge
        omega
    | succ k ih =>
      intro hk_le
      have hk : k < m := by omega
      obtain ⟨E, N, hEL2, hNL2, hNdisjB, hNmatch, hcovE, hPhi, hd0_le, hbudget⟩ := ih (by omega)
      let Bk := B ⟨k, hk⟩
      have hBk_mem : Bk ∈ L3 := hB_mem ⟨k, hk⟩
      have hBkL : Bk ∈ L := hL3_sub hBk_mem
      have hBk3 : 3 ≤ Bk.card := hL3_3 Bk hBk_mem
      let V := {v : Fin n // v ∉ Bk}
      have hV_card : Fintype.card V = n - Bk.card := by
        have h1 : Fintype.card V = (Finset.univ \ Bk).card := by
          rw [Fintype.card_subtype]
          congr 1; ext v; simp
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let G : SimpleGraph V := {
        Adj := fun u w => ({u.1, w.1} : Finset (Fin n)) ∈ E
        symm := ⟨fun u w h => by rwa [Finset.pair_comm]⟩
        loopless := ⟨fun u h => by
          have h2 := hL2_2 _ (hEL2 h)
          simp at h2⟩
      }
      have hG_deg_rel : ∀ u : V,
          Fintype.card V + (E.filter (fun e => u.1 ∈ e)).card ≤ G.degree u + n := by
        intro u
        have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
        have hnpos : 1 ≤ n := by have := u.1.isLt; omega
        let nonU : Finset V := (Finset.univ.erase u).filter (fun w => ¬ G.Adj u w)
        let nbrU : Finset V := G.neighborFinset u
        have hdisjU : Disjoint nbrU nonU := by
          rw [Finset.disjoint_left]; intro w h1 h2
          rw [SimpleGraph.mem_neighborFinset] at h1
          exact (Finset.mem_filter.mp h2).2 h1
        have hunionU : nbrU ∪ nonU = Finset.univ.erase u := by
          ext w; simp only [nbrU, nonU, Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro (h | ⟨hne, _⟩)
            · exact (G.ne_of_adj h).symm
            · exact hne
          · intro hne; by_cases ha : G.Adj u w <;> tauto
        have hcardU : G.degree u + nonU.card = Fintype.card V - 1 := by
          have h1 := congrArg Finset.card hunionU
          rw [Finset.card_union_of_disjoint hdisjU, SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
          exact h1
        let nonV : Finset (Fin n) := (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Finset (Fin n)) ∉ E)
        let nbrV : Finset (Fin n) := (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Finset (Fin n)) ∈ E)
        have hnonU_le : nonU.card ≤ nonV.card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro w hw
            obtain ⟨hwne, hna⟩ := Finset.mem_filter.mp hw
            have hne1 : w.1 ≠ u.1 := fun heq => (Finset.mem_erase.mp hwne).1 (Subtype.ext heq)
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩, hna⟩
          · intro w₁ _ w₂ _ h; exact Subtype.ext h
        have hcardV : nbrV.card + nonV.card = n - 1 := by
          have hd : Disjoint nbrV nonV := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hu : nbrV ∪ nonV = Finset.univ.erase u.1 := by
            ext w; simp only [nbrV, nonV, Finset.mem_union, Finset.mem_filter]; tauto
          have h1 := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ u.1),
            Finset.card_univ, Fintype.card_fin] at h1
          exact h1
        have hnbrV_eq : nbrV.card = (E.filter (fun e => u.1 ∈ e)).card := by
          refine Finset.card_bij (fun w _ => ({u.1, w} : Finset (Fin n))) ?_ ?_ ?_
          · intro w hw
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, by simp⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have hne1 : w₁ ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₁).1).1
            have hmem : w₁ ∈ ({u.1, w₂} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact (hne1 h).elim
            · exact h
          · intro e he
            obtain ⟨heE, hue⟩ := Finset.mem_filter.mp he
            obtain ⟨x, y, hxy, hexy⟩ := Finset.card_eq_two.mp (hL2_2 e (hEL2 heE))
            have hx : u.1 = x ∨ u.1 = y := by simpa [hexy] using hue
            rcases hx with rfl | rfl
            · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩, hexy ▸ heE⟩, hexy.symm⟩
            · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩, by rw [Finset.pair_comm]; exact hexy ▸ heE⟩, by rw [Finset.pair_comm]; exact hexy.symm⟩
        omega
      let σ : Fin n → ℕ := fun v => (n - 1 - k) - ((E.filter (fun e => v ∈ e)).card + r_rem k v)
      let T : Finset V := Finset.univ.filter (fun u => σ u.1 = 0)
      let A : Finset V := Finset.univ.filter (fun u => σ u.1 ≤ K)
      have hTA : T ⊆ A := by
        intro u hu; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := (Finset.mem_filter.mp hu).2; omega
      have hdeg_T : ∀ u ∈ T, Fintype.card V ≤ G.degree u + m := by
        intro u hu
        have hσ0 : σ u.1 = 0 := (Finset.mem_filter.mp hu).2
        dsimp only [σ] at hσ0
        have hPhi_u := hPhi u.1
        have hrem_u := hr_le_rem k hk u.1 u.2
        have hrel := hG_deg_rel u
        omega
      have hdeg_A : ∀ u ∈ A, Fintype.card V ≤ G.degree u + (m + K) := by
        intro u hu
        have hσK : σ u.1 ≤ K := (Finset.mem_filter.mp hu).2
        dsimp only [σ] at hσK
        have hPhi_u := hPhi u.1
        have hrem_u := hr_le_rem k hk u.1 u.2
        have hrel := hG_deg_rel u
        omega
      have hdeg_any : ∀ u : V,
          Fintype.card V ≤ G.degree u + m + ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ u.1 ∈ a), (a.card - 1) := by
        intro u
        have hrel := hG_deg_rel u
        have hd0 := hd0_le u.1
        dsimp only [L2] at hd0
        have hpart := deg2_add_large hsize hlin hcov u.1
        have hsum_eq : ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => u.1 ∈ a), (a.card - 1) =
            ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ u.1 ∈ a), (a.card - 1) := by
          congr 1; ext a; simp [and_assoc]
        rw [hsum_eq] at hpart
        omega
      have hC1_Bk : 2 * (m + K) ≤ Fintype.card V + 1 := by
        rw [hV_card]; have := hC1 Bk hBkL hBk3; omega
      -- Step 1: Matching M2 leaving ≤ 1 vertex of A uncovered
      have hM2_ex : ∃ M2 : G.Subgraph, M2.IsMatching ∧ (A.filter (fun u => u ∉ M2.verts)).card ≤ 1 := by
        refine E19Agent9TutteD13.tutte_cover_with_deficiency G A 1 fun S => ?_
        exact (E19Agent9TutteD13.tutte_quad_bound G A (m + K) S (fun u hu => by convert hdeg_A u hu)).1 hC1_Bk
      obtain ⟨M2, hM2, hcovA2⟩ := hM2_ex
      -- Step 2: Matching M1 covering ALL of T (d = 0)
      have hM1_ex : ∃ M1 : G.Subgraph, M1.IsMatching ∧ (T.filter (fun u => u ∉ M1.verts)).card ≤ 0 := by
        refine E19Agent9TutteD13.tutte_cover_with_deficiency G T 0 fun S => ?_
        by_cases hSne : S.Nonempty
        · have h2m : 2 * m ≤ Fintype.card V := by omega
          exact (E19Agent9TutteD13.tutte_quad_bound G T m S (fun u hu => by convert hdeg_T u hu)).2 hSne h2m
        · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          rw [hS0, Finset.card_empty, add_zero]
          let GS0 := ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).coe
          have hlift_walk : ∀ (a b : V), G.Reachable a b →
              ∀ (a' b' : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts),
                a'.1 = a → b'.1 = b → GS0.Reachable a' b' := by
            intro a b ⟨walk⟩
            induction walk with
            | nil =>
              intro a' b' ha' hb'
              have : a' = b' := Subtype.ext (ha'.trans hb'.symm)
              subst this; exact SimpleGraph.Reachable.refl _
            | @cons a b c' hab _ ihw =>
              intro a' b' ha' hb'
              let m' : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts :=
                ⟨b, ⟨trivial, by simp⟩⟩
              have hstep : GS0.Adj a' m' :=
                SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                  ⟨by simp, by simp, by simp, by simp, ha'.symm ▸ hab⟩)
              exact (SimpleGraph.Adj.reachable hstep).trans (ihw m' b' rfl hb')
          have hempty : ({c ∈ GS0.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T} : Set _).ncard = 0 := by
            rw [Set.ncard_eq_zero (Set.toFinite _)]
            ext c
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hodd hcT
            obtain ⟨x0, hx0⟩ := c.nonempty_supp
            have hx0T : x0.1 ∈ T := hcT x0 hx0
            let cVerts : Finset V := Finset.univ.filter (fun u =>
              (⟨u, ⟨trivial, by simp⟩⟩ : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts) ∈ c.supp)
            have hcVerts_in_T : ∀ u ∈ cVerts, u ∈ T := fun u hu => hcT _ (Finset.mem_filter.mp hu).2
            -- If every u : V is in cVerts, then all V ⊆ T, contradicting sum_min_t_ge_m + hbudget!
            have hnot_all : ¬ ∀ u : V, u ∈ cVerts := by
              intro hall
              have hslack_ge : m ≤ ∑ v ∈ (Finset.univ \ Bk), min (t v) K :=
                sum_min_t_ge_m hL3_3 hL3_lin hm2 K hK1 hK' hBk_mem
              have hsum_le : ∑ v ∈ (Finset.univ \ Bk), min (t v) K ≤ k := by
                calc ∑ v ∈ (Finset.univ \ Bk), min (t v) K
                    = ∑ v ∈ (Finset.univ \ Bk), (min (t v) K - min (σ v) K) := by
                        refine Finset.sum_congr rfl fun v hv => ?_
                        have hvBk : v ∉ Bk := (Finset.mem_sdiff.mp hv).2
                        have hvT : (⟨v, hvBk⟩ : V) ∈ T := hcVerts_in_T ⟨v, hvBk⟩ (hall ⟨v, hvBk⟩)
                        have hσ0 : σ v = 0 := (Finset.mem_filter.mp hvT).2
                        simp [hσ0]
                  _ ≤ ∑ v : Fin n, (min (t v) K - min (σ v) K) :=
                        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  _ ≤ k := hbudget
              omega
            push Not at hnot_all
            obtain ⟨v0, hv0_not⟩ := hnot_all
            have hv0_nadj : ∀ u ∈ cVerts, ¬ G.Adj v0 u := by
              intro u hu hadj
              have hu_supp := (Finset.mem_filter.mp hu).2
              have hreach : GS0.Reachable ⟨v0, ⟨trivial, by simp⟩⟩ ⟨u, ⟨trivial, by simp⟩⟩ :=
                hlift_walk v0 u (SimpleGraph.Adj.reachable hadj) _ _ rfl rfl
              have hv0_supp : (⟨v0, ⟨trivial, by simp⟩⟩ : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts) ∈ c.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu_supp ⊢
                exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hu_supp
              exact hv0_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_supp⟩)
            have hx0_in : x0.1 ∈ cVerts := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have heq : (⟨x0.1, ⟨trivial, by simp⟩⟩ : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts) = x0 :=
                Subtype.ext rfl
              rw [heq]; exact hx0
            have hnbr_sub : insert x0.1 (G.neighborFinset x0.1) ⊆ cVerts := by
              intro w hw
              rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw
              rcases hw with rfl | hadj
              · exact hx0_in
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hreach := hlift_walk x0.1 w (SimpleGraph.Adj.reachable hadj) x0 ⟨w, ⟨trivial, by simp⟩⟩ rfl rfl
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx0 ⊢
                exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hx0
            have hcVerts_lb : Fintype.card V - m + 1 ≤ cVerts.card := by
              have h1 := Finset.card_le_card hnbr_sub
              rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x0.1),
                SimpleGraph.card_neighborFinset_eq_degree] at h1
              have hdu0 := hdeg_T x0.1 hx0T
              omega
            rcases hC2 Bk hBkL hBk3 with h3m | hdeg_sum
            · -- Branch 1 (Zero Δ_3 dependence, Theorem C-Sharp-2!): (3*bmax - 4)*(m - 1) < (bmax - 1)*(n - |Bk|)
              -- Key Wave 2 identity: ((L2 \ E).filter (v0.1 ∈ ·)).card + t v0.1 ≤ m - 1!
              have hdeg_rem_add_t : ((L2 \ E).filter (fun e => v0.1 ∈ e)).card + t v0.1 ≤ m - 1 := by
                -- Map each e ∈ (L2 \ E).filter (v0.1 ∈ ·) injectively to i : Fin k with e ∈ N i (where v0.1 ∉ B i)!
                have hex_i : ∀ e ∈ (L2 \ E).filter (fun e => v0.1 ∈ e),
                    ∃ i : Fin k, e ∈ N i ∧ v0.1 ∉ B ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ := by
                  intro e he
                  obtain ⟨heSD, hv0e⟩ := Finset.mem_filter.mp he
                  obtain ⟨heL2, heNotE⟩ := Finset.mem_sdiff.mp heSD
                  obtain ⟨i, hiN⟩ := (hcovE e heL2).resolve_left heNotE
                  exact ⟨i, hiN, fun hB => Finset.disjoint_left.mp (hNdisjB i e hiN) hv0e hB⟩
                let pickI : Finset (Fin n) → Fin m := fun e =>
                  if h : e ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) then
                    ⟨(hex_i e h).choose.val, lt_of_lt_of_le (hex_i e h).choose.isLt (by omega)⟩
                  else ⟨k, hk⟩
                let notB_lt : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < k ∧ v0.1 ∉ B i)
                have hrem_le_notB : ((L2 \ E).filter (fun e => v0.1 ∈ e)).card ≤ notB_lt.card := by
                  refine Finset.card_le_card_of_injOn pickI ?_ ?_
                  · intro e he
                    have he' : e ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) := he
                    show pickI e ∈ notB_lt
                    dsimp only [pickI]; rw [dif_pos he']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex_i e he').choose.isLt, (hex_i e he').choose_spec.2⟩
                  · intro e₁ he₁ e₂ he₂ heq
                    have he₁' : e₁ ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) := he₁
                    have he₂' : e₂ ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) := he₂
                    dsimp only [pickI] at heq; rw [dif_pos he₁', dif_pos he₂'] at heq
                    have hi_eq : (hex_i e₁ he₁').choose = (hex_i e₂ he₂').choose := Fin.ext (Fin.mk.inj heq)
                    have h1N := (hex_i e₁ he₁').choose_spec.1
                    have h2N := hi_eq ▸ (hex_i e₂ he₂').choose_spec.1
                    by_contra hne
                    exact Finset.disjoint_left.mp (hNmatch _ e₁ h1N e₂ h2N hne)
                      (Finset.mem_filter.mp he₁').2 (Finset.mem_filter.mp he₂').2
                let inB : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => v0.1 ∈ B i)
                have ht_eq_inB : t v0.1 = inB.card := by
                  rw [← hr0 v0.1]
                  dsimp only [r_rem]
                  congr 1; ext i; simp [inB]
                have hdisj_I : Disjoint notB_lt inB := by
                  rw [Finset.disjoint_left]; intro i h1 h2
                  exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
                have hsub_er : notB_lt ∪ inB ⊆ Finset.univ.erase ⟨k, hk⟩ := by
                  intro i hi
                  rw [Finset.mem_union] at hi
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                  intro heq
                  rcases hi with h1 | h2
                  · have hlt := (Finset.mem_filter.mp h1).2.1
                    rw [heq] at hlt; simp at hlt
                  · have hvB := (Finset.mem_filter.mp h2).2
                    rw [heq] at hvB; exact v0.2 hvB
                have hcard_un := Finset.card_le_card hsub_er
                rw [Finset.card_union_of_disjoint hdisj_I, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin] at hcard_un
                omega
              -- Split cVerts into Z (t = 0) and Cnz (t ≠ 0), AND into Crem ({v0, u} ∈ L2) and Cbig ({v0, u} ∉ L2)!
              let Z := cVerts.filter (fun u => t u.1 = 0)
              let Cnz := cVerts.filter (fun u => t u.1 ≠ 0)
              have hsplitZ : Z.card + Cnz.card = cVerts.card := by
                have hd : Disjoint Z Cnz := by
                  rw [Finset.disjoint_left]; intro u h1 h2
                  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
                have hu : Z ∪ Cnz = cVerts := by
                  ext u; simp only [Z, Cnz, Finset.mem_union, Finset.mem_filter]
                  constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro h; by_cases ht0 : t u.1 = 0; exact Or.inl ⟨h, ht0⟩; exact Or.inr ⟨h, ht0⟩
                rw [← Finset.card_union_of_disjoint hd, hu]
              have hCnz_le : Cnz.card ≤ k := by
                let img : Finset (Fin n) := Cnz.image Subtype.val
                have himg_card : img.card = Cnz.card :=
                  Finset.card_image_of_injective Cnz Subtype.val_injective
                have hge1 : ∀ v ∈ img, 1 ≤ min (t v) K - min (σ v) K := by
                  intro v hv
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
                  obtain ⟨huc, htne⟩ := Finset.mem_filter.mp hu
                  have ht1 : 1 ≤ t u.1 := by omega
                  have hσ0 : σ u.1 = 0 := (Finset.mem_filter.mp (hcVerts_in_T u huc)).2
                  simp only [hσ0, Nat.zero_min, Nat.sub_zero]
                  exact le_min ht1 hK1
                calc Cnz.card = img.card := himg_card.symm
                  _ = ∑ _v ∈ img, 1 := by simp
                  _ ≤ ∑ v ∈ img, (min (t v) K - min (σ v) K) := Finset.sum_le_sum hge1
                  _ ≤ ∑ v : Fin n, (min (t v) K - min (σ v) K) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  _ ≤ k := hbudget
              let Crem := cVerts.filter (fun u => ({v0.1, u.1} : Finset (Fin n)) ∈ L2)
              let Cbig := cVerts.filter (fun u => ({v0.1, u.1} : Finset (Fin n)) ∉ L2)
              have hsplitC : Crem.card + Cbig.card = cVerts.card := by
                have hd : Disjoint Crem Cbig := by
                  rw [Finset.disjoint_left]; intro u h1 h2
                  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
                have hu : Crem ∪ Cbig = cVerts := by
                  ext u; simp only [Crem, Cbig, Finset.mem_union, Finset.mem_filter]
                  constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro h
                    by_cases hm : ({v0.1, u.1} : Finset (Fin n)) ∈ L2
                    · exact Or.inl ⟨h, hm⟩
                    · exact Or.inr ⟨h, hm⟩
                rw [← Finset.card_union_of_disjoint hd, hu]
              have hZ_sub_Crem : Z ⊆ Crem := by
                intro u hu
                obtain ⟨huc, ht0⟩ := Finset.mem_filter.mp hu
                refine Finset.mem_filter.mpr ⟨huc, ?_⟩
                have hne_uv : v0.1 ≠ u.1 := fun h => hv0_not (Subtype.ext h.symm ▸ huc)
                obtain ⟨a, haL, hv0a, hua⟩ := hcov v0.1 u.1 hne_uv
                have ha2 : a.card = 2 := by
                  have hge2 := hsize a haL
                  by_contra hne2
                  have ha3 : 3 ≤ a.card := by omega
                  have htpos : 0 < t u.1 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haL, ha3⟩, hua⟩⟩
                  omega
                have hpair : ({v0.1, u.1} : Finset (Fin n)) ⊆ a := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have heq_a : ({v0.1, u.1} : Finset (Fin n)) = a :=
                  Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hne_uv, ha2])
                exact heq_a ▸ Finset.mem_filter.mpr ⟨haL, ha2⟩
              have hCrem_le_rem : Crem.card ≤ ((L2 \ E).filter (fun e => v0.1 ∈ e)).card := by
                refine Finset.card_le_card_of_injOn (fun u : V => ({v0.1, u.1} : Finset (Fin n))) ?_ ?_
                · intro u hu
                  obtain ⟨huc, huL2⟩ := Finset.mem_filter.mp hu
                  have hna : ({v0.1, u.1} : Finset (Fin n)) ∉ E := hv0_nadj u huc
                  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huL2, hna⟩, by simp⟩
                · intro u₁ hu₁ u₂ hu₂ heq
                  have hne1 : u₁.1 ≠ v0.1 := by
                    intro h
                    have hu1eq : u₁ = v0 := Subtype.ext h
                    subst hu1eq
                    exact hv0_not (Finset.mem_filter.mp hu₁).1
                  have hmem : u₁.1 ∈ ({v0.1, u₂.1} : Finset (Fin n)) := by dsimp only at heq; rw [← heq]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with h | h
                  · exact (hne1 h).elim
                  · exact Subtype.ext h
              have hZ_le_rem : Z.card ≤ ((L2 \ E).filter (fun e => v0.1 ∈ e)).card :=
                (Finset.card_le_card hZ_sub_Crem).trans hCrem_le_rem
              have hCbig_le_tb : Cbig.card ≤ t v0.1 * (bmax - 1) := by
                let img : Finset (Fin n) := Cbig.image Subtype.val
                have himg_card : img.card = Cbig.card :=
                  Finset.card_image_of_injective Cbig Subtype.val_injective
                have hsub_bi : img ⊆ (L3.filter (fun a => v0.1 ∈ a)).biUnion (fun a => a.erase v0.1) := by
                  intro v hv
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
                  obtain ⟨huc, huNotL2⟩ := Finset.mem_filter.mp hu
                  have hne_uv : v0.1 ≠ u.1 := fun h => hv0_not (Subtype.ext h.symm ▸ huc)
                  obtain ⟨a, haL, hv0a, hua⟩ := hcov v0.1 u.1 hne_uv
                  have ha3 : 3 ≤ a.card := by
                    have hge2 := hsize a haL
                    by_contra hlt
                    have ha2 : a.card = 2 := by omega
                    have hpair : ({v0.1, u.1} : Finset (Fin n)) ⊆ a := by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption
                    have heq_a : ({v0.1, u.1} : Finset (Fin n)) = a :=
                      Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hne_uv, ha2])
                    exact huNotL2 (heq_a ▸ Finset.mem_filter.mpr ⟨haL, ha2⟩)
                  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haL, ha3⟩, hv0a⟩,
                    Finset.mem_erase.mpr ⟨hne_uv.symm, hua⟩⟩
                calc Cbig.card = img.card := himg_card.symm
                  _ ≤ ((L3.filter (fun a => v0.1 ∈ a)).biUnion (fun a => a.erase v0.1)).card :=
                      Finset.card_le_card hsub_bi
                  _ ≤ ∑ a ∈ L3.filter (fun a => v0.1 ∈ a), (a.erase v0.1).card := Finset.card_biUnion_le
                  _ ≤ ∑ _a ∈ L3.filter (fun a => v0.1 ∈ a), (bmax - 1) := by
                      refine Finset.sum_le_sum fun a ha => ?_
                      obtain ⟨haL3, hv0a⟩ := Finset.mem_filter.mp ha
                      obtain ⟨haL, ha3⟩ := Finset.mem_filter.mp haL3
                      rw [Finset.card_erase_of_mem hv0a]
                      have := hbmax a haL ha3; omega
                  _ = t v0.1 * (bmax - 1) := by simp [t]
              -- Pure ℕ combination: (bmax - 1) * Fintype.card V ≤ (3 * bmax - 4) * (m - 1), contradicting h3m!
              rw [← hV_card] at h3m
              have hb1 : 1 ≤ bmax := by omega
              have hb2 : 2 ≤ bmax := by omega
              have hb23 : 3 ≤ 2 * bmax := by omega
              have hb34 : 4 ≤ 3 * bmax := by omega
              have hm1 : 1 ≤ m := by omega
              have h1_c : cVerts.card ≤ Z.card + (m - 1) := by omega
              have h2_c : cVerts.card ≤ (m - 1 - t v0.1) + t v0.1 * (bmax - 1) := by omega
              have ht_le_m1 : t v0.1 ≤ m - 1 := by omega
              have h2_c' : cVerts.card ≤ (m - 1) + (bmax - 2) * t v0.1 := by
                have hmul_eq : (m - 1 - t v0.1) + t v0.1 * (bmax - 1) = (m - 1) + (bmax - 2) * t v0.1 := by
                  zify [ht_le_m1, hb1, hb2]; ring
                omega
              have hmul1 : (bmax - 2) * cVerts.card ≤ (bmax - 2) * (Z.card + (m - 1)) :=
                Nat.mul_le_mul_left (bmax - 2) h1_c
              have hsum_c : (bmax - 1) * cVerts.card ≤ (2 * bmax - 3) * (m - 1) := by
                have hzt : Z.card + t v0.1 ≤ m - 1 := by omega
                have hmul_zt : (bmax - 2) * (Z.card + t v0.1) ≤ (bmax - 2) * (m - 1) :=
                  Nat.mul_le_mul_left (bmax - 2) hzt
                have hlhs : (bmax - 2) * cVerts.card + cVerts.card = (bmax - 1) * cVerts.card := by
                  zify [hb1, hb2]; ring
                have hrhs1 : (bmax - 2) * (Z.card + (m - 1)) + ((m - 1) + (bmax - 2) * t v0.1) =
                    (bmax - 2) * (Z.card + t v0.1) + (bmax - 1) * (m - 1) := by
                  zify [hb1, hb2]; ring
                have hrhs2 : (bmax - 2) * (m - 1) + (bmax - 1) * (m - 1) = (2 * bmax - 3) * (m - 1) := by
                  zify [hb1, hb2, hb23]; ring
                omega
              have hm_le_V : m ≤ Fintype.card V := by omega
              have hlb_mul : (bmax - 1) * (Fintype.card V - m + 1) ≤ (bmax - 1) * cVerts.card :=
                Nat.mul_le_mul_left (bmax - 1) hcVerts_lb
              have hfinal : (bmax - 1) * Fintype.card V ≤ (3 * bmax - 4) * (m - 1) := by
                have h1 : (bmax - 1) * (Fintype.card V - m + 1) + (bmax - 1) * m = (bmax - 1) * Fintype.card V + (bmax - 1) := by
                  zify [hm_le_V, hb1]; ring
                have h2 : (2 * bmax - 3) * (m - 1) + (bmax - 1) * m = (3 * bmax - 4) * (m - 1) + (bmax - 1) := by
                  zify [hm1, hb1, hb23, hb34]; ring
                omega
              omega
            · -- Branch 2 (Connectedness via degree sum): 2*m + s(v0) ≤ n - |Bk| + 1
              have hne_xv : x0.1 ≠ v0 := fun h => hv0_not (h ▸ hx0_in)
              have hadj_xv : ¬ G.Adj x0.1 v0 := fun h => hv0_nadj x0.1 hx0_in (G.adj_symm h)
              have hsub1 : G.neighborFinset x0.1 ⊆ (Finset.univ.erase x0.1).erase v0 := by
                intro w hw
                rw [SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨fun h => hadj_xv (h ▸ hw),
                  Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ _⟩⟩
              have hsub2 : G.neighborFinset v0 ⊆ (Finset.univ.erase x0.1).erase v0 := by
                intro w hw
                rw [SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm,
                  Finset.mem_erase.mpr ⟨fun h => hadj_xv (G.adj_symm (h ▸ hw)), Finset.mem_univ _⟩⟩
              have hcard_pool : ((Finset.univ.erase x0.1).erase v0).card = Fintype.card V - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne_xv, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                omega
              have hdu0 := hdeg_T x0.1 hx0T
              have hdv0 := hdeg_any v0
              have hC2v := hdeg_sum v0.1 v0.2
              rw [← hV_card] at hC2v
              have hdisj_ne : Disjoint (G.neighborFinset x0.1) (G.neighborFinset v0) := by
                rw [Finset.disjoint_left]; intro w hw1 hw2
                rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
                have hw_c : w ∈ cVerts := hnbr_sub (Finset.mem_insert_of_mem (by rwa [SimpleGraph.mem_neighborFinset]))
                exact hv0_nadj w hw_c hw2
              have hu := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
              rw [Finset.card_union_of_disjoint hdisj_ne, SimpleGraph.card_neighborFinset_eq_degree,
                SimpleGraph.card_neighborFinset_eq_degree, hcard_pool] at hu
              omega
          exact le_of_eq hempty
      obtain ⟨M1, hM1, hcovT1⟩ := hM1_ex
      have hcovT1' : ∀ u ∈ T, u ∈ M1.verts := by
        intro u hu
        by_contra hnot
        have hpos : 0 < (T.filter (fun v => v ∉ M1.verts)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnot⟩⟩
        omega
      -- Step 3: Combine M1 and M2 via Mendelsohn-Dulmage!
      obtain ⟨M, hM, hM_T, hM_A⟩ := E19Agent9TutteD13.mendelsohn_dulmage_one G T A hTA M1 M2 hM1 hM2 hcovT1' hcovA2
      -- Step 4: Extract matching edge set Nk ⊆ E and update E' = E \ Nk
      let Nk : Finset (Finset (Fin n)) := E.filter (fun e => ∃ (u w : V), M.Adj u w ∧ e = {u.1, w.1})
      have hNk_sub_E : Nk ⊆ E := Finset.filter_subset _ _
      have hNk_sub_L2 : Nk ⊆ L2 := hNk_sub_E.trans hEL2
      have hNk_disj_Bk : ∀ e ∈ Nk, Disjoint e Bk := by
        intro e he
        obtain ⟨_, u, w, _, rfl⟩ := Finset.mem_filter.mp he
        rw [Finset.disjoint_left]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact u.2
        · exact w.2
      have hNk_match : ∀ e₁ ∈ Nk, ∀ e₂ ∈ Nk, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
        intro e₁ he₁ e₂ he₂ hne
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, u₁, w₁, hadj₁, rfl⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, u₂, w₂, hadj₂, rfl⟩ := Finset.mem_filter.mp he₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · have hu : u₁ = u₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left hadj₁ hadj₂
          exact hne (by rw [hw])
        · have hu : u₁ = w₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left hadj₁ (M.adj_symm hadj₂)
          exact hne (by rw [hw, Finset.pair_comm])
        · have hu : w₁ = u₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) hadj₂
          exact hne (by rw [hw, Finset.pair_comm])
        · have hu : w₁ = w₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) (M.adj_symm hadj₂)
          exact hne (by rw [hw])
      let E' := E \ Nk
      have hdeg_drop : ∀ v : Fin n,
          (E'.filter (fun e => v ∈ e)).card + (Nk.filter (fun e => v ∈ e)).card =
            (E.filter (fun e => v ∈ e)).card := by
        intro v
        have hd : Disjoint (E'.filter (fun e => v ∈ e)) (Nk.filter (fun e => v ∈ e)) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        have hu : (E'.filter (fun e => v ∈ e)) ∪ (Nk.filter (fun e => v ∈ e)) = E.filter (fun e => v ∈ e) := by
          ext e; simp only [E', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨heE, _⟩, hve⟩ | ⟨heN, hve⟩)
            · exact ⟨heE, hve⟩
            · exact ⟨hNk_sub_E heN, hve⟩
          · rintro ⟨heE, hve⟩
            by_cases hN : e ∈ Nk <;> tauto
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hNk_deg_le1 : ∀ v : Fin n, (Nk.filter (fun e => v ∈ e)).card ≤ 1 := by
        intro v
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        by_contra hne
        exact Finset.disjoint_left.mp (hNk_match e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne)
          (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
      have hNk_deg_eq1 : ∀ (u : V), u ∈ M.verts → (Nk.filter (fun e => u.1 ∈ e)).card = 1 := by
        intro u hu
        obtain ⟨w, hadj, _⟩ := hM hu
        have heE : ({u.1, w.1} : Finset (Fin n)) ∈ E := M.adj_sub hadj
        have heN : ({u.1, w.1} : Finset (Fin n)) ∈ Nk :=
          Finset.mem_filter.mpr ⟨heE, u, w, hadj, rfl⟩
        have hpos : 1 ≤ (Nk.filter (fun e => u.1 ∈ e)).card :=
          Finset.card_pos.mpr ⟨{u.1, w.1}, Finset.mem_filter.mpr ⟨heN, by simp⟩⟩
        have hle := hNk_deg_le1 u.1
        omega
      let N' : Fin (k + 1) → Finset (Finset (Fin n)) := fun i =>
        if hi : i.val < k then N ⟨i.val, hi⟩ else Nk
      refine ⟨E', N', (Finset.sdiff_subset).trans hEL2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [N']; split_ifs with hi
        · exact hNL2 ⟨i.val, hi⟩
        · exact hNk_sub_L2
      · intro i; dsimp only [N']; split_ifs with hi
        · exact hNdisjB ⟨i.val, hi⟩
        · have hik : (⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hik]; exact hNk_disj_Bk
      · intro i; dsimp only [N']; split_ifs with hi
        · exact hNmatch ⟨i.val, hi⟩
        · exact hNk_match
      · intro e heL2
        rcases hcovE e heL2 with heE | ⟨i, hi⟩
        · by_cases heN : e ∈ Nk
          · refine Or.inr ⟨Fin.last k, ?_⟩
            dsimp only [N', Fin.last]; rw [dif_neg (by omega)]; exact heN
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨heE, heN⟩)
        · refine Or.inr ⟨i.castSucc, ?_⟩
          dsimp only [N']; rw [dif_pos (show i.castSucc.val < k from i.isLt)]; exact hi
      · intro v
        have hdrop := hdeg_drop v
        have hr := hr_step k hk v
        have hPhiv := hPhi v
        by_cases hvB : v ∈ Bk
        · rw [if_pos hvB] at hr; omega
        · rw [if_neg hvB, add_zero] at hr
          by_cases hvM : (⟨v, hvB⟩ : V) ∈ M.verts
          · have h1 : (Nk.filter (fun e => v ∈ e)).card = 1 := hNk_deg_eq1 ⟨v, hvB⟩ hvM
            omega
          · have hnotT : (⟨v, hvB⟩ : V) ∉ T := fun hT => hvM (hM_T ⟨v, hvB⟩ hT)
            have hσpos : 1 ≤ σ v := by
              have : ¬ (σ v = 0) := fun h0 => hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
              omega
            dsimp only [σ] at hσpos
            omega
      · intro v
        have hdrop := hdeg_drop v
        have hle1 := hNk_deg_le1 v
        have hd0 := hd0_le v
        omega
      · let σ' : Fin n → ℕ := fun v => (n - 1 - (k + 1)) - ((E'.filter (fun e => v ∈ e)).card + r_rem (k + 1) v)
        let badV : Finset (Fin n) := Finset.univ.filter (fun v => ∃ hv : v ∉ Bk, (⟨v, hv⟩ : V) ∈ A ∧ (⟨v, hv⟩ : V) ∉ M.verts)
        have : Nonempty V := Fintype.card_pos_iff.mp (by have := hC1 Bk hBkL hBk3; omega)
        have hbadV_le1 : badV.card ≤ 1 := by
          have hle : badV.card ≤ (A.filter (fun u => u ∉ M.verts)).card := by
            refine Finset.card_le_card_of_injOn (fun v => if hv : v ∉ Bk then (⟨v, hv⟩ : V) else Classical.arbitrary V) ?_ ?_
            · intro v hv
              obtain ⟨_, hvB, hvA, hvM⟩ := Finset.mem_filter.mp hv
              dsimp only; rw [dif_pos hvB]
              exact Finset.mem_filter.mpr ⟨hvA, hvM⟩
            · intro v₁ hv₁ v₂ hv₂ heq
              obtain ⟨_, hv₁B, _, _⟩ := Finset.mem_filter.mp hv₁
              obtain ⟨_, hv₂B, _, _⟩ := Finset.mem_filter.mp hv₂
              dsimp only at heq; rw [dif_pos hv₁B, dif_pos hv₂B] at heq
              exact congrArg Subtype.val heq
          exact hle.trans hM_A
        have hterm : ∀ v : Fin n,
            min (t v) K - min (σ' v) K ≤ (min (t v) K - min (σ v) K) + (if v ∈ badV then 1 else 0) := by
          intro v
          have hdrop := hdeg_drop v
          have hr := hr_step k hk v
          have hPhiv := hPhi v
          have hle1 := hNk_deg_le1 v
          by_cases hvB : v ∈ Bk
          · rw [if_pos hvB] at hr
            have hσeq : σ v ≤ σ' v := by dsimp only [σ, σ']; omega
            have hmin : min (σ v) K ≤ min (σ' v) K := min_le_min_right K hσeq
            omega
          · rw [if_neg hvB, add_zero] at hr
            by_cases hvM : (⟨v, hvB⟩ : V) ∈ M.verts
            · have h1 : (Nk.filter (fun e => v ∈ e)).card = 1 := hNk_deg_eq1 ⟨v, hvB⟩ hvM
              have hσeq : σ' v = σ v := by dsimp only [σ, σ']; omega
              rw [hσeq]; omega
            · have hnotT : (⟨v, hvB⟩ : V) ∉ T := fun hT => hvM (hM_T ⟨v, hvB⟩ hT)
              have hσpos : 1 ≤ σ v := by
                have : ¬ (σ v = 0) := fun h0 => hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
                omega
              have hσ'ge : σ v - 1 ≤ σ' v := by dsimp only [σ, σ']; omega
              by_cases hvA : (⟨v, hvB⟩ : V) ∈ A
              · have hvbad : v ∈ badV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB, hvA, hvM⟩
                rw [if_pos hvbad]
                have hmin : min (σ v) K - 1 ≤ min (σ' v) K := by omega
                omega
              · have hσgt : K + 1 ≤ σ v := by
                  have : ¬ (σ v ≤ K) := fun hK => hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
                  omega
                have hmin1 : min (σ v) K = K := Nat.min_eq_right (by omega)
                have hmin2 : min (σ' v) K = K := Nat.min_eq_right (by omega)
                rw [hmin1, hmin2]; omega
        have hbud : ∑ v : Fin n, (min (t v) K - min (σ v) K) ≤ k := hbudget
        calc ∑ v : Fin n, (min (t v) K - min (σ' v) K)
            ≤ ∑ v : Fin n, ((min (t v) K - min (σ v) K) + (if v ∈ badV then 1 else 0)) :=
              Finset.sum_le_sum fun v _ => hterm v
          _ = (∑ v : Fin n, (min (t v) K - min (σ v) K)) + badV.card := by
              rw [Finset.sum_add_distrib]
              congr 1; simp
          _ ≤ k + 1 := by omega
  -- Apply induction at k = m and finish with Vizing on E!
  obtain ⟨E, N, hEL2, hNL2, hNdisjB, hNmatch, hcovE, hPhi, _, _⟩ := hind m le_rfl
  let D := n - 1 - m
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => hL2_2 e (hEL2 he)
  have hdegE : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ D := by
    intro v; have := hPhi v; rw [hrm v, add_zero] at this; exact this
  obtain ⟨cE, hcE⟩ := vizing_edge_coloring E D h2E hdegE
  have hL_split : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := by
    intro a ha
    have hge := hsize a ha
    by_cases h2 : a.card = 2
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h2⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, by omega⟩)
  let c : L → Fin n := fun a =>
    if ha3 : a.1 ∈ L3 then
      ⟨(eL3 ⟨a.1, ha3⟩).val, by have := (eL3 ⟨a.1, ha3⟩).isLt; omega⟩
    else if haE : a.1 ∈ E then
      ⟨m + (cE ⟨a.1, haE⟩).val, by have := (cE ⟨a.1, haE⟩).isLt; dsimp only [D] at this; omega⟩
    else
      have haL2 : a.1 ∈ L2 := (hL_split a.1 a.2).resolve_left ha3
      have hex : ∃ i : Fin m, a.1 ∈ N i := (hcovE a.1 haL2).resolve_left haE
      ⟨hex.choose.val, by have := hex.choose.isLt; omega⟩
  refine ⟨c, fun A B' hne hmeet hceq => ?_⟩
  have hval := congrArg Fin.val hceq
  dsimp only [c] at hval
  by_cases hA3 : A.1 ∈ L3
  · rw [dif_pos hA3] at hval
    by_cases hB3 : B'.1 ∈ L3
    · rw [dif_pos hB3] at hval
      dsimp only at hval
      have heq : (⟨A.1, hA3⟩ : L3) = ⟨B'.1, hB3⟩ := eL3.injective (Fin.ext hval)
      exact hne (Subtype.ext (Subtype.mk.inj heq))
    · rw [dif_neg hB3] at hval
      by_cases hBE : B'.1 ∈ E
      · rw [dif_pos hBE] at hval
        dsimp only at hval
        have := (eL3 ⟨A.1, hA3⟩).isLt; omega
      · rw [dif_neg hBE] at hval
        dsimp only at hval
        set iB := ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose
        have hB_in_N : B'.1 ∈ N iB :=
          ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose_spec
        have hi_eq : eL3 ⟨A.1, hA3⟩ = iB := Fin.ext hval
        have hA_eq_Bi : A.1 = B iB := by
          have : (⟨A.1, hA3⟩ : L3) = eL3.symm iB := by rw [← hi_eq]; simp
          exact congrArg Subtype.val this
        have hdisj := hNdisjB iB B'.1 hB_in_N
        have hBi_eq : B ⟨iB.val, iB.isLt⟩ = B iB := rfl
        rw [hBi_eq, ← hA_eq_Bi] at hdisj
        obtain ⟨x, hx⟩ := hmeet
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        exact Finset.disjoint_left.mp hdisj hxB hxA
  · rw [dif_neg hA3] at hval
    by_cases hAE : A.1 ∈ E
    · rw [dif_pos hAE] at hval
      by_cases hB3 : B'.1 ∈ L3
      · rw [dif_pos hB3] at hval
        dsimp only at hval
        have := (eL3 ⟨B'.1, hB3⟩).isLt; omega
      · rw [dif_neg hB3] at hval
        by_cases hBE : B'.1 ∈ E
        · rw [dif_pos hBE] at hval
          dsimp only at hval
          have hcEq : cE ⟨A.1, hAE⟩ = cE ⟨B'.1, hBE⟩ := Fin.ext (by omega)
          exact hcE ⟨A.1, hAE⟩ ⟨B'.1, hBE⟩ (fun h : (⟨A.1, hAE⟩ : E) = ⟨B'.1, hBE⟩ => hne (Subtype.ext (Subtype.mk.inj h))) hmeet hcEq
        · rw [dif_neg hBE] at hval
          dsimp only at hval
          set iB := ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose
          have := iB.isLt; omega
    · rw [dif_neg hAE] at hval
      set iA := ((hcovE A.1 ((hL_split A.1 A.2).resolve_left hA3)).resolve_left hAE).choose
      have hA_in_N : A.1 ∈ N iA :=
        ((hcovE A.1 ((hL_split A.1 A.2).resolve_left hA3)).resolve_left hAE).choose_spec
      by_cases hB3 : B'.1 ∈ L3
      · rw [dif_pos hB3] at hval
        dsimp only at hval
        have hi_eq : iA = eL3 ⟨B'.1, hB3⟩ := Fin.ext hval
        have hB_eq_Bi : B'.1 = B iA := by
          have : (⟨B'.1, hB3⟩ : L3) = eL3.symm iA := by rw [hi_eq]; simp
          exact congrArg Subtype.val this
        have hdisj := hNdisjB iA A.1 hA_in_N
        have hBi_eq : B ⟨iA.val, iA.isLt⟩ = B iA := rfl
        rw [hBi_eq, ← hB_eq_Bi] at hdisj
        obtain ⟨x, hx⟩ := hmeet
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        exact Finset.disjoint_left.mp hdisj hxA hxB
      · rw [dif_neg hB3] at hval
        by_cases hBE : B'.1 ∈ E
        · rw [dif_pos hBE] at hval
          dsimp only at hval
          have := iA.isLt; omega
        · rw [dif_neg hBE] at hval
          dsimp only at hval
          set iB := ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose
          have hB_in_N : B'.1 ∈ N iB :=
            ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose_spec
          have hi_eq : iA = iB := Fin.ext hval
          rw [← hi_eq] at hB_in_N
          have hdisj := hNmatch iA A.1 hA_in_N B'.1 hB_in_N (fun h => hne (Subtype.ext h))
          obtain ⟨x, hx⟩ := hmeet
          obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
          exact Finset.disjoint_left.mp hdisj hxA hxB

/-
## Section 4: Full Theorem A (`Δ(G_2) ≤ 3`), High-Slack Pinch, and `r_min > √n` Descending Greedy
-/

/-- **Full Theorem A (Universal `Δ(G_2) ≤ 3` Extension)**:
If the large blocks `L3` admit a proper `n`-coloring and every vertex has at most 3 incident
2-edges (`Δ(G_2) ≤ 3`), then the coloring extends to all of `L` via `list_color_subcubic_edges`
and Vizing's theorem (requiring zero List-Brooks). -/
private theorem extend_of_deg2_le_three (n : ℕ) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdeg3 : ∀ v : Fin n, (L.filter (fun a => a.card = 2 ∧ v ∈ a)).card ≤ 3)
    (hcol3 : ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hdeg3' : ∀ v : Fin n, (L2.filter (fun e => v ∈ e)).card ≤ 3 := by
    intro v
    have heq : L2.filter (fun e => v ∈ e) = L.filter (fun a => a.card = 2 ∧ v ∈ a) := by
      ext a; simp [L2, and_assoc]
    rw [heq]; exact hdeg3 v
  obtain ⟨c3, hc3⟩ := hcol3
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun a => False.elim ?_, fun a => False.elim ?_⟩
    · have h2 := hsize a.1 a.2
      have h0 : a.1.card ≤ 0 := by simpa using Finset.card_le_univ a.1
      omega
    · have h2 := hsize a.1 a.2
      have h0 : a.1.card ≤ 0 := by simpa using Finset.card_le_univ a.1
      omega
  have hn_pos : 0 < n := by omega
  let avail : Finset (Fin n) → Finset (Fin n) := fun e =>
    Finset.univ \ ((L3.filter (fun a => (e ∩ a).Nonempty)).image c3)
  have hlist : ∀ e ∈ L2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      2 + (L2.filter (fun e' => u ∈ e')).card + (L2.filter (fun e' => v ∈ e')).card ≤ 2 * (avail e).card := by
    intro e he u hu v hv huv
    have he_eq : e = {u, v} := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ e := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2L2 e he])).symm
    let forb := (L3.filter (fun a => (e ∩ a).Nonempty)).image c3
    have hsub_forb : L3.filter (fun a => (e ∩ a).Nonempty) ⊆
        (L3.filter (fun a => u ∈ a)) ∪ (L3.filter (fun a => v ∈ a)) := by
      intro a ha
      obtain ⟨ha3, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxe, hxa⟩ := Finset.mem_inter.mp hx
      rw [he_eq] at hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha3, hxa⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha3, hxa⟩)
    have hforb_le : forb.card ≤ (L3.filter (fun a => u ∈ a)).card + (L3.filter (fun a => v ∈ a)).card :=
      Finset.card_image_le.trans ((Finset.card_le_card hsub_forb).trans (Finset.card_union_le _ _))
    have hforb_le_n : forb.card ≤ n := by
      calc forb.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    have hav_card : (avail e).card = n - forb.card := by
      dsimp only [avail, forb]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hu1 := deg2_add_two_t_le hsize hlin hcov u
    have hv1 := deg2_add_two_t_le hsize hlin hcov v
    have hn2 : 2 ≤ n := by
      have := u.isLt; have := v.isLt
      have hne_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      omega
    dsimp only [L2, L3] at *
    omega
  obtain ⟨c2, hc2_mem, hc2⟩ :=
    E19Agent9SubcubicD13.list_color_subcubic_edges hn_pos
      (fun E₀ h2E hdeg => vizing_edge_coloring E₀ 3 h2E hdeg)
      L2.card L2 avail rfl h2L2 hdeg3' hlist
  have hc23 : ∀ e ∈ L2, ∀ a ∈ L3, (e ∩ a).Nonempty → c2 e ≠ c3 a := by
    intro e he a ha hmeet hceq
    have hnot : c2 e ∉ (L3.filter (fun b => (e ∩ b).Nonempty)).image c3 :=
      (Finset.mem_sdiff.mp (hc2_mem e he)).2
    exact hnot (hceq ▸ Finset.mem_image_of_mem c3 (Finset.mem_filter.mpr ⟨ha, hmeet⟩))
  have hsplit : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := by
    intro a ha; have := hsize a ha
    by_cases h2 : a.card = 2
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h2⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, by omega⟩)
  let c : L → Fin n := fun a => if 3 ≤ a.1.card then c3 a.1 else c2 a.1
  refine ⟨c, fun A B hne hmeet hceq => ?_⟩
  dsimp only [c] at hceq
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · rw [if_pos hA, if_pos hB] at hceq
    exact hc3 A.1 A.2 hA B.1 B.2 hB (fun h => hne (Subtype.ext h)) hmeet hceq
  · rw [if_pos hA, if_neg hB] at hceq
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (Finset.mem_filter.mp h).2)
    have hAL3 : A.1 ∈ L3 := Finset.mem_filter.mpr ⟨A.2, hA⟩
    have hmeet' : (B.1 ∩ A.1).Nonempty := by rwa [Finset.inter_comm]
    exact hc23 B.1 hBL2 A.1 hAL3 hmeet' hceq.symm
  · rw [if_neg hA, if_pos hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (Finset.mem_filter.mp h).2)
    have hBL3 : B.1 ∈ L3 := Finset.mem_filter.mpr ⟨B.2, hB⟩
    exact hc23 A.1 hAL2 B.1 hBL3 hmeet hceq
  · rw [if_neg hA, if_neg hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (Finset.mem_filter.mp h).2)
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (Finset.mem_filter.mp h).2)
    exact hc2 A.1 hAL2 B.1 hBL2 (fun h => hne (Subtype.ext h)) hmeet hceq

/-- **High-Slack List-Greedy Pinch**:
If the large blocks `L3` admit a proper `n`-coloring and every 2-edge `{u, v} ∈ L2` satisfies
`d_2(u) + d_2(v) + t(u) + t(v) ≤ n + 1` (equivalently `∑_{B ∋ u} (|B| - 2) + ∑_{B ∋ v} (|B| - 2) ≥ n - 3`),
then the coloring extends greedily to all of `L` in arbitrary order. -/
private theorem extend_of_high_slack (n : ℕ) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hslack : ∀ e ∈ L, e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      (L.filter (fun a => a.card = 2 ∧ u ∈ a)).card +
      (L.filter (fun a => a.card = 2 ∧ v ∈ a)).card +
      (L.filter (fun a => 3 ≤ a.card ∧ u ∈ a)).card +
      (L.filter (fun a => 3 ≤ a.card ∧ v ∈ a)).card ≤ n + 1)
    (hcol3 : ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  obtain ⟨c3, hc3⟩ := hcol3
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun a => False.elim ?_, fun a => False.elim ?_⟩
    · have h2 := hsize a.1 a.2
      have h0 : a.1.card ≤ 0 := by simpa using Finset.card_le_univ a.1
      omega
    · have h2 := hsize a.1 a.2
      have h0 : a.1.card ≤ 0 := by simpa using Finset.card_le_univ a.1
      omega
  have hn_pos : 0 < n := by omega
  have hmain : ∀ E ⊆ L2,
      ∃ cE : Finset (Fin n) → Fin n,
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE e₁ ≠ cE e₂) ∧
        (∀ e ∈ E, ∀ a ∈ L3, (e ∩ a).Nonempty → cE e ≠ c3 a) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ⟨0, hn_pos⟩,
        fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert e₀ E' he₀ ih =>
      intro hsub
      have he₀L2 : e₀ ∈ L2 := hsub (Finset.mem_insert_self _ _)
      have hE'sub : E' ⊆ L2 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨cE', hcE', hcE'3⟩ := ih hE'sub
      obtain ⟨he₀L, he₀2⟩ := Finset.mem_filter.mp he₀L2
      obtain ⟨u, v, huv, he₀_eq⟩ := Finset.card_eq_two.mp he₀2
      let f3u : Finset (Fin n) := (L3.filter (fun a => u ∈ a)).image c3
      let f3v : Finset (Fin n) := (L3.filter (fun a => v ∈ a)).image c3
      let f2u : Finset (Fin n) := (E'.filter (fun e => u ∈ e)).image cE'
      let f2v : Finset (Fin n) := (E'.filter (fun e => v ∈ e)).image cE'
      let forb : Finset (Fin n) := (f3u ∪ f3v) ∪ (f2u ∪ f2v)
      have hf3u : f3u.card ≤ (L3.filter (fun a => u ∈ a)).card := Finset.card_image_le
      have hf3v : f3v.card ≤ (L3.filter (fun a => v ∈ a)).card := Finset.card_image_le
      have hf2u : f2u.card ≤ (L2.filter (fun e => u ∈ e)).card - 1 := by
        have hsub_u : E'.filter (fun e => u ∈ e) ⊆ (L2.filter (fun e => u ∈ e)).erase e₀ := by
          intro e he
          obtain ⟨heE', hue⟩ := Finset.mem_filter.mp he
          exact Finset.mem_erase.mpr ⟨fun h => he₀ (h ▸ heE'), Finset.mem_filter.mpr ⟨hE'sub heE', hue⟩⟩
        have hle := Finset.card_le_card hsub_u
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₀L2, he₀_eq ▸ by simp⟩)] at hle
        exact Finset.card_image_le.trans hle
      have hf2v : f2v.card ≤ (L2.filter (fun e => v ∈ e)).card - 1 := by
        have hsub_v : E'.filter (fun e => v ∈ e) ⊆ (L2.filter (fun e => v ∈ e)).erase e₀ := by
          intro e he
          obtain ⟨heE', hve⟩ := Finset.mem_filter.mp he
          exact Finset.mem_erase.mpr ⟨fun h => he₀ (h ▸ heE'), Finset.mem_filter.mpr ⟨hE'sub heE', hve⟩⟩
        have hle := Finset.card_le_card hsub_v
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₀L2, he₀_eq ▸ by simp⟩)] at hle
        exact Finset.card_image_le.trans hle
      have hforb_card : forb.card < n := by
        have hs := hslack e₀ he₀L he₀2 u (he₀_eq ▸ by simp) v (he₀_eq ▸ by simp) huv
        have heq_d2u : L.filter (fun a => a.card = 2 ∧ u ∈ a) = L2.filter (fun e => u ∈ e) := by
          ext a; simp [L2, and_assoc]
        have heq_d2v : L.filter (fun a => a.card = 2 ∧ v ∈ a) = L2.filter (fun e => v ∈ e) := by
          ext a; simp [L2, and_assoc]
        have heq_t3u : L.filter (fun a => 3 ≤ a.card ∧ u ∈ a) = L3.filter (fun a => u ∈ a) := by
          ext a; simp [L3, and_assoc]
        have heq_t3v : L.filter (fun a => 3 ≤ a.card ∧ v ∈ a) = L3.filter (fun a => v ∈ a) := by
          ext a; simp [L3, and_assoc]
        rw [heq_d2u, heq_d2v, heq_t3u, heq_t3v] at hs
        have hdu1 : 1 ≤ (L2.filter (fun e => u ∈ e)).card :=
          Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀L2, he₀_eq ▸ by simp⟩⟩
        have hdv1 : 1 ≤ (L2.filter (fun e => v ∈ e)).card :=
          Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀L2, he₀_eq ▸ by simp⟩⟩
        have hun : forb.card ≤ f3u.card + f3v.card + f2u.card + f2v.card := by
          calc forb.card ≤ (f3u ∪ f3v).card + (f2u ∪ f2v).card := Finset.card_union_le _ _
            _ ≤ (f3u.card + f3v.card) + (f2u.card + f2v.card) :=
                add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
            _ = f3u.card + f3v.card + f2u.card + f2v.card := by omega
        omega
      have hex_γ : (Finset.univ \ forb).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
        simp at this; omega
      obtain ⟨γ, hγ⟩ := hex_γ
      have hγ_not : γ ∉ forb := (Finset.mem_sdiff.mp hγ).2
      let cNew : Finset (Fin n) → Fin n := fun e => if e = e₀ then γ else cE' e
      refine ⟨cNew, ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne hmeet hceq
        dsimp only [cNew] at hceq
        by_cases h1 : e₁ = e₀
        · rw [if_pos h1] at hceq
          have h2 : e₂ ≠ e₀ := fun h => hne (h1.trans h.symm)
          rw [if_neg h2] at hceq
          have he₂E' : e₂ ∈ E' := (Finset.mem_insert.mp he₂).resolve_left h2
          obtain ⟨x, hx⟩ := hmeet
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          rw [h1, he₀_eq] at hx1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact hγ_not (Finset.mem_union_right _ (Finset.mem_union_left _
              (hceq ▸ Finset.mem_image_of_mem cE' (Finset.mem_filter.mpr ⟨he₂E', hx2⟩))))
          · exact hγ_not (Finset.mem_union_right _ (Finset.mem_union_right _
              (hceq ▸ Finset.mem_image_of_mem cE' (Finset.mem_filter.mpr ⟨he₂E', hx2⟩))))
        · rw [if_neg h1] at hceq
          have he₁E' : e₁ ∈ E' := (Finset.mem_insert.mp he₁).resolve_left h1
          by_cases h2 : e₂ = e₀
          · rw [if_pos h2] at hceq
            obtain ⟨x, hx⟩ := hmeet
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            rw [h2, he₀_eq] at hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact hγ_not (Finset.mem_union_right _ (Finset.mem_union_left _
                (hceq.symm ▸ Finset.mem_image_of_mem cE' (Finset.mem_filter.mpr ⟨he₁E', hx1⟩))))
            · exact hγ_not (Finset.mem_union_right _ (Finset.mem_union_right _
                (hceq.symm ▸ Finset.mem_image_of_mem cE' (Finset.mem_filter.mpr ⟨he₁E', hx1⟩))))
          · rw [if_neg h2] at hceq
            exact hcE' e₁ he₁E' e₂ ((Finset.mem_insert.mp he₂).resolve_left h2) hne hmeet hceq
      · intro e he a ha hmeet hceq
        dsimp only [cNew] at hceq
        by_cases h1 : e = e₀
        · rw [if_pos h1] at hceq
          obtain ⟨x, hx⟩ := hmeet
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          rw [h1, he₀_eq] at hx1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact hγ_not (Finset.mem_union_left _ (Finset.mem_union_left _
              (hceq ▸ Finset.mem_image_of_mem c3 (Finset.mem_filter.mpr ⟨ha, hx2⟩))))
          · exact hγ_not (Finset.mem_union_left _ (Finset.mem_union_right _
              (hceq ▸ Finset.mem_image_of_mem c3 (Finset.mem_filter.mpr ⟨ha, hx2⟩))))
        · rw [if_neg h1] at hceq
          exact hcE'3 e ((Finset.mem_insert.mp he).resolve_left h1) a ha hmeet hceq
  obtain ⟨c2, hc2, hc23⟩ := hmain L2 (Finset.Subset.refl L2)
  have hsplit : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := by
    intro a ha; have := hsize a ha
    by_cases h2 : a.card = 2
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h2⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, by omega⟩)
  let c : L → Fin n := fun a => if 3 ≤ a.1.card then c3 a.1 else c2 a.1
  refine ⟨c, fun A B hne hmeet hceq => ?_⟩
  dsimp only [c] at hceq
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · rw [if_pos hA, if_pos hB] at hceq
    exact hc3 A.1 A.2 hA B.1 B.2 hB (fun h => hne (Subtype.ext h)) hmeet hceq
  · rw [if_pos hA, if_neg hB] at hceq
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (Finset.mem_filter.mp h).2)
    have hAL3 : A.1 ∈ L3 := Finset.mem_filter.mpr ⟨A.2, hA⟩
    have hmeet' : (B.1 ∩ A.1).Nonempty := by rwa [Finset.inter_comm]
    exact hc23 B.1 hBL2 A.1 hAL3 hmeet' hceq.symm
  · rw [if_neg hA, if_pos hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (Finset.mem_filter.mp h).2)
    have hBL3 : B.1 ∈ L3 := Finset.mem_filter.mpr ⟨B.2, hB⟩
    exact hc23 A.1 hAL2 B.1 hBL3 hmeet hceq
  · rw [if_neg hA, if_neg hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (Finset.mem_filter.mp h).2)
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (Finset.mem_filter.mp h).2)
    exact hc2 A.1 hAL2 B.1 hBL2 (fun h => hne (Subtype.ext h)) hmeet hceq

/-- Descending-size greedy `n`-coloring of `L3` whenever every block `a ∈ L3` has `n < |a|^2`. -/
private theorem color_large_of_gt_sqrt (n : ℕ) (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hbig : ∀ a ∈ L, 3 ≤ a.card → n < a.card * a.card) :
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
        have hsub_bi : nbrs ⊆ a₀.biUnion (fun v => (S.erase a₀).filter (fun b => v ∈ b)) := by
          intro b hb
          obtain ⟨hbEr, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hb
          obtain ⟨hva₀, hvb⟩ := Finset.mem_inter.mp hv
          exact Finset.mem_biUnion.mpr ⟨v, hva₀, Finset.mem_filter.mpr ⟨hbEr, hvb⟩⟩
        have h1 : nbrs.card ≤ ∑ v ∈ a₀, ((S.erase a₀).filter (fun b => v ∈ b)).card :=
          (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
        set r := a₀.card
        have hr_le_n : r ≤ n := by
          calc a₀.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        have hper_v : ∀ v ∈ a₀, ((S.erase a₀).filter (fun b => v ∈ b)).card * (r - 1) ≤ n - r := by
          intro v hv
          have hpart := deg_partition hlin hcov v
          have ha₀_in : a₀ ∈ L.filter (fun b => v ∈ b) := Finset.mem_filter.mpr ⟨ha₀L, hv⟩
          have hsub_v : (S.erase a₀).filter (fun b => v ∈ b) ⊆ (L.filter (fun b => v ∈ b)).erase a₀ := by
            intro b hb
            obtain ⟨hbEr, hvb⟩ := Finset.mem_filter.mp hb
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hbEr).1,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hSL3 (Finset.mem_of_mem_erase hbEr))).1, hvb⟩⟩
          have hsum_er : ∑ b ∈ (L.filter (fun b => v ∈ b)).erase a₀, (b.card - 1) + (r - 1) = n - 1 := by
            rw [Finset.sum_erase_add _ _ ha₀_in]; exact hpart
          have hge : ((S.erase a₀).filter (fun b => v ∈ b)).card * (r - 1) ≤
              ∑ b ∈ (S.erase a₀).filter (fun b => v ∈ b), (b.card - 1) := by
            calc ((S.erase a₀).filter (fun b => v ∈ b)).card * (r - 1)
                = ∑ _b ∈ (S.erase a₀).filter (fun b => v ∈ b), (r - 1) := by simp
              _ ≤ ∑ b ∈ (S.erase a₀).filter (fun b => v ∈ b), (b.card - 1) := by
                  refine Finset.sum_le_sum fun b hb => ?_
                  have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
                  have := hmin b hbS; omega
          have hsum_sub := Finset.sum_le_sum_of_subset (f := fun b : Finset (Fin n) => b.card - 1) hsub_v
          omega
        have hsum_mul : (∑ v ∈ a₀, ((S.erase a₀).filter (fun b => v ∈ b)).card) * (r - 1) ≤ r * (n - r) := by
          rw [Finset.sum_mul]
          calc ∑ v ∈ a₀, ((S.erase a₀).filter (fun b => v ∈ b)).card * (r - 1)
              ≤ ∑ _v ∈ a₀, (n - r) := Finset.sum_le_sum hper_v
            _ = r * (n - r) := by simp [r]
        have hr2 : n < r * r := hbig a₀ ha₀L ha₀3
        have hkey : r * (n - r) < n * (r - 1) := by
          have heq1 : r * (n - r) + r * r = r * n := by
            rw [← mul_add, Nat.sub_add_cancel hr_le_n]
          have heq2 : n * (r - 1) + n = n * r := by
            calc n * (r - 1) + n = n * (r - 1) + n * 1 := by simp
              _ = n * (r - 1 + 1) := by rw [← mul_add]
              _ = n * r := by congr 1; omega
          have hcomm : r * n = n * r := mul_comm r n
          omega
        have hmul_lt : nbrs.card * (r - 1) < n * (r - 1) :=
          (Nat.mul_le_mul_right (r - 1) h1).trans_lt (hsum_mul.trans_lt hkey)
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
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

end E19Agent9D13

end

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- H1: Sparse-large-block / Conjecture 9.1 small-block core (`|L_{≥3}| ≤ n`),
with `Δ(G_2) ≥ 4` (Full Theorem A), outside the High-Slack List-Greedy Pinch
(`d_2(u) + d_2(v) + t(u) + t(v) ≤ n + 1`), and outside Theorem C-Sharp-2
(Potential-Guided Hybrid Peeling + Vizing, which unconditionally closes all
`(3*bmax - 4)*(|L_{≥3}| - 1) < (bmax - 1)*(n - |b|)` with zero `Δ_3` restrictions —
reaching `2n/5` for triples — plus bounded-`s(v)` spaces up to `~n/2`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n →
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  2 ≤ (L.filter fun a => 3 ≤ a.card).card →
  ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
    (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∀ b ∈ L, b.card ≤ ((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).card) →
  (∀ b ∈ L, ∃ a ∈ (L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card,
    b.card ≤ ((((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).erase a).filter
      fun e => (a ∩ e).Nonempty).card + 1) →
  (L.filter fun a => 3 ≤ a.card).card ≤ n →
  (∃ v : Fin n, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card) →
  (∃ e ∈ L, e.card = 2 ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
    n + 2 ≤ (L.filter fun a => a.card = 2 ∧ u ∈ a).card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
      (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card + (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card) →
  (¬ ∃ K bmax : ℕ, 1 ≤ K ∧ 3 ≤ bmax ∧ (∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax) ∧
    ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
      ∀ v : Fin n, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
    (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ n - b.card + 1) ∧
    (∀ b ∈ L, 3 ≤ b.card →
      (3 * bmax - 4) * ((L.filter fun a => 3 ≤ a.card).card - 1) < (bmax - 1) * (n - b.card) ∨
      ∀ v : Fin n, v ∉ b →
        2 * (L.filter fun a => 3 ≤ a.card).card +
          ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ n - b.card + 1)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Dense-large-block small-block core (`n < |L_{≥3}|`), excluding the `r_min > √n`
regime with either `Δ(G_2) ≤ 3` (Full Theorem A) or `d_2(u) + d_2(v) + t(u) + t(v) ≤ n + 1`
(High-Slack Pinch, which includes all `Δ(G_2) ≤ n/2 - √n`). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n →
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  2 ≤ (L.filter fun a => 3 ≤ a.card).card →
  ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
    (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∀ b ∈ L, b.card ≤ ((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).card) →
  (∀ b ∈ L, ∃ a ∈ (L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card,
    b.card ≤ ((((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).erase a).filter
      fun e => (a ∩ e).Nonempty).card + 1) →
  n < (L.filter fun a => 3 ≤ a.card).card →
  ¬ ((∀ a ∈ L, 3 ≤ a.card → n < a.card * a.card) ∧
    ((∀ v : Fin n, (L.filter fun a => a.card = 2 ∧ v ∈ a).card ≤ 3) ∨
     (∀ e ∈ L, e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
       (L.filter fun a => a.card = 2 ∧ u ∈ a).card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
       (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card + (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ n + 1))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n L hn13 hsize hlin hcov hcore hlarge2 hnot13 hsmall hext1 hext2
  by_cases hsparse : (L.filter fun a => 3 ≤ a.card).card ≤ n
  · have hcol3 : ∃ c3 : Finset (Fin n) → Fin n,
        ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b := by
      set L3 := L.filter fun a => 3 ≤ a.card
      let eL3 := L3.equivFin
      refine ⟨fun a => if h : a ∈ L3 then ⟨(eL3 ⟨a, h⟩).val, by have := (eL3 ⟨a, h⟩).isLt; omega⟩ else ⟨0, by omega⟩,
        fun a haL ha3 b hbL hb3 hne _ hceq => ?_⟩
      have ha : a ∈ L3 := Finset.mem_filter.mpr ⟨haL, ha3⟩
      have hb : b ∈ L3 := Finset.mem_filter.mpr ⟨hbL, hb3⟩
      dsimp only at hceq
      rw [dif_pos ha, dif_pos hb] at hceq
      have hval : (eL3 ⟨a, ha⟩).val = (eL3 ⟨b, hb⟩).val := Fin.mk.inj hceq
      have heq : (⟨a, ha⟩ : L3) = ⟨b, hb⟩ := eL3.injective (Fin.ext hval)
      exact hne (Subtype.mk.inj heq)
    by_cases hdeg3 : ∀ v : Fin n, (L.filter fun a => a.card = 2 ∧ v ∈ a).card ≤ 3
    · exact E19Agent9D13.extend_of_deg2_le_three n L hsize hlin hcov hdeg3 hcol3
    · have hdeg4 : ∃ v : Fin n, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card := by
        push Not at hdeg3
        obtain ⟨v, hv⟩ := hdeg3
        exact ⟨v, by omega⟩
      by_cases hslack : ∀ e ∈ L, e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
          (L.filter fun a => a.card = 2 ∧ u ∈ a).card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
          (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card + (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ n + 1
      · exact E19Agent9D13.extend_of_high_slack n L hsize hslack hcol3
      · have hnot_slack : ∃ e ∈ L, e.card = 2 ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
            n + 2 ≤ (L.filter fun a => a.card = 2 ∧ u ∈ a).card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
              (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card + (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card := by
          push Not at hslack
          obtain ⟨e, heL, he2, u, hu, v, hv, huv, hgt⟩ := hslack
          exact ⟨e, heL, he2, u, hu, v, hv, huv, by omega⟩
        by_cases hThmC : ∃ K bmax : ℕ, 1 ≤ K ∧ 3 ≤ bmax ∧ (∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax) ∧
            ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
              ∀ v : Fin n, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
            (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ n - b.card + 1) ∧
            (∀ b ∈ L, 3 ≤ b.card →
              (3 * bmax - 4) * ((L.filter fun a => 3 ≤ a.card).card - 1) < (bmax - 1) * (n - b.card) ∨
              ∀ v : Fin n, v ∉ b →
                2 * (L.filter fun a => 3 ≤ a.card).card +
                  ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ n - b.card + 1)
        · obtain ⟨K, bmax, hK1, hbmax3, hbmax, hK, hC1, hC2⟩ := hThmC
          exact E19Agent9D13.color_of_theorem_c n L hsize hlin hcov hlarge2 K bmax hK1 hbmax3 hbmax hK hC1 hC2
        · exact h1 n L hn13 hsize hlin hcov hcore hlarge2 hnot13 hsmall hext1 hext2 hsparse hdeg4 hnot_slack hThmC
  · have hdense : n < (L.filter fun a => 3 ≤ a.card).card := by omega
    by_cases hgt : (∀ a ∈ L, 3 ≤ a.card → n < a.card * a.card) ∧
        ((∀ v : Fin n, (L.filter fun a => a.card = 2 ∧ v ∈ a).card ≤ 3) ∨
         (∀ e ∈ L, e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
           (L.filter fun a => a.card = 2 ∧ u ∈ a).card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
           (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card + (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ n + 1))
    · obtain ⟨hbig, hdeg_or_slack⟩ := hgt
      have hcol3 := E19Agent9D13.color_large_of_gt_sqrt n (by omega) L hlin hcov hbig
      rcases hdeg_or_slack with hdeg3 | hslack
      · exact E19Agent9D13.extend_of_deg2_le_three n L hsize hlin hcov hdeg3 hcol3
      · exact E19Agent9D13.extend_of_high_slack n L hsize hslack hcol3
    · exact h2 n L hn13 hsize hlin hcov hcore hlarge2 hnot13 hsmall hext1 hext2 hdense hgt

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
