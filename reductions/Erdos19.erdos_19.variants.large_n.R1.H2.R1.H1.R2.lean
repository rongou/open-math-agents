import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Hall.Finite

/-!
# Reduction `R2` of `Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1` (Asymptotic Linear Large-Block Closure, De Werra Disjoint Closure, Hall Second-Block Obstruction & `b`-Collision Split)

-- Credit: @animeinc (reusing König's bipartite edge-coloring and `color_of_small_outside` from
-- `OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1` by @sanchan)

For any sufficiently large pairwise balanced design `(Fin n, K)` (`30 ≤ n`) in the huge-line regime
`∃ b ∈ K, n ≤ 2 * |b|`, with `u = n - |b|` and `LU(b) = {a ∈ K \ {b} : 2 ≤ |a ∩ (univ \ b)|}`, we prove
unconditionally:

1. **Full `u ≤ 10` closure (`E19LargeNAsymp`, `E19LargeNChangLawler`)**: closes `u = 0` (`K = {b}`),
   `u = 1` (`LU = ∅`), `u = 2` (`|LU| ≤ 1`), and all `3 ≤ u ≤ 10` (in fact ALL `|b| ≥ (3u - 5 + 3*((u-2)/2))/2`,
   asymptotically `|b| ≥ (9/13) n`, via Chang-Lawler + 1-step recoloring + greedy matching extension).
2. **De Werra Equitable Bipartite Edge-Coloring & Disjoint-Block Closure (`E19LargeNDeWerra`)**:
   proves De Werra's theorem from König's theorem and completely closes all disjoint large-block spaces
   (`∀ a ∈ LU(b), Disjoint a b`) for ALL `n ≤ 2 * |b|`.
3. **Matching-Extension Past `k = |b| - 1` (`E19LargeNSmallOutsidePlus`)**:
   extends any proper `k`-coloring of `LU(b)` to an `n`-coloring of `K` for `k ≤ |b|` unconditionally
   and for `k ≤ |b| + 1` whenever `(u - 1)^2 ≤ (u - 3) * |b|` (automatic for all `u ≥ 7, |b| ≥ u + 2`),
   forcing `|b| + 1 ≤ |LU(b)|` on every uncolorable large block.
4. **Second-Large-Block Hall Closure (`E19LargeNSecondBlockHall`)**:
   via Hall's Marriage Theorem star-by-star on `U \ a₀`, closes all spaces with `∃ a ∈ LU(b), u - 2 ≤ |a ∩ U|`,
   forcing `∀ a ∈ LU(b), |a ∩ U| + 3 ≤ n - |b|`.

Splits the narrow surviving band `n / 2 ≤ |b| < (9 / 13) n` (with `11 ≤ n - |b|` for `30 ≤ n`) into
three pairwise-disjoint regimes by `b`-collision degree `D_b(b) = max_{x ∈ b} deg_{LU(b)}(x)`:
- `H1`: Simple `b`-incidence (`D_b = 1`), narrow band `|b| + 1 < (3u - 3) / 2` (asymptotically `n/2 ≤ |b| < 3n/5`).
- `H2`: Pairwise `b`-collision (`D_b = 2`), narrow band `|b| + 1 < (3u) / 2` (asymptotically `n/2 ≤ |b| < 3n/5`).
- `H3`: High `b`-collision (`D_b ≥ 3`), linear narrow band `|b| < (3u - 5 + 3*((u-2)/2)) / 2` (`n/2 ≤ |b| < 9n/13`).
-/

section

open Finset
open scoped Classical

namespace E19LargeNAsymp

lemma exists_walk_of_reflTransGen {γ : Type*} {r : γ → γ → Prop} {u v : γ}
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

lemma swapCol_inj {D : ℕ} (γ₁ γ₂ : Fin D) :
    Function.Injective (fun γ : Fin D => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ) := by
  intro x y hxy
  by_cases hx1 : x = γ₁ <;> by_cases hx2 : x = γ₂ <;>
    by_cases hy1 : y = γ₁ <;> by_cases hy2 : y = γ₂ <;> simp_all

lemma ite_swapCol_eq {D : ℕ} (γ₁ γ₂ x : Fin D) :
    (if x = γ₁ ∨ x = γ₂ then (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) else x) =
    (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) := by
  by_cases h1 : x = γ₁ <;> by_cases h2 : x = γ₂ <;> simp [h1, h2]

/-- König's edge-coloring theorem for finite bipartite graphs: if every vertex on each side has
degree at most `D`, then the edge set `E ⊆ α × β` admits a proper `D`-edge-coloring. -/
theorem bipartite_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (E : Finset (α × β)) (D : ℕ)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D) :
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim⟩
  | @insert ab E' hab ih =>
    rcases ab with ⟨a, b⟩
    have hL' : ∀ x : α, (E'.filter (fun e => e.1 = x)).card ≤ D := fun x =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hL x)
    have hR' : ∀ y : β, (E'.filter (fun e => e.2 = y)).card ≤ D := fun y =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hR y)
    obtain ⟨c', hcL', hcR'⟩ := ih hL' hR'
    let cfn : α × β → Option (Fin D) := fun e => if h : e ∈ E' then some (c' ⟨e, h⟩) else none
    have hcfn_L : ∀ x y₁ y₂ γ, cfn (x, y₁) = some γ → cfn (x, y₂) = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x, y₁), m₁⟩ = c' ⟨(x, y₂), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcL' ⟨(x, y₁), m₁⟩ ⟨(x, y₂), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.2) h)) rfl heq
    have hcfn_R : ∀ x₁ x₂ y γ, cfn (x₁, y) = some γ → cfn (x₂, y) = some γ → x₁ = x₂ := by
      intro x₁ x₂ y γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x₁, y), m₁⟩ = c' ⟨(x₂, y), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcR' ⟨(x₁, y), m₁⟩ ⟨(x₂, y), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.1) h)) rfl heq
    have hlt_a : (E'.filter (fun e => e.1 = a)).card < D := by
      have h1 := hL a
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    have hlt_b : (E'.filter (fun e => e.2 = b)).card < D := by
      have h1 := hR b
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    -- Find a free color γ₁ at a
    have hex_γ₁ : ∃ γ₁ : Fin D, ∀ y : β, cfn (a, y) ≠ some γ₁ := by
      let usedA : Finset (Fin D) := (E'.filter (fun e => e.1 = a)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedA.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_a
      obtain ⟨γ₁, _, hγ₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₁, fun y hy => hγ₁ ?_⟩
      dsimp only [cfn] at hy
      split_ifs at hy with hm
      rw [Finset.mem_image]
      refine ⟨⟨(a, y), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hy⟩
    -- Find a free color γ₂ at b
    have hex_γ₂ : ∃ γ₂ : Fin D, ∀ x : α, cfn (x, b) ≠ some γ₂ := by
      let usedB : Finset (Fin D) := (E'.filter (fun e => e.2 = b)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedB.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_b
      obtain ⟨γ₂, _, hγ₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₂, fun x hx => hγ₂ ?_⟩
      dsimp only [cfn] at hx
      split_ifs at hx with hm
      rw [Finset.mem_image]
      refine ⟨⟨(x, b), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hx⟩
    obtain ⟨γ₁, hγ₁⟩ := hex_γ₁
    obtain ⟨γ₂, hγ₂⟩ := hex_γ₂
    -- Swap γ₁ and γ₂ on the (γ₁, γ₂)-component of Sum.inr b
    let Hstep : (α ⊕ β) → (α ⊕ β) → Prop := fun u v =>
      match u, v with
      | Sum.inl x, Sum.inr y => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | Sum.inr y, Sum.inl x => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | _, _ => False
    have hHsymm : ∀ u v, Hstep u v → Hstep v u := by
      rintro (x | y) (x' | y') h <;> exact h
    let Reach : α ⊕ β → Prop := Relation.ReflTransGen Hstep (Sum.inr b)
    have hnot_reach_a : γ₁ ≠ γ₂ → ¬ Reach (Sum.inl a) := by
      intro hne hreach
      have hex : ∃ k : ℕ, ∃ p : ℕ → α ⊕ β, p 0 = Sum.inr b ∧ p k = Sum.inl a ∧
          ∀ i < k, Hstep (p i) (p (i + 1)) := exists_walk_of_reflTransGen hreach
      let k := Nat.find hex
      obtain ⟨p, hp0, hpk, hp⟩ := Nat.find_spec hex
      have hnoback : ∀ i, i + 2 ≤ k → p (i + 2) ≠ p i := by
        intro i hi heq
        have hlt : k - 2 < k := by omega
        apply Nat.find_min hex hlt
        refine ⟨fun j => if j ≤ i then p j else p (j + 2), ?_, ?_, ?_⟩
        · simp [hp0]
        · dsimp only
          split_ifs with hji
          · have hki : k - 2 = i := by omega
            have hk2 : i + 2 = k := by omega
            rw [hki, ← heq, hk2, hpk]
          · have : k - 2 + 2 = k := by omega
            rw [this, hpk]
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
      -- Alternating parity and color invariant along the minimal walk p
      have hinv : ∀ i ≤ k,
          (i % 2 = 0 → (∃ y, p i = Sum.inr y) ∧
            ∀ (hi : 0 < i), ∃ x y, p (i - 1) = Sum.inl x ∧ p i = Sum.inr y ∧ cfn (x, y) = some γ₂) ∧
          (i % 2 = 1 → (∃ x, p i = Sum.inl x) ∧
            ∃ x y, p (i - 1) = Sum.inr y ∧ p i = Sum.inl x ∧ cfn (x, y) = some γ₁) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨fun _ => ⟨⟨b, hp0⟩, fun h0 => (Nat.lt_irrefl 0 h0).elim⟩, fun h1 => by omega⟩
        | succ i ihi =>
          intro hik
          obtain ⟨heven, hodd⟩ := ihi (by omega)
          have hstep := hp i (by omega)
          constructor
          · intro hmod
            have hodd_i : i % 2 = 1 := by omega
            obtain ⟨⟨x, hpx⟩, x₀, y₀, hpim, hpx₀, hcol_in⟩ := hodd hodd_i
            have hx_eq : x₀ = x := Sum.inl.inj (hpx₀.symm.trans hpx)
            subst x₀
            rw [hpx] at hstep
            cases hpi1 : p (i + 1) with
            | inl x' => rw [hpi1] at hstep; exact hstep.elim
            | inr y =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₂ := by
                rcases hstep with h1 | h2
                · exfalso
                  have hy_eq : y = y₀ := hcfn_L x y y₀ γ₁ h1 hcol_in
                  have hback : p (i - 1 + 2) = p (i - 1) := by
                    have : i - 1 + 2 = i + 1 := by omega
                    rw [this, hpi1, hpim, hy_eq]
                  exact hnoback (i - 1) (by omega) hback
                · exact h2
              exact ⟨⟨y, rfl⟩, fun _ => ⟨x, y, by simpa using hpx, rfl, hcol_out⟩⟩
          · intro hmod
            have heven_i : i % 2 = 0 := by omega
            obtain ⟨⟨y, hpy⟩, hprev⟩ := heven heven_i
            rw [hpy] at hstep
            cases hpi1 : p (i + 1) with
            | inr y' => rw [hpi1] at hstep; exact hstep.elim
            | inl x =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₁ := by
                rcases hstep with h1 | h2
                · exact h1
                · exfalso
                  rcases i with _ | i'
                  · have hyb : y = b := Sum.inr.inj (hpy.symm.trans hp0)
                    subst hyb
                    exact hγ₂ x h2
                  · obtain ⟨x₀, y₀, hpim, hpy₀, hcol_in⟩ := hprev (Nat.succ_pos i')
                    have hy_eq : y₀ = y := Sum.inr.inj (hpy₀.symm.trans hpy)
                    subst y₀
                    have hx_eq : x = x₀ := hcfn_R x x₀ y γ₂ h2 hcol_in
                    have hpim' : p i' = Sum.inl x₀ := by simpa using hpim
                    have hback : p (i' + 2) = p i' := by
                      have : i' + 2 = i' + 1 + 1 := by omega
                      rw [this, hpi1, hpim', hx_eq]
                    exact hnoback i' (by omega) hback
              exact ⟨⟨x, rfl⟩, x, y, by simpa using hpy, rfl, hcol_out⟩
      obtain ⟨heven_k, hodd_k⟩ := hinv k le_rfl
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · obtain ⟨⟨y, hpy⟩, _⟩ := heven_k hk0
        have := hpk.symm.trans hpy; cases this
      · obtain ⟨_, x, y, _, hpx, hcol⟩ := hodd_k hk1
        have hxa : x = a := Sum.inl.inj (hpx.symm.trans hpk)
        subst hxa
        exact hγ₁ y hcol
    -- Define the swapped coloring on E' (when γ₁ = γ₂, swap is identity!)
    let swapCol : Fin D → Fin D := fun γ => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ
    have hswap_inj : Function.Injective swapCol := swapCol_inj γ₁ γ₂
    let c'' : E' → Fin D := fun e =>
      if Reach (Sum.inl e.1.1) ∧ (c' e = γ₁ ∨ c' e = γ₂) then swapCol (c' e) else c' e
    have hreach_edge : ∀ e : E', (c' e = γ₁ ∨ c' e = γ₂) →
        (Reach (Sum.inl e.1.1) ↔ Reach (Sum.inr e.1.2)) := by
      intro e hcol
      have hcfn_e : cfn e.1 = some γ₁ ∨ cfn e.1 = some γ₂ := by
        dsimp only [cfn]; rw [dif_pos e.2]; rcases hcol with h | h <;> simp [h]
      have hst : Hstep (Sum.inl e.1.1) (Sum.inr e.1.2) := hcfn_e
      exact ⟨fun h => h.tail hst, fun h => h.tail (hHsymm (Sum.inl e.1.1) (Sum.inr e.1.2) hst)⟩
    have hc''_L : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcL' e₁ e₂ hne heq
      dsimp only [c''] at hcol
      rw [← heq] at hcol
      by_cases hr : Reach (Sum.inl e₁.1.1)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hc''_R : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcR' e₁ e₂ hne heq
      have hr1 : c'' e₁ = if Reach (Sum.inr e₁.1.2) ∧ (c' e₁ = γ₁ ∨ c' e₁ = γ₂) then swapCol (c' e₁) else c' e₁ := by
        dsimp only [c'']
        by_cases h1 : c' e₁ = γ₁ ∨ c' e₁ = γ₂
        · simp [h1, hreach_edge e₁ h1]
        · simp [h1]
      have hr2 : c'' e₂ = if Reach (Sum.inr e₂.1.2) ∧ (c' e₂ = γ₁ ∨ c' e₂ = γ₂) then swapCol (c' e₂) else c' e₂ := by
        dsimp only [c'']
        by_cases h2 : c' e₂ = γ₁ ∨ c' e₂ = γ₂
        · simp [h2, hreach_edge e₂ h2]
        · simp [h2]
      rw [hr1, hr2, ← heq] at hcol
      by_cases hr : Reach (Sum.inr e₁.1.2)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hfree_a : ∀ e : E', e.1.1 = a → c'' e ≠ γ₁ := by
      intro e hea hcol
      dsimp only [c''] at hcol
      by_cases hne : γ₁ = γ₂
      · subst hne
        have hce : c' e = γ₁ := by
          split_ifs at hcol with h
          · exact h.2.elim id id
          · exact hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hce]
        exact hγ₁ e.1.2 this
      · have hnr : ¬ Reach (Sum.inl e.1.1) := by rw [hea]; exact hnot_reach_a hne
        simp only [hnr, false_and, ↓reduceIte] at hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hcol]
        exact hγ₁ e.1.2 this
    have hfree_b : ∀ e : E', e.1.2 = b → c'' e ≠ γ₁ := by
      intro e heb hcol
      have hrb : Reach (Sum.inr e.1.2) := by rw [heb]
      have hne2 : c' e ≠ γ₂ := by
        intro h2
        have : cfn (e.1.1, b) = some γ₂ := by
          dsimp only [cfn]; rw [← heb, dif_pos e.2, h2]
        exact hγ₂ e.1.1 this
      dsimp only [c''] at hcol
      by_cases h1 : c' e = γ₁
      · have hra : Reach (Sum.inl e.1.1) := (hreach_edge e (Or.inl h1)).mpr hrb
        simp only [hra, h1, true_or, and_self, ↓reduceIte, swapCol] at hcol
        exact hne2 (h1.trans hcol.symm)
      · have hnot : ¬ (c' e = γ₁ ∨ c' e = γ₂) := by tauto
        simp only [hnot, and_false, ↓reduceIte] at hcol
        exact h1 hcol
    -- Extend c'' to insert (a, b) E' by assigning γ₁ to (a, b)
    let c : ↑(insert (a, b) E') → Fin D := fun e =>
      if h : e.1 ∈ E' then c'' ⟨e.1, h⟩ else γ₁
    refine ⟨c, ?_, ?_⟩
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_L ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_a ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_a ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_R ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_b ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_b ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))


theorem color_of_small_outside {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hcU : ∃ cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hbk : k + 1 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  obtain ⟨cU, hcU_prop⟩ := hcU
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hkn : k + 1 ≤ n := by omega
  let F : ℕ := b.card + u - 1 - k
  have huF : u ≤ F := by omega
  have h1kF : 1 + k + F = n := by omega
  -- Bipartite 2-line graph G between b and U
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  -- Classification of lines in L \ ({b} ∪ LU) as unique pairs in G
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  -- Degree of x ∈ b in G is at most u ≤ F
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (h1.trans h2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact (hG_mem p).mp (Finset.mem_filter.mp hp).1 |>.2.1)
  -- For each y ∈ U, count lines in LU' hitting y and b (T_y) and lines inside U (S_y)
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    -- Every a ∈ Ty y ∪ Sy y contains a point of U.erase y, pairwise disjointly
    have hex_pt : ∀ a ∈ Ty y ∪ Sy y, ∃ w ∈ U.erase y, w ∈ a := by
      intro a ha
      have haLU' : a ∈ LU' ∧ y ∈ a := by
        rcases Finset.mem_union.mp ha with h | h <;> exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
      have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
      have hy_in : y ∈ a ∩ U := Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩
      have hpos : 0 < ((a ∩ U).erase y).card := by rw [Finset.card_erase_of_mem hy_in]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwy, hw_in⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw_in
      exact ⟨w, Finset.mem_erase.mpr ⟨hwy, hwU⟩, hwa⟩
    let pick : Finset (Fin n) → Fin n := fun a =>
      if h : a ∈ Ty y ∪ Sy y then (hex_pt a h).choose else y
    have hinj : Set.InjOn pick ((Ty y ∪ Sy y : Finset _) : Set _) := by
      intro a₁ h₁ a₂ h₂ heq
      have h₁' : a₁ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₁
      have h₂' : a₂ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₂
      by_contra hne
      dsimp only [pick] at heq
      rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_pt a₁ h₁').choose
      have hw1 := (hex_pt a₁ h₁').choose_spec
      have hw2 := (hex_pt a₂ h₂').choose_spec
      have hwa1 : w ∈ a₁ := hw1.2
      have hwa2 : w ∈ a₂ := heq ▸ hw2.2
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1.1).1
      have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have ha1L : a₁ ∈ L := by
        rcases Finset.mem_union.mp h₁' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp h₂' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have hle1 := hlin a₁ ha1L a₂ ha2L hne
      omega
    calc (Ty y ∪ Sy y).card = ((Ty y ∪ Sy y).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (fun w hw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pick]; rw [dif_pos ha]; exact (hex_pt a ha).choose_spec.1)
      _ = u - 1 := Finset.card_erase_of_mem hyU
  -- Exact count of G-edges at y ∈ U: (G.filter (·.2 = y)).card + (Ty y).card = b.card
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card + (Ty y).card = b.card := by
    intro y hyU
    let badX := b.filter (fun x => (x, y) ∉ G)
    let goodX := b.filter (fun x => (x, y) ∈ G)
    have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
    have hgood_eq : goodX.card = (G.filter (fun p => p.2 = y)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      congr 1; ext ⟨x, y'⟩
      simp only [goodX, Finset.mem_image, Finset.mem_filter, hG_mem]
      constructor
      · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨hx', hyU, hL⟩, rfl⟩
      · rintro ⟨⟨hx', hy', hL⟩, rfl⟩
        exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
    -- Bijection between badX and Ty y
    have hbad_eq : badX.card = (Ty y).card := by
      have hex_line : ∀ x ∈ badX, ∃ a ∈ Ty y, x ∈ a := by
        intro x hx
        have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
        have hnotG : (x, y) ∉ G := (Finset.mem_filter.mp hx).2
        have hxy : x ≠ y := hne_of_bU x hxb y hyU
        obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
        have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
        have heLU : e ∈ LU := by
          by_contra hnotLU
          obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb hnotLU
          have hxx' : x = x' := by
            have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right (hne_of_bU x hxb y' hy'U)
          have hyy' : y = y' := by
            have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
          exact hnotG ((hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩)
        have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx
        dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have hx1a : x₁ ∈ a := ha1.2
        have hx2a : x₂ ∈ a := heq ▸ ha2.2
        have hx1b : x₁ ∈ b := (Finset.mem_filter.mp hx₁).1
        have hx2b : x₂ ∈ b := (Finset.mem_filter.mp hx₂).1
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin a haL b hb hab
        omega
      · intro a ha
        obtain ⟨haLU', hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL : ({x, y} : Finset (Fin n)) ∈ L := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
            have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have hsub : insert x (a ∩ U) ⊆ a := Finset.insert_subset hxa Finset.inter_subset_left
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hx_nU] at this
            omega
          have hne : a ≠ {x, y} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb y hyU)] at ha_card; omega
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ {x, y} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
          have h2le : 2 ≤ (a ∩ {x, y}).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
          have hle1 := hlin a haL {x, y} hpairL hne
          omega
        refine ⟨x, hx_bad, ?_⟩
        dsimp only [toLine]; rw [dif_pos hx_bad]
        set a' := (hex_line x hx_bad).choose
        have ha'1 := (hex_line x hx_bad).choose_spec
        have hya' : y ∈ a' := (Finset.mem_filter.mp ha'1.1).2.1
        have hxa' : x ∈ a' := ha'1.2
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha'1.1).1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
        by_contra hne
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a' ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2le : 2 ≤ (a' ∩ a).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin a' ha'L a haL hne
        omega
    change goodX.card + badX.card = b.card at hpart
    omega
  -- Color classes of cU on LU'
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  have hBcov_le : ∀ c : Fin k, (Bcov c).card ≤ (classC c).card := by
    intro c
    calc (Bcov c).card ≤ ∑ a ∈ classC c, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ classC c, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = (classC c).card := by simp
  have hUcov_ge : ∀ c : Fin k, 2 * (classC c).card ≤ (Ucov c).card := by
    intro c
    have hdisj : ((classC c) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
      intro a₁ h₁ a₂ h₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
      have hc1 : cU A₁ = c := (Finset.mem_filter.mp hA₁).2
      have hc2 : cU A₂ = c := (Finset.mem_filter.mp hA₂).2
      have hdisjA : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne_int
        have hmeet : (A₁.1 ∩ A₂.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h)) hmeet (hc1.trans hc2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisjA (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    rw [Finset.card_biUnion hdisj]
    calc 2 * (classC c).card = ∑ _a ∈ classC c, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ classC c, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  -- Needed matchings for each y ∈ U
  let need : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  -- Inductive extraction of pairwise edge-disjoint matchings M c ⊆ G for c : Fin k
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (need y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩
      intro y _; simp
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneed⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedCnt : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let Need : Finset (Fin n) := (U \ Ucov c₀).filter (fun y => matchedCnt y < need y)
      -- Greedily build a matching M₀ ⊆ G \ prevE covering every y ∈ Need
      have hex_M₀ : ∀ W ⊆ Need, ∃ M₀ : Finset (Fin n × Fin n),
          M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₀, e.1 ∉ Bcov c₀ ∧ e.2 ∈ W) ∧
          (∀ y ∈ W, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
        | @insert y W' hyW' ihW =>
          intro hWsub
          obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, hM₀card⟩ :=
            ihW ((Finset.subset_insert y W').trans hWsub)
          have hyNeed : y ∈ Need := hWsub (Finset.mem_insert_self y W')
          obtain ⟨hyDiff, hyLt⟩ := Finset.mem_filter.mp hyNeed
          obtain ⟨hyU, hy_nUcov⟩ := Finset.mem_sdiff.mp hyDiff
          let badX : Finset (Fin n) := b.filter (fun x => (x, y) ∉ G)
          let usedX : Finset (Fin n) := prevC.biUnion (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst)
          let Forb : Finset (Fin n) := badX ∪ usedX ∪ Bcov c₀ ∪ M₀.image Prod.fst
          have hbad_card : badX.card = (Ty y).card := by
            have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
            have hgood : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
              rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
              congr 1; ext ⟨x, y'⟩
              simp only [Finset.mem_image, Finset.mem_filter, hG_mem]
              constructor
              · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
              · rintro ⟨⟨hx', hy', hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
            have hdeg := hG_deg_y y hyU
            change (b.filter (fun x => (x, y) ∈ G)).card + badX.card = b.card at hpart
            omega
          have hused_card : usedX.card ≤ matchedCnt y := by
            have hsub_u : usedX ⊆ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).biUnion
                (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst) := by
              intro x hx
              obtain ⟨c, hc, hxin⟩ := Finset.mem_biUnion.mp hx
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxin
              obtain ⟨heM, hey⟩ := Finset.mem_filter.mp he
              refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2, ⟨e.1, by rwa [← hey]⟩⟩, hxin⟩
            calc usedX.card
                ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c),
                    (((M c).filter (fun e => e.2 = y)).image Prod.fst).card :=
                  (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
              _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c), 1 := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_)
                  by_contra hne
                  exact (hMmatch c e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne).2
                    ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
              _ = matchedCnt y := by simp [matchedCnt]
          have hW'_le : W'.card + 1 ≤ (U \ Ucov c₀).card := by
            have hsub : insert y W' ⊆ U \ Ucov c₀ := fun z hz => (Finset.mem_filter.mp (hWsub hz)).1
            have := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hyW'] at this
          have hUdiff : (U \ Ucov c₀).card + (Ucov c₀).card = u := by
            exact Finset.card_sdiff_add_card_eq_card (hUcov_sub c₀)
          have hForb_lt : Forb.card < b.card := by
            have h1 : Forb.card ≤ badX.card + usedX.card + (Bcov c₀).card + (M₀.image Prod.fst).card := by
              dsimp only [Forb]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have h2 : (M₀.image Prod.fst).card ≤ W'.card := Finset.card_image_le.trans (le_of_eq hM₀card)
            have h3 := hBcov_le c₀
            have h4 := hUcov_ge c₀
            have hneed_pos : 0 < need y := by omega
            have hneed_eq : need y = k - (Ty y).card - (u - 1) := by dsimp only [need, F]; omega
            omega
          obtain ⟨x, hxb, hxForb⟩ := Finset.exists_mem_notMem_of_card_lt_card hForb_lt
          have hx_not_bad : x ∉ badX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hx_not_used : x ∉ usedX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          have hx_not_Bcov : x ∉ Bcov c₀ := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hx_not_M0 : x ∉ M₀.image Prod.fst := fun h => hxForb (Finset.mem_union_right _ h)
          have hxyG : (x, y) ∈ G := by
            by_contra hnot; exact hx_not_bad (Finset.mem_filter.mpr ⟨hxb, hnot⟩)
          have hxy_nprev : (x, y) ∉ prevE := by
            intro hmem
            obtain ⟨c, hc, hxyM⟩ := Finset.mem_biUnion.mp hmem
            apply hx_not_used
            exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxyM, rfl⟩, rfl⟩⟩
          have hxy_nM0 : (x, y) ∉ M₀ := fun h => hx_not_M0 (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)
          refine ⟨insert (x, y) M₀, Finset.insert_subset hxyG hM₀G,
            Finset.disjoint_insert_left.mpr ⟨hxy_nprev, hM₀prev⟩, ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact (hne rfl).elim
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₂, h₂', h.symm⟩),
                fun h => hyW' (by dsimp only at h; rw [h]; exact (hM₀av e₂ h₂').2)⟩
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₁, h₁', h⟩),
                fun h => hyW' (by dsimp only at h; rw [← h]; exact (hM₀av e₁ h₁').2)⟩
            · exact hM₀m e₁ h₁' e₂ h₂' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_not_Bcov, Finset.mem_insert_self y W'⟩
            · exact ⟨(hM₀av e he').1, Finset.mem_insert_of_mem (hM₀av e he').2⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM₀cov z hz'
              exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW', hM₀card]
      obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, _⟩ := hex_M₀ Need (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀G; exact hMG c]
      · intro c hc; dsimp only [M']; rw [if_neg (fun h => by rw [h] at hc; dsimp only [c₀] at hc; omega)]
        exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀m; exact hMmatch c]
      · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
        · subst hc; exact ⟨(hM₀av e he).1, (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM₀av e he).2).1).2⟩
        · exact hMavoid c e he
      · intro c₁ c₂ hne
        dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2]
          by_cases hc2 : c₂.val < j
          · exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)) hM₀prev
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · rw [if_neg h1, if_pos h2]
          by_cases hc1 : c₁.val < j
          · exact (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)) hM₀prev).symm
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · rw [if_neg h1, if_neg h2]
          exact hMdisj c₁ c₂ hne
      · intro y hyU
        have hprev := hMneed y hyU
        have havail_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c)).card =
            (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card +
              (if y ∉ Ucov c₀ then 1 else 0) := by
          by_cases hy0 : y ∉ Ucov c₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hyc⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · exact Or.inr ⟨h, hyc⟩
                · exact Or.inl h
              · rintro (rfl | ⟨hlt, hyc⟩)
                · exact ⟨Nat.lt_succ_self _, hy0⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hyc⟩
              refine ⟨?_, hyc⟩
              by_contra hge
              have hceq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
              exact hy0 (hceq ▸ hyc)
            · rintro ⟨hlt, hyc⟩; exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
        have hmatch_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)).card =
            matchedCnt y + (if ∃ x, (x, y) ∈ M₀ then 1 else 0) := by
          by_cases hy0 : ∃ x, (x, y) ∈ M₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hx⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · right; refine ⟨h, ?_⟩
                  have hne : c ≠ c₀ := fun hc => by rw [hc] at h; dsimp only [c₀] at h; omega
                  simpa [M', hne] using hx
                · exact Or.inl h
              · rintro (hc_eq | ⟨hlt, hx⟩)
                · have hceq : c = c₀ := Fin.ext hc_eq
                  refine ⟨by rw [hceq]; exact Nat.lt_succ_self _, ?_⟩
                  rw [hceq]; dsimp only [M']; rw [if_pos rfl]; exact hy0
                · have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
                  exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := by
                rintro rfl; exact hy0 (by simpa [M'] using hx)
              have hlt' : c.val < j := by have : c.val ≠ j := fun h => hne (Fin.ext h); omega
              exact ⟨hlt', by simpa [M', hne] using hx⟩
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
              exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
        rw [havail_eq, hmatch_eq]
        by_cases hlt : matchedCnt y < need y
        · by_cases hy0 : y ∉ Ucov c₀
          · have hyN : y ∈ Need := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy0⟩, hlt⟩
            rw [if_pos hy0, if_pos (hM₀cov y hyN)]
            change min (need y) _ ≤ matchedCnt y at hprev
            omega
          · rw [if_neg hy0]; change min (need y) _ ≤ matchedCnt y at hprev; omega
        · omega
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneed⟩ := hex_M k le_rfl
  let allM : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ allM
  -- Bound degrees of G' by F
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ F := fun x =>
    ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hG_deg_x x)).trans huF
  have hG'_R : ∀ y : Fin n, (G'.filter (fun e => e.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · -- Count available colors for y in Fin k
      have havail_ge : k - ((Ty y).card + (Sy y).card) ≤
          (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun c => y ∈ Ucov c)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hcov_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤ (Ty y).card + (Sy y).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              ((Ty y ∪ Sy y).attach.image (fun A => cU ⟨A.1, by
                rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩)) := by
            intro c hc
            obtain ⟨a, ha, hyaU⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            have hyA : y ∈ A.1 := (Finset.mem_inter.mp hyaU).1
            have hATS : A.1 ∈ Ty y ∪ Sy y := by
              by_cases hhit : (A.1 ∩ b).Nonempty
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, hyA, hhit⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨A.2, hyA,
                  Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hhit)⟩)
            exact Finset.mem_image.mpr ⟨⟨A.1, hATS⟩, Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩
          have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          calc (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
              ≤ ((Ty y ∪ Sy y).attach.image _).card := Finset.card_le_card hsub
            _ ≤ (Ty y ∪ Sy y).card := Finset.card_image_le.trans (by rw [Finset.card_attach])
            _ = (Ty y).card + (Sy y).card := Finset.card_union_of_disjoint hdisj_TS
        have heq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c) =
            Finset.univ.filter (fun c : Fin k => ¬ y ∈ Ucov c) := by
          ext c; simp
        rw [heq]; omega
      have hTS := hTy_add_Sy y hyU
      have hdeg_y := hG_deg_y y hyU
      have hu1 : 1 ≤ u := Finset.card_pos.mpr ⟨y, hyU⟩
      have hneed_le_avail : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        dsimp only [need, F]; omega
      have hmatched_ge : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card := by
        have h := hMneed y hyU
        rw [min_eq_left hneed_le_avail] at h
        exact h
      -- Each color c with ∃ x, (x, y) ∈ M c contributes a distinct edge in allM.filter (·.2 = y) ⊆ G.filter (·.2 = y)
      have hallM_ge : need y ≤ (allM.filter (fun e => e.2 = y)).card := by
        let Cset := Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)
        let pickE : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Cset then ((Finset.mem_filter.mp h).2.2.choose, y) else (y, y)
        have hinj : Set.InjOn pickE Cset := by
          intro c₁ h₁ c₂ h₂ heq
          have h₁' : c₁ ∈ Cset := Finset.mem_coe.mp h₁
          have h₂' : c₂ ∈ Cset := Finset.mem_coe.mp h₂
          by_contra hne
          dsimp only [pickE] at heq
          rw [dif_pos h₁', dif_pos h₂'] at heq
          have hm1 : ((Finset.mem_filter.mp h₁').2.2.choose, y) ∈ M c₁ := (Finset.mem_filter.mp h₁').2.2.choose_spec
          have hm2 : ((Finset.mem_filter.mp h₂').2.2.choose, y) ∈ M c₂ := (Finset.mem_filter.mp h₂').2.2.choose_spec
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne) hm1 (heq ▸ hm2)
        have hsub : Cset.image pickE ⊆ allM.filter (fun e => e.2 = y) := by
          intro e he
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
          dsimp only [pickE]; rw [dif_pos hc]
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
            (Finset.mem_filter.mp hc).2.2.choose_spec⟩, rfl⟩
        calc need y ≤ Cset.card := hmatched_ge
          _ = (Cset.image pickE).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (allM.filter (fun e => e.2 = y)).card := Finset.card_le_card hsub
      have hsub_G : allM.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y) := by
        intro e he
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
        obtain ⟨c, _, heM⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_filter.mpr ⟨hMG c heM, h2⟩
      have hsdiff : G'.filter (fun e => e.2 = y) = G.filter (fun e => e.2 = y) \ allM.filter (fun e => e.2 = y) := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsdiff, Finset.card_sdiff_of_subset hsub_G]
      dsimp only [need] at hallM_ge
      omega
    · have hempty : G'.filter (fun e => e.2 = y) = ∅ := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heG, _⟩, rfl⟩; exact hyU ((hG_mem e).mp heG).2.1
      rw [hempty]; simp
  -- Apply König's theorem to G' with F colors
  obtain ⟨cG', hcG'L, hcG'R⟩ := bipartite_edge_coloring G' F hG'_L hG'_R
  -- Assemble the full n-coloring c : L → Fin n
  have hex_pair : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = {p.1, p.2} := by
    intro a ha hab haLU
    obtain ⟨x, hxb, y, hyU, heq⟩ := hclass a ha hab haLU
    exact ⟨(x, y), (hG_mem (x, y)).mpr ⟨hxb, hyU, heq ▸ ha⟩, heq⟩
  let c : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then ⟨0, by omega⟩
    else if h2 : A.1 ∈ LU' then ⟨1 + (cU ⟨A.1, h2⟩).val, by have := (cU ⟨A.1, h2⟩).isLt; omega⟩
    else
      have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
      have hALU : A.1 ∉ LU := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
      let p := (hex_pair A.1 A.2 hAb hALU).choose
      let hpG := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
      if h3 : ∃ c₀ : Fin k, p ∈ M c₀ then ⟨1 + h3.choose.val, by have := h3.choose.isLt; omega⟩
      else
        let hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
          obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
        ⟨1 + k + (cG' ⟨p, hpG'⟩).val, by have := (cG' ⟨p, hpG'⟩).isLt; omega⟩
  -- Clean characterization of c on each of the 4 disjoint parts of L
  have hc_case : ∀ A : L,
      ((A.1 = b ∨ A.1 ∈ I₀) ∧ (c A).val = 0) ∨
      (∃ h2 : A.1 ∈ LU', (c A).val = 1 + (cU ⟨A.1, h2⟩).val ∧ (c A).val ≤ k) ∨
      (∃ p ∈ G, A.1 = {p.1, p.2} ∧ ∃ c₀ : Fin k, p ∈ M c₀ ∧ (c A).val = 1 + c₀.val ∧ (c A).val ≤ k) ∨
      (∃ p, ∃ hpG' : p ∈ G', A.1 = {p.1, p.2} ∧ (c A).val = 1 + k + (cG' ⟨p, hpG'⟩).val) := by
    intro A
    by_cases h1 : A.1 = b ∨ A.1 ∈ I₀
    · exact Or.inl ⟨h1, by dsimp only [c]; rw [dif_pos h1]⟩
    · by_cases h2 : A.1 ∈ LU'
      · refine Or.inr (Or.inl ⟨h2, ?_, ?_⟩)
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]; dsimp only; have := (cU ⟨A.1, h2⟩).isLt; omega
      · have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
        have hALU : A.1 ∉ LU := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
        set p := (hex_pair A.1 A.2 hAb hALU).choose
        have hpG : p ∈ G := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
        have hpEq : A.1 = {p.1, p.2} := (hex_pair A.1 A.2 hAb hALU).choose_spec.2
        by_cases h3 : ∃ c₀ : Fin k, p ∈ M c₀
        · refine Or.inr (Or.inr (Or.inl ⟨p, hpG, hpEq, h3.choose, h3.choose_spec, ?_, ?_⟩))
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only; have := h3.choose.isLt; omega
        · have hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
            obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
          refine Or.inr (Or.inr (Or.inr ⟨p, hpG', hpEq, ?_⟩))
          dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
  -- Helper: LU' line and M c₀ edge cannot share both color and a point
  have hLU_M_clash : ∀ (X Y : L) (hX : X.1 ∈ LU') (p : Fin n × Fin n) (hpG : p ∈ G)
      (hYeq : Y.1 = {p.1, p.2}) (c₀ : Fin k) (hpM : p ∈ M c₀),
      cU ⟨X.1, hX⟩ = c₀ → (X.1 ∩ Y.1).Nonempty → False := by
    intro X Y hX p hpG hYeq c₀ hpM hc_eq hm
    have hpav := hMavoid c₀ p hpM
    have hXclass : X.1 ∈ classC c₀ := Finset.mem_image.mpr
      ⟨⟨X.1, hX⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨z, hz⟩ := hm
    obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hz
    rw [hYeq, Finset.mem_insert, Finset.mem_singleton] at hzY
    have hpMem := (hG_mem p).mp hpG
    rcases hzY with hz1 | hz2
    · exact hpav.1 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz1 ▸ hzX, hpMem.1⟩⟩)
    · exact hpav.2 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz2 ▸ hzX, hpMem.2.1⟩⟩)
  -- Verify properness of c
  refine ⟨c, fun A B hne hmeet hcol => ?_⟩
  have hval := congrArg Fin.val hcol
  rcases hc_case A with ⟨hA1, hAv⟩ | ⟨hA2, hAv, hAle⟩ | ⟨pA, hpAG, hAeq, cA, hpAM, hAv, hAle⟩ | ⟨pA, hpAG', hAeq, hAv⟩ <;>
    rcases hc_case B with ⟨hB1, hBv⟩ | ⟨hB2, hBv, hBle⟩ | ⟨pB, hpBG, hBeq, cB, hpBM, hBv, hBle⟩ | ⟨pB, hpBG', hBeq, hBv⟩
  · -- both in {b} ∪ I₀
    rcases hA1 with hAb | hAI <;> rcases hB1 with hBb | hBI
    · exact hne (Subtype.ext (hAb.trans hBb.symm))
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b B.1 hBI)
      rw [hAb, Finset.inter_comm, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b A.1 hAI)
      rw [hBb, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_pw A.1 hAI B.1 hBI (fun h => hne (Subtype.ext h)))
      rw [hd] at hmeet; exact Finset.not_nonempty_empty hmeet
  · omega
  · omega
  · omega
  · omega
  · exact hcU_prop ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : LU' => z.1) h))) hmeet (Fin.ext (by omega))
  · exact hLU_M_clash A B hA2 pB hpBG hBeq cB hpBM (Fin.ext (by omega)) hmeet
  · omega
  · omega
  · exact hLU_M_clash B A hB2 pA hpAG hAeq cA hpAM (Fin.ext (by omega)) (by rw [Finset.inter_comm]; exact hmeet)
  · have hc_eq : cA = cB := Fin.ext (by omega)
    have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hdisj_p := hMmatch cA pA hpAM pB (hc_eq ▸ hpBM) hpne
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp hpAG
    have hBG := (hG_mem pB).mp hpBG
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hdisj_p.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hdisj_p.2 (hzA.symm.trans hzB)
  · omega
  · omega
  · omega
  · omega
  · have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hceq : cG' ⟨pA, hpAG'⟩ = cG' ⟨pB, hpBG'⟩ := Fin.ext (by omega)
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp (Finset.mem_sdiff.mp hpAG').1
    have hBG := (hG_mem pB).mp (Finset.mem_sdiff.mp hpBG').1
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hcG'L ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hcG'R ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq

end E19LargeNAsymp

namespace E19LargeNChangLawler

lemma card_le_div_of_pairwiseDisjoint_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} {f : α → Finset β} {k : ℕ}
    (hk : 0 < k)
    (hsize : ∀ a ∈ S, k ≤ (f a).card)
    (hsub : ∀ a ∈ S, f a ⊆ T)
    (hpw : (S : Set α).PairwiseDisjoint f) :
    S.card ≤ T.card / k := by
  have hmul : S.card * k ≤ T.card := by
    calc S.card * k = ∑ _a ∈ S, k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ S, (f a).card := Finset.sum_le_sum hsize
      _ = (S.biUnion f).card := (Finset.card_biUnion hpw).symm
      _ ≤ T.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
  exact Nat.le_div_iff_mul_le hk |>.mpr hmul

lemma deg_at_u_outside_block_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {F : Finset (Finset (Fin n))} (hFL : F ⊆ L)
    {a : Finset (Fin n)} (haL : a ∈ L)
    {s : ℕ} (hs : 2 ≤ s) (hmin : ∀ e ∈ F, s ≤ (e ∩ (Finset.univ \ b)).card)
    {y : Fin n} (hy : y ∈ a ∩ (Finset.univ \ b)) :
    ((F.erase a).filter (fun e => y ∈ e)).card ≤
      ((Finset.univ \ b).card - (a ∩ (Finset.univ \ b)).card) / (s - 1) := by
  let U := Finset.univ \ b
  let Fy := (F.erase a).filter (fun e => y ∈ e)
  have hUdiff : (U \ a).card = U.card - (a ∩ U).card := by
    have : U \ a = U \ (a ∩ U) := by ext z; simp
    rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]
  rw [← hUdiff]
  refine card_le_div_of_pairwiseDisjoint_subset (f := fun e => (e ∩ U).erase y) (k := s - 1)
    (by omega) ?_ ?_ ?_
  · intro e he
    have heF : e ∈ F := (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).2
    have hye : y ∈ e := (Finset.mem_filter.mp he).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
    have hyin : y ∈ e ∩ U := Finset.mem_inter.mpr ⟨hye, hyU⟩
    rw [Finset.card_erase_of_mem hyin]
    have hmin_e : s ≤ (e ∩ U).card := hmin e heF
    omega
  · intro e he z hz
    have he1 := Finset.mem_filter.mp he
    have hea : e ≠ a := (Finset.mem_erase.mp he1.1).1
    have heL : e ∈ L := hFL (Finset.mem_erase.mp he1.1).2
    have hye : y ∈ e := he1.2
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hz_eU := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
    refine Finset.mem_sdiff.mpr ⟨hz_eU.2, fun hza => ?_⟩
    have hsub : ({z, y} : Finset (Fin n)) ⊆ a ∩ e := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hza, hz_eU.1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hye⟩
    have h2 : 2 ≤ (a ∩ e).card := (Finset.card_pair hzy).symm ▸ Finset.card_le_card hsub
    have := hlin a haL e heL hea.symm
    omega
  · intro e₁ h₁ e₂ h₂ hne
    have he1L : e₁ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp h₁).1).2
    have he2L : e₂ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).2
    have hy1 : y ∈ e₁ := (Finset.mem_filter.mp h₁).2
    have hy2 : y ∈ e₂ := (Finset.mem_filter.mp h₂).2
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
      have hzy : z ≠ y := (Finset.mem_erase.mp hz₁).1
      have hze1 : z ∈ e₁ := (Finset.mem_inter.mp (Finset.mem_erase.mp hz₁).2).1
      have hze2 : z ∈ e₂ := (Finset.mem_inter.mp (Finset.mem_erase.mp hz₂).2).1
      have hsub : ({z, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hze1, hze2⟩
        · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
      have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy).symm ▸ Finset.card_le_card hsub
      have := hlin e₁ he1L e₂ he2L hne
      omega

lemma deg_at_b_outside_block_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {F : Finset (Finset (Fin n))} (hFL : F ⊆ L)
    {a : Finset (Fin n)} (haL : a ∈ L) (hab : a ≠ b)
    {s : ℕ} (hs : 2 ≤ s) (hmin : ∀ e ∈ F, s ≤ (e ∩ (Finset.univ \ b)).card)
    {db : ℕ} (hdb : ∀ x ∈ b, (L.erase b |>.filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
      |>.filter (fun e => x ∈ e)).card ≤ db + 1)
    (haU2 : 2 ≤ (a ∩ (Finset.univ \ b)).card)
    (hFLU : F ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) :
    let U := Finset.univ \ b
    (((F.erase a).filter (fun e => (a ∩ e).Nonempty)).filter
      (fun e => ¬ (a ∩ U ∩ e).Nonempty)).card ≤
      min db ((U.card - (a ∩ U).card) / s) := by
  intro U
  let N_b := ((F.erase a).filter (fun e => (a ∩ e).Nonempty)).filter
    (fun e => ¬ (a ∩ U ∩ e).Nonempty)
  by_cases hne : N_b.Nonempty
  · have hxb_ex : ∃ x ∈ a ∩ b, ∀ e ∈ N_b, x ∈ e := by
      obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨h1, hnoU⟩ := Finset.mem_filter.mp he₀
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨hxa, hxe₀⟩ := Finset.mem_inter.mp hx
      have hxb : x ∈ b := by
        by_contra hxnb
        exact hnoU ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨hxa, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnb⟩⟩, hxe₀⟩⟩
      refine ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩, fun e he => ?_⟩
      obtain ⟨he1, henoU⟩ := Finset.mem_filter.mp he
      obtain ⟨x', hx'⟩ := (Finset.mem_filter.mp he1).2
      obtain ⟨hx'a, hx'e⟩ := Finset.mem_inter.mp hx'
      have hx'b : x' ∈ b := by
        by_contra hx'nb
        exact henoU ⟨x', Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨hx'a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'nb⟩⟩, hx'e⟩⟩
      have hxx' : x' = x := by
        by_contra hdiff
        have hsub : ({x, x'} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair (Ne.symm hdiff)).symm ▸ Finset.card_le_card hsub
        have := hlin a haL b hb hab
        omega
      exact hxx' ▸ hx'e
    obtain ⟨x, hxab, hxall⟩ := hxb_ex
    have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
    have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
    refine le_min ?_ ?_
    · let LUx := ((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)).filter (fun e => x ∈ e)
      have ha_LUx : a ∈ LUx := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2⟩, hxa⟩
      have hsub : N_b ⊆ LUx.erase a := by
        intro e he
        have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he1).1,
          Finset.mem_filter.mpr ⟨hFLU (Finset.mem_erase.mp he1).2, hxall e he⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ha_LUx] at hle
      have hdbx := hdb x hxb
      change LUx.card ≤ db + 1 at hdbx
      change N_b.card ≤ db
      omega
    · have hUdiff : (U \ a).card = U.card - (a ∩ U).card := by
        have : U \ a = U \ (a ∩ U) := by ext z; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]
      rw [← hUdiff]
      refine card_le_div_of_pairwiseDisjoint_subset (f := fun e => e ∩ U) (k := s) (by omega) ?_ ?_ ?_
      · intro e he
        exact hmin e (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
      · intro e he w hw
        obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
        exact (Finset.mem_filter.mp he).2
          ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwa, hwU⟩, hwe⟩⟩
      · intro e₁ h₁ e₂ h₂ hdiff
        have he1L : e₁ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
        have he2L : e₂ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨hxall e₁ h₁, hxall e₂ h₂⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hdiff
          omega
  · have hemp : N_b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change N_b.card ≤ min db ((U.card - (a ∩ U).card) / s)
    rw [hemp]
    simp

lemma arith_ge3_u_bound (u s : ℕ) (hs : 3 ≤ s) (hsu : s ≤ u) :
    s * ((u - s) / (s - 1)) ≤ 3 * ((u - 3) / 2) := by
  by_cases hs3 : s = 3
  · subst hs3; rfl
  · have hs4 : 4 ≤ s := by omega
    set t := (u - s) / (s - 1)
    have hmul : (s - 1) * t ≤ u - s := Nat.mul_div_le (u - s) (s - 1)
    have h3t : 3 * t ≤ (s - 1) * t := Nat.mul_le_mul_right t (by omega)
    have h4mul : 3 * (s * t) ≤ 4 * (u - 4) := by
      have hst : s * t = (s - 1) * t + t := by
        have : s = (s - 1) + 1 := by omega
        calc s * t = ((s - 1) + 1) * t := by rw [← this]
          _ = (s - 1) * t + t := by ring
      omega
    omega

lemma arith_ge3_b_bound (u s : ℕ) (hs : 3 ≤ s) (hsu : s ≤ u) :
    (u - s) / s ≤ (u - 3) / 3 := by
  set t := (u - s) / s
  have hmul : s * t ≤ u - s := Nat.mul_div_le (u - s) s
  have h3t : 3 * t ≤ u - 3 := by
    have : 3 * t ≤ s * t := Nat.mul_le_mul_right t hs
    omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Decreasing-size greedy coloring of `LU_{≥3} = {a ∈ LU : 3 ≤ |a ∩ U|}`. -/
theorem color_LU_ge3 {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (hq : 3 * (((Finset.univ \ b).card - 3) / 2) +
      min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q) :
    let U := Finset.univ \ b
    let LU3 := (L.erase b).filter (fun e => 3 ≤ (e ∩ U).card)
    ∃ c : Finset (Fin n) → Fin q,
      ∀ a ∈ LU3, ∀ e ∈ LU3, a ≠ e → (a ∩ e).Nonempty → c a ≠ c e := by
  intro U LU3
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have haux : ∀ m : ℕ, ∀ F : Finset (Finset (Fin n)), F.card ≤ m → F ⊆ LU3 →
      ∃ c : Finset (Fin n) → Fin q,
        ∀ a ∈ F, ∀ e ∈ F, a ≠ e → (a ∩ e).Nonempty → c a ≠ c e := by
    intro m
    induction m with
    | zero =>
      intro F hm _
      have hqpos : 0 < q := by omega
      refine ⟨fun _ => ⟨0, hqpos⟩, fun a ha => ?_⟩
      have := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    | succ m ih =>
      intro F hm hFsub
      by_cases hemp : F.Nonempty
      · obtain ⟨a, haF, hmin⟩ := Finset.exists_min_image F (fun e => (e ∩ U).card) hemp
        have hF'sub : F.erase a ⊆ LU3 := (Finset.erase_subset a F).trans hFsub
        have hF'card : (F.erase a).card ≤ m := by
          rw [Finset.card_erase_of_mem haF]
          have := Finset.card_pos.mpr ⟨a, haF⟩
          omega
        obtain ⟨c, hc⟩ := ih (F.erase a) hF'card hF'sub
        have haLU3 := hFsub haF
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU3).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU3).1).1
        have hs3 : 3 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU3).2
        have hsu : (a ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
        have hFL : F ⊆ L := fun e he => (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub he)).1).2
        have hFLU : F ⊆ LU := fun e he => by
          have h1 := Finset.mem_filter.mp (hFsub he)
          exact Finset.mem_filter.mpr ⟨h1.1, by omega⟩
        let nbrs := (F.erase a).filter (fun e => (a ∩ e).Nonempty)
        let N_U := nbrs.filter (fun e => (a ∩ U ∩ e).Nonempty)
        let N_b := nbrs.filter (fun e => ¬ (a ∩ U ∩ e).Nonempty)
        have hpart := Finset.card_filter_add_card_filter_not (s := nbrs) (fun e => (a ∩ U ∩ e).Nonempty)
        have hNU : N_U.card ≤ (a ∩ U).card * ((U.card - (a ∩ U).card) / ((a ∩ U).card - 1)) := by
          have hsub_bi : N_U ⊆ (a ∩ U).biUnion (fun y => (F.erase a).filter (fun e => y ∈ e)) := by
            intro e he
            obtain ⟨h1, ⟨y, hy⟩⟩ := Finset.mem_filter.mp he
            obtain ⟨hyAU, hye⟩ := Finset.mem_inter.mp hy
            exact Finset.mem_biUnion.mpr ⟨y, hyAU, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hye⟩⟩
          calc N_U.card
              ≤ ∑ y ∈ a ∩ U, ((F.erase a).filter (fun e => y ∈ e)).card :=
                (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ a ∩ U, ((U.card - (a ∩ U).card) / ((a ∩ U).card - 1)) :=
                Finset.sum_le_sum fun y hy =>
                  deg_at_u_outside_block_le L b hlin hFL haL (by omega) hmin hy
            _ = (a ∩ U).card * ((U.card - (a ∩ U).card) / ((a ∩ U).card - 1)) := by
                rw [Finset.sum_const, smul_eq_mul]
        have hNb : N_b.card ≤ min db ((U.card - (a ∩ U).card) / (a ∩ U).card) :=
          deg_at_b_outside_block_le L b hb hlin hFL haL hab (by omega) hmin hdb
            (show 2 ≤ (a ∩ U).card by omega) hFLU
        have hdeg : nbrs.card < q := by
          have h1 := arith_ge3_u_bound U.card (a ∩ U).card hs3 hsu
          have h2 := arith_ge3_b_bound U.card (a ∩ U).card hs3 hsu
          have h3 : min db ((U.card - (a ∩ U).card) / (a ∩ U).card) ≤ min db ((U.card - 3) / 3) :=
            min_le_min_left db h2
          have hq' : 3 * ((U.card - 3) / 2) + min db ((U.card - 3) / 3) + 1 ≤ q := hq
          change N_U.card + N_b.card = nbrs.card at hpart
          omega
        have hused_lt : (nbrs.image c).card < (Finset.univ : Finset (Fin q)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact Finset.card_image_le.trans_lt hdeg
        obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        refine ⟨fun e => if e = a then γ else c e, fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        by_cases he1 : e₁ = a <;> by_cases he2 : e₂ = a
        · exact (hne (he1.trans he2.symm)).elim
        · subst he1
          simp only [↓reduceIte, he2]
          intro heq
          apply hγ
          exact Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨he2, h₂⟩, hmeet⟩, heq.symm⟩
        · subst he2
          simp only [he1, ↓reduceIte]
          intro heq
          apply hγ
          exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨he1, h₁⟩, by rwa [Finset.inter_comm]⟩, heq⟩
        · simp only [he1, he2, ↓reduceIte]
          exact hc e₁ (Finset.mem_erase.mpr ⟨he1, h₁⟩) e₂ (Finset.mem_erase.mpr ⟨he2, h₂⟩) hne hmeet
      · have hqpos : 0 < q := by omega
        exact ⟨fun _ => ⟨0, hqpos⟩, fun a ha => (hemp ⟨a, ha⟩).elim⟩
  exact haux LU3.card LU3 le_rfl (Finset.Subset.refl _)

/-- Venn inequality for 3 subsets `A1, A2, A3` covering `Fin q`:
`2 * q - |(A1 \ (A2 ∪ A3))| - |(A2 \ (A1 ∪ A3))| ≤ |A1| + |A2| + 2 * |A3|`. -/
lemma venn_three_cover {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q ≤ A1.card + A2.card + 2 * A3.card +
      (A1 \ (A2 ∪ A3)).card + (A2 \ (A1 ∪ A3)).card := by
  have hsum : ∑ c : Fin q, 2 ≤
      ∑ c : Fin q, ((if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) +
        2 * (if c ∈ A3 then 1 else 0) +
        (if c ∈ A1 \ (A2 ∪ A3) then 1 else 0) +
        (if c ∈ A2 \ (A1 ∪ A3) then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, Finset.mem_union, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  have h4 : (Finset.univ.filter (· ∈ A1 \ (A2 ∪ A3))).card = (A1 \ (A2 ∪ A3)).card := by congr 1; ext x; simp
  have h5 : (Finset.univ.filter (· ∈ A2 \ (A1 ∪ A3))).card = (A2 \ (A1 ∪ A3)).card := by congr 1; ext x; simp
  rw [h1, h2, h3, h4, h5] at hsum
  omega

/-- Venn inequality for Case 2: if `A1 ∪ A2 ∪ A3 = univ`, then
`2 * q - |A1| - |A2| - |A3| ≤ |(univ \ A1) ∪ (univ \ A2)|`. -/
lemma venn_missing_union {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q ≤ ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card + A1.card + A2.card + A3.card := by
  have hsum : ∑ c : Fin q, 2 ≤
      ∑ c : Fin q, ((if c ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2) then 1 else 0) +
        (if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) + (if c ∈ A3 then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, Finset.mem_union, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
  have h0 : (Finset.univ.filter (· ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2))).card =
      ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card := by congr 1; ext x; simp
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  rw [h0, h1, h2, h3] at hsum
  omega

set_option maxHeartbeats 800000 in
/-- Unified Chang-Lawler + 1-step recoloring theorem for `LU = {a ∈ L \ {b} : 2 ≤ |a ∩ U|}`. -/
theorem color_LU_chang_lawler {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (_hu2 : 2 ≤ (Finset.univ \ b).card)
    (hq_big : 3 * (((Finset.univ \ b).card - 3) / 2) +
      min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q)
    (hq_two : 3 * (Finset.univ \ b).card - 5 +
      3 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  let LU3 := (L.erase b).filter (fun e => 3 ≤ (e ∩ U).card)
  let LU2 := (L.erase b).filter (fun e => (e ∩ U).card = 2)
  have hLU_eq : LU = LU3 ∪ LU2 := by
    ext e
    simp only [LU, LU3, LU2, Finset.mem_union, Finset.mem_filter]
    by_cases h : e ∈ L.erase b
    · simp only [h, true_and]; omega
    · simp only [h, false_and, or_self]
  have hdisj32 : Disjoint LU3 LU2 := Finset.disjoint_left.mpr fun e h3 h2 => by
    have := (Finset.mem_filter.mp h3).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Helper: number of blocks in S ⊆ LU containing a vertex z ∈ U
  have hdeg_z : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU → ∀ z ∈ U,
      (S.filter (fun e => z ∈ e)).card ≤ U.card - 1 := by
    intro S hS z hz
    have hcard_er : (U.erase z).card = U.card - 1 := Finset.card_erase_of_mem hz
    rw [← hcard_er]
    have h1 := card_le_div_of_pairwiseDisjoint_subset (S := S.filter (fun e => z ∈ e))
      (T := U.erase z) (f := fun e => (e ∩ U).erase z) (k := 1) (by omega)
      (fun e he => by
        have heLU := hS (Finset.mem_filter.mp he).1
        have hze := (Finset.mem_filter.mp he).2
        have h2 := (Finset.mem_filter.mp heLU).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze, hz⟩)]; omega)
      (fun e he w hw => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
        (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
      (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw₁).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
        have hsub : ({w, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwz).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega)
    simpa using h1
  -- Helper: number of blocks in S ⊆ LU \ {a} containing x ∈ a ∩ b (where a ∈ LU)
  have hdeg_x_erase : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU →
      ∀ a ∈ LU, ∀ x ∈ a ∩ b, a ∉ S →
      (S.filter (fun e => x ∈ e)).card ≤ min db ((U.card - 2) / 2) := by
    intro S hS a haLU x hxab ha_nS
    have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
    have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    refine le_min ?_ ?_
    · have hsub : S.filter (fun e => x ∈ e) ⊆ (LU.filter (fun e => x ∈ e)).erase a := by
        intro e he
        exact Finset.mem_erase.mpr ⟨fun h => ha_nS (h ▸ (Finset.mem_filter.mp he).1),
          Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haLU, hxa⟩)] at hle
      have hdbx : (LU.filter (fun e => x ∈ e)).card ≤ db + 1 := hdb x hxb
      omega
    · have hUdiff : (U \ a).card ≤ U.card - 2 := by
        have : U \ a = U \ (a ∩ U) := by ext w; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]
        omega
      have h1 := card_le_div_of_pairwiseDisjoint_subset (S := S.filter (fun e => x ∈ e))
        (T := U \ a) (f := fun e => e ∩ U) (k := 2) (by omega)
        (fun e he => (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).2)
        (fun e he w hw => by
          obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw
          refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
          have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).1).2
          have hea : e ≠ a := fun h => ha_nS (h ▸ (Finset.mem_filter.mp he).1)
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hxa⟩
          have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e heL a haL hea; omega)
        (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hne; omega)
      exact h1.trans (Nat.div_le_div_right hUdiff)
  -- Helper: weighted degree at y ∈ a ∩ U (where |a ∩ U| = 2) inside S = LU3 ∪ F
  have hdeg_y_weighted : ∀ (F : Finset (Finset (Fin n))), F ⊆ LU2 →
      ∀ a ∈ LU2, a ∉ F → ∀ y ∈ a ∩ U,
      ((LU3 ∪ F).filter (fun e => y ∈ e)).card + (LU3.filter (fun e => y ∈ e)).card ≤ U.card - 2 := by
    intro F hF a haLU2 ha_nF y hy
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
    have haU : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
    have hya : y ∈ a := (Finset.mem_inter.mp hy).1
    let S := (LU3 ∪ F).filter (fun e => y ∈ e)
    let S3 := LU3.filter (fun e => y ∈ e)
    let S2 := F.filter (fun e => y ∈ e)
    have hSunion : S = S3 ∪ S2 := by ext e; simp [S, S3, S2, Finset.mem_union, Finset.mem_filter]; tauto
    have hSdisj : Disjoint S3 S2 := Finset.disjoint_left.mpr fun e h1 h2 =>
      Finset.disjoint_left.mp hdisj32 (Finset.mem_filter.mp h1).1 (hF (Finset.mem_filter.mp h2).1)
    have hScard : S.card = S3.card + S2.card := by rw [hSunion, Finset.card_union_of_disjoint hSdisj]
    have hUdiff : (U \ a).card = U.card - 2 := by
      have : U \ a = U \ (a ∩ U) := by ext w; simp
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU]
    have hSL : S ⊆ L := fun e he => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hF h)).1).2
    have ha_nS : a ∉ S := fun haS => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp haS).1 with h | h
      · exact Finset.disjoint_left.mp hdisj32 h haLU2
      · exact ha_nF h
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ (hSL h₁) e₂ (hSL h₂) hne; omega
    have hsubU : S.biUnion (fun e => (e ∩ U).erase y) ⊆ U \ a := by
      intro w hw
      obtain ⟨e, heS, hw'⟩ := Finset.mem_biUnion.mp hw
      have hwy : w ≠ y := (Finset.mem_erase.mp hw').1
      obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hw').2
      refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
      have hea : e ≠ a := fun h => ha_nS (h ▸ heS)
      have hsub : ({w, y} : Finset (Fin n)) ⊆ e ∩ a := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heS).2, hya⟩
      have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin e (hSL heS) a haL hea; omega
    have hsum_le : 2 * S3.card + S2.card ≤ (U \ a).card := by
      calc 2 * S3.card + S2.card
          = ∑ _e ∈ S3, 2 + ∑ _e ∈ S2, 1 := by simp [mul_comm]
        _ ≤ ∑ e ∈ S3, ((e ∩ U).erase y).card + ∑ e ∈ S2, ((e ∩ U).erase y).card := by
            apply Nat.add_le_add
            · refine Finset.sum_le_sum fun e he => ?_
              have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
            · refine Finset.sum_le_sum fun e he => ?_
              have h2 := (Finset.mem_filter.mp (hF (Finset.mem_filter.mp he).1)).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
        _ = ∑ e ∈ S, ((e ∩ U).erase y).card := by rw [hSunion, Finset.sum_union hSdisj]
        _ = (S.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
        _ ≤ (U \ a).card := Finset.card_le_card hsubU
    change S.card + S3.card ≤ U.card - 2
    omega
  -- Inductive coloring of LU3 ∪ F for all F ⊆ LU2
  have hex_F : ∀ F : Finset (Finset (Fin n)), F ⊆ LU2 →
      ∃ c : Finset (Fin n) → Fin q,
        ∀ e₁ ∈ LU3 ∪ F, ∀ e₂ ∈ LU3 ∪ F, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨c, hc⟩ := color_LU_ge3 L b hb hlin hdb hq_big
      refine ⟨c, fun e₁ h₁ e₂ h₂ => ?_⟩
      rw [Finset.union_empty] at h₁ h₂
      exact hc e₁ h₁ e₂ h₂
    | @insert a F ha_nF ih =>
      intro hsub
      have haLU2 : a ∈ LU2 := hsub (Finset.mem_insert_self a F)
      have hFsub : F ⊆ LU2 := (Finset.subset_insert a F).trans hsub
      obtain ⟨c, hc⟩ := ih hFsub
      let S := LU3 ∪ F
      have hS_LU : S ⊆ LU := fun e he => by
        rw [hLU_eq]; rcases Finset.mem_union.mp he with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hFsub h)
      have haLU : a ∈ LU := hLU_eq ▸ Finset.mem_union_right _ haLU2
      have ha_nS : a ∉ S := fun haS => by
        rcases Finset.mem_union.mp haS with h | h
        · exact Finset.disjoint_left.mp hdisj32 h haLU2
        · exact ha_nF h
      have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
      have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).1
      have haU_card : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
      -- Try direct coloring of a
      by_cases hfree : ∃ γ : Fin q, ∀ e ∈ S, (a ∩ e).Nonempty → c e ≠ γ
      · obtain ⟨γ, hγ⟩ := hfree
        refine ⟨fun e => if e = a then γ else c e, fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₁ ⊢; tauto
        have h2' : e₂ = a ∨ e₂ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₂ ⊢; tauto
        rcases h1' with rfl | h1S <;> rcases h2' with rfl | h2S
        · exact (hne rfl).elim
        · simp only [↓reduceIte, show e₂ ≠ e₁ from hne.symm]
          exact fun h => hγ e₂ h2S hmeet h.symm
        · simp only [show e₁ ≠ e₂ from hne, ↓reduceIte]
          exact fun h => hγ e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1 : e₁ ≠ a := fun h => ha_nS (h ▸ h1S)
          have hne2 : e₂ ≠ a := fun h => ha_nS (h ▸ h2S)
          simp only [hne1, hne2, ↓reduceIte]
          exact hc e₁ h1S e₂ h2S hne hmeet
      -- Try 1-step recoloring of some f ∈ F with (a ∩ f).Nonempty
      by_cases hrec : ∃ f ∈ F, ∃ δ : Fin q,
          (∀ e ∈ S.erase f, (f ∩ e).Nonempty → c e ≠ δ) ∧
          (∀ e ∈ S.erase f, (a ∩ e).Nonempty → c e ≠ c f) ∧
          (δ ≠ c f)
      · obtain ⟨f, hfF, δ, hδ_free, hcf_free, hδne⟩ := hrec
        have hfS : f ∈ S := Finset.mem_union_right _ hfF
        have hfa : f ≠ a := fun h => ha_nF (h ▸ hfF)
        let c' : Finset (Fin n) → Fin q := fun e =>
          if e = a then c f else if e = f then δ else c e
        refine ⟨c', fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ = f ∨ e₁ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₁ ⊢
          by_cases h : e₁ = f <;> tauto
        have h2' : e₂ = a ∨ e₂ = f ∨ e₂ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₂ ⊢
          by_cases h : e₂ = f <;> tauto
        rcases h1' with h1a | h1f | h1S <;> rcases h2' with h2a | h2f | h2S
        · exact (hne (h1a.trans h2a.symm)).elim
        · rw [h1a, h2f]; simp [c', hfa, hδne.symm]
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1a] at hmeet ⊢
          simp only [c', ↓reduceIte, hne2a, hne2f]
          exact fun h => hcf_free e₂ h2S hmeet h.symm
        · rw [h1f, h2a]; simp [c', hfa, hδne]
        · exact (hne (h1f.trans h2f.symm)).elim
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1f] at hmeet ⊢
          simp only [c', hfa, ↓reduceIte, hne2a, hne2f]
          exact fun h => hδ_free e₂ h2S hmeet h.symm
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2a] at hmeet ⊢
          simp only [c', hne1a, hne1f, ↓reduceIte]
          exact fun h => hcf_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2f] at hmeet ⊢
          simp only [c', hne1a, hne1f, hfa, ↓reduceIte]
          exact fun h => hδ_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          simp only [c', hne1a, hne1f, hne2a, hne2f, ↓reduceIte]
          exact hc e₁ (Finset.mem_erase.mp h1S).2 e₂ (Finset.mem_erase.mp h2S).2 hne hmeet
      -- Contradiction from ¬hfree and ¬hrec!
      exfalso
      obtain ⟨y1, y2, hy12, haU_eq⟩ := Finset.card_eq_two.mp haU_card
      have hy1_aU : y1 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_self y1 {y2}
      have hy2_aU : y2 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2)
      have hy1a : y1 ∈ a := (Finset.mem_inter.mp hy1_aU).1
      have hy2a : y2 ∈ a := (Finset.mem_inter.mp hy2_aU).1
      have hy1U : y1 ∈ U := (Finset.mem_inter.mp hy1_aU).2
      have hy2U : y2 ∈ U := (Finset.mem_inter.mp hy2_aU).2
      -- Define used color sets at y1, y2, and a ∩ b
      let Used (v : Fin n) : Finset (Fin q) := (S.filter (fun e => v ∈ e)).image c
      let A1 : Finset (Fin q) := Used y1
      let A2 : Finset (Fin q) := Used y2
      let A3 : Finset (Fin q) := (S.filter (fun e => (a ∩ b ∩ e).Nonempty)).image c
      have hcov : A1 ∪ A2 ∪ A3 = Finset.univ := by
        ext γ
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_contra hnot
        apply hfree
        refine ⟨γ, fun e heS hmeet hce => hnot ?_⟩
        obtain ⟨v, hv⟩ := hmeet
        obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
        by_cases hvb : v ∈ b
        · right
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩
        · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
          rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
          rcases hvU with rfl | rfl
          · left; left; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
          · left; right; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
      -- Cardinality bounds on A1, A2, A3
      let g1 := (LU3.filter (fun e => y1 ∈ e)).card
      let g2 := (LU3.filter (fun e => y2 ∈ e)).card
      have hA1_le : A1.card + g1 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g1).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y1 hy1_aU)
      have hA2_le : A2.card + g2 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g2).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y2 hy2_aU)
      have hA3_le : A3.card ≤ min db ((U.card - 2) / 2) := by
        by_cases hab_ne : (a ∩ b).Nonempty
        · obtain ⟨x, hxab⟩ := hab_ne
          have hsub3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) ⊆ S.filter (fun e => x ∈ e) := by
            intro e he
            obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
            obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
            have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
            exact Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩
          exact Finset.card_image_le.trans
            ((Finset.card_le_card hsub3).trans (hdeg_x_erase S hS_LU a haLU x hxab ha_nS))
        · have hemp3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ ⟨x, hx⟩; exact hab_ne ⟨x, (Finset.mem_inter.mp hx).1⟩
          change (Finset.image c (S.filter (fun e => (a ∩ b ∩ e).Nonempty))).card ≤ _
          rw [hemp3]; simp
      -- Define C11 = A1 \ (A2 ∪ A3) and C12 = A2 \ (A1 ∪ A3), and sets S1, S2 ⊆ U \ a
      let C11 := A1 \ (A2 ∪ A3)
      let C12 := A2 \ (A1 ∪ A3)
      let S1 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y1 ∈ f ∧ z ∈ f ∧ c f ∈ C11)
      let S2 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y2 ∈ f ∧ z ∈ f ∧ c f ∈ C12)
      -- Helper: bound |C11| ≤ |S1| + g1 and |C12| ≤ |S2| + g2
      have hC11_le : C11.card ≤ S1.card + g1 := by
        have hC11_sub : C11 ⊆ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y1 ∈ e)).image c := by
          intro γ hγ
          have hγA1 : γ ∈ A1 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA1
          obtain ⟨heS, hy1e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy1e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy1_eU : y1 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy1e, hy1U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1_eU]; omega : 0 < ((e ∩ U).erase y1).card)
            have hzy1 : z ≠ y1 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy1e, hy1a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS1 : z ∈ S1 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy1e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS1, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy1e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S1, (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy1 : z ≠ y1 := fun h => hzna (h ▸ hy1a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C11.card
            ≤ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y1 ∈ e)).image c).card :=
              (Finset.card_le_card hC11_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S1, ((F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c).card) + g1 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S1, 1) + g1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S1.card + g1 := by simp
      have hC12_le : C12.card ≤ S2.card + g2 := by
        have hC12_sub : C12 ⊆ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y2 ∈ e)).image c := by
          intro γ hγ
          have hγA2 : γ ∈ A2 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA2
          obtain ⟨heS, hy2e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy2e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy2_eU : y2 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy2e, hy2U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy2_eU]; omega : 0 < ((e ∩ U).erase y2).card)
            have hzy2 : z ≠ y2 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy2e, hy2a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS2 : z ∈ S2 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy2e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS2, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy2e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S2, (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy2 : z ≠ y2 := fun h => hzna (h ▸ hy2a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C12.card
            ≤ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y2 ∈ e)).image c).card :=
              (Finset.card_le_card hC12_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S2, ((F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c).card) + g2 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S2, 1) + g2 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S2.card + g2 := by simp
      -- Split into Case 1 (Disjoint S1 S2) vs Case 2 (∃ z ∈ S1 ∩ S2)
      by_cases hdisjS : Disjoint S1 S2
      · have hUdiff : (U \ a).card = U.card - 2 := by
          have : U \ a = U \ (a ∩ U) := by ext w; simp
          rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU_card]
        have hS12 : S1.card + S2.card ≤ U.card - 2 := by
          rw [← Finset.card_union_of_disjoint hdisjS, ← hUdiff]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hv : 2 * q ≤ A1.card + A2.card + 2 * A3.card + C11.card + C12.card :=
          venn_three_cover A1 A2 A3 hcov
        have hq2 : 3 * U.card - 5 + 3 * min db ((U.card - 2) / 2) < 2 * q := hq_two
        omega
      · rw [Finset.not_disjoint_iff] at hdisjS
        obtain ⟨z, hz1, hz2⟩ := hdisjS
        have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).1
        have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2
        obtain ⟨f1, hf1F, hy1f1, hzf1, hcf1⟩ := (Finset.mem_filter.mp hz1).2
        obtain ⟨f2, hf2F, hy2f2, hzf2, hcf2⟩ := (Finset.mem_filter.mp hz2).2
        have hf1LU : f1 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf1F)
        have hf2LU : f2 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf2F)
        have hf1L : f1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).2
        have hf2L : f2 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).2
        have hf1b : f1 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).1
        have hf2b : f2 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).1
        have hzy1 : z ≠ y1 := fun h => hzna (h ▸ hy1a)
        have hzy2 : z ≠ y2 := fun h => hzna (h ▸ hy2a)
        have hf1U_eq : f1 ∩ U = {y1, z} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy1f1, hy1U⟩
            · exact Finset.mem_inter.mpr ⟨hzf1, hzU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf1F)).2, Finset.card_pair hzy1.symm]
        have hf2U_eq : f2 ∩ U = {y2, z} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy2f2, hy2U⟩
            · exact Finset.mem_inter.mpr ⟨hzf2, hzU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf2F)).2, Finset.card_pair hzy2.symm]
        -- Helper: for any e ∈ S.erase f1 meeting a, c e ≠ c f1
        have hcf1_free : ∀ e ∈ S.erase f1, (a ∩ e).Nonempty → c e ≠ c f1 := by
          intro e he hmeet hce
          obtain ⟨hef1, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact hc e heS f1 (Finset.mem_union_right _ hf1F) hef1
                ⟨y1, Finset.mem_inter.mpr ⟨hvy1 ▸ hve, hy1f1⟩⟩ hce
            · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy2 ▸ hve⟩, hce⟩))
        have hcf2_free : ∀ e ∈ S.erase f2, (a ∩ e).Nonempty → c e ≠ c f2 := by
          intro e he hmeet hce
          obtain ⟨hef2, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy1 ▸ hve⟩, hce⟩))
            · exact hc e heS f2 (Finset.mem_union_right _ hf2F) hef2
                ⟨y2, Finset.mem_inter.mpr ⟨hvy2 ▸ hve, hy2f2⟩⟩ hce
        -- Because ¬hrec, M1 = univ \ A1 ⊆ Used z ∪ B1 and M2 = univ \ A2 ⊆ Used z ∪ B2
        let B1 : Finset (Fin q) := ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty)).image c
        let B2 : Finset (Fin q) := ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty)).image c
        have hM1_sub : Finset.univ \ A1 ⊆ Used z ∪ B1 := by
          intro δ hδ
          have hδ_nA1 : δ ∉ A1 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f1 := fun h => hδ_nA1 (h ▸ (Finset.mem_sdiff.mp hcf1).1)
          by_contra hnot
          apply hrec
          refine ⟨f1, hf1F, δ, ?_, hcf1_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨hef1, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hvf1, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf1, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f1 ∩ U := Finset.mem_inter.mpr ⟨hvf1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf1U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA1 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
        have hM2_sub : Finset.univ \ A2 ⊆ Used z ∪ B2 := by
          intro δ hδ
          have hδ_nA2 : δ ∉ A2 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f2 := fun h => hδ_nA2 (h ▸ (Finset.mem_sdiff.mp hcf2).1)
          by_contra hnot
          apply hrec
          refine ⟨f2, hf2F, δ, ?_, hcf2_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨hef2, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hvf2, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf2, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f2 ∩ U := Finset.mem_inter.mpr ⟨hvf2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf2U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA2 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
        have hUz_le : (Used z).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU z hzU)
        have hB1_le : B1.card ≤ min db ((U.card - 2) / 2) := by
          by_cases hne1 : (f1 ∩ b).Nonempty
          · obtain ⟨x', hx'⟩ := hne1
            have hsub1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f1).filter (fun e => x' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x'', hx''⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx''b, hx''e⟩ := Finset.mem_inter.mp hx''
              have hxx : x'' = x' := Finset.card_le_one.mp (hlin f1 hf1L b hb hf1b) x'' hx''b x' hx'
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx''e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub1).trans
              (hdeg_x_erase (S.erase f1) ((Finset.erase_subset _ _).trans hS_LU) f1 hf1LU x' hx'
                (Finset.notMem_erase f1 S)))
          · have hemp1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x', hx'⟩; exact hne1 ⟨x', (Finset.mem_inter.mp hx').1⟩
            change (Finset.image c ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp1]; simp
        have hB2_le : B2.card ≤ min db ((U.card - 2) / 2) := by
          by_cases hne2 : (f2 ∩ b).Nonempty
          · obtain ⟨x'', hx''⟩ := hne2
            have hsub2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f2).filter (fun e => x'' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x0, hx0⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx0b, hx0e⟩ := Finset.mem_inter.mp hx0
              have hxx : x0 = x'' := Finset.card_le_one.mp (hlin f2 hf2L b hb hf2b) x0 hx0b x'' hx''
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx0e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub2).trans
              (hdeg_x_erase (S.erase f2) ((Finset.erase_subset _ _).trans hS_LU) f2 hf2LU x'' hx''
                (Finset.notMem_erase f2 S)))
          · have hemp2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x'', hx''⟩; exact hne2 ⟨x'', (Finset.mem_inter.mp hx'').1⟩
            change (Finset.image c ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp2]; simp
        have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ B1 ∪ B2 := by
          intro δ hδ
          rcases Finset.mem_union.mp hδ with h | h
          · rcases Finset.mem_union.mp (hM1_sub h) with hz' | hb'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb')
          · rcases Finset.mem_union.mp (hM2_sub h) with hz' | hb'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
            · exact Finset.mem_union_right _ hb'
        have hunion_le : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
            (Used z).card + B1.card + B2.card :=
          (Finset.card_le_card hunion_sub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hv := venn_missing_union A1 A2 A3 hcov
        have hq2 : 3 * U.card - 5 + 3 * min db ((U.card - 2) / 2) < 2 * q := hq_two
        omega
  obtain ⟨c, hc⟩ := hex_F LU2 (Finset.Subset.refl _)
  refine ⟨fun A => c A.1, fun A B hne hmeet => ?_⟩
  exact hc A.1 (hLU_eq ▸ A.2) B.1 (hLU_eq ▸ B.2) (fun h => hne (Subtype.ext h)) hmeet

/-- Unconditional linear chromatic bound on `LU` (`db = (u - 2) / 2`):
for `u ≥ 4`, `LU` is `q`-colorable with `q = (3 * u - 5 + 3 * ((u - 2) / 2)) / 2 + 1`. -/
theorem color_LU_linear {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu4 : 4 ≤ (Finset.univ \ b).card) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let q := (3 * U.card - 5 + 3 * ((U.card - 2) / 2)) / 2 + 1
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU q
  have hdb : ∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ (U.card - 2) / 2 + 1 := by
    intro x hxb
    have hcard_le : (LU.filter (fun e => x ∈ e)).card ≤ U.card / 2 := by
      refine card_le_div_of_pairwiseDisjoint_subset (f := fun e => e ∩ U) (k := 2) (by omega)
        (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
        (fun _ _ => Finset.inter_subset_right) ?_
      intro e₁ h₁ e₂ h₂ hne
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwx : w ≠ x := fun h =>
          Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
        have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega
    omega
  exact color_LU_chang_lawler L b hb hlin hdb (by omega)
    (by
      have hmin1 : min ((U.card - 2) / 2) ((U.card - 3) / 3) ≤ (U.card - 3) / 3 := min_le_right _ _
      dsimp only [q, U] at hmin1 ⊢; omega)
    (by
      have hmin2 : min ((U.card - 2) / 2) ((U.card - 2) / 2) = (U.card - 2) / 2 := min_self _
      dsimp only [q, U] at hmin2 ⊢; rw [hmin2]; omega)

/-- Immediate linear large-block closure via `E19LargeNAsymp.color_of_small_outside`:
closes every space with `4 ≤ u` and `(3 * u - 5 + 3 * ((u - 2) / 2)) / 2 + 2 ≤ |b|`
(asymptotically `|b| ≥ (9/13) n`). -/
theorem color_of_linear_outside {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
    (hbig : (3 * (Finset.univ \ b).card - 5 + 3 * (((Finset.univ \ b).card - 2) / 2)) / 2 + 2 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨cU, hcU⟩ := color_LU_linear L b hb hlin hu4
  refine E19LargeNAsymp.color_of_small_outside L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
    (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim) ?_ hbig
  refine ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hne hmeet => ?_⟩
  exact hcU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
    (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet

end E19LargeNChangLawler

namespace E19LargeNDeWerra

/- ## Section 1: De Werra's equitable bipartite edge-coloring theorem -/

lemma exists_exit_step {γ : Type*} (S : Finset γ) (k : ℕ) (p : ℕ → γ)
    (h0 : p 0 ∈ S) (hk : p k ∉ S) :
    ∃ i < k, p i ∈ S ∧ p (i + 1) ∉ S := by
  induction k with
  | zero => exact (hk h0).elim
  | succ m ih =>
    by_cases hm : p m ∈ S
    · exact ⟨m, Nat.lt_succ_self m, hm, hk⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih hm
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

lemma card_endpoints_le_edge_add_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset (α × β)) (v₀ : α ⊕ β)
    (hv₀ : v₀ ∈ H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2))
    (hconn : ∀ v ∈ H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2),
      Relation.ReflTransGen
        (fun u w : α ⊕ β =>
          (∃ a b, u = Sum.inl a ∧ w = Sum.inr b ∧ (a, b) ∈ H) ∨
          (∃ a b, u = Sum.inr b ∧ w = Sum.inl a ∧ (a, b) ∈ H)) v₀ v) :
    (H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2)).card ≤ H.card + 1 := by
  let V : Finset (α ⊕ β) := H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2)
  let adj : α ⊕ β → α ⊕ β → Prop := fun u w =>
    (∃ a b, u = Sum.inl a ∧ w = Sum.inr b ∧ (a, b) ∈ H) ∨
    (∃ a b, u = Sum.inr b ∧ w = Sum.inl a ∧ (a, b) ∈ H)
  have hstep : ∀ m : ℕ, ∀ S ⊆ V, v₀ ∈ S → (V \ S).card ≤ m →
      (∃ F ⊆ H, S.card ≤ F.card + 1 ∧ ∀ e ∈ F, Sum.inl e.1 ∈ S ∧ Sum.inr e.2 ∈ S) →
      V.card ≤ H.card + 1 := by
    intro m
    induction m with
    | zero =>
      intro S hSV _ hdiff ⟨F, hFH, hSF, _⟩
      have hemp : V \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hdiff)
      have hVS : V ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard : V.card ≤ S.card := Finset.card_le_card hVS
      have hFHc : F.card ≤ H.card := Finset.card_le_card hFH
      omega
    | succ m ih =>
      intro S hSV hv₀S hdiff ⟨F, hFH, hSF, hFend⟩
      by_cases hne : (V \ S).Nonempty
      · obtain ⟨v, hv⟩ := hne
        have hvV : v ∈ V := (Finset.mem_sdiff.mp hv).1
        have hv_nS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        obtain ⟨k, p, hp0, hpk, hp⟩ := E19LargeNAsymp.exists_walk_of_reflTransGen (hconn v hvV)
        obtain ⟨i, hi, hpiS, hpi1_nS⟩ := exists_exit_step S k p (hp0.symm ▸ hv₀S) (hpk.symm ▸ hv_nS)
        have hadj := hp i hi
        have hex_ew : ∃ e ∈ H, ∃ w ∈ V, w ∉ S ∧
            (Sum.inl e.1 = p i ∧ Sum.inr e.2 = w ∨ Sum.inr e.2 = p i ∧ Sum.inl e.1 = w) := by
          rcases hadj with ⟨a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab⟩
          · refine ⟨(a, b), hab, Sum.inr b,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩),
              h2 ▸ hpi1_nS, Or.inl ⟨h1.symm, rfl⟩⟩
          · refine ⟨(a, b), hab, Sum.inl a,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩),
              h2 ▸ hpi1_nS, Or.inr ⟨h1.symm, rfl⟩⟩
        obtain ⟨e, heH, w, hwV, hw_nS, hcases⟩ := hex_ew
        have he_nF : e ∉ F := by
          intro heF
          have hend := hFend e heF
          rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hw_nS (h2 ▸ hend.2)
          · exact hw_nS (h2 ▸ hend.1)
        have hS'sub : insert w S ⊆ V := Finset.insert_subset hwV hSV
        have hF'sub : insert e F ⊆ H := Finset.insert_subset heH hFH
        have hdiff' : (V \ insert w S).card ≤ m := by
          have heq : V \ insert w S = (V \ S).erase w := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hwV, hw_nS⟩)]
          have hpos := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwV, hw_nS⟩⟩
          omega
        refine ih (insert w S) hS'sub (Finset.mem_insert_of_mem hv₀S) hdiff' ⟨insert e F, hF'sub, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hw_nS, Finset.card_insert_of_notMem he_nF]
          omega
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'F
          · rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨Finset.mem_insert_of_mem (h1.symm ▸ hpiS), h2.symm ▸ Finset.mem_insert_self w S⟩
            · exact ⟨h2.symm ▸ Finset.mem_insert_self w S, Finset.mem_insert_of_mem (h1.symm ▸ hpiS)⟩
          · exact ⟨Finset.mem_insert_of_mem (hFend e' he'F).1,
              Finset.mem_insert_of_mem (hFend e' he'F).2⟩
      · have hemp : V \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hVS : V ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard : V.card ≤ S.card := Finset.card_le_card hVS
        have hFHc : F.card ≤ H.card := Finset.card_le_card hFH
        omega
  exact hstep (V \ {v₀}).card {v₀} (Finset.singleton_subset_iff.mpr hv₀)
    (Finset.mem_singleton_self v₀) le_rfl
    ⟨∅, Finset.empty_subset _, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩

set_option maxHeartbeats 800000 in
/-- De Werra's theorem: any bipartite edge set `E ⊆ α × β` of maximum degree `≤ D` admits a
proper `D`-edge-coloring whose color classes differ in size by at most 1. -/
theorem equitable_bipartite_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β]
    (E : Finset (α × β)) (D : ℕ)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D) :
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) ∧
      (∀ γ₁ γ₂ : Fin D,
        (Finset.univ.filter (fun e : E => c e = γ₁)).card ≤
          (Finset.univ.filter (fun e : E => c e = γ₂)).card + 1) := by
  let cls : (E → Fin D) → Fin D → Finset E := fun c γ => Finset.univ.filter (fun e : E => c e = γ)
  let pot : (E → Fin D) → ℕ := fun c => ∑ γ : Fin D, (cls c γ).card * (cls c γ).card
  have hmain : ∀ M : ℕ, ∀ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) →
      pot c = M →
      ∃ c' : E → Fin D,
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c' e₁ ≠ c' e₂) ∧
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c' e₁ ≠ c' e₂) ∧
        (∀ γ₁ γ₂ : Fin D, (cls c' γ₁).card ≤ (cls c' γ₂).card + 1) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro c hcL hcR hpot
      by_cases heq : ∀ γ₁ γ₂ : Fin D, (cls c γ₁).card ≤ (cls c γ₂).card + 1
      · exact ⟨c, hcL, hcR, heq⟩
      · push Not at heq
        obtain ⟨γ₁, γ₂, hgap⟩ := heq
        have hγne : γ₁ ≠ γ₂ := by intro h; subst h; omega
        let C₁ : Finset (α × β) := (cls c γ₁).image Subtype.val
        let C₂ : Finset (α × β) := (cls c γ₂).image Subtype.val
        let H : Finset (α × β) := C₁ ∪ C₂
        have hC1_card : C₁.card = (cls c γ₁).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hC2_card : C₂.card = (cls c γ₂).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hC12_disj : Disjoint C₁ C₂ := by
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp h2
          have : e₁ = e₂ := Subtype.ext heq.symm
          subst this
          exact hγne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
        have hHE : H ⊆ E := by
          intro p hp
          rcases Finset.mem_union.mp hp with h | h
          · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h; exact e.2
          · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h; exact e.2
        have hmemC1 : ∀ e : E, e.1 ∈ C₁ ↔ c e = γ₁ := by
          intro e; simp only [C₁, cls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e', he', heq⟩; have := Subtype.ext heq; subst this; exact he'
          · intro h; exact ⟨e, h, rfl⟩
        have hmemC2 : ∀ e : E, e.1 ∈ C₂ ↔ c e = γ₂ := by
          intro e; simp only [C₂, cls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e', he', heq⟩; have := Subtype.ext heq; subst this; exact he'
          · intro h; exact ⟨e, h, rfl⟩
        -- Symmetric adjacency relation on α ⊕ β induced by H
        let adj : α ⊕ β → α ⊕ β → Prop := fun u w =>
          (∃ a b, u = Sum.inl a ∧ w = Sum.inr b ∧ (a, b) ∈ H) ∨
          (∃ a b, u = Sum.inr b ∧ w = Sum.inl a ∧ (a, b) ∈ H)
        have hadj_symm : ∀ u w, adj u w → adj w u := by
          intro u w h
          rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
          · exact Or.inr ⟨a, b, rfl, rfl, hab⟩
          · exact Or.inl ⟨a, b, rfl, rfl, hab⟩
        let R : α ⊕ β → α ⊕ β → Prop := Relation.ReflTransGen adj
        have hR_symm : ∀ u w, R u w → R w u := by
          intro u w h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih' =>
            exact Relation.ReflTransGen.head (hadj_symm _ _ hstep) ih'
        let comp : α × β → Finset (α × β) := fun e =>
          H.filter (fun e' => R (Sum.inl e.1) (Sum.inl e'.1))
        -- Find a component K with (K ∩ C₂).card < (K ∩ C₁).card
        have hex_comp : ∀ m : ℕ, ∀ S ⊆ H, S.card ≤ m →
            (∀ e ∈ S, ∀ e' ∈ H, R (Sum.inl e.1) (Sum.inl e'.1) → e' ∈ S) →
            (S ∩ C₂).card < (S ∩ C₁).card →
            ∃ e₀ ∈ H, (comp e₀ ∩ C₂).card < (comp e₀ ∩ C₁).card := by
          intro m
          induction m with
          | zero =>
            intro S _ hSc _ hlt
            have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
            rw [hemp] at hlt; simp at hlt
          | succ m ihS =>
            intro S hSH hSc hclosed hlt
            have hS1_pos : 0 < (S ∩ C₁).card := by omega
            obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hS1_pos
            have he₀S : e₀ ∈ S := (Finset.mem_inter.mp he₀).1
            have he₀H : e₀ ∈ H := hSH he₀S
            by_cases hgood : (comp e₀ ∩ C₂).card < (comp e₀ ∩ C₁).card
            · exact ⟨e₀, he₀H, hgood⟩
            · have hKsubS : comp e₀ ⊆ S := fun e' he' =>
                hclosed e₀ he₀S e' (Finset.mem_filter.mp he').1 (Finset.mem_filter.mp he').2
              have he₀K : e₀ ∈ comp e₀ :=
                Finset.mem_filter.mpr ⟨he₀H, Relation.ReflTransGen.refl⟩
              let S' := S \ comp e₀
              have hS'card : S'.card ≤ m := by
                have := Finset.card_sdiff_add_card_eq_card hKsubS
                have hKpos : 0 < (comp e₀).card := Finset.card_pos.mpr ⟨e₀, he₀K⟩
                change S'.card + (comp e₀).card = S.card at this
                omega
              have hS'closed : ∀ e ∈ S', ∀ e' ∈ H, R (Sum.inl e.1) (Sum.inl e'.1) → e' ∈ S' := by
                intro e he e' he'H hRee'
                obtain ⟨heS, he_nK⟩ := Finset.mem_sdiff.mp he
                refine Finset.mem_sdiff.mpr ⟨hclosed e heS e' he'H hRee', fun he'K => he_nK ?_⟩
                exact Finset.mem_filter.mpr ⟨hSH heS,
                  (Finset.mem_filter.mp he'K).2.trans (hR_symm _ _ hRee')⟩
              have hsplit1 : (S' ∩ C₁).card + (comp e₀ ∩ C₁).card = (S ∩ C₁).card := by
                have hun : (S' ∩ C₁) ∪ (comp e₀ ∩ C₁) = S ∩ C₁ := by
                  ext p; simp only [S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                  constructor
                  · rintro (⟨⟨hpS, _⟩, hp1⟩ | ⟨hpK, hp1⟩)
                    · exact ⟨hpS, hp1⟩
                    · exact ⟨hKsubS hpK, hp1⟩
                  · rintro ⟨hpS, hp1⟩
                    by_cases hpK : p ∈ comp e₀
                    · exact Or.inr ⟨hpK, hp1⟩
                    · exact Or.inl ⟨⟨hpS, hpK⟩, hp1⟩
                have hd : Disjoint (S' ∩ C₁) (comp e₀ ∩ C₁) := Finset.disjoint_left.mpr fun p h1 h2 =>
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1
                rw [← Finset.card_union_of_disjoint hd, hun]
              have hsplit2 : (S' ∩ C₂).card + (comp e₀ ∩ C₂).card = (S ∩ C₂).card := by
                have hun : (S' ∩ C₂) ∪ (comp e₀ ∩ C₂) = S ∩ C₂ := by
                  ext p; simp only [S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                  constructor
                  · rintro (⟨⟨hpS, _⟩, hp2⟩ | ⟨hpK, hp2⟩)
                    · exact ⟨hpS, hp2⟩
                    · exact ⟨hKsubS hpK, hp2⟩
                  · rintro ⟨hpS, hp2⟩
                    by_cases hpK : p ∈ comp e₀
                    · exact Or.inr ⟨hpK, hp2⟩
                    · exact Or.inl ⟨⟨hpS, hpK⟩, hp2⟩
                have hd : Disjoint (S' ∩ C₂) (comp e₀ ∩ C₂) := Finset.disjoint_left.mpr fun p h1 h2 =>
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1
                rw [← Finset.card_union_of_disjoint hd, hun]
              exact ihS S' (Finset.sdiff_subset.trans hSH) hS'card hS'closed (by omega)
        have hH1 : H ∩ C₁ = C₁ := Finset.inter_eq_right.mpr Finset.subset_union_left
        have hH2 : H ∩ C₂ = C₂ := Finset.inter_eq_right.mpr Finset.subset_union_right
        obtain ⟨e₀, he₀H, hKlt⟩ := hex_comp H.card H (Finset.Subset.refl _) le_rfl
          (fun _ _ e' he'H _ => he'H) (by rw [hH1, hH2, hC1_card, hC2_card]; omega)
        let K := comp e₀
        let K₁ := K ∩ C₁
        let K₂ := K ∩ C₂
        have hKlt' : K₂.card < K₁.card := hKlt
        have hK1_pos : 0 < K₁.card := by omega
        obtain ⟨e₁, he₁K1⟩ := Finset.card_pos.mp hK1_pos
        have he₁K : e₁ ∈ K := (Finset.mem_inter.mp he₁K1).1
        -- Prove K₁.card ≤ K₂.card + 1 using connectivity of K and matching property of K₁
        let VK : Finset (α ⊕ β) := K.image (fun e => Sum.inl e.1) ∪ K.image (fun e => Sum.inr e.2)
        have hVK_le : VK.card ≤ K.card + 1 := by
          refine card_endpoints_le_edge_add_one K (Sum.inl e₁.1)
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e₁, he₁K, rfl⟩)) ?_
          intro v hv
          -- First reach v from Sum.inl e₁.1 in H, then note every edge along the walk lies in K
          have hRe1v : R (Sum.inl e₁.1) v := by
            have hRe01 : R (Sum.inl e₀.1) (Sum.inl e₁.1) := (Finset.mem_filter.mp he₁K).2
            rcases Finset.mem_union.mp hv with hvL | hvR
            · obtain ⟨e', he'K, rfl⟩ := Finset.mem_image.mp hvL
              exact (hR_symm _ _ hRe01).trans (Finset.mem_filter.mp he'K).2
            · obtain ⟨e', he'K, rfl⟩ := Finset.mem_image.mp hvR
              have hstep : adj (Sum.inl e'.1) (Sum.inr e'.2) :=
                Or.inl ⟨e'.1, e'.2, rfl, rfl, (Finset.mem_filter.mp he'K).1⟩
              exact ((hR_symm _ _ hRe01).trans (Finset.mem_filter.mp he'K).2).trans
                (Relation.ReflTransGen.single hstep)
          have hlift : ∀ u w, R (Sum.inl e₀.1) u → R u w →
              Relation.ReflTransGen
                (fun x y : α ⊕ β =>
                  (∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a, b) ∈ K) ∨
                  (∃ a b, x = Sum.inr b ∧ y = Sum.inl a ∧ (a, b) ∈ K)) u w := by
            intro u w hu hRuw
            induction hRuw with
            | refl => exact Relation.ReflTransGen.refl
            | @tail y z hRuy hyz ih' =>
              refine ih'.trans (Relation.ReflTransGen.single ?_)
              have hRe0y : R (Sum.inl e₀.1) y := hu.trans hRuy
              rcases hyz with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
              · exact Or.inl ⟨a, b, rfl, rfl, Finset.mem_filter.mpr ⟨hab, hRe0y⟩⟩
              · have hRe0a : R (Sum.inl e₀.1) (Sum.inl a) :=
                  hRe0y.trans (Relation.ReflTransGen.single (Or.inr ⟨a, b, rfl, rfl, hab⟩))
                exact Or.inr ⟨a, b, rfl, rfl, Finset.mem_filter.mpr ⟨hab, hRe0a⟩⟩
          exact hlift (Sum.inl e₁.1) v (Finset.mem_filter.mp he₁K).2 hRe1v
        have hK1_le_VK : 2 * K₁.card ≤ VK.card := by
          let L1 := K₁.image (fun e => Sum.inl e.1 : α × β → α ⊕ β)
          let R1 := K₁.image (fun e => Sum.inr e.2 : α × β → α ⊕ β)
          have hL1_card : L1.card = K₁.card := by
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
            have ha : p₁.1 = p₂.1 := Sum.inl.inj heq
            have hp1C : p₁ ∈ C₁ := (Finset.mem_inter.mp hp₁).2
            have hp2C : p₂ ∈ C₁ := (Finset.mem_inter.mp hp₂).2
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hp1C
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hp2C
            by_contra hne
            exact hcL x₁ x₂ (fun h => hne (congrArg Subtype.val h)) ha
              ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          have hR1_card : R1.card = K₁.card := by
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
            have hb : p₁.2 = p₂.2 := Sum.inr.inj heq
            have hp1C : p₁ ∈ C₁ := (Finset.mem_inter.mp hp₁).2
            have hp2C : p₂ ∈ C₁ := (Finset.mem_inter.mp hp₂).2
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hp1C
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hp2C
            by_contra hne
            exact hcR x₁ x₂ (fun h => hne (congrArg Subtype.val h)) hb
              ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          have hLR_disj : Disjoint L1 R1 := Finset.disjoint_left.mpr fun v h1 h2 => by
            obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨p₂, _, h2'⟩ := Finset.mem_image.mp h2
            exact Sum.inl_ne_inr h2'.symm
          have hLR_sub : L1 ∪ R1 ⊆ VK := Finset.union_subset
            (Finset.subset_union_left.trans' (Finset.image_subset_image Finset.inter_subset_left))
            (Finset.subset_union_right.trans' (Finset.image_subset_image Finset.inter_subset_left))
          have := Finset.card_le_card hLR_sub
          rw [Finset.card_union_of_disjoint hLR_disj, hL1_card, hR1_card] at this
          omega
        have hK_part : K.card = K₁.card + K₂.card := by
          have hun : K₁ ∪ K₂ = K := by
            ext p; simp only [K₁, K₂, Finset.mem_union, Finset.mem_inter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hK
              have hpH : p ∈ H := (Finset.mem_filter.mp hK).1
              rcases Finset.mem_union.mp hpH with h1 | h2
              · exact Or.inl ⟨hK, h1⟩
              · exact Or.inr ⟨hK, h2⟩
          have hd : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
            Finset.disjoint_left.mp hC12_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          rw [← hun, Finset.card_union_of_disjoint hd]
        have hKdiff : K₁.card = K₂.card + 1 := by omega
        -- Swap γ₁ and γ₂ on K
        let c' : E → Fin D := fun e =>
          if e.1 ∈ K then (if c e = γ₁ then γ₂ else γ₁) else c e
        have hc'L : ∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c' e₁ ≠ c' e₂ := by
          intro e₁ e₂ hne ha heq
          by_cases h1 : e₁.1 ∈ K <;> by_cases h2 : e₂.1 ∈ K
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have h1H : e₁.1 ∈ H := (Finset.mem_filter.mp h1).1
            have h2H : e₂.1 ∈ H := (Finset.mem_filter.mp h2).1
            have hc1 : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              rcases Finset.mem_union.mp h1H with h | h
              · exact Or.inl ((hmemC1 e₁).mp h)
              · exact Or.inr ((hmemC2 e₁).mp h)
            have hc2 : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              rcases Finset.mem_union.mp h2H with h | h
              · exact Or.inl ((hmemC1 e₂).mp h)
              · exact Or.inr ((hmemC2 e₂).mp h)
            rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
            · exact hcL e₁ e₂ hne ha (h1'.trans h2'.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq)
            · exact hcL e₁ e₂ hne ha (h1'.trans h2'.symm)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc2_in : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq.symm
              · exact Or.inl heq.symm
            have h2H : e₂.1 ∈ H := by
              rcases hc2_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₂).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₂).mpr h)
            have hRe02 : R (Sum.inl e₀.1) (Sum.inl e₂.1.1) := ha ▸ (Finset.mem_filter.mp h1).2
            exact h2 (Finset.mem_filter.mpr ⟨h2H, hRe02⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc1_in : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq
              · exact Or.inl heq
            have h1H : e₁.1 ∈ H := by
              rcases hc1_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₁).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₁).mpr h)
            have hRe01 : R (Sum.inl e₀.1) (Sum.inl e₁.1.1) := ha.symm ▸ (Finset.mem_filter.mp h2).2
            exact h1 (Finset.mem_filter.mpr ⟨h1H, hRe01⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            exact hcL e₁ e₂ hne ha heq
        have hc'R : ∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c' e₁ ≠ c' e₂ := by
          intro e₁ e₂ hne hb heq
          by_cases h1 : e₁.1 ∈ K <;> by_cases h2 : e₂.1 ∈ K
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have h1H : e₁.1 ∈ H := (Finset.mem_filter.mp h1).1
            have h2H : e₂.1 ∈ H := (Finset.mem_filter.mp h2).1
            have hc1 : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              rcases Finset.mem_union.mp h1H with h | h
              · exact Or.inl ((hmemC1 e₁).mp h)
              · exact Or.inr ((hmemC2 e₁).mp h)
            have hc2 : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              rcases Finset.mem_union.mp h2H with h | h
              · exact Or.inl ((hmemC1 e₂).mp h)
              · exact Or.inr ((hmemC2 e₂).mp h)
            rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
            · exact hcR e₁ e₂ hne hb (h1'.trans h2'.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq)
            · exact hcR e₁ e₂ hne hb (h1'.trans h2'.symm)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc2_in : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq.symm
              · exact Or.inl heq.symm
            have h2H : e₂.1 ∈ H := by
              rcases hc2_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₂).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₂).mpr h)
            have h1H : e₁.1 ∈ H := (Finset.mem_filter.mp h1).1
            have hstep1 : adj (Sum.inl e₁.1.1) (Sum.inr e₁.1.2) := Or.inl ⟨e₁.1.1, e₁.1.2, rfl, rfl, h1H⟩
            have hstep2 : adj (Sum.inr e₁.1.2) (Sum.inl e₂.1.1) :=
              Or.inr ⟨e₂.1.1, e₂.1.2, by rw [hb], rfl, h2H⟩
            have hRe02 : R (Sum.inl e₀.1) (Sum.inl e₂.1.1) :=
              ((Finset.mem_filter.mp h1).2.trans (Relation.ReflTransGen.single hstep1)).trans
                (Relation.ReflTransGen.single hstep2)
            exact h2 (Finset.mem_filter.mpr ⟨h2H, hRe02⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc1_in : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq
              · exact Or.inl heq
            have h1H : e₁.1 ∈ H := by
              rcases hc1_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₁).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₁).mpr h)
            have h2H : e₂.1 ∈ H := (Finset.mem_filter.mp h2).1
            have hstep1 : adj (Sum.inl e₂.1.1) (Sum.inr e₂.1.2) := Or.inl ⟨e₂.1.1, e₂.1.2, rfl, rfl, h2H⟩
            have hstep2 : adj (Sum.inr e₂.1.2) (Sum.inl e₁.1.1) :=
              Or.inr ⟨e₁.1.1, e₁.1.2, by rw [hb], rfl, h1H⟩
            have hRe01 : R (Sum.inl e₀.1) (Sum.inl e₁.1.1) :=
              ((Finset.mem_filter.mp h2).2.trans (Relation.ReflTransGen.single hstep1)).trans
                (Relation.ReflTransGen.single hstep2)
            exact h1 (Finset.mem_filter.mpr ⟨h1H, hRe01⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            exact hcR e₁ e₂ hne hb heq
        -- Compute new class sizes
        have hcls_other : ∀ γ : Fin D, γ ≠ γ₁ → γ ≠ γ₂ → cls c' γ = cls c γ := by
          intro γ hne1 hne2
          ext e
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, c']
          by_cases hK : e.1 ∈ K
          · simp only [hK, ↓reduceIte]
            constructor
            · intro h; split_ifs at h
              · exact (hne2 h.symm).elim
              · exact (hne1 h.symm).elim
            · intro h
              have hH : e.1 ∈ H := (Finset.mem_filter.mp hK).1
              rcases Finset.mem_union.mp hH with h1 | h2
              · exact (hne1 (h.symm.trans ((hmemC1 e).mp h1))).elim
              · exact (hne2 (h.symm.trans ((hmemC2 e).mp h2))).elim
          · simp [hK]
        have hcls1_card : (cls c' γ₁).card = (cls c γ₁).card - 1 := by
          have himg : (cls c' γ₁).image Subtype.val = (C₁ \ K₁) ∪ K₂ := by
            ext p
            simp only [Finset.mem_image, cls, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_sdiff, K₁, K₂, Finset.mem_inter]
            constructor
            · rintro ⟨e, he, rfl⟩
              dsimp only [c'] at he
              by_cases hK : e.1 ∈ K
              · simp only [hK, ↓reduceIte] at he
                split_ifs at he with hc1
                · exact (hγne he.symm).elim
                · have hH : e.1 ∈ H := (Finset.mem_filter.mp hK).1
                  rcases Finset.mem_union.mp hH with h1 | h2
                  · exact (hc1 ((hmemC1 e).mp h1)).elim
                  · exact Or.inr ⟨hK, h2⟩
              · simp only [hK, ↓reduceIte] at he
                exact Or.inl ⟨(hmemC1 e).mpr he, fun h => hK h.1⟩
            · rintro (⟨hp1, hp_nK1⟩ | ⟨hpK, hp2⟩)
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp1
                have h_nK : e.1 ∉ K := fun hK => hp_nK1 ⟨hK, hp1⟩
                exact ⟨e, by simp [c', h_nK, (Finset.mem_filter.mp he).2], rfl⟩
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp2
                have hc2 : c e = γ₂ := (Finset.mem_filter.mp he).2
                have hcne1 : c e ≠ γ₁ := fun h => hγne (h.symm.trans hc2)
                exact ⟨e, by simp [c', hpK, hcne1], rfl⟩
          have hd : Disjoint (C₁ \ K₁) K₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
            Finset.disjoint_left.mp hC12_disj (Finset.mem_sdiff.mp h1).1 (Finset.mem_inter.mp h2).2
          have hK1sub : K₁ ⊆ C₁ := Finset.inter_subset_right
          have h1 : (cls c' γ₁).card = ((cls c' γ₁).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [h1, himg, Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hK1sub, hC1_card]
          have hK1le : K₁.card ≤ (cls c γ₁).card := by
            rw [← hC1_card]; exact Finset.card_le_card hK1sub
          omega
        have hcls2_card : (cls c' γ₂).card = (cls c γ₂).card + 1 := by
          have himg : (cls c' γ₂).image Subtype.val = (C₂ \ K₂) ∪ K₁ := by
            ext p
            simp only [Finset.mem_image, cls, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_sdiff, K₁, K₂, Finset.mem_inter]
            constructor
            · rintro ⟨e, he, rfl⟩
              dsimp only [c'] at he
              by_cases hK : e.1 ∈ K
              · simp only [hK, ↓reduceIte] at he
                split_ifs at he with hc1
                · exact Or.inr ⟨hK, (hmemC1 e).mpr hc1⟩
                · exact (hγne he).elim
              · simp only [hK, ↓reduceIte] at he
                exact Or.inl ⟨(hmemC2 e).mpr he, fun h => hK h.1⟩
            · rintro (⟨hp2, hp_nK2⟩ | ⟨hpK, hp1⟩)
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp2
                have h_nK : e.1 ∉ K := fun hK => hp_nK2 ⟨hK, hp2⟩
                exact ⟨e, by simp [c', h_nK, (Finset.mem_filter.mp he).2], rfl⟩
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp1
                have hc1 : c e = γ₁ := (Finset.mem_filter.mp he).2
                exact ⟨e, by simp [c', hpK, hc1], rfl⟩
          have hd : Disjoint (C₂ \ K₂) K₁ := Finset.disjoint_left.mpr fun p h1 h2 =>
            Finset.disjoint_left.mp hC12_disj (Finset.mem_inter.mp h2).2 (Finset.mem_sdiff.mp h1).1
          have hK2sub : K₂ ⊆ C₂ := Finset.inter_subset_right
          have h2 : (cls c' γ₂).card = ((cls c' γ₂).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [h2, himg, Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hK2sub, hC2_card]
          have hK2le : K₂.card ≤ (cls c γ₂).card := by
            rw [← hC2_card]; exact Finset.card_le_card hK2sub
          omega
        -- Potential strictly decreases
        have hpot_lt : pot c' < pot c := by
          let rest : Finset (Fin D) := (Finset.univ.erase γ₁).erase γ₂
          have hγ2_mem : γ₂ ∈ Finset.univ.erase γ₁ :=
            Finset.mem_erase.mpr ⟨hγne.symm, Finset.mem_univ _⟩
          have hsum_c : pot c = (cls c γ₁).card * (cls c γ₁).card +
              (cls c γ₂).card * (cls c γ₂).card + ∑ γ ∈ rest, (cls c γ).card * (cls c γ).card := by
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₁),
              ← Finset.add_sum_erase _ _ hγ2_mem]
            ring
          have hsum_c' : pot c' = (cls c' γ₁).card * (cls c' γ₁).card +
              (cls c' γ₂).card * (cls c' γ₂).card + ∑ γ ∈ rest, (cls c' γ).card * (cls c' γ).card := by
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₁),
              ← Finset.add_sum_erase _ _ hγ2_mem]
            ring
          have hrest_eq : ∑ γ ∈ rest, (cls c' γ).card * (cls c' γ).card =
              ∑ γ ∈ rest, (cls c γ).card * (cls c γ).card := by
            refine Finset.sum_congr rfl fun γ hγ => ?_
            have hne2 : γ ≠ γ₂ := (Finset.mem_erase.mp hγ).1
            have hne1 : γ ≠ γ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ).2).1
            rw [hcls_other γ hne1 hne2]
          rw [hsum_c', hsum_c, hrest_eq, hcls1_card, hcls2_card]
          set a := (cls c γ₁).card
          set b := (cls c γ₂).card
          have hsq : (a - 1) * (a - 1) + (b + 1) * (b + 1) < a * a + b * b := by
            have ha1 : 1 ≤ a := by omega
            have h1 : (a - 1) * (a - 1) + 2 * a = a * a + 1 := by
              have : a = (a - 1) + 1 := by omega
              conv_rhs => rw [this]
              conv_lhs => rw [show 2 * a = 2 * ((a - 1) + 1) by omega]
              ring
            have h2 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
            omega
          omega
        exact ih (pot c') (hpot ▸ hpot_lt) c' hc'L hc'R rfl
  obtain ⟨c₀, hcL₀, hcR₀⟩ := E19LargeNAsymp.bipartite_edge_coloring E D hL hR
  exact hmain (pot c₀) c₀ hcL₀ hcR₀ rfl

lemma equitable_card_ge_div {α : Type*} [DecidableEq α] [Fintype α] {D : ℕ}
    (f : α → Fin D) (hD : 0 < D)
    (heq : ∀ γ₁ γ₂ : Fin D,
      (Finset.univ.filter (fun x : α => f x = γ₁)).card ≤
        (Finset.univ.filter (fun x : α => f x = γ₂)).card + 1)
    (γ₀ : Fin D) :
    Fintype.card α / D ≤ (Finset.univ.filter (fun x : α => f x = γ₀)).card := by
  let cls : Fin D → Finset α := fun γ => Finset.univ.filter (fun x => f x = γ)
  have hsum : ∑ γ : Fin D, (cls γ).card = Fintype.card α := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [cls] using this.symm
  have hle : Fintype.card α ≤ D * (cls γ₀).card + (D - 1) := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀)]
    have hrest : ∑ γ ∈ Finset.univ.erase γ₀, (cls γ).card ≤ (D - 1) * ((cls γ₀).card + 1) := by
      calc ∑ γ ∈ Finset.univ.erase γ₀, (cls γ).card
          ≤ ∑ _γ ∈ Finset.univ.erase γ₀, ((cls γ₀).card + 1) :=
            Finset.sum_le_sum fun γ _ => heq γ γ₀
        _ = (Finset.univ.erase γ₀).card * ((cls γ₀).card + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (D - 1) * ((cls γ₀).card + 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ γ₀), Finset.card_univ, Fintype.card_fin]
    have hmul : (cls γ₀).card + (D - 1) * ((cls γ₀).card + 1) = D * (cls γ₀).card + (D - 1) := by
      cases D with
      | zero => omega
      | succ d => simp only [Nat.add_sub_cancel]; ring
    omega
  change Fintype.card α / D ≤ (cls γ₀).card
  by_contra hlt
  have h1 : (cls γ₀).card + 1 ≤ Fintype.card α / D := by omega
  have h2 : D * ((cls γ₀).card + 1) ≤ Fintype.card α := by
    calc D * ((cls γ₀).card + 1) ≤ D * (Fintype.card α / D) := Nat.mul_le_mul_left D h1
      _ ≤ Fintype.card α := Nat.mul_div_le (Fintype.card α) D
  have h3 : D * ((cls γ₀).card + 1) = D * (cls γ₀).card + D := by ring
  omega

lemma filter_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (A \ B).filter P = A.filter P \ B.filter P := by
  ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto

/- ## Section 2: Reusable `b`-coloring assembly lemma -/

set_option maxHeartbeats 800000 in
/-- Reusable assembly lemma: given a proper `k`-coloring `cU` of `LU' = LU \ I₀` (`k + 1 ≤ n`,
`F = n - 1 - k`) and pairwise edge-disjoint matchings `M c ⊆ G` avoiding `Bcov c × Ucov c`
such that `G \ ⋃ c, M c` has max degree `≤ F` on both sides, `L` is `n`-colorable. -/
theorem assemble_b_coloring {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkn : k + 1 ≤ n)
    (M : Fin k → Finset (Fin n × Fin n))
    (hM_sub_G : ∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM_match : ∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hM_avoid : ∀ c : Fin k, ∀ e ∈ M c,
      e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
      e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b)))
    (hM_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂))
    (hG'_degL : ∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
      (fun p => p.1 = x)).card ≤ n - 1 - k)
    (hG'_degR : ∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
      (fun p => p.2 = y)).card ≤ n - 1 - k) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  let F : ℕ := n - 1 - k
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let M_all : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ M_all
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  have h1kF : 1 + k + F = n := by dsimp only [F]; omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  obtain ⟨cG, hcGL, hcGR⟩ := E19LargeNAsymp.bipartite_edge_coloring G' F hG'_degL hG'_degR
  have hn_pos : 0 < n := by omega
  let colorOf : Finset (Fin n) → Fin n := fun a =>
    if a = b ∨ a ∈ I₀ then ⟨0, hn_pos⟩
    else if hLU' : a ∈ LU' then ⟨1 + (cU ⟨a, hLU'⟩).val, by have := (cU ⟨a, hLU'⟩).isLt; omega⟩
    else if hM : ∃ c : Fin k, ∃ p ∈ M c, a = {p.1, p.2} then
      ⟨1 + hM.choose.val, by have := hM.choose.isLt; omega⟩
    else if hG' : ∃ p ∈ G', a = {p.1, p.2} then
      ⟨1 + k + (cG ⟨hG'.choose, hG'.choose_spec.1⟩).val,
        by have := (cG ⟨hG'.choose, hG'.choose_spec.1⟩).isLt; omega⟩
    else ⟨0, hn_pos⟩
  have hpair_eq : ∀ p₁ p₂ : Fin n × Fin n, p₁.1 ∈ b → p₁.2 ∈ U → p₂.1 ∈ b → p₂.2 ∈ U →
      ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2} → p₁ = p₂ := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hx₁ hy₁ hx₂ hy₂ heq
    have h1 : x₁ ∈ ({x₂, y₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self x₁ {y₁}
    have h2 : y₁ ∈ ({x₂, y₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact Prod.ext (h1.resolve_right (hne_of_bU x₁ hx₁ y₂ hy₂))
      (h2.resolve_left (hne_of_bU x₂ hx₂ y₁ hy₁).symm)
  have hpair_not_b : ∀ p ∈ G, ({p.1, p.2} : Finset (Fin n)) ≠ b := by
    intro p hp h
    have hyU := ((hG_mem p).mp hp).2.1
    exact Finset.disjoint_left.mp hbu_disj (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)) hyU
  have hpair_not_LU : ∀ p ∈ G, ({p.1, p.2} : Finset (Fin n)) ∉ LU := by
    intro p hp hLU
    have hx := ((hG_mem p).mp hp).1
    have h2 := (Finset.mem_filter.mp hLU).2
    have hsub : ({p.1, p.2} : Finset (Fin n)) ∩ U ⊆ {p.2} := by
      intro z hz
      obtain ⟨hz1, hzU⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
      exact hz1.resolve_left fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hx) hzU
    have := Finset.card_le_card hsub
    simp at this; omega
  have hpair_not_I0 : ∀ p ∈ G, ({p.1, p.2} : Finset (Fin n)) ∉ I₀ := fun p hp h =>
    hpair_not_LU p hp (hI₀_sub h)
  have hcover_L : ∀ a ∈ L, (a = b ∨ a ∈ I₀) ∨ a ∈ LU' ∨
      (∃ c : Fin k, ∃ p ∈ M c, a = {p.1, p.2}) ∨ (∃ p ∈ G', a = {p.1, p.2}) := by
    intro a haL
    by_cases h0 : a = b ∨ a ∈ I₀
    · exact Or.inl h0
    · by_cases hLU : a ∈ LU
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hLU, fun hI => h0 (Or.inr hI)⟩))
      · obtain ⟨x, hxb, y, hyU, rfl⟩ := hclass a haL (fun h => h0 (Or.inl h)) hLU
        have hpG : (x, y) ∈ G := (hG_mem (x, y)).mpr ⟨hxb, hyU, haL⟩
        by_cases hM : (x, y) ∈ M_all
        · obtain ⟨c, _, hpM⟩ := Finset.mem_biUnion.mp hM
          exact Or.inr (Or.inr (Or.inl ⟨c, (x, y), hpM, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨(x, y), Finset.mem_sdiff.mpr ⟨hpG, hM⟩, rfl⟩))
  refine ⟨fun A => colorOf A.1, fun A B hne hmeet heq => ?_⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval : (colorOf A.1).val = (colorOf B.1).val := congrArg Fin.val heq
  have hA := hcover_L A.1 A.2
  have hB := hcover_L B.1 B.2
  have hcol0 : ∀ a, (a = b ∨ a ∈ I₀) → (colorOf a).val = 0 := fun a h => by
    dsimp only [colorOf]; rw [if_pos h]
  have hcol1 : ∀ a (h : a ∈ LU'), (colorOf a).val = 1 + (cU ⟨a, h⟩).val := fun a h => by
    have hn0 : ¬ (a = b ∨ a ∈ I₀) := by
      rintro (rfl | hI)
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).1 rfl
      · exact (Finset.mem_sdiff.mp h).2 hI
    dsimp only [colorOf]; rw [if_neg hn0, dif_pos h]
  have hcol2 : ∀ a c p, p ∈ M c → a = {p.1, p.2} → (colorOf a).val = 1 + c.val := by
    intro a c p hpM rfl
    have hpG : p ∈ G := hM_sub_G c hpM
    have hn0 : ¬ (({p.1, p.2} : Finset (Fin n)) = b ∨ {p.1, p.2} ∈ I₀) := by
      rintro (h | h); exact hpair_not_b p hpG h; exact hpair_not_I0 p hpG h
    have hnLU' : ({p.1, p.2} : Finset (Fin n)) ∉ LU' := fun h =>
      hpair_not_LU p hpG (Finset.mem_sdiff.mp h).1
    have hM_ex : ∃ c' : Fin k, ∃ q ∈ M c', ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := ⟨c, p, hpM, rfl⟩
    dsimp only [colorOf]; rw [if_neg hn0, dif_neg hnLU', dif_pos hM_ex]
    obtain ⟨q, hqM, hpq⟩ := hM_ex.choose_spec
    have hqG : q ∈ G := hM_sub_G _ hqM
    have hp_eq_q : p = q := hpair_eq p q ((hG_mem p).mp hpG).1 ((hG_mem p).mp hpG).2.1
      ((hG_mem q).mp hqG).1 ((hG_mem q).mp hqG).2.1 hpq
    subst hp_eq_q
    have hc_eq : hM_ex.choose = c := by
      by_contra hne_c
      exact Finset.disjoint_left.mp (hM_disj _ _ hne_c) hqM hpM
    dsimp only
    rw [hc_eq]
  have hcol3 : ∀ a p (hp : p ∈ G'), a = {p.1, p.2} → (colorOf a).val = 1 + k + (cG ⟨p, hp⟩).val := by
    intro a p hpG' rfl
    have hpG : p ∈ G := (Finset.mem_sdiff.mp hpG').1
    have hp_nMall : p ∉ M_all := (Finset.mem_sdiff.mp hpG').2
    have hn0 : ¬ (({p.1, p.2} : Finset (Fin n)) = b ∨ {p.1, p.2} ∈ I₀) := by
      rintro (h | h); exact hpair_not_b p hpG h; exact hpair_not_I0 p hpG h
    have hnLU' : ({p.1, p.2} : Finset (Fin n)) ∉ LU' := fun h =>
      hpair_not_LU p hpG (Finset.mem_sdiff.mp h).1
    have hnM : ¬ ∃ c : Fin k, ∃ q ∈ M c, ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := by
      rintro ⟨c, q, hqM, hpq⟩
      have hqG : q ∈ G := hM_sub_G c hqM
      have hp_eq_q : p = q := hpair_eq p q ((hG_mem p).mp hpG).1 ((hG_mem p).mp hpG).2.1
        ((hG_mem q).mp hqG).1 ((hG_mem q).mp hqG).2.1 hpq
      exact hp_nMall (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hp_eq_q ▸ hqM⟩)
    have hG'_ex : ∃ q ∈ G', ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := ⟨p, hpG', rfl⟩
    dsimp only [colorOf]; rw [if_neg hn0, dif_neg hnLU', dif_neg hnM, dif_pos hG'_ex]
    have hqG' := hG'_ex.choose_spec.1
    have hqG := (Finset.mem_sdiff.mp hqG').1
    have hp_eq_q : p = hG'_ex.choose := hpair_eq p _ ((hG_mem p).mp hpG).1 ((hG_mem p).mp hpG).2.1
      ((hG_mem _).mp hqG).1 ((hG_mem _).mp hqG).2.1 hG'_ex.choose_spec.2
    have hsub_eq : (⟨hG'_ex.choose, hqG'⟩ : G') = ⟨p, hpG'⟩ := Subtype.ext hp_eq_q.symm
    dsimp only
    rw [hsub_eq]
  rcases hA with hA0 | hA1 | ⟨c₁, p₁, hp1M, hA2⟩ | ⟨p₁, hp1G', hA3⟩ <;>
  rcases hB with hB0 | hB1 | ⟨c₂, p₂, hp2M, hB2⟩ | ⟨p₂, hp2G', hB3⟩
  · rcases hA0 with hAb | hAI <;> rcases hB0 with hBb | hBI
    · exact hAB (hAb.trans hBb.symm)
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hAb ▸ (hI₀_disj_b B.1 hBI).symm)
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hBb ▸ hI₀_disj_b A.1 hAI)
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hI₀_pw A.1 hAI B.1 hBI hAB)
  · rw [hcol0 _ hA0, hcol1 _ hB1] at hval; omega
  · rw [hcol0 _ hA0, hcol2 _ c₂ p₂ hp2M hB2] at hval; omega
  · rw [hcol0 _ hA0, hcol3 _ p₂ hp2G' hB3] at hval; omega
  · rw [hcol1 _ hA1, hcol0 _ hB0] at hval; omega
  · rw [hcol1 _ hA1, hcol1 _ hB1] at hval
    have hc_eq : cU ⟨A.1, hA1⟩ = cU ⟨B.1, hB1⟩ := Fin.ext (by omega)
    exact hcU_prop ⟨A.1, hA1⟩ ⟨B.1, hB1⟩ (fun h => hAB (Subtype.mk.inj h)) hmeet hc_eq
  · rw [hcol1 _ hA1, hcol2 _ c₂ p₂ hp2M hB2] at hval
    have hc_eq : cU ⟨A.1, hA1⟩ = c₂ := Fin.ext (by omega)
    have hA_in_cls : A.1 ∈ classC c₂ :=
      Finset.mem_image.mpr ⟨⟨A.1, hA1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hB2, Finset.mem_insert, Finset.mem_singleton] at hvB
    have hp2G := hM_sub_G c₂ hp2M
    have havoid := hM_avoid c₂ p₂ hp2M
    rcases hvB with rfl | rfl
    · exact havoid.1 (Finset.mem_biUnion.mpr ⟨A.1, hA_in_cls, Finset.mem_inter.mpr ⟨hvA, ((hG_mem p₂).mp hp2G).1⟩⟩)
    · exact havoid.2 (Finset.mem_biUnion.mpr ⟨A.1, hA_in_cls, Finset.mem_inter.mpr ⟨hvA, ((hG_mem p₂).mp hp2G).2.1⟩⟩)
  · rw [hcol1 _ hA1, hcol3 _ p₂ hp2G' hB3] at hval
    have := (cU ⟨A.1, hA1⟩).isLt; omega
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol0 _ hB0] at hval; omega
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol1 _ hB1] at hval
    have hc_eq : cU ⟨B.1, hB1⟩ = c₁ := Fin.ext (by omega)
    have hB_in_cls : B.1 ∈ classC c₁ :=
      Finset.mem_image.mpr ⟨⟨B.1, hB1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hA2, Finset.mem_insert, Finset.mem_singleton] at hvA
    have hp1G := hM_sub_G c₁ hp1M
    have havoid := hM_avoid c₁ p₁ hp1M
    rcases hvA with rfl | rfl
    · exact havoid.1 (Finset.mem_biUnion.mpr ⟨B.1, hB_in_cls, Finset.mem_inter.mpr ⟨hvB, ((hG_mem p₁).mp hp1G).1⟩⟩)
    · exact havoid.2 (Finset.mem_biUnion.mpr ⟨B.1, hB_in_cls, Finset.mem_inter.mpr ⟨hvB, ((hG_mem p₁).mp hp1G).2.1⟩⟩)
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol2 _ c₂ p₂ hp2M hB2] at hval
    have hc_eq : c₁ = c₂ := Fin.ext (by omega)
    subst hc_eq
    have hpne : p₁ ≠ p₂ := fun h => hAB (hA2.trans ((congrArg (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n))) h).trans hB2.symm))
    have hmt := hM_match c₁ p₁ hp1M p₂ hp2M hpne
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hA2, Finset.mem_insert, Finset.mem_singleton] at hvA
    rw [hB2, Finset.mem_insert, Finset.mem_singleton] at hvB
    have hp1G := hM_sub_G c₁ hp1M
    have hp2G := hM_sub_G c₁ hp2M
    rcases hvA with rfl | rfl <;> rcases hvB with h | h
    · exact hmt.1 h
    · exact hne_of_bU p₁.1 ((hG_mem p₁).mp hp1G).1 p₂.2 ((hG_mem p₂).mp hp2G).2.1 h
    · exact hne_of_bU p₂.1 ((hG_mem p₂).mp hp2G).1 p₁.2 ((hG_mem p₁).mp hp1G).2.1 h.symm
    · exact hmt.2 h
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol3 _ p₂ hp2G' hB3] at hval
    have := c₁.isLt; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol0 _ hB0] at hval; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol1 _ hB1] at hval
    have := (cU ⟨B.1, hB1⟩).isLt; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol2 _ c₂ p₂ hp2M hB2] at hval
    have := c₂.isLt; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol3 _ p₂ hp2G' hB3] at hval
    have hcG_eq : cG ⟨p₁, hp1G'⟩ = cG ⟨p₂, hp2G'⟩ := Fin.ext (by omega)
    have hpne : (⟨p₁, hp1G'⟩ : G') ≠ ⟨p₂, hp2G'⟩ := fun h =>
      hAB (hA3.trans ((congrArg (fun p : G' => ({p.1.1, p.1.2} : Finset (Fin n))) h).trans hB3.symm))
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hA3, Finset.mem_insert, Finset.mem_singleton] at hvA
    rw [hB3, Finset.mem_insert, Finset.mem_singleton] at hvB
    have hp1G := (Finset.mem_sdiff.mp hp1G').1
    have hp2G := (Finset.mem_sdiff.mp hp2G').1
    rcases hvA with rfl | rfl <;> rcases hvB with h | h
    · exact hcGL ⟨p₁, hp1G'⟩ ⟨p₂, hp2G'⟩ hpne h hcG_eq
    · exact hne_of_bU p₁.1 ((hG_mem p₁).mp hp1G).1 p₂.2 ((hG_mem p₂).mp hp2G).2.1 h
    · exact hne_of_bU p₂.1 ((hG_mem p₂).mp hp2G).1 p₁.2 ((hG_mem p₁).mp hp1G).2.1 h.symm
    · exact hcGR ⟨p₁, hp1G'⟩ ⟨p₂, hp2G'⟩ hpne h hcG_eq

/- ## Section 3: `B_zero` De Werra extension theorem -/

set_option maxHeartbeats 800000 in
/-- If `LU' = LU \ I₀` admits a proper `k`-coloring with `k + 1 ≤ n`, `F = n - 1 - k`,
`|U| ≤ |B_zero|`, `|B_act| ≤ F`, and every `x ∈ B_act` has `G`-degree `≤ F`, then `L` is
`n`-colorable. In particular, this closes ALL disjoint large-block spaces (`B_act = ∅`,
`n ≤ 2 * |b|`) whenever `LU` is `(n - 1)`-colorable! -/
theorem color_of_bzero_dewerra {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hcU : ∃ cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkn : k + 1 ≤ n)
    (hU_le_b0 : (Finset.univ \ b).card ≤
      (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
        (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a)).card)
    (hBact_le_F : (b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
        (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a))).card ≤ n - 1 - k)
    (hBact_deg : ∀ x ∈ b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
        (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a)),
      (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  let F : ℕ := n - 1 - k
  let B₀ : Finset (Fin n) := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let B_act : Finset (Fin n) := b \ B₀
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have h1kF : 1 + k + F = n := by dsimp only [F]; omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  -- Handle trivial u = 0 case (b = univ, so L = {b})
  by_cases hu0 : u = 0
  · have hb_univ : b = Finset.univ := by
      have hemp : U = ∅ := Finset.card_eq_zero.mp hu0
      exact Finset.Subset.antisymm (Finset.subset_univ b) (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hn_pos : 0 < n := by have := hsize b hb; rw [hb_univ, Finset.card_univ, Fintype.card_fin] at this; omega
    refine ⟨fun _ => ⟨0, hn_pos⟩, fun A B hne _ => ?_⟩
    have hAb : A.1 = b := by
      by_contra hAb
      have hle := hlin A.1 A.2 b hb hAb
      rw [hb_univ, Finset.inter_univ] at hle
      have := hsize A.1 A.2; omega
    have hBb : B.1 = b := by
      by_contra hBb
      have hle := hlin B.1 B.2 b hb hBb
      rw [hb_univ, Finset.inter_univ] at hle
      have := hsize B.1 B.2; omega
    exact (hne (Subtype.ext (hAb.trans hBb.symm))).elim
  have hu_pos : 0 < u := by omega
  have hb0_pos : 0 < B₀.card := by
    have : u ≤ B₀.card := hU_le_b0
    omega
  obtain ⟨cU, hcU_prop⟩ := hcU
  -- Classification of lines in L \ ({b} ∪ LU)
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  -- Every (x, y) ∈ B₀ × U is in G!
  have hB0_in_G : ∀ x ∈ B₀, ∀ y ∈ U, (x, y) ∈ G := by
    intro x hxB0 y hyU
    have hxb : x ∈ b := (Finset.mem_filter.mp hxB0).1
    have hx_nLU' : ∀ a ∈ LU', x ∉ a := (Finset.mem_filter.mp hxB0).2
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
    have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
    have he_nLU : e ∉ LU := by
      intro heLU
      have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
      exact hx_nLU' e (Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩) hxe
    obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb he_nLU
    have hxx' : x = x' := by
      have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x hxb y' hy'U)
    have hyy' : y = y' := by
      have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
    exact (hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩
  -- Degree of x in G is ≤ u
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).2.1)
  -- Ty and Sy degrees at y ∈ U
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    have hcard_er : (U.erase y).card = u - 1 := Finset.card_erase_of_mem hyU
    rw [← hcard_er]
    have hmul : (Ty y ∪ Sy y).card * 1 ≤ (U.erase y).card := by
      have hpw : ((Ty y ∪ Sy y : Finset _) : Set _).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
        intro a₁ h₁ a₂ h₂ hne
        have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁ with h | h <;> exact (Finset.mem_filter.mp h).2.1
        have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂ with h | h <;> exact (Finset.mem_filter.mp h).2.1
        have ha1L : a₁ ∈ L := by
          rcases Finset.mem_union.mp h₁ with h | h <;>
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
        have ha2L : a₂ ∈ L := by
          rcases Finset.mem_union.mp h₂ with h | h <;>
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
          have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
                (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
            · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
          have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
          have := hlin a₁ ha1L a₂ ha2L hne; omega
      calc (Ty y ∪ Sy y).card * 1 = ∑ _a ∈ Ty y ∪ Sy y, 1 := by simp
        _ ≤ ∑ a ∈ Ty y ∪ Sy y, ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
            have haLU' : a ∈ LU' ∧ y ∈ a := by
              rcases Finset.mem_union.mp ha with h | h <;>
                exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩)]; omega
        _ = ((Ty y ∪ Sy y).biUnion (fun a => (a ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
        _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
    omega
  -- Exact count of G-edges at y ∈ U: deg_G(y) + |Ty y| = b.card
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card ≤ b.card := by
    intro y _
    calc (G.filter (fun p => p.2 = y)).card
        = ((G.filter (fun p => p.2 = y)).image Prod.fst).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      _ ≤ b.card := Finset.card_le_card (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).1)
  -- Color classes of cU
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  -- Every x ∈ B₀ avoids Bcov c for all c
  have hB0_not_Bcov : ∀ x ∈ B₀, ∀ c : Fin k, x ∉ Bcov c := by
    intro x hxB0 c hxBcov
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxBcov
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp haC
    exact (Finset.mem_filter.mp hxB0).2 A.1 A.2 (Finset.mem_inter.mp hxa).1
  -- Build t-regular auxiliary bipartite graph B_aux ⊆ U × Fin k with t = b.card - F
  let t : ℕ := b.card - F
  have ht_le_b0 : t ≤ B₀.card := by
    have hB0sub : B₀ ⊆ b := Finset.filter_subset _ _
    have hpart := Finset.card_sdiff_add_card_eq_card hB0sub
    change B_act.card + B₀.card = b.card at hpart
    have hBA : B_act.card ≤ F := hBact_le_F
    dsimp only [t]; omega
  let Avail : Fin n → Finset (Fin k) := fun y => Finset.univ.filter (fun c => y ∉ Ucov c)
  have ht_le_Avail : ∀ y ∈ U, t ≤ (Avail y).card := by
    intro y hyU
    let UsedY : Finset (Fin k) := Finset.univ.filter (fun c => y ∈ Ucov c)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun c => y ∈ Ucov c)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    change UsedY.card + (Avail y).card = k at hpart
    have hUsed_le : UsedY.card ≤ (Ty y).card + (Sy y).card := by
      have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
        Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      rw [← Finset.card_union_of_disjoint hdisj_TS]
      have hsub : UsedY ⊆ (Ty y ∪ Sy y).attach.image
          (fun A => cU ⟨A.1, by rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩) := by
        intro c hc
        have hyUcov : y ∈ Ucov c := (Finset.mem_filter.mp hc).2
        obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp hyUcov
        obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp haC
        have hcA : cU A = c := (Finset.mem_filter.mp hAf).2
        have hya' : y ∈ A.1 := (Finset.mem_inter.mp hya).1
        have hA_in : A.1 ∈ Ty y ∪ Sy y := by
          by_cases hmeet : (A.1 ∩ b).Nonempty
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, hya', hmeet⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨A.2, hya', Finset.disjoint_iff_inter_eq_empty.mpr
                (Finset.not_nonempty_iff_eq_empty.mp hmeet)⟩)
        exact Finset.mem_image.mpr ⟨⟨A.1, hA_in⟩, Finset.mem_attach _ _, hcA⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    have hTS := hTy_add_Sy y hyU
    dsimp only [t]; omega
  let Pick : Fin n → Finset (Fin k) := fun y =>
    if h : y ∈ U then (Finset.exists_subset_card_eq (ht_le_Avail y h)).choose else ∅
  have hPick_sub : ∀ y ∈ U, Pick y ⊆ Avail y := fun y hy => by
    dsimp only [Pick]; rw [dif_pos hy]; exact (Finset.exists_subset_card_eq (ht_le_Avail y hy)).choose_spec.1
  have hPick_card : ∀ y ∈ U, (Pick y).card = t := fun y hy => by
    dsimp only [Pick]; rw [dif_pos hy]; exact (Finset.exists_subset_card_eq (ht_le_Avail y hy)).choose_spec.2
  let B_aux : Finset (Fin n × Fin k) := U.biUnion (fun y => (Pick y).image (fun c => (y, c)))
  have hBaux_mem : ∀ p : Fin n × Fin k, p ∈ B_aux ↔ p.1 ∈ U ∧ p.2 ∈ Pick p.1 := by
    intro ⟨y, c⟩
    simp only [B_aux, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨y', hy', c', hc', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨hy', hc'⟩
    · rintro ⟨hy, hc⟩
      exact ⟨y, hy, c, hc, rfl⟩
  have hBaux_degL : ∀ y : Fin n, (B_aux.filter (fun p => p.1 = y)).card ≤ B₀.card := by
    intro y
    by_cases hy : y ∈ U
    · have heq : B_aux.filter (fun p => p.1 = y) = (Pick y).image (fun c => (y, c)) := by
        ext ⟨y', c⟩; simp only [Finset.mem_filter, hBaux_mem, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, hc⟩, rfl⟩; exact ⟨c, hc, rfl⟩
        · rintro ⟨c', hc', hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hy, hc'⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hPick_card y hy]
      exact ht_le_b0
    · have hemp : B_aux.filter (fun p => p.1 = y) = ∅ := by
        ext p; simp only [Finset.mem_filter, hBaux_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, _⟩, rfl⟩; exact hy h1
      rw [hemp]; simp
  have hBaux_degR : ∀ c : Fin k, (B_aux.filter (fun p => p.2 = c)).card ≤ B₀.card := by
    intro c
    calc (B_aux.filter (fun p => p.2 = c)).card
        = ((B_aux.filter (fun p => p.2 = c)).image Prod.fst).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hBaux_mem p).mp (Finset.mem_filter.mp hp).1).1)
      _ ≤ B₀.card := hU_le_b0
  have hBaux_card : B_aux.card = u * t := by
    have hpw : (U : Set (Fin n)).PairwiseDisjoint (fun y => (Pick y).image (fun c => (y, c))) := by
      intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj h2').1.symm
    rw [Finset.card_biUnion hpw]
    calc ∑ y ∈ U, ((Pick y).image (fun c => (y, c))).card
        = ∑ y ∈ U, (Pick y).card := Finset.sum_congr rfl fun y _ =>
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      _ = ∑ _y ∈ U, t := Finset.sum_congr rfl fun y hy => hPick_card y hy
      _ = u * t := by rw [Finset.sum_const, smul_eq_mul]
  -- Apply De Werra's equitable bipartite edge-coloring to B_aux with D = B₀.card
  obtain ⟨φ, hφL, hφR, hφeq⟩ := equitable_bipartite_edge_coloring B_aux B₀.card hBaux_degL hBaux_degR
  let eB : Fin B₀.card ≃ B₀ := (B₀.equivFin).symm
  -- Define matching M c ⊆ G for each color c : Fin k
  let M : Fin k → Finset (Fin n × Fin n) := fun c =>
    (B_aux.filter (fun p => p.2 = c)).attach.image
      (fun p => ((eB (φ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)).1, p.1.1))
  have hM_sub_G : ∀ c : Fin k, M c ⊆ G := by
    intro c e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    have hpU : p.1.1 ∈ U := ((hBaux_mem p.1).mp (Finset.mem_filter.mp p.2).1).1
    have hxB0 : (eB (φ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)).1 ∈ B₀ := (eB _).2
    exact hB0_in_G _ hxB0 _ hpU
  have hM_match : ∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    intro c e₁ he₁ e₂ he₂ hne
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hp12 : p₁.1 ≠ p₂.1 := fun h => hne (by
      have : p₁ = p₂ := Subtype.ext h
      subst this; rfl)
    have hpc1 : p₁.1.2 = c := (Finset.mem_filter.mp p₁.2).2
    have hpc2 : p₂.1.2 = c := (Finset.mem_filter.mp p₂.2).2
    refine ⟨?_, ?_⟩
    · intro hx
      have heB : eB (φ ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩) =
          eB (φ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩) := Subtype.ext hx
      have hφeq' := eB.injective heB
      exact hφR ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩
        (fun h => hp12 (Subtype.mk.inj h)) (hpc1.trans hpc2.symm) hφeq'
    · intro hy
      exact hp12 (Prod.ext hy (hpc1.trans hpc2.symm))
  have hM_avoid : ∀ c : Fin k, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c := by
    intro c e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    have hpB := (Finset.mem_filter.mp p.2).1
    have hpc : p.1.2 = c := (Finset.mem_filter.mp p.2).2
    have hmem := (hBaux_mem p.1).mp hpB
    have hAvail := hPick_sub p.1.1 hmem.1 hmem.2
    refine ⟨hB0_not_Bcov _ (eB _).2 c, ?_⟩
    have hnot : p.1.1 ∉ Ucov p.1.2 := (Finset.mem_filter.mp hAvail).2
    rwa [hpc] at hnot
  have hM_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂) := by
    intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp h2
    have hy : p₂.1.1 = p₁.1.1 := (Prod.mk.inj heq).2
    have hx : (eB (φ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩)).1 =
        (eB (φ ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩)).1 := (Prod.mk.inj heq).1
    have hφeq' := eB.injective (Subtype.ext hx)
    have hpne : p₂.1 ≠ p₁.1 := fun h => by
      have hc1 := (Finset.mem_filter.mp p₁.2).2
      have hc2 := (Finset.mem_filter.mp p₂.2).2
      exact hne (hc1.symm.trans ((congrArg Prod.snd h).symm.trans hc2))
    exact hφL ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩ ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩
      (fun h => hpne (Subtype.mk.inj h)) hy hφeq'
  -- Leftover bipartite graph G' = G \ (⋃ c, M c)
  let M_all : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ M_all
  have hMall_sub_G : M_all ⊆ G := Finset.biUnion_subset.mpr fun c _ => hM_sub_G c
  -- Degree bound in G' on the left (x ∈ b)
  have hG'_degL : ∀ x : Fin n, (G'.filter (fun p => p.1 = x)).card ≤ F := by
    intro x
    by_cases hxb : x ∈ b
    · by_cases hxB0 : x ∈ B₀
      · -- x ∈ B₀: count M_all edges incident to x via De Werra's equitable bound
        let γ : Fin B₀.card := B₀.equivFin ⟨x, hxB0⟩
        have hM_x_ge : (B_aux.card) / B₀.card ≤ (M_all.filter (fun p => p.1 = x)).card := by
          let Eγ : Finset B_aux := Finset.univ.filter (fun e : B_aux => φ e = γ)
          have hge_div : B_aux.card / B₀.card ≤ Eγ.card := by
            have := equitable_card_ge_div φ hb0_pos hφeq γ
            rwa [Fintype.card_coe] at this
          have hcard_inj : Eγ.card ≤ (M_all.filter (fun p => p.1 = x)).card := by
            let f : B_aux → Fin n × Fin n := fun e => (x, e.1.1)
            have hf_maps : ∀ e ∈ Eγ, f e ∈ M_all.filter (fun p => p.1 = x) := by
              intro e he
              have hφe : φ e = γ := (Finset.mem_filter.mp he).2
              have heBγ : (eB γ).1 = x := by
                dsimp only [eB, γ]; simp
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1.2, Finset.mem_univ _, ?_⟩, rfl⟩
              refine Finset.mem_image.mpr ⟨⟨e.1, Finset.mem_filter.mpr ⟨e.2, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
              exact Prod.ext (by rw [show φ ⟨e.1, e.2⟩ = γ from hφe, heBγ]) rfl
            have hf_inj : Set.InjOn f (Eγ : Set B_aux) := by
              intro e₁ h₁ e₂ h₂ heq
              have hy : e₁.1.1 = e₂.1.1 := (Prod.mk.inj heq).2
              by_contra hne
              exact hφL e₁ e₂ hne hy ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
            rw [← Finset.card_image_of_injOn hf_inj]
            exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
          exact hge_div.trans hcard_inj
        have hsub_x : M_all.filter (fun p => p.1 = x) ⊆ G.filter (fun p => p.1 = x) :=
          Finset.filter_subset_filter _ hMall_sub_G
        rw [show G'.filter (fun p => p.1 = x) = (G.filter (fun p => p.1 = x)) \ (M_all.filter (fun p => p.1 = x)) from
          filter_sdiff_eq G M_all (fun p => p.1 = x), Finset.card_sdiff_of_subset hsub_x]
        have hGx := hG_deg_x x
        -- Show u - F ≤ (u * t) / B₀.card via B₀.card * (u - F) ≤ u * t
        have hdiv_ge : u - F ≤ (u * t) / B₀.card := by
          rw [Nat.le_div_iff_mul_le hb0_pos]
          have hb0_le_b : B₀.card ≤ b.card := Finset.card_le_card (Finset.filter_subset _ _)
          have hu_le : u ≤ B₀.card := hU_le_b0
          by_cases hFu : u ≤ F
          · have : u - F = 0 := by omega
            rw [this, zero_mul]; exact Nat.zero_le _
          · have hmul1 : (u - F) * B₀.card ≤ u * (B₀.card - F) := by
              have h1 : (u - F) * B₀.card + F * B₀.card = u * B₀.card := by
                have : (u - F) + F = u := by omega
                calc (u - F) * B₀.card + F * B₀.card = ((u - F) + F) * B₀.card := by ring
                  _ = u * B₀.card := by rw [this]
              have h2 : u * (B₀.card - F) + u * F = u * B₀.card := by
                have : (B₀.card - F) + F = B₀.card := by omega
                calc u * (B₀.card - F) + u * F = u * ((B₀.card - F) + F) := by ring
                  _ = u * B₀.card := by rw [this]
              have h3 : u * F ≤ F * B₀.card := by
                rw [mul_comm F B₀.card]
                exact Nat.mul_le_mul_right F hu_le
              omega
            have hmul2 : u * (B₀.card - F) ≤ u * t :=
              Nat.mul_le_mul_left u (by dsimp only [t]; omega)
            exact hmul1.trans hmul2
        rw [hBaux_card] at hM_x_ge
        omega
      · -- x ∈ B_act
        have hxAct : x ∈ B_act := Finset.mem_sdiff.mpr ⟨hxb, hxB0⟩
        have hle := Finset.card_le_card (Finset.filter_subset_filter (fun p : Fin n × Fin n => p.1 = x)
          (Finset.sdiff_subset : G' ⊆ G))
        exact hle.trans (hBact_deg x hxAct)
    · have hemp : G'.filter (fun p => p.1 = x) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨h1, _, _⟩, _⟩, rfl⟩; exact hxb h1
      rw [hemp]; simp
  -- Degree bound in G' on the right (y ∈ U)
  have hG'_degR : ∀ y : Fin n, (G'.filter (fun p => p.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · have hM_y_ge : t ≤ (M_all.filter (fun p => p.2 = y)).card := by
        let f : Fin k → Fin n × Fin n := fun c =>
          if h : (y, c) ∈ B_aux then ((eB (φ ⟨(y, c), h⟩)).1, y) else (y, y)
        have hf_maps : ∀ c ∈ Pick y, f c ∈ M_all.filter (fun p => p.2 = y) := by
          intro c hc
          have hmem : (y, c) ∈ B_aux := (hBaux_mem (y, c)).mpr ⟨hyU, hc⟩
          dsimp only [f]; rw [dif_pos hmem]
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨(y, c), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hf_inj : Set.InjOn f (Pick y : Set (Fin k)) := by
          intro c₁ h₁ c₂ h₂ heq
          have hm1 : (y, c₁) ∈ B_aux := (hBaux_mem (y, c₁)).mpr ⟨hyU, h₁⟩
          have hm2 : (y, c₂) ∈ B_aux := (hBaux_mem (y, c₂)).mpr ⟨hyU, h₂⟩
          dsimp only [f] at heq; rw [dif_pos hm1, dif_pos hm2] at heq
          have hφeq' := eB.injective (Subtype.ext (Prod.mk.inj heq).1)
          by_contra hne
          exact hφL ⟨(y, c₁), hm1⟩ ⟨(y, c₂), hm2⟩
            (fun h => hne (Prod.mk.inj (Subtype.mk.inj h)).2) rfl hφeq'
        rw [← hPick_card y hyU, ← Finset.card_image_of_injOn hf_inj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
      have hsub_y : M_all.filter (fun p => p.2 = y) ⊆ G.filter (fun p => p.2 = y) :=
        Finset.filter_subset_filter _ hMall_sub_G
      rw [show G'.filter (fun p => p.2 = y) = (G.filter (fun p => p.2 = y)) \ (M_all.filter (fun p => p.2 = y)) from
        filter_sdiff_eq G M_all (fun p => p.2 = y), Finset.card_sdiff_of_subset hsub_y]
      have hGy := hG_deg_y y hyU
      dsimp only [t] at hM_y_ge
      omega
    · have hemp : G'.filter (fun p => p.2 = y) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨_, h2, _⟩, _⟩, rfl⟩; exact hyU h2
      rw [hemp]; simp
  exact assemble_b_coloring L b hb hsize hlin I₀ _hI₀_sub hI₀_disj_b hI₀_pw cU hcU_prop hkn M
    hM_sub_G hM_match hM_avoid hM_disj hG'_degL hG'_degR

end E19LargeNDeWerra

namespace E19LargeNSmallOutsidePlus

/- ## Section 1: Bin-packing lemmas and surjective coloring shrinking -/

lemma exists_bin_assign_one {k : ℕ} (m : ℕ) (cap : Fin k → ℕ)
    (hm : m ≤ ∑ c : Fin k, cap c) :
    ∃ f : Fin m → Fin k,
      ∀ c : Fin k, (Finset.univ.filter (fun i : Fin m => f i = c)).card ≤ cap c := by
  induction m generalizing cap with
  | zero =>
    exact ⟨Fin.elim0, fun c => by simp⟩
  | succ m ih =>
    have hex : ∃ c₀ : Fin k, 1 ≤ cap c₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ c : Fin k, cap c = 0 := Finset.sum_eq_zero fun c _ => by have := h c; omega
      omega
    obtain ⟨c₀, hc₀⟩ := hex
    let cap' : Fin k → ℕ := fun c => if c = c₀ then cap c - 1 else cap c
    have hsum' : ∑ c : Fin k, cap' c + 1 = ∑ c : Fin k, cap c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      have hrest : ∑ c ∈ Finset.univ.erase c₀, cap' c = ∑ c ∈ Finset.univ.erase c₀, cap c :=
        Finset.sum_congr rfl fun c hc => by simp [cap', (Finset.mem_erase.mp hc).1]
      rw [hrest]
      simp only [cap', ↓reduceIte]
      omega
    obtain ⟨f', hf'⟩ := ih cap' (by omega)
    let f : Fin (m + 1) → Fin k := Fin.snoc f' c₀
    refine ⟨f, fun c => ?_⟩
    let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => f i = c)
    let S_init : Finset (Fin (m + 1)) := S.erase (Fin.last m)
    have hinit_le : S_init.card ≤ (Finset.univ.filter (fun i : Fin m => f' i = c)).card := by
      let g : Fin m → Fin (m + 1) := Fin.castSucc
      have hsub : S_init ⊆ (Finset.univ.filter (fun i : Fin m => f' i = c)).image g := by
        intro i hi
        have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
        have hfi : f i = c := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        have hlt : i.val < m := by
          have := i.isLt
          have : i.val ≠ m := fun h => hne (Fin.ext h)
          omega
        refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        have heq : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        dsimp only [f] at hfi
        rw [heq, Fin.snoc_castSucc] at hfi
        exact hfi
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hf'c := hf' c
    change S.card ≤ cap c
    by_cases hcc0 : c = c₀
    · subst hcc0
      have hcap' : cap' c = cap c - 1 := by simp [cap']
      have hcardS : S.card ≤ S_init.card + 1 := by
        by_cases hmem : Fin.last m ∈ S
        · have h1 := Finset.card_erase_add_one hmem
          change S_init.card + 1 = S.card at h1; omega
        · have h1 : S_init = S := Finset.erase_eq_of_notMem hmem
          rw [h1]; omega
      omega
    · have hcap' : cap' c = cap c := by simp [cap', hcc0]
      have hnotmem : Fin.last m ∉ S := by
        intro hmem
        have : f (Fin.last m) = c := (Finset.mem_filter.mp hmem).2
        simp [f] at this
        exact hcc0 this.symm
      have h1 : S_init = S := Finset.erase_eq_of_notMem hnotmem
      rw [← h1]
      omega

lemma shrink_cap_to_exact {k : ℕ} (target : ℕ) (cap : Fin k → ℕ)
    (ht : target ≤ ∑ c : Fin k, cap c) :
    ∃ cap' : Fin k → ℕ, (∀ c, cap' c ≤ cap c) ∧ ∑ c : Fin k, cap' c = target := by
  have haux : ∀ d : ℕ, ∀ cap : Fin k → ℕ, ∑ c : Fin k, cap c = target + d →
      ∃ cap' : Fin k → ℕ, (∀ c, cap' c ≤ cap c) ∧ ∑ c : Fin k, cap' c = target := by
    intro d
    induction d with
    | zero =>
      intro cap hsum
      exact ⟨cap, fun _ => le_rfl, by omega⟩
    | succ d ih =>
      intro cap hsum
      have hex : ∃ c₀ : Fin k, 1 ≤ cap c₀ := by
        by_contra h
        push Not at h
        have h0 : ∑ c : Fin k, cap c = 0 := Finset.sum_eq_zero fun c _ => by have := h c; omega
        omega
      obtain ⟨c₀, hc₀⟩ := hex
      let cap1 : Fin k → ℕ := fun c => if c = c₀ then cap c - 1 else cap c
      have hsum1 : ∑ c : Fin k, cap1 c + 1 = ∑ c : Fin k, cap c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
        have hrest : ∑ c ∈ Finset.univ.erase c₀, cap1 c = ∑ c ∈ Finset.univ.erase c₀, cap c :=
          Finset.sum_congr rfl fun c hc => by simp [cap1, (Finset.mem_erase.mp hc).1]
        rw [hrest]
        simp only [cap1, ↓reduceIte]
        omega
      obtain ⟨cap', hle, hsum'⟩ := ih cap1 (by omega)
      refine ⟨cap', fun c => (hle c).trans ?_, hsum'⟩
      dsimp only [cap1]; split_ifs <;> omega
  exact haux ((∑ c : Fin k, cap c) - target) cap (by omega)

lemma exists_bin_assign_two {k : ℕ} (m : ℕ) (cap : Fin k → ℕ)
    (hm : 2 * m ≤ ∑ c : Fin k, cap c)
    (hcap : ∀ c : Fin k, cap c ≤ m) :
    ∃ f₁ f₂ : Fin m → Fin k,
      (∀ i : Fin m, f₁ i ≠ f₂ i) ∧
      (∀ c : Fin k, (Finset.univ.filter (fun i : Fin m => f₁ i = c ∨ f₂ i = c)).card ≤ cap c) := by
  obtain ⟨cap₀, hle₀, hsum₀⟩ := shrink_cap_to_exact (2 * m) cap hm
  suffices h : ∀ (m : ℕ) (cap : Fin k → ℕ), ∑ c : Fin k, cap c = 2 * m → (∀ c, cap c ≤ m) →
      ∃ f₁ f₂ : Fin m → Fin k,
        (∀ i : Fin m, f₁ i ≠ f₂ i) ∧
        (∀ c : Fin k, (Finset.univ.filter (fun i : Fin m => f₁ i = c ∨ f₂ i = c)).card ≤ cap c) by
    obtain ⟨f₁, f₂, hne, hbd⟩ := h m cap₀ hsum₀ (fun c => (hle₀ c).trans (hcap c))
    exact ⟨f₁, f₂, hne, fun c => (hbd c).trans (hle₀ c)⟩
  intro m
  induction m with
  | zero =>
    intro cap _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun c => by simp⟩
  | succ m ih =>
    intro cap hsum hle
    let Top : Finset (Fin k) := Finset.univ.filter (fun c => cap c = m + 1)
    have hTop_le2 : Top.card ≤ 2 := by
      have hmul : Top.card * (m + 1) ≤ ∑ c : Fin k, cap c := by
        calc Top.card * (m + 1) = ∑ _c ∈ Top, (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ c ∈ Top, cap c := Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2.symm
          _ ≤ ∑ c : Fin k, cap c := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have h1 : Top.card * (m + 1) ≤ 2 * (m + 1) := by omega
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hex_pair : ∃ c₁ c₂ : Fin k, c₁ ≠ c₂ ∧ 1 ≤ cap c₁ ∧ 1 ≤ cap c₂ ∧
        ∀ c : Fin k, c ≠ c₁ → c ≠ c₂ → cap c ≤ m := by
      by_cases h2 : Top.card = 2
      · obtain ⟨c₁, c₂, hne, hTeq⟩ := Finset.card_eq_two.mp h2
        have h1 : cap c₁ = m + 1 := (Finset.mem_filter.mp (show c₁ ∈ Top from hTeq ▸ Finset.mem_insert_self c₁ {c₂})).2
        have h2' : cap c₂ = m + 1 := (Finset.mem_filter.mp (show c₂ ∈ Top from hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).2
        refine ⟨c₁, c₂, hne, by omega, by omega, fun c hnc1 hnc2 => ?_⟩
        have hc_nT : c ∉ Top := by rw [hTeq]; simp [hnc1, hnc2]
        have : cap c ≠ m + 1 := fun h => hc_nT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := hle c; omega
      · by_cases h1 : Top.card = 1
        · obtain ⟨c₁, hTeq⟩ := Finset.card_eq_one.mp h1
          have hc1 : cap c₁ = m + 1 := (Finset.mem_filter.mp (show c₁ ∈ Top from hTeq ▸ Finset.mem_singleton_self c₁)).2
          have hsum_er : ∑ c ∈ Finset.univ.erase c₁, cap c = m + 1 := by
            have := Finset.add_sum_erase Finset.univ cap (Finset.mem_univ c₁)
            omega
          have hex2 : ∃ c₂ ∈ Finset.univ.erase c₁, 1 ≤ cap c₂ := by
            by_contra h
            push Not at h
            have h0 : ∑ c ∈ Finset.univ.erase c₁, cap c = 0 :=
              Finset.sum_eq_zero fun c hc => by have := h c hc; omega
            omega
          obtain ⟨c₂, hc2_mem, hc2⟩ := hex2
          have hne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc2_mem).1.symm
          refine ⟨c₁, c₂, hne, by omega, hc2, fun c hnc1 _ => ?_⟩
          have hc_nT : c ∉ Top := by rw [hTeq]; simp [hnc1]
          have : cap c ≠ m + 1 := fun h => hc_nT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have := hle c; omega
        · have h0 : Top.card = 0 := by omega
          have hTop_emp : Top = ∅ := Finset.card_eq_zero.mp h0
          have hall_le_m : ∀ c : Fin k, cap c ≤ m := by
            intro c
            have : c ∉ Top := by rw [hTop_emp]; exact Finset.notMem_empty _
            have hne : cap c ≠ m + 1 := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have := hle c; omega
          have hex1 : ∃ c₁ : Fin k, 1 ≤ cap c₁ := by
            by_contra h; push Not at h
            have : ∑ c : Fin k, cap c = 0 := Finset.sum_eq_zero fun c _ => by have := h c; omega
            omega
          obtain ⟨c₁, hc1⟩ := hex1
          have hsum_er : 1 ≤ ∑ c ∈ Finset.univ.erase c₁, cap c := by
            have := Finset.add_sum_erase Finset.univ cap (Finset.mem_univ c₁)
            have := hall_le_m c₁
            omega
          have hex2 : ∃ c₂ ∈ Finset.univ.erase c₁, 1 ≤ cap c₂ := by
            by_contra h; push Not at h
            have : ∑ c ∈ Finset.univ.erase c₁, cap c = 0 :=
              Finset.sum_eq_zero fun c hc => by have := h c hc; omega
            omega
          obtain ⟨c₂, hc2_mem, hc2⟩ := hex2
          exact ⟨c₁, c₂, (Finset.mem_erase.mp hc2_mem).1.symm, hc1, hc2, fun c _ _ => hall_le_m c⟩
    obtain ⟨c₁, c₂, hne12, hc1, hc2, hrest_le⟩ := hex_pair
    let cap' : Fin k → ℕ := fun c => if c = c₁ ∨ c = c₂ then cap c - 1 else cap c
    have hsum' : ∑ c : Fin k, cap' c = 2 * m := by
      have hc2_mem : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
      have h1 : ∑ c : Fin k, cap' c =
          cap' c₁ + cap' c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap' c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
          ← Finset.add_sum_erase _ _ hc2_mem]
        ring
      have h2 : ∑ c : Fin k, cap c =
          cap c₁ + cap c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
          ← Finset.add_sum_erase _ _ hc2_mem]
        ring
      have hrest : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap' c =
          ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap c := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hnc2 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
        have hnc1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [cap', hnc1, hnc2]
      rw [h1, hrest]
      simp only [cap', true_or, or_true, ↓reduceIte]
      omega
    have hle' : ∀ c : Fin k, cap' c ≤ m := by
      intro c
      dsimp only [cap']
      by_cases h : c = c₁ ∨ c = c₂
      · rw [if_pos h]; have := hle c; omega
      · rw [if_neg h]; push Not at h; exact hrest_le c h.1 h.2
    obtain ⟨f₁', f₂', hne', hbd'⟩ := ih cap' hsum' hle'
    let f₁ : Fin (m + 1) → Fin k := Fin.snoc f₁' c₁
    let f₂ : Fin (m + 1) → Fin k := Fin.snoc f₂' c₂
    refine ⟨f₁, f₂, fun i => ?_, fun c => ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa [f₁, f₂] using hne12
      · intro j; simpa [f₁, f₂] using hne' j
    · let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => f₁ i = c ∨ f₂ i = c)
      let S_init : Finset (Fin (m + 1)) := S.erase (Fin.last m)
      have hinit_le : S_init.card ≤ (Finset.univ.filter (fun i : Fin m => f₁' i = c ∨ f₂' i = c)).card := by
        have hsub : S_init ⊆ (Finset.univ.filter (fun i : Fin m => f₁' i = c ∨ f₂' i = c)).image Fin.castSucc := by
          intro i hi
          have hne_last : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
          have hfi : f₁ i = c ∨ f₂ i = c := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hlt : i.val < m := by
            have := i.isLt; have : i.val ≠ m := fun h => hne_last (Fin.ext h); omega
          refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          have heq : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
          dsimp only [f₁, f₂] at hfi
          rw [heq, Fin.snoc_castSucc, Fin.snoc_castSucc] at hfi
          exact hfi
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hbd'c := hbd' c
      change S.card ≤ cap c
      by_cases h : c = c₁ ∨ c = c₂
      · have hcap' : cap' c = cap c - 1 := by simp [cap', h]
        have hcardS : S.card ≤ S_init.card + 1 := by
          by_cases hmem : Fin.last m ∈ S
          · have h1 := Finset.card_erase_add_one hmem
            change S_init.card + 1 = S.card at h1; omega
          · have h1 : S_init = S := Finset.erase_eq_of_notMem hmem
            rw [h1]; omega
        rcases h with rfl | rfl <;> omega
      · have hcap' : cap' c = cap c := by simp [cap', h]
        push Not at h
        have hnotmem : Fin.last m ∉ S := by
          intro hmem
          have hfi := (Finset.mem_filter.mp hmem).2
          simp [f₁, f₂] at hfi
          rcases hfi with h1 | h2
          · exact h.1 h1.symm
          · exact h.2 h2.symm
        have h1 : S_init = S := Finset.erase_eq_of_notMem hnotmem
        rw [← h1]
        omega

lemma shrink_to_surjective {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (r : α → α → Prop) (c : α → Fin k)
    (hc : ∀ x y : α, x ≠ y → r x y → c x ≠ c y) :
    ∃ (k' : ℕ) (c' : α → Fin k'), k' ≤ k ∧
      (∀ x y : α, x ≠ y → r x y → c' x ≠ c' y) ∧
      (∀ γ : Fin k', ∃ x : α, c' x = γ) := by
  let img : Finset (Fin k) := Finset.univ.image c
  let e : img ≃ Fin img.card := img.equivFin
  refine ⟨img.card, fun x => e ⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩, ?_, ?_, ?_⟩
  · calc img.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by simp
  · intro x y hne hrel heq
    have hsub := e.injective heq
    exact hc x y hne hrel (Subtype.mk.inj hsub)
  · intro γ
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (e.symm γ).2
    refine ⟨x, ?_⟩
    have hsub : (⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩ : img) = e.symm γ :=
      Subtype.ext hx
    dsimp only
    rw [hsub, Equiv.apply_symm_apply]

/- ## Section 2: Unified `t`-parameterized matching extraction (`k = |b| + t`, `F = u - 1 - t`) -/

lemma filter_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (A \ B).filter P = A.filter P \ B.filter P := by
  ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto

set_option maxHeartbeats 800000 in
/-- Unified Stage 1 + Stage 2 matching extraction for `k = b.card + t`, `F = u - 1 - t`. -/
theorem exists_matchings_bzero_assign {n k t : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (_hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hk : k = b.card + t)
    (htu : t + 1 ≤ (Finset.univ \ b).card)
    (X : Fin k → Finset (Fin n))
    (hX_sub : ∀ c : Fin k, X c ⊆ b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a))
    (hX_cap : ∀ c : Fin k, (X c).card ≤
      ((Finset.univ \ b) \ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card - t)
    (hX_cov : ∀ x ∈ b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a),
      t + 1 ≤ (Finset.univ.filter (fun c : Fin k => x ∈ X c)).card)
    (hUB_gap : ∀ c : Fin k,
      ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b)).card) + t ≤
      (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card)
    (hBact_deg : ∀ x ∈ b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a)),
      (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) :
    ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) ∧
      (∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c : Fin k, ∀ e ∈ M c,
        e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
        e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))) ∧
      (∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) ∧
      (∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.2 = y)).card ≤ n - 1 - k) := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  let F : ℕ := n - 1 - k
  let B₀ : Finset (Fin n) := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hF_eq : F = u - 1 - t := by dsimp only [F]; omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  have hB0_in_G : ∀ x ∈ B₀, ∀ y ∈ U, (x, y) ∈ G := by
    intro x hxB0 y hyU
    have hxb : x ∈ b := (Finset.mem_filter.mp hxB0).1
    have hx_nLU' : ∀ a ∈ LU', x ∉ a := (Finset.mem_filter.mp hxB0).2
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
    have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
    have he_nLU : e ∉ LU := by
      intro heLU
      have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
      exact hx_nLU' e (Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩) hxe
    obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb he_nLU
    have hxx' : x = x' := by
      have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x hxb y' hy'U)
    have hyy' : y = y' := by
      have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
    exact (hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩
  have hB0_not_Bcov : ∀ x ∈ B₀, ∀ c : Fin k, x ∉ Bcov c := by
    intro x hxB0 c hxBcov
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxBcov
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp haC
    exact (Finset.mem_filter.mp hxB0).2 A.1 A.2 (Finset.mem_inter.mp hxa).1
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).2.1)
  -- Ty and Sy degrees and exact G-degree at y ∈ U
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    have hcard_er : (U.erase y).card = u - 1 := Finset.card_erase_of_mem hyU
    rw [← hcard_er]
    have hpw : ((Ty y ∪ Sy y : Finset _) : Set _).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
      intro a₁ h₁ a₂ h₂ hne
      have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁ with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂ with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have ha1L : a₁ ∈ L := by
        rcases Finset.mem_union.mp h₁ with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp h₂ with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
        have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin a₁ ha1L a₂ ha2L hne; omega
    calc (Ty y ∪ Sy y).card = ∑ _a ∈ Ty y ∪ Sy y, 1 := by simp
      _ ≤ ∑ a ∈ Ty y ∪ Sy y, ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
          have haLU' : a ∈ LU' ∧ y ∈ a := by
            rcases Finset.mem_union.mp ha with h | h <;>
              exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩)]; omega
      _ = ((Ty y ∪ Sy y).biUnion (fun a => (a ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card + (Ty y).card = b.card := by
    intro y hyU
    let badX := b.filter (fun x => (x, y) ∉ G)
    let goodX := b.filter (fun x => (x, y) ∈ G)
    have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
    have hgood_eq : goodX.card = (G.filter (fun p => p.2 = y)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      congr 1; ext ⟨x, y'⟩
      simp only [goodX, Finset.mem_image, Finset.mem_filter, hG_mem]
      constructor
      · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
      · rintro ⟨⟨hx', _, hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hyU, hL⟩, rfl⟩
    have hbad_eq : badX.card = (Ty y).card := by
      have hex_line : ∀ x ∈ badX, ∃ a ∈ Ty y, x ∈ a := by
        intro x hx
        have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
        have hnotG : (x, y) ∉ G := (Finset.mem_filter.mp hx).2
        obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
        have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
        have heLU : e ∈ LU := by
          by_contra hnotLU
          obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb hnotLU
          have hxx' : x = x' := by
            have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right (hne_of_bU x hxb y' hy'U)
          have hyy' : y = y' := by
            have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
          exact hnotG ((hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩)
        have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx; dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have hx1b : x₁ ∈ b := (Finset.mem_filter.mp hx₁).1
        have hx2b : x₂ ∈ b := (Finset.mem_filter.mp hx₂).1
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha1.2, hx1b⟩
          · exact Finset.mem_inter.mpr ⟨heq ▸ ha2.2, hx2b⟩
        have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have := hlin a haL b hb hab; omega
      · intro a ha
        obtain ⟨haLU', hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL : ({x, y} : Finset (Fin n)) ∈ L := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
            have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have := Finset.card_le_card (Finset.insert_subset hxa (Finset.inter_subset_left : a ∩ U ⊆ a))
            rw [Finset.card_insert_of_notMem hx_nU] at this; omega
          have hne : a ≠ {x, y} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb y hyU)] at ha_card; omega
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ {x, y} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
          have h2le : 2 ≤ (a ∩ {x, y}).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
          have := hlin a haL {x, y} hpairL hne; omega
        refine ⟨x, hx_bad, ?_⟩
        dsimp only [toLine]; rw [dif_pos hx_bad]
        set a' := (hex_line x hx_bad).choose
        have ha'1 := (hex_line x hx_bad).choose_spec
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha'1.1).1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
        by_contra hne
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a' ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha'1.2, hxa⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha'1.1).2.1, hya⟩
        have h2le : 2 ≤ (a' ∩ a).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
        have := hlin a' ha'L a haL hne; omega
    change goodX.card + badX.card = b.card at hpart
    omega
  -- Inductive extraction of M : Fin k → Finset (Fin n × Fin n)
  let needU : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (needU y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) ∧
      (∀ x ∈ B₀, min (t + 1) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)).card) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, fun _ _ => by simp, fun _ _ => by simp⟩
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneedU, hMneedB⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedU : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let matchedB : Fin n → ℕ := fun x =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)).card
      -- Stage 1: match NeedX = {x ∈ X c₀ | matchedB x < t + 1} into U \ Ucov c₀
      let NeedX : Finset (Fin n) := (X c₀).filter (fun x => matchedB x < t + 1)
      have hex_M1 : ∀ W ⊆ NeedX, ∃ M₁ : Finset (Fin n × Fin n),
          M₁ ⊆ G ∧ Disjoint M₁ prevE ∧
          (∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₁, e.1 ∈ W ∧ e.2 ∈ U \ Ucov c₀) ∧
          (∀ x ∈ W, ∃ y, (x, y) ∈ M₁) ∧ M₁.card = W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
        | @insert x W hxW ihW =>
          intro hsub
          have hxNeed : x ∈ NeedX := hsub (Finset.mem_insert_self x W)
          have hWsub : W ⊆ NeedX := (Finset.subset_insert x W).trans hsub
          obtain ⟨M₁', hM1G, hM1prev, hM1match, hM1dom, hM1cov, hM1card⟩ := ihW hWsub
          have hxXc0 : x ∈ X c₀ := (Finset.mem_filter.mp hxNeed).1
          have hxB0 : x ∈ B₀ := hX_sub c₀ hxXc0
          have hxlt : matchedB x < t + 1 := (Finset.mem_filter.mp hxNeed).2
          let usedPrevY : Finset (Fin n) := (prevE.filter (fun p => p.1 = x)).image Prod.snd
          let usedCurY : Finset (Fin n) := M₁'.image Prod.snd
          let ForbY : Finset (Fin n) := usedPrevY ∪ usedCurY
          have hPrevY_le : usedPrevY.card ≤ matchedB x := by
            have hsubP : prevE.filter (fun p => p.1 = x) ⊆
                (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)).attach.image
                  (fun c => (x, ((Finset.mem_filter.mp c.2).2.2).choose)) := by
              intro ⟨x', y'⟩ hp
              obtain ⟨hpE, rfl⟩ := Finset.mem_filter.mp hp
              obtain ⟨c, hcprev, hpc⟩ := Finset.mem_biUnion.mp hpE
              have hclt : c.val < j := (Finset.mem_filter.mp hcprev).2
              have hcmem : c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x', y) ∈ M c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclt, y', hpc⟩
              refine Finset.mem_image.mpr ⟨⟨c, hcmem⟩, Finset.mem_attach _ _, ?_⟩
              have hspec := ((Finset.mem_filter.mp hcmem).2.2).choose_spec
              have hy_eq : ((Finset.mem_filter.mp hcmem).2.2).choose = y' := by
                by_contra hne
                exact (hMmatch c _ hspec _ hpc (fun h => hne (Prod.mk.inj h).2)).1 rfl
              exact Prod.ext rfl hy_eq
            exact Finset.card_image_le.trans
              ((Finset.card_le_card hsubP).trans (Finset.card_image_le.trans (by rw [Finset.card_attach])))
          have hCurY_le : usedCurY.card ≤ (X c₀).card - 1 := by
            have hW_er : W ⊆ (X c₀).erase x := fun w hw =>
              Finset.mem_erase.mpr ⟨fun h => hxW (h ▸ hw), (Finset.mem_filter.mp (hWsub hw)).1⟩
            have hle := Finset.card_le_card hW_er
            rw [Finset.card_erase_of_mem hxXc0] at hle
            exact Finset.card_image_le.trans (hM1card ▸ hle)
          have hForb_lt : ForbY.card < (U \ Ucov c₀).card := by
            have hcap := hX_cap c₀
            change (X c₀).card ≤ (U \ Ucov c₀).card - t at hcap
            have hXpos : 1 ≤ (X c₀).card := Finset.card_pos.mpr ⟨x, hxXc0⟩
            have hu_le : ForbY.card ≤ usedPrevY.card + usedCurY.card := Finset.card_union_le _ _
            omega
          have hdiff_pos : 0 < ((U \ Ucov c₀) \ ForbY).card := by
            have h1 := Finset.card_sdiff_add_card_inter (U \ Ucov c₀) ForbY
            have h2 : ((U \ Ucov c₀) ∩ ForbY).card ≤ ForbY.card := Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff_pos
          have hyFree : y ∈ U \ Ucov c₀ := (Finset.mem_sdiff.mp hy).1
          have hy_nForb : y ∉ ForbY := (Finset.mem_sdiff.mp hy).2
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyFree).1
          have hxyG : (x, y) ∈ G := hB0_in_G x hxB0 y hyU
          have hxy_nPrev : (x, y) ∉ prevE := fun h =>
            hy_nForb (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))
          have hxy_nM1 : (x, y) ∉ M₁' := fun h =>
            hy_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩))
          refine ⟨insert (x, y) M₁', Finset.insert_subset hxyG hM1G,
            Finset.disjoint_insert_left.mpr ⟨hxy_nPrev, hM1prev⟩, ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h1' <;> rcases Finset.mem_insert.mp h₂ with rfl | h2'
            · exact (hne rfl).elim
            · exact ⟨fun h => by dsimp only at h; exact hxW (h ▸ (hM1dom e₂ h2').1),
                fun h => hy_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂, h2', h.symm⟩))⟩
            · exact ⟨fun h => by dsimp only at h; exact hxW (h.symm ▸ (hM1dom e₁ h1').1),
                fun h => hy_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₁, h1', h⟩))⟩
            · exact hM1match e₁ h1' e₂ h2' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨Finset.mem_insert_self x W, hyFree⟩
            · exact ⟨Finset.mem_insert_of_mem (hM1dom e he').1, (hM1dom e he').2⟩
          · intro x' hx'
            rcases Finset.mem_insert.mp hx' with rfl | hx'W
            · exact ⟨y, Finset.mem_insert_self _ _⟩
            · obtain ⟨y', hy'⟩ := hM1cov x' hx'W
              exact ⟨y', Finset.mem_insert_of_mem hy'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM1, Finset.card_insert_of_notMem hxW, hM1card]
      obtain ⟨M₁, hM1G, hM1prev, hM1match, hM1dom, hM1cov, hM1card⟩ := hex_M1 NeedX (Finset.Subset.refl _)
      -- Stage 2: extend M₁ to cover NeedY = {y ∈ (U \ Ucov c₀) \ U₁ | matchedU y < needU y}
      let U₁ : Finset (Fin n) := M₁.image Prod.snd
      have hU1_sub : U₁ ⊆ U \ Ucov c₀ := fun y hy => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy; exact (hM1dom e he).2
      have hU1_card : U₁.card = M₁.card := Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq => by
        by_contra hne; exact (hM1match e₁ h₁ e₂ h₂ hne).2 heq
      let NeedY : Finset (Fin n) := ((U \ Ucov c₀) \ U₁).filter (fun y => matchedU y < needU y)
      have hex_M0 : ∀ W ⊆ NeedY, ∃ M₀ : Finset (Fin n × Fin n),
          M₁ ⊆ M₀ ∧ M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₀, e.1 ∉ Bcov c₀ ∧ e.2 ∈ U₁ ∪ W) ∧
          (∀ y ∈ W, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = M₁.card + W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          refine ⟨M₁, Finset.Subset.refl _, hM1G, hM1prev, hM1match, fun e he => ?_,
            fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
          have hxB0 : e.1 ∈ B₀ := hX_sub c₀ (Finset.mem_filter.mp (hM1dom e he).1).1
          exact ⟨hB0_not_Bcov e.1 hxB0 c₀, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)⟩
        | @insert y W hyW ihW =>
          intro hsub
          have hyNeed : y ∈ NeedY := hsub (Finset.mem_insert_self y W)
          have hWsub : W ⊆ NeedY := (Finset.subset_insert y W).trans hsub
          obtain ⟨M₀', hM1sub, hM0G, hM0prev, hM0match, hM0dom, hM0cov, hM0card⟩ := ihW hWsub
          have hyFree : y ∈ U \ Ucov c₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyNeed).1).1
          have hy_nU1 : y ∉ U₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyNeed).1).2
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyFree).1
          have hylt : matchedU y < needU y := (Finset.mem_filter.mp hyNeed).2
          let badX : Finset (Fin n) := b.filter (fun x => (x, y) ∉ G)
          let usedPrevX : Finset (Fin n) := (prevE.filter (fun p => p.2 = y)).image Prod.fst
          let usedCurX : Finset (Fin n) := M₀'.image Prod.fst
          let ForbX : Finset (Fin n) := badX ∪ usedPrevX ∪ Bcov c₀ ∪ usedCurX
          have hbadX_card : badX.card = (Ty y).card := by
            have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
            have hgood : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
              rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
              congr 1; ext ⟨x, y'⟩
              simp only [Finset.mem_image, Finset.mem_filter, hG_mem]
              constructor
              · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
              · rintro ⟨⟨hx', _, hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hyU, hL⟩, rfl⟩
            have hGy := hG_deg_y y hyU
            change (b.filter (fun x => (x, y) ∈ G)).card + badX.card = b.card at hpart
            omega
          have hPrevX_le : usedPrevX.card ≤ matchedU y := by
            have hsubP : prevE.filter (fun p => p.2 = y) ⊆
                (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).attach.image
                  (fun c => (((Finset.mem_filter.mp c.2).2.2).choose, y)) := by
              intro ⟨x', y'⟩ hp
              obtain ⟨hpE, rfl⟩ := Finset.mem_filter.mp hp
              obtain ⟨c, hcprev, hpc⟩ := Finset.mem_biUnion.mp hpE
              have hclt : c.val < j := (Finset.mem_filter.mp hcprev).2
              have hcmem : c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y') ∈ M c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclt, x', hpc⟩
              refine Finset.mem_image.mpr ⟨⟨c, hcmem⟩, Finset.mem_attach _ _, ?_⟩
              have hspec := ((Finset.mem_filter.mp hcmem).2.2).choose_spec
              have hx_eq : ((Finset.mem_filter.mp hcmem).2.2).choose = x' := by
                by_contra hne
                exact (hMmatch c _ hspec _ hpc (fun h => hne (Prod.mk.inj h).1)).2 rfl
              exact Prod.ext hx_eq rfl
            exact Finset.card_image_le.trans
              ((Finset.card_le_card hsubP).trans (Finset.card_image_le.trans (by rw [Finset.card_attach])))
          have hCurX_le : usedCurX.card ≤ u - (Ucov c₀).card - 1 := by
            have hUW_disj : Disjoint U₁ W := Finset.disjoint_left.mpr fun z h1 h2 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWsub h2)).1).2 h1
            have hUW_sub : U₁ ∪ W ⊆ (U \ Ucov c₀).erase y := by
              intro z hz
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.mem_erase.mpr ⟨fun h => hy_nU1 (h ▸ h1), hU1_sub h1⟩
              · exact Finset.mem_erase.mpr ⟨fun h => hyW (h ▸ h2),
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWsub h2)).1).1⟩
            have hle := Finset.card_le_card hUW_sub
            rw [Finset.card_union_of_disjoint hUW_disj, hU1_card, Finset.card_erase_of_mem hyFree,
              Finset.card_sdiff_of_subset (hUcov_sub c₀)] at hle
            exact Finset.card_image_le.trans (hM0card ▸ hle)
          have hForb_lt : ForbX.card < b.card := by
            have h1 : ForbX.card ≤ badX.card + usedPrevX.card + (Bcov c₀).card + usedCurX.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have hgap := hUB_gap c₀
            change (Bcov c₀).card + t ≤ (Ucov c₀).card at hgap
            have hUcov_lt : (Ucov c₀).card < u := by
              have hpos := Finset.card_pos.mpr ⟨y, hyFree⟩
              rw [Finset.card_sdiff_of_subset (hUcov_sub c₀)] at hpos
              change 0 < u - (Ucov c₀).card at hpos
              omega
            have hneed_pos : 1 ≤ needU y := by omega
            have htu' : t + 1 ≤ u := htu
            dsimp only [needU] at hylt hneed_pos
            omega
          have hdiff_pos : 0 < (b \ ForbX).card := by
            have h1 := Finset.card_sdiff_add_card_inter b ForbX
            have h2 : (b ∩ ForbX).card ≤ ForbX.card := Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
          have hxb : x ∈ b := (Finset.mem_sdiff.mp hx).1
          have hx_nForb : x ∉ ForbX := (Finset.mem_sdiff.mp hx).2
          have hxyG : (x, y) ∈ G := by
            by_contra hnotG
            exact hx_nForb (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, hnotG⟩))))
          have hxy_nPrev : (x, y) ∉ prevE := fun h =>
            hx_nForb (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))))
          have hx_nBcov : x ∉ Bcov c₀ := fun h =>
            hx_nForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hxy_nM0 : (x, y) ∉ M₀' := fun h =>
            hx_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩))
          refine ⟨insert (x, y) M₀', hM1sub.trans (Finset.subset_insert _ _),
            Finset.insert_subset hxyG hM0G, Finset.disjoint_insert_left.mpr ⟨hxy_nPrev, hM0prev⟩,
            ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h1' <;> rcases Finset.mem_insert.mp h₂ with rfl | h2'
            · exact (hne rfl).elim
            · refine ⟨fun h => hx_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂, h2', h.symm⟩)),
                fun h => ?_⟩
              dsimp only at h
              rcases Finset.mem_union.mp (hM0dom e₂ h2').2 with hU1 | hW
              · exact hy_nU1 (h ▸ hU1)
              · exact hyW (h ▸ hW)
            · refine ⟨fun h => hx_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₁, h1', h⟩)),
                fun h => ?_⟩
              dsimp only at h
              rcases Finset.mem_union.mp (hM0dom e₁ h1').2 with hU1 | hW
              · exact hy_nU1 (h.symm ▸ hU1)
              · exact hyW (h.symm ▸ hW)
            · exact hM0match e₁ h1' e₂ h2' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_nBcov, Finset.mem_union_right _ (Finset.mem_insert_self y W)⟩
            · refine ⟨(hM0dom e he').1, ?_⟩
              rcases Finset.mem_union.mp (hM0dom e he').2 with hU1 | hW
              · exact Finset.mem_union_left _ hU1
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hW)
          · intro y' hy'
            rcases Finset.mem_insert.mp hy' with rfl | hy'W
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM0cov y' hy'W
              exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW, hM0card]; omega
      obtain ⟨M₀, hM1sub, hM0G, hM0prev, hM0match, hM0dom, hM0cov, _⟩ := hex_M0 NeedY (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs; exact hM0G; exact hMG c
      · intro c hcj
        have hne : c ≠ c₀ := fun h => by subst h; dsimp only [c₀] at hcj; omega
        dsimp only [M']; rw [if_neg hne]; exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs; exact hM0match; exact hMmatch c
      · intro c e he
        dsimp only [M'] at he; split_ifs at he with hcc0
        · subst hcc0
          refine ⟨(hM0dom e he).1, ?_⟩
          rcases Finset.mem_union.mp (hM0dom e he).2 with h1 | h2
          · exact (Finset.mem_sdiff.mp (hU1_sub h1)).2
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1 |> Finset.mem_sdiff.mp |>.2
        · exact hMavoid c e he
      · intro c₁ c₂ hne
        dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · simp only [h1, h2, ↓reduceIte]
          by_cases hlt : c₂.val < j
          · exact hM0prev.mono_right (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · simp only [h1, h2, ↓reduceIte]
          by_cases hlt : c₁.val < j
          · exact hM0prev.symm.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · simp only [h1, h2, ↓reduceIte]; exact hMdisj c₁ c₂ hne
      · -- Invariant (6) for y ∈ U
        intro y hyU
        let A_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)
        let A_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c)
        let B_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)
        let B_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)
        have hBsub : B_old ⊆ B_new := by
          intro c hc
          obtain ⟨_, hclt, x, hxM⟩ := Finset.mem_filter.mp hc
          have hcne : c ≠ c₀ := fun h => by subst h; dsimp only [c₀] at hclt; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, x, by simp [M', hcne, hxM]⟩
        have hAsub : A_new ⊆ insert c₀ A_old := by
          intro c hc
          obtain ⟨_, hclt, hyc⟩ := Finset.mem_filter.mp hc
          by_cases hce : c = c₀
          · exact hce ▸ Finset.mem_insert_self _ _
          · have hlt : c.val < j := by
              have : c.val ≠ j := fun h => hce (Fin.ext h); omega
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hyc⟩)
        have hAle : A_new.card ≤ A_old.card + 1 :=
          (Finset.card_le_card hAsub).trans (Finset.card_insert_le _ _)
        have hBge : B_old.card ≤ B_new.card := Finset.card_le_card hBsub
        have hIH := hMneedU y hyU
        change min (needU y) A_old.card ≤ B_old.card at hIH
        change min (needU y) A_new.card ≤ B_new.card
        by_cases hyUcov : y ∈ Ucov c₀
        · have hAeq : A_new = A_old := by
            ext c; simp only [A_new, A_old, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hclt, hyc⟩
              refine ⟨?_, hyc⟩
              have : c.val ≠ j := fun h => by
                have hcc0 : c = c₀ := Fin.ext h
                exact hyc (hcc0 ▸ hyUcov)
              omega
            · rintro ⟨hclt, hyc⟩; exact ⟨by omega, hyc⟩
          rw [hAeq]; omega
        · by_cases hsat : needU y ≤ B_old.card
          · omega
          · have hmatch_c0 : ∃ x, (x, y) ∈ M₀ := by
              by_cases hyU1 : y ∈ U₁
              · obtain ⟨⟨x, y'⟩, heM1, rfl⟩ := Finset.mem_image.mp hyU1
                exact ⟨x, hM1sub heM1⟩
              · exact hM0cov y (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hyU, hyUcov⟩, hyU1⟩, by change B_old.card < needU y; omega⟩)
            have hc0_in : c₀ ∈ B_new := by
              obtain ⟨x, hx⟩ := hmatch_c0
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [c₀]; omega, x, by simp [M', hx]⟩
            have hc0_not : c₀ ∉ B_old := fun h => by
              have := (Finset.mem_filter.mp h).2.1; dsimp only [c₀] at this; omega
            have hBinc : B_old.card + 1 ≤ B_new.card := by
              have hsub2 : insert c₀ B_old ⊆ B_new := Finset.insert_subset hc0_in hBsub
              have := Finset.card_le_card hsub2
              rwa [Finset.card_insert_of_notMem hc0_not] at this
            omega
      · -- Invariant (7) for x ∈ B₀
        intro x hxB0
        let A_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)
        let A_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ x ∈ X c)
        let B_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)
        let B_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ y, (x, y) ∈ M' c)
        have hBsub : B_old ⊆ B_new := by
          intro c hc
          obtain ⟨_, hclt, y, hyM⟩ := Finset.mem_filter.mp hc
          have hcne : c ≠ c₀ := fun h => by subst h; dsimp only [c₀] at hclt; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, y, by simp [M', hcne, hyM]⟩
        have hAsub : A_new ⊆ insert c₀ A_old := by
          intro c hc
          obtain ⟨_, hclt, hxc⟩ := Finset.mem_filter.mp hc
          by_cases hce : c = c₀
          · exact hce ▸ Finset.mem_insert_self _ _
          · have hlt : c.val < j := by
              have : c.val ≠ j := fun h => hce (Fin.ext h); omega
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hxc⟩)
        have hAle : A_new.card ≤ A_old.card + 1 :=
          (Finset.card_le_card hAsub).trans (Finset.card_insert_le _ _)
        have hBge : B_old.card ≤ B_new.card := Finset.card_le_card hBsub
        have hIH := hMneedB x hxB0
        change min (t + 1) A_old.card ≤ B_old.card at hIH
        change min (t + 1) A_new.card ≤ B_new.card
        by_cases hxX : x ∈ X c₀
        · by_cases hsat : t + 1 ≤ B_old.card
          · omega
          · obtain ⟨y, hyM1⟩ := hM1cov x (Finset.mem_filter.mpr ⟨hxX, by change B_old.card < t + 1; omega⟩)
            have hc0_in : c₀ ∈ B_new :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [c₀]; omega, y, by simp [M', hM1sub hyM1]⟩
            have hc0_not : c₀ ∉ B_old := fun h => by
              have := (Finset.mem_filter.mp h).2.1; dsimp only [c₀] at this; omega
            have hBinc : B_old.card + 1 ≤ B_new.card := by
              have hsub2 : insert c₀ B_old ⊆ B_new := Finset.insert_subset hc0_in hBsub
              have := Finset.card_le_card hsub2
              rwa [Finset.card_insert_of_notMem hc0_not] at this
            omega
        · have hAeq : A_new = A_old := by
            ext c; simp only [A_new, A_old, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hclt, hxc⟩
              refine ⟨?_, hxc⟩
              have : c.val ≠ j := fun h => by
                have hcc0 : c = c₀ := Fin.ext h
                exact hxX (hcc0 ▸ hxc)
              omega
            · rintro ⟨hclt, hxc⟩; exact ⟨by omega, hxc⟩
          rw [hAeq]; omega
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneedU, hMneedB⟩ := hex_M k le_rfl
  let M_all := Finset.univ.biUnion M
  let G' := G \ M_all
  have hMall_sub_G : M_all ⊆ G := Finset.biUnion_subset.mpr fun c _ => hMG c
  refine ⟨M, hMG, hMmatch, hMavoid, hMdisj, ?_, ?_⟩
  · -- Left degree in G' ≤ F
    intro x
    by_cases hxb : x ∈ b
    · by_cases hxB0 : x ∈ B₀
      · have hB := hMneedB x hxB0
        have hcovX := hX_cov x hxB0
        have hAeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ x ∈ X c) =
            Finset.univ.filter (fun c : Fin k => x ∈ X c) := by
          ext c; simp
        have hBeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ y, (x, y) ∈ M c) =
            Finset.univ.filter (fun c : Fin k => ∃ y, (x, y) ∈ M c) := by
          ext c; simp
        rw [hAeq, hBeq] at hB
        have hcnt_le : (Finset.univ.filter (fun c : Fin k => ∃ y, (x, y) ∈ M c)).card ≤
            (M_all.filter (fun p => p.1 = x)).card := by
          let S_c := Finset.univ.filter (fun c : Fin k => ∃ y, (x, y) ∈ M c)
          let f : S_c → Fin n × Fin n := fun c => (x, (Finset.mem_filter.mp c.2).2.choose)
          have hf_maps : ∀ c : S_c, f c ∈ M_all.filter (fun p => p.1 = x) := fun c =>
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c.1, Finset.mem_univ _,
              (Finset.mem_filter.mp c.2).2.choose_spec⟩, rfl⟩
          have hf_inj : Function.Injective f := by
            intro c₁ c₂ heq
            have h1 := (Finset.mem_filter.mp c₁.2).2.choose_spec
            have h2 := (Finset.mem_filter.mp c₂.2).2.choose_spec
            have hy : (Finset.mem_filter.mp c₁.2).2.choose = (Finset.mem_filter.mp c₂.2).2.choose :=
              (Prod.mk.inj heq).2
            by_contra hne
            exact Finset.disjoint_left.mp (hMdisj c₁.1 c₂.1 (fun h => hne (Subtype.ext h))) h1 (hy ▸ h2)
          calc S_c.card = Fintype.card S_c := (Fintype.card_coe S_c).symm
            _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
            _ ≤ (M_all.filter (fun p => p.1 = x)).card := Finset.card_le_card (fun p hp => by
                obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp; exact hf_maps c)
        have hsub_x : M_all.filter (fun p => p.1 = x) ⊆ G.filter (fun p => p.1 = x) :=
          Finset.filter_subset_filter _ hMall_sub_G
        rw [show G'.filter (fun p => p.1 = x) = (G.filter (fun p => p.1 = x)) \ (M_all.filter (fun p => p.1 = x)) from
          filter_sdiff_eq G M_all (fun p => p.1 = x), Finset.card_sdiff_of_subset hsub_x]
        have hGx := hG_deg_x x
        change (G.filter (fun p => p.1 = x)).card - (M_all.filter (fun p => p.1 = x)).card ≤ F
        omega
      · have hxAct : x ∈ b \ B₀ := Finset.mem_sdiff.mpr ⟨hxb, hxB0⟩
        exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
          (hBact_deg x hxAct)
    · have hemp : G'.filter (fun p => p.1 = x) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨h1, _, _⟩, _⟩, rfl⟩; exact hxb h1
      change (G'.filter (fun p => p.1 = x)).card ≤ F
      rw [hemp]; simp
  · -- Right degree in G' ≤ F
    intro y
    by_cases hyU : y ∈ U
    · have hU := hMneedU y hyU
      have hAeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c) =
          Finset.univ.filter (fun c : Fin k => y ∉ Ucov c) := by
        ext c; simp
      have hBeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c) =
          Finset.univ.filter (fun c : Fin k => ∃ x, (x, y) ∈ M c) := by
        ext c; simp
      rw [hAeq, hBeq] at hU
      have hneed_le_avail : needU y ≤ (Finset.univ.filter (fun c : Fin k => y ∉ Ucov c)).card := by
        let UsedY := Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (fun c => y ∈ Ucov c)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hUsed_le : UsedY.card ≤ (Ty y).card + (Sy y).card := by
          have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          rw [← Finset.card_union_of_disjoint hdisj_TS]
          have hsub : UsedY ⊆ (Ty y ∪ Sy y).attach.image
              (fun A => cU ⟨A.1, by rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩) := by
            intro c hc
            obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp haC
            have hA_in : A.1 ∈ Ty y ∪ Sy y := by
              by_cases hmeet : (A.1 ∩ b).Nonempty
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, (Finset.mem_inter.mp hya).1, hmeet⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨A.2, (Finset.mem_inter.mp hya).1, Finset.disjoint_iff_inter_eq_empty.mpr
                    (Finset.not_nonempty_iff_eq_empty.mp hmeet)⟩)
            exact Finset.mem_image.mpr ⟨⟨A.1, hA_in⟩, Finset.mem_attach _ _, (Finset.mem_filter.mp hAf).2⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
        have hTS := hTy_add_Sy y hyU
        change UsedY.card + (Finset.univ.filter (fun c : Fin k => y ∉ Ucov c)).card = k at hpart
        dsimp only [needU]; omega
      have hcnt_le : (Finset.univ.filter (fun c : Fin k => ∃ x, (x, y) ∈ M c)).card ≤
          (M_all.filter (fun p => p.2 = y)).card := by
        let S_c := Finset.univ.filter (fun c : Fin k => ∃ x, (x, y) ∈ M c)
        let f : S_c → Fin n × Fin n := fun c => ((Finset.mem_filter.mp c.2).2.choose, y)
        have hf_maps : ∀ c : S_c, f c ∈ M_all.filter (fun p => p.2 = y) := fun c =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c.1, Finset.mem_univ _,
            (Finset.mem_filter.mp c.2).2.choose_spec⟩, rfl⟩
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ heq
          have h1 := (Finset.mem_filter.mp c₁.2).2.choose_spec
          have h2 := (Finset.mem_filter.mp c₂.2).2.choose_spec
          have hx : (Finset.mem_filter.mp c₁.2).2.choose = (Finset.mem_filter.mp c₂.2).2.choose :=
            (Prod.mk.inj heq).1
          by_contra hne
          exact Finset.disjoint_left.mp (hMdisj c₁.1 c₂.1 (fun h => hne (Subtype.ext h))) h1 (hx ▸ h2)
        calc S_c.card = Fintype.card S_c := (Fintype.card_coe S_c).symm
          _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
          _ ≤ (M_all.filter (fun p => p.2 = y)).card := Finset.card_le_card (fun p hp => by
              obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp; exact hf_maps c)
      have hsub_y : M_all.filter (fun p => p.2 = y) ⊆ G.filter (fun p => p.2 = y) :=
        Finset.filter_subset_filter _ hMall_sub_G
      rw [show G'.filter (fun p => p.2 = y) = (G.filter (fun p => p.2 = y)) \ (M_all.filter (fun p => p.2 = y)) from
        filter_sdiff_eq G M_all (fun p => p.2 = y), Finset.card_sdiff_of_subset hsub_y]
      have hGy := hG_deg_y y hyU
      change (G.filter (fun p => p.2 = y)).card - (M_all.filter (fun p => p.2 = y)).card ≤ F
      dsimp only [needU] at hU hneed_le_avail
      omega
    · have hemp : G'.filter (fun p => p.2 = y) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨_, h2, _⟩, _⟩, rfl⟩; exact hyU h2
      change (G'.filter (fun p => p.2 = y)).card ≤ F
      rw [hemp]; simp

/- ## Section 3: Helper bounds on `Ucov`, `Bcov`, and `B_act` degree -/

lemma sum_Ucov_le {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
      (fun a => a ∩ U)).card ≤ U.card * (U.card - 1) := by
  intro U LU'
  have h1 : ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
      (fun a => a ∩ U)).card ≤ ∑ a ∈ LU', (a ∩ U).card := by
    calc ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
            (fun a => a ∩ U)).card
        ≤ ∑ c : Fin k, ∑ a ∈ (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val),
            (a ∩ U).card := Finset.sum_le_sum fun c _ => Finset.card_biUnion_le
      _ = ∑ c : Fin k, ∑ A ∈ LU'.attach.filter (fun A => cU A = c), (A.1 ∩ U).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      _ = ∑ A ∈ LU'.attach, (A.1 ∩ U).card :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ a ∈ LU', (a ∩ U).card := Finset.sum_attach LU' (fun a => (a ∩ U).card)
  have h2 : ∑ a ∈ LU', (a ∩ U).card = ∑ y ∈ U, (LU'.filter (fun a => y ∈ a)).card := by
    calc ∑ a ∈ LU', (a ∩ U).card
        = ∑ a ∈ LU', ∑ y ∈ U, if y ∈ a then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext y; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
      _ = ∑ y ∈ U, ∑ a ∈ LU', if y ∈ a then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ U, (LU'.filter (fun a => y ∈ a)).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
  have h3 : ∀ y ∈ U, (LU'.filter (fun a => y ∈ a)).card ≤ U.card - 1 := by
    intro y hyU
    have hcard_er : (U.erase y).card = U.card - 1 := Finset.card_erase_of_mem hyU
    rw [← hcard_er]
    have hpw : ((LU'.filter (fun a => y ∈ a) : Finset _) : Set _).PairwiseDisjoint
        (fun a => (a ∩ U).erase y) := by
      intro a₁ h₁ a₂ h₂ hne
      have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).1).1).2
      have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1).1).2
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin a₁ ha1L a₂ ha2L hne; omega
    calc (LU'.filter (fun a => y ∈ a)).card
        = ∑ _a ∈ LU'.filter (fun a => y ∈ a), 1 := by simp
      _ ≤ ∑ a ∈ LU'.filter (fun a => y ∈ a), ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
          have h2a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hyU⟩)]; omega
      _ = ((LU'.filter (fun a => y ∈ a)).biUnion (fun a => (a ∩ U).erase y)).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
  calc ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
          (fun a => a ∩ U)).card
      ≤ ∑ y ∈ U, (LU'.filter (fun a => y ∈ a)).card := h2 ▸ h1
    _ ≤ ∑ _y ∈ U, (U.card - 1) := Finset.sum_le_sum h3
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma deg_G_Bact_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    {x : Fin n} (hx : x ∈ b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a))) :
    (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
      (fun p => p.1 = x)).card ≤ (Finset.univ \ b).card - 2 := by
  let U := Finset.univ \ b
  let LU' := ((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)) \ I₀
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hxb : x ∈ b := (Finset.mem_sdiff.mp hx).1
  have hx_not0 : x ∉ b.filter (fun x => ∀ a ∈ LU', x ∉ a) := (Finset.mem_sdiff.mp hx).2
  have hex_a : ∃ a ∈ LU', x ∈ a := by
    by_contra h; push Not at h
    exact hx_not0 (Finset.mem_filter.mpr ⟨hxb, h⟩)
  obtain ⟨a, haLU', hxa⟩ := hex_a
  have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
  have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hsub : (G.filter (fun p => p.1 = x)).image Prod.snd ⊆ U \ (a ∩ U) := by
    intro y hy
    obtain ⟨⟨x', y'⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hpG, rfl⟩ := Finset.mem_filter.mp hp
    have hyU : y' ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
    have hpairL : ({x', y'} : Finset (Fin n)) ∈ L := (Finset.mem_filter.mp hpG).2
    refine Finset.mem_sdiff.mpr ⟨hyU, fun hyaU => ?_⟩
    have hya : y' ∈ a := (Finset.mem_inter.mp hyaU).1
    have hxy' : x' ≠ y' := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
    have ha_card : 3 ≤ a.card := by
      have hx_nU : x' ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
      have := Finset.card_le_card (Finset.insert_subset hxa (Finset.inter_subset_left : a ∩ U ⊆ a))
      rw [Finset.card_insert_of_notMem hx_nU] at this; omega
    have hne : a ≠ {x', y'} := fun h => by rw [h, Finset.card_pair hxy'] at ha_card; omega
    have hsub2 : ({x', y'} : Finset (Fin n)) ⊆ a ∩ {x', y'} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
    have h2le : 2 ≤ (a ∩ {x', y'}).card := (Finset.card_pair hxy').symm ▸ Finset.card_le_card hsub2
    have := hlin a haL {x', y'} hpairL hne; omega
  have hinj : Set.InjOn Prod.snd (G.filter (fun p => p.1 = x) : Set (Fin n × Fin n)) := by
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  calc (G.filter (fun p => p.1 = x)).card
      = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card hsub
    _ = U.card - (a ∩ U).card := Finset.card_sdiff_of_subset Finset.inter_subset_right
    _ ≤ U.card - 2 := by omega

lemma Bcov_add_classC_le_Ucov {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (c : Fin k) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    let cls := LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
    (cls.biUnion (fun a => a ∩ b)).card + cls.card ≤ (cls.biUnion (fun a => a ∩ U)).card := by
  intro U LU' cls
  have hB_le : (cls.biUnion (fun a => a ∩ b)).card ≤ cls.card := by
    calc (cls.biUnion (fun a => a ∩ b)).card
        ≤ ∑ a ∈ cls, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ cls, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = cls.card := by simp
  have hU_ge : 2 * cls.card ≤ (cls.biUnion (fun a => a ∩ U)).card := by
    have hpw : (cls : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
      intro a₁ h₁ a₂ h₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
      have hdisj : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne_int
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h))
          (Finset.nonempty_iff_ne_empty.mpr hne_int)
          ((Finset.mem_filter.mp hA₁).2.trans (Finset.mem_filter.mp hA₂).2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    rw [Finset.card_biUnion hpw]
    calc 2 * cls.card = ∑ _a ∈ cls, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ cls, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  omega

/- ## Section 4: Unconditional `k = |b|` and `k = |b| + 1` matching theorems -/

/-- Matching extraction for `k = |b|` (unconditional for all `1 ≤ u ≤ |b|`). -/
theorem exists_matchings_eq {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hk : k = b.card)
    (hu1 : 1 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card) :
    ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) ∧
      (∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c : Fin k, ∀ e ∈ M c,
        e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
        e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))) ∧
      (∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) ∧
      (∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.2 = y)).card ≤ n - 1 - k) := by
  let U := Finset.univ \ b
  let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
  let B₀ := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let Ucov : Fin k → Finset (Fin n) := fun c =>
    (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ U)
  let cap : Fin k → ℕ := fun c => (U \ Ucov c).card
  have hsum_cap : B₀.card ≤ ∑ c : Fin k, cap c := by
    have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
      obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
    have hadd : ∑ c : Fin k, cap c + ∑ c : Fin k, (Ucov c).card = k * U.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ c : Fin k, (cap c + (Ucov c).card)
          = ∑ _c : Fin k, U.card := Finset.sum_congr rfl fun c _ =>
              Finset.card_sdiff_add_card_eq_card (hUcov_sub c)
        _ = k * U.card := by simp
    have hUsum := sum_Ucov_le L b hlin I₀ cU
    change ∑ c : Fin k, (Ucov c).card ≤ U.card * (U.card - 1) at hUsum
    have hB0_le : B₀.card ≤ b.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hu1' : 1 ≤ U.card := hu1
    have hmul_ineq : b.card + U.card * (U.card - 1) ≤ b.card * U.card := by
      have h1 : U.card * (U.card - 1) ≤ b.card * (U.card - 1) := Nat.mul_le_mul_right _ hub
      have h2 : b.card + b.card * (U.card - 1) = b.card * U.card := by
        cases hU : U.card with
        | zero => omega
        | succ u' => simp only [Nat.add_sub_cancel]; ring
      omega
    have hadd' : ∑ c : Fin k, cap c + ∑ c : Fin k, (Ucov c).card = b.card * U.card := by
      rw [hadd, hk]
    omega
  obtain ⟨assign, hassign⟩ := exists_bin_assign_one B₀.card cap hsum_cap
  let eB : B₀ ≃ Fin B₀.card := B₀.equivFin
  let X : Fin k → Finset (Fin n) := fun c => B₀.attach.filter (fun x => assign (eB x) = c) |>.image Subtype.val
  refine exists_matchings_bzero_assign (t := 0) L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
    cU hcU_prop (by omega) (by omega) X ?_ ?_ ?_ ?_ ?_
  · intro c x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.2
  · intro c
    simp only [Nat.sub_zero]
    calc (X c).card
        = (B₀.attach.filter (fun x => assign (eB x) = c)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
      _ = (Finset.univ.filter (fun i : Fin B₀.card => assign i = c)).card := by
            apply Finset.card_bij (fun x _ => eB x)
            · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
            · intro x₁ _ x₂ _ h; exact eB.injective h
            · intro i hi
              refine ⟨eB.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
              rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2
      _ ≤ cap c := hassign c
  · intro x hxB0
    have hmem : assign (eB ⟨x, hxB0⟩) ∈ Finset.univ.filter (fun c : Fin k => x ∈ X c) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨⟨x, hxB0⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  · intro c
    have := Bcov_add_classC_le_Ucov L b hb hlin I₀ cU hcU_prop c
    omega
  · intro x hxAct
    have hbu : b.card + U.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [U]; omega
    have hdeg := deg_G_Bact_le L b hlin I₀ hxAct
    change _ ≤ U.card - 2 at hdeg
    omega

/-- Matching extraction for `k = |b| + 1` (whenever `cU` is surjective, `3 ≤ u ≤ |b|`, and
`(u - 1) * (u - 1) ≤ (u - 3) * |b|`, which holds for all `u ≥ 7` and `|b| ≥ u + 2`). -/
theorem exists_matchings_plus1 {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hsurj : ∀ c : Fin k, ∃ A, cU A = c)
    (hk : k = b.card + 1)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (_hub : (Finset.univ \ b).card ≤ b.card)
    (hquad : ((Finset.univ \ b).card - 1) * ((Finset.univ \ b).card - 1) ≤
      ((Finset.univ \ b).card - 3) * b.card) :
    ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) ∧
      (∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c : Fin k, ∀ e ∈ M c,
        e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
        e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))) ∧
      (∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) ∧
      (∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.2 = y)).card ≤ n - 1 - k) := by
  let U := Finset.univ \ b
  let u := U.card
  let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
  let B₀ := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let Ucov : Fin k → Finset (Fin n) := fun c =>
    (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ U)
  let cap : Fin k → ℕ := fun c => min ((U \ Ucov c).card - 1) B₀.card
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  have hpointwise : ∀ c : Fin k, u - 1 ≤ ((U \ Ucov c).card - 1) + (Ucov c).card := by
    intro c
    have := Finset.card_sdiff_add_card_eq_card (hUcov_sub c)
    change (U \ Ucov c).card + (Ucov c).card = u at this
    omega
  have hUsum : ∑ c : Fin k, (Ucov c).card ≤ u * (u - 1) := sum_Ucov_le L b hlin I₀ cU
  have hu3' : 3 ≤ u := hu3
  have hub_strict : u + 1 ≤ b.card := by
    have hq : (u - 1) * (u - 1) ≤ (u - 3) * b.card := hquad
    have hu4 : 4 ≤ u := by
      by_contra hlt
      have hu_eq : u = 3 := by omega
      rw [hu_eq] at hq; norm_num at hq
    have hmul : (u - 3) * u < (u - 1) * (u - 1) := by
      rcases Nat.exists_eq_add_of_le hu4 with ⟨m, hm⟩
      rw [hm]
      have h1 : 4 + m - 3 = m + 1 := by omega
      have h2 : 4 + m - 1 = m + 3 := by omega
      rw [h1, h2]
      nlinarith
    have hlt_mul : (u - 3) * u < (u - 3) * b.card := lt_of_lt_of_le hmul hq
    have := Nat.lt_of_mul_lt_mul_left hlt_mul
    omega
  have hsum_cap : 2 * B₀.card ≤ ∑ c : Fin k, cap c := by
    by_cases hm_big : u - 1 ≤ B₀.card
    · have hcap_eq : ∀ c : Fin k, cap c = (U \ Ucov c).card - 1 := fun c => by
        have hle : (U \ Ucov c).card ≤ u := Finset.card_le_card Finset.sdiff_subset
        exact min_eq_left (by omega)
      have hsum_all : (b.card + 1) * (u - 1) ≤ (∑ c : Fin k, cap c) + ∑ c : Fin k, (Ucov c).card := by
        rw [← hk]
        calc k * (u - 1) = ∑ _c : Fin k, (u - 1) := by simp
          _ ≤ ∑ c : Fin k, (cap c + (Ucov c).card) :=
              Finset.sum_le_sum fun c _ => by rw [hcap_eq c]; exact hpointwise c
          _ = (∑ c : Fin k, cap c) + ∑ c : Fin k, (Ucov c).card := Finset.sum_add_distrib
      have hB0_le : B₀.card ≤ b.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hq : (u - 1) * (u - 1) ≤ (u - 3) * b.card := hquad
      have hmul_id : 2 * b.card + u * (u - 1) ≤ (b.card + 1) * (u - 1) := by
        rcases Nat.exists_eq_add_of_le hu3' with ⟨m, hm⟩
        rw [hm] at hq ⊢
        have h1 : 3 + m - 1 = m + 2 := by omega
        have h2 : 3 + m - 3 = m := by omega
        rw [h1] at hq ⊢
        rw [h2] at hq
        nlinarith
      omega
    · -- B₀.card ≤ u - 2
      let High : Finset (Fin k) := Finset.univ.filter (fun c => B₀.card ≤ (U \ Ucov c).card - 1)
      let Low : Finset (Fin k) := Finset.univ \ High
      have hdisj : Disjoint High Low := Finset.disjoint_sdiff
      have hunion : High ∪ Low = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hsum_split : ∑ c : Fin k, cap c = (∑ c ∈ High, cap c) + ∑ c ∈ Low, cap c := by
        rw [← hunion, Finset.sum_union hdisj]
      have hHigh_val : ∑ c ∈ High, cap c = High.card * B₀.card := by
        calc ∑ c ∈ High, cap c = ∑ _c ∈ High, B₀.card :=
              Finset.sum_congr rfl fun c hc => min_eq_right (Finset.mem_filter.mp hc).2
          _ = High.card * B₀.card := by rw [Finset.sum_const, smul_eq_mul]
      by_cases hH2 : 2 ≤ High.card
      · have h1 : 2 * B₀.card ≤ High.card * B₀.card := Nat.mul_le_mul_right _ hH2
        omega
      · have hLow_val : ∑ c ∈ Low, cap c = ∑ c ∈ Low, ((U \ Ucov c).card - 1) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hnotH : c ∉ High := (Finset.mem_sdiff.mp hc).2
          have hlt : (U \ Ucov c).card - 1 < B₀.card := by
            by_contra hge; exact hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          exact min_eq_left (by omega)
        have hLow_lb : Low.card * (u - 1) ≤ (∑ c ∈ Low, cap c) + u * (u - 1) := by
          have h1 : Low.card * (u - 1) ≤ (∑ c ∈ Low, ((U \ Ucov c).card - 1)) + ∑ c ∈ Low, (Ucov c).card := by
            calc Low.card * (u - 1) = ∑ _c ∈ Low, (u - 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ c ∈ Low, (((U \ Ucov c).card - 1) + (Ucov c).card) :=
                  Finset.sum_le_sum fun c _ => hpointwise c
              _ = (∑ c ∈ Low, ((U \ Ucov c).card - 1)) + ∑ c ∈ Low, (Ucov c).card :=
                  Finset.sum_add_distrib
          have h2 : ∑ c ∈ Low, (Ucov c).card ≤ ∑ c : Fin k, (Ucov c).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          rw [hLow_val]; omega
        have hcard_split : High.card + Low.card = k := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        by_cases hH1 : High.card = 1
        · have hLow_ge : u + 1 ≤ Low.card := by omega
          have hmul : (u + 1) * (u - 1) ≤ Low.card * (u - 1) := Nat.mul_le_mul_right _ hLow_ge
          have hmul_eq : (u + 1) * (u - 1) = u * (u - 1) + (u - 1) := by ring
          rw [hH1, one_mul] at hHigh_val
          omega
        · have hH0 : High.card = 0 := by omega
          have hLow_ge : u + 2 ≤ Low.card := by omega
          have hmul : (u + 2) * (u - 1) ≤ Low.card * (u - 1) := Nat.mul_le_mul_right _ hLow_ge
          have hmul_eq : (u + 2) * (u - 1) = u * (u - 1) + 2 * (u - 1) := by ring
          omega
  obtain ⟨f₁, f₂, hf_ne, hf_bd⟩ := exists_bin_assign_two B₀.card cap hsum_cap (fun c => min_le_right _ _)
  let eB : B₀ ≃ Fin B₀.card := B₀.equivFin
  let X : Fin k → Finset (Fin n) := fun c =>
    B₀.attach.filter (fun x => f₁ (eB x) = c ∨ f₂ (eB x) = c) |>.image Subtype.val
  refine exists_matchings_bzero_assign (t := 1) L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
    cU hcU_prop hk (by omega) X ?_ ?_ ?_ ?_ ?_
  · intro c x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.2
  · intro c
    have hXc_le : (X c).card ≤ cap c := by
      calc (X c).card
          = (B₀.attach.filter (fun x => f₁ (eB x) = c ∨ f₂ (eB x) = c)).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
        _ = (Finset.univ.filter (fun i : Fin B₀.card => f₁ i = c ∨ f₂ i = c)).card := by
              apply Finset.card_bij (fun x _ => eB x)
              · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
              · intro x₁ _ x₂ _ h; exact eB.injective h
              · intro i hi
                refine ⟨eB.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
                rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2
        _ ≤ cap c := hf_bd c
    have hcap_le : cap c ≤ (U \ Ucov c).card - 1 := min_le_left _ _
    exact hXc_le.trans hcap_le
  · intro x hxB0
    let c₁ := f₁ (eB ⟨x, hxB0⟩)
    let c₂ := f₂ (eB ⟨x, hxB0⟩)
    have hne : c₁ ≠ c₂ := hf_ne (eB ⟨x, hxB0⟩)
    have hsub : ({c₁, c₂} : Finset (Fin k)) ⊆ Finset.univ.filter (fun c : Fin k => x ∈ X c) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨x, hxB0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩⟩
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h2le : 2 ≤ (Finset.univ.filter (fun c : Fin k => x ∈ X c)).card :=
      (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    exact h2le
  · intro c
    obtain ⟨A, hAc⟩ := hsurj c
    have hcls_pos : 1 ≤ (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).card :=
      Finset.card_pos.mpr ⟨A.1, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hAc⟩, rfl⟩⟩
    have hgap := Bcov_add_classC_le_Ucov L b hb hlin I₀ cU hcU_prop c
    dsimp only [LU', U] at hcls_pos
    omega
  · intro x hxAct
    have hbu : b.card + U.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [U]; omega
    have hdeg := deg_G_Bact_le L b hlin I₀ hxAct
    change _ ≤ U.card - 2 at hdeg
    omega

end E19LargeNSmallOutsidePlus

namespace E19LargeNSecondBlockHall

lemma exists_inj_of_nondeg_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q d : ℕ}
    (t : ι → Finset (Fin q))
    (hcard : Fintype.card ι ≤ q)
    (hq : 2 * d ≤ q)
    (hL : ∀ x : ι, q - d ≤ (t x).card)
    (hR : ∀ γ : Fin q, (Finset.univ.filter (fun x : ι => γ ∉ t x)).card ≤ d) :
    ∃ f : ι → Fin q, Function.Injective f ∧ ∀ x : ι, f x ∈ t x := by
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective']
  intro s
  by_cases hs0 : s.card = 0
  · omega
  · by_cases hsd : s.card ≤ d
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      have hsub : t x ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t hx
      have h1 := hL x
      have h2 := Finset.card_le_card hsub
      omega
    · have huniv : s.biUnion t = Finset.univ := by
        ext γ
        simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        have hsub : s ⊆ Finset.univ.filter (fun x : ι => γ ∉ t x) := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnot (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)⟩
        have h1 := Finset.card_le_card hsub
        have h2 := hR γ
        omega
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_univ s).trans hcard

set_option maxHeartbeats 800000 in
/-- Hall's Marriage Theorem sequential star-coloring of `LU.erase a₀`:
for any `a₀ ∈ LU` with `s = (a₀ ∩ U).card` and `r = U.card - s`, `LU.erase a₀` is properly
colorable with `r * (r - 1) / 2 + max s (4 * (r - 1))` colors. -/
theorem color_LU_erase_second_block {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a₀ : Finset (Fin n)}
    (ha₀ : a₀ ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let s := (a₀ ∩ U).card
    let r := U.card - s
    let q := r * (r - 1) / 2 + max s (4 * (r - 1))
    ∃ c : ↑(LU.erase a₀) → Fin q,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU s r q
  let R : Finset (Fin n) := U \ a₀
  have hR_eq : R = U \ (a₀ ∩ U) := by ext z; simp [R]
  have hR_card : R.card = r := by
    rw [hR_eq, Finset.card_sdiff_of_subset Finset.inter_subset_right]
  have ha₀L : a₀ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₀).1).2
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  let LU_R : Finset (Finset (Fin n)) := (LU.erase a₀).filter (fun e => 2 ≤ (e ∩ R).card)
  let LU_cross : Finset (Finset (Fin n)) := (LU.erase a₀).filter (fun e => (e ∩ R).card = 1)
  have hpart_LU : LU.erase a₀ = LU_R ∪ LU_cross := by
    ext e
    simp only [LU_R, LU_cross, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      have hea₀ : e ≠ a₀ := (Finset.mem_erase.mp he).1
      have heLU : e ∈ LU := (Finset.mem_erase.mp he).2
      have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU).1).2
      have heU2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp heLU).2
      have hsplit : (e ∩ (a₀ ∩ U)).card + (e ∩ R).card = (e ∩ U).card := by
        have hun : (e ∩ (a₀ ∩ U)) ∪ (e ∩ R) = e ∩ U := by
          ext z; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hza : z ∈ a₀ <;> tauto
        have hd : Disjoint (e ∩ (a₀ ∩ U)) (e ∩ R) := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
        rw [← Finset.card_union_of_disjoint hd, hun]
      have hle1 : (e ∩ (a₀ ∩ U)).card ≤ 1 :=
        (Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_left)).trans
          (hlin e heL a₀ ha₀L hea₀)
      by_cases h2 : 2 ≤ (e ∩ R).card
      · exact Or.inl ⟨he, h2⟩
      · exact Or.inr ⟨he, by omega⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj_RC : Disjoint LU_R LU_cross := Finset.disjoint_left.mpr fun e h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Bound LU_R.card ≤ r * (r - 1) / 2 via injection into R.powersetCard 2
  have hLU_R_card : LU_R.card ≤ r * (r - 1) / 2 := by
    have hex_pair : ∀ e ∈ LU_R, ∃ P ∈ R.powersetCard 2, P ⊆ e ∩ R := by
      intro e he
      have h2 : 2 ≤ (e ∩ R).card := (Finset.mem_filter.mp he).2
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq h2
      exact ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub.trans Finset.inter_subset_right, hPcard⟩, hPsub⟩
    let pickP : Finset (Fin n) → Finset (Fin n) := fun e =>
      if h : e ∈ LU_R then (hex_pair e h).choose else ∅
    have hinj : Set.InjOn pickP (LU_R : Set (Finset (Fin n))) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' : e₁ ∈ LU_R := Finset.mem_coe.mp h₁
      have h₂' : e₂ ∈ LU_R := Finset.mem_coe.mp h₂
      dsimp only [pickP] at heq
      rw [dif_pos h₁', dif_pos h₂'] at heq
      set P := (hex_pair e₁ h₁').choose
      have hP1 := (hex_pair e₁ h₁').choose_spec
      have hP2 := (hex_pair e₂ h₂').choose_spec
      have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP1.1).2
      have hPsub : P ⊆ e₁ ∩ e₂ := fun z hz =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hP1.2 hz)).1,
          (Finset.mem_inter.mp (hP2.2 (heq ▸ hz))).1⟩
      have h2le : 2 ≤ (e₁ ∩ e₂).card := hPcard ▸ Finset.card_le_card hPsub
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h₁').1).2).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h₂').1).2).1).2
      by_contra hne
      have := hlin e₁ he1L e₂ he2L hne; omega
    calc LU_R.card = (LU_R.image pickP).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (R.powersetCard 2).card := Finset.card_le_card (fun P hP => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hP
          dsimp only [pickP]; rw [dif_pos he]; exact (hex_pair e he).choose_spec.1)
      _ = r.choose 2 := by rw [Finset.card_powersetCard, hR_card]
      _ = r * (r - 1) / 2 := Nat.choose_two_right r
  -- Star decomposition of LU_cross over R
  let eR : Fin r ≃ R := (R.equivFin.trans (Equiv.cast (congrArg Fin hR_card))).symm
  let Star : Fin r → Finset (Finset (Fin n)) := fun i => LU_cross.filter (fun e => (eR i).1 ∈ e)
  have hStar_disj : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → Disjoint (Star i₁) (Star i₂) := by
    intro i₁ i₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    have heR1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hm1 : (eR i₁).1 ∈ e ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (eR i₁).2⟩
    have hm2 : (eR i₂).1 ∈ e ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, (eR i₂).2⟩
    have heq := Finset.card_le_one.mp (le_of_eq heR1) _ hm1 _ hm2
    exact hne (eR.injective (Subtype.ext heq))
  have hStar_cov : LU_cross = Finset.univ.biUnion Star := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Star, Finset.mem_filter]
    constructor
    · intro he
      have h1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp he).2
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      have hz_in : z ∈ e ∩ R := hz ▸ Finset.mem_singleton_self z
      refine ⟨eR.symm ⟨z, (Finset.mem_inter.mp hz_in).2⟩, he, ?_⟩
      rw [Equiv.apply_symm_apply]; exact (Finset.mem_inter.mp hz_in).1
    · rintro ⟨_, he, _⟩; exact he
  -- Every e ∈ Star i meets a₀ ∩ U in a unique vertex, so (Star i).card ≤ s
  have hStar_card : ∀ i : Fin r, (Star i).card ≤ s := by
    intro i
    have hex_v : ∀ e ∈ Star i, ∃ v ∈ a₀ ∩ U, v ∈ e := by
      intro e he
      have heC := (Finset.mem_filter.mp he).1
      have heLU : e ∈ LU := (Finset.mem_erase.mp (Finset.mem_filter.mp heC).1).2
      have heU2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp heLU).2
      have heR1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp heC).2
      have hsplit : (e ∩ (a₀ ∩ U)).card + (e ∩ R).card = (e ∩ U).card := by
        have hun : (e ∩ (a₀ ∩ U)) ∪ (e ∩ R) = e ∩ U := by
          ext z; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hza : z ∈ a₀ <;> tauto
        have hd : Disjoint (e ∩ (a₀ ∩ U)) (e ∩ R) := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
        rw [← Finset.card_union_of_disjoint hd, hun]
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (e ∩ (a₀ ∩ U)).card)
      exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
    let pickV : Finset (Fin n) → Fin n := fun e => if h : e ∈ Star i then (hex_v e h).choose else (eR i).1
    have hinj : Set.InjOn pickV (Star i : Set (Finset (Fin n))) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' : e₁ ∈ Star i := Finset.mem_coe.mp h₁
      have h₂' : e₂ ∈ Star i := Finset.mem_coe.mp h₂
      dsimp only [pickV] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set v := (hex_v e₁ h₁').choose
      have hv1 := (hex_v e₁ h₁').choose_spec
      have hv2 := (hex_v e₂ h₂').choose_spec
      have hve1 : v ∈ e₁ := hv1.2
      have hve2 : v ∈ e₂ := heq ▸ hv2.2
      have hvz : v ≠ (eR i).1 := fun h =>
        (Finset.mem_sdiff.mp (eR i).2).2 (h ▸ (Finset.mem_inter.mp hv1.1).1)
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁').1).1).2).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂').1).1).2).1).2
      have hsub : ({v, (eR i).1} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hve1, hve2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁').2, (Finset.mem_filter.mp h₂').2⟩
      have h2le : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hvz).symm ▸ Finset.card_le_card hsub
      by_contra hne
      have := hlin e₁ he1L e₂ he2L hne; omega
    calc (Star i).card = ((Star i).image pickV).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ s := Finset.card_le_card (fun v hv => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
          dsimp only [pickV]; rw [dif_pos he]; exact (hex_v e he).choose_spec.1)
  -- Key conflict lemma: for i ≠ j and e ∈ Star j, at most 2 blocks in Star i intersect e
  have hStar_meet_le2 : ∀ i j : Fin r, i ≠ j → ∀ e ∈ Star j,
      ((Star i).filter (fun e' => (e ∩ e').Nonempty)).card ≤ 2 := by
    intro i j hij e he
    have heC := (Finset.mem_filter.mp he).1
    have heLU : e ∈ LU := (Finset.mem_erase.mp (Finset.mem_filter.mp heC).1).2
    have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU).1).2
    have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU).1).1
    have hea₀ : e ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp heC).1).1
    let zi := (eR i).1
    let zj := (eR j).1
    have hzi_R : zi ∈ R := (eR i).2
    have hzj_R : zj ∈ R := (eR j).2
    have hzij : zi ≠ zj := fun h => hij (eR.injective (Subtype.ext h))
    have heR_eq : e ∩ R = {zj} := by
      have h1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp heC).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hzj_in : zj ∈ e ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hzj_R⟩
      rw [hw, Finset.mem_singleton] at hzj_in
      rw [hw, hzj_in]
    -- Every e' ∈ Star i meeting e shares a point w ∈ (e ∩ a₀) ∪ (e ∩ b), and w ≠ zi
    let W := (e ∩ a₀) ∪ (e ∩ b)
    have hW_card : W.card ≤ 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hlin e heL a₀ ha₀L hea₀) (hlin e heL b hb heb))
    have hex_w : ∀ e' ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty), ∃ w ∈ W, w ∈ e' := by
      intro e' he'
      obtain ⟨he'Si, ⟨w, hw⟩⟩ := Finset.mem_filter.mp he'
      obtain ⟨hwe, hwe'⟩ := Finset.mem_inter.mp hw
      have hwe'R : e' ∩ R = {zi} := by
        have h1 : (e' ∩ R).card = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he'Si).1).2
        obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
        have hzi_in : zi ∈ e' ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he'Si).2, hzi_R⟩
        rw [hu0, Finset.mem_singleton] at hzi_in
        rw [hu0, hzi_in]
      have hw_nR : w ∉ R := fun hwR => by
        have h1 : w ∈ ({zj} : Finset (Fin n)) := heR_eq ▸ Finset.mem_inter.mpr ⟨hwe, hwR⟩
        have h2 : w ∈ ({zi} : Finset (Fin n)) := hwe'R ▸ Finset.mem_inter.mpr ⟨hwe', hwR⟩
        simp only [Finset.mem_singleton] at h1 h2
        exact hzij (h2.symm.trans h1)
      refine ⟨w, ?_, hwe'⟩
      by_cases hwb : w ∈ b
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwe, hwb⟩)
      · have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwb⟩
        have hwa : w ∈ a₀ := by
          by_contra hwa
          exact hw_nR (Finset.mem_sdiff.mpr ⟨hwU, hwa⟩)
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwe, hwa⟩)
    let pickW : Finset (Fin n) → Fin n := fun e' =>
      if h : e' ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty) then (hex_w e' h).choose else zi
    have hinj : Set.InjOn pickW (((Star i).filter (fun e' => (e ∩ e').Nonempty) : Finset _) : Set _) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' : e₁ ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty) := Finset.mem_coe.mp h₁
      have h₂' : e₂ ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty) := Finset.mem_coe.mp h₂
      dsimp only [pickW] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_w e₁ h₁').choose
      have hw1 := (hex_w e₁ h₁').choose_spec
      have hw2 := (hex_w e₂ h₂').choose_spec
      have hw_nzi : w ≠ zi := fun h => by
        rcases Finset.mem_union.mp hw1.1 with ha | hb'
        · exact (Finset.mem_sdiff.mp hzi_R).2 (h ▸ (Finset.mem_inter.mp ha).2)
        · exact Finset.disjoint_left.mp hbu_disj (h ▸ (Finset.mem_inter.mp hb').2) (Finset.mem_sdiff.mp hzi_R).1
      have he1S := (Finset.mem_filter.mp h₁').1
      have he2S := (Finset.mem_filter.mp h₂').1
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he1S).1).1).2).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he2S).1).1).2).1).2
      have hsub : ({w, zi} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hw1.2, heq ▸ hw2.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he1S).2, (Finset.mem_filter.mp he2S).2⟩
      have h2le : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hw_nzi).symm ▸ Finset.card_le_card hsub
      by_contra hne
      have := hlin e₁ he1L e₂ he2L hne; omega
    calc ((Star i).filter (fun e' => (e ∩ e').Nonempty)).card
        = (((Star i).filter (fun e' => (e ∩ e').Nonempty)).image pickW).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ W.card := Finset.card_le_card (fun w hw => by
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pickW]; rw [dif_pos he']; exact (hex_w e' he').choose_spec.1)
      _ ≤ 2 := hW_card
  -- Inductive coloring of LU_cross with q_cross = max s (4 * (r - 1)) colors
  let q_cross : ℕ := max s (4 * (r - 1))
  let Pref : ℕ → Finset (Finset (Fin n)) := fun j =>
    (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion Star
  have hex_cross : ∀ j ≤ r, ∃ c : Finset (Fin n) → Fin q_cross,
      ∀ e₁ ∈ Pref j, ∀ e₂ ∈ Pref j, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂ := by
    intro j
    induction j with
    | zero =>
      intro _
      have hq_pos : 0 < q_cross := by
        have h2 := (Finset.mem_filter.mp ha₀).2
        have : 2 ≤ s := h2
        dsimp only [q_cross]; omega
      refine ⟨fun _ => ⟨0, hq_pos⟩, fun e₁ h₁ => ?_⟩
      simp [Pref] at h₁
    | succ j ih =>
      intro hj1
      obtain ⟨c, hc⟩ := ih (by omega)
      let i₀ : Fin r := ⟨j, by omega⟩
      let S₀ : Finset (Finset (Fin n)) := Star i₀
      have hS₀_disj : Disjoint S₀ (Pref j) := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        obtain ⟨i, hi, heSi⟩ := Finset.mem_biUnion.mp h2
        have hilt : i.val < j := (Finset.mem_filter.mp hi).2
        have hne : i₀ ≠ i := fun h => by subst h; dsimp only [i₀] at hilt; omega
        exact Finset.disjoint_left.mp (hStar_disj i₀ i hne) h1 heSi
      -- Build Hall family t : S₀ → Finset (Fin q_cross)
      let t : S₀ → Finset (Fin q_cross) := fun e =>
        Finset.univ.filter (fun γ : Fin q_cross => ∀ e' ∈ Pref j, c e' = γ → Disjoint e.1 e')
      have hcard_S₀ : Fintype.card S₀ ≤ q_cross := by
        rw [Fintype.card_coe]
        exact (hStar_card i₀).trans (le_max_left _ _)
      have hq_ge : 2 * (2 * j) ≤ q_cross := by
        have h1 : 4 * j ≤ 4 * (r - 1) := Nat.mul_le_mul_left 4 (by omega)
        have h2 : 4 * (r - 1) ≤ q_cross := le_max_right _ _
        omega
      have hL : ∀ e : S₀, q_cross - 2 * j ≤ (t e).card := by
        intro e
        let BadC : Finset (Fin q_cross) := Finset.univ \ t e
        have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (t e))
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        change BadC.card + (t e).card = q_cross at hpart
        have hBad_sub : BadC ⊆ ((Pref j).filter (fun e' => (e.1 ∩ e').Nonempty)).image c := by
          intro γ hγ
          have hnot : γ ∉ t e := (Finset.mem_sdiff.mp hγ).2
          have hex : ∃ e' ∈ Pref j, c e' = γ ∧ (e.1 ∩ e').Nonempty := by
            by_contra h; push Not at h
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' hce' =>
              Finset.disjoint_iff_inter_eq_empty.mpr (h e' he' hce')⟩)
          obtain ⟨e', he', hce', hmeet⟩ := hex
          exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', hmeet⟩, hce'⟩
        have hmeet_sub : (Pref j).filter (fun e' => (e.1 ∩ e').Nonempty) ⊆
            (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
              (fun i => (Star i).filter (fun e' => (e.1 ∩ e').Nonempty)) := by
          intro e' he'
          obtain ⟨he'P, hmeet⟩ := Finset.mem_filter.mp he'
          obtain ⟨i, hi, he'Si⟩ := Finset.mem_biUnion.mp he'P
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨he'Si, hmeet⟩⟩
        have hBad_le : BadC.card ≤ 2 * j := by
          calc BadC.card ≤ (((Pref j).filter (fun e' => (e.1 ∩ e').Nonempty)).image c).card :=
                Finset.card_le_card hBad_sub
            _ ≤ ((Pref j).filter (fun e' => (e.1 ∩ e').Nonempty)).card := Finset.card_image_le
            _ ≤ ((Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
                  (fun i => (Star i).filter (fun e' => (e.1 ∩ e').Nonempty))).card :=
                Finset.card_le_card hmeet_sub
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
                  ((Star i).filter (fun e' => (e.1 ∩ e').Nonempty)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r => i.val < j), 2 :=
                Finset.sum_le_sum fun i hi => by
                  have hne : i ≠ i₀ := fun h => by subst h; have := (Finset.mem_filter.mp hi).2; dsimp only [i₀] at this; omega
                  exact hStar_meet_le2 i i₀ hne e.1 e.2
            _ = (Finset.univ.filter (fun i : Fin r => i.val < j)).card * 2 := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 * j := by
                have hcard_lt : (Finset.univ.filter (fun i : Fin r => i.val < j)).card = j := by
                  calc (Finset.univ.filter (fun i : Fin r => i.val < j)).card
                      = (Finset.univ : Finset (Fin j)).card := by
                        apply Finset.card_bij (fun (i : Fin r) (hi : i ∈ Finset.univ.filter (fun i : Fin r => i.val < j)) =>
                          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j))
                        · intro _ _; exact Finset.mem_univ _
                        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
                        · intro k _; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
                    _ = j := by simp
                rw [hcard_lt, mul_comm]
        omega
      have hR : ∀ γ : Fin q_cross, (Finset.univ.filter (fun e : S₀ => γ ∉ t e)).card ≤ 2 * j := by
        intro γ
        let Cγ : Finset (Finset (Fin n)) := (Pref j).filter (fun e' => c e' = γ)
        -- Cγ has at most 1 block in each Star i (i < j), so at most j blocks total!
        have hCγ_sub : Cγ ⊆ (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
            (fun i => (Star i).filter (fun e' => c e' = γ)) := by
          intro e' he'
          obtain ⟨he'P, hce'⟩ := Finset.mem_filter.mp he'
          obtain ⟨i, hi, he'Si⟩ := Finset.mem_biUnion.mp he'P
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨he'Si, hce'⟩⟩
        have hBadE_sub : (Finset.univ.filter (fun e : S₀ => γ ∉ t e)).image Subtype.val ⊆
            (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
              (fun i => ((Star i).filter (fun e' => c e' = γ)).biUnion
                (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty))) := by
          intro e he
          obtain ⟨eS, heS, rfl⟩ := Finset.mem_image.mp he
          have hnot : γ ∉ t eS := (Finset.mem_filter.mp heS).2
          have hex : ∃ e' ∈ Pref j, c e' = γ ∧ (e' ∩ eS.1).Nonempty := by
            by_contra h; push Not at h
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' hce' =>
              Finset.disjoint_iff_inter_eq_empty.mpr (by
                rw [Finset.inter_comm]
                exact h e' he' hce')⟩)
          obtain ⟨e', he'P, hce', hmeet⟩ := hex
          obtain ⟨i, hi, he'Si⟩ := Finset.mem_biUnion.mp he'P
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr
            ⟨e', Finset.mem_filter.mpr ⟨he'Si, hce'⟩, Finset.mem_filter.mpr ⟨eS.2, hmeet⟩⟩⟩
        have hStar_uniq : ∀ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
            ((Star i).filter (fun e' => c e' = γ)).card ≤ 1 := by
          intro i hi
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have h1P : e₁ ∈ Pref j := Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp h₁).1⟩
          have h2P : e₂ ∈ Pref j := Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp h₂).1⟩
          have hmeet : (e₁ ∩ e₂).Nonempty :=
            ⟨(eR i).1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2⟩⟩
          exact hc e₁ h1P e₂ h2P hne hmeet ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        calc (Finset.univ.filter (fun e : S₀ => γ ∉ t e)).card
            = ((Finset.univ.filter (fun e : S₀ => γ ∉ t e)).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ ((Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
                (fun i => ((Star i).filter (fun e' => c e' = γ)).biUnion
                  (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty)))).card :=
                Finset.card_le_card hBadE_sub
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
                (((Star i).filter (fun e' => c e' = γ)).biUnion
                  (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty))).card := Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j), 2 := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hne : i₀ ≠ i := fun h => by subst h; have := (Finset.mem_filter.mp hi).2; dsimp only [i₀] at this; omega
                calc (((Star i).filter (fun e' => c e' = γ)).biUnion
                        (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty))).card
                    ≤ ∑ e' ∈ (Star i).filter (fun e' => c e' = γ),
                        (S₀.filter (fun e => (e' ∩ e).Nonempty)).card := Finset.card_biUnion_le
                  _ ≤ ∑ _e' ∈ (Star i).filter (fun e' => c e' = γ), 2 :=
                      Finset.sum_le_sum fun e' he' =>
                        hStar_meet_le2 i₀ i hne e' (Finset.mem_filter.mp he').1
                  _ = ((Star i).filter (fun e' => c e' = γ)).card * 2 := by
                      rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 (hStar_uniq i hi)
                  _ = 2 := by simp
          _ = (Finset.univ.filter (fun i : Fin r => i.val < j)).card * 2 := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * j := by
                have hcard_lt : (Finset.univ.filter (fun i : Fin r => i.val < j)).card = j := by
                  calc (Finset.univ.filter (fun i : Fin r => i.val < j)).card
                      = (Finset.univ : Finset (Fin j)).card := by
                        apply Finset.card_bij (fun (i : Fin r) (hi : i ∈ Finset.univ.filter (fun i : Fin r => i.val < j)) =>
                          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j))
                        · intro _ _; exact Finset.mem_univ _
                        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
                        · intro k _; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
                    _ = j := by simp
                rw [hcard_lt, mul_comm]
      obtain ⟨f, hf_inj, hf_mem⟩ := exists_inj_of_nondeg_le t hcard_S₀ hq_ge hL hR
      let c' : Finset (Fin n) → Fin q_cross := fun e =>
        if h : e ∈ S₀ then f ⟨e, h⟩ else c e
      have hPref_succ : Pref (j + 1) = S₀ ∪ Pref j := by
        ext e
        simp only [Pref, S₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hilt, heSi⟩
          by_cases heq : i = i₀
          · exact Or.inl (heq ▸ heSi)
          · have hne : i.val ≠ j := fun h => heq (Fin.ext h)
            exact Or.inr ⟨i, by omega, heSi⟩
        · rintro (heS0 | ⟨i, hilt, heSi⟩)
          · exact ⟨i₀, by dsimp only [i₀]; omega, heS0⟩
          · exact ⟨i, by omega, heSi⟩
      refine ⟨c', fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
      rw [hPref_succ] at h₁ h₂
      rcases Finset.mem_union.mp h₁ with h1S | h1P <;> rcases Finset.mem_union.mp h₂ with h2S | h2P
      · dsimp only [c']; rw [dif_pos h1S, dif_pos h2S]
        exact fun h => hne (Subtype.mk.inj (hf_inj h))
      · have hn2 : e₂ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h2P
        dsimp only [c']; rw [dif_pos h1S, dif_neg hn2]
        intro heq
        have hdisj := (Finset.mem_filter.mp (hf_mem ⟨e₁, h1S⟩)).2 e₂ h2P heq.symm
        exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
      · have hn1 : e₁ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h1P
        dsimp only [c']; rw [dif_neg hn1, dif_pos h2S]
        intro heq
        have hdisj := (Finset.mem_filter.mp (hf_mem ⟨e₂, h2S⟩)).2 e₁ h1P heq
        exact Finset.not_disjoint_iff_nonempty_inter.mpr (by rwa [Finset.inter_comm]) hdisj
      · have hn1 : e₁ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h1P
        have hn2 : e₂ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h2P
        dsimp only [c']; rw [dif_neg hn1, dif_neg hn2]
        exact hc e₁ h1P e₂ h2P hne hmeet
  obtain ⟨c_cross, hc_cross⟩ := hex_cross r le_rfl
  have hPref_r : Pref r = LU_cross := by
    ext e; simp [Pref, hStar_cov]
  -- Combine injective coloring of LU_R (first r*(r-1)/2 colors) and c_cross (last q_cross colors)
  let eLUR : LU_R ≃ Fin LU_R.card := LU_R.equivFin
  let col : Finset (Fin n) → Fin q := fun e =>
    if hR : e ∈ LU_R then ⟨(eLUR ⟨e, hR⟩).val, by have := (eLUR ⟨e, hR⟩).isLt; dsimp only [q]; omega⟩
    else ⟨r * (r - 1) / 2 + (c_cross e).val, by have := (c_cross e).isLt; dsimp only [q]; omega⟩
  refine ⟨fun A => col A.1, fun A B hne hmeet heq => ?_⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval : (col A.1).val = (col B.1).val := congrArg Fin.val heq
  have hA : A.1 ∈ LU_R ∪ LU_cross := by rw [← hpart_LU]; exact A.2
  have hB : B.1 ∈ LU_R ∪ LU_cross := by rw [← hpart_LU]; exact B.2
  rcases Finset.mem_union.mp hA with hAR | hAC <;> rcases Finset.mem_union.mp hB with hBR | hBC
  · dsimp only [col] at hval; rw [dif_pos hAR, dif_pos hBR] at hval
    have he1 := eLUR.injective (Fin.ext hval)
    exact hAB (Subtype.mk.inj he1)
  · have hnB : B.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hBC
    dsimp only [col] at hval; rw [dif_pos hAR, dif_neg hnB] at hval; dsimp only at hval
    have := (eLUR ⟨A.1, hAR⟩).isLt
    omega
  · have hnA : A.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hAC
    dsimp only [col] at hval; rw [dif_neg hnA, dif_pos hBR] at hval; dsimp only at hval
    have := (eLUR ⟨B.1, hBR⟩).isLt
    omega
  · have hnA : A.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hAC
    have hnB : B.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hBC
    dsimp only [col] at hval; rw [dif_neg hnA, dif_neg hnB] at hval; dsimp only at hval
    exact hc_cross A.1 (hPref_r ▸ hAC) B.1 (hPref_r ▸ hBC) hAB hmeet (Fin.ext (by omega))

/-- Full `LU` coloring with 1 extra color for `a₀`: `1 + r*(r-1)/2 + max s (4*(r-1))`. -/
theorem color_LU_second_block {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a₀ : Finset (Fin n)}
    (ha₀ : a₀ ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let s := (a₀ ∩ U).card
    let r := U.card - s
    let q := 1 + r * (r - 1) / 2 + max s (4 * (r - 1))
    ∃ c : LU → Fin q,
      ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU s r q
  obtain ⟨c', hc'⟩ := color_LU_erase_second_block L b hb hlin ha₀
  have hqpos : 0 < q := by dsimp only [q]; omega
  let col : LU → Fin q := fun A =>
    if h : A.1 = a₀ then ⟨0, hqpos⟩
    else ⟨1 + (c' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩).val,
      by
        have hlt : (c' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩).val < r * (r - 1) / 2 + max s (4 * (r - 1)) :=
          (c' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩).isLt
        dsimp only [q]; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval : (col A).val = (col B).val := congrArg Fin.val heq
  by_cases hA : A.1 = a₀ <;> by_cases hB : B.1 = a₀
  · exact hAB (hA.trans hB.symm)
  · dsimp only [col] at hval; rw [dif_pos hA, dif_neg hB] at hval; dsimp only at hval; omega
  · dsimp only [col] at hval; rw [dif_neg hA, dif_pos hB] at hval; dsimp only at hval; omega
  · dsimp only [col] at hval; rw [dif_neg hA, dif_neg hB] at hval; dsimp only at hval
    exact hc' ⟨A.1, Finset.mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, Finset.mem_erase.mpr ⟨hB, B.2⟩⟩
      (fun h => hAB (Subtype.mk.inj h)) hmeet (Fin.ext (by omega))

/-- Corollary: if `6 ≤ u` and `∃ a₀ ∈ LU, u - 2 ≤ (a₀ ∩ U).card`, then `LU` is `u`-colorable! -/
theorem color_LU_almost_spanning_U {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu6 : 6 ≤ (Finset.univ \ b).card)
    {a₀ : Finset (Fin n)}
    (ha₀ : a₀ ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hbig : (Finset.univ \ b).card - 2 ≤ (a₀ ∩ (Finset.univ \ b)).card) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin U.card,
      ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  have hs_le : (a₀ ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  have hu6' : 6 ≤ U.card := hu6
  have hbig' : U.card - 2 ≤ (a₀ ∩ U).card := hbig
  by_cases hfull : (a₀ ∩ U).card = U.card
  · -- r = 0: every block in LU equals a₀!
    have hLU_eq : LU = {a₀} := by
      ext e; simp only [Finset.mem_singleton]
      constructor
      · intro he
        by_contra hne
        have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).2
        have ha₀L : a₀ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₀).1).2
        have hUa₀ : U ⊆ a₀ := by
          have : a₀ ∩ U = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact this ▸ Finset.inter_subset_left
        have hsub : e ∩ U ⊆ e ∩ a₀ := Finset.inter_subset_inter_left hUa₀
        have h2 := (Finset.mem_filter.mp he).2
        have hle1 := hlin e heL a₀ ha₀L hne
        have := Finset.card_le_card hsub
        omega
      · rintro rfl; exact ha₀
    refine ⟨fun _ => ⟨0, by omega⟩, fun A B hne _ => ?_⟩
    have hA : A.1 = a₀ := Finset.mem_singleton.mp (hLU_eq ▸ A.2)
    have hB : B.1 = a₀ := Finset.mem_singleton.mp (hLU_eq ▸ B.2)
    exact (hne (Subtype.ext (hA.trans hB.symm))).elim
  · -- r = 1 or r = 2: 1 + r*(r-1)/2 + max s (4*(r-1)) = U.card!
    obtain ⟨c, hc⟩ := color_LU_second_block L b hb hlin ha₀
    have hq_le : 1 + (U.card - (a₀ ∩ U).card) * ((U.card - (a₀ ∩ U).card) - 1) / 2 +
        max (a₀ ∩ U).card (4 * ((U.card - (a₀ ∩ U).card) - 1)) ≤ U.card := by
      have hr : U.card - (a₀ ∩ U).card = 1 ∨ U.card - (a₀ ∩ U).card = 2 := by omega
      rcases hr with hr1 | hr2
      · rw [hr1]; simp; omega
      · rw [hr2]; simp; omega
    exact ⟨fun A => ⟨(c A).val, lt_of_lt_of_le (c A).isLt hq_le⟩,
      fun A B hne hmeet heq => hc A B hne hmeet (Fin.ext (by simpa using congrArg Fin.val heq))⟩

end E19LargeNSecondBlockHall

namespace E19LargeNR1

/-- Convert a subtype coloring `K → Fin n` into a total coloring `Finset (Fin n) → Fin n` on `S ⊆ K`. -/
lemma color_core_of_full {n : ℕ} (hn : 0 < n) {K S : Finset (Finset (Fin n))} (hSK : S ⊆ K)
    (hfull : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := hfull
  refine ⟨fun A => if h : A ∈ K then c ⟨A, h⟩ else ⟨0, hn⟩, fun A hA B hB hne hmeet => ?_⟩
  have hAK : A ∈ K := hSK hA
  have hBK : B ∈ K := hSK hB
  simp only [dif_pos hAK, dif_pos hBK]
  exact hc ⟨A, hAK⟩ ⟨B, hBK⟩ (fun h => hne (congrArg Subtype.val h)) hmeet

/-- Extend any proper `k`-coloring of `LU` with `k ≤ |b|` and `1 ≤ u ≤ |b|` to an `n`-coloring of `L`. -/
theorem color_of_k_le_b {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcU : ∃ cU : ↑((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkb : k ≤ b.card)
    (hu1 : 1 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨cU, hcU_prop⟩ := hcU
  by_cases hlt : k + 1 ≤ b.card
  · refine E19LargeNAsymp.color_of_small_outside L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim) ?_ hlt
    exact ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hne hmeet =>
      hcU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet⟩
  · have hk : k = b.card := by omega
    have hbu : b.card + (Finset.univ \ b).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    let cU' : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅) → Fin k :=
      fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
    have hcU'_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU' A ≠ cU' B := fun A B hne hmeet =>
      hcU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
    obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
      E19LargeNSmallOutsidePlus.exists_matchings_eq L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
        (fun _ h => (Finset.notMem_empty _ h).elim) cU' hcU'_prop hk hu1 hub
    exact E19LargeNDeWerra.assemble_b_coloring L b hb hsize hlin ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
      cU' hcU'_prop (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R

/-- Extend any proper `k`-coloring of `LU` with `k ≤ |b| + 1`, `3 ≤ u ≤ |b|`, and
`(u - 1)^2 ≤ (u - 3) * |b|` to an `n`-coloring of `L`. -/
theorem color_of_k_le_b_add_one {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcU : ∃ cU : ↑((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkb1 : k ≤ b.card + 1)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card)
    (hquad : ((Finset.univ \ b).card - 1) * ((Finset.univ \ b).card - 1) ≤
      ((Finset.univ \ b).card - 3) * b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨cU, hcU_prop⟩ := hcU
  obtain ⟨k', cU', hk'le, hcU'_prop, hsurj⟩ :=
    E19LargeNSmallOutsidePlus.shrink_to_surjective (fun A B => (A.1 ∩ B.1).Nonempty) cU hcU_prop
  by_cases hle : k' ≤ b.card
  · exact color_of_k_le_b L b hb hsize hlin hcov ⟨cU', hcU'_prop⟩ hle (by omega) hub
  · have hk' : k' = b.card + 1 := by omega
    have hbu : b.card + (Finset.univ \ b).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    let cU'' : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅) → Fin k' :=
      fun A => cU' ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
    have hcU''_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU'' A ≠ cU'' B := fun A B hne hmeet =>
      hcU'_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
    have hsurj'' : ∀ c : Fin k', ∃ A, cU'' A = c := fun c => by
      obtain ⟨A, hA⟩ := hsurj c
      exact ⟨⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, Finset.notMem_empty _⟩⟩, hA⟩
    obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
      E19LargeNSmallOutsidePlus.exists_matchings_plus1 L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
        (fun _ h => (Finset.notMem_empty _ h).elim) cU'' hcU''_prop hsurj'' hk' hu3 hub hquad
    exact E19LargeNDeWerra.assemble_b_coloring L b hb hsize hlin ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
      cU'' hcU''_prop (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R

/-- Complete closure of small outside `u ≤ 10` for any `30 ≤ n` and `n ≤ 2 * |b|`. -/
theorem color_of_u_le_10 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hn30 : 30 ≤ n) (hb : b ∈ L) (h2b : n ≤ 2 * b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu10 : (Finset.univ \ b).card ≤ 10) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hbu : b.card + (Finset.univ \ b).card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  by_cases hu0 : (Finset.univ \ b).card = 0
  · have hbuniv : b = Finset.univ := Finset.eq_univ_of_card b (by rw [Fintype.card_fin]; omega)
    refine ⟨fun _ => ⟨0, by omega⟩, fun A B hne _ => ?_⟩
    exfalso
    by_cases hAb : A.1 = b
    · have hBb : B.1 ≠ b := fun h => hne (Subtype.ext (hAb.trans h.symm))
      have hle := hlin B.1 B.2 b hb hBb
      rw [hbuniv, Finset.inter_univ] at hle
      have := hsize B.1 B.2
      omega
    · have hle := hlin A.1 A.2 b hb hAb
      rw [hbuniv, Finset.inter_univ] at hle
      have := hsize A.1 A.2
      omega
  · by_cases hu3 : (Finset.univ \ b).card ≤ 3
    · set LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
      have hpair_ex : ∀ A : LU, ∃ p ⊆ A.1 ∩ (Finset.univ \ b), p.card = 2 := fun A =>
        Finset.exists_subset_card_eq (Finset.mem_filter.mp A.2).2
      choose p hp_sub hp_card using hpair_ex
      have hp_mem : ∀ A : LU, p A ∈ (Finset.univ \ b).powersetCard 2 := fun A =>
        Finset.mem_powersetCard.mpr ⟨(hp_sub A).trans Finset.inter_subset_right, hp_card A⟩
      have hp_inj : Function.Injective p := by
        intro A B heq
        by_contra hne
        have hAL : A.1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp A.2).1).2
        have hBL : B.1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp B.2).1).2
        have hsub : p A ⊆ A.1 ∩ B.1 := Finset.subset_inter
          ((hp_sub A).trans Finset.inter_subset_left)
          (heq ▸ (hp_sub B).trans Finset.inter_subset_left)
        have hle := hlin A.1 hAL B.1 hBL (fun h => hne (Subtype.ext h))
        have h2 := Finset.card_le_card hsub
        rw [hp_card A] at h2
        omega
      have hLU_le : LU.card ≤ ((Finset.univ \ b).powersetCard 2).card := by
        have h1 : (Finset.univ.image p).card = LU.card := by
          rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_coe]
        rw [← h1]
        exact Finset.card_le_card (fun x hx => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hx
          exact hp_mem A)
      have hpow_le : ((Finset.univ \ b).powersetCard 2).card ≤ 3 := by
        rw [Finset.card_powersetCard]
        have hmono := Nat.choose_le_choose 2 hu3
        exact hmono.trans (by decide)
      refine color_of_k_le_b (k := LU.card) L b hb hsize hlin hcov ?_ (by omega) (by omega) (by omega)
      exact ⟨fun A => LU.equivFin A, fun A B hne _ heq => hne (LU.equivFin.injective heq)⟩
    · have hu4 : 4 ≤ (Finset.univ \ b).card := by omega
      obtain ⟨cU, hcU⟩ := E19LargeNChangLawler.color_LU_linear L b hb hlin hu4
      have hq_le : (3 * (Finset.univ \ b).card - 5 + 3 * (((Finset.univ \ b).card - 2) / 2)) / 2 + 1 ≤ b.card := by
        omega
      exact color_of_k_le_b L b hb hsize hlin hcov ⟨cU, hcU⟩ hq_le (by omega) (by omega)

/-- Complete closure of disjoint large blocks (`∀ a ∈ LU(b), Disjoint a b`) for ALL `7 ≤ u ≤ |b|`. -/
theorem color_of_disjoint_large_block {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu7 : 7 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card)
    (hdisj : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), Disjoint a b) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let q := (3 * U.card - 3) / 2
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U]; omega
  have hdb0 : ∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 0 + 1 := by
    intro x hxb
    have hemp : LU.filter (fun e => x ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heLU hxe
      exact Finset.disjoint_left.mp (hdisj e heLU) hxe hxb
    rw [hemp]; simp
  obtain ⟨cU, hcU⟩ := E19LargeNChangLawler.color_LU_chang_lawler (db := 0) (q := q) L b hb hlin hdb0
    (by omega) (by dsimp only [q, U]; omega) (by dsimp only [q, U]; omega)
  have hB0_eq : b.filter (fun x => ∀ a ∈ LU \ ∅, x ∉ a) = b := by
    ext x; simp only [Finset.mem_filter, Finset.sdiff_empty, and_iff_left_iff_imp]
    intro hxb a haLU hxa
    exact Finset.disjoint_left.mp (hdisj a haLU) hxa hxb
  have hBact_eq : b \ b.filter (fun x => ∀ a ∈ LU \ ∅, x ∉ a) = ∅ := by
    rw [hB0_eq, Finset.sdiff_self]
  refine E19LargeNDeWerra.color_of_bzero_dewerra (k := q) L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
    (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim) ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hne hmeet =>
      hcU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet⟩
  · dsimp only [q, U] at hbu ⊢; omega
  · change U.card ≤ (b.filter (fun x => ∀ a ∈ LU \ ∅, x ∉ a)).card
    rw [hB0_eq]; exact hub
  · change (b \ b.filter (fun x => ∀ a ∈ LU \ ∅, x ∉ a)).card ≤ n - 1 - q
    rw [hBact_eq]; simp
  · intro x hx
    change x ∈ b \ b.filter (fun x => ∀ a ∈ LU \ ∅, x ∉ a) at hx
    rw [hBact_eq] at hx
    exact (Finset.notMem_empty _ hx).elim

lemma quad_of_u7_b_ge_u_add2 {u b : ℕ} (hu : 7 ≤ u) (hb : u + 2 ≤ b) :
    (u - 1) * (u - 1) ≤ (u - 3) * b := by
  rcases Nat.exists_eq_add_of_le hu with ⟨m, rfl⟩
  have h1 : 7 + m - 1 = m + 6 := by omega
  have h2 : 7 + m - 3 = m + 4 := by omega
  rw [h1, h2]
  nlinarith

end E19LargeNR1

end

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2

open Finset
open scoped Classical

/-- H1: Simple `b`-incidence narrow band (`D_b = 1`). For sufficiently large `n` (`30 ≤ n`), there is a
large block `b ∈ K` (`n ≤ 2 * |b|`, `11 ≤ n - |b|`) whose external blocks `LU(b)` meet `b` in
pairwise-distinct points (at least one hitting `b`), with `|b| + 1 < (3u - 3) / 2` (asymptotically
`n / 2 ≤ |b| < 3n / 5`), `∀ a ∈ LU(b), |a ∩ U| + 3 ≤ u`, and `|b| + 1 ≤ |LU(b)|`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    (∃ b ∈ K, n ≤ 2 * b.card ∧ 11 ≤ n - b.card ∧
      (∀ x ∈ b, (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 1) ∧
      (∃ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty) ∧
      b.card + 1 < (3 * (n - b.card) - 3) / 2 ∧
      (∀ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (a ∩ (Finset.univ \ b)).card + 3 ≤ n - b.card) ∧
      b.card + 1 ≤ ((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card) →
    ∀ S ⊆ K, (∃ A ∈ S, A.card * A.card < n) →
      (∀ A ∈ S, n ≤ ((S.erase A).filter (fun B => (A ∩ B).Nonempty)).card) →
      ∃ c : Finset (Fin n) → Fin n,
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- H2: Pairwise `b`-collision narrow band (`D_b = 2`). For sufficiently large `n`, every large block
has a `b`-collision of multiplicity `≥ 2`, and some large block `b ∈ K` (`11 ≤ n - |b|`) has
`∀ x ∈ b, deg_{LU(b)}(x) ≤ 2`, with narrow band `|b| + 1 < (3u) / 2`, `∀ a ∈ LU(b), |a ∩ U| + 3 ≤ u`,
and `|b| + 1 ≤ |LU(b)|`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    (∀ b ∈ K, n ≤ 2 * b.card →
      ∃ x ∈ b, 2 ≤ (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ K, n ≤ 2 * b.card ∧ 11 ≤ n - b.card ∧
      (∀ x ∈ b, (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 2) ∧
      b.card + 1 < (3 * (n - b.card)) / 2 ∧
      (∀ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (a ∩ (Finset.univ \ b)).card + 3 ≤ n - b.card) ∧
      b.card + 1 ≤ ((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card) →
    ∀ S ⊆ K, (∃ A ∈ S, A.card * A.card < n) →
      (∀ A ∈ S, n ≤ ((S.erase A).filter (fun B => (A ∩ B).Nonempty)).card) →
      ∃ c : Finset (Fin n) → Fin n,
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- H3: High `b`-collision narrow band (`D_b ≥ 3`). For sufficiently large `n`, every large block
`b ∈ K` (`n ≤ 2 * |b|`) has `11 ≤ n - |b|`, some `x ∈ b` of `LU(b)`-degree `≥ 3`, satisfies the linear
narrow band `|b| < (3u - 5 + 3 * ((u - 2) / 2)) / 2` (asymptotically `|b| < (9 / 13) n`), satisfies
`∀ a ∈ LU(b), |a ∩ U| + 3 ≤ u`, and has `|b| + 1 ≤ |LU(b)|`. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    (∃ b ∈ K, n ≤ 2 * b.card) →
    (∀ b ∈ K, n ≤ 2 * b.card →
      11 ≤ n - b.card ∧
      (∃ x ∈ b, 3 ≤ (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) ∧
      b.card < (3 * (n - b.card) - 5 + 3 * (((n - b.card) - 2) / 2)) / 2 ∧
      (∀ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (a ∩ (Finset.univ \ b)).card + 3 ≤ n - b.card) ∧
      b.card + 1 ≤ ((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card) →
    ∀ S ⊆ K, (∃ A ∈ S, A.card * A.card < n) →
      (∀ A ∈ S, n ≤ ((S.erase A).filter (fun B => (A ∩ B).Nonempty)).card) →
      ∃ c : Finset (Fin n) → Fin n,
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.H1 := by
  intro h1 h2 h3
  filter_upwards [Filter.eventually_ge_atTop 30, h1, h2, h3] with n hn30 h1n h2n h3n
  intro K hsize hbig hK S hSK hsmall hdeg
  have hlin : ∀ a ∈ K, ∀ c ∈ K, a ≠ c → (a ∩ c).card ≤ 1 := fun a ha c hc hne =>
    OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.inter_card_le_one K hK ha hc hne
  have hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ K, i ∈ e ∧ j ∈ e := fun i j hij => by
    obtain ⟨e, he, _⟩ := hK i j hij
    exact ⟨e, he⟩
  have hu_eq : ∀ b : Finset (Fin n), (Finset.univ \ b).card = n - b.card := fun b => by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  -- 0. Close if any large block has small outside u ≤ 10
  by_cases hu10_ex : ∃ b ∈ K, n ≤ 2 * b.card ∧ (Finset.univ \ b).card ≤ 10
  · obtain ⟨b, hb, h2b, hu10⟩ := hu10_ex
    exact E19LargeNR1.color_core_of_full (by omega) hSK
      (E19LargeNR1.color_of_u_le_10 K b hn30 hb h2b hsize hlin hcov hu10)
  have hu11 : ∀ b ∈ K, n ≤ 2 * b.card → 11 ≤ (Finset.univ \ b).card := fun b hb h2b => by
    by_contra hlt; exact hu10_ex ⟨b, hb, h2b, by omega⟩
  -- 1. Close if any large block is disjoint from LU(b)
  by_cases hdisj : ∃ b ∈ K, n ≤ 2 * b.card ∧
      ∀ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), Disjoint a b
  · obtain ⟨b, hb, h2b, hd⟩ := hdisj
    have hu := hu11 b hb h2b
    have hbu := hu_eq b
    exact E19LargeNR1.color_core_of_full (by omega) hSK
      (E19LargeNR1.color_of_disjoint_large_block K b hb hsize hlin hcov (by omega) (by omega) hd)
  -- 2. Close if any large block has a second block spanning >= u - 2 vertices of U
  by_cases hspan : ∃ b ∈ K, n ≤ 2 * b.card ∧
      ∃ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (Finset.univ \ b).card - 2 ≤ (a ∩ (Finset.univ \ b)).card
  · obtain ⟨b, hb, h2b, a₀, ha₀, ha₀big⟩ := hspan
    have hu := hu11 b hb h2b
    have hbu := hu_eq b
    obtain ⟨cU, hcU⟩ := E19LargeNSecondBlockHall.color_LU_almost_spanning_U K b hb hlin (by omega) ha₀ ha₀big
    exact E19LargeNR1.color_core_of_full (by omega) hSK
      (E19LargeNR1.color_of_k_le_b K b hb hsize hlin hcov ⟨cU, hcU⟩ (by omega) (by omega) (by omega))
  -- 3. Close if any large block has |LU(b)| <= |b|
  by_cases hLUle : ∃ b ∈ K, n ≤ 2 * b.card ∧
      ((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card ≤ b.card
  · obtain ⟨b, hb, h2b, hcle⟩ := hLUle
    have hu := hu11 b hb h2b
    have hbu := hu_eq b
    let LU := (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
    refine E19LargeNR1.color_core_of_full (by omega) hSK
      (E19LargeNR1.color_of_k_le_b (k := LU.card) K b hb hsize hlin hcov ?_ hcle (by omega) (by omega))
    exact ⟨fun A => LU.equivFin A, fun A B hne _ heq => hne (LU.equivFin.injective heq)⟩
  -- 4. Close if any large block exceeds the linear Chang-Lawler + SmallOutsidePlus threshold
  by_cases hlin_big : ∃ b ∈ K, n ≤ 2 * b.card ∧
      (3 * (n - b.card) - 5 + 3 * (((n - b.card) - 2) / 2)) / 2 ≤ b.card
  · obtain ⟨b, hb, h2b, hbig_b⟩ := hlin_big
    have hu := hu11 b hb h2b
    have hbu := hu_eq b
    obtain ⟨cU, hcU⟩ := E19LargeNChangLawler.color_LU_linear K b hb hlin (by omega)
    have hq_le : (3 * (Finset.univ \ b).card - 5 + 3 * (((Finset.univ \ b).card - 2) / 2)) / 2 + 1 ≤ b.card + 1 := by
      rw [hbu]; omega
    have hb_ge_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by rw [hbu]; omega
    exact E19LargeNR1.color_core_of_full (by omega) hSK
      (E19LargeNR1.color_of_k_le_b_add_one K b hb hsize hlin hcov ⟨cU, hcU⟩ hq_le
        (by omega) (by omega) (E19LargeNR1.quad_of_u7_b_ge_u_add2 (by omega) hb_ge_u2))
  -- Universal obstructions now hold for every large block b ∈ K
  have hall_obs : ∀ b ∈ K, n ≤ 2 * b.card →
      11 ≤ n - b.card ∧
      (∃ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty) ∧
      (∀ a ∈ (K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (a ∩ (Finset.univ \ b)).card + 3 ≤ n - b.card) ∧
      b.card + 1 ≤ ((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card ∧
      b.card < (3 * (n - b.card) - 5 + 3 * (((n - b.card) - 2) / 2)) / 2 := by
    intro b hb h2b
    have hu := hu11 b hb h2b
    have hbu := hu_eq b
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      exact hdisj ⟨b, hb, h2b, fun a ha => Finset.disjoint_iff_inter_eq_empty.mpr (hno a ha)⟩
    · intro a ha
      by_contra hgt
      exact hspan ⟨b, hb, h2b, a, ha, by omega⟩
    · by_contra hlt
      exact hLUle ⟨b, hb, h2b, by omega⟩
    · by_contra hge
      exact hlin_big ⟨b, hb, h2b, by omega⟩
  -- 5. Case split by D_b(b) = 1 vs D_b(b) = 2 vs D_b(b) >= 3
  by_cases hD1 : ∃ b ∈ K, n ≤ 2 * b.card ∧
      ∀ x ∈ b, (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 1
  · obtain ⟨b, hb, h2b, hdeg1⟩ := hD1
    have hu := hu11 b hb h2b
    have hbu := hu_eq b
    have hobs := hall_obs b hb h2b
    obtain ⟨cU, hcU⟩ := E19LargeNChangLawler.color_LU_chang_lawler (db := 0) (q := (3 * (Finset.univ \ b).card - 3) / 2)
      K b hb hlin hdeg1 (by omega) (by omega) (by omega)
    by_cases hbig1p : (3 * (n - b.card) - 3) / 2 ≤ b.card + 1
    · have hb_ge_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by rw [hbu]; omega
      exact E19LargeNR1.color_core_of_full (by omega) hSK
        (E19LargeNR1.color_of_k_le_b_add_one K b hb hsize hlin hcov ⟨cU, hcU⟩
          (by rw [hbu]; omega) (by omega) (by omega) (E19LargeNR1.quad_of_u7_b_ge_u_add2 (by omega) hb_ge_u2))
    · exact h1n K hsize hK
        ⟨b, hb, h2b, hobs.1, hdeg1, hobs.2.1, by omega, hobs.2.2.1, hobs.2.2.2.1⟩ S hSK hsmall hdeg
  · have hall_ge2 : ∀ b ∈ K, n ≤ 2 * b.card →
        ∃ x ∈ b, 2 ≤ (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card := by
      intro b hb h2b
      by_contra hno; push Not at hno
      exact hD1 ⟨b, hb, h2b, fun x hx => by have := hno x hx; omega⟩
    by_cases hD2 : ∃ b ∈ K, n ≤ 2 * b.card ∧
        ∀ x ∈ b, (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 2
    · obtain ⟨b, hb, h2b, hdeg2⟩ := hD2
      have hu := hu11 b hb h2b
      have hbu := hu_eq b
      have hobs := hall_obs b hb h2b
      obtain ⟨cU, hcU⟩ := E19LargeNChangLawler.color_LU_chang_lawler (db := 1) (q := (3 * (Finset.univ \ b).card) / 2)
        K b hb hlin hdeg2 (by omega) (by omega) (by omega)
      by_cases hbig2 : (3 * (n - b.card)) / 2 ≤ b.card + 1
      · have hb_ge_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by rw [hbu]; omega
        exact E19LargeNR1.color_core_of_full (by omega) hSK
          (E19LargeNR1.color_of_k_le_b_add_one K b hb hsize hlin hcov ⟨cU, hcU⟩
            (by rw [hbu]; omega) (by omega) (by omega) (E19LargeNR1.quad_of_u7_b_ge_u_add2 (by omega) hb_ge_u2))
      · exact h2n K hsize hK hall_ge2
          ⟨b, hb, h2b, hobs.1, hdeg2, by omega, hobs.2.2.1, hobs.2.2.2.1⟩ S hSK hsmall hdeg
    · have hall_ge3 : ∀ b ∈ K, n ≤ 2 * b.card →
          ∃ x ∈ b, 3 ≤ (((K.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card := by
        intro b hb h2b
        by_contra hno; push Not at hno
        exact hD2 ⟨b, hb, h2b, fun x hx => by have := hno x hx; omega⟩
      obtain ⟨L₀, hL₀, _, hL₀2⟩ := hbig
      exact h3n K hsize hK ⟨L₀, hL₀, hL₀2⟩ (fun b hb h2b =>
        let hobs := hall_obs b hb h2b
        ⟨hobs.1, hall_ge3 b hb h2b, hobs.2.2.2.2, hobs.2.2.1, hobs.2.2.2.1⟩) S hSK hsmall hdeg

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2
