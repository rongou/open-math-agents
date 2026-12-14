import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Logic.Relation

/-!
# Proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`

Purely analytic proof that every complete linear space `(Fin 13, L)` with a block `b ∈ L`
of size `7 ≤ |b| ≤ 9` (leaving `u = 13 - |b| ∈ {4, 5, 6}` outside points) is `13`-colorable.
- For `|b| = 9` (`u = 4`): `|L_U| ≤ choose 4 2 = 6 < 9 = |b|`, closed directly by
  `E19H2Leaf.u4_colorable`.
- For `|b| = 8` (`u = 5`): closed by `E19H2Leaf.u5_colorable`.
- For `|b| = 7` (`u = 6`): closed by `E19H2Leaf.u6_colorable`.
-/

section

open Finset
open scoped Classical

namespace E19H3Near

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


/-- General small-outside coloring theorem:
Given a complete linear space `(Fin n, L)` with a block `b ∈ L`, let `U = univ \ b` and
`L_U = {a ∈ L \ {b} : 2 ≤ |a ∩ U|}`. If `I₀ ⊆ L_U` is a pairwise-disjoint subfamily disjoint
from `b`, `L_U \ I₀` admits a proper `k`-coloring, and `k + 1 ≤ |b|`, then `L` is `n`-colorable. -/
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


end E19H3Near

end

section

namespace E19H2Leaf

/-- Column index for `K_{3,3}` matching `r : Fin 3` on side `s : Bool` (`false` = even `i + r`,
`true` = odd `r - i`). -/
def k33Col (s : Bool) (r i : Fin 3) : Fin 3 :=
  if s then r - i else i + r

lemma k33Col_bij (s : Bool) (r : Fin 3) : Function.Bijective (k33Col s r) := by
  fin_cases s <;> fin_cases r <;> decide

lemma k33Col_cover (s : Bool) (i j : Fin 3) : ∃! r : Fin 3, k33Col s r i = j := by
  refine ⟨if s then j + i else j - i, ?_, ?_⟩
  · fin_cases s <;> fin_cases i <;> fin_cases j <;> decide
  · intro r hr; fin_cases s <;> fin_cases i <;> fin_cases j <;> fin_cases r <;> revert hr <;> decide

lemma k33Col_cross (r₁ r₂ : Fin 3) : ∃ i : Fin 3, k33Col false r₁ i = k33Col true r₂ i := by
  fin_cases r₁ <;> fin_cases r₂ <;> decide

lemma fin3_third (a b c : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : c = -(a + b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide

lemma fin3_neg_add_shift (a₁ a₂ r₁ : Fin 3) : -((a₁ + r₁) + (a₂ + r₁)) = -(a₁ + a₂) + r₁ := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases r₁ <;> decide

lemma fin3_eq_of_sub_eq_add (r₁ r₂ b₁ b₂ : Fin 3) (h1 : r₂ - b₁ = b₁ + r₁) (h2 : r₂ - b₂ = b₂ + r₁) :
    b₁ = b₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> revert h1 h2 <;> decide

lemma k33Col_no_both_sides :
    ∀ (r₁ r₂ a₁ b₁ a₂ b₂ : Fin 3), a₁ ≠ a₂ → b₁ ≠ b₂ →
      ((a₁ = b₁ ∧ k33Col false r₁ a₁ = k33Col true r₂ b₁) ∨ (a₁ ≠ b₁ ∧ k33Col false r₁ a₁ ≠ k33Col true r₂ b₁)) →
      ((a₁ = b₂ ∧ k33Col false r₁ a₁ = k33Col true r₂ b₂) ∨ (a₁ ≠ b₂ ∧ k33Col false r₁ a₁ ≠ k33Col true r₂ b₂)) →
      ((a₂ = b₁ ∧ k33Col false r₁ a₂ = k33Col true r₂ b₁) ∨ (a₂ ≠ b₁ ∧ k33Col false r₁ a₂ ≠ k33Col true r₂ b₁)) →
      ((a₂ = b₂ ∧ k33Col false r₁ a₂ = k33Col true r₂ b₂) ∨ (a₂ ≠ b₂ ∧ k33Col false r₁ a₂ ≠ k33Col true r₂ b₂)) →
      False := by
  intro r₁ r₂ a₁ b₁ a₂ b₂ hna hnb c1 c2 c3 c4
  have hcol_eq : ∀ b : Fin 3,
      ((a₁ = b ∧ a₁ + r₁ = r₂ - b) ∨ (a₁ ≠ b ∧ a₁ + r₁ ≠ r₂ - b)) →
      ((a₂ = b ∧ a₂ + r₁ = r₂ - b) ∨ (a₂ ≠ b ∧ a₂ + r₁ ≠ r₂ - b)) →
      r₂ - b = b + r₁ := by
    intro b h1 h2
    rcases h1 with ⟨rfl, hy⟩ | ⟨hnb1, hny1⟩
    · exact hy.symm
    · rcases h2 with ⟨rfl, hy⟩ | ⟨hnb2, hny2⟩
      · exact hy.symm
      · have hb := fin3_third a₁ a₂ b hna hnb1.symm hnb2.symm
        have hcol_ne : a₁ + r₁ ≠ a₂ + r₁ := fun h => hna (add_right_cancel h)
        have hy := fin3_third (a₁ + r₁) (a₂ + r₁) (r₂ - b) hcol_ne hny1.symm hny2.symm
        rw [hy, hb, fin3_neg_add_shift]
  have hb1 : r₂ - b₁ = b₁ + r₁ := hcol_eq b₁ c1 c3
  have hb2 : r₂ - b₂ = b₂ + r₁ := hcol_eq b₂ c2 c4
  exact hnb (fin3_eq_of_sub_eq_add r₁ r₂ b₁ b₂ hb1 hb2)

def swapFin6 (a b : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by dsimp only; split_ifs <;> subst_vars <;> first | rfl | contradiction
  right_inv x := by dsimp only; split_ifs <;> subst_vars <;> first | rfl | contradiction

lemma fin6_third_triple :
    ∀ S : Finset (Fin 6), S.card = 3 → (S ∩ {0, 1, 2}).card ≤ 1 → (S ∩ {0, 3, 4}).card ≤ 1 →
      S = {1, 3, 5} ∨ S = {1, 4, 5} ∨ S = {2, 3, 5} ∨ S = {2, 4, 5} := by
  decide

lemma swapFin6_trans_mem_012 (b1 b2 : Bool) (i : Fin 6) :
    let sw12 := if b1 then Equiv.refl (Fin 6) else swapFin6 1 2
    let sw34 := if b2 then Equiv.refl (Fin 6) else swapFin6 3 4
    sw12.symm (sw34.symm i) ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  fin_cases b1 <;> fin_cases b2 <;> fin_cases i <;> decide

lemma swapFin6_trans_mem_034 (b1 b2 : Bool) (i : Fin 6) :
    let sw12 := if b1 then Equiv.refl (Fin 6) else swapFin6 1 2
    let sw34 := if b2 then Equiv.refl (Fin 6) else swapFin6 3 4
    sw12.symm (sw34.symm i) ∈ ({0, 3, 4} : Finset (Fin 6)) ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) := by
  fin_cases b1 <;> fin_cases b2 <;> fin_cases i <;> decide

lemma swapFin6_trans_map_012 (b1 b2 : Bool) :
    let sw12 := if b1 then Equiv.refl (Fin 6) else swapFin6 1 2
    let sw34 := if b2 then Equiv.refl (Fin 6) else swapFin6 3 4
    ({0, 1, 2} : Finset (Fin 6)).map (sw12.trans sw34).toEmbedding = {0, 1, 2} := by
  fin_cases b1 <;> fin_cases b2 <;> decide

lemma swapFin6_trans_map_034 (b1 b2 : Bool) :
    let sw12 := if b1 then Equiv.refl (Fin 6) else swapFin6 1 2
    let sw34 := if b2 then Equiv.refl (Fin 6) else swapFin6 3 4
    ({0, 3, 4} : Finset (Fin 6)).map (sw12.trans sw34).toEmbedding = {0, 3, 4} := by
  fin_cases b1 <;> fin_cases b2 <;> decide

lemma swapFin6_trans_map_B3 (S : Finset (Fin 6))
    (hS : S = {1, 3, 5} ∨ S = {1, 4, 5} ∨ S = {2, 3, 5} ∨ S = {2, 4, 5}) :
    let sw12 := if decide ((1 : Fin 6) ∈ S) then Equiv.refl (Fin 6) else swapFin6 1 2
    let sw34 := if decide ((3 : Fin 6) ∈ S) then Equiv.refl (Fin 6) else swapFin6 3 4
    S.map (sw12.trans sw34).toEmbedding = {1, 3, 5} := by
  rcases hS with rfl | rfl | rfl | rfl <;> decide

lemma swapFin6_trans_symm_vals (b1 b2 : Bool) :
    let sw12 := if b1 then Equiv.refl (Fin 6) else swapFin6 1 2
    let sw34 := if b2 then Equiv.refl (Fin 6) else swapFin6 3 4
    sw12.symm (sw34.symm 5) = 5 ∧
    (b2 = true → sw12.symm (sw34.symm 3) = 3) ∧
    (b2 = false → sw12.symm (sw34.symm 4) = 3) ∧
    (b1 = true → sw12.symm (sw34.symm 1) = 1) ∧
    (b1 = false → sw12.symm (sw34.symm 2) = 1) := by
  fin_cases b1 <;> fin_cases b2 <;> decide

lemma fin6_three_triples_edges :
    ∀ p q : Fin 6, p ≠ q →
      ¬ (p ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ q ∈ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ (p ∈ ({0, 3, 4} : Finset (Fin 6)) ∧ q ∈ ({0, 3, 4} : Finset (Fin 6))) →
      ¬ (p ∈ ({1, 3, 5} : Finset (Fin 6)) ∧ q ∈ ({1, 3, 5} : Finset (Fin 6))) →
      (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 4) ∨
      (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) ∨
      (p = 2 ∧ q = 5) ∨ (p = 5 ∧ q = 2) ∨
      (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1) ∨
      (p = 2 ∧ q = 4) ∨ (p = 4 ∧ q = 2) ∨
      (p = 0 ∧ q = 5) ∨ (p = 5 ∧ q = 0) := by
  intro p q; fin_cases p <;> fin_cases q <;> simp

end E19H2Leaf

end

section

open Finset
open scoped Classical

namespace E19H2Leaf

/- ## Section 1: Equal-palette upgrade `color_of_small_outside_eq` and `color_of_class_list` -/

/-- Upgrade of `E19H3Near.color_of_small_outside` to the boundary `k = |b|` (with `I₀ = ∅`):
if `L_U` admits a proper `|b|`-coloring with at least `|b₀|` non-full color classes (where `b₀`
is the set of points in `b` lying on no line of `L_U`), then `L` is `n`-colorable. -/
theorem color_of_small_outside_eq {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu1 : 1 ≤ (Finset.univ \ b).card)
    (cU : ↑((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) → Fin b.card)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hnonfull :
      (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card), x ∉ a)).card ≤
      ((Finset.univ : Finset (Fin b.card)).filter (fun c =>
        ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).attach.filter
          (fun A => cU A = c)).biUnion (fun A => A.1 ∩ (Finset.univ \ b))).card <
        (Finset.univ \ b).card)).card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let k : ℕ := b.card
  have hb2 : 2 ≤ b.card := hsize b hb
  -- If any color in Fin k is unused on LU, compress to Fin (k - 1) and apply color_of_small_outside
  by_cases hempty : ∃ c₀ : Fin k, ∀ A : LU, cU A ≠ c₀
  · obtain ⟨c₀, hc₀⟩ := hempty
    have hcU' : ∃ c' : ↑(LU \ ∅) → Fin (k - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B := by
      refine ⟨fun A =>
        let v := cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
        if hlt : v.val < c₀.val then ⟨v.val, by have := c₀.isLt; omega⟩
        else ⟨v.val - 1, by
          have hne : v ≠ c₀ := hc₀ ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
          have hv := v.isLt
          have hne' : v.val ≠ c₀.val := fun h => hne (Fin.ext h)
          omega⟩, ?_⟩
      intro A B hne hmeet heq
      have hne' : (⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ : LU) ≠ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩ :=
        fun h => hne (Subtype.ext (congrArg (fun z : LU => z.1) h))
      have hcv := hcU_prop _ _ hne' hmeet
      set vA := cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
      set vB := cU ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
      have hneA : vA.val ≠ c₀.val := fun h => hc₀ _ (Fin.ext h)
      have hneB : vB.val ≠ c₀.val := fun h => hc₀ _ (Fin.ext h)
      have hval := congrArg Fin.val heq
      change (if hlt : vA.val < c₀.val then (⟨vA.val, _⟩ : Fin (k - 1)) else ⟨vA.val - 1, _⟩).val =
        (if hlt : vB.val < c₀.val then (⟨vB.val, _⟩ : Fin (k - 1)) else ⟨vB.val - 1, _⟩).val at hval
      split_ifs at hval <;> (dsimp only at hval; exact hcv (Fin.ext (by omega)))
    exact E19H3Near.color_of_small_outside L b hb hsize hlin hcov ∅
      (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun _ h => (Finset.notMem_empty _ h).elim) hcU' (by dsimp only [k]; omega)
  push Not at hempty
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  let F : ℕ := u - 1
  have h1kF : 1 + k + F = n := by dsimp only [k, F, u, U] at *; omega
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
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
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact (hG_mem p).mp (Finset.mem_filter.mp hp).1 |>.2.1)
  -- Points b₀ ⊆ b that lie on no line of LU
  let b₀ : Finset (Fin n) := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  have hb₀_G : ∀ x ∈ b₀, ∀ y ∈ U, (x, y) ∈ G := by
    intro x hx y hyU
    have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
    have hx_nLU : ∀ a ∈ LU, x ∉ a := (Finset.mem_filter.mp hx).2
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
    have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
    have he_nLU : e ∉ LU := fun h => hx_nLU e h hxe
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
  -- Every x ∈ b \ b₀ has degree in G at most u - 2 ≤ F
  have hG_deg_non_b₀ : ∀ x ∈ b, x ∉ b₀ → (G.filter (fun p => p.1 = x)).card ≤ F := by
    intro x hxb hnb₀
    have hex : ∃ a ∈ LU, x ∈ a := by
      by_contra hall; push Not at hall
      exact hnb₀ (Finset.mem_filter.mpr ⟨hxb, hall⟩)
    obtain ⟨a, haLU, hxa⟩ := hex
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    have hsub : (G.filter (fun p => p.1 = x)).image Prod.snd ⊆ U \ (a ∩ U) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpG, hpx⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hyU, hpairL⟩ := (hG_mem p).mp hpG
      refine Finset.mem_sdiff.mpr ⟨hyU, fun hyaU => ?_⟩
      have hya : p.2 ∈ a := (Finset.mem_inter.mp hyaU).1
      have ha3 : 3 ≤ a.card := by
        have hxn : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
        have hle : (insert x (a ∩ U)).card ≤ a.card :=
          Finset.card_le_card (Finset.insert_subset hxa Finset.inter_subset_left)
        rw [Finset.card_insert_of_notMem hxn] at hle; omega
      have hne : a ≠ {p.1, p.2} := fun h => by
        rw [h, Finset.card_pair (hne_of_bU p.1 (hpx ▸ hxb) p.2 hyU)] at ha3; omega
      have hsub2 : ({p.1, p.2} : Finset (Fin n)) ⊆ a ∩ {p.1, p.2} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hpx, hxa, hya])
      have h2le : 2 ≤ (a ∩ {p.1, p.2}).card :=
        (Finset.card_pair (hne_of_bU p.1 (hpx ▸ hxb) p.2 hyU)).symm ▸ Finset.card_le_card hsub2
      have := hlin a haL {p.1, p.2} hpairL hne
      omega
    have hcard_eq : (G.filter (fun p => p.1 = x)).card = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
      rw [Finset.card_image_of_injOn]
      intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
    rw [hcard_eq]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right] at hle
    dsimp only [F, u] at *; omega
  -- Ty and Sy counts for each y ∈ U
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    have hex_pt : ∀ a ∈ Ty y ∪ Sy y, ∃ w ∈ U.erase y, w ∈ a := by
      intro a ha
      have haLU : a ∈ LU ∧ y ∈ a := by
        rcases Finset.mem_union.mp ha with h | h <;> exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
      have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU.1).2
      have hy_in : y ∈ a ∩ U := Finset.mem_inter.mpr ⟨haLU.2, hyU⟩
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
      dsimp only [pick] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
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
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp h₂' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
      have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin a₁ ha1L a₂ ha2L hne
      omega
    calc (Ty y ∪ Sy y).card = ((Ty y ∪ Sy y).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (fun w hw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pick]; rw [dif_pos ha]; exact (hex_pt a ha).choose_spec.1)
      _ = u - 1 := Finset.card_erase_of_mem hyU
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
      · rintro ⟨⟨hx', hy', hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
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
        exact ⟨e, Finset.mem_filter.mpr ⟨heLU, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx; dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1.1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1.1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha1.2, (Finset.mem_filter.mp hx₁).1⟩
          · exact Finset.mem_inter.mpr ⟨heq ▸ ha2.2, (Finset.mem_filter.mp hx₂).1⟩
        have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have := hlin a haL b hb hab; omega
      · intro a ha
        obtain ⟨haLU, hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL : ({x, y} : Finset (Fin n)) ∈ L := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 := (Finset.mem_filter.mp haLU).2
            have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have hle : (insert x (a ∩ U)).card ≤ a.card :=
              Finset.card_le_card (Finset.insert_subset hxa Finset.inter_subset_left)
            rw [Finset.card_insert_of_notMem hx_nU] at hle; omega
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
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha'1.1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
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
  -- Color classes of cU on LU
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  have hclass_pos : ∀ c : Fin k, 1 ≤ (classC c).card := by
    intro c
    obtain ⟨A, hAc⟩ := hempty c
    exact Finset.card_pos.mpr ⟨A.1, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hAc⟩, rfl⟩⟩
  have hBcov_le : ∀ c : Fin k, (Bcov c).card ≤ (classC c).card := by
    intro c
    calc (Bcov c).card ≤ ∑ a ∈ classC c, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ classC c, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp A.2).1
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
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h))
          (Finset.nonempty_iff_ne_empty.mpr hne_int) (hc1.trans hc2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisjA (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    rw [Finset.card_biUnion hdisj]
    calc 2 * (classC c).card = ∑ _a ∈ classC c, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ classC c, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp A.2).2
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  have hb₀_nBcov : ∀ x ∈ b₀, ∀ c : Fin k, x ∉ Bcov c := by
    intro x hxb₀ c hxB
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxB
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp haC
    exact (Finset.mem_filter.mp hxb₀).2 A.1 A.2 (Finset.mem_inter.mp hxa).1
  -- Inject b₀ into the non-full colors
  let nonFull : Finset (Fin k) := Finset.univ.filter (fun c => (Ucov c).card < u)
  have hUcov_eq : ∀ c : Fin k,
      Ucov c = (LU.attach.filter (fun A => cU A = c)).biUnion (fun A => A.1 ∩ U) := by
    intro c; ext z
    simp only [Ucov, classC, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨a, ⟨A, hAc, rfl⟩, hz⟩; exact ⟨A, hAc, hz⟩
    · rintro ⟨A, hAc, hz⟩; exact ⟨A.1, ⟨A, hAc, rfl⟩, hz⟩
  have hb₀_le_nf : b₀.card ≤ nonFull.card := by
    have heq : nonFull = (Finset.univ : Finset (Fin b.card)).filter (fun c =>
        ((LU.attach.filter (fun A => cU A = c)).biUnion (fun A => A.1 ∩ U)).card < u) := by
      ext c; simp only [nonFull, Finset.mem_filter, Finset.mem_univ, true_and, hUcov_eq]
    rw [heq]; exact hnonfull
  have hne_emb : Nonempty (↥b₀ ↪ ↥nonFull) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hb₀_le_nf)
  let emb : ↥b₀ ↪ ↥nonFull := Classical.choice hne_emb
  let desig : Fin k → Option (Fin n) := fun c =>
    if h : ∃ x : ↥b₀, (emb x).1 = c then some h.choose.1 else none
  have hdesig_spec : ∀ c x, desig c = some x → x ∈ b₀ ∧ (Ucov c).card < u := by
    intro c x hx
    dsimp only [desig] at hx
    split_ifs at hx with h
    injection hx with hxe
    have hx0 := h.choose.2
    have hnf := (emb h.choose).2
    rw [h.choose_spec] at hnf
    exact ⟨hxe ▸ hx0, (Finset.mem_filter.mp hnf).2⟩
  have hdesig_cov : ∀ x ∈ b₀, ∃ c : Fin k, desig c = some x := by
    intro x hx
    let c : Fin k := (emb ⟨x, hx⟩).1
    refine ⟨c, ?_⟩
    have hex : ∃ x' : ↥b₀, (emb x').1 = c := ⟨⟨x, hx⟩, rfl⟩
    dsimp only [desig]; rw [dif_pos hex]
    congr 1
    have hinj := emb.injective (Subtype.ext hex.choose_spec)
    exact congrArg Subtype.val hinj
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
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) ∧
      (∀ c : Fin k, c.val < j → ∀ x, desig c = some x →
        ∃ c' : Fin k, c'.val < j ∧ ∃ y, (x, y) ∈ M c') := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, fun y _ => by simp, fun c hc => by omega⟩
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneed, hMdesig⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedCnt : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let Need : Finset (Fin n) := (U \ Ucov c₀).filter (fun y => matchedCnt y < need y)
      -- Seed matching M_init of size 0 or 1 covering designated x₀ ∈ b₀ if not yet covered
      have hex_seed : ∃ (M_init : Finset (Fin n × Fin n)) (Y_init : Finset (Fin n)),
          M_init ⊆ G ∧ Disjoint M_init prevE ∧
          (∀ e₁ ∈ M_init, ∀ e₂ ∈ M_init, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M_init, e.1 ∉ Bcov c₀ ∧ e.2 ∈ Y_init) ∧
          Y_init ⊆ U \ Ucov c₀ ∧
          (∀ y ∈ Y_init, ∃ x, (x, y) ∈ M_init) ∧
          M_init.card = Y_init.card ∧
          (∀ x, desig c₀ = some x → (∃ y, (x, y) ∈ M_init) ∨ (∃ c' : Fin k, c'.val < j ∧ ∃ y, (x, y) ∈ M c')) := by
        cases hdes : desig c₀ with
        | none =>
          refine ⟨∅, ∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
            Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, rfl,
            fun _ h => by simp at h⟩
        | some x₀ =>
          by_cases hcov_prev : ∃ c' : Fin k, c'.val < j ∧ ∃ y, (x₀, y) ∈ M c'
          · refine ⟨∅, ∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
              fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
              Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, rfl,
              fun x hx => by injection hx with hx'; subst hx'; exact Or.inr hcov_prev⟩
          · obtain ⟨hx₀b₀, hnf⟩ := hdesig_spec c₀ x₀ hdes
            have hUdiff_pos : 0 < (U \ Ucov c₀).card := by
              rw [Finset.card_sdiff_of_subset (hUcov_sub c₀)]; dsimp only [u] at *; omega
            obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hUdiff_pos
            have hy₀U : y₀ ∈ U := (Finset.mem_sdiff.mp hy₀).1
            have hx₀y₀G : (x₀, y₀) ∈ G := hb₀_G x₀ hx₀b₀ y₀ hy₀U
            have hx₀y₀_nprev : (x₀, y₀) ∉ prevE := by
              intro hmem
              obtain ⟨c', hc', heM⟩ := Finset.mem_biUnion.mp hmem
              exact hcov_prev ⟨c', (Finset.mem_filter.mp hc').2, y₀, heM⟩
            refine ⟨{(x₀, y₀)}, {y₀}, Finset.singleton_subset_iff.mpr hx₀y₀G,
              Finset.disjoint_singleton_left.mpr hx₀y₀_nprev,
              fun e₁ h₁ e₂ h₂ hne => by
                rw [Finset.mem_singleton] at h₁ h₂; exact (hne (h₁.trans h₂.symm)).elim,
              fun e he => by
                rw [Finset.mem_singleton] at he; subst he
                exact ⟨hb₀_nBcov x₀ hx₀b₀ c₀, Finset.mem_singleton_self y₀⟩,
              Finset.singleton_subset_iff.mpr hy₀,
              fun y hy => by rw [Finset.mem_singleton] at hy; subst hy; exact ⟨x₀, Finset.mem_singleton_self _⟩,
              by simp,
              fun x hx => by
                injection hx with hx'; subst hx'
                exact Or.inl ⟨y₀, Finset.mem_singleton_self _⟩⟩
      obtain ⟨M_init, Y_init, hMiG, hMiprev, hMim, hMiav, hYi_sub, hYicov, hMicard, hMidesig⟩ := hex_seed
      -- Greedily extend M_init to cover Need \ Y_init
      have hex_M₀ : ∀ W ⊆ Need \ Y_init, ∃ M₀ : Finset (Fin n × Fin n),
          M_init ⊆ M₀ ∧ M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₀, e.1 ∉ Bcov c₀ ∧ e.2 ∈ W ∪ Y_init) ∧
          (∀ y ∈ W ∪ Y_init, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = (W ∪ Y_init).card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          refine ⟨M_init, Finset.Subset.refl _, hMiG, hMiprev, hMim, ?_, ?_, ?_⟩
          · intro e he; rw [Finset.empty_union]; exact hMiav e he
          · intro y hy; rw [Finset.empty_union] at hy; exact hYicov y hy
          · rw [Finset.empty_union]; exact hMicard
        | @insert y W' hyW' ihW =>
          intro hWsub
          obtain ⟨M₀, hM₀i, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, hM₀card⟩ :=
            ihW ((Finset.subset_insert y W').trans hWsub)
          have hyDiffY : y ∈ Need \ Y_init := hWsub (Finset.mem_insert_self y W')
          have hyNeed : y ∈ Need := (Finset.mem_sdiff.mp hyDiffY).1
          have hy_nYi : y ∉ Y_init := (Finset.mem_sdiff.mp hyDiffY).2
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
              exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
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
          have hy_nWY : y ∉ W' ∪ Y_init := fun h => by
            rcases Finset.mem_union.mp h with h | h
            · exact hyW' h
            · exact hy_nYi h
          have hWY_le : (W' ∪ Y_init).card + 1 ≤ (U \ Ucov c₀).card := by
            have hsub : insert y (W' ∪ Y_init) ⊆ U \ Ucov c₀ := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hyDiff
              · rcases Finset.mem_union.mp hz' with hzW | hzY
                · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hWsub (Finset.mem_insert_of_mem hzW))).1).1
                · exact hYi_sub hzY
            have hle := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hy_nWY] at hle
          have hUdiff : (U \ Ucov c₀).card + (Ucov c₀).card = u :=
            Finset.card_sdiff_add_card_eq_card (hUcov_sub c₀)
          have hForb_lt : Forb.card < b.card := by
            have h1 : Forb.card ≤ badX.card + usedX.card + (Bcov c₀).card + (M₀.image Prod.fst).card := by
              dsimp only [Forb]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have h2 : (M₀.image Prod.fst).card ≤ (W' ∪ Y_init).card :=
              Finset.card_image_le.trans (le_of_eq hM₀card)
            have h3 := hBcov_le c₀
            have h4 := hUcov_ge c₀
            have h5 := hclass_pos c₀
            have hneed_pos : 0 < need y := by omega
            have hneed_eq : need y = b.card - (Ty y).card - (u - 1) := rfl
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
            exact hx_not_used (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxyM, rfl⟩, rfl⟩⟩)
          have hxy_nM0 : (x, y) ∉ M₀ := fun h => hx_not_M0 (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)
          refine ⟨insert (x, y) M₀, hM₀i.trans (Finset.subset_insert _ _),
            Finset.insert_subset hxyG hM₀G, Finset.disjoint_insert_left.mpr ⟨hxy_nprev, hM₀prev⟩, ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact (hne rfl).elim
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₂, h₂', h.symm⟩),
                fun h => hy_nWY (by dsimp only at h; rw [h]; exact (hM₀av e₂ h₂').2)⟩
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₁, h₁', h⟩),
                fun h => hy_nWY (by dsimp only at h; rw [← h]; exact (hM₀av e₁ h₁').2)⟩
            · exact hM₀m e₁ h₁' e₂ h₂' hne
          · intro e he
            rw [Finset.insert_union]
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_not_Bcov, Finset.mem_insert_self y _⟩
            · exact ⟨(hM₀av e he').1, Finset.mem_insert_of_mem (hM₀av e he').2⟩
          · intro z hz
            rw [Finset.insert_union] at hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM₀cov z hz'; exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.insert_union, Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hy_nWY, hM₀card]
      obtain ⟨M₀, hM₀i, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, _⟩ := hex_M₀ (Need \ Y_init) (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀G; exact hMG c]
      · intro c hc; dsimp only [M']; rw [if_neg (fun h => by rw [h] at hc; dsimp only [c₀] at hc; omega)]
        exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀m; exact hMmatch c]
      · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
        · subst hc
          refine ⟨(hM₀av e he).1, ?_⟩
          rcases Finset.mem_union.mp (hM₀av e he).2 with h1 | h2
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1).2
          · exact (Finset.mem_sdiff.mp (hYi_sub h2)).2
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
        · rw [if_neg h1, if_neg h2]; exact hMdisj c₁ c₂ hne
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
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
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
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := by rintro rfl; exact hy0 (by simpa [M'] using hx)
              have hlt' : c.val < j := by have : c.val ≠ j := fun h => hne (Fin.ext h); omega
              exact ⟨hlt', by simpa [M', hne] using hx⟩
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
              exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
        rw [havail_eq, hmatch_eq]
        by_cases hlt : matchedCnt y < need y
        · by_cases hy0 : y ∉ Ucov c₀
          · have hyN : y ∈ Need := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy0⟩, hlt⟩
            have hyU' : y ∈ (Need \ Y_init) ∪ Y_init := by
              by_cases hY : y ∈ Y_init
              · exact Finset.mem_union_right _ hY
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyN, hY⟩)
            rw [if_pos hy0, if_pos (hM₀cov y hyU')]
            change min (need y) _ ≤ matchedCnt y at hprev; omega
          · rw [if_neg hy0]; change min (need y) _ ≤ matchedCnt y at hprev; omega
        · omega
      · intro c hc x hcx
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
        · obtain ⟨c', hc', y, hyM⟩ := hMdesig c hlt x hcx
          have hne : c' ≠ c₀ := fun h => by rw [h] at hc'; dsimp only [c₀] at hc'; omega
          exact ⟨c', Nat.lt_succ_of_lt hc', y, by dsimp only [M']; rw [if_neg hne]; exact hyM⟩
        · have hceq : c = c₀ := Fin.ext heq
          rcases hMidesig x (hceq ▸ hcx) with ⟨y, hy⟩ | ⟨c', hc', y, hyM⟩
          · exact ⟨c₀, Nat.lt_succ_self _, y, by dsimp only [M']; rw [if_pos rfl]; exact hM₀i hy⟩
          · have hne : c' ≠ c₀ := fun h => by rw [h] at hc'; dsimp only [c₀] at hc'; omega
            exact ⟨c', Nat.lt_succ_of_lt hc', y, by dsimp only [M']; rw [if_neg hne]; exact hyM⟩
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneed, hMdesig⟩ := hex_M k le_rfl
  let allM : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ allM
  -- Bound degrees of G' by F = u - 1 on both sides
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ F := by
    intro x
    by_cases hxb : x ∈ b
    · by_cases hxb₀ : x ∈ b₀
      · obtain ⟨c, hcx⟩ := hdesig_cov x hxb₀
        obtain ⟨c', _, y, hyM⟩ := hMdesig c c.isLt x hcx
        have hmem_allM : (x, y) ∈ allM.filter (fun e => e.1 = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c', Finset.mem_univ _, hyM⟩, rfl⟩
        have hsub_G : allM.filter (fun e => e.1 = x) ⊆ G.filter (fun e => e.1 = x) := by
          intro e he
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
          obtain ⟨c'', _, heM⟩ := Finset.mem_biUnion.mp h1
          exact Finset.mem_filter.mpr ⟨hMG c'' heM, h2⟩
        have hsdiff : G'.filter (fun e => e.1 = x) =
            G.filter (fun e => e.1 = x) \ allM.filter (fun e => e.1 = x) := by
          ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [hsdiff, Finset.card_sdiff_of_subset hsub_G]
        have hpos : 1 ≤ (allM.filter (fun e => e.1 = x)).card := Finset.card_pos.mpr ⟨(x, y), hmem_allM⟩
        have hle := hG_deg_x x
        dsimp only [F]; omega
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
          (hG_deg_non_b₀ x hxb hxb₀)
    · have hempty : G'.filter (fun e => e.1 = x) = ∅ := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heG, _⟩, rfl⟩; exact hxb ((hG_mem e).mp heG).1
      rw [hempty]; simp
  have hG'_R : ∀ y : Fin n, (G'.filter (fun e => e.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · have havail_ge : k - ((Ty y).card + (Sy y).card) ≤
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
            Finset.univ.filter (fun c : Fin k => ¬ y ∈ Ucov c) := by ext c; simp
        rw [heq]; omega
      have hTS := hTy_add_Sy y hyU
      have hdeg_y := hG_deg_y y hyU
      have hneed_le_avail : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        have hkb : b.card = k := rfl
        dsimp only [need, F]; omega
      have hmatched_ge : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card := by
        have h := hMneed y hyU; rwa [min_eq_left hneed_le_avail] at h
      have hallM_ge : need y ≤ (allM.filter (fun e => e.2 = y)).card := by
        let Cset := Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)
        let pickE : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Cset then ((Finset.mem_filter.mp h).2.2.choose, y) else (y, y)
        have hinj : Set.InjOn pickE Cset := by
          intro c₁ h₁ c₂ h₂ heq
          have h₁' : c₁ ∈ Cset := Finset.mem_coe.mp h₁
          have h₂' : c₂ ∈ Cset := Finset.mem_coe.mp h₂
          by_contra hne
          dsimp only [pickE] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne)
            (Finset.mem_filter.mp h₁').2.2.choose_spec (heq ▸ (Finset.mem_filter.mp h₂').2.2.choose_spec)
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
      dsimp only [need] at hallM_ge; omega
    · have hempty : G'.filter (fun e => e.2 = y) = ∅ := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heG, _⟩, rfl⟩; exact hyU ((hG_mem e).mp heG).2.1
      rw [hempty]; simp
  obtain ⟨cG', hcG'L, hcG'R⟩ := E19H3Near.bipartite_edge_coloring G' F hG'_L hG'_R
  have hex_pair : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = {p.1, p.2} := by
    intro a ha hab haLU
    obtain ⟨x, hxb, y, hyU, heq⟩ := hclass a ha hab haLU
    exact ⟨(x, y), (hG_mem (x, y)).mpr ⟨hxb, hyU, heq ▸ ha⟩, heq⟩
  let c : L → Fin n := fun A =>
    if h1 : A.1 = b then ⟨0, by omega⟩
    else if h2 : A.1 ∈ LU then ⟨1 + (cU ⟨A.1, h2⟩).val, by have := (cU ⟨A.1, h2⟩).isLt; omega⟩
    else
      let p := (hex_pair A.1 A.2 h1 h2).choose
      let hpG := (hex_pair A.1 A.2 h1 h2).choose_spec.1
      if h3 : ∃ c₀ : Fin k, p ∈ M c₀ then ⟨1 + h3.choose.val, by have := h3.choose.isLt; omega⟩
      else
        let hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
          obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
        ⟨1 + k + (cG' ⟨p, hpG'⟩).val, by have := (cG' ⟨p, hpG'⟩).isLt; omega⟩
  have hc_case : ∀ A : L,
      (A.1 = b ∧ (c A).val = 0) ∨
      (∃ h2 : A.1 ∈ LU, (c A).val = 1 + (cU ⟨A.1, h2⟩).val ∧ (c A).val ≤ k) ∨
      (∃ p ∈ G, A.1 = {p.1, p.2} ∧ ∃ c₀ : Fin k, p ∈ M c₀ ∧ (c A).val = 1 + c₀.val ∧ (c A).val ≤ k) ∨
      (∃ p, ∃ hpG' : p ∈ G', A.1 = {p.1, p.2} ∧ (c A).val = 1 + k + (cG' ⟨p, hpG'⟩).val) := by
    intro A
    by_cases h1 : A.1 = b
    · exact Or.inl ⟨h1, by dsimp only [c]; rw [dif_pos h1]⟩
    · by_cases h2 : A.1 ∈ LU
      · refine Or.inr (Or.inl ⟨h2, ?_, ?_⟩)
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]; dsimp only; have := (cU ⟨A.1, h2⟩).isLt; omega
      · set p := (hex_pair A.1 A.2 h1 h2).choose
        have hpG : p ∈ G := (hex_pair A.1 A.2 h1 h2).choose_spec.1
        have hpEq : A.1 = {p.1, p.2} := (hex_pair A.1 A.2 h1 h2).choose_spec.2
        by_cases h3 : ∃ c₀ : Fin k, p ∈ M c₀
        · refine Or.inr (Or.inr (Or.inl ⟨p, hpG, hpEq, h3.choose, h3.choose_spec, ?_, ?_⟩))
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only; have := h3.choose.isLt; omega
        · have hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
            obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
          refine Or.inr (Or.inr (Or.inr ⟨p, hpG', hpEq, ?_⟩))
          dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
  have hLU_M_clash : ∀ (X Y : L) (hX : X.1 ∈ LU) (p : Fin n × Fin n) (hpG : p ∈ G)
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
  refine ⟨c, fun A B hne hmeet hcol => ?_⟩
  have hval := congrArg Fin.val hcol
  rcases hc_case A with ⟨hA1, hAv⟩ | ⟨hA2, hAv, hAle⟩ | ⟨pA, hpAG, hAeq, cA, hpAM, hAv, hAle⟩ | ⟨pA, hpAG', hAeq, hAv⟩ <;>
    rcases hc_case B with ⟨hB1, hBv⟩ | ⟨hB2, hBv, hBle⟩ | ⟨pB, hpBG, hBeq, cB, hpBM, hBv, hBle⟩ | ⟨pB, hpBG', hBeq, hBv⟩
  · exact hne (Subtype.ext (hA1.trans hB1.symm))
  · omega
  · omega
  · omega
  · omega
  · exact hcU_prop ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : LU => z.1) h))) hmeet (Fin.ext (by omega))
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

/-- Master bridge: color `L` given a `List` of independent classes covering `L_U` of length `≤ |b|`,
requiring at least `|b₀|` classes to cover `< u` points of `U` when `cls.length = |b|`. -/
lemma color_of_class_list {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu1 : 1 ≤ (Finset.univ \ b).card)
    (cls : List (Finset (Finset (Fin n))))
    (hlen : cls.length ≤ b.card)
    (hcover : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), ∃ C ∈ cls, a ∈ C)
    (hindep : ∀ C ∈ cls, ∀ a₁ ∈ C, ∀ a₂ ∈ C, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hnonfull : cls.length = b.card →
      (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), x ∉ a)).card ≤
      cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ (Finset.univ \ b))).card < (Finset.univ \ b).card))) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have hex_idx : ∀ A : LU, ∃ i : Fin cls.length, A.1 ∈ cls[i.val] := by
    intro A
    obtain ⟨C, hC, hAC⟩ := hcover A.1 A.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    exact ⟨⟨i, hi⟩, hAC⟩
  let cU : LU → Fin cls.length := fun A => (hex_idx A).choose
  have hcU_mem : ∀ A : LU, A.1 ∈ cls[(cU A).val] := fun A => (hex_idx A).choose_spec
  have hcU_prop : ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
    intro A B hne hmeet hcol
    have hget : cls[(cU B).val] = cls[(cU A).val] := by simp [hcol]
    have hdisj := hindep cls[(cU A).val] (List.getElem_mem _) A.1 (hcU_mem A) B.1
      (hget ▸ hcU_mem B) (fun h => hne (Subtype.ext h))
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hmeet
    exact Finset.not_nonempty_empty hmeet
  rcases Nat.lt_or_eq_of_le hlen with hlt | heq
  · refine E19H3Near.color_of_small_outside (k := cls.length) L b hb hsize hlin hcov ∅
      (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun _ h => (Finset.notMem_empty _ h).elim) ?_ (by omega)
    refine ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hne hmeet => ?_⟩
    exact hcU_prop _ _ (fun h => hne (Subtype.ext (congrArg (fun z : LU => z.1) h))) hmeet
  · let eFin : Fin cls.length ≃ Fin b.card := finCongr heq
    let cU' : LU → Fin b.card := fun A => eFin (cU A)
    have hcU'_prop : ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → cU' A ≠ cU' B :=
      fun A B hne hmeet h => hcU_prop A B hne hmeet (eFin.injective h)
    refine color_of_small_outside_eq L b hb hsize hlin hcov hu1 cU' hcU'_prop ?_
    have hcount_eq :
        cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
        ((Finset.univ : Finset (Fin cls.length)).filter
          (fun i => ((cls[i.val]).biUnion (fun a => a ∩ U)).card < U.card)).card := by
      have h1 : cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
          ((List.finRange cls.length).filter
            (fun i => decide (((cls[i.val]).biUnion (fun a => a ∩ U)).card < U.card))).length := by
        rw [List.countP_eq_length_filter]
        have hmap : cls = (List.finRange cls.length).map (fun i => cls[i.val]) := by
          apply List.ext_getElem (by simp)
          intro i h1 h2; simp
        conv_lhs => rw [hmap]
        rw [List.filter_map, List.length_map]; rfl
      rw [h1]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange cls.length).filter _)]
      congr 1; ext i
      simp
    have hnf_le :
        ((Finset.univ : Finset (Fin cls.length)).filter
          (fun i => ((cls[i.val]).biUnion (fun a => a ∩ U)).card < U.card)).card ≤
        ((Finset.univ : Finset (Fin b.card)).filter (fun c =>
          ((LU.attach.filter (fun A => cU' A = c)).biUnion (fun A => A.1 ∩ U)).card < U.card)).card := by
      let S1 := (Finset.univ : Finset (Fin cls.length)).filter
        (fun i => ((cls[i.val]).biUnion (fun a => a ∩ U)).card < U.card)
      have hsub : S1.image eFin ⊆ (Finset.univ : Finset (Fin b.card)).filter (fun c =>
          ((LU.attach.filter (fun A => cU' A = c)).biUnion (fun A => A.1 ∩ U)).card < U.card) := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hbi : (LU.attach.filter (fun A => cU' A = eFin i)).biUnion (fun A => A.1 ∩ U) ⊆
            (cls[i.val]).biUnion (fun a => a ∩ U) := by
          intro z hz
          obtain ⟨A, hA, hzA⟩ := Finset.mem_biUnion.mp hz
          have hci : cU A = i := eFin.injective (Finset.mem_filter.mp hA).2
          exact Finset.mem_biUnion.mpr ⟨A.1, hci ▸ hcU_mem A, hzA⟩
        exact (Finset.card_le_card hbi).trans_lt (Finset.mem_filter.mp hi).2
      calc S1.card = (S1.image eFin).card := (Finset.card_image_of_injective S1 eFin.injective).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact (hnonfull heq).trans (hcount_eq ▸ hnf_le)

/- ## Section 2: `Fin m` Projection, Double Counting, `P₃` Lemma, and Venn Relabeling -/

/-- Relabel `Fin m` to send a subset `A` to any target subset `B` of the same cardinality. -/
lemma exists_equiv_image_eq {m : ℕ} (A B : Finset (Fin m)) (hcard : A.card = B.card) :
    ∃ σ : Fin m ≃ Fin m, A.map σ.toEmbedding = B := by
  have hc : (Aᶜ : Finset (Fin m)).card = (Bᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  obtain ⟨e1⟩ := Fintype.card_eq.mp (show Fintype.card ↥A = Fintype.card ↥B by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  obtain ⟨e2⟩ := Fintype.card_eq.mp (show Fintype.card ↥(Aᶜ) = Fintype.card ↥(Bᶜ) by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hc)
  let toFun : Fin m → Fin m := fun x =>
    if h : x ∈ A then (e1 ⟨x, h⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr h⟩).1
  let invFun : Fin m → Fin m := fun y =>
    if h : y ∈ B then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x; dsimp only [toFun, invFun]
    split_ifs with h1 h2 h2
    · exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, h1⟩)
    · exact (h2 (e1 ⟨x, h1⟩).2).elim
    · exact (Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr h1⟩).2 h2).elim
    · exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, Finset.mem_compl.mpr h1⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro y; dsimp only [toFun, invFun]
    split_ifs with h1 h2 h2
    · exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, h1⟩)
    · exact (h2 (e1.symm ⟨y, h1⟩).2).elim
    · exact (Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr h1⟩).2 h2).elim
    · exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, Finset.mem_compl.mpr h1⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩; dsimp only [toFun]; rw [dif_pos hx]; exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    dsimp only [toFun]; rw [dif_pos (e1.symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)

/-- Relabel `Fin m` to simultaneously send `(A, B)` to `(A', B')` when all Venn regions match. -/
lemma exists_equiv_pair_eq {m : ℕ} (A B A' B' : Finset (Fin m))
    (h1 : (A ∩ B).card = (A' ∩ B').card)
    (h2 : (A \ B).card = (A' \ B').card)
    (h3 : (B \ A).card = (B' \ A').card) :
    ∃ σ : Fin m ≃ Fin m, A.map σ.toEmbedding = A' ∧ B.map σ.toEmbedding = B' := by
  have hu : (A ∪ B).card = (A' ∪ B').card := by
    have ha := Finset.card_sdiff_add_card_inter A B
    have ha' := Finset.card_sdiff_add_card_inter A' B'
    have hb := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hb
    have hb' := Finset.card_sdiff_add_card_inter B' A'
    rw [Finset.inter_comm] at hb'
    have hAB := Finset.card_union_add_card_inter A B
    have hAB' := Finset.card_union_add_card_inter A' B'
    omega
  have h4 : ((A ∪ B)ᶜ : Finset (Fin m)).card = ((A' ∪ B')ᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Finset.card_compl, hu]
  obtain ⟨e1⟩ := Fintype.card_eq.mp (show Fintype.card ↥(A ∩ B) = Fintype.card ↥(A' ∩ B') by
    rw [Fintype.card_coe, Fintype.card_coe]; exact h1)
  obtain ⟨e2⟩ := Fintype.card_eq.mp (show Fintype.card ↥(A \ B) = Fintype.card ↥(A' \ B') by
    rw [Fintype.card_coe, Fintype.card_coe]; exact h2)
  obtain ⟨e3⟩ := Fintype.card_eq.mp (show Fintype.card ↥(B \ A) = Fintype.card ↥(B' \ A') by
    rw [Fintype.card_coe, Fintype.card_coe]; exact h3)
  obtain ⟨e4⟩ := Fintype.card_eq.mp (show Fintype.card ↥((A ∪ B)ᶜ) = Fintype.card ↥((A' ∪ B')ᶜ) by
    rw [Fintype.card_coe, Fintype.card_coe]; exact h4)
  let toFun : Fin m → Fin m := fun x =>
    if hxA : x ∈ A then
      if hxB : x ∈ B then (e1 ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).1
      else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩).1
    else
      if hxB : x ∈ B then (e3 ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩).1
      else (e4 ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).1
  let invFun : Fin m → Fin m := fun y =>
    if hyA : y ∈ A' then
      if hyB : y ∈ B' then (e1.symm ⟨y, Finset.mem_inter.mpr ⟨hyA, hyB⟩⟩).1
      else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyB⟩⟩).1
    else
      if hyB : y ∈ B' then (e3.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩⟩).1
      else (e4.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x; dsimp only [toFun, invFun]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · simp only [dif_pos hxA, dif_pos hxB]
      have h := Finset.mem_inter.mp (e1 ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).2
      rw [dif_pos h.1, dif_pos h.2]; exact congrArg Subtype.val (e1.symm_apply_apply _)
    · simp only [dif_pos hxA, dif_neg hxB]
      have h := Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩).2
      rw [dif_pos h.1, dif_neg h.2]; exact congrArg Subtype.val (e2.symm_apply_apply _)
    · simp only [dif_neg hxA, dif_pos hxB]
      have h := Finset.mem_sdiff.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩).2
      rw [dif_neg h.2, dif_pos h.1]; exact congrArg Subtype.val (e3.symm_apply_apply _)
    · simp only [dif_neg hxA, dif_neg hxB]
      have h := Finset.mem_compl.mp (e4 ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).2
      rw [Finset.mem_union] at h; push Not at h
      rw [dif_neg h.1, dif_neg h.2]; exact congrArg Subtype.val (e4.symm_apply_apply _)
  have hright : Function.RightInverse invFun toFun := by
    intro y; dsimp only [toFun, invFun]
    by_cases hyA : y ∈ A' <;> by_cases hyB : y ∈ B'
    · simp only [dif_pos hyA, dif_pos hyB]
      have h := Finset.mem_inter.mp (e1.symm ⟨y, Finset.mem_inter.mpr ⟨hyA, hyB⟩⟩).2
      rw [dif_pos h.1, dif_pos h.2]; exact congrArg Subtype.val (e1.apply_symm_apply _)
    · simp only [dif_pos hyA, dif_neg hyB]
      have h := Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyB⟩⟩).2
      rw [dif_pos h.1, dif_neg h.2]; exact congrArg Subtype.val (e2.apply_symm_apply _)
    · simp only [dif_neg hyA, dif_pos hyB]
      have h := Finset.mem_sdiff.mp (e3.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩⟩).2
      rw [dif_neg h.2, dif_pos h.1]; exact congrArg Subtype.val (e3.apply_symm_apply _)
    · simp only [dif_neg hyA, dif_neg hyB]
      have h := Finset.mem_compl.mp (e4.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).2
      rw [Finset.mem_union] at h; push Not at h
      rw [dif_neg h.1, dif_neg h.2]; exact congrArg Subtype.val (e4.apply_symm_apply _)
  let σ : Fin m ≃ Fin m := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨σ, ?_, ?_⟩
  · ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      dsimp only [σ, Equiv.coe_fn_mk, toFun]; rw [dif_pos hxA]
      split_ifs with hxB
      · exact (Finset.mem_inter.mp (e1 _).2).1
      · exact (Finset.mem_sdiff.mp (e2 _).2).1
    · intro hyA
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      dsimp only [σ, Equiv.coe_fn_symm_mk, invFun]; rw [dif_pos hyA]
      split_ifs with hyB
      · exact (Finset.mem_inter.mp (e1.symm _).2).1
      · exact (Finset.mem_sdiff.mp (e2.symm _).2).1
  · ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      dsimp only [σ, Equiv.coe_fn_mk, toFun]
      by_cases hxA : x ∈ A
      · rw [dif_pos hxA, dif_pos hxB]; exact (Finset.mem_inter.mp (e1 _).2).2
      · rw [dif_neg hxA, dif_pos hxB]; exact (Finset.mem_sdiff.mp (e3 _).2).1
    · intro hyB
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      dsimp only [σ, Equiv.coe_fn_symm_mk, invFun]
      by_cases hyA : y ∈ A'
      · rw [dif_pos hyA, dif_pos hyB]; exact (Finset.mem_inter.mp (e1.symm _).2).2
      · rw [dif_neg hyA, dif_pos hyB]; exact (Finset.mem_sdiff.mp (e3.symm _).2).1

/-- Core `P₃` lemma: if `a₁, mid, a₂ ∈ LU` satisfy `a₁ ∩ mid ∩ U = ∅`, `mid ∩ a₂ ∩ U = ∅`,
and `a₁ ∩ a₂ ∩ U ≠ ∅`, then `mid` is disjoint (in all of `Fin n`) from at least one of `a₁, a₂`. -/
lemma p3_surviving_edge {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a₁ mid a₂ : Finset (Fin n)}
    (ha₁ : a₁ ∈ L.erase b) (hmid : mid ∈ L.erase b) (ha₂ : a₂ ∈ L.erase b)
    (hne12 : a₁ ≠ a₂)
    (hd1 : Disjoint (a₁ ∩ (Finset.univ \ b)) (mid ∩ (Finset.univ \ b)))
    (hd2 : Disjoint (mid ∩ (Finset.univ \ b)) (a₂ ∩ (Finset.univ \ b)))
    (hmeetU : ((a₁ ∩ (Finset.univ \ b)) ∩ (a₂ ∩ (Finset.univ \ b))).Nonempty) :
    Disjoint a₁ mid ∨ Disjoint mid a₂ := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  rw [Finset.not_disjoint_iff_nonempty_inter] at h1 h2
  obtain ⟨x₁, hx₁⟩ := h1
  obtain ⟨x₂, hx₂⟩ := h2
  obtain ⟨hx₁a₁, hx₁m⟩ := Finset.mem_inter.mp hx₁
  obtain ⟨hx₂m, hx₂a₂⟩ := Finset.mem_inter.mp hx₂
  have hx₁b : x₁ ∈ b := by
    by_contra hnb
    exact Finset.disjoint_left.mp hd1
      (Finset.mem_inter.mpr ⟨hx₁a₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩⟩)
      (Finset.mem_inter.mpr ⟨hx₁m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩⟩)
  have hx₂b : x₂ ∈ b := by
    by_contra hnb
    exact Finset.disjoint_left.mp hd2
      (Finset.mem_inter.mpr ⟨hx₂m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩⟩)
      (Finset.mem_inter.mpr ⟨hx₂a₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩⟩)
  have hx_eq : x₁ = x₂ := by
    by_contra hne
    have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ mid ∩ b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
    have h2le : 2 ≤ (mid ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have := hlin mid (Finset.mem_erase.mp hmid).2 b hb (Finset.mem_erase.mp hmid).1
    omega
  obtain ⟨y, hy⟩ := hmeetU
  obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
  have hy_nb : y ∉ b := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy1).2).2
  have hxy : x₁ ≠ y := fun h => hy_nb (h ▸ hx₁b)
  have hsub : ({x₁, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hx₁a₁, hx_eq ▸ hx₂a₂⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩
  have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
  have := hlin a₁ (Finset.mem_erase.mp ha₁).2 a₂ (Finset.mem_erase.mp ha₂).2 hne12
  omega

/-- Double counting pairs inside `U`: `∑_{a ∈ L_U} choose |a ∩ U| 2 = choose |U| 2`. -/
lemma sum_choose_two_LU {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∑ a ∈ LU, (a ∩ U).card.choose 2 = U.card.choose 2 := by
  intro U LU
  have h1 : ∀ a ∈ LU, (a ∩ U).card.choose 2 = ((a ∩ U).powersetCard 2).card :=
    fun a _ => (Finset.card_powersetCard 2 (a ∩ U)).symm
  rw [Finset.sum_congr rfl h1, ← Finset.card_powersetCard 2 U]
  have hdisj : (LU : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U).powersetCard 2) := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
    obtain ⟨hs1_sub, hs1_card⟩ := Finset.mem_powersetCard.mp hs₁
    obtain ⟨hs2_sub, _⟩ := Finset.mem_powersetCard.mp hs₂
    have hsub : s ⊆ a₁ ∩ a₂ := fun z hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hs1_sub hz)).1, (Finset.mem_inter.mp (hs2_sub hz)).1⟩
    have h2le : 2 ≤ (a₁ ∩ a₂).card := hs1_card ▸ Finset.card_le_card hsub
    have := hlin a₁ (Finset.mem_erase.mp (Finset.mem_filter.mp ha₁).1).2
      a₂ (Finset.mem_erase.mp (Finset.mem_filter.mp ha₂).1).2 hne
    omega
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext s
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨a, _, hs_sub, hsc⟩
    exact ⟨hs_sub.trans Finset.inter_subset_right, hsc⟩
  · rintro ⟨hsU, hsc⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hsc
    have hxU : x ∈ U := hsU (Finset.mem_insert_self x {y})
    have hyU : y ∈ U := hsU (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
    have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp hxU).2 (h ▸ hxe)
    have hsub : ({x, y} : Finset (Fin n)) ⊆ e ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
    have he2 : 2 ≤ (e ∩ U).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, he2⟩, hsub, Finset.card_pair hxy⟩

/-- For any two distinct points `x, y ∈ U`, there is a unique line `a ∈ L_U` containing both. -/
lemma existsUnique_LU_of_pair {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin n} (hx : x ∈ Finset.univ \ b) (hy : y ∈ Finset.univ \ b) (hxy : x ≠ y) :
    ∃! a, a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card) ∧ x ∈ a ∧ y ∈ a := by
  obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
  have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hxe)
  have hsub : ({x, y} : Finset (Fin n)) ⊆ e ∩ (Finset.univ \ b) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
  have heLU : e ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub⟩
  refine ⟨e, ⟨heLU, hxe, hye⟩, ?_⟩
  rintro e' ⟨he'LU, hxe', hye'⟩
  by_contra hne
  have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e' ∩ e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
  have h2le : 2 ≤ (e' ∩ e).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
  have := hlin e' (Finset.mem_erase.mp (Finset.mem_filter.mp he'LU).1).2 e heL hne
  omega

/-- Two distinct lines in `L_U` with disjoint `U`-parts fail to be disjoint iff they share a point in `b`. -/
lemma not_disjoint_iff_share_b {n : ℕ} (b : Finset (Fin n)) {a₁ a₂ : Finset (Fin n)}
    (hdU : Disjoint (a₁ ∩ (Finset.univ \ b)) (a₂ ∩ (Finset.univ \ b))) :
    ¬ Disjoint a₁ a₂ ↔ ∃ x ∈ b, x ∈ a₁ ∧ x ∈ a₂ := by
  rw [Finset.not_disjoint_iff_nonempty_inter]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    have hxb : x ∈ b := by
      by_contra hnb
      exact Finset.disjoint_left.mp hdU
        (Finset.mem_inter.mpr ⟨hx1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩⟩)
        (Finset.mem_inter.mpr ⟨hx2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩⟩)
    exact ⟨x, hxb, hx1, hx2⟩
  · rintro ⟨x, _, hx1, hx2⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩

/-- In a `b`-clique, each `a ∈ L_U` has at most one `b`-point, so sharing a `b`-point is transitive
among lines in `L_U`. -/
lemma share_b_unique {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a : Finset (Fin n)} (ha : a ∈ L.erase b) {x₁ x₂ : Fin n}
    (hx₁b : x₁ ∈ b) (hx₁a : x₁ ∈ a) (hx₂b : x₂ ∈ b) (hx₂a : x₂ ∈ a) : x₁ = x₂ := by
  by_contra hne
  have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
  have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
  have := hlin a (Finset.mem_erase.mp ha).2 b hb (Finset.mem_erase.mp ha).1
  omega

/-- Helper: partition a pair `{a₁, a₂}` into 1 class if disjoint, 2 singletons otherwise. -/
noncomputable def pairClasses {n : ℕ} (a₁ a₂ : Finset (Fin n)) : List (Finset (Finset (Fin n))) :=
  if Disjoint a₁ a₂ then [{a₁, a₂}] else [{a₁}, {a₂}]

lemma pairClasses_cover {n : ℕ} (a₁ a₂ a : Finset (Fin n)) (ha : a = a₁ ∨ a = a₂) :
    ∃ C ∈ pairClasses a₁ a₂, a ∈ C := by
  dsimp only [pairClasses]
  split_ifs
  · exact ⟨{a₁, a₂}, by simp, by rcases ha with rfl | rfl <;> simp⟩
  · rcases ha with ha | ha
    · exact ⟨{a₁}, by simp, by simp [ha]⟩
    · exact ⟨{a₂}, by simp, by simp [ha]⟩

lemma pairClasses_indep {n : ℕ} (a₁ a₂ : Finset (Fin n)) :
    ∀ C ∈ pairClasses a₁ a₂, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y := by
  dsimp only [pairClasses]
  split_ifs with hd
  · intro C hC x hx y hy hxy
    simp only [List.mem_singleton] at hC; subst hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hxy rfl).elim
  · intro C hC x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> (simp only [Finset.mem_singleton] at hx hy; exact (hxy (hx.trans hy.symm)).elim)

/-- Helper: partition a triple `{a₁, a₂, a₃}` into `1`, `2`, or `3` disjoint classes. -/
noncomputable def tripleClasses {n : ℕ} (a₁ a₂ a₃ : Finset (Fin n)) : List (Finset (Finset (Fin n))) :=
  if Disjoint a₁ a₂ ∧ Disjoint a₁ a₃ ∧ Disjoint a₂ a₃ then [{a₁, a₂, a₃}]
  else if Disjoint a₁ a₂ then [{a₁, a₂}, {a₃}]
  else if Disjoint a₁ a₃ then [{a₁, a₃}, {a₂}]
  else if Disjoint a₂ a₃ then [{a₂, a₃}, {a₁}]
  else [{a₁}, {a₂}, {a₃}]

lemma tripleClasses_cover {n : ℕ} (a₁ a₂ a₃ a : Finset (Fin n))
    (ha : a = a₁ ∨ a = a₂ ∨ a = a₃) :
    ∃ C ∈ tripleClasses a₁ a₂ a₃, a ∈ C := by
  dsimp only [tripleClasses]
  split_ifs
  · exact ⟨{a₁, a₂, a₃}, by simp, by rcases ha with rfl | rfl | rfl <;> simp⟩
  · rcases ha with ha | ha | ha
    · exact ⟨{a₁, a₂}, by simp, by simp [ha]⟩
    · exact ⟨{a₁, a₂}, by simp, by simp [ha]⟩
    · exact ⟨{a₃}, by simp, by simp [ha]⟩
  · rcases ha with ha | ha | ha
    · exact ⟨{a₁, a₃}, by simp, by simp [ha]⟩
    · exact ⟨{a₂}, by simp, by simp [ha]⟩
    · exact ⟨{a₁, a₃}, by simp, by simp [ha]⟩
  · rcases ha with ha | ha | ha
    · exact ⟨{a₁}, by simp, by simp [ha]⟩
    · exact ⟨{a₂, a₃}, by simp, by simp [ha]⟩
    · exact ⟨{a₂, a₃}, by simp, by simp [ha]⟩
  · rcases ha with ha | ha | ha
    · exact ⟨{a₁}, by simp, by simp [ha]⟩
    · exact ⟨{a₂}, by simp, by simp [ha]⟩
    · exact ⟨{a₃}, by simp, by simp [ha]⟩

lemma tripleClasses_indep {n : ℕ} (a₁ a₂ a₃ : Finset (Fin n)) :
    ∀ C ∈ tripleClasses a₁ a₂ a₃, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y := by
  dsimp only [tripleClasses]
  split_ifs with h1 h2 h3 h4
  · intro C hC x hx y hy hxy
    simp only [List.mem_singleton] at hC; subst hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact h1.1
    · exact h1.2.1
    · exact h1.1.symm
    · exact (hxy rfl).elim
    · exact h1.2.2
    · exact h1.2.1.symm
    · exact h1.2.2.symm
    · exact (hxy rfl).elim
  · intro C hC x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact h2
      · exact h2.symm
      · exact (hxy rfl).elim
    · simp only [Finset.mem_singleton] at hx hy; exact (hxy (hx.trans hy.symm)).elim
  · intro C hC x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact h3
      · exact h3.symm
      · exact (hxy rfl).elim
    · simp only [Finset.mem_singleton] at hx hy; exact (hxy (hx.trans hy.symm)).elim
  · intro C hC x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact h4
      · exact h4.symm
      · exact (hxy rfl).elim
    · simp only [Finset.mem_singleton] at hx hy; exact (hxy (hx.trans hy.symm)).elim
  · intro C hC x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      (simp only [Finset.mem_singleton] at hx hy; exact (hxy (hx.trans hy.symm)).elim)

/-- Exact cost & non-full class count of `tripleClasses` for 3 lines in `L_U` with pairwise-disjoint
size-2 `U`-traces (when `|U| = 6`). -/
lemma tripleClasses_stats {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a₁ a₂ a₃ : Finset (Fin n)}
    (ha₁ : a₁ ∈ L.erase b)
    (hc1 : (a₁ ∩ (Finset.univ \ b)).card = 2)
    (hc2 : (a₂ ∩ (Finset.univ \ b)).card = 2)
    (hc3 : (a₃ ∩ (Finset.univ \ b)).card = 2)
    (hd12 : Disjoint (a₁ ∩ (Finset.univ \ b)) (a₂ ∩ (Finset.univ \ b)))
    (hd13 : Disjoint (a₁ ∩ (Finset.univ \ b)) (a₃ ∩ (Finset.univ \ b)))
    (hu6 : (Finset.univ \ b).card = 6) :
    let U := Finset.univ \ b
    let cls := tripleClasses a₁ a₂ a₃
    let nf := cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card))
    (cls.length = 1 → Disjoint a₁ a₂ ∧ Disjoint a₁ a₃ ∧ Disjoint a₂ a₃) ∧
    (cls.length = 2 → nf = 2 ∧ (¬ Disjoint a₁ a₂ ∨ ¬ Disjoint a₁ a₃ ∨ ¬ Disjoint a₂ a₃)) ∧
    (cls.length = 3 → nf = 3 ∧ ∃ x ∈ b, x ∈ a₁ ∧ x ∈ a₂ ∧ x ∈ a₃) ∧
    (cls.length = 1 ∨ cls.length = 2 ∨ cls.length = 3) := by
  intro U cls nf
  have hU6 : U.card = 6 := hu6
  have hcard2 : ∀ x y : Finset (Fin n),
      (x ∩ U).card = 2 → (y ∩ U).card = 2 →
      (({x, y} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
    intro x y hx hy
    have hle : (({x, y} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card ≤
        (x ∩ U).card + (y ∩ U).card := by
      calc (({x, y} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card
          = ((x ∩ U) ∪ (y ∩ U)).card := by simp
        _ ≤ (x ∩ U).card + (y ∩ U).card := Finset.card_union_le _ _
    omega
  have hcard1 : ∀ x : Finset (Fin n), (x ∩ U).card = 2 →
      (({x} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
    intro x hx; simp [hx, hU6]
  dsimp only [cls, nf, tripleClasses]
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ => h1, fun h => by simp at h, fun h => by simp at h, Or.inl rfl⟩
  · refine ⟨fun h => by simp at h, fun _ => ⟨?_, ?_⟩, fun h => by simp at h, Or.inr (Or.inl rfl)⟩
    · simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hcard2 a₁ a₂ hc1 hc2, hcard1 a₃ hc3, ite_true]
    · tauto
  · refine ⟨fun h => by simp at h, fun _ => ⟨?_, ?_⟩, fun h => by simp at h, Or.inr (Or.inl rfl)⟩
    · simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hcard2 a₁ a₃ hc1 hc3, hcard1 a₂ hc2, ite_true]
    · tauto
  · refine ⟨fun h => by simp at h, fun _ => ⟨?_, ?_⟩, fun h => by simp at h, Or.inr (Or.inl rfl)⟩
    · simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hcard2 a₂ a₃ hc2 hc3, hcard1 a₁ hc1, ite_true]
    · tauto
  · refine ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ⟨?_, ?_⟩, Or.inr (Or.inr rfl)⟩
    · simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hcard1 a₁ hc1, hcard1 a₂ hc2, hcard1 a₃ hc3, ite_true]
    · obtain ⟨x₁, hx₁b, hx₁1, hx₁2⟩ := (not_disjoint_iff_share_b b hd12).mp h2
      obtain ⟨x₂, hx₂b, hx₂1, hx₂3⟩ := (not_disjoint_iff_share_b b hd13).mp h3
      have hxeq := share_b_unique L b hb hlin ha₁ hx₁b hx₁1 hx₂b hx₂1
      exact ⟨x₁, hx₁b, hx₁1, hx₁2, hxeq ▸ hx₂3⟩

/- ## Section 3: `C₆`, `Q₃`, and `Fin 15` `K₆`/`K₅` 1-Factorization Combinatorics -/

/-- `C₆` matching lemma: 6 lines of `K_{3,2}` admit a proper `≤ 4`-coloring. -/
lemma c6_matching {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (f : Fin 3 → Fin 2 → Finset (Fin n))
    (hmem : ∀ i j, f i j ∈ L.erase b)
    (hmeet1 : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → ((f i₁ 1 ∩ (Finset.univ \ b)) ∩ (f i₂ 1 ∩ (Finset.univ \ b))).Nonempty)
    (hdisj : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → Disjoint (f i₁ 0 ∩ (Finset.univ \ b)) (f i₂ 1 ∩ (Finset.univ \ b)))
    (hne1 : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → f i₁ 1 ≠ f i₂ 1) :
    ∃ cls : List (Finset (Finset (Fin n))),
      cls.length ≤ 4 ∧
      (∀ i j, ∃ C ∈ cls, f i j ∈ C) ∧
      (∀ C ∈ cls, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y) := by
  have hp : ∀ i : Fin 3, Disjoint (f i 0) (f (i + 1) 1) ∨ Disjoint (f i 0) (f (i + 2) 1) := by
    intro i
    have h12 : (i + 1 : Fin 3) ≠ i + 2 := by fin_cases i <;> decide
    have h01 : i ≠ i + 1 := by fin_cases i <;> decide
    have h02 : i ≠ i + 2 := by fin_cases i <;> decide
    have h := p3_surviving_edge L b hb hlin (hmem (i + 1) 1) (hmem i 0) (hmem (i + 2) 1)
      (hne1 _ _ h12) (hdisj i (i + 1) h01).symm (hdisj i (i + 2) h02) (hmeet1 _ _ h12)
    exact h.imp (fun hd => hd.symm) id
  let cls₁ := pairClasses (f 0 0) (f 1 1) ++ pairClasses (f 1 0) (f 2 1) ++ pairClasses (f 2 0) (f 0 1)
  let cls₂ := pairClasses (f 0 0) (f 2 1) ++ pairClasses (f 1 0) (f 0 1) ++ pairClasses (f 2 0) (f 1 1)
  have hplen : ∀ x y : Finset (Fin n), (pairClasses x y).length = if Disjoint x y then 1 else 2 := by
    intro x y; dsimp only [pairClasses]; split_ifs <;> rfl
  have hsum : cls₁.length + cls₂.length ≤ 9 := by
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    change Disjoint (f 0 0) (f 1 1) ∨ Disjoint (f 0 0) (f 2 1) at h0
    change Disjoint (f 1 0) (f 2 1) ∨ Disjoint (f 1 0) (f 0 1) at h1
    change Disjoint (f 2 0) (f 0 1) ∨ Disjoint (f 2 0) (f 1 1) at h2
    simp only [cls₁, cls₂, List.length_append, hplen]
    split_ifs <;> first | omega | tauto
  by_cases h1 : cls₁.length ≤ 4
  · refine ⟨cls₁, h1, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 0 0) (f 1 1) (f 0 0) (Or.inl rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_left _ hC), hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 2 0) (f 0 1) (f 0 1) (Or.inr rfl)
        exact ⟨C, List.mem_append_right _ hC, hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 1 0) (f 2 1) (f 1 0) (Or.inl rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_right _ hC), hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 0 0) (f 1 1) (f 1 1) (Or.inr rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_left _ hC), hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 2 0) (f 0 1) (f 2 0) (Or.inl rfl)
        exact ⟨C, List.mem_append_right _ hC, hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 1 0) (f 2 1) (f 2 1) (Or.inr rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_right _ hC), hmemC⟩
    · intro C hC
      simp only [cls₁, List.mem_append] at hC
      rcases hC with (hC | hC) | hC
      · exact pairClasses_indep _ _ C hC
      · exact pairClasses_indep _ _ C hC
      · exact pairClasses_indep _ _ C hC
  · refine ⟨cls₂, by omega, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 0 0) (f 2 1) (f 0 0) (Or.inl rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_left _ hC), hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 1 0) (f 0 1) (f 0 1) (Or.inr rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_right _ hC), hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 1 0) (f 0 1) (f 1 0) (Or.inl rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_right _ hC), hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 2 0) (f 1 1) (f 1 1) (Or.inr rfl)
        exact ⟨C, List.mem_append_right _ hC, hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 2 0) (f 1 1) (f 2 0) (Or.inl rfl)
        exact ⟨C, List.mem_append_right _ hC, hmemC⟩
      · obtain ⟨C, hC, hmemC⟩ := pairClasses_cover (f 0 0) (f 2 1) (f 2 1) (Or.inr rfl)
        exact ⟨C, List.mem_append_left _ (List.mem_append_left _ hC), hmemC⟩
    · intro C hC
      simp only [cls₂, List.mem_append] at hC
      rcases hC with (hC | hC) | hC
      · exact pairClasses_indep _ _ C hC
      · exact pairClasses_indep _ _ C hC
      · exact pairClasses_indep _ _ C hC

/-- `Q₃` matching lemma: 8 lines of `K_{4,2}` admit a proper `≤ 5`-coloring where every class
has `≤ 2` lines (hence covers `≤ 4 < 6` points of `U`). -/
lemma q3_matching {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (f : Fin 4 → Fin 2 → Finset (Fin n))
    (hmem : ∀ i j, f i j ∈ L.erase b)
    (hcard : ∀ i j, (f i j ∩ (Finset.univ \ b)).card = 2)
    (hmeet1 : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → ((f i₁ 1 ∩ (Finset.univ \ b)) ∩ (f i₂ 1 ∩ (Finset.univ \ b))).Nonempty)
    (hdisj : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → Disjoint (f i₁ 0 ∩ (Finset.univ \ b)) (f i₂ 1 ∩ (Finset.univ \ b)))
    (hne1 : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → f i₁ 1 ≠ f i₂ 1) :
    ∃ cls : List (Finset (Finset (Fin n))),
      cls.length ≤ 5 ∧
      (∀ i j, ∃ C ∈ cls, f i j ∈ C) ∧
      (∀ C ∈ cls, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y) ∧
      (∀ C ∈ cls, (C.biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 4) := by
  have hp : ∀ (i j₁ j₂ : Fin 4), i ≠ j₁ → i ≠ j₂ → j₁ ≠ j₂ →
      Disjoint (f i 0) (f j₁ 1) ∨ Disjoint (f i 0) (f j₂ 1) := by
    intro i j₁ j₂ h1 h2 h12
    have h := p3_surviving_edge L b hb hlin (hmem j₁ 1) (hmem i 0) (hmem j₂ 1)
      (hne1 j₁ j₂ h12) (hdisj i j₁ h1).symm (hdisj i j₂ h2) (hmeet1 j₁ j₂ h12)
    exact h.imp (fun hd => hd.symm) id
  let cls₁ := pairClasses (f 0 0) (f 1 1) ++ pairClasses (f 1 0) (f 0 1) ++
              pairClasses (f 2 0) (f 3 1) ++ pairClasses (f 3 0) (f 2 1)
  let cls₂ := pairClasses (f 0 0) (f 2 1) ++ pairClasses (f 2 0) (f 0 1) ++
              pairClasses (f 1 0) (f 3 1) ++ pairClasses (f 3 0) (f 1 1)
  let cls₃ := pairClasses (f 0 0) (f 3 1) ++ pairClasses (f 3 0) (f 0 1) ++
              pairClasses (f 1 0) (f 2 1) ++ pairClasses (f 2 0) (f 1 1)
  have hplen : ∀ x y : Finset (Fin n), (pairClasses x y).length = if Disjoint x y then 1 else 2 := by
    intro x y; dsimp only [pairClasses]; split_ifs <;> rfl
  have hrow : ∀ (i j₁ j₂ j₃ : Fin 4), i ≠ j₁ → i ≠ j₂ → i ≠ j₃ → j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      (pairClasses (f i 0) (f j₁ 1)).length + (pairClasses (f i 0) (f j₂ 1)).length +
      (pairClasses (f i 0) (f j₃ 1)).length ≤ 4 := by
    intro i j₁ j₂ j₃ h1 h2 h3 h12 h13 h23
    have a12 := hp i j₁ j₂ h1 h2 h12
    have a13 := hp i j₁ j₃ h1 h3 h13
    have a23 := hp i j₂ j₃ h2 h3 h23
    simp only [hplen]
    split_ifs <;> first | omega | tauto
  have hsum : cls₁.length + cls₂.length + cls₃.length ≤ 16 := by
    have r0 := hrow 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have r1 := hrow 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have r2 := hrow 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have r3 := hrow 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [cls₁, cls₂, cls₃, List.length_append]
    omega
  have hpc_sz : ∀ (i₁ i₂ : Fin 4) (C : Finset (Finset (Fin n))),
      C ∈ pairClasses (f i₁ 0) (f i₂ 1) →
      (C.biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 4 := by
    intro i₁ i₂ C hC
    dsimp only [pairClasses] at hC
    split_ifs at hC
    · simp only [List.mem_singleton] at hC; subst hC
      calc (({f i₁ 0, f i₂ 1} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ (Finset.univ \ b))).card
          = ((f i₁ 0 ∩ (Finset.univ \ b)) ∪ (f i₂ 1 ∩ (Finset.univ \ b))).card := by simp
        _ ≤ (f i₁ 0 ∩ (Finset.univ \ b)).card + (f i₂ 1 ∩ (Finset.univ \ b)).card := Finset.card_union_le _ _
        _ = 4 := by rw [hcard i₁ 0, hcard i₂ 1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> simp [hcard]
  by_cases h1 : cls₁.length ≤ 5
  · refine ⟨cls₁, h1, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 0 0) (f 1 1) (f 0 0) (Or.inl rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 1 0) (f 0 1) (f 0 1) (Or.inr rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 1 0) (f 0 1) (f 1 0) (Or.inl rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 0 0) (f 1 1) (f 1 1) (Or.inr rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 2 0) (f 3 1) (f 2 0) (Or.inl rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 3 0) (f 2 1) (f 2 1) (Or.inr rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 3 0) (f 2 1) (f 3 0) (Or.inl rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 2 0) (f 3 1) (f 3 1) (Or.inr rfl)
        exact ⟨C, by simp [cls₁, hC], hm⟩
    · intro C hC; simp only [cls₁, List.mem_append] at hC
      rcases hC with ((hC | hC) | hC) | hC <;> exact pairClasses_indep _ _ C hC
    · intro C hC; simp only [cls₁, List.mem_append] at hC
      rcases hC with ((hC | hC) | hC) | hC <;> exact hpc_sz _ _ C hC
  · by_cases h2 : cls₂.length ≤ 5
    · refine ⟨cls₂, h2, ?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 0 0) (f 2 1) (f 0 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 2 0) (f 0 1) (f 0 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 1 0) (f 3 1) (f 1 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 3 0) (f 1 1) (f 1 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 2 0) (f 0 1) (f 2 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 0 0) (f 2 1) (f 2 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 3 0) (f 1 1) (f 3 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 1 0) (f 3 1) (f 3 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₂, hC], hm⟩
      · intro C hC; simp only [cls₂, List.mem_append] at hC
        rcases hC with ((hC | hC) | hC) | hC <;> exact pairClasses_indep _ _ C hC
      · intro C hC; simp only [cls₂, List.mem_append] at hC
        rcases hC with ((hC | hC) | hC) | hC <;> exact hpc_sz _ _ C hC
    · refine ⟨cls₃, by omega, ?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 0 0) (f 3 1) (f 0 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 3 0) (f 0 1) (f 0 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 1 0) (f 2 1) (f 1 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 2 0) (f 1 1) (f 1 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 2 0) (f 1 1) (f 2 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 1 0) (f 2 1) (f 2 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 3 0) (f 0 1) (f 3 0) (Or.inl rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
        · obtain ⟨C, hC, hm⟩ := pairClasses_cover (f 0 0) (f 3 1) (f 3 1) (Or.inr rfl)
          exact ⟨C, by simp [cls₃, hC], hm⟩
      · intro C hC; simp only [cls₃, List.mem_append] at hC
        rcases hC with ((hC | hC) | hC) | hC <;> exact pairClasses_indep _ _ C hC
      · intro C hC; simp only [cls₃, List.mem_append] at hC
        rcases hC with ((hC | hC) | hC) | hC <;> exact hpc_sz _ _ C hC

/-- Explicit table of all 15 1-factors of `K₆`, each represented as 3 ordered edge bitmasks
`(e₀, e₁, e₂)` where `e₀, e₁ < 32` lie in `K₅` and `e₂ ≥ 32` meets vertex `5`. -/
def fac15 : Fin 15 → ℕ × ℕ × ℕ
  | ⟨0, _⟩  => (12, 18, 33)
  | ⟨1, _⟩  => (5, 24, 34)
  | ⟨2, _⟩  => (10, 17, 36)
  | ⟨3, _⟩  => (3, 20, 40)
  | ⟨4, _⟩  => (6, 9, 48)
  | ⟨5, _⟩  => (10, 20, 33)
  | ⟨6, _⟩  => (9, 18, 36)
  | ⟨7, _⟩  => (3, 12, 48)
  | ⟨8, _⟩  => (6, 17, 40)
  | ⟨9, _⟩  => (9, 20, 34)
  | ⟨10, _⟩ => (3, 24, 36)
  | ⟨11, _⟩ => (5, 10, 48)
  | ⟨12, _⟩ => (6, 24, 33)
  | ⟨13, _⟩ => (5, 18, 40)
  | ⟨14, _⟩ => (12, 17, 34)

/-- The 6 1-factorizations of `K₆` (each a list of 5 indices in `Fin 15`). Restricting each
1-factor to `(e₀, e₁)` gives the 6 1-factors of the Petersen graph on `K₅`. -/
def facList : Fin 6 → List (Fin 15)
  | ⟨0, _⟩ => [0, 1, 2, 3, 4]
  | ⟨1, _⟩ => [1, 5, 6, 7, 8]
  | ⟨2, _⟩ => [0, 8, 9, 10, 11]
  | ⟨3, _⟩ => [2, 7, 9, 12, 13]
  | ⟨4, _⟩ => [4, 5, 10, 13, 14]
  | ⟨5, _⟩ => [3, 6, 11, 12, 14]

def inFac (k : Fin 6) (f : Fin 15) : Bool := (facList k).elem f

def mkEdge6 (a b : Fin 6) : ℕ := (1 <<< a.val) ||| (1 <<< b.val)

def facHas (f : Fin 15) (e : ℕ) : Bool :=
  (fac15 f).1 == e || (fac15 f).2.1 == e || (fac15 f).2.2 == e

def facDisj (f₁ f₂ : Fin 15) : Bool :=
  !facHas f₂ (fac15 f₁).1 && !facHas f₂ (fac15 f₁).2.1 && !facHas f₂ (fac15 f₁).2.2

/-- Decode the two endpoints of any 2-bit edge mask `< 64`. -/
def edgePts (e : ℕ) : Fin 6 × Fin 6 :=
  match e with
  | 3  => (0, 1) | 5  => (0, 2) | 9  => (0, 3) | 17 => (0, 4) | 33 => (0, 5)
  | 6  => (1, 2) | 10 => (1, 3) | 18 => (1, 4) | 34 => (1, 5)
  | 12 => (2, 3) | 20 => (2, 4) | 36 => (2, 5)
  | 24 => (3, 4) | 40 => (3, 5)
  | 48 => (4, 5)
  | _  => (0, 1)

lemma k6_facList_len : ∀ k : Fin 6, (facList k).length = 5 := by decide

lemma k6_facList_nodup : ∀ k : Fin 6, (facList k).Nodup := by decide

lemma k6_edge_decode : ∀ (a b : Fin 6), a < b → edgePts (mkEdge6 a b) = (a, b) := by decide

lemma k6_fac_valid : ∀ f : Fin 15,
    (edgePts (fac15 f).1).1 < (edgePts (fac15 f).1).2 ∧
    (edgePts (fac15 f).2.1).1 < (edgePts (fac15 f).2.1).2 ∧
    (edgePts (fac15 f).2.2).1 < (edgePts (fac15 f).2.2).2 ∧
    (edgePts (fac15 f).1).2.val < 5 ∧ (edgePts (fac15 f).2.1).2.val < 5 ∧
    mkEdge6 (edgePts (fac15 f).1).1 (edgePts (fac15 f).1).2 = (fac15 f).1 ∧
    mkEdge6 (edgePts (fac15 f).2.1).1 (edgePts (fac15 f).2.1).2 = (fac15 f).2.1 ∧
    mkEdge6 (edgePts (fac15 f).2.2).1 (edgePts (fac15 f).2.2).2 = (fac15 f).2.2 ∧
    ((fac15 f).1 &&& (fac15 f).2.1) = 0 ∧
    ((fac15 f).1 &&& (fac15 f).2.2) = 0 ∧
    ((fac15 f).2.1 &&& (fac15 f).2.2) = 0 := by decide

lemma k6_disj_two_imp_third : ∀ (g : Fin 15) (u v : Fin 6), u < v →
    (((fac15 g).1 &&& mkEdge6 u v) = 0 ∧ ((fac15 g).2.1 &&& mkEdge6 u v) = 0 → mkEdge6 u v = (fac15 g).2.2) ∧
    (((fac15 g).1 &&& mkEdge6 u v) = 0 ∧ ((fac15 g).2.2 &&& mkEdge6 u v) = 0 → mkEdge6 u v = (fac15 g).2.1) ∧
    (((fac15 g).2.1 &&& mkEdge6 u v) = 0 ∧ ((fac15 g).2.2 &&& mkEdge6 u v) = 0 → mkEdge6 u v = (fac15 g).1) := by decide

lemma k6_cover : ∀ (k a b : Fin 6), a < b →
    ∃ f ∈ facList k, facHas f (mkEdge6 a b) = true := by decide

lemma k5_cover : ∀ (k a b : Fin 6), a < b → b.val < 5 →
    ∃ f ∈ facList k, (fac15 f).1 = mkEdge6 a b ∨ (fac15 f).2.1 = mkEdge6 a b := by decide

lemma k6_inFac_two : ∀ f : Fin 15,
    (Finset.univ.filter (fun k : Fin 6 => inFac k f = true)).card = 2 := by decide

lemma k6_pair_unique : ∀ (a₁ b₁ a₂ b₂ : Fin 6), a₁ < b₁ → a₂ < b₂ →
    (mkEdge6 a₁ b₁ &&& mkEdge6 a₂ b₂) = 0 →
    ∃ f : Fin 15, facHas f (mkEdge6 a₁ b₁) = true ∧ facHas f (mkEdge6 a₂ b₂) = true ∧
      ∀ f' : Fin 15, facHas f' (mkEdge6 a₁ b₁) = true → facHas f' (mkEdge6 a₂ b₂) = true → f' = f := by
  decide

lemma k6_two_disj : ∀ (f₁ f₂ : Fin 15), facDisj f₁ f₂ = true →
    ∃ k : Fin 6, inFac k f₁ = true ∧ inFac k f₂ = true ∧
      ∀ k' : Fin 6, inFac k' f₁ = true → inFac k' f₂ = true → k' = k := by
  decide

lemma k6_three_disj : ∀ (f₁ f₂ f₃ : Fin 15),
    facDisj f₁ f₂ = true → facDisj f₁ f₃ = true → facDisj f₂ f₃ = true →
    (∃ k : Fin 6, inFac k f₁ = true ∧ inFac k f₂ = true ∧ inFac k f₃ = true) ∨
    ((∀ f₄ : Fin 15, ¬ (facDisj f₁ f₄ = true ∧ facDisj f₂ f₄ = true ∧ facDisj f₃ f₄ = true)) ∧
     (Finset.univ.filter (fun k : Fin 6 => inFac k f₁ = false ∧ inFac k f₂ = false ∧ inFac k f₃ = false)).card = 3) := by
  decide

lemma k6_mkEdge6_disj : ∀ (a₁ b₁ a₂ b₂ : Fin 6),
    (mkEdge6 a₁ b₁ &&& mkEdge6 a₂ b₂) = 0 ↔ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ := by decide

lemma k6_mkEdge6_eq : ∀ (a₁ b₁ a₂ b₂ : Fin 6), a₁ < b₁ → a₂ < b₂ →
    (mkEdge6 a₁ b₁ = mkEdge6 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂) := by decide

/- ## Section 4: Complete Analytic Proof for `u = 5` and `7 ≤ |b|` -/

theorem u5_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu5 : (Finset.univ \ b).card = 5)
    (hb7 : 7 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  -- Case 1: |LU| ≤ 6 -> trivial coloring with |LU| colors
  by_cases hLU6 : LU.card ≤ 6
  · refine E19H3Near.color_of_small_outside (k := LU.card) L b hb hsize hlin hcov ∅
      (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun _ h => (Finset.notMem_empty _ h).elim) ?_ (by omega)
    obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card ↥(LU \ ∅) = Fintype.card (Fin LU.card) by
      rw [Finset.sdiff_empty, Fintype.card_coe, Fintype.card_fin])
    exact ⟨e, fun A B hne _ heq => hne (e.injective heq)⟩
  -- Otherwise |LU| ≥ 7. By double counting choose |a ∩ U| 2 = 10, every block has |a ∩ U| ≤ 3
  -- and at most 1 block has |a ∩ U| = 3.
  have hsum := sum_choose_two_LU L b hlin hcov
  change ∑ a ∈ LU, (a ∩ U).card.choose 2 = U.card.choose 2 at hsum
  rw [hu5] at hsum
  have hsum10 : ∑ a ∈ LU, (a ∩ U).card.choose 2 = 10 := hsum
  have hterm_ge1 : ∀ a ∈ LU, 1 ≤ (a ∩ U).card.choose 2 := by
    intro a ha
    have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp ha).2
    have hle : (2 : ℕ).choose 2 ≤ (a ∩ U).card.choose 2 := Nat.choose_le_choose 2 h2
    have h2c : (2 : ℕ).choose 2 = 1 := rfl
    omega
  have hsum_excess : ∑ a ∈ LU, ((a ∩ U).card.choose 2 - 1) + LU.card = 10 := by
    have h := Finset.sum_add_distrib (s := LU) (f := fun a => (a ∩ U).card.choose 2 - 1) (g := fun _ => 1)
    have hcongr : ∑ a ∈ LU, ((a ∩ U).card.choose 2 - 1 + 1) = ∑ a ∈ LU, (a ∩ U).card.choose 2 :=
      Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hterm_ge1 a ha)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h
    omega
  have hle3 : ∀ a ∈ LU, (a ∩ U).card ≤ 3 := by
    intro a ha
    by_contra hgt
    have h4 : 4 ≤ (a ∩ U).card := by omega
    have hch : 6 ≤ (a ∩ U).card.choose 2 := by
      have h4c : (4 : ℕ).choose 2 = 6 := rfl
      exact h4c ▸ Nat.choose_le_choose 2 h4
    have hle := Finset.single_le_sum (f := fun x => (x ∩ U).card.choose 2 - 1)
      (fun _ _ => Nat.zero_le _) ha
    omega
  let T3 := LU.filter (fun a => (a ∩ U).card = 3)
  have hT3_le1 : T3.card ≤ 1 := by
    have hsub : T3 ⊆ LU := Finset.filter_subset _ _
    have hge : 2 * T3.card ≤ ∑ a ∈ LU, ((a ∩ U).card.choose 2 - 1) := by
      calc 2 * T3.card = ∑ _a ∈ T3, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ T3, ((a ∩ U).card.choose 2 - 1) := Finset.sum_le_sum fun a ha => by
            rw [(Finset.mem_filter.mp ha).2]; decide
        _ ≤ ∑ a ∈ LU, ((a ∩ U).card.choose 2 - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    omega
  -- Equip U with an equivalence e₀ : Fin 5 ≃ U
  obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (Fin 5) = Fintype.card ↥U by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hu5.symm)
  by_cases hT3_eq1 : T3.card = 1
  · -- Subcase: 1 triple T + {3,4} + K_{3,2}
    obtain ⟨T, hT_eq⟩ := Finset.card_eq_one.mp hT3_eq1
    have hT_mem : T ∈ T3 := hT_eq ▸ Finset.mem_singleton_self T
    have hTLU : T ∈ LU := (Finset.mem_filter.mp hT_mem).1
    have hT3 : (T ∩ U).card = 3 := (Finset.mem_filter.mp hT_mem).2
    let S_T : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => (e₀ i).1 ∈ T)
    have hST_card : S_T.card = 3 := by
      rw [← hT3]
      apply Finset.card_bij (fun i _ => (e₀ i).1)
      · intro i hi; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (e₀ i).2⟩
      · intro i₁ _ i₂ _ h; exact e₀.injective (Subtype.ext h)
      · intro z hz
        obtain ⟨hzT, hzU⟩ := Finset.mem_inter.mp hz
        refine ⟨e₀.symm ⟨z, hzU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using hzT
        · simp
    obtain ⟨σ, hσ⟩ := exists_equiv_image_eq S_T ({0, 1, 2} : Finset (Fin 5)) (by rw [hST_card]; decide)
    let pt : Fin 5 → Fin n := fun i => (e₀ (σ.symm i)).1
    have hptU : ∀ i, pt i ∈ U := fun i => (e₀ (σ.symm i)).2
    have hpt_inj : Function.Injective pt := fun i j h => σ.symm.injective (e₀.injective (Subtype.ext h))
    have hptT : ∀ i : Fin 5, pt i ∈ T ↔ i ∈ ({0, 1, 2} : Finset (Fin 5)) := by
      intro i
      rw [← hσ, Finset.mem_map]
      constructor
      · intro h
        exact ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩
      · rintro ⟨j, hj, hji⟩
        have hj' : σ.symm i = j := by rw [← hji]; simp
        dsimp only [pt]; rw [hj']; exact (Finset.mem_filter.mp hj).2
    let lineOf : ∀ (i j : Fin 5), i ≠ j → Finset (Fin n) := fun i j hij =>
      (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose
    have hline_spec : ∀ (i j : Fin 5) (hij : i ≠ j),
        lineOf i j hij ∈ LU ∧ pt i ∈ lineOf i j hij ∧ pt j ∈ lineOf i j hij :=
      fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.1
    have hline_uniq : ∀ (i j : Fin 5) (hij : i ≠ j) (a : Finset (Fin n)),
        a ∈ LU → pt i ∈ a → pt j ∈ a → a = lineOf i j hij :=
      fun i j hij a ha hi hj =>
        (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.2 a ⟨ha, hi, hj⟩
    -- Any line a ∈ LU with a ≠ T has |a ∩ U| = 2
    have hcard2_neT : ∀ a ∈ LU, a ≠ T → (a ∩ U).card = 2 := by
      intro a ha hne
      have h2 := (Finset.mem_filter.mp ha).2
      have h3 := hle3 a ha
      have hne3 : (a ∩ U).card ≠ 3 := fun h => hne (Finset.mem_singleton.mp (hT_eq ▸ Finset.mem_filter.mpr ⟨ha, h⟩))
      omega
    have hline_interU : ∀ (i j : Fin 5) (hij : i ≠ j),
        lineOf i j hij ≠ T → lineOf i j hij ∩ U = {pt i, pt j} := by
      intro i j hij hneT
      have hs := hline_spec i j hij
      have hsub : ({pt i, pt j} : Finset (Fin n)) ⊆ lineOf i j hij ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (fun h => hij (hpt_inj h)), hcard2_neT _ hs.1 hneT])).symm
    let p3 : Fin 3 → Fin 5 := fun i => ⟨i.val, by omega⟩
    let p2 : Fin 2 → Fin 5 := fun j => ⟨3 + j.val, by omega⟩
    have hp32_ne : ∀ (i : Fin 3) (j : Fin 2), p3 i ≠ p2 j := fun i j h => by
      have := congrArg Fin.val h; dsimp only [p3, p2] at this; omega
    let f : Fin 3 → Fin 2 → Finset (Fin n) := fun i j => lineOf (p3 i) (p2 j) (hp32_ne i j)
    have hf_neT : ∀ i j, f i j ≠ T := by
      intro i j h
      have hmem2 : pt (p2 j) ∈ T := h ▸ (hline_spec (p3 i) (p2 j) (hp32_ne i j)).2.2
      have := (hptT (p2 j)).mp hmem2
      fin_cases j <;> simp [p2] at this
    have hf_interU : ∀ i j, f i j ∩ U = {pt (p3 i), pt (p2 j)} :=
      fun i j => hline_interU (p3 i) (p2 j) (hp32_ne i j) (hf_neT i j)
    obtain ⟨cls6, hcls6_len, hcls6_cov, hcls6_ind⟩ := c6_matching L b hb hlin f
      (fun i j => (Finset.mem_filter.mp (hline_spec (p3 i) (p2 j) (hp32_ne i j)).1).1)
      (fun i₁ i₂ _ => ⟨pt (p2 1), by rw [hf_interU, hf_interU]; simp⟩)
      (fun i₁ i₂ hne => by
        rw [hf_interU, hf_interU, Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact hne (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only [p3] at this; omega))
        · exact hp32_ne i₁ 1 (hpt_inj h)
        · exact (hp32_ne i₂ 0 (hpt_inj h.symm))
        · have := congrArg Fin.val (hpt_inj h); dsimp only [p2] at this; omega)
      (fun i₁ i₂ hne heq => by
        have h1 : pt (p3 i₁) ∈ f i₁ 1 ∩ U := Finset.mem_inter.mpr ⟨(hline_spec (p3 i₁) (p2 1) (hp32_ne i₁ 1)).2.1, hptU _⟩
        rw [heq, hf_interU] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact hne (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only [p3] at this; omega))
        · exact hp32_ne i₁ 1 (hpt_inj h))
    let l34 := lineOf 3 4 (by decide)
    let cls := cls6 ++ [{T}, {l34}]
    refine color_of_class_list L b hb hsize hlin hcov (by rw [hu5]; omega) cls
      (by simp [cls]; omega) ?_ ?_ (by intro h; simp [cls] at h; omega)
    · intro a haLU
      by_cases haT : a = T
      · exact ⟨{T}, by simp [cls], by simp [haT]⟩
      · have h2 := hcard2_neT a haLU haT
        obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp h2
        have hxU : x ∈ U := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
        have hyU : y ∈ U := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
        have hxa : x ∈ a := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
        have hya : y ∈ a := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
        obtain ⟨ix, hptx⟩ : ∃ ix : Fin 5, pt ix = x := ⟨σ (e₀.symm ⟨x, hxU⟩), by simp [pt]⟩
        obtain ⟨iy, hpty⟩ : ∃ iy : Fin 5, pt iy = y := ⟨σ (e₀.symm ⟨y, hyU⟩), by simp [pt]⟩
        have hixy : ix ≠ iy := fun h => hxy (hptx ▸ hpty ▸ congrArg pt h)
        have hix5 := ix.isLt; have hiy5 := iy.isLt
        by_cases hx3 : ix.val < 3 <;> by_cases hy3 : iy.val < 3
        · -- Both in {0,1,2} -> a = T, contradiction
          exfalso
          have hxT : x ∈ T := hptx ▸ (hptT ix).mpr
            ((show ∀ k : Fin 5, k.val < 3 → k ∈ ({0, 1, 2} : Finset (Fin 5)) by decide) ix hx3)
          have hyT : y ∈ T := hpty ▸ (hptT iy).mpr
            ((show ∀ k : Fin 5, k.val < 3 → k ∈ ({0, 1, 2} : Finset (Fin 5)) by decide) iy hy3)
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ T := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
          have hle := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
            T (Finset.mem_erase.mp (Finset.mem_filter.mp hTLU).1).2 haT
          have h2le : 2 ≤ (a ∩ T).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
          omega
        · have heqa : a = f ⟨ix.val, hx3⟩ ⟨iy.val - 3, by omega⟩ :=
            hline_uniq (p3 ⟨ix.val, hx3⟩) (p2 ⟨iy.val - 3, by omega⟩) (hp32_ne _ _) a haLU
              (by have : p3 ⟨ix.val, hx3⟩ = ix := Fin.ext rfl; rw [this, hptx]; exact hxa)
              (by have : p2 ⟨iy.val - 3, by omega⟩ = iy := Fin.ext (by dsimp only [p2]; omega); rw [this, hpty]; exact hya)
          obtain ⟨C, hC, hm⟩ := hcls6_cov ⟨ix.val, hx3⟩ ⟨iy.val - 3, by omega⟩
          exact ⟨C, List.mem_append_left _ hC, heqa ▸ hm⟩
        · have heqa : a = f ⟨iy.val, hy3⟩ ⟨ix.val - 3, by omega⟩ :=
            hline_uniq (p3 ⟨iy.val, hy3⟩) (p2 ⟨ix.val - 3, by omega⟩) (hp32_ne _ _) a haLU
              (by have : p3 ⟨iy.val, hy3⟩ = iy := Fin.ext rfl; rw [this, hpty]; exact hya)
              (by have : p2 ⟨ix.val - 3, by omega⟩ = ix := Fin.ext (by dsimp only [p2]; omega); rw [this, hptx]; exact hxa)
          obtain ⟨C, hC, hm⟩ := hcls6_cov ⟨iy.val, hy3⟩ ⟨ix.val - 3, by omega⟩
          exact ⟨C, List.mem_append_left _ hC, heqa ▸ hm⟩
        · -- Both in {3, 4} -> a = l34
          have hpair : (ix = 3 ∧ iy = 4) ∨ (ix = 4 ∧ iy = 3) :=
            (show ∀ p q : Fin 5, ¬ p.val < 3 → ¬ q.val < 3 → p ≠ q → (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) by decide)
              ix iy hx3 hy3 hixy
          have heqa : a = l34 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hline_uniq 3 4 (by decide) a haLU (hptx ▸ hxa) (hpty ▸ hya)
            · exact hline_uniq 3 4 (by decide) a haLU (hpty ▸ hya) (hptx ▸ hxa)
          exact ⟨{l34}, by simp [cls], by simp [heqa]⟩
    · intro C hC
      simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with hC | rfl | rfl
      · exact hcls6_ind C hC
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
  · -- Subcase: T3.card = 0, so every line in LU has |a ∩ U| = 2 (K₅ on Fin 5)
    have hT3_0 : T3.card = 0 := by omega
    have hcard2_all : ∀ a ∈ LU, (a ∩ U).card = 2 := by
      intro a ha
      have h2 := (Finset.mem_filter.mp ha).2
      have h3 := hle3 a ha
      have hne3 : (a ∩ U).card ≠ 3 := fun h => by
        have hm : a ∈ T3 := Finset.mem_filter.mpr ⟨ha, h⟩
        rw [Finset.card_eq_zero.mp hT3_0] at hm; exact Finset.notMem_empty _ hm
      omega
    let pt : Fin 6 → Fin n := fun i =>
      if h : i.val < 5 then (e₀ ⟨i.val, h⟩).1 else (e₀ 0).1
    have hptU : ∀ i : Fin 6, i.val < 5 → pt i ∈ U := fun i hi => by
      dsimp only [pt]; rw [dif_pos hi]; exact (e₀ ⟨i.val, hi⟩).2
    have hpt_inj : ∀ i j : Fin 6, i.val < 5 → j.val < 5 → pt i = pt j → i = j := by
      intro i j hi hj h
      dsimp only [pt] at h; rw [dif_pos hi, dif_pos hj] at h
      have h5 : (⟨i.val, hi⟩ : Fin 5) = ⟨j.val, hj⟩ := e₀.injective (Subtype.ext h)
      exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h5)
    let lineMask : ℕ → Finset (Fin n) := fun e =>
      let p := edgePts e
      if h : p.1.val < 5 ∧ p.2.val < 5 ∧ p.1 ≠ p.2 then
        (existsUnique_LU_of_pair L b hlin hcov (hptU p.1 h.1) (hptU p.2 h.2.1)
          (fun heq => h.2.2 (hpt_inj p.1 p.2 h.1 h.2.1 heq))).choose
      else ∅
    have hlineMask_spec : ∀ (e : ℕ) (a₁ b₁ : Fin 6), a₁ < b₁ → b₁.val < 5 → e = mkEdge6 a₁ b₁ →
        lineMask e ∈ LU ∧ lineMask e ∩ U = {pt a₁, pt b₁} := by
      intro e a₁ b₁ hab hb5 rfl
      have hdec := k6_edge_decode a₁ b₁ hab
      have hab' : a₁.val < b₁.val := hab
      have hcond : (edgePts (mkEdge6 a₁ b₁)).1.val < 5 ∧ (edgePts (mkEdge6 a₁ b₁)).2.val < 5 ∧
          (edgePts (mkEdge6 a₁ b₁)).1 ≠ (edgePts (mkEdge6 a₁ b₁)).2 := by
        rw [hdec]; exact ⟨by dsimp only; omega, hb5, ne_of_lt hab⟩
      have hspec := (existsUnique_LU_of_pair L b hlin hcov (hptU _ hcond.1) (hptU _ hcond.2.1)
        (fun heq => hcond.2.2 (hpt_inj _ _ hcond.1 hcond.2.1 heq))).choose_spec.1
      have heqM : lineMask (mkEdge6 a₁ b₁) = (existsUnique_LU_of_pair L b hlin hcov
        (hptU _ hcond.1) (hptU _ hcond.2.1) (fun heq => hcond.2.2 (hpt_inj _ _ hcond.1 hcond.2.1 heq))).choose := by
        dsimp only [lineMask]; rw [dif_pos hcond]
      rw [← heqM] at hspec
      refine ⟨hspec.1, ?_⟩
      have hsub : ({pt a₁, pt b₁} : Finset (Fin n)) ⊆ lineMask (mkEdge6 a₁ b₁) ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by have h1 := hspec.2.1; rw [hdec] at h1; exact h1, hptU a₁ (by omega)⟩
        · exact Finset.mem_inter.mpr ⟨by have h2 := hspec.2.2; rw [hdec] at h2; exact h2, hptU b₁ hb5⟩
      have hnept : pt a₁ ≠ pt b₁ := fun h => ne_of_lt hab (hpt_inj a₁ b₁ (by omega) hb5 h)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hnept, hcard2_all _ hspec.1])).symm
    have hlineMask_uniq : ∀ (a₁ b₁ : Fin 6), a₁ < b₁ → b₁.val < 5 →
        ∀ a ∈ LU, pt a₁ ∈ a → pt b₁ ∈ a → a = lineMask (mkEdge6 a₁ b₁) := by
      intro a₁ b₁ hab hb5 a ha h1 h2
      have hdec := k6_edge_decode a₁ b₁ hab
      have hab' : a₁.val < b₁.val := hab
      have hcond : (edgePts (mkEdge6 a₁ b₁)).1.val < 5 ∧ (edgePts (mkEdge6 a₁ b₁)).2.val < 5 ∧
          (edgePts (mkEdge6 a₁ b₁)).1 ≠ (edgePts (mkEdge6 a₁ b₁)).2 := by
        rw [hdec]; exact ⟨by dsimp only; omega, hb5, ne_of_lt hab⟩
      dsimp only [lineMask]; rw [dif_pos hcond]
      refine (existsUnique_LU_of_pair L b hlin hcov (hptU _ hcond.1) (hptU _ hcond.2.1)
        (fun heq => hcond.2.2 (hpt_inj _ _ hcond.1 hcond.2.1 heq))).choose_spec.2 a ⟨ha, ?_, ?_⟩
      · rw [hdec]; exact h1
      · rw [hdec]; exact h2
    -- Bad Petersen edges f ∈ Fin 15: the two K₅ edges of fac15 f fail to be disjoint
    let badF : Finset (Fin 15) := Finset.univ.filter (fun f => ¬ Disjoint (lineMask (fac15 f).1) (lineMask (fac15 f).2.1))
    -- Distinct bad f's cannot share any K₅ edge (since each x ∈ b hits ≤ 2 lines of K₅!)
    have hbad_disj_edges : ∀ f₁ ∈ badF, ∀ f₂ ∈ badF, f₁ ≠ f₂ →
        Disjoint ({(fac15 f₁).1, (fac15 f₁).2.1} : Finset ℕ) {(fac15 f₂).1, (fac15 f₂).2.1} := by
      intro f₁ hf₁ f₂ hf₂ hne
      have hnd1 := (Finset.mem_filter.mp hf₁).2
      have hnd2 := (Finset.mem_filter.mp hf₂).2
      obtain ⟨hl10, hl11, _, h510, h511, hm10, hm11, _, hd101, _, _⟩ := k6_fac_valid f₁
      obtain ⟨hl20, hl21, _, h520, h521, hm20, hm21, _, hd201, _, _⟩ := k6_fac_valid f₂
      have hs1_1 := hlineMask_spec (fac15 f₁).1 _ _ hl10 h510 hm10.symm
      have hs1_2 := hlineMask_spec (fac15 f₁).2.1 _ _ hl11 h511 hm11.symm
      have hs2_1 := hlineMask_spec (fac15 f₂).1 _ _ hl20 h520 hm20.symm
      have hs2_2 := hlineMask_spec (fac15 f₂).2.1 _ _ hl21 h521 hm21.symm
      have hdU1 : Disjoint (lineMask (fac15 f₁).1 ∩ U) (lineMask (fac15 f₁).2.1 ∩ U) := by
        rw [hs1_1.2, hs1_2.2, Finset.disjoint_left]
        have hdd := (k6_mkEdge6_disj (edgePts (fac15 f₁).1).1 (edgePts (fac15 f₁).1).2
          (edgePts (fac15 f₁).2.1).1 (edgePts (fac15 f₁).2.1).2).mp (by rw [hm10, hm11]; exact hd101)
        have hlt10 : (edgePts (fac15 f₁).1).1.val < (edgePts (fac15 f₁).1).2.val := hl10
        have hlt11 : (edgePts (fac15 f₁).2.1).1.val < (edgePts (fac15 f₁).2.1).2.val := hl11
        intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact hdd.1 (hpt_inj _ _ (by omega) (by omega) h)
        · exact hdd.2.1 (hpt_inj _ _ (by omega) h511 h)
        · exact hdd.2.2.1 (hpt_inj _ _ h510 (by omega) h)
        · exact hdd.2.2.2 (hpt_inj _ _ h510 h511 h)
      have hdU2 : Disjoint (lineMask (fac15 f₂).1 ∩ U) (lineMask (fac15 f₂).2.1 ∩ U) := by
        rw [hs2_1.2, hs2_2.2, Finset.disjoint_left]
        have hdd := (k6_mkEdge6_disj (edgePts (fac15 f₂).1).1 (edgePts (fac15 f₂).1).2
          (edgePts (fac15 f₂).2.1).1 (edgePts (fac15 f₂).2.1).2).mp (by rw [hm20, hm21]; exact hd201)
        have hlt20 : (edgePts (fac15 f₂).1).1.val < (edgePts (fac15 f₂).1).2.val := hl20
        have hlt21 : (edgePts (fac15 f₂).2.1).1.val < (edgePts (fac15 f₂).2.1).2.val := hl21
        intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact hdd.1 (hpt_inj _ _ (by omega) (by omega) h)
        · exact hdd.2.1 (hpt_inj _ _ (by omega) h521 h)
        · exact hdd.2.2.1 (hpt_inj _ _ h520 (by omega) h)
        · exact hdd.2.2.2 (hpt_inj _ _ h520 h521 h)
      obtain ⟨x₁, hx₁b, hx₁a, hx₁c⟩ := (not_disjoint_iff_share_b b hdU1).mp hnd1
      obtain ⟨x₂, hx₂b, hx₂a, hx₂c⟩ := (not_disjoint_iff_share_b b hdU2).mp hnd2
      -- If f₁ and f₂ share an edge e, then x₁ = x₂, so x₁ lies on 3 distinct lines of K₅,
      -- whose U-traces are pairwise disjoint of size 2 -> 6 ≤ |U| = 5, contradiction!
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      have hshared : x₁ = x₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with he | he
        · exact share_b_unique L b hb hlin (Finset.mem_filter.mp hs1_1.1).1 hx₁b hx₁a hx₂b (he ▸ hx₂a)
        · exact share_b_unique L b hb hlin (Finset.mem_filter.mp hs1_1.1).1 hx₁b hx₁a hx₂b (he ▸ hx₂c)
        · exact share_b_unique L b hb hlin (Finset.mem_filter.mp hs1_2.1).1 hx₁b hx₁c hx₂b (he ▸ hx₂a)
        · exact share_b_unique L b hb hlin (Finset.mem_filter.mp hs1_2.1).1 hx₁b hx₁c hx₂b (he ▸ hx₂c)
      -- Collect the 3 distinct lines containing x₁
      have h3 : ∃ a₁ a₂ a₃ : Finset (Fin n),
          a₁ ∈ LU ∧ a₂ ∈ LU ∧ a₃ ∈ LU ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
          x₁ ∈ a₁ ∧ x₁ ∈ a₂ ∧ x₁ ∈ a₃ := by
        -- f₁ ≠ f₂ implies their pairs {(fac15 f₁).1, (fac15 f₁).2.1} and {(fac15 f₂).1, (fac15 f₂).2.1} differ
        have hdiff : ¬ ((fac15 f₁).1 = (fac15 f₂).1 ∧ (fac15 f₁).2.1 = (fac15 f₂).2.1) ∧
            ¬ ((fac15 f₁).1 = (fac15 f₂).2.1 ∧ (fac15 f₁).2.1 = (fac15 f₂).1) :=
          (show ∀ a c : Fin 15, a ≠ c →
            ¬ ((fac15 a).1 = (fac15 c).1 ∧ (fac15 a).2.1 = (fac15 c).2.1) ∧
            ¬ ((fac15 a).1 = (fac15 c).2.1 ∧ (fac15 a).2.1 = (fac15 c).1) by decide) f₁ f₂ hne
        have hne_m : ∀ (m₁ m₂ : ℕ) (p₁ q₁ p₂ q₂ : Fin 6), p₁ < q₁ → q₁.val < 5 → m₁ = mkEdge6 p₁ q₁ →
            p₂ < q₂ → q₂.val < 5 → m₂ = mkEdge6 p₂ q₂ → m₁ ≠ m₂ → lineMask m₁ ≠ lineMask m₂ := by
          intro m₁ m₂ p₁ q₁ p₂ q₂ hlt1 h51 hm1 hlt2 h52 hm2 hnem hlm
          have h1 := (hlineMask_spec m₁ p₁ q₁ hlt1 h51 hm1).2
          have h2 := (hlineMask_spec m₂ p₂ q₂ hlt2 h52 hm2).2
          rw [hlm] at h1
          have hset : ({pt p₁, pt q₁} : Finset (Fin n)) = {pt p₂, pt q₂} := h1.symm.trans h2
          have hp1 : pt p₁ = pt p₂ ∨ pt p₁ = pt q₂ := by
            have : pt p₁ ∈ ({pt p₂, pt q₂} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
            simpa using this
          have hq1 : pt q₁ = pt p₂ ∨ pt q₁ = pt q₂ := by
            have : pt q₁ ∈ ({pt p₂, pt q₂} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simpa using this
          have hlt1' : p₁.val < q₁.val := hlt1
          have hlt2' : p₂.val < q₂.val := hlt2
          rcases hp1 with hp | hp <;> rcases hq1 with hq | hq
          · have e1 := hpt_inj p₁ p₂ (by omega) (by omega) hp
            have e2 := hpt_inj q₁ p₂ h51 (by omega) hq
            exact ne_of_lt hlt1 (e1.trans e2.symm)
          · have e1 := hpt_inj p₁ p₂ (by omega) (by omega) hp
            have e2 := hpt_inj q₁ q₂ h51 h52 hq
            exact hnem (hm1.trans (e1 ▸ e2 ▸ hm2.symm))
          · have e1 := congrArg Fin.val (hpt_inj p₁ q₂ (by omega) h52 hp)
            have e2 := congrArg Fin.val (hpt_inj q₁ p₂ h51 (by omega) hq)
            omega
          · have e1 := hpt_inj p₁ q₂ (by omega) h52 hp
            have e2 := hpt_inj q₁ q₂ h51 h52 hq
            exact ne_of_lt hlt1 (e1.trans e2.symm)
        have hfac_ne12 : ∀ f : Fin 15, (fac15 f).1 ≠ (fac15 f).2.1 := by decide
        have h1ne2 : (fac15 f₁).1 ≠ (fac15 f₁).2.1 := hfac_ne12 f₁
        have hl1_ne : lineMask (fac15 f₁).1 ≠ lineMask (fac15 f₁).2.1 :=
          hne_m _ _ _ _ _ _ hl10 h510 hm10.symm hl11 h511 hm11.symm h1ne2
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with he | he
        · have hne3 : (fac15 f₂).2.1 ≠ (fac15 f₁).1 ∧ (fac15 f₂).2.1 ≠ (fac15 f₁).2.1 :=
            ⟨by rw [he]; exact (hfac_ne12 f₂).symm, fun h => hdiff.1 ⟨he, h.symm⟩⟩
          exact ⟨lineMask (fac15 f₁).1, lineMask (fac15 f₁).2.1, lineMask (fac15 f₂).2.1,
            hs1_1.1, hs1_2.1, hs2_2.1, hl1_ne,
            (hne_m _ _ _ _ _ _ hl21 h521 hm21.symm hl10 h510 hm10.symm hne3.1).symm,
            (hne_m _ _ _ _ _ _ hl21 h521 hm21.symm hl11 h511 hm11.symm hne3.2).symm,
            hx₁a, hx₁c, hshared ▸ hx₂c⟩
        · have hne3 : (fac15 f₂).1 ≠ (fac15 f₁).1 ∧ (fac15 f₂).1 ≠ (fac15 f₁).2.1 :=
            ⟨by rw [he]; exact hfac_ne12 f₂, fun h => hdiff.2 ⟨he, h.symm⟩⟩
          exact ⟨lineMask (fac15 f₁).1, lineMask (fac15 f₁).2.1, lineMask (fac15 f₂).1,
            hs1_1.1, hs1_2.1, hs2_1.1, hl1_ne,
            (hne_m _ _ _ _ _ _ hl20 h520 hm20.symm hl10 h510 hm10.symm hne3.1).symm,
            (hne_m _ _ _ _ _ _ hl20 h520 hm20.symm hl11 h511 hm11.symm hne3.2).symm,
            hx₁a, hx₁c, hshared ▸ hx₂a⟩
        · have hne3 : (fac15 f₂).2.1 ≠ (fac15 f₁).1 ∧ (fac15 f₂).2.1 ≠ (fac15 f₁).2.1 :=
            ⟨fun h => hdiff.2 ⟨h.symm, he⟩, by rw [he]; exact (hfac_ne12 f₂).symm⟩
          exact ⟨lineMask (fac15 f₁).1, lineMask (fac15 f₁).2.1, lineMask (fac15 f₂).2.1,
            hs1_1.1, hs1_2.1, hs2_2.1, hl1_ne,
            (hne_m _ _ _ _ _ _ hl21 h521 hm21.symm hl10 h510 hm10.symm hne3.1).symm,
            (hne_m _ _ _ _ _ _ hl21 h521 hm21.symm hl11 h511 hm11.symm hne3.2).symm,
            hx₁a, hx₁c, hshared ▸ hx₂c⟩
        · have hne3 : (fac15 f₂).1 ≠ (fac15 f₁).1 ∧ (fac15 f₂).1 ≠ (fac15 f₁).2.1 :=
            ⟨fun h => hdiff.1 ⟨h.symm, he⟩, by rw [he]; exact hfac_ne12 f₂⟩
          exact ⟨lineMask (fac15 f₁).1, lineMask (fac15 f₁).2.1, lineMask (fac15 f₂).1,
            hs1_1.1, hs1_2.1, hs2_1.1, hl1_ne,
            (hne_m _ _ _ _ _ _ hl20 h520 hm20.symm hl10 h510 hm10.symm hne3.1).symm,
            (hne_m _ _ _ _ _ _ hl20 h520 hm20.symm hl11 h511 hm11.symm hne3.2).symm,
            hx₁a, hx₁c, hshared ▸ hx₂a⟩
      obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23, hx1, hx2, hx3⟩ := h3
      -- Three distinct lines through x₁ ∈ b have pairwise disjoint U-parts of size 2 -> 6 ≤ 5!
      have hdisjU : ∀ {u₁ u₂ : Finset (Fin n)}, u₁ ∈ LU → u₂ ∈ LU → u₁ ≠ u₂ → x₁ ∈ u₁ → x₁ ∈ u₂ →
          Disjoint (u₁ ∩ U) (u₂ ∩ U) := by
        intro u₁ u₂ hu₁ hu₂ hne hx₁u hx₂u
        refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
        have hyU : y ∈ U := (Finset.mem_inter.mp hy₁).2
        have hxy : x₁ ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hx₁b)
        have hsub : ({x₁, y} : Finset (Fin n)) ⊆ u₁ ∩ u₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hx₁u, hx₂u⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy₁).1, (Finset.mem_inter.mp hy₂).1⟩
        have h2le : 2 ≤ (u₁ ∩ u₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
        have := hlin u₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hu₁).1).2
          u₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hu₂).1).2 hne
        omega
      have hcard_u : ((a₁ ∩ U) ∪ (a₂ ∩ U) ∪ (a₃ ∩ U)).card = 6 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjU ha₁ ha₃ h13 hx1 hx3, hdisjU ha₂ ha₃ h23 hx2 hx3⟩),
          Finset.card_union_of_disjoint (hdisjU ha₁ ha₂ h12 hx1 hx2),
          hcard2_all a₁ ha₁, hcard2_all a₂ ha₂, hcard2_all a₃ ha₃]
      have hle_u : ((a₁ ∩ U) ∪ (a₂ ∩ U) ∪ (a₃ ∩ U)).card ≤ U.card :=
        Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right)
      have hU5 : U.card = 5 := hu5
      omega
    -- Therefore 2 * badF.card ≤ 10, so badF.card ≤ 5
    have hbad_le5 : badF.card ≤ 5 := by
      let allK5 : Finset ℕ := (Finset.univ : Finset (Fin 15)).biUnion (fun f => {(fac15 f).1, (fac15 f).2.1})
      have hallK5 : allK5.card = 10 := by decide
      have hbi : (badF.biUnion (fun f => {(fac15 f).1, (fac15 f).2.1})).card = 2 * badF.card := by
        rw [Finset.card_biUnion (fun f₁ hf₁ f₂ hf₂ hne => hbad_disj_edges f₁ hf₁ f₂ hf₂ hne)]
        calc ∑ f ∈ badF, ({(fac15 f).1, (fac15 f).2.1} : Finset ℕ).card
            = ∑ _f ∈ badF, 2 := Finset.sum_congr rfl fun f _ => by
                have hne : (fac15 f).1 ≠ (fac15 f).2.1 :=
                  (show ∀ x : Fin 15, (fac15 x).1 ≠ (fac15 x).2.1 by decide) f
                exact Finset.card_pair hne
          _ = 2 * badF.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hsub : badF.biUnion (fun f => {(fac15 f).1, (fac15 f).2.1}) ⊆ allK5 :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)
      have hle := Finset.card_le_card hsub
      omega
    -- Double count badF across the 6 factorizations: ∑ k, |bad in k| = 2 * badF.card ≤ 10 < 12
    have hsum_bad : ∑ k : Fin 6, (badF.filter (fun f => inFac k f = true)).card = 2 * badF.card := by
      calc ∑ k : Fin 6, (badF.filter (fun f => inFac k f = true)).card
          = ∑ k : Fin 6, ∑ f ∈ badF, if inFac k f = true then 1 else 0 := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.card_filter]
        _ = ∑ f ∈ badF, ∑ k : Fin 6, if inFac k f = true then 1 else 0 := Finset.sum_comm
        _ = ∑ f ∈ badF, (Finset.univ.filter (fun k : Fin 6 => inFac k f = true)).card := by
              refine Finset.sum_congr rfl fun f _ => by rw [Finset.card_filter]
        _ = ∑ _f ∈ badF, 2 := Finset.sum_congr rfl fun f _ => k6_inFac_two f
        _ = 2 * badF.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hex_k : ∃ k : Fin 6, (badF.filter (fun f => inFac k f = true)).card ≤ 1 := by
      by_contra hall; push Not at hall
      have hge : 12 ≤ ∑ k : Fin 6, (badF.filter (fun f => inFac k f = true)).card := by
        calc 12 = ∑ _k : Fin 6, 2 := by decide
          _ ≤ ∑ k : Fin 6, (badF.filter (fun f => inFac k f = true)).card :=
              Finset.sum_le_sum fun k _ => hall k
      omega
    obtain ⟨k₀, hk₀⟩ := hex_k
    let cls := (facList k₀).flatMap (fun f => pairClasses (lineMask (fac15 f).1) (lineMask (fac15 f).2.1))
    have hcls_len : cls.length ≤ 6 := by
      have hflat : cls.length = ∑ f ∈ (facList k₀).toFinset,
          (pairClasses (lineMask (fac15 f).1) (lineMask (fac15 f).2.1)).length := by
        rw [List.length_flatMap, ← List.sum_toFinset _ (k6_facList_nodup k₀)]
      rw [hflat]
      have hpart : ∀ f : Fin 15,
          (pairClasses (lineMask (fac15 f).1) (lineMask (fac15 f).2.1)).length =
          1 + if f ∈ badF then 1 else 0 := by
        intro f; dsimp only [pairClasses, badF]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : Disjoint (lineMask (fac15 f).1) (lineMask (fac15 f).2.1) <;> simp [h]
      have hsum_eq : ∑ f ∈ (facList k₀).toFinset,
          (pairClasses (lineMask (fac15 f).1) (lineMask (fac15 f).2.1)).length =
          (facList k₀).toFinset.card + ((facList k₀).toFinset.filter (fun f => f ∈ badF)).card := by
        rw [Finset.sum_congr rfl fun f _ => hpart f, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_filter]
      rw [hsum_eq, List.toFinset_card_of_nodup (k6_facList_nodup k₀), k6_facList_len k₀]
      have hfeq : (facList k₀).toFinset.filter (fun f => f ∈ badF) = badF.filter (fun f => inFac k₀ f = true) := by
        ext f; simp [inFac, and_comm]
      rw [hfeq]; omega
    refine color_of_class_list L b hb hsize hlin hcov (by rw [hu5]; omega) cls (by omega) ?_ ?_
      (by intro h; omega)
    · intro a haLU
      have h2 := hcard2_all a haLU
      obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp h2
      have hxU : x ∈ U := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
      have hyU : y ∈ U := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
      have hxa : x ∈ a := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
      have hya : y ∈ a := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
      let ix : Fin 6 := ⟨(e₀.symm ⟨x, hxU⟩).val, by omega⟩
      let iy : Fin 6 := ⟨(e₀.symm ⟨y, hyU⟩).val, by omega⟩
      have hix5 : ix.val < 5 := (e₀.symm ⟨x, hxU⟩).isLt
      have hiy5 : iy.val < 5 := (e₀.symm ⟨y, hyU⟩).isLt
      have hptx : pt ix = x := by simp [pt, ix, hix5]
      have hpty : pt iy = y := by simp [pt, iy, hiy5]
      have hne_i : ix ≠ iy := fun h => hxy (hptx ▸ hpty ▸ congrArg pt h)
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · obtain ⟨f, hf, hfe⟩ := k5_cover k₀ ix iy hlt hiy5
        have haeq : a = lineMask (mkEdge6 ix iy) := hlineMask_uniq ix iy hlt hiy5 a haLU (hptx ▸ hxa) (hpty ▸ hya)
        obtain ⟨C, hC, hm⟩ := pairClasses_cover (lineMask (fac15 f).1) (lineMask (fac15 f).2.1) a (by
          rcases hfe with h | h <;> [exact Or.inl (haeq.trans (congrArg lineMask h.symm)); exact Or.inr (haeq.trans (congrArg lineMask h.symm))])
        exact ⟨C, List.mem_flatMap.mpr ⟨f, hf, hC⟩, hm⟩
      · obtain ⟨f, hf, hfe⟩ := k5_cover k₀ iy ix hgt hix5
        have haeq : a = lineMask (mkEdge6 iy ix) := hlineMask_uniq iy ix hgt hix5 a haLU (hpty ▸ hya) (hptx ▸ hxa)
        obtain ⟨C, hC, hm⟩ := pairClasses_cover (lineMask (fac15 f).1) (lineMask (fac15 f).2.1) a (by
          rcases hfe with h | h <;> [exact Or.inl (haeq.trans (congrArg lineMask h.symm)); exact Or.inr (haeq.trans (congrArg lineMask h.symm))])
        exact ⟨C, List.mem_flatMap.mpr ⟨f, hf, hC⟩, hm⟩
    · intro C hC
      obtain ⟨f, _, hCf⟩ := List.mem_flatMap.mp hC
      exact pairClasses_indep _ _ C hCf

/- ## Section 5: `K_{3,3}` and `K₆` Helpers, `u6_colorable`, and `OMA.solution` -/

/-- `K_{3,3}` coloring decomposition for one parity side `s : Bool` (`false` = `ℳ_+`, `true` = `ℳ_-`). -/
lemma k33_side_coloring {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu6 : (Finset.univ \ b).card = 6)
    (f : Fin 3 → Fin 3 → Finset (Fin n))
    (hf_mem : ∀ i j, f i j ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hf_card : ∀ i j, (f i j ∩ (Finset.univ \ b)).card = 2)
    (hf_disj : ∀ i₁ j₁ i₂ j₂ : Fin 3, i₁ ≠ i₂ → j₁ ≠ j₂ →
      Disjoint (f i₁ j₁ ∩ (Finset.univ \ b)) (f i₂ j₂ ∩ (Finset.univ \ b)))
    (hf_meet : ∀ i₁ j₁ i₂ j₂ : Fin 3, (i₁ = i₂ ∨ j₁ = j₂) → (i₁, j₁) ≠ (i₂, j₂) →
      ((f i₁ j₁ ∩ (Finset.univ \ b)) ∩ (f i₂ j₂ ∩ (Finset.univ \ b))).Nonempty)
    (s : Bool) :
    let U := Finset.univ \ b
    let Tset := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col s r i))
    let Pset := b.filter (fun x => x ∉ Tset ∧ ∃ r : Fin 3,
      2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i))).card)
    let cls := (List.finRange 3).flatMap (fun r =>
      tripleClasses (f 0 (k33Col s r 0)) (f 1 (k33Col s r 1)) (f 2 (k33Col s r 2)))
    cls.length = 3 + 2 * Tset.card + Pset.card ∧
    cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
      3 * Tset.card + 2 * Pset.card ∧
    (∀ i j, ∃ C ∈ cls, f i j ∈ C) ∧
    (∀ C ∈ cls, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y) := by
  intro U Tset Pset cls
  have hcol_ne : ∀ (r : Fin 3) (i₁ i₂ : Fin 3), i₁ ≠ i₂ → k33Col s r i₁ ≠ k33Col s r i₂ :=
    fun r _ _ hne h => hne ((k33Col_bij s r).1 h)
  -- For any r, the 3 lines f i (k33Col s r i) have pairwise disjoint U-traces
  have hd_r : ∀ r : Fin 3, ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ →
      Disjoint (f i₁ (k33Col s r i₁) ∩ U) (f i₂ (k33Col s r i₂) ∩ U) :=
    fun r i₁ i₂ hne => hf_disj i₁ _ i₂ _ hne (hcol_ne r i₁ i₂ hne)
  -- No x ∈ b can lie on two distinct lines of K_{3,3} sharing a row or column
  have hx_matching : ∀ x ∈ b, ∀ i₁ j₁ i₂ j₂ : Fin 3,
      x ∈ f i₁ j₁ → x ∈ f i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) → i₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
    intro x hxb i₁ j₁ i₂ j₂ h1 h2 hne
    by_contra hbad
    have hor : i₁ = i₂ ∨ j₁ = j₂ := by tauto
    obtain ⟨y, hy⟩ := hf_meet i₁ j₁ i₂ j₂ hor hne
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    have hyU : y ∈ U := (Finset.mem_inter.mp hy1).2
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hxb)
    have hne_f : f i₁ j₁ ≠ f i₂ j₂ := by
      intro heq
      -- Wait: if f i₁ j₁ = f i₂ j₂, then f i₁ j₁ has ≥ 3 U-points? Actually (i₁,j₁) ≠ (i₂,j₂) means
      -- if we assume f is injective? Wait: let's check if hf_meet + hf_disj + hf_card proves f injective!
      -- Pick a third pair disjoint from (i₁,j₁) and meeting (i₂,j₂):
      obtain ⟨i₃, hi₃⟩ : ∃ i₃ : Fin 3, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> decide
      obtain ⟨j₃, hj₃⟩ : ∃ j₃ : Fin 3, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
        fin_cases j₁ <;> fin_cases j₂ <;> decide
      -- Actually if i₁ = i₂, then j₁ ≠ j₂; pick i₃ ≠ i₁; (i₃, j₂) is disjoint from (i₁, j₁) and meets (i₁, j₂)!
      rcases hor with rfl | rfl
      · have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
        have hd := hf_disj i₁ j₁ i₃ j₂ hi₃.1.symm hjne
        have hm := hf_meet i₁ j₂ i₃ j₂ (Or.inr rfl) (fun h => hi₃.1 (Prod.mk.inj h).1.symm)
        rw [← heq] at hm
        obtain ⟨w, hw⟩ := hm
        exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
      · have hine : i₁ ≠ i₂ := fun h => hne (by rw [h])
        have hd := hf_disj i₁ j₁ i₂ j₃ hine hj₃.1.symm
        have hm := hf_meet i₂ j₁ i₂ j₃ (Or.inl rfl) (fun h => hj₃.1 (Prod.mk.inj h).2.symm)
        rw [← heq] at hm
        obtain ⟨w, hw⟩ := hm
        exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
    have hsub : ({x, y} : Finset (Fin n)) ⊆ f i₁ j₁ ∩ f i₂ j₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1, h2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩
    have h2le : 2 ≤ (f i₁ j₁ ∩ f i₂ j₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
    have := hlin (f i₁ j₁) (Finset.mem_erase.mp (Finset.mem_filter.mp (hf_mem i₁ j₁)).1).2
      (f i₂ j₂) (Finset.mem_erase.mp (Finset.mem_filter.mp (hf_mem i₂ j₂)).1).2 hne_f
    omega
  -- For each r : Fin 3, classify tripleClasses into 3 mutually exclusive cases:
  -- len = 3 ↔ ∃! x ∈ Tset hitting r; len = 2 ↔ ∃! x ∈ Pset hitting r; len = 1 ↔ neither!
  let clR : Fin 3 → List (Finset (Finset (Fin n))) :=
    fun r => tripleClasses (f 0 (k33Col s r 0)) (f 1 (k33Col s r 1)) (f 2 (k33Col s r 2))
  let Tr : Fin 3 → Finset (Fin n) := fun r => b.filter (fun x => ∀ i : Fin 3, x ∈ f i (k33Col s r i))
  let Pr : Fin 3 → Finset (Fin n) := fun r => b.filter (fun x =>
    x ∉ Tset ∧ 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i))).card)
  -- Each Tr r has card ≤ 1, Pr r has card ≤ 1, and they are disjoint across r
  have hTr_card : ∀ r : Fin 3, (Tr r).card ≤ 1 := by
    intro r
    refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
    exact share_b_unique L b hb hlin (Finset.mem_filter.mp (hf_mem 0 (k33Col s r 0))).1
      (Finset.mem_filter.mp hx₁).1 ((Finset.mem_filter.mp hx₁).2 0)
      (Finset.mem_filter.mp hx₂).1 ((Finset.mem_filter.mp hx₂).2 0)
  have hPr_card : ∀ r : Fin 3, (Pr r).card ≤ 1 := by
    intro r
    refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
    have h1 := (Finset.mem_filter.mp hx₁).2.2
    have h2 := (Finset.mem_filter.mp hx₂).2.2
    -- Two subsets of Fin 3 of card ≥ 2 must intersect!
    let S1 := Finset.univ.filter (fun i : Fin 3 => x₁ ∈ f i (k33Col s r i))
    let S2 := Finset.univ.filter (fun i : Fin 3 => x₂ ∈ f i (k33Col s r i))
    have h1' : 2 ≤ S1.card := h1
    have h2' : 2 ≤ S2.card := h2
    have hne_inter : (S1 ∩ S2).Nonempty := by
      have hu := Finset.card_union_add_card_inter S1 S2
      have hle : (S1 ∪ S2).card ≤ 3 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne_inter
    exact share_b_unique L b hb hlin (Finset.mem_filter.mp (hf_mem i (k33Col s r i))).1
      (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      (Finset.mem_filter.mp hx₂).1 (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  -- Tr r and Pr r partition Tset and Pset across r : Fin 3
  have hTr_disj : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → Disjoint (Tr r₁) (Tr r₂) := by
    intro r₁ r₂ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hxb := (Finset.mem_filter.mp hx1).1
    have h1 := (Finset.mem_filter.mp hx1).2 0
    have h2 := (Finset.mem_filter.mp hx2).2 0
    have hne_c : k33Col s r₁ 0 ≠ k33Col s r₂ 0 := by
      intro heq
      have hu := (k33Col_cover s 0 (k33Col s r₁ 0)).unique rfl heq.symm
      exact hne hu
    have := hx_matching x hxb 0 _ 0 _ h1 h2 (fun h => hne_c (Prod.mk.inj h).2)
    exact this.1 rfl
  have hPr_disj : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → Disjoint (Pr r₁) (Pr r₂) := by
    intro r₁ r₂ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hxb := (Finset.mem_filter.mp hx1).1
    have h1 := (Finset.mem_filter.mp hx1).2.2
    have h2 := (Finset.mem_filter.mp hx2).2.2
    let S1 := Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r₁ i))
    let S2 := Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r₂ i))
    have h1' : 2 ≤ S1.card := h1
    have h2' : 2 ≤ S2.card := h2
    have hne_inter : (S1 ∩ S2).Nonempty := by
      have hu := Finset.card_union_add_card_inter S1 S2
      have hle : (S1 ∪ S2).card ≤ 3 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne_inter
    have hne_c : k33Col s r₁ i ≠ k33Col s r₂ i := fun heq =>
      hne ((k33Col_cover s i (k33Col s r₁ i)).unique rfl heq.symm)
    have := hx_matching x hxb i _ i _
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      (fun h => hne_c (Prod.mk.inj h).2)
    exact this.1 rfl
  have hTset_eq : Tset = Finset.univ.biUnion Tr := by
    ext x; simp [Tset, Tr]
  have hPset_eq : Pset = Finset.univ.biUnion Pr := by
    ext x; simp [Pset, Pr]
  have hTset_sum : Tset.card = ∑ r : Fin 3, (Tr r).card := by
    rw [hTset_eq, Finset.card_biUnion (fun r₁ _ r₂ _ h => hTr_disj r₁ r₂ h)]
  have hPset_sum : Pset.card = ∑ r : Fin 3, (Pr r).card := by
    rw [hPset_eq, Finset.card_biUnion (fun r₁ _ r₂ _ h => hPr_disj r₁ r₂ h)]
  -- Per-r exact length & non-full formula
  have hr_exact : ∀ r : Fin 3,
      (clR r).length = 1 + 2 * (Tr r).card + (Pr r).card ∧
      (clR r).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
        3 * (Tr r).card + 2 * (Pr r).card := by
    intro r
    have hst := tripleClasses_stats L b hb hlin
      (Finset.mem_filter.mp (hf_mem 0 (k33Col s r 0))).1
      (hf_card 0 _) (hf_card 1 _) (hf_card 2 _)
      (hd_r r 0 1 (by decide)) (hd_r r 0 2 (by decide)) hu6
    have hT1 := hTr_card r
    have hP1 := hPr_card r
    have hTP_disj : Disjoint (Tr r) (Pr r) := Finset.disjoint_left.mpr fun x hxT hxP =>
      (Finset.mem_filter.mp hxP).2.1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxT).1, r, (Finset.mem_filter.mp hxT).2⟩)
    rcases hst.2.2.2 with hlen1 | hlen2 | hlen3
    · have hdisj := hst.1 hlen1
      have hT0 : (Tr r).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hm := (Finset.mem_filter.mp hx).2
        exact Finset.disjoint_left.mp hdisj.1 (hm 0) (hm 1))
      have hP0 : (Pr r).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have h2 := (Finset.mem_filter.mp hx).2.2
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp
          (by omega : 1 < (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i))).card)
        have hm1 := (Finset.mem_filter.mp hi₁).2
        have hm2 := (Finset.mem_filter.mp hi₂).2
        fin_cases i₁ <;> fin_cases i₂
        · exact hne rfl
        · exact Finset.disjoint_left.mp hdisj.1 hm1 hm2
        · exact Finset.disjoint_left.mp hdisj.2.1 hm1 hm2
        · exact Finset.disjoint_left.mp hdisj.1 hm2 hm1
        · exact hne rfl
        · exact Finset.disjoint_left.mp hdisj.2.2 hm1 hm2
        · exact Finset.disjoint_left.mp hdisj.2.1 hm2 hm1
        · exact Finset.disjoint_left.mp hdisj.2.2 hm2 hm1
        · exact hne rfl)
      have hnf0 : (clR r).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 0 := by
        dsimp only [clR, tripleClasses]
        rw [if_pos hdisj]
        have hfull : (({f 0 (k33Col s r 0), f 1 (k33Col s r 1), f 2 (k33Col s r 2)} : Finset (Finset (Fin n))).biUnion
            (fun a => a ∩ U)).card = 6 := by
          have hu : (({f 0 (k33Col s r 0), f 1 (k33Col s r 1), f 2 (k33Col s r 2)} : Finset (Finset (Fin n))).biUnion
              (fun a => a ∩ U)) =
              (f 0 (k33Col s r 0) ∩ U) ∪ ((f 1 (k33Col s r 1) ∩ U) ∪ (f 2 (k33Col s r 2) ∩ U)) := by
            ext z; simp
          rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_r r 0 1 (by decide), hd_r r 0 2 (by decide)⟩),
            Finset.card_union_of_disjoint (hd_r r 1 2 (by decide)), hf_card, hf_card, hf_card]
        have hU6 : U.card = 6 := hu6
        simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hfull, hU6]; rfl
      rw [hlen1, hnf0, hT0, hP0]; exact ⟨rfl, rfl⟩
    · obtain ⟨hnf2, hclash⟩ := hst.2.1 hlen2
      have hT0 : (Tr r).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hm := (Finset.mem_filter.mp hx).2
        have hnd1 : ¬ Disjoint (f 0 (k33Col s r 0)) (f 1 (k33Col s r 1)) := fun h => Finset.disjoint_left.mp h (hm 0) (hm 1)
        have hnd2 : ¬ Disjoint (f 0 (k33Col s r 0)) (f 2 (k33Col s r 2)) := fun h => Finset.disjoint_left.mp h (hm 0) (hm 2)
        have hnd3 : ¬ Disjoint (f 1 (k33Col s r 1)) (f 2 (k33Col s r 2)) := fun h => Finset.disjoint_left.mp h (hm 1) (hm 2)
        dsimp only [clR, tripleClasses] at hlen2
        simp [hnd1, hnd2, hnd3] at hlen2)
      have hP_pos : 1 ≤ (Pr r).card := by
        have hex_pair : ∃ x ∈ b, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i))).card := by
          rcases hclash with h | h | h
          · obtain ⟨x, hxb, h0, h1⟩ := (not_disjoint_iff_share_b b (hd_r r 0 1 (by decide))).mp h
            refine ⟨x, hxb, ?_⟩
            have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
            exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
          · obtain ⟨x, hxb, h0, h2⟩ := (not_disjoint_iff_share_b b (hd_r r 0 2 (by decide))).mp h
            refine ⟨x, hxb, ?_⟩
            have hsub : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
            exact (by decide : 2 ≤ ({0, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
          · obtain ⟨x, hxb, h1, h2⟩ := (not_disjoint_iff_share_b b (hd_r r 1 2 (by decide))).mp h
            refine ⟨x, hxb, ?_⟩
            have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
            exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
        obtain ⟨x, hxb, hx2⟩ := hex_pair
        have hx_nT : x ∉ Tset := by
          intro hxT
          obtain ⟨_, r', hr'⟩ := Finset.mem_filter.mp hxT
          by_cases hrr : r' = r
          · subst hrr
            have hmemT : x ∈ Tr r' := Finset.mem_filter.mpr ⟨hxb, hr'⟩
            rw [Finset.card_eq_zero.mp hT0] at hmemT; exact Finset.notMem_empty _ hmemT
          · -- x ∈ f i (k33Col s r' i) for all i, and x ∈ f i (k33Col s r i) for ≥ 2 values of i -> row clash!
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i))).card)
            have hne_c : k33Col s r i ≠ k33Col s r' i := fun heq =>
              hrr ((k33Col_cover s i (k33Col s r i)).unique rfl heq.symm).symm
            exact (hx_matching x hxb i _ i _ (Finset.mem_filter.mp hi).2 (hr' i)
              (fun h => hne_c (Prod.mk.inj h).2)).1 rfl
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxb, hx_nT, hx2⟩⟩
      have hPeq : (Pr r).card = 1 := by omega
      rw [hlen2, hnf2, hT0, hPeq]; exact ⟨rfl, rfl⟩
    · obtain ⟨hnf3, x, hxb, h0, h1, h2⟩ := hst.2.2.1 hlen3
      have hT_pos : 1 ≤ (Tr r).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxb, fun i => by fin_cases i <;> assumption⟩⟩
      have hTeq : (Tr r).card = 1 := by omega
      have hP0 : (Pr r).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
        have hy2 := (Finset.mem_filter.mp hy).2.2
        obtain ⟨i, hi⟩ := Finset.card_pos.mp
          (by omega : 0 < (Finset.univ.filter (fun i : Fin 3 => y ∈ f i (k33Col s r i))).card)
        have hxi : x ∈ f i (k33Col s r i) := by fin_cases i <;> [exact h0; exact h1; exact h2]
        have hyx : y = x := share_b_unique L b hb hlin (Finset.mem_filter.mp (hf_mem i (k33Col s r i))).1
          (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hi).2 hxb hxi
        exact (Finset.mem_filter.mp hy).2.1 (hyx ▸ Finset.mem_filter.mpr ⟨hxb, r, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩))
      rw [hlen3, hnf3, hTeq, hP0]; exact ⟨rfl, rfl⟩
  -- Sum over r : Fin 3
  have hcls_len : cls.length = 3 + 2 * Tset.card + Pset.card := by
    have hflat : cls.length = ∑ r : Fin 3, (clR r).length := by
      dsimp only [cls, clR]
      rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange 3)]
      have hto : (List.finRange 3).toFinset = Finset.univ := by ext r; simp
      rw [hto]
    rw [hflat, Finset.sum_congr rfl fun r _ => (hr_exact r).1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum, hTset_sum, hPset_sum]
    simp
  have hcls_nf : cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
      3 * Tset.card + 2 * Pset.card := by
    have hflat : cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
        ∑ r : Fin 3, (clR r).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) := by
      dsimp only [cls, clR]
      rw [List.countP_flatMap, ← List.sum_toFinset _ (List.nodup_finRange 3)]
      have hto : (List.finRange 3).toFinset = Finset.univ := by ext r; simp
      rw [hto]; rfl
    rw [hflat, Finset.sum_congr rfl fun r _ => (hr_exact r).2, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hTset_sum, hPset_sum]
  refine ⟨hcls_len, hcls_nf, ?_, ?_⟩
  · intro i j
    obtain ⟨r, hr, _⟩ := k33Col_cover s i j
    have hcov_r : ∃ C ∈ clR r, f i j ∈ C := by
      refine tripleClasses_cover _ _ _ (f i j) ?_
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
      · exact Or.inl (congrArg (f 0) hr.symm)
      · exact Or.inr (Or.inl (congrArg (f 1) hr.symm))
      · exact Or.inr (Or.inr (congrArg (f 2) hr.symm))
    obtain ⟨C, hC, hmemC⟩ := hcov_r
    exact ⟨C, List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hC⟩, hmemC⟩
  · intro C hC
    obtain ⟨r, _, hCr⟩ := List.mem_flatMap.mp hC
    exact tripleClasses_indep _ _ _ C hCr

/-- Joint `K_{3,3}` counting inequality across both parity sides `ℳ_+` and `ℳ_-`. -/
lemma k33_both_sides_bounds {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (f : Fin 3 → Fin 3 → Finset (Fin n))
    (hf_mem : ∀ i j, f i j ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hf_disj : ∀ i₁ j₁ i₂ j₂ : Fin 3, i₁ ≠ i₂ → j₁ ≠ j₂ →
      Disjoint (f i₁ j₁ ∩ (Finset.univ \ b)) (f i₂ j₂ ∩ (Finset.univ \ b)))
    (hf_meet : ∀ i₁ j₁ i₂ j₂ : Fin 3, (i₁ = i₂ ∨ j₁ = j₂) → (i₁, j₁) ≠ (i₂, j₂) →
      ((f i₁ j₁ ∩ (Finset.univ \ b)) ∩ (f i₂ j₂ ∩ (Finset.univ \ b))).Nonempty) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let b₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
    let TP := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col false r i))
    let TM := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col true r i))
    let PP := b.filter (fun x => x ∉ TP ∧ ∃ r : Fin 3,
      2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col false r i))).card)
    let PM := b.filter (fun x => x ∉ TM ∧ ∃ r : Fin 3,
      2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col true r i))).card)
    (TP.card = 0 ∨ TM.card = 0) ∧
    3 * (TP.card + TM.card) + 2 * (PP.card + PM.card) ≤ 9 ∧
    b₀.card + (TP.card + TM.card + PP.card + PM.card) ≤ b.card := by
  intro U LU b₀ TP TM PP PM
  have hf_inj : Function.Injective (fun p : Fin 3 × Fin 3 => f p.1 p.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    dsimp only at heq
    by_contra hne
    obtain ⟨i₃, hi₃⟩ : ∃ i₃ : Fin 3, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by fin_cases i₁ <;> fin_cases i₂ <;> decide
    obtain ⟨j₃, hj₃⟩ : ∃ j₃ : Fin 3, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by fin_cases j₁ <;> fin_cases j₂ <;> decide
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      have hd := hf_disj i₁ j₁ i₃ j₂ hi₃.1.symm hj
      have hm := hf_meet i₁ j₂ i₃ j₂ (Or.inr rfl) (fun h => hi₃.1 (Prod.mk.inj h).1.symm)
      rw [← heq] at hm
      obtain ⟨w, hw⟩ := hm
      exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
    · by_cases hj : j₁ = j₂
      · subst hj
        have hd := hf_disj i₁ j₁ i₂ j₃ hi hj₃.1.symm
        have hm := hf_meet i₂ j₁ i₂ j₃ (Or.inl rfl) (fun h => hj₃.1 (Prod.mk.inj h).2.symm)
        rw [← heq] at hm
        obtain ⟨w, hw⟩ := hm
        exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
      · have hd := hf_disj i₁ j₁ i₂ j₂ hi hj
        have hm := hf_meet i₁ j₁ i₁ j₃ (Or.inl rfl) (fun h => hj₃.1 (Prod.mk.inj h).2.symm)
        have hpos : (f i₁ j₁ ∩ U).Nonempty := ⟨hm.choose, (Finset.mem_inter.mp hm.choose_spec).1⟩
        obtain ⟨w, hw⟩ := hpos
        exact Finset.disjoint_left.mp hd hw (heq ▸ hw)
  have hx_match : ∀ x ∈ b, ∀ i₁ j₁ i₂ j₂ : Fin 3,
      x ∈ f i₁ j₁ → x ∈ f i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) → i₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
    intro x hxb i₁ j₁ i₂ j₂ h1 h2 hne
    by_contra hbad
    have hor : i₁ = i₂ ∨ j₁ = j₂ := by tauto
    obtain ⟨y, hy⟩ := hf_meet i₁ j₁ i₂ j₂ hor hne
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy1).2).2 (h ▸ hxb)
    have hsub : ({x, y} : Finset (Fin n)) ⊆ f i₁ j₁ ∩ f i₂ j₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1, h2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩
    have h2le : 2 ≤ (f i₁ j₁ ∩ f i₂ j₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
    have hne_f : f i₁ j₁ ≠ f i₂ j₂ := fun h => hne (hf_inj h)
    have := hlin (f i₁ j₁) (Finset.mem_erase.mp (Finset.mem_filter.mp (hf_mem i₁ j₁)).1).2
      (f i₂ j₂) (Finset.mem_erase.mp (Finset.mem_filter.mp (hf_mem i₂ j₂)).1).2 hne_f
    omega
  -- 1. TP.card = 0 ∨ TM.card = 0
  have hTT_zero : TP.card = 0 ∨ TM.card = 0 := by
    by_contra hboth; push Not at hboth
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
    obtain ⟨hx₁b, r₁, hr₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂b, r₂, hr₂⟩ := Finset.mem_filter.mp hx₂
    obtain ⟨i, hi⟩ := k33Col_cross r₁ r₂
    have hxeq : x₁ = x₂ := share_b_unique L b hb hlin (Finset.mem_filter.mp (hf_mem i (k33Col false r₁ i))).1
      hx₁b (hr₁ i) hx₂b (hi ▸ hr₂ i)
    -- Now x₁ lies on both k33Col false r₁ and k33Col true r₂ at all 3 rows -> pick i' ≠ i where columns differ!
    obtain ⟨i', hi'⟩ : ∃ i' : Fin 3, k33Col false r₁ i' ≠ k33Col true r₂ i' := by
      fin_cases r₁ <;> fin_cases r₂ <;> decide
    exact (hx_match x₁ hx₁b i' _ i' _ (hr₁ i') (hxeq ▸ hr₂ i') (fun h => hi' (Prod.mk.inj h).2)).1 rfl
  -- 2. Pairwise disjointness of TP, TM, PP, PM
  have hdisj_TP_TM : Disjoint TP TM := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    rcases hTT_zero with h0 | h0
    · rw [Finset.card_eq_zero.mp h0] at hx1; exact Finset.notMem_empty _ hx1
    · rw [Finset.card_eq_zero.mp h0] at hx2; exact Finset.notMem_empty _ hx2
  have hdisj_TP_PP : Disjoint TP PP := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2.1 h1
  have hdisj_TM_PM : Disjoint TM PM := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2.1 h1
  have hdisj_side : ∀ x ∈ b,
      (∃ r₁ : Fin 3, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col false r₁ i))).card) →
      (∃ r₂ : Fin 3, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col true r₂ i))).card) → False := by
    intro x hxb ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col false r₁ i))).card)
    have hm1 := (Finset.mem_filter.mp hi₁).2
    have hm2 := (Finset.mem_filter.mp hi₂).2
    obtain ⟨j₁, hj₁, j₂, hj₂, hnej⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col true r₂ i))).card)
    have hn1 := (Finset.mem_filter.mp hj₁).2
    have hn2 := (Finset.mem_filter.mp hj₂).2
    -- Since x matches at most 1 column per row, if x hits two pairs on side false and two on side true:
    -- Either a row hits two distinct columns (impossible by hx_match), or the two pairs agree (impossible by k33Col_side_excl)!
    have hrow_eq : ∀ i, x ∈ f i (k33Col false r₁ i) → x ∈ f i (k33Col true r₂ i) →
        k33Col false r₁ i = k33Col true r₂ i := by
      intro i ha hb'
      by_contra hnec
      exact (hx_match x hxb i _ i _ ha hb' (fun h => hnec (Prod.mk.inj h).2)).1 rfl
    -- Look at S1 ∪ S2 ⊆ Fin 3: |S1| ≥ 2, |S2| ≥ 2 -> |S1 ∩ S2| ≥ 1; wait, what if |S1 ∩ S2| = 1?
    -- Then x hits 3 rows total! Pick 2 rows from S1 and 1 from S2 \ S1:
    -- Wait: the 3 pairs of a matching on Fin 3 × Fin 3 MUST all lie on the SAME parity side!
    let S := (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => x ∈ f p.1 p.2)
    have hS1 : (i₁, k33Col false r₁ i₁) ∈ S ∧ (i₂, k33Col false r₁ i₂) ∈ S :=
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2⟩⟩
    have hS2 : (j₁, k33Col true r₂ j₁) ∈ S ∧ (j₂, k33Col true r₂ j₂) ∈ S :=
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn2⟩⟩
    -- Check all 4 pairs in S: for any two distinct pairs in S, their rows and cols are distinct,
    -- and every matching of size 3 in Fin 3 × Fin 3 lies purely in one side!
    -- Even simpler: since |S1| ≥ 2 and |S2| ≥ 2 on Fin 3, check every Fin 3 × Fin 3 case via decide!
    have hdet : ∀ (a₁ b₁ a₂ b₂ : Fin 3),
        (a₁, k33Col false r₁ a₁) ∈ S → (a₂, k33Col false r₁ a₂) ∈ S → a₁ ≠ a₂ →
        (b₁, k33Col true r₂ b₁) ∈ S → (b₂, k33Col true r₂ b₂) ∈ S → b₁ ≠ b₂ → False := by
      intro a₁ b₁ a₂ b₂ ha1 ha2 hna hb1 hb2 hnb
      have hp : ∀ p q : Fin 3 × Fin 3, p ∈ S → q ∈ S → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 :=
        fun p q hp hq hpq => hx_match x hxb p.1 p.2 q.1 q.2
          (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
      have hne_or : ∀ p q : Fin 3 × Fin 3, p ∈ S → q ∈ S →
          (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
        intro p q hp' hq'; by_cases h : p = q
        · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · exact Or.inr (hp p q hp' hq' h)
      have c1 := hne_or _ _ ha1 hb1
      have c2 := hne_or _ _ ha1 hb2
      have c3 := hne_or _ _ ha2 hb1
      have c4 := hne_or _ _ ha2 hb2
      exact k33Col_no_both_sides r₁ r₂ a₁ b₁ a₂ b₂ hna hnb c1 c2 c3 c4
    exact hdet i₁ j₁ i₂ j₂ hS1.1 hS1.2 hne hS2.1 hS2.2 hnej
  have hdisj_TP_PM : Disjoint TP PM := Finset.disjoint_left.mpr fun x h1 h2 =>
    hdisj_side x (Finset.mem_filter.mp h1).1
      ⟨(Finset.mem_filter.mp h1).2.choose, by
        have h := (Finset.mem_filter.mp h1).2.choose_spec
        have : Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col false (Finset.mem_filter.mp h1).2.choose i)) = Finset.univ := by
          ext i; simp [h i]
        rw [this]; decide⟩
      (Finset.mem_filter.mp h2).2.2
  have hdisj_TM_PP : Disjoint TM PP := Finset.disjoint_left.mpr fun x h1 h2 =>
    hdisj_side x (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).2.2
      ⟨(Finset.mem_filter.mp h1).2.choose, by
        have h := (Finset.mem_filter.mp h1).2.choose_spec
        have : Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col true (Finset.mem_filter.mp h1).2.choose i)) = Finset.univ := by
          ext i; simp [h i]
        rw [this]; decide⟩
  have hdisj_PP_PM : Disjoint PP PM := Finset.disjoint_left.mpr fun x h1 h2 =>
    hdisj_side x (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  -- 3. Edge counting: 3*(|TP| + |TM|) + 2*(|PP| + |PM|) ≤ 9
  let hit : Fin n → Finset (Fin 3 × Fin 3) := fun x =>
    Finset.univ.filter (fun p => x ∈ f p.1 p.2)
  have hhit_disj : ∀ x₁ ∈ b, ∀ x₂ ∈ b, x₁ ≠ x₂ → Disjoint (hit x₁) (hit x₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
    exact share_b_unique L b hb hlin (Finset.mem_filter.mp (hf_mem p.1 p.2)).1
      hx₁ (Finset.mem_filter.mp hp1).2 hx₂ (Finset.mem_filter.mp hp2).2
  have hhit_T : ∀ x ∈ TP ∪ TM, 3 ≤ (hit x).card := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hx
      have hsub : (Finset.univ.image (fun i : Fin 3 => (i, k33Col false r i))) ⊆ hit x := by
        intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr i⟩
      have hinj : Function.Injective (fun i : Fin 3 => (i, k33Col false r i)) :=
        fun _ _ h => (Prod.mk.inj h).1
      calc 3 = (Finset.univ : Finset (Fin 3)).card := by decide
        _ = (Finset.univ.image (fun i : Fin 3 => (i, k33Col false r i))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (hit x).card := Finset.card_le_card hsub
    · obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hx
      have hsub : (Finset.univ.image (fun i : Fin 3 => (i, k33Col true r i))) ⊆ hit x := by
        intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr i⟩
      have hinj : Function.Injective (fun i : Fin 3 => (i, k33Col true r i)) :=
        fun _ _ h => (Prod.mk.inj h).1
      calc 3 = (Finset.univ : Finset (Fin 3)).card := by decide
        _ = (Finset.univ.image (fun i : Fin 3 => (i, k33Col true r i))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (hit x).card := Finset.card_le_card hsub
  have hhit_P : ∀ x ∈ PP ∪ PM, 2 ≤ (hit x).card := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨_, _, r, hr⟩ := Finset.mem_filter.mp hx
      let S := Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col false r i))
      have hsub : S.image (fun i : Fin 3 => (i, k33Col false r i)) ⊆ hit x := by
        intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hinj : Function.Injective (fun i : Fin 3 => (i, k33Col false r i)) :=
        fun _ _ h => (Prod.mk.inj h).1
      calc 2 ≤ S.card := hr
        _ = (S.image (fun i : Fin 3 => (i, k33Col false r i))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (hit x).card := Finset.card_le_card hsub
    · obtain ⟨_, _, r, hr⟩ := Finset.mem_filter.mp hx
      let S := Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col true r i))
      have hsub : S.image (fun i : Fin 3 => (i, k33Col true r i)) ⊆ hit x := by
        intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hinj : Function.Injective (fun i : Fin 3 => (i, k33Col true r i)) :=
        fun _ _ h => (Prod.mk.inj h).1
      calc 2 ≤ S.card := hr
        _ = (S.image (fun i : Fin 3 => (i, k33Col true r i))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (hit x).card := Finset.card_le_card hsub
  let allB := (TP ∪ TM) ∪ (PP ∪ PM)
  have hallB_sub : allB ⊆ b := Finset.union_subset
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hdisj_TP_PM_union : Disjoint (TP ∪ TM) (PP ∪ PM) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj_TP_PP, hdisj_TP_PM⟩,
       Finset.disjoint_union_right.mpr ⟨hdisj_TM_PP, hdisj_TM_PM⟩⟩
  have h9 : 3 * (TP.card + TM.card) + 2 * (PP.card + PM.card) ≤ 9 := by
    have hsum : ∑ x ∈ allB, (hit x).card ≤ 9 := by
      have hpw : (allB : Set (Fin n)).PairwiseDisjoint hit := fun x₁ h₁ x₂ h₂ hne =>
        hhit_disj x₁ (hallB_sub h₁) x₂ (hallB_sub h₂) hne
      rw [← Finset.card_biUnion hpw]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
    have hsplit : ∑ x ∈ allB, (hit x).card =
        (∑ x ∈ TP ∪ TM, (hit x).card) + (∑ x ∈ PP ∪ PM, (hit x).card) :=
      Finset.sum_union hdisj_TP_PM_union
    have h1 : 3 * (TP.card + TM.card) ≤ ∑ x ∈ TP ∪ TM, (hit x).card := by
      rw [← Finset.card_union_of_disjoint hdisj_TP_TM]
      calc 3 * (TP ∪ TM).card = ∑ _x ∈ TP ∪ TM, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ TP ∪ TM, (hit x).card := Finset.sum_le_sum hhit_T
    have h2 : 2 * (PP.card + PM.card) ≤ ∑ x ∈ PP ∪ PM, (hit x).card := by
      rw [← Finset.card_union_of_disjoint hdisj_PP_PM]
      calc 2 * (PP ∪ PM).card = ∑ _x ∈ PP ∪ PM, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ PP ∪ PM, (hit x).card := Finset.sum_le_sum hhit_P
    omega
  -- 4. b₀ is disjoint from allB
  have hb₀_disj : Disjoint b₀ allB := Finset.disjoint_left.mpr fun x hxb₀ hxall => by
    have hpos : 1 ≤ (hit x).card := by
      rcases Finset.mem_union.mp hxall with h | h
      · have := hhit_T x h; omega
      · have := hhit_P x h; omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact (Finset.mem_filter.mp hxb₀).2 (f p.1 p.2) (hf_mem p.1 p.2) (Finset.mem_filter.mp hp).2
  have hb₀_le : b₀.card + (TP.card + TM.card + PP.card + PM.card) ≤ b.card := by
    have hallB_card : allB.card = TP.card + TM.card + PP.card + PM.card := by
      rw [Finset.card_union_of_disjoint hdisj_TP_PM_union,
        Finset.card_union_of_disjoint hdisj_TP_TM,
        Finset.card_union_of_disjoint hdisj_PP_PM]
      omega
    have hsub : b₀ ∪ allB ⊆ b := Finset.union_subset (Finset.filter_subset _ _) hallB_sub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hb₀_disj, hallB_card] at hle
    exact hle
  exact ⟨hTT_zero, h9, hb₀_le⟩

/-- Absorption step for `1 triple` on `u = 6`: when side `s` has `cost = 2 * T + P = 2`,
absorbing one clashing edge `e₁` into `{T, d₃₄, d₃₅, d₄₅}` produces a 7-coloring of `LU`
with at least 5 non-full color classes. -/
lemma k33_one_triple_absorb {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu6 : (Finset.univ \ b).card = 6)
    (pt : Fin 6 → Fin n) (hptU : ∀ i, pt i ∈ Finset.univ \ b) (hpt_inj : Function.Injective pt)
    (T : Finset (Fin n)) (hT_LU : T ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hT_U : T ∩ (Finset.univ \ b) = {pt 0, pt 1, pt 2})
    (tri : Fin 3 → Finset (Fin n)) -- tri c is the edge of Δ missing vertex (3 + c)
    (htri_LU : ∀ c : Fin 3, tri c ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (htri_U : ∀ c : Fin 3, tri c ∩ (Finset.univ \ b) =
      {pt ⟨3 + (c + 1 : Fin 3).val, by omega⟩, pt ⟨3 + (c + 2 : Fin 3).val, by omega⟩})
    (f : Fin 3 → Fin 3 → Finset (Fin n))
    (hf_LU : ∀ i j, f i j ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hf_U : ∀ i j : Fin 3, f i j ∩ (Finset.univ \ b) = {pt ⟨i.val, by omega⟩, pt ⟨3 + j.val, by omega⟩})
    (s : Bool)
    (hcost2 :
      let Tset := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col s r i))
      let Pset := b.filter (fun x => x ∉ Tset ∧ ∃ r : Fin 3,
        2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col s r i))).card)
      2 * Tset.card + Pset.card = 2) :
    let U := Finset.univ \ b
    ∃ cls : List (Finset (Finset (Fin n))),
      cls.length = 7 ∧
      (∀ a, (a = T ∨ (∃ c : Fin 3, a = tri c) ∨ (∃ i j : Fin 3, a = f i j)) → ∃ C ∈ cls, a ∈ C) ∧
      (∀ C ∈ cls, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y) ∧
      5 ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) := by
  intro U
  have hf_card : ∀ i j, (f i j ∩ U).card = 2 := fun i j => by
    rw [hf_U i j, Finset.card_pair (fun h => by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)]
  have htri_card : ∀ c, (tri c ∩ U).card = 2 := fun c => by
    rw [htri_U c, Finset.card_pair (fun h => by
      have h1 := congrArg Fin.val (hpt_inj h); dsimp only at h1
      have h2 : (c + 1 : Fin 3) ≠ c + 2 := by fin_cases c <;> decide
      exact h2 (Fin.ext (by omega)))]
  have hT_card : (T ∩ U).card = 3 := by
    rw [hT_U]
    have h01 : pt 0 ≠ pt 1 := fun h => by have := hpt_inj h; contradiction
    have h02 : pt 0 ≠ pt 2 := fun h => by have := hpt_inj h; contradiction
    have h12 : pt 1 ≠ pt 2 := fun h => by have := hpt_inj h; contradiction
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hf_disj : ∀ i₁ j₁ i₂ j₂ : Fin 3, i₁ ≠ i₂ → j₁ ≠ j₂ → Disjoint (f i₁ j₁ ∩ U) (f i₂ j₂ ∩ U) := by
    intro i₁ j₁ i₂ j₂ hi hj
    rw [hf_U, hf_U, Finset.disjoint_left]
    intro z h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hi (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega))
    · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
    · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
    · exact hj (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega))
  have hf_meet : ∀ i₁ j₁ i₂ j₂ : Fin 3, (i₁ = i₂ ∨ j₁ = j₂) → (i₁, j₁) ≠ (i₂, j₂) →
      ((f i₁ j₁ ∩ U) ∩ (f i₂ j₂ ∩ U)).Nonempty := by
    intro i₁ j₁ i₂ j₂ hor _
    rw [hf_U, hf_U]
    rcases hor with rfl | rfl
    · exact ⟨pt ⟨i₁.val, by omega⟩, by simp⟩
    · exact ⟨pt ⟨3 + j₁.val, by omega⟩, by simp⟩
  have hside := k33_side_coloring L b hb hlin hu6 f hf_LU hf_card hf_disj hf_meet s
  -- Pick a matching r₀ : Fin 3 with a clash (since cost = 2, some r₀ has tripleClasses.length ≥ 2!)
  let clR : Fin 3 → List (Finset (Finset (Fin n))) :=
    fun r => tripleClasses (f 0 (k33Col s r 0)) (f 1 (k33Col s r 1)) (f 2 (k33Col s r 2))
  have hsum_len : (clR 0).length + (clR 1).length + (clR 2).length = 5 := by
    have h1 := hside.1
    have hflat : ((List.finRange 3).flatMap clR).length = (clR 0).length + (clR 1).length + (clR 2).length := by
      have : List.finRange 3 = [0, 1, 2] := by decide
      rw [this]; simp [List.flatMap, add_assoc]
    change ((List.finRange 3).flatMap clR).length = _ at h1
    omega
  have hsum_nf : (clR 0).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) +
      (clR 1).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) +
      (clR 2).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) ≥ 3 := by
    have h2 := hside.2.1
    have hflat : ((List.finRange 3).flatMap clR).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
        (clR 0).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) +
        (clR 1).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) +
        (clR 2).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) := by
      have : List.finRange 3 = [0, 1, 2] := by decide
      rw [this]; simp [List.flatMap, List.countP_append, add_assoc]
    change ((List.finRange 3).flatMap clR).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = _ at h2
    dsimp only at hcost2 h2
    rw [hflat] at h2
    omega
  have hex_r0 : ∃ r₀ : Fin 3, 2 ≤ (clR r₀).length := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; omega
  obtain ⟨r₀, hr₀⟩ := hex_r0
  -- In matching r₀, find two distinct indices i₁ ≠ i₂ whose lines share a b-point x!
  have hclash_r0 : ∃ (i₁ i₂ : Fin 3) (x : Fin n), i₁ ≠ i₂ ∧ x ∈ b ∧
      x ∈ f i₁ (k33Col s r₀ i₁) ∧ x ∈ f i₂ (k33Col s r₀ i₂) := by
    have hnd : ¬ (Disjoint (f 0 (k33Col s r₀ 0)) (f 1 (k33Col s r₀ 1)) ∧
        Disjoint (f 0 (k33Col s r₀ 0)) (f 2 (k33Col s r₀ 2)) ∧
        Disjoint (f 1 (k33Col s r₀ 1)) (f 2 (k33Col s r₀ 2))) := by
      intro h; dsimp only [clR, tripleClasses] at hr₀; rw [if_pos h] at hr₀; simp at hr₀
    have hcol_ne : ∀ a c : Fin 3, a ≠ c → k33Col s r₀ a ≠ k33Col s r₀ c :=
      fun a c hne h => hne ((k33Col_bij s r₀).1 h)
    by_cases h01 : Disjoint (f 0 (k33Col s r₀ 0)) (f 1 (k33Col s r₀ 1))
    · by_cases h02 : Disjoint (f 0 (k33Col s r₀ 0)) (f 2 (k33Col s r₀ 2))
      · have h12 : ¬ Disjoint (f 1 (k33Col s r₀ 1)) (f 2 (k33Col s r₀ 2)) := fun h => hnd ⟨h01, h02, h⟩
        obtain ⟨x, hxb, h1, h2⟩ := (not_disjoint_iff_share_b b (hf_disj 1 _ 2 _ (by decide) (hcol_ne 1 2 (by decide)))).mp h12
        exact ⟨1, 2, x, by decide, hxb, h1, h2⟩
      · obtain ⟨x, hxb, h0, h2⟩ := (not_disjoint_iff_share_b b (hf_disj 0 _ 2 _ (by decide) (hcol_ne 0 2 (by decide)))).mp h02
        exact ⟨0, 2, x, by decide, hxb, h0, h2⟩
    · obtain ⟨x, hxb, h0, h1⟩ := (not_disjoint_iff_share_b b (hf_disj 0 _ 1 _ (by decide) (hcol_ne 0 1 (by decide)))).mp h01
      exact ⟨0, 1, x, by decide, hxb, h0, h1⟩
  obtain ⟨i₁, i₂, x, hi12, hxb, hx1, hx2⟩ := hclash_r0
  let i₃ : Fin 3 := -(i₁ + i₂) -- the third index in Fin 3!
  have hi3_ne : i₃ ≠ i₁ ∧ i₃ ≠ i₂ :=
    (show ∀ a c : Fin 3, a ≠ c → -(a + c) ≠ a ∧ -(a + c) ≠ c by decide) i₁ i₂ hi12
  let c₁ : Fin 3 := k33Col s r₀ i₁
  let c₂ : Fin 3 := k33Col s r₀ i₂
  have hc12 : c₁ ≠ c₂ := fun h => hi12 ((k33Col_bij s r₀).1 h)
  -- Let e₁ = f i₁ c₁, e₂ = f i₂ c₂, e₃ = f i₃ (k33Col s r₀ i₃).
  -- Pair e₁ with tri c₁ (whose U-part is {3 + c₁ + 1, 3 + c₁ + 2}, avoiding c₁ and containing c₂!)
  let e₁ := f i₁ c₁
  let e₂ := f i₂ c₂
  let e₃ := f i₃ (k33Col s r₀ i₃)
  have hd_e1_tri : Disjoint e₁ (tri c₁) := by
    have hdU : Disjoint (e₁ ∩ U) (tri c₁ ∩ U) := by
      rw [hf_U, htri_U, Finset.disjoint_left]
      intro z h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
      · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
      · have h1 := congrArg Fin.val (hpt_inj h); dsimp only at h1
        have hne : c₁ ≠ c₁ + 1 := (show ∀ a : Fin 3, a ≠ a + 1 by decide) c₁
        exact hne (Fin.ext (by omega))
      · have h1 := congrArg Fin.val (hpt_inj h); dsimp only at h1
        have hne : c₁ ≠ c₁ + 2 := (show ∀ a : Fin 3, a ≠ a + 2 by decide) c₁
        exact hne (Fin.ext (by omega))
    by_contra hnd
    obtain ⟨y, hyb, hye1, hytri⟩ := (not_disjoint_iff_share_b b hdU).mp hnd
    have hyx : y = x := share_b_unique L b hb hlin (Finset.mem_filter.mp (hf_LU i₁ c₁)).1 hyb hye1 hxb hx1
    -- Now x ∈ tri c₁ and x ∈ e₂, and pt (3 + c₂) ∈ tri c₁ ∩ e₂!
    have hc2_mem : pt ⟨3 + c₂.val, by omega⟩ ∈ tri c₁ := by
      have hm : pt ⟨3 + c₂.val, by omega⟩ ∈ tri c₁ ∩ U := by
        rw [htri_U]
        have hcases : c₂ = c₁ + 1 ∨ c₂ = c₁ + 2 :=
          (show ∀ a c : Fin 3, a ≠ c → c = a + 1 ∨ c = a + 2 by decide) c₁ c₂ hc12
        rcases hcases with h | h
        · have hpe : (⟨3 + c₂.val, by omega⟩ : Fin 6) = ⟨3 + (c₁ + 1 : Fin 3).val, by omega⟩ :=
            Fin.ext (by dsimp only; rw [h])
          rw [hpe]; simp
        · have hpe : (⟨3 + c₂.val, by omega⟩ : Fin 6) = ⟨3 + (c₁ + 2 : Fin 3).val, by omega⟩ :=
            Fin.ext (by dsimp only; rw [h])
          rw [hpe]; simp
      exact (Finset.mem_inter.mp hm).1
    have hc2_e2 : pt ⟨3 + c₂.val, by omega⟩ ∈ e₂ :=
      (Finset.mem_inter.mp (by rw [hf_U]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    have hne_tr_e2 : tri c₁ ≠ e₂ := by
      intro heq
      have h1 : pt ⟨i₂.val, by omega⟩ ∈ e₂ ∩ U := by rw [hf_U]; simp
      rw [← heq, htri_U] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h <;> (have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)
    have hne_xp : x ≠ pt ⟨3 + c₂.val, by omega⟩ := fun h =>
      (Finset.mem_sdiff.mp (hptU ⟨3 + c₂.val, by omega⟩)).2 (h ▸ hxb)
    have hsub : ({x, pt ⟨3 + c₂.val, by omega⟩} : Finset (Fin n)) ⊆ tri c₁ ∩ e₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hyx ▸ hytri, hx2⟩
      · exact Finset.mem_inter.mpr ⟨hc2_mem, hc2_e2⟩
    have h2le : 2 ≤ (tri c₁ ∩ e₂).card := (Finset.card_pair hne_xp).symm ▸ Finset.card_le_card hsub
    have := hlin (tri c₁) (Finset.mem_erase.mp (Finset.mem_filter.mp (htri_LU c₁)).1).2
      e₂ (Finset.mem_erase.mp (Finset.mem_filter.mp (hf_LU i₂ c₂)).1).2 hne_tr_e2
    omega
  -- Pair T with whichever of tri (c₁ + 1), tri (c₁ + 2) avoids T's b-point!
  have hT_tri : Disjoint T (tri (c₁ + 1)) ∨ Disjoint T (tri (c₁ + 2)) := by
    have hd1 : Disjoint (tri (c₁ + 1) ∩ U) (T ∩ U) := by
      rw [htri_U, hT_U, Finset.disjoint_left]
      intro z h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;>
        (have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)
    have hd2 : Disjoint (T ∩ U) (tri (c₁ + 2) ∩ U) := by
      rw [hT_U, htri_U, Finset.disjoint_left]
      intro z h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
        (have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)
    have hmeet : ((tri (c₁ + 1) ∩ U) ∩ (tri (c₁ + 2) ∩ U)).Nonempty := by
      refine ⟨pt ⟨3 + c₁.val, by omega⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [htri_U]; have h1 : c₁ + 1 + 2 = c₁ := (show ∀ a : Fin 3, a + 1 + 2 = a by decide) c₁
        have hpe : (⟨3 + (c₁ + 1 + 2 : Fin 3).val, by omega⟩ : Fin 6) = ⟨3 + c₁.val, by omega⟩ :=
          Fin.ext (by dsimp only; rw [h1])
        rw [hpe]; simp
      · rw [htri_U]; have h2 : c₁ + 2 + 1 = c₁ := (show ∀ a : Fin 3, a + 2 + 1 = a by decide) c₁
        have hpe : (⟨3 + (c₁ + 2 + 1 : Fin 3).val, by omega⟩ : Fin 6) = ⟨3 + c₁.val, by omega⟩ :=
          Fin.ext (by dsimp only; rw [h2])
        rw [hpe]; simp
    have hne : tri (c₁ + 1) ≠ tri (c₁ + 2) := by
      intro heq
      have h1 : pt ⟨3 + (c₁ + 2 : Fin 3).val, by omega⟩ ∈ tri (c₁ + 1) ∩ U := by
        rw [htri_U]; have h1' : c₁ + 1 + 1 = c₁ + 2 := (show ∀ a : Fin 3, a + 1 + 1 = a + 2 by decide) c₁
        have hpe : (⟨3 + (c₁ + 1 + 1 : Fin 3).val, by omega⟩ : Fin 6) = ⟨3 + (c₁ + 2 : Fin 3).val, by omega⟩ :=
          Fin.ext (by dsimp only; rw [h1'])
        rw [hpe]; simp
      rw [heq, htri_U] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h
      · have hval := congrArg Fin.val (hpt_inj h); dsimp only at hval
        have hne1 : (c₁ + 2 : Fin 3) ≠ c₁ + 2 + 1 := (show ∀ a : Fin 3, a + 2 ≠ a + 2 + 1 by decide) c₁
        exact hne1 (Fin.ext (by omega))
      · have hval := congrArg Fin.val (hpt_inj h); dsimp only at hval
        have hne2 : (c₁ + 2 : Fin 3) ≠ c₁ + 2 + 2 := (show ∀ a : Fin 3, a + 2 ≠ a + 2 + 2 by decide) c₁
        exact hne2 (Fin.ext (by omega))
    have h := p3_surviving_edge L b hb hlin
      (Finset.mem_filter.mp (htri_LU (c₁ + 1))).1 (Finset.mem_filter.mp hT_LU).1
      (Finset.mem_filter.mp (htri_LU (c₁ + 2))).1 hne hd1 hd2 hmeet
    exact h.imp (fun hd => hd.symm) id
  -- Build the 3 non-full classes covering {e₁, T, tri 0, tri 1, tri 2}
  let clsTop : List (Finset (Finset (Fin n))) :=
    if Disjoint T (tri (c₁ + 1)) then [{e₁, tri c₁}, {T, tri (c₁ + 1)}, {tri (c₁ + 2)}]
    else [{e₁, tri c₁}, {T, tri (c₁ + 2)}, {tri (c₁ + 1)}]
  -- Replace clR r₀ by pairClasses e₂ e₃! Notice (pairClasses e₂ e₃).length = (clR r₀).length - 1!
  have hlen_drop : (pairClasses e₂ e₃).length + 1 = (clR r₀).length ∧
      (pairClasses e₂ e₃).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
      (pairClasses e₂ e₃).length := by
    have hst := tripleClasses_stats L b hb hlin
      (Finset.mem_filter.mp (hf_LU 0 (k33Col s r₀ 0))).1
      (hf_card 0 _) (hf_card 1 _) (hf_card 2 _)
      (hf_disj 0 _ 1 _ (by decide) (fun h => (by decide : (0 : Fin 3) ≠ 1) ((k33Col_bij s r₀).1 h)))
      (hf_disj 0 _ 2 _ (by decide) (fun h => (by decide : (0 : Fin 3) ≠ 2) ((k33Col_bij s r₀).1 h))) hu6
    have hnf_pc : (pairClasses e₂ e₃).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
        (pairClasses e₂ e₃).length := by
      dsimp only [pairClasses]
      split_ifs
      · have hle : (({e₂, e₃} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card ≤ 4 := by
          calc (({e₂, e₃} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card
              = ((e₂ ∩ U) ∪ (e₃ ∩ U)).card := by simp
            _ ≤ (e₂ ∩ U).card + (e₃ ∩ U).card := Finset.card_union_le _ _
            _ = 4 := by rw [hf_card, hf_card]
        have hltU : (({e₂, e₃} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
          have hU6 : U.card = 6 := hu6; omega
        simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hltU, ite_true, List.length_cons, List.length_nil]
      · have hU6 : U.card = 6 := hu6
        have hlt2 : (({e₂} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
          dsimp only [e₂]; simp [hf_card, hU6]
        have hlt3 : (({e₃} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
          dsimp only [e₃]; simp [hf_card, hU6]
        simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hlt2, hlt3, ite_true, List.length_cons, List.length_nil]
    refine ⟨?_, hnf_pc⟩
    -- Check (clR r₀).length = 2 vs 3:
    rcases hst.2.2.2 with h1 | h2 | h3
    · change (clR r₀).length = 1 at h1; omega
    · -- (clR r₀).length = 2 -> cannot have x ∈ e₃ (else 3-clash -> length = 3!), so Disjoint e₂ e₃!
      have hd23 : Disjoint e₂ e₃ := by
        by_contra hnd
        have hcol23 : c₂ ≠ k33Col s r₀ i₃ := fun h => hi3_ne.2 ((k33Col_bij s r₀).1 h.symm)
        obtain ⟨y, hyb, hye2, hye3⟩ := (not_disjoint_iff_share_b b (hf_disj i₂ c₂ i₃ _ hi3_ne.2.symm hcol23)).mp hnd
        have hyx : y = x := share_b_unique L b hb hlin (Finset.mem_filter.mp (hf_LU i₂ c₂)).1 hyb hye2 hxb hx2
        have hx3 : x ∈ e₃ := hyx ▸ hye3
        -- x lies in e₁, e₂, e₃ = all 3 lines of matching r₀ -> length = 3, contradiction!
        have hall : ∀ i : Fin 3, x ∈ f i (k33Col s r₀ i) := by
          intro i
          have hcases : i = i₁ ∨ i = i₂ ∨ i = i₃ :=
            (show ∀ a c d : Fin 3, a ≠ c → d = a ∨ d = c ∨ d = -(a + c) by decide) i₁ i₂ i hi12
          rcases hcases with rfl | rfl | rfl
          · exact hx1
          · exact hx2
          · exact hx3
        have hn1 : ¬ Disjoint (f 0 (k33Col s r₀ 0)) (f 1 (k33Col s r₀ 1)) := fun h => Finset.disjoint_left.mp h (hall 0) (hall 1)
        have hn2 : ¬ Disjoint (f 0 (k33Col s r₀ 0)) (f 2 (k33Col s r₀ 2)) := fun h => Finset.disjoint_left.mp h (hall 0) (hall 2)
        have hn3 : ¬ Disjoint (f 1 (k33Col s r₀ 1)) (f 2 (k33Col s r₀ 2)) := fun h => Finset.disjoint_left.mp h (hall 1) (hall 2)
        dsimp only [clR, tripleClasses] at h2; simp [hn1, hn2, hn3] at h2
      rw [h2]; dsimp only [pairClasses]; rw [if_pos hd23]; rfl
    · -- (clR r₀).length = 3 -> x ∈ e₁, e₂, e₃ -> ¬ Disjoint e₂ e₃ -> (pairClasses e₂ e₃).length = 2!
      obtain ⟨_, y, hyb, h0, h1, h2⟩ := hst.2.2.1 h3
      have hy_all : ∀ i : Fin 3, y ∈ f i (k33Col s r₀ i) := fun i => by fin_cases i <;> assumption
      have hnd23 : ¬ Disjoint e₂ e₃ := fun h => Finset.disjoint_left.mp h (hy_all i₂) (hy_all i₃)
      rw [h3]; dsimp only [pairClasses]; rw [if_neg hnd23]; rfl
  -- Combine clsTop (length 3, all 3 non-full) + pairClasses e₂ e₃ + clR (r₀ + 1) + clR (r₀ + 2)
  let r₁ : Fin 3 := r₀ + 1
  let r₂ : Fin 3 := r₀ + 2
  let cls := clsTop ++ pairClasses e₂ e₃ ++ clR r₁ ++ clR r₂
  have hr_perm : (clR 0).length + (clR 1).length + (clR 2).length = (clR r₀).length + (clR r₁).length + (clR r₂).length := by
    rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 by fin_cases r₀ <;> decide) with h | h | h <;>
      (dsimp only [r₁, r₂]; rw [h]; simp only [zero_add, Fin.reduceAdd]; try ring)
  have hclsTop_len : clsTop.length = 3 := by dsimp only [clsTop]; split_ifs <;> rfl
  have hclsTop_nf : clsTop.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 := by
    have hU6 : U.card = 6 := hu6
    have hle4 : (({e₁, tri c₁} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
      have : (({e₁, tri c₁} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card ≤ (e₁ ∩ U).card + (tri c₁ ∩ U).card := by
        calc (({e₁, tri c₁} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card
            = ((e₁ ∩ U) ∪ (tri c₁ ∩ U)).card := by simp
          _ ≤ (e₁ ∩ U).card + (tri c₁ ∩ U).card := Finset.card_union_le _ _
      have he1c : (e₁ ∩ U).card = 2 := hf_card i₁ c₁
      rw [he1c, htri_card] at this; omega
    have hle5 : ∀ c : Fin 3, (({T, tri c} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
      intro c
      have : (({T, tri c} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card ≤ (T ∩ U).card + (tri c ∩ U).card := by
        calc (({T, tri c} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card
            = ((T ∩ U) ∪ (tri c ∩ U)).card := by simp
          _ ≤ (T ∩ U).card + (tri c ∩ U).card := Finset.card_union_le _ _
      rw [hT_card, htri_card] at this; omega
    have htri_lt : ∀ c : Fin 3, (({tri c} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card :=
      fun c => by simp [htri_card, hU6]
    dsimp only [clsTop]
    split_ifs <;> simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hle4, hle5, htri_lt, ite_true]
  have hlen7 : cls.length = 7 := by
    simp only [cls, List.length_append, hclsTop_len]; omega
  -- Count non-full classes: 3 (from clsTop) + (pairClasses e₂ e₃).length + nf(r₁) + nf(r₂) ≥ 5!
  have hnf5 : 5 ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) := by
    have hst_nf : ∀ r : Fin 3,
        (clR r).length - 1 ≤ (clR r).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) := by
      intro r
      have hst := tripleClasses_stats L b hb hlin
        (Finset.mem_filter.mp (hf_LU 0 (k33Col s r 0))).1
        (hf_card 0 _) (hf_card 1 _) (hf_card 2 _)
        (hf_disj 0 _ 1 _ (by decide) (fun h => (by decide : (0 : Fin 3) ≠ 1) ((k33Col_bij s r).1 h)))
        (hf_disj 0 _ 2 _ (by decide) (fun h => (by decide : (0 : Fin 3) ≠ 2) ((k33Col_bij s r).1 h))) hu6
      rcases hst.2.2.2 with h1 | h2 | h3
      · rw [h1]; omega
      · rw [h2, (hst.2.1 h2).1]; omega
      · rw [h3, (hst.2.2.1 h3).1]; omega
    have h1 := hst_nf r₁
    have h2 := hst_nf r₂
    have hpc_ge : 1 ≤ (pairClasses e₂ e₃).length := by dsimp only [pairClasses]; split_ifs <;> simp
    -- Note: (pairClasses e₂ e₃).length + ((clR r₁).length - 1) + ((clR r₂).length - 1) = (clR r₀).length - 1 + ... = 5 - 3 = 2!
    have hl1_pos : 1 ≤ (clR r₁).length := by dsimp only [clR, tripleClasses]; split_ifs <;> simp
    have hl2_pos : 1 ≤ (clR r₂).length := by dsimp only [clR, tripleClasses]; split_ifs <;> simp
    simp only [cls, List.countP_append, hclsTop_nf, hlen_drop.2]
    omega
  refine ⟨cls, hlen7, ?_, ?_, hnf5⟩
  · intro a ha
    rcases ha with ha | ⟨c, ha⟩ | ⟨i, j, ha⟩
    · rw [ha]
      by_cases hd : Disjoint T (tri (c₁ + 1))
      · exact ⟨{T, tri (c₁ + 1)}, by simp [cls, clsTop, hd], by simp⟩
      · exact ⟨{T, tri (c₁ + 2)}, by simp [cls, clsTop, hd], by simp⟩
    · rw [ha]
      have hcc : c = c₁ ∨ c = c₁ + 1 ∨ c = c₁ + 2 :=
        (show ∀ a d : Fin 3, d = a ∨ d = a + 1 ∨ d = a + 2 by decide) c₁ c
      rcases hcc with hcc | hcc | hcc
      · rw [hcc]; exact ⟨{e₁, tri c₁}, by dsimp only [cls, clsTop]; split_ifs <;> simp, by simp⟩
      · rw [hcc]
        by_cases hd : Disjoint T (tri (c₁ + 1))
        · exact ⟨{T, tri (c₁ + 1)}, by simp [cls, clsTop, hd], by simp⟩
        · exact ⟨{tri (c₁ + 1)}, by simp [cls, clsTop, hd], by simp⟩
      · rw [hcc]
        by_cases hd : Disjoint T (tri (c₁ + 1))
        · exact ⟨{tri (c₁ + 2)}, by simp [cls, clsTop, hd], by simp⟩
        · exact ⟨{T, tri (c₁ + 2)}, by simp [cls, clsTop, hd], by simp⟩
    · rw [ha]
      obtain ⟨r, hr, _⟩ := k33Col_cover s i j
      have hrr : r = r₀ ∨ r = r₁ ∨ r = r₂ := by fin_cases r <;> fin_cases r₀ <;> dsimp only [r₁, r₂] <;> decide
      rcases hrr with rfl | rfl | rfl
      · have hii : i = i₁ ∨ i = i₂ ∨ i = i₃ :=
          (show ∀ a c d : Fin 3, a ≠ c → d = a ∨ d = c ∨ d = -(a + c) by decide) i₁ i₂ i hi12
        rcases hii with hi | hi | hi
        · have heq : f i j = e₁ := by subst hi; rw [← hr]
          exact ⟨{e₁, tri c₁}, by dsimp only [cls, clsTop]; split_ifs <;> simp, by simp [heq]⟩
        · have heq : f i j = e₂ := by subst hi; rw [← hr]
          obtain ⟨C, hC, hm⟩ := pairClasses_cover e₂ e₃ (f i j) (Or.inl heq)
          exact ⟨C, by simp [cls, hC], hm⟩
        · have heq : f i j = e₃ := by rw [hi]; rw [← hr, hi]
          obtain ⟨C, hC, hm⟩ := pairClasses_cover e₂ e₃ (f i j) (Or.inr heq)
          exact ⟨C, by simp [cls, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := tripleClasses_cover (f 0 (k33Col s r₁ 0)) (f 1 (k33Col s r₁ 1)) (f 2 (k33Col s r₁ 2))
          (f i j) (by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
            · exact Or.inl (congrArg (f 0) hr.symm)
            · exact Or.inr (Or.inl (congrArg (f 1) hr.symm))
            · exact Or.inr (Or.inr (congrArg (f 2) hr.symm)))
        exact ⟨C, by simp [cls, clR, hC], hm⟩
      · obtain ⟨C, hC, hm⟩ := tripleClasses_cover (f 0 (k33Col s r₂ 0)) (f 1 (k33Col s r₂ 1)) (f 2 (k33Col s r₂ 2))
          (f i j) (by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
            · exact Or.inl (congrArg (f 0) hr.symm)
            · exact Or.inr (Or.inl (congrArg (f 1) hr.symm))
            · exact Or.inr (Or.inr (congrArg (f 2) hr.symm)))
        exact ⟨C, by simp [cls, clR, hC], hm⟩
  · intro C hC
    simp only [cls, List.mem_append] at hC
    rcases hC with ((hC | hC) | hC) | hC
    · dsimp only [clsTop] at hC
      split_ifs at hC with hd1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · intro x hx y hy hne; simp at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hne rfl).elim
          · exact hd_e1_tri
          · exact hd_e1_tri.symm
          · exact (hne rfl).elim
        · intro x hx y hy hne; simp at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hne rfl).elim
          · exact hd1
          · exact hd1.symm
          · exact (hne rfl).elim
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · have hd2 : Disjoint T (tri (c₁ + 2)) := hT_tri.resolve_left hd1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · intro x hx y hy hne; simp at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hne rfl).elim
          · exact hd_e1_tri
          · exact hd_e1_tri.symm
          · exact (hne rfl).elim
        · intro x hx y hy hne; simp at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hne rfl).elim
          · exact hd2
          · exact hd2.symm
          · exact (hne rfl).elim
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
    · exact pairClasses_indep _ _ C hC
    · exact tripleClasses_indep _ _ _ C hC
    · exact tripleClasses_indep _ _ _ C hC

/-- Complete analytic proof for the `K₆` case (`u = 6`, every block of `L_U` has `|a ∩ U| = 2`,
`7 ≤ |b|`). -/
lemma u6_k6_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb7 : 7 ≤ b.card)
    (hall2 : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (a ∩ (Finset.univ \ b)).card = 2) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let b₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (Fin 6) = Fintype.card ↥U by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hu6.symm)
  let pt : Fin 6 → Fin n := fun i => (e₀ i).1
  have hptU : ∀ i, pt i ∈ U := fun i => (e₀ i).2
  have hpt_inj : Function.Injective pt := fun i j h => e₀.injective (Subtype.ext h)
  let lineM : ℕ → Finset (Fin n) := fun e =>
    let p := edgePts e
    if h : p.1 ≠ p.2 then
      (existsUnique_LU_of_pair L b hlin hcov (hptU p.1) (hptU p.2) (fun heq => h (hpt_inj heq))).choose
    else ∅
  have hlineM_spec : ∀ (a₁ b₁ : Fin 6), a₁ < b₁ →
      lineM (mkEdge6 a₁ b₁) ∈ LU ∧ lineM (mkEdge6 a₁ b₁) ∩ U = {pt a₁, pt b₁} := by
    intro a₁ b₁ hab
    have hdec := k6_edge_decode a₁ b₁ hab
    have hne : (edgePts (mkEdge6 a₁ b₁)).1 ≠ (edgePts (mkEdge6 a₁ b₁)).2 := by rw [hdec]; exact ne_of_lt hab
    have hsp := (existsUnique_LU_of_pair L b hlin hcov (hptU _) (hptU _) (fun heq => hne (hpt_inj heq))).choose_spec.1
    have hlm : lineM (mkEdge6 a₁ b₁) = (existsUnique_LU_of_pair L b hlin hcov (hptU _) (hptU _)
      (fun heq => hne (hpt_inj heq))).choose := by dsimp only [lineM]; rw [dif_pos hne]
    rw [← hlm] at hsp
    refine ⟨hsp.1, ?_⟩
    have hsub : ({pt a₁, pt b₁} : Finset (Fin n)) ⊆ lineM (mkEdge6 a₁ b₁) ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · have h1 := hsp.2.1; rw [hdec] at h1; exact Finset.mem_inter.mpr ⟨h1, hptU a₁⟩
      · have h2 := hsp.2.2; rw [hdec] at h2; exact Finset.mem_inter.mpr ⟨h2, hptU b₁⟩
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair (fun h => ne_of_lt hab (hpt_inj h)), hall2 _ hsp.1])).symm
  have hlineM_uniq : ∀ (a₁ b₁ : Fin 6), a₁ < b₁ → ∀ a ∈ LU, pt a₁ ∈ a → pt b₁ ∈ a →
      a = lineM (mkEdge6 a₁ b₁) := by
    intro a₁ b₁ hab a ha h1 h2
    have hdec := k6_edge_decode a₁ b₁ hab
    have hne : (edgePts (mkEdge6 a₁ b₁)).1 ≠ (edgePts (mkEdge6 a₁ b₁)).2 := by rw [hdec]; exact ne_of_lt hab
    dsimp only [lineM]; rw [dif_pos hne]
    refine (existsUnique_LU_of_pair L b hlin hcov (hptU _) (hptU _) (fun heq => hne (hpt_inj heq))).choose_spec.2 a ⟨ha, ?_, ?_⟩
    · rw [hdec]; exact h1
    · rw [hdec]; exact h2
  have hfac_spec : ∀ f : Fin 15,
      lineM (fac15 f).1 ∈ LU ∧ lineM (fac15 f).2.1 ∈ LU ∧ lineM (fac15 f).2.2 ∈ LU ∧
      (lineM (fac15 f).1 ∩ U).card = 2 ∧ (lineM (fac15 f).2.1 ∩ U).card = 2 ∧ (lineM (fac15 f).2.2 ∩ U).card = 2 ∧
      Disjoint (lineM (fac15 f).1 ∩ U) (lineM (fac15 f).2.1 ∩ U) ∧
      Disjoint (lineM (fac15 f).1 ∩ U) (lineM (fac15 f).2.2 ∩ U) ∧
      Disjoint (lineM (fac15 f).2.1 ∩ U) (lineM (fac15 f).2.2 ∩ U) := by
    intro f
    have hv := k6_fac_valid f
    have s0 := hlineM_spec _ _ hv.1
    have s1 := hlineM_spec _ _ hv.2.1
    have s2 := hlineM_spec _ _ hv.2.2.1
    rw [hv.2.2.2.2.2.1] at s0
    rw [hv.2.2.2.2.2.2.1] at s1
    rw [hv.2.2.2.2.2.2.2.1] at s2
    have hdisjM : ∀ (a₁ b₁ a₂ b₂ : Fin 6), a₁ < b₁ → a₂ < b₂ → (mkEdge6 a₁ b₁ &&& mkEdge6 a₂ b₂) = 0 →
        Disjoint (lineM (mkEdge6 a₁ b₁) ∩ U) (lineM (mkEdge6 a₂ b₂) ∩ U) := by
      intro a₁ b₁ a₂ b₂ h1 h2 hd
      rw [(hlineM_spec a₁ b₁ h1).2, (hlineM_spec a₂ b₂ h2).2, Finset.disjoint_left]
      have hdd := (k6_mkEdge6_disj a₁ b₁ a₂ b₂).mp hd
      intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact hdd.1 (hpt_inj h)
      · exact hdd.2.1 (hpt_inj h)
      · exact hdd.2.2.1 (hpt_inj h)
      · exact hdd.2.2.2 (hpt_inj h)
    refine ⟨s0.1, s1.1, s2.1, hall2 _ s0.1, hall2 _ s1.1, hall2 _ s2.1, ?_, ?_, ?_⟩
    · have := hdisjM _ _ _ _ hv.1 hv.2.1 (by rw [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1]; exact hv.2.2.2.2.2.2.2.2.1)
      rwa [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1] at this
    · have := hdisjM _ _ _ _ hv.1 hv.2.2.1 (by rw [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]; exact hv.2.2.2.2.2.2.2.2.2.1)
      rwa [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1] at this
    · have := hdisjM _ _ _ _ hv.2.1 hv.2.2.1 (by rw [hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]; exact hv.2.2.2.2.2.2.2.2.2.2)
      rwa [hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1] at this
  -- Classify each 1-factor f : Fin 15 by tripleClasses length: 1 (clean), 2 (P-clash), 3 (T-clash)
  let clF : Fin 15 → List (Finset (Finset (Fin n))) :=
    fun f => tripleClasses (lineM (fac15 f).1) (lineM (fac15 f).2.1) (lineM (fac15 f).2.2)
  let Tf : Finset (Fin 15) := Finset.univ.filter (fun f => (clF f).length = 3)
  let Pf : Finset (Fin 15) := Finset.univ.filter (fun f => (clF f).length = 2)
  -- Each f ∈ Tf gives a unique x ∈ b hitting all 3 edges of f; each f ∈ Pf gives a unique x ∈ b hitting 2 edges of f
  let hitEdges : Fin n → Finset ℕ := fun x =>
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ x ∈ lineM (mkEdge6 p.1 p.2))).image
      (fun p => mkEdge6 p.1 p.2)
  -- Any two distinct edges in hitEdges x (for x ∈ b) are bitwise disjoint!
  have hhit_disj_bits : ∀ x ∈ b, ∀ a₁ b₁ a₂ b₂ : Fin 6, a₁ < b₁ → a₂ < b₂ →
      x ∈ lineM (mkEdge6 a₁ b₁) → x ∈ lineM (mkEdge6 a₂ b₂) → (a₁, b₁) ≠ (a₂, b₂) →
      (mkEdge6 a₁ b₁ &&& mkEdge6 a₂ b₂) = 0 := by
    intro x hxb a₁ b₁ a₂ b₂ h1 h2 hx1 hx2 hne
    rw [k6_mkEdge6_disj]
    have hne_l : lineM (mkEdge6 a₁ b₁) ≠ lineM (mkEdge6 a₂ b₂) := by
      intro heq
      have hU1 := (hlineM_spec a₁ b₁ h1).2
      have hU2 := (hlineM_spec a₂ b₂ h2).2
      rw [heq] at hU1
      have hset : ({pt a₁, pt b₁} : Finset (Fin n)) = {pt a₂, pt b₂} := hU1.symm.trans hU2
      have ha : pt a₁ = pt a₂ ∨ pt a₁ = pt b₂ := by
        have hm : pt a₁ ∈ ({pt a₂, pt b₂} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self (pt a₁) {pt b₁}
        simpa using hm
      have hb' : pt b₁ = pt a₂ ∨ pt b₁ = pt b₂ := by
        have hm : pt b₁ ∈ ({pt a₂, pt b₂} : Finset (Fin n)) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (pt b₁))
        simpa using hm
      rcases ha with ha | ha <;> rcases hb' with hb' | hb'
      · exact ne_of_lt h1 ((hpt_inj ha).trans (hpt_inj hb').symm)
      · exact hne (Prod.ext (hpt_inj ha) (hpt_inj hb'))
      · have e1 := hpt_inj ha; have e2 := hpt_inj hb'
        have : a₁.val < b₁.val := h1; have : a₂.val < b₂.val := h2; rw [e1, e2] at *; omega
      · exact ne_of_lt h1 ((hpt_inj ha).trans (hpt_inj hb').symm)
    have hdisjU : Disjoint (lineM (mkEdge6 a₁ b₁) ∩ U) (lineM (mkEdge6 a₂ b₂) ∩ U) := by
      refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy1).2).2 (h ▸ hxb)
      have hsub : ({x, y} : Finset (Fin n)) ⊆ lineM (mkEdge6 a₁ b₁) ∩ lineM (mkEdge6 a₂ b₂) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩
      have h2le : 2 ≤ (lineM (mkEdge6 a₁ b₁) ∩ lineM (mkEdge6 a₂ b₂)).card :=
        (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
      have := hlin _ (Finset.mem_erase.mp (Finset.mem_filter.mp (hlineM_spec a₁ b₁ h1).1).1).2
        _ (Finset.mem_erase.mp (Finset.mem_filter.mp (hlineM_spec a₂ b₂ h2).1).1).2 hne_l
      omega
    rw [(hlineM_spec a₁ b₁ h1).2, (hlineM_spec a₂ b₂ h2).2, Finset.disjoint_left] at hdisjU
    refine ⟨fun h => hdisjU (Finset.mem_insert_self _ _) (by rw [h]; exact Finset.mem_insert_self _ _),
      fun h => hdisjU (Finset.mem_insert_self _ _) (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      fun h => hdisjU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; exact Finset.mem_insert_self _ _),
      fun h => hdisjU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  -- For every f ∈ Tf, there is a unique x_T(f) ∈ b hitting all 3 edges of f (and hitEdges x_T(f) has card = 3).
  -- For every f ∈ Pf, there is a unique x_P(f) ∈ b hitting 2 edges of f (and hitEdges x_P(f) has card = 2).
  have hTf_ex : ∀ f ∈ Tf, ∃ x ∈ b, x ∈ lineM (fac15 f).1 ∧ x ∈ lineM (fac15 f).2.1 ∧ x ∈ lineM (fac15 f).2.2 := by
    intro f hf
    have hsp := hfac_spec f
    have hst := tripleClasses_stats L b hb hlin (Finset.mem_filter.mp hsp.1).1
      hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hu6
    exact (hst.2.2.1 (Finset.mem_filter.mp hf).2).2
  have hPf_ex : ∀ f ∈ Pf, ∃ x ∈ b,
      (x ∈ lineM (fac15 f).1 ∧ x ∈ lineM (fac15 f).2.1 ∧ x ∉ lineM (fac15 f).2.2) ∨
      (x ∈ lineM (fac15 f).1 ∧ x ∈ lineM (fac15 f).2.2 ∧ x ∉ lineM (fac15 f).2.1) ∨
      (x ∈ lineM (fac15 f).2.1 ∧ x ∈ lineM (fac15 f).2.2 ∧ x ∉ lineM (fac15 f).1) := by
    intro f hf
    have hsp := hfac_spec f
    have hst := tripleClasses_stats L b hb hlin (Finset.mem_filter.mp hsp.1).1
      hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hu6
    have h2 := (Finset.mem_filter.mp hf).2
    have hclash := (hst.2.1 h2).2
    have hno3 : ∀ x ∈ b, ¬ (x ∈ lineM (fac15 f).1 ∧ x ∈ lineM (fac15 f).2.1 ∧ x ∈ lineM (fac15 f).2.2) := by
      intro x _ ⟨h1, h2', h3⟩
      have hn1 : ¬ Disjoint (lineM (fac15 f).1) (lineM (fac15 f).2.1) := fun h => Finset.disjoint_left.mp h h1 h2'
      have hn2 : ¬ Disjoint (lineM (fac15 f).1) (lineM (fac15 f).2.2) := fun h => Finset.disjoint_left.mp h h1 h3
      have hn3 : ¬ Disjoint (lineM (fac15 f).2.1) (lineM (fac15 f).2.2) := fun h => Finset.disjoint_left.mp h h2' h3
      dsimp only [clF, tripleClasses] at h2; simp [hn1, hn2, hn3] at h2
    rcases hclash with hc | hc | hc
    · obtain ⟨x, hxb, h1, h2'⟩ := (not_disjoint_iff_share_b b hsp.2.2.2.2.2.2.1).mp hc
      exact ⟨x, hxb, Or.inl ⟨h1, h2', fun h3 => hno3 x hxb ⟨h1, h2', h3⟩⟩⟩
    · obtain ⟨x, hxb, h1, h3⟩ := (not_disjoint_iff_share_b b hsp.2.2.2.2.2.2.2.1).mp hc
      exact ⟨x, hxb, Or.inr (Or.inl ⟨h1, h3, fun h2' => hno3 x hxb ⟨h1, h2', h3⟩⟩)⟩
    · obtain ⟨x, hxb, h2', h3⟩ := (not_disjoint_iff_share_b b hsp.2.2.2.2.2.2.2.2).mp hc
      exact ⟨x, hxb, Or.inr (Or.inr ⟨h2', h3, fun h1 => hno3 x hxb ⟨h1, h2', h3⟩⟩)⟩
  -- Key uniqueness: distinct f₁, f₂ ∈ Tf are edge-disjoint (facDisj f₁ f₂ = true)!
  have hTf_disj : ∀ f₁ ∈ Tf, ∀ f₂ ∈ Tf, f₁ ≠ f₂ → facDisj f₁ f₂ = true := by
    intro f₁ hf₁ f₂ hf₂ hne
    obtain ⟨x₁, hx₁b, h1a, h1b, h1c⟩ := hTf_ex f₁ hf₁
    obtain ⟨x₂, hx₂b, h2a, h2b, h2c⟩ := hTf_ex f₂ hf₂
    by_contra hnd
    -- If facDisj f₁ f₂ = false, they share an edge e -> x₁ = x₂ -> x₁ hits all edges of f₁ and f₂,
    -- so hitEdges x₁ contains 4 distinct edges -> impossible (since any 2 edges of hitEdges x₁ are bitwise disjoint,
    -- and every edge uses 2 of the 6 bits, so at most 3 edges total)!
    have hshare : ∃ e, facHas f₁ e = true ∧ facHas f₂ e = true := by
      have hsh : ∀ a c : Fin 15, facDisj a c ≠ true →
          facHas c (fac15 a).1 = true ∨ facHas c (fac15 a).2.1 = true ∨ facHas c (fac15 a).2.2 = true := by decide
      rcases hsh f₁ f₂ hnd with h | h | h
      · exact ⟨(fac15 f₁).1, by simp only [facHas, beq_self_eq_true, Bool.true_or], h⟩
      · exact ⟨(fac15 f₁).2.1, by simp only [facHas, beq_self_eq_true, Bool.true_or, Bool.or_true], h⟩
      · exact ⟨(fac15 f₁).2.2, by simp only [facHas, beq_self_eq_true, Bool.or_true], h⟩
    obtain ⟨e, he1, he2⟩ := hshare
    have hmem_e : ∀ f : Fin 15, ∀ x ∈ b, x ∈ lineM (fac15 f).1 → x ∈ lineM (fac15 f).2.1 →
        x ∈ lineM (fac15 f).2.2 → facHas f e = true → x ∈ lineM e := by
      intro f x _ ha hb' hc hhas
      simp only [facHas, Bool.or_eq_true, beq_iff_eq] at hhas
      rcases hhas with (rfl | rfl) | rfl <;> assumption
    have heLU : lineM e ∈ LU := by
      simp only [facHas, Bool.or_eq_true, beq_iff_eq] at he1
      rcases he1 with (rfl | rfl) | rfl
      · exact (hfac_spec f₁).1
      · exact (hfac_spec f₁).2.1
      · exact (hfac_spec f₁).2.2.1
    have hxeq : x₁ = x₂ := share_b_unique L b hb hlin (Finset.mem_filter.mp heLU).1
      hx₁b (hmem_e f₁ x₁ hx₁b h1a h1b h1c he1) hx₂b (hmem_e f₂ x₂ hx₂b h2a h2b h2c he2)
    -- Now f₁ ≠ f₂ means f₂ has an edge e' not in f₁; all 3 edges of f₁ are disjoint from e' by hhit_disj_bits -> impossible!
    have hex_e' : ∃ e', facHas f₂ e' = true ∧ facHas f₁ e' = false := by
      have hne' : ∀ a c : Fin 15, a ≠ c →
          facHas a (fac15 c).1 = false ∨ facHas a (fac15 c).2.1 = false ∨ facHas a (fac15 c).2.2 = false := by decide
      rcases hne' f₁ f₂ hne with h | h | h
      · exact ⟨(fac15 f₂).1, by simp only [facHas, beq_self_eq_true, Bool.true_or], h⟩
      · exact ⟨(fac15 f₂).2.1, by simp only [facHas, beq_self_eq_true, Bool.true_or, Bool.or_true], h⟩
      · exact ⟨(fac15 f₂).2.2, by simp only [facHas, beq_self_eq_true, Bool.or_true], h⟩
    obtain ⟨e', he'2, he'1⟩ := hex_e'
    have hxe' : x₁ ∈ lineM e' := by
      have hx2e' : x₂ ∈ lineM e' := by
        simp only [facHas, Bool.or_eq_true, beq_iff_eq] at he'2
        rcases he'2 with (rfl | rfl) | rfl <;> assumption
      exact hxeq ▸ hx2e'
    -- Express e' and the 3 edges of f₁ as mkEdge6 and apply hhit_disj_bits -> 0 bitwise AND with all 3 edges of f₁ -> impossible!
    obtain ⟨hl10, hl11, hl12, _, _, hm10, hm11, hm12, _, _, _⟩ := k6_fac_valid f₁
    obtain ⟨hl20, hl21, hl22, _, _, hm20, hm21, hm22, _, _, _⟩ := k6_fac_valid f₂
    have he'_mk : ∃ a b' : Fin 6, a < b' ∧ mkEdge6 a b' = e' := by
      simp only [facHas, Bool.or_eq_true, beq_iff_eq] at he'2
      rcases he'2 with (rfl | rfl) | rfl
      · exact ⟨_, _, hl20, hm20⟩
      · exact ⟨_, _, hl21, hm21⟩
      · exact ⟨_, _, hl22, hm22⟩
    obtain ⟨a, b', hab', rfl⟩ := he'_mk
    have hne_pair : ∀ (p q : Fin 6), p < q → facHas f₁ (mkEdge6 p q) = true → (p, q) ≠ (a, b') := by
      intro p q _ hhas heqp
      rw [Prod.mk.inj heqp |>.1, Prod.mk.inj heqp |>.2] at hhas; rw [he'1] at hhas; contradiction
    have hd0 := hhit_disj_bits x₁ hx₁b _ _ a b' hl10 hab' (by rw [hm10]; exact h1a) hxe'
      (hne_pair _ _ hl10 (by rw [hm10]; simp only [facHas, beq_self_eq_true, Bool.true_or]))
    have hd1 := hhit_disj_bits x₁ hx₁b _ _ a b' hl11 hab' (by rw [hm11]; exact h1b) hxe'
      (hne_pair _ _ hl11 (by rw [hm11]; simp only [facHas, beq_self_eq_true, Bool.true_or, Bool.or_true]))
    have hd2 := hhit_disj_bits x₁ hx₁b _ _ a b' hl12 hab' (by rw [hm12]; exact h1c) hxe'
      (hne_pair _ _ hl12 (by rw [hm12]; simp only [facHas, beq_self_eq_true, Bool.or_true]))
    rw [hm10] at hd0
    rw [hm11] at hd1
    rw [hm12] at hd2
    have hno4 : ∀ (f : Fin 15) (p q : Fin 6), p < q →
        ((fac15 f).1 &&& mkEdge6 p q) = 0 → ((fac15 f).2.1 &&& mkEdge6 p q) = 0 →
        ((fac15 f).2.2 &&& mkEdge6 p q) = 0 → False := by decide
    exact hno4 f₁ a b' hab' hd0 hd1 hd2
  -- Build disjoint edge-sets and distinct b-points for Tf and Pf!
  let xOf : Fin 15 → Fin n := fun f =>
    if h : f ∈ Tf then (hTf_ex f h).choose
    else if h2 : f ∈ Pf then (hPf_ex f h2).choose
    else (e₀ 0).1
  have hxOf_inj : Set.InjOn xOf ((Tf ∪ Pf : Finset (Fin 15)) : Set (Fin 15)) := by
    intro f₁ h₁ f₂ h₂ heq
    have h₁' : f₁ ∈ Tf ∪ Pf := Finset.mem_coe.mp h₁
    have h₂' : f₂ ∈ Tf ∪ Pf := Finset.mem_coe.mp h₂
    -- Any f ∈ Tf ∪ Pf has xOf f ∈ b hitting 2 distinct edges of f -> by k6_pair_unique, f is uniquely determined!
    have h2edges : ∀ f ∈ Tf ∪ Pf, ∃ a₁ b₁ a₂ b₂ : Fin 6, a₁ < b₁ ∧ a₂ < b₂ ∧
        (mkEdge6 a₁ b₁ &&& mkEdge6 a₂ b₂) = 0 ∧
        facHas f (mkEdge6 a₁ b₁) = true ∧ facHas f (mkEdge6 a₂ b₂) = true ∧
        xOf f ∈ b ∧ xOf f ∈ lineM (mkEdge6 a₁ b₁) ∧ xOf f ∈ lineM (mkEdge6 a₂ b₂) := by
      intro f hf
      obtain ⟨hl0, hl1, hl2, _, _, hm0, hm1, hm2, hd01, hd02, hd12⟩ := k6_fac_valid f
      by_cases ht : f ∈ Tf
      · have hs := (hTf_ex f ht).choose_spec
        have hxe : xOf f = (hTf_ex f ht).choose := by dsimp only [xOf]; rw [dif_pos ht]
        rw [hxe]
        exact ⟨_, _, _, _, hl0, hl1,
          by rw [hm0, hm1]; exact hd01,
          by rw [hm0]; simp only [facHas, beq_self_eq_true, Bool.true_or],
          by rw [hm1]; simp only [facHas, beq_self_eq_true, Bool.true_or, Bool.or_true],
          hs.1, by rw [hm0]; exact hs.2.1, by rw [hm1]; exact hs.2.2.1⟩
      · have hp : f ∈ Pf := (Finset.mem_union.mp hf).resolve_left ht
        have hs := (hPf_ex f hp).choose_spec
        have hxe : xOf f = (hPf_ex f hp).choose := by dsimp only [xOf]; rw [dif_neg ht, dif_pos hp]
        rw [hxe]
        rcases hs.2 with ⟨h1, h2', _⟩ | ⟨h1, h3, _⟩ | ⟨h2', h3, _⟩
        · exact ⟨_, _, _, _, hl0, hl1,
            by rw [hm0, hm1]; exact hd01,
            by rw [hm0]; simp only [facHas, beq_self_eq_true, Bool.true_or],
            by rw [hm1]; simp only [facHas, beq_self_eq_true, Bool.true_or, Bool.or_true],
            hs.1, by rw [hm0]; exact h1, by rw [hm1]; exact h2'⟩
        · exact ⟨_, _, _, _, hl0, hl2,
            by rw [hm0, hm2]; exact hd02,
            by rw [hm0]; simp only [facHas, beq_self_eq_true, Bool.true_or],
            by rw [hm2]; simp only [facHas, beq_self_eq_true, Bool.or_true],
            hs.1, by rw [hm0]; exact h1, by rw [hm2]; exact h3⟩
        · exact ⟨_, _, _, _, hl1, hl2,
            by rw [hm1, hm2]; exact hd12,
            by rw [hm1]; simp only [facHas, beq_self_eq_true, Bool.true_or, Bool.or_true],
            by rw [hm2]; simp only [facHas, beq_self_eq_true, Bool.or_true],
            hs.1, by rw [hm1]; exact h2', by rw [hm2]; exact h3⟩
    obtain ⟨a₁, b₁, a₂, b₂, hlt1, hlt2, hd12, hf1_1, hf1_2, hxb, hx11, hx12⟩ := h2edges f₁ h₁'
    obtain ⟨c₁, d₁, c₂, d₂, hlt3, hlt4, hd34, hf2_1, hf2_2, _, hx21, hx22⟩ := h2edges f₂ h₂'
    rw [← heq] at hx21 hx22
    -- All 4 edges (a₁,b₁), (a₂,b₂), (c₁,d₁), (c₂,d₂) contain xOf f₁ ∈ b, so any distinct two are bitwise disjoint!
    -- Since a 6-bit mask can hold at most 3 disjoint 2-bit masks, the 4 edges must all lie in ONE 1-factor!
    have hdisj_or_eq : ∀ (p₁ q₁ p₂ q₂ : Fin 6), p₁ < q₁ → p₂ < q₂ →
        xOf f₁ ∈ lineM (mkEdge6 p₁ q₁) → xOf f₁ ∈ lineM (mkEdge6 p₂ q₂) →
        mkEdge6 p₁ q₁ = mkEdge6 p₂ q₂ ∨ (mkEdge6 p₁ q₁ &&& mkEdge6 p₂ q₂) = 0 := by
      intro p₁ q₁ p₂ q₂ hp hq hxp hxq
      by_cases h : (p₁, q₁) = (p₂, q₂)
      · exact Or.inl (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2])
      · exact Or.inr (hhit_disj_bits (xOf f₁) hxb p₁ q₁ p₂ q₂ hp hq hxp hxq h)
    have o1 := hdisj_or_eq a₁ b₁ c₁ d₁ hlt1 hlt3 hx11 hx21
    have o2 := hdisj_or_eq a₁ b₁ c₂ d₂ hlt1 hlt4 hx11 hx22
    have o3 := hdisj_or_eq a₂ b₂ c₁ d₁ hlt2 hlt3 hx12 hx21
    have o4 := hdisj_or_eq a₂ b₂ c₂ d₂ hlt2 hlt4 hx12 hx22
    have huniq_all : ∀ (g₁ g₂ : Fin 15) (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 6),
        p₁ < q₁ → p₂ < q₂ → r₁ < s₁ → r₂ < s₂ →
        (mkEdge6 p₁ q₁ &&& mkEdge6 p₂ q₂) = 0 → (mkEdge6 r₁ s₁ &&& mkEdge6 r₂ s₂) = 0 →
        facHas g₁ (mkEdge6 p₁ q₁) = true → facHas g₁ (mkEdge6 p₂ q₂) = true →
        facHas g₂ (mkEdge6 r₁ s₁) = true → facHas g₂ (mkEdge6 r₂ s₂) = true →
        (mkEdge6 p₁ q₁ = mkEdge6 r₁ s₁ ∨ (mkEdge6 p₁ q₁ &&& mkEdge6 r₁ s₁) = 0) →
        (mkEdge6 p₁ q₁ = mkEdge6 r₂ s₂ ∨ (mkEdge6 p₁ q₁ &&& mkEdge6 r₂ s₂) = 0) →
        (mkEdge6 p₂ q₂ = mkEdge6 r₁ s₁ ∨ (mkEdge6 p₂ q₂ &&& mkEdge6 r₁ s₁) = 0) →
        (mkEdge6 p₂ q₂ = mkEdge6 r₂ s₂ ∨ (mkEdge6 p₂ q₂ &&& mkEdge6 r₂ s₂) = 0) →
        g₁ = g₂ := by
      -- Notice: if any 2 of the 4 edges are distinct and pairwise disjoint, they determine g₁ and g₂ uniquely!
      intro g₁ g₂ p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ hp1 hp2 hr1 hr2 hd12' hd34' hg11 hg12 hg21 hg22 h1 h2 h3 h4
      have hfac_eq_of_two : ∀ (eA eB : ℕ) (u₁ v₁ u₂ v₂ : Fin 6),
          u₁ < v₁ → u₂ < v₂ → eA = mkEdge6 u₁ v₁ → eB = mkEdge6 u₂ v₂ → (eA &&& eB) = 0 →
          facHas g₁ eA = true → facHas g₁ eB = true → facHas g₂ eA = true → facHas g₂ eB = true → g₁ = g₂ := by
        intro eA eB u₁ v₁ u₂ v₂ hu hv rfl rfl hd ha1 hb1 ha2 hb2
        obtain ⟨f, _, _, huniq⟩ := k6_pair_unique u₁ v₁ u₂ v₂ hu hv hd
        exact (huniq g₁ ha1 hb1).trans (huniq g₂ ha2 hb2).symm
      have hthird : ∀ (g : Fin 15) (u₁ v₁ u₂ v₂ u₃ v₃ : Fin 6),
          u₁ < v₁ → u₂ < v₂ → u₃ < v₃ →
          (mkEdge6 u₁ v₁ &&& mkEdge6 u₂ v₂) = 0 →
          (mkEdge6 u₁ v₁ &&& mkEdge6 u₃ v₃) = 0 →
          (mkEdge6 u₂ v₂ &&& mkEdge6 u₃ v₃) = 0 →
          facHas g (mkEdge6 u₁ v₁) = true → facHas g (mkEdge6 u₂ v₂) = true →
          facHas g (mkEdge6 u₃ v₃) = true := by
        intro g u₁ v₁ u₂ v₂ u₃ v₃ hu₁ hu₂ hu₃ hd12' hd13' hd23' h1' h2'
        have hne12 : mkEdge6 u₁ v₁ ≠ mkEdge6 u₂ v₂ := by
          intro heq
          have hnz : ∀ a b : Fin 6, a < b → (mkEdge6 a b &&& mkEdge6 a b) ≠ 0 := by decide
          rw [heq] at hd12'; exact hnz u₂ v₂ hu₂ hd12'
        have hdt := k6_disj_two_imp_third g u₃ v₃ hu₃
        simp only [facHas, Bool.or_eq_true, beq_iff_eq] at h1' h2' ⊢
        rcases h1' with (h1' | h1') | h1' <;> rcases h2' with (h2' | h2') | h2'
        · exact (hne12 (h1'.symm.trans h2')).elim
        · exact Or.inr (hdt.1 ⟨h1'.symm ▸ hd13', h2'.symm ▸ hd23'⟩).symm
        · exact Or.inl (Or.inr (hdt.2.1 ⟨h1'.symm ▸ hd13', h2'.symm ▸ hd23'⟩).symm)
        · exact Or.inr (hdt.1 ⟨h2'.symm ▸ hd23', h1'.symm ▸ hd13'⟩).symm
        · exact (hne12 (h1'.symm.trans h2')).elim
        · exact Or.inl (Or.inl (hdt.2.2 ⟨h1'.symm ▸ hd13', h2'.symm ▸ hd23'⟩).symm)
        · exact Or.inl (Or.inr (hdt.2.1 ⟨h2'.symm ▸ hd23', h1'.symm ▸ hd13'⟩).symm)
        · exact Or.inl (Or.inl (hdt.2.2 ⟨h2'.symm ▸ hd23', h1'.symm ▸ hd13'⟩).symm)
        · exact (hne12 (h1'.symm.trans h2')).elim
      have hg1_r1 : facHas g₁ (mkEdge6 r₁ s₁) = true := by
        rcases h1 with h1 | h1
        · rwa [← h1]
        · rcases h3 with h3 | h3
          · rwa [← h3]
          · exact hthird g₁ p₁ q₁ p₂ q₂ r₁ s₁ hp1 hp2 hr1 hd12' h1 h3 hg11 hg12
      have hg1_r2 : facHas g₁ (mkEdge6 r₂ s₂) = true := by
        rcases h2 with h2 | h2
        · rwa [← h2]
        · rcases h4 with h4 | h4
          · rwa [← h4]
          · exact hthird g₁ p₁ q₁ p₂ q₂ r₂ s₂ hp1 hp2 hr2 hd12' h2 h4 hg11 hg12
      exact hfac_eq_of_two _ _ r₁ s₁ r₂ s₂ hr1 hr2 rfl rfl hd34' hg1_r1 hg1_r2 hg21 hg22
    exact huniq_all f₁ f₂ a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hlt1 hlt2 hlt3 hlt4 hd12 hd34 hf1_1 hf1_2 hf2_1 hf2_2 o1 o2 o3 o4
  -- Bound 3 * Tf.card + 2 * Pf.card ≤ 15 and b₀.card + Tf.card + Pf.card ≤ b.card
  have hTP_disj : Disjoint Tf Pf := Finset.disjoint_left.mpr fun f h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have h15 : 3 * Tf.card + 2 * Pf.card ≤ 15 := by
    -- Map each f ∈ Tf ∪ Pf to its set of edges in hitEdges (xOf f), pairwise disjoint subsets of the 15 edges!
    have hhit_disj_f : ((Tf ∪ Pf : Finset (Fin 15)) : Set (Fin 15)).PairwiseDisjoint (fun f => hitEdges (xOf f)) := by
      intro f₁ h₁ f₂ h₂ hne
      have hxne : xOf f₁ ≠ xOf f₂ := fun h => hne (hxOf_inj h₁ h₂ h)
      have hx1b : xOf f₁ ∈ b := by
        by_cases ht : f₁ ∈ Tf
        · dsimp only [xOf]; rw [dif_pos ht]; exact (hTf_ex f₁ ht).choose_spec.1
        · have hp : f₁ ∈ Pf := (Finset.mem_union.mp (Finset.mem_coe.mp h₁)).resolve_left ht
          dsimp only [xOf]; rw [dif_neg ht, dif_pos hp]; exact (hPf_ex f₁ hp).choose_spec.1
      have hx2b : xOf f₂ ∈ b := by
        by_cases ht : f₂ ∈ Tf
        · dsimp only [xOf]; rw [dif_pos ht]; exact (hTf_ex f₂ ht).choose_spec.1
        · have hp : f₂ ∈ Pf := (Finset.mem_union.mp (Finset.mem_coe.mp h₂)).resolve_left ht
          dsimp only [xOf]; rw [dif_neg ht, dif_pos hp]; exact (hPf_ex f₂ hp).choose_spec.1
      refine Finset.disjoint_left.mpr fun e he1 he2 => hxne ?_
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨p₂, hp₂, hp2eq⟩ := Finset.mem_image.mp he2
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      exact share_b_unique L b hb hlin (Finset.mem_filter.mp (hlineM_spec p₁.1 p₁.2 h1.2.1).1).1
        hx1b h1.2.2 hx2b (hp2eq ▸ h2.2.2)
    have hsub15 : (Tf ∪ Pf).biUnion (fun f => hitEdges (xOf f)) ⊆
        ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2)).image (fun p => mkEdge6 p.1 p.2) := by
      intro e he
      obtain ⟨f, _, hef⟩ := Finset.mem_biUnion.mp he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hef
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩, rfl⟩
    have hcard15 : (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2)).image
        (fun p => mkEdge6 p.1 p.2)).card = 15 := by decide
    have hT3 : ∀ f ∈ Tf, 3 ≤ (hitEdges (xOf f)).card := by
      intro f hf
      obtain ⟨hl0, hl1, hl2, _, _, hm0, hm1, hm2, _, _, _⟩ := k6_fac_valid f
      have hs := (hTf_ex f hf).choose_spec
      have hxe : xOf f = (hTf_ex f hf).choose := by dsimp only [xOf]; rw [dif_pos hf]
      have hsub : ({(fac15 f).1, (fac15 f).2.1, (fac15 f).2.2} : Finset ℕ) ⊆ hitEdges (xOf f) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hl0, by rw [hm0, hxe]; exact hs.2.1⟩, hm0⟩
        · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).2.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hl1, by rw [hm1, hxe]; exact hs.2.2.1⟩, hm1⟩
        · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).2.2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hl2, by rw [hm2, hxe]; exact hs.2.2.2⟩, hm2⟩
      have h3 : ({(fac15 f).1, (fac15 f).2.1, (fac15 f).2.2} : Finset ℕ).card = 3 :=
        (show ∀ g : Fin 15, ({(fac15 g).1, (fac15 g).2.1, (fac15 g).2.2} : Finset ℕ).card = 3 by decide) f
      exact h3 ▸ Finset.card_le_card hsub
    have hP2 : ∀ f ∈ Pf, 2 ≤ (hitEdges (xOf f)).card := by
      intro f hf
      obtain ⟨hl0, hl1, hl2, _, _, hm0, hm1, hm2, _, _, _⟩ := k6_fac_valid f
      have ht : f ∉ Tf := Finset.disjoint_right.mp hTP_disj hf
      have hs := (hPf_ex f hf).choose_spec
      have hxe : xOf f = (hPf_ex f hf).choose := by dsimp only [xOf]; rw [dif_neg ht, dif_pos hf]
      have hne01 : (fac15 f).1 ≠ (fac15 f).2.1 :=
        (show ∀ g : Fin 15, (fac15 g).1 ≠ (fac15 g).2.1 by decide) f
      have hne02 : (fac15 f).1 ≠ (fac15 f).2.2 :=
        (show ∀ g : Fin 15, (fac15 g).1 ≠ (fac15 g).2.2 by decide) f
      have hne12 : (fac15 f).2.1 ≠ (fac15 f).2.2 :=
        (show ∀ g : Fin 15, (fac15 g).2.1 ≠ (fac15 g).2.2 by decide) f
      rcases hs.2 with ⟨h1, h2', _⟩ | ⟨h1, h3, _⟩ | ⟨h2', h3, _⟩
      · have hsub : ({(fac15 f).1, (fac15 f).2.1} : Finset ℕ) ⊆ hitEdges (xOf f) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hl0, by rw [hm0, hxe]; exact h1⟩, hm0⟩
          · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).2.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hl1, by rw [hm1, hxe]; exact h2'⟩, hm1⟩
        exact (Finset.card_pair hne01).symm ▸ Finset.card_le_card hsub
      · have hsub : ({(fac15 f).1, (fac15 f).2.2} : Finset ℕ) ⊆ hitEdges (xOf f) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hl0, by rw [hm0, hxe]; exact h1⟩, hm0⟩
          · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).2.2, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hl2, by rw [hm2, hxe]; exact h3⟩, hm2⟩
        exact (Finset.card_pair hne02).symm ▸ Finset.card_le_card hsub
      · have hsub : ({(fac15 f).2.1, (fac15 f).2.2} : Finset ℕ) ⊆ hitEdges (xOf f) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).2.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hl1, by rw [hm1, hxe]; exact h2'⟩, hm1⟩
          · exact Finset.mem_image.mpr ⟨edgePts (fac15 f).2.2, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hl2, by rw [hm2, hxe]; exact h3⟩, hm2⟩
        exact (Finset.card_pair hne12).symm ▸ Finset.card_le_card hsub
    have hle := (Finset.card_le_card hsub15).trans (le_of_eq hcard15)
    rw [Finset.card_biUnion hhit_disj_f, Finset.sum_union hTP_disj] at hle
    have h1 : 3 * Tf.card ≤ ∑ f ∈ Tf, (hitEdges (xOf f)).card := by
      calc 3 * Tf.card = ∑ _f ∈ Tf, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hT3
    have h2 : 2 * Pf.card ≤ ∑ f ∈ Pf, (hitEdges (xOf f)).card := by
      calc 2 * Pf.card = ∑ _f ∈ Pf, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hP2
    omega
  have hb₀_bound : b₀.card + Tf.card + Pf.card ≤ b.card := by
    have himg_sub : (Tf ∪ Pf).image xOf ⊆ b := by
      intro x hx; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      by_cases ht : f ∈ Tf
      · dsimp only [xOf]; rw [dif_pos ht]; exact (hTf_ex f ht).choose_spec.1
      · have hp : f ∈ Pf := (Finset.mem_union.mp hf).resolve_left ht
        dsimp only [xOf]; rw [dif_neg ht, dif_pos hp]; exact (hPf_ex f hp).choose_spec.1
    have himg_disj : Disjoint b₀ ((Tf ∪ Pf).image xOf) := Finset.disjoint_left.mpr fun x hxb₀ hximg => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hximg
      by_cases ht : f ∈ Tf
      · have hs := (hTf_ex f ht).choose_spec
        have hxe : xOf f = (hTf_ex f ht).choose := by dsimp only [xOf]; rw [dif_pos ht]
        exact (Finset.mem_filter.mp hxb₀).2 (lineM (fac15 f).1) (hfac_spec f).1 (hxe ▸ hs.2.1)
      · have hp : f ∈ Pf := (Finset.mem_union.mp hf).resolve_left ht
        have hs := (hPf_ex f hp).choose_spec
        have hxe : xOf f = (hPf_ex f hp).choose := by dsimp only [xOf]; rw [dif_neg ht, dif_pos hp]
        rcases hs.2 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h2', _, _⟩
        · exact (Finset.mem_filter.mp hxb₀).2 (lineM (fac15 f).1) (hfac_spec f).1 (hxe ▸ h1)
        · exact (Finset.mem_filter.mp hxb₀).2 (lineM (fac15 f).1) (hfac_spec f).1 (hxe ▸ h1)
        · exact (Finset.mem_filter.mp hxb₀).2 (lineM (fac15 f).2.1) (hfac_spec f).2.1 (hxe ▸ h2')
    have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun x => ∀ a ∈ LU, x ∉ a) b) himg_sub)
    rw [Finset.card_union_of_disjoint himg_disj, Finset.card_image_of_injOn hxOf_inj,
      Finset.card_union_of_disjoint hTP_disj] at hle
    omega
  -- For each k : Fin 6, define mT k, mP k, cost k = 2*mT k + mP k, and cls k
  let mT : Fin 6 → ℕ := fun k => (Tf.filter (fun f => inFac k f = true)).card
  let mP : Fin 6 → ℕ := fun k => (Pf.filter (fun f => inFac k f = true)).card
  let cost : Fin 6 → ℕ := fun k => 2 * mT k + mP k
  let clsK : Fin 6 → List (Finset (Finset (Fin n))) := fun k => (facList k).flatMap clF
  have hclsK_stats : ∀ k : Fin 6,
      (clsK k).length = 5 + cost k ∧
      (clsK k).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 * mT k + 2 * mP k := by
    intro k
    have hfl : ∀ f : Fin 15, (clF f).length = 1 + (if f ∈ Tf then 2 else 0) + (if f ∈ Pf then 1 else 0) ∧
        (clF f).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) =
        (if f ∈ Tf then 3 else 0) + (if f ∈ Pf then 2 else 0) := by
      intro f
      have hsp := hfac_spec f
      have hst := tripleClasses_stats L b hb hlin (Finset.mem_filter.mp hsp.1).1
        hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hu6
      rcases hst.2.2.2 with h1 | h2 | h3
      · change (clF f).length = 1 at h1
        have hnt : f ∉ Tf := by simp [Tf, h1]
        have hnp : f ∉ Pf := by simp [Pf, h1]
        have hnf0 : (clF f).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 0 := by
          dsimp only [clF, tripleClasses]
          rw [if_pos (hst.1 h1)]
          have hfull : (({lineM (fac15 f).1, lineM (fac15 f).2.1, lineM (fac15 f).2.2} : Finset (Finset (Fin n))).biUnion
              (fun a => a ∩ U)).card = 6 := by
            have hu : (({lineM (fac15 f).1, lineM (fac15 f).2.1, lineM (fac15 f).2.2} : Finset (Finset (Fin n))).biUnion
                (fun a => a ∩ U)) =
                (lineM (fac15 f).1 ∩ U) ∪ ((lineM (fac15 f).2.1 ∩ U) ∪ (lineM (fac15 f).2.2 ∩ U)) := by
              ext z; simp
            rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1⟩),
              Finset.card_union_of_disjoint hsp.2.2.2.2.2.2.2.2, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1]
          have hU6 : U.card = 6 := hu6
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hfull, hU6]; rfl
        simp [h1, hnf0, hnt, hnp]
      · change (clF f).length = 2 at h2
        have hnt : f ∉ Tf := by simp [Tf, h2]
        have hp : f ∈ Pf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hnf2 : (clF f).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 2 := (hst.2.1 h2).1
        simp [h2, hnf2, hnt, hp]
      · change (clF f).length = 3 at h3
        have ht : f ∈ Tf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
        have hnp : f ∉ Pf := by simp [Pf, h3]
        have hnf3 : (clF f).countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 := (hst.2.2.1 h3).1
        simp [h3, hnf3, ht, hnp]
    have hft : (facList k).toFinset.filter (fun f => f ∈ Tf) = Tf.filter (fun f => inFac k f = true) := by
      ext f; simp [inFac, and_comm]
    have hfp : (facList k).toFinset.filter (fun f => f ∈ Pf) = Pf.filter (fun f => inFac k f = true) := by
      ext f; simp [inFac, and_comm]
    constructor
    · rw [List.length_flatMap, ← List.sum_toFinset _ (k6_facList_nodup k),
        Finset.sum_congr rfl fun f _ => (hfl f).1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup (k6_facList_nodup k), k6_facList_len k]
      have s1 : ∑ f ∈ (facList k).toFinset, (if f ∈ Tf then 2 else 0) = 2 * mT k := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm, hft]
      have s2 : ∑ f ∈ (facList k).toFinset, (if f ∈ Pf then 1 else 0) = mP k := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one, hfp]
      rw [s1, s2]; dsimp only [cost]; omega
    · rw [List.countP_flatMap, ← List.sum_toFinset _ (k6_facList_nodup k)]
      simp only [Function.comp_apply]
      rw [Finset.sum_congr rfl fun f _ => (hfl f).2, Finset.sum_add_distrib]
      have s1 : ∑ f ∈ (facList k).toFinset, (if f ∈ Tf then 3 else 0) = 3 * mT k := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm, hft]
      have s2 : ∑ f ∈ (facList k).toFinset, (if f ∈ Pf then 2 else 0) = 2 * mP k := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm, hfp]
      rw [s1, s2]
  have hsum_mT : ∑ k : Fin 6, mT k = 2 * Tf.card := by
    calc ∑ k : Fin 6, mT k = ∑ k : Fin 6, ∑ f ∈ Tf, if inFac k f = true then 1 else 0 :=
          Finset.sum_congr rfl fun k _ => by dsimp only [mT]; rw [Finset.card_filter]
      _ = ∑ f ∈ Tf, ∑ k : Fin 6, if inFac k f = true then 1 else 0 := Finset.sum_comm
      _ = ∑ f ∈ Tf, (Finset.univ.filter (fun k : Fin 6 => inFac k f = true)).card :=
          Finset.sum_congr rfl fun f _ => by rw [Finset.card_filter]
      _ = ∑ _f ∈ Tf, 2 := Finset.sum_congr rfl fun f _ => k6_inFac_two f
      _ = 2 * Tf.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_mP : ∑ k : Fin 6, mP k = 2 * Pf.card := by
    calc ∑ k : Fin 6, mP k = ∑ k : Fin 6, ∑ f ∈ Pf, if inFac k f = true then 1 else 0 :=
          Finset.sum_congr rfl fun k _ => by dsimp only [mP]; rw [Finset.card_filter]
      _ = ∑ f ∈ Pf, ∑ k : Fin 6, if inFac k f = true then 1 else 0 := Finset.sum_comm
      _ = ∑ f ∈ Pf, (Finset.univ.filter (fun k : Fin 6 => inFac k f = true)).card :=
          Finset.sum_congr rfl fun f _ => by rw [Finset.card_filter]
      _ = ∑ _f ∈ Pf, 2 := Finset.sum_congr rfl fun f _ => k6_inFac_two f
      _ = 2 * Pf.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_cost : ∑ k : Fin 6, cost k = 4 * Tf.card + 2 * Pf.card := by
    have : ∑ k : Fin 6, cost k = 2 * (∑ k : Fin 6, mT k) + ∑ k : Fin 6, mP k := by
      dsimp only [cost]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this, hsum_mT, hsum_mP]; omega
  -- Main pigeonhole: find k₀ : Fin 6 with cost k₀ ≤ 2 and (cost k₀ = 2 → b.card = 7 → b₀.card ≤ 3 * mT k₀ + 2 * mP k₀)
  have hex_good_k : ∃ k₀ : Fin 6, cost k₀ ≤ 2 ∧ (cost k₀ = 2 → b.card = 7 → b₀.card ≤ 3 * mT k₀ + 2 * mP k₀) := by
    by_cases h1 : ∃ k : Fin 6, cost k ≤ 1
    · obtain ⟨k, hk⟩ := h1; exact ⟨k, by omega, fun h => by omega⟩
    push Not at h1
    -- Every k has cost k ≥ 2; we need k₀ with cost k₀ = 2 and Tf.card + Pf.card ≥ 4 (so b₀.card ≤ 3 ≤ 3*mT + 2*mP)!
    have hnf_ge3 : ∀ k : Fin 6, cost k = 2 → 3 ≤ 3 * mT k + 2 * mP k := by
      intro k hk; dsimp only [cost] at hk; omega
    by_cases ht1 : Tf.card ≤ 1
    · -- ∑ cost k = 4t + 2p ≤ 16 < 18, so some k has cost k = 2; also 12 ≤ 4t + 2p -> t + p ≥ 5!
      have hex2 : ∃ k : Fin 6, cost k ≤ 2 := by
        by_contra hall; push Not at hall
        have hge18 : 18 ≤ ∑ k : Fin 6, cost k := by
          calc 18 = ∑ _k : Fin 6, 3 := by decide
            _ ≤ ∑ k : Fin 6, cost k := Finset.sum_le_sum fun k _ => hall k
        omega
      obtain ⟨k₀, hk₀⟩ := hex2
      have hge12 : 12 ≤ ∑ k : Fin 6, cost k := by
        calc 12 = ∑ _k : Fin 6, 2 := by decide
          _ ≤ ∑ k : Fin 6, cost k := Finset.sum_le_sum fun k _ => h1 k
      exact ⟨k₀, hk₀, fun heq hb7' => by have := hnf_ge3 k₀ heq; omega⟩
    · -- Tf.card ≥ 2: pick distinct f₁, f₂ ∈ Tf -> unique k* containing both!
      obtain ⟨f₁, hf₁, f₂, hf₂, hf12⟩ := Finset.one_lt_card.mp (by omega : 1 < Tf.card)
      obtain ⟨kstar, hk1, hk2, hkuniq⟩ := k6_two_disj f₁ f₂ (hTf_disj f₁ hf₁ f₂ hf₂ hf12)
      by_cases hall_in : ∀ f ∈ Tf, inFac kstar f = true
      · -- All Tf lie in kstar, so mT kstar = Tf.card!
        have hmT_eq : mT kstar = Tf.card := by
          dsimp only [mT]
          have : Tf.filter (fun f => inFac kstar f = true) = Tf := Finset.filter_true_of_mem hall_in
          rw [this]
        have hsum_rest : ∑ k ∈ (Finset.univ : Finset (Fin 6)).erase kstar, cost k ≤ 2 * Tf.card + 2 * Pf.card := by
          have hcost_star : 2 * Tf.card ≤ cost kstar := by dsimp only [cost]; omega
          have hadd := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 6))) (f := cost) (Finset.mem_univ kstar)
          omega
        have hex2 : ∃ k ∈ (Finset.univ : Finset (Fin 6)).erase kstar, cost k ≤ 2 := by
          by_contra hall; push Not at hall
          have hcard5 : ((Finset.univ : Finset (Fin 6)).erase kstar).card = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
          have hge15 : 15 ≤ ∑ k ∈ (Finset.univ : Finset (Fin 6)).erase kstar, cost k := by
            calc 15 = ∑ _k ∈ (Finset.univ : Finset (Fin 6)).erase kstar, 3 := by rw [Finset.sum_const, smul_eq_mul, hcard5]
              _ ≤ _ := Finset.sum_le_sum fun k hk => hall k hk
          omega
        obtain ⟨k₀, _, hk₀⟩ := hex2
        have hge10 : 10 ≤ ∑ k ∈ (Finset.univ : Finset (Fin 6)).erase kstar, cost k := by
          have hcard5 : ((Finset.univ : Finset (Fin 6)).erase kstar).card = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
          calc 10 = ∑ _k ∈ (Finset.univ : Finset (Fin 6)).erase kstar, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard5]
            _ ≤ _ := Finset.sum_le_sum fun k _ => h1 k
        exact ⟨k₀, hk₀, fun heq hb7' => by have := hnf_ge3 k₀ heq; omega⟩
      · -- Some f₃ ∈ Tf has inFac kstar f₃ = false! Apply k6_three_disj to (f₁, f₂, f₃)!
        push Not at hall_in
        obtain ⟨f₃, hf₃, hf₃_out⟩ := hall_in
        have hf13 : f₁ ≠ f₃ := fun h => by rw [← h] at hf₃_out; exact hf₃_out hk1
        have hf23 : f₂ ≠ f₃ := fun h => by rw [← h] at hf₃_out; exact hf₃_out hk2
        have hd12 := hTf_disj f₁ hf₁ f₂ hf₂ hf12
        have hd13 := hTf_disj f₁ hf₁ f₃ hf₃ hf13
        have hd23 := hTf_disj f₂ hf₂ f₃ hf₃ hf23
        have hno_common : ¬ ∃ k : Fin 6, inFac k f₁ = true ∧ inFac k f₂ = true ∧ inFac k f₃ = true := by
          rintro ⟨k, h1', h2', h3'⟩
          have hkeq := hkuniq k h1' h2'
          rw [hkeq] at h3'; exact hf₃_out h3'
        obtain ⟨hno4, hJ3⟩ := (k6_three_disj f₁ f₂ f₃ hd12 hd13 hd23).resolve_left hno_common
        let J := (Finset.univ : Finset (Fin 6)).filter (fun k => inFac k f₁ = false ∧ inFac k f₂ = false ∧ inFac k f₃ = false)
        -- No 4th element can be in Tf, so Tf ⊆ {f₁, f₂, f₃} -> mT k = 0 for all k ∈ J!
        have hTf_sub : Tf ⊆ {f₁, f₂, f₃} := by
          intro f hf
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hno4 f ⟨hTf_disj f₁ hf₁ f hf (Ne.symm hnot.1),
            hTf_disj f₂ hf₂ f hf (Ne.symm hnot.2.1), hTf_disj f₃ hf₃ f hf (Ne.symm hnot.2.2)⟩
        have hmT_J : ∀ k ∈ J, mT k = 0 := by
          intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_)
          obtain ⟨hfT, hinf⟩ := Finset.mem_filter.mp hf
          have hm := hTf_sub hfT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact Bool.false_ne_true (hk'.1.symm.trans hinf)
          · exact Bool.false_ne_true (hk'.2.1.symm.trans hinf)
          · exact Bool.false_ne_true (hk'.2.2.symm.trans hinf)
        have hTf3 : 3 ≤ Tf.card := by
          have hsub : ({f₁, f₂, f₃} : Finset (Fin 15)) ⊆ Tf := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl <;> assumption
          have h3 : ({f₁, f₂, f₃} : Finset (Fin 15)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hf12, hf13]), Finset.card_pair hf23]
          exact h3 ▸ Finset.card_le_card hsub
        have hsum_J : ∑ k ∈ J, cost k ≤ 2 * Pf.card := by
          calc ∑ k ∈ J, cost k = ∑ k ∈ J, mP k := Finset.sum_congr rfl fun k hk => by dsimp only [cost]; rw [hmT_J k hk]; omega
            _ ≤ ∑ k : Fin 6, mP k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
            _ = 2 * Pf.card := hsum_mP
        have hex2 : ∃ k ∈ J, cost k ≤ 2 := by
          by_contra hall; push Not at hall
          have hge9 : 9 ≤ ∑ k ∈ J, cost k := by
            calc 9 = ∑ _k ∈ J, 3 := by rw [Finset.sum_const, smul_eq_mul, hJ3]
              _ ≤ _ := Finset.sum_le_sum fun k hk => hall k hk
          omega
        obtain ⟨k₀, _, hk₀⟩ := hex2
        have hge6 : 6 ≤ ∑ k ∈ J, cost k := by
          calc 6 = ∑ _k ∈ J, 2 := by rw [Finset.sum_const, smul_eq_mul, hJ3]
            _ ≤ _ := Finset.sum_le_sum fun k _ => h1 k
        exact ⟨k₀, hk₀, fun heq hb7' => by have := hnf_ge3 k₀ heq; omega⟩
  obtain ⟨k₀, hk₀_cost, hk₀_nf⟩ := hex_good_k
  have hst0 := hclsK_stats k₀
  refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) (clsK k₀) (by omega) ?_ ?_ ?_
  · intro a haLU
    have h2 := hall2 a haLU
    obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp h2
    have hxU : x ∈ U := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
    have hxa : x ∈ a := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
    have hya : y ∈ a := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
    let ix : Fin 6 := e₀.symm ⟨x, hxU⟩
    let iy : Fin 6 := e₀.symm ⟨y, hyU⟩
    have hptx : pt ix = x := by simp [pt, ix]
    have hpty : pt iy = y := by simp [pt, iy]
    have hne_i : ix ≠ iy := fun h => hxy (hptx ▸ hpty ▸ congrArg pt h)
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · obtain ⟨f, hf, hhas⟩ := k6_cover k₀ ix iy hlt
      have haeq : a = lineM (mkEdge6 ix iy) := hlineM_uniq ix iy hlt a haLU (hptx ▸ hxa) (hpty ▸ hya)
      simp only [facHas, Bool.or_eq_true, beq_iff_eq] at hhas
      obtain ⟨C, hC, hm⟩ := tripleClasses_cover (lineM (fac15 f).1) (lineM (fac15 f).2.1) (lineM (fac15 f).2.2) a (by
        rcases hhas with (h | h) | h
        · exact Or.inl (haeq.trans (congrArg lineM h.symm))
        · exact Or.inr (Or.inl (haeq.trans (congrArg lineM h.symm)))
        · exact Or.inr (Or.inr (haeq.trans (congrArg lineM h.symm))))
      exact ⟨C, List.mem_flatMap.mpr ⟨f, hf, hC⟩, hm⟩
    · obtain ⟨f, hf, hhas⟩ := k6_cover k₀ iy ix hgt
      have haeq : a = lineM (mkEdge6 iy ix) := hlineM_uniq iy ix hgt a haLU (hpty ▸ hya) (hptx ▸ hxa)
      simp only [facHas, Bool.or_eq_true, beq_iff_eq] at hhas
      obtain ⟨C, hC, hm⟩ := tripleClasses_cover (lineM (fac15 f).1) (lineM (fac15 f).2.1) (lineM (fac15 f).2.2) a (by
        rcases hhas with (h | h) | h
        · exact Or.inl (haeq.trans (congrArg lineM h.symm))
        · exact Or.inr (Or.inl (haeq.trans (congrArg lineM h.symm)))
        · exact Or.inr (Or.inr (haeq.trans (congrArg lineM h.symm))))
      exact ⟨C, List.mem_flatMap.mpr ⟨f, hf, hC⟩, hm⟩
  · intro C hC
    obtain ⟨f, _, hCf⟩ := List.mem_flatMap.mp hC
    exact tripleClasses_indep _ _ _ C hCf
  · intro hlen_eq
    have hcost2 : cost k₀ = 2 := by omega
    have hb7' : b.card = 7 := by omega
    rw [hst0.2]
    exact hk₀_nf hcost2 hb7'

/-- Case `(n₄, n₃) ∈ {(1, 1), (1, 0)}` for `u = 6` and `7 ≤ |b|`. -/
theorem u6_quad_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb7 : 7 ≤ b.card)
    (hle4 : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ (Finset.univ \ b)).card ≤ 4)
    (hQ4_1 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => (a ∩ (Finset.univ \ b)).card = 4)).card = 1) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let b₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  let Q4 := LU.filter (fun a => (a ∩ U).card = 4)
  let T3 := LU.filter (fun a => (a ∩ U).card = 3)
  change ∀ a ∈ LU, (a ∩ U).card ≤ 4 at hle4
  change Q4.card = 1 at hQ4_1
  obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (Fin 6) = Fintype.card ↥U by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hu6.symm)
  let projOf : (Fin 6 ≃ Fin 6) → Finset (Fin n) → Finset (Fin 6) :=
    fun σ a => Finset.univ.filter (fun i : Fin 6 => (e₀ (σ.symm i)).1 ∈ a)
  have hproj_card : ∀ (σ : Fin 6 ≃ Fin 6) (a : Finset (Fin n)), (projOf σ a).card = (a ∩ U).card := by
    intro σ a
    apply Finset.card_bij (fun i _ => (e₀ (σ.symm i)).1)
    · intro i hi; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (e₀ (σ.symm i)).2⟩
    · intro i₁ _ i₂ _ h; exact σ.symm.injective (e₀.injective (Subtype.ext h))
    · intro z hz
      obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
      refine ⟨σ (e₀.symm ⟨z, hzU⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hza
      · simp
  obtain ⟨Q, hQ_eq⟩ := Finset.card_eq_one.mp hQ4_1
  have hQmem : Q ∈ Q4 := hQ_eq ▸ Finset.mem_singleton_self Q
  have hQLU : Q ∈ LU := (Finset.mem_filter.mp hQmem).1
  have hQcard : (Q ∩ U).card = 4 := (Finset.mem_filter.mp hQmem).2
  -- Every T ∈ T3 must contain both points of U \ Q -> T3.card ≤ 1!
  have hT3_le1 : T3.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun t₁ h₁ t₂ h₂ => ?_
    by_contra hne
    have hqt : ∀ t ∈ T3, U \ (Q ∩ U) ⊆ t ∩ U := by
      intro t ht
      have htLU := (Finset.mem_filter.mp ht).1
      have htc := (Finset.mem_filter.mp ht).2
      have htneQ : t ≠ Q := fun h => by rw [h, hQcard] at htc; omega
      have hinter_le1 : ((t ∩ U) ∩ (Q ∩ U)).card ≤ 1 := by
        have hsub : (t ∩ U) ∩ (Q ∩ U) ⊆ t ∩ Q := fun z hz =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
        exact (Finset.card_le_card hsub).trans (hlin t (Finset.mem_erase.mp (Finset.mem_filter.mp htLU).1).2
          Q (Finset.mem_erase.mp (Finset.mem_filter.mp hQLU).1).2 htneQ)
      have hdiff_sub : (t ∩ U) \ (Q ∩ U) ⊆ U \ (Q ∩ U) := Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _)
      have hU6 : U.card = 6 := hu6
      have hcard_diff : (U \ (Q ∩ U)).card = 2 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      have hcard_tdiff : 2 ≤ ((t ∩ U) \ (Q ∩ U)).card := by
        have := Finset.card_sdiff_add_card_inter (t ∩ U) (Q ∩ U); omega
      have heq := Finset.eq_of_subset_of_card_le hdiff_sub (by omega)
      exact heq ▸ Finset.sdiff_subset
    have hsub : U \ (Q ∩ U) ⊆ t₁ ∩ t₂ := fun z hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hqt t₁ h₁ hz)).1, (Finset.mem_inter.mp (hqt t₂ h₂ hz)).1⟩
    have h2le : 2 ≤ (t₁ ∩ t₂).card := by
      have hU6 : U.card = 6 := hu6
      have hcard_diff : (U \ (Q ∩ U)).card = 2 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      exact hcard_diff ▸ Finset.card_le_card hsub
    have := hlin t₁ (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      t₂ (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2 hne
    omega
  by_cases hT3_1 : T3.card = 1
  · -- Case (n₄, n₃) = (1, 1): triple + quad (|LU| = 8) -> C₆ gives 6-coloring!
    obtain ⟨T, hT_eq⟩ := Finset.card_eq_one.mp hT3_1
    have hTmem : T ∈ T3 := hT_eq ▸ Finset.mem_singleton_self T
    have hTLU : T ∈ LU := (Finset.mem_filter.mp hTmem).1
    have hTcard : (T ∩ U).card = 3 := (Finset.mem_filter.mp hTmem).2
    have hTQ_ne : T ≠ Q := fun h => by rw [h, hQcard] at hTcard; omega
    let AQ := projOf (Equiv.refl _) Q
    let AT := projOf (Equiv.refl _) T
    have hAQ4 : AQ.card = 4 := (hproj_card _ Q).trans hQcard
    have hAT3 : AT.card = 3 := (hproj_card _ T).trans hTcard
    have hAQ_AT_le1 : (AQ ∩ AT).card ≤ 1 := by
      have hle : (AQ ∩ AT).card ≤ (Q ∩ T).card := by
        have : (AQ ∩ AT).card = ((Q ∩ U) ∩ (T ∩ U)).card := by
          apply Finset.card_bij (fun i _ => (e₀ i).1)
          · intro i hi
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (e₀ i).2⟩,
              Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, (e₀ i).2⟩⟩
          · intro _ _ _ _ h; exact e₀.injective (Subtype.ext h)
          · intro z hz
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
            refine ⟨e₀.symm ⟨z, (Finset.mem_inter.mp h1).2⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp h1).1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp h2).1⟩
        rw [this]
        exact Finset.card_le_card fun z hz => Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
      exact hle.trans (hlin Q (Finset.mem_erase.mp (Finset.mem_filter.mp hQLU).1).2
        T (Finset.mem_erase.mp (Finset.mem_filter.mp hTLU).1).2 hTQ_ne.symm)
    have hAQ_AT_1 : (AQ ∩ AT).card = 1 := by
      have hu := Finset.card_union_add_card_inter AQ AT
      have hle : (AQ ∪ AT).card ≤ 6 := (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
      omega
    have hd1 : (AQ \ AT).card = 3 := by have := Finset.card_sdiff_add_card_inter AQ AT; omega
    have hd2 : (AT \ AQ).card = 2 := by have := Finset.card_sdiff_add_card_inter AT AQ; rw [Finset.inter_comm] at this; omega
    obtain ⟨σ, hσQ, hσT⟩ := exists_equiv_pair_eq AQ AT ({0, 1, 2, 3} : Finset (Fin 6)) ({0, 4, 5} : Finset (Fin 6))
      (by rw [hAQ_AT_1]; decide) (by rw [hd1]; decide) (by rw [hd2]; decide)
    let pt : Fin 6 → Fin n := fun i => (e₀ (σ.symm i)).1
    have hptU : ∀ i, pt i ∈ U := fun i => (e₀ (σ.symm i)).2
    have hpt_inj : Function.Injective pt := fun i j h => σ.symm.injective (e₀.injective (Subtype.ext h))
    have hptQ : ∀ i : Fin 6, pt i ∈ Q ↔ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
      intro i; rw [← hσQ, Finset.mem_map]
      exact ⟨fun h => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
        fun ⟨j, hj, hji⟩ => by have : σ.symm i = j := by rw [← hji]; simp
                               dsimp only [pt]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
    have hptT : ∀ i : Fin 6, pt i ∈ T ↔ i ∈ ({0, 4, 5} : Finset (Fin 6)) := by
      intro i; rw [← hσT, Finset.mem_map]
      exact ⟨fun h => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
        fun ⟨j, hj, hji⟩ => by have : σ.symm i = j := by rw [← hji]; simp
                               dsimp only [pt]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
    let lineOf : ∀ (i j : Fin 6), i ≠ j → Finset (Fin n) := fun i j hij =>
      (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose
    have hline_sp : ∀ (i j : Fin 6) (hij : i ≠ j), lineOf i j hij ∈ LU ∧ pt i ∈ lineOf i j hij ∧ pt j ∈ lineOf i j hij :=
      fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.1
    have hline_uq : ∀ (i j : Fin 6) (hij : i ≠ j) (a : Finset (Fin n)), a ∈ LU → pt i ∈ a → pt j ∈ a → a = lineOf i j hij :=
      fun i j hij a ha hi hj => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.2 a ⟨ha, hi, hj⟩
    have hcard2_other : ∀ a ∈ LU, a ≠ Q → a ≠ T → (a ∩ U).card = 2 := by
      intro a ha hQ hT
      have h2 := (Finset.mem_filter.mp ha).2; have h4 := hle4 a ha
      have hne4 : (a ∩ U).card ≠ 4 := fun h => hQ (Finset.mem_singleton.mp (hQ_eq ▸ Finset.mem_filter.mpr ⟨ha, h⟩))
      have hne3 : (a ∩ U).card ≠ 3 := fun h => hT (Finset.mem_singleton.mp (hT_eq ▸ Finset.mem_filter.mpr ⟨ha, h⟩))
      omega
    let p3 : Fin 3 → Fin 6 := fun i => ⟨1 + i.val, by omega⟩
    let p2 : Fin 2 → Fin 6 := fun j => ⟨4 + j.val, by omega⟩
    have hp_ne : ∀ (i : Fin 3) (j : Fin 2), p3 i ≠ p2 j := fun i j h => by
      have := congrArg Fin.val h; dsimp only [p3, p2] at this; omega
    let f : Fin 3 → Fin 2 → Finset (Fin n) := fun i j => lineOf (p3 i) (p2 j) (hp_ne i j)
    have hf_interU : ∀ i j, f i j ∩ U = {pt (p3 i), pt (p2 j)} := by
      intro i j
      have hs := hline_sp (p3 i) (p2 j) (hp_ne i j)
      have hneQ : f i j ≠ Q := fun h => by
        dsimp only [f] at h
        have := (hptQ (p2 j)).mp (h ▸ hs.2.2); fin_cases j <;> simp [p2] at this
      have hneT : f i j ≠ T := fun h => by
        dsimp only [f] at h
        have := (hptT (p3 i)).mp (h ▸ hs.2.1); fin_cases i <;> simp [p3] at this
      have hsub : ({pt (p3 i), pt (p2 j)} : Finset (Fin n)) ⊆ f i j ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (fun h => hp_ne i j (hpt_inj h)), hcard2_other _ hs.1 hneQ hneT])).symm
    obtain ⟨cls6, hcls6_len, hcls6_cov, hcls6_ind⟩ := c6_matching L b hb hlin f
      (fun i j => (Finset.mem_filter.mp (hline_sp (p3 i) (p2 j) (hp_ne i j)).1).1)
      (fun i₁ i₂ _ => ⟨pt (p2 1), by rw [hf_interU, hf_interU]; simp⟩)
      (fun i₁ i₂ hne => by
        rw [hf_interU, hf_interU, Finset.disjoint_left]
        intro z h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact hne (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only [p3] at this; omega))
        · exact hp_ne i₁ 1 (hpt_inj h)
        · exact hp_ne i₂ 0 (hpt_inj h.symm)
        · have := congrArg Fin.val (hpt_inj h); dsimp only [p2] at this; omega)
      (fun i₁ i₂ hne heq => by
        have h1 : pt (p3 i₁) ∈ f i₁ 1 ∩ U := Finset.mem_inter.mpr ⟨(hline_sp (p3 i₁) (p2 1) (hp_ne i₁ 1)).2.1, hptU _⟩
        rw [heq, hf_interU] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact hne (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only [p3] at this; omega))
        · exact hp_ne i₁ 1 (hpt_inj h))
    let cls := cls6 ++ [{Q}, {T}]
    refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
      (by simp [cls]; omega) ?_ ?_ (by intro h; simp [cls] at h; omega)
    · intro a haLU
      by_cases haQ : a = Q
      · exact ⟨{Q}, by simp [cls], by simp [haQ]⟩
      · by_cases haT : a = T
        · exact ⟨{T}, by simp [cls], by simp [haT]⟩
        · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (hcard2_other a haLU haQ haT)
          have hxU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
          have hyU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
          have hxa := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
          have hya := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
          let ix : Fin 6 := σ (e₀.symm ⟨x, hxU⟩); let iy : Fin 6 := σ (e₀.symm ⟨y, hyU⟩)
          have hpx : pt ix = x := by simp [pt, ix]
          have hpy : pt iy = y := by simp [pt, iy]
          have hixy : ix ≠ iy := fun h => hxy (hpx ▸ hpy ▸ congrArg pt h)
          have hnot_both_Q : ¬ (ix ∈ ({0, 1, 2, 3} : Finset (Fin 6)) ∧ iy ∈ ({0, 1, 2, 3} : Finset (Fin 6))) := by
            rintro ⟨h1, h2⟩
            have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ Q := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptQ ix).mpr h1⟩
              · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptQ iy).mpr h2⟩
            have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
              Q (Finset.mem_erase.mp (Finset.mem_filter.mp hQLU).1).2 haQ
            have h2le : 2 ≤ (a ∩ Q).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            omega
          have hnot_both_T : ¬ (ix ∈ ({0, 4, 5} : Finset (Fin 6)) ∧ iy ∈ ({0, 4, 5} : Finset (Fin 6))) := by
            rintro ⟨h1, h2⟩
            have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ T := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptT ix).mpr h1⟩
              · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptT iy).mpr h2⟩
            have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
              T (Finset.mem_erase.mp (Finset.mem_filter.mp hTLU).1).2 haT
            have h2le : 2 ≤ (a ∩ T).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            omega
          have hcross : (1 ≤ ix.val ∧ ix.val ≤ 3 ∧ 4 ≤ iy.val) ∨ (1 ≤ iy.val ∧ iy.val ≤ 3 ∧ 4 ≤ ix.val) :=
            (show ∀ a c : Fin 6, a ≠ c →
              ¬ (a ∈ ({0, 1, 2, 3} : Finset (Fin 6)) ∧ c ∈ ({0, 1, 2, 3} : Finset (Fin 6))) →
              ¬ (a ∈ ({0, 4, 5} : Finset (Fin 6)) ∧ c ∈ ({0, 4, 5} : Finset (Fin 6))) →
              (1 ≤ a.val ∧ a.val ≤ 3 ∧ 4 ≤ c.val) ∨ (1 ≤ c.val ∧ c.val ≤ 3 ∧ 4 ≤ a.val) by decide)
              ix iy hixy hnot_both_Q hnot_both_T
          have hix6 := ix.isLt; have hiy6 := iy.isLt
          rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · have haeq : a = f ⟨ix.val - 1, by omega⟩ ⟨iy.val - 4, by omega⟩ :=
              hline_uq (p3 ⟨ix.val - 1, by omega⟩) (p2 ⟨iy.val - 4, by omega⟩) (hp_ne _ _) a haLU
                (by have : p3 ⟨ix.val - 1, by omega⟩ = ix := Fin.ext (by dsimp only [p3]; omega); rw [this, hpx]; exact hxa)
                (by have : p2 ⟨iy.val - 4, by omega⟩ = iy := Fin.ext (by dsimp only [p2]; omega); rw [this, hpy]; exact hya)
            obtain ⟨C, hC, hm⟩ := hcls6_cov ⟨ix.val - 1, by omega⟩ ⟨iy.val - 4, by omega⟩
            exact ⟨C, List.mem_append_left _ hC, haeq ▸ hm⟩
          · have haeq : a = f ⟨iy.val - 1, by omega⟩ ⟨ix.val - 4, by omega⟩ :=
              hline_uq (p3 ⟨iy.val - 1, by omega⟩) (p2 ⟨ix.val - 4, by omega⟩) (hp_ne _ _) a haLU
                (by have : p3 ⟨iy.val - 1, by omega⟩ = iy := Fin.ext (by dsimp only [p3]; omega); rw [this, hpy]; exact hya)
                (by have : p2 ⟨ix.val - 4, by omega⟩ = ix := Fin.ext (by dsimp only [p2]; omega); rw [this, hpx]; exact hxa)
            obtain ⟨C, hC, hm⟩ := hcls6_cov ⟨iy.val - 1, by omega⟩ ⟨ix.val - 4, by omega⟩
            exact ⟨C, List.mem_append_left _ hC, haeq ▸ hm⟩
    · intro C hC
      simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with hC | rfl | rfl
      · exact hcls6_ind C hC
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
  · -- Case (n₄, n₃) = (1, 0): 1 quad Q + {4,5} + K_{4,2} -> Q₃ gives 7-coloring, ALL non-full!
    have hT3_0 : T3.card = 0 := by omega
    obtain ⟨σ, hσQ⟩ := exists_equiv_image_eq (projOf (Equiv.refl _) Q) ({0, 1, 2, 3} : Finset (Fin 6))
      (by rw [hproj_card, hQcard]; decide)
    let pt : Fin 6 → Fin n := fun i => (e₀ (σ.symm i)).1
    have hptU : ∀ i, pt i ∈ U := fun i => (e₀ (σ.symm i)).2
    have hpt_inj : Function.Injective pt := fun i j h => σ.symm.injective (e₀.injective (Subtype.ext h))
    have hptQ : ∀ i : Fin 6, pt i ∈ Q ↔ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
      intro i; rw [← hσQ, Finset.mem_map]
      exact ⟨fun h => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
        fun ⟨j, hj, hji⟩ => by have : σ.symm i = j := by rw [← hji]; simp
                               dsimp only [pt]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
    let lineOf : ∀ (i j : Fin 6), i ≠ j → Finset (Fin n) := fun i j hij =>
      (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose
    have hline_sp : ∀ (i j : Fin 6) (hij : i ≠ j), lineOf i j hij ∈ LU ∧ pt i ∈ lineOf i j hij ∧ pt j ∈ lineOf i j hij :=
      fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.1
    have hline_uq : ∀ (i j : Fin 6) (hij : i ≠ j) (a : Finset (Fin n)), a ∈ LU → pt i ∈ a → pt j ∈ a → a = lineOf i j hij :=
      fun i j hij a ha hi hj => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.2 a ⟨ha, hi, hj⟩
    have hcard2_other : ∀ a ∈ LU, a ≠ Q → (a ∩ U).card = 2 := by
      intro a ha hQ
      have h2 := (Finset.mem_filter.mp ha).2; have h4 := hle4 a ha
      have hne4 : (a ∩ U).card ≠ 4 := fun h => hQ (Finset.mem_singleton.mp (hQ_eq ▸ Finset.mem_filter.mpr ⟨ha, h⟩))
      have hne3 : (a ∩ U).card ≠ 3 := fun h => by
        have hm : a ∈ T3 := Finset.mem_filter.mpr ⟨ha, h⟩
        rw [Finset.card_eq_zero.mp hT3_0] at hm; exact Finset.notMem_empty _ hm
      omega
    let p4 : Fin 4 → Fin 6 := fun i => ⟨i.val, by omega⟩
    let p2 : Fin 2 → Fin 6 := fun j => ⟨4 + j.val, by omega⟩
    have hp_ne : ∀ (i : Fin 4) (j : Fin 2), p4 i ≠ p2 j := fun i j h => by
      have := congrArg Fin.val h; dsimp only [p4, p2] at this; omega
    let f : Fin 4 → Fin 2 → Finset (Fin n) := fun i j => lineOf (p4 i) (p2 j) (hp_ne i j)
    have hf_neQ : ∀ i j, f i j ≠ Q := fun i j h => by
      dsimp only [f] at h
      have := (hptQ (p2 j)).mp (h ▸ (hline_sp (p4 i) (p2 j) (hp_ne i j)).2.2); fin_cases j <;> simp [p2] at this
    have hf_interU : ∀ i j, f i j ∩ U = {pt (p4 i), pt (p2 j)} := by
      intro i j
      have hs := hline_sp (p4 i) (p2 j) (hp_ne i j)
      have hsub : ({pt (p4 i), pt (p2 j)} : Finset (Fin n)) ⊆ f i j ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (fun h => hp_ne i j (hpt_inj h)), hcard2_other _ hs.1 (hf_neQ i j)])).symm
    obtain ⟨clsQ3, hQ3_len, hQ3_cov, hQ3_ind, hQ3_sz⟩ := q3_matching L b hb hlin f
      (fun i j => (Finset.mem_filter.mp (hline_sp (p4 i) (p2 j) (hp_ne i j)).1).1)
      (fun i j => hcard2_other _ (hline_sp (p4 i) (p2 j) (hp_ne i j)).1 (hf_neQ i j))
      (fun i₁ i₂ _ => ⟨pt (p2 1), by rw [hf_interU, hf_interU]; simp⟩)
      (fun i₁ i₂ hne => by
        rw [hf_interU, hf_interU, Finset.disjoint_left]
        intro z h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact hne (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only [p4] at this; omega))
        · exact hp_ne i₁ 1 (hpt_inj h)
        · exact hp_ne i₂ 0 (hpt_inj h.symm)
        · have := congrArg Fin.val (hpt_inj h); dsimp only [p2] at this; omega)
      (fun i₁ i₂ hne heq => by
        have h1 : pt (p4 i₁) ∈ f i₁ 1 ∩ U := Finset.mem_inter.mpr ⟨(hline_sp (p4 i₁) (p2 1) (hp_ne i₁ 1)).2.1, hptU _⟩
        rw [heq, hf_interU] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact hne (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only [p4] at this; omega))
        · exact hp_ne i₁ 1 (hpt_inj h))
    let l45 := lineOf 4 5 (by decide)
    have hl45_neQ : l45 ≠ Q := fun h => by
      dsimp only [l45] at h
      have hm := (hptQ 4).mp (h ▸ (hline_sp 4 5 (by decide)).2.1); simp at hm
    let cls := clsQ3 ++ [{Q}, {l45}]
    refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
      (by simp [cls]; omega) ?_ ?_ ?_
    · intro a haLU
      by_cases haQ : a = Q
      · exact ⟨{Q}, by simp [cls], by simp [haQ]⟩
      · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (hcard2_other a haLU haQ)
        have hxU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
        have hyU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
        have hxa := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
        have hya := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
        obtain ⟨ix, hpx⟩ : ∃ ix : Fin 6, pt ix = x := ⟨σ (e₀.symm ⟨x, hxU⟩), by simp [pt]⟩
        obtain ⟨iy, hpy⟩ : ∃ iy : Fin 6, pt iy = y := ⟨σ (e₀.symm ⟨y, hyU⟩), by simp [pt]⟩
        have hixy : ix ≠ iy := fun h => hxy (hpx ▸ hpy ▸ congrArg pt h)
        by_cases hx4 : ix.val < 4 <;> by_cases hy4 : iy.val < 4
        · exfalso
          have h1 : ix ∈ ({0, 1, 2, 3} : Finset (Fin 6)) :=
            (show ∀ k : Fin 6, k.val < 4 → k ∈ ({0, 1, 2, 3} : Finset (Fin 6)) by decide) ix hx4
          have h2 : iy ∈ ({0, 1, 2, 3} : Finset (Fin 6)) :=
            (show ∀ k : Fin 6, k.val < 4 → k ∈ ({0, 1, 2, 3} : Finset (Fin 6)) by decide) iy hy4
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ Q := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptQ ix).mpr h1⟩
            · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptQ iy).mpr h2⟩
          have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
            Q (Finset.mem_erase.mp (Finset.mem_filter.mp hQLU).1).2 haQ
          have h2le : 2 ≤ (a ∩ Q).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
          omega
        · have hiy6 := iy.isLt
          have haeq : a = f ⟨ix.val, hx4⟩ ⟨iy.val - 4, by omega⟩ :=
            hline_uq (p4 ⟨ix.val, hx4⟩) (p2 ⟨iy.val - 4, by omega⟩) (hp_ne _ _) a haLU
              (by have : p4 ⟨ix.val, hx4⟩ = ix := Fin.ext rfl; rw [this, hpx]; exact hxa)
              (by have : p2 ⟨iy.val - 4, by omega⟩ = iy := Fin.ext (by dsimp only [p2]; omega); rw [this, hpy]; exact hya)
          obtain ⟨C, hC, hm⟩ := hQ3_cov ⟨ix.val, hx4⟩ ⟨iy.val - 4, by omega⟩
          exact ⟨C, List.mem_append_left _ hC, haeq ▸ hm⟩
        · have hix6 := ix.isLt
          have haeq : a = f ⟨iy.val, hy4⟩ ⟨ix.val - 4, by omega⟩ :=
            hline_uq (p4 ⟨iy.val, hy4⟩) (p2 ⟨ix.val - 4, by omega⟩) (hp_ne _ _) a haLU
              (by have : p4 ⟨iy.val, hy4⟩ = iy := Fin.ext rfl; rw [this, hpy]; exact hya)
              (by have : p2 ⟨ix.val - 4, by omega⟩ = ix := Fin.ext (by dsimp only [p2]; omega); rw [this, hpx]; exact hxa)
          obtain ⟨C, hC, hm⟩ := hQ3_cov ⟨iy.val, hy4⟩ ⟨ix.val - 4, by omega⟩
          exact ⟨C, List.mem_append_left _ hC, haeq ▸ hm⟩
        · have hpair : (ix = 4 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 4) :=
            (show ∀ p q : Fin 6, ¬ p.val < 4 → ¬ q.val < 4 → p ≠ q → (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 4) by decide)
              ix iy hx4 hy4 hixy
          have haeq : a = l45 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hline_uq 4 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)
            · exact hline_uq 4 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)
          exact ⟨{l45}, by simp [cls], by simp [haeq]⟩
    · intro C hC
      simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with hC | rfl | rfl
      · exact hQ3_ind C hC
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
    · intro hlen_eq
      have hall_nf : cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = cls.length := by
        have hU6 : U.card = 6 := hu6
        refine List.countP_eq_length.mpr fun C hC => ?_
        simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with hC | rfl | rfl
        · have hle4 : (C.biUnion (fun a => a ∩ U)).card ≤ 4 := hQ3_sz C hC
          simp only [decide_eq_true_eq]; omega
        · simp [hQcard, hU6]
        · simp [hcard2_other l45 (hline_sp 4 5 (by decide)).1 hl45_neQ, hU6]
      rw [hall_nf, hlen_eq]
      exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Case `(n₄, n₃) = (0, 1)` for `u = 6` and `7 ≤ |b|`: 1 triple + triangle + `K_{3,3}`. -/
theorem u6_one_triple_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb7 : 7 ≤ b.card)
    (hle3 : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ (Finset.univ \ b)).card ≤ 3)
    (hT1 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => (a ∩ (Finset.univ \ b)).card = 3)).card = 1) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let b₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  let Q4 := LU.filter (fun a => (a ∩ U).card = 4)
  let T3 := LU.filter (fun a => (a ∩ U).card = 3)
  change ∀ a ∈ LU, (a ∩ U).card ≤ 3 at hle3
  change T3.card = 1 at hT1
  obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (Fin 6) = Fintype.card ↥U by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hu6.symm)
  let projOf : (Fin 6 ≃ Fin 6) → Finset (Fin n) → Finset (Fin 6) :=
    fun σ a => Finset.univ.filter (fun i : Fin 6 => (e₀ (σ.symm i)).1 ∈ a)
  have hproj_card : ∀ (σ : Fin 6 ≃ Fin 6) (a : Finset (Fin n)), (projOf σ a).card = (a ∩ U).card := by
    intro σ a
    apply Finset.card_bij (fun i _ => (e₀ (σ.symm i)).1)
    · intro i hi; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (e₀ (σ.symm i)).2⟩
    · intro i₁ _ i₂ _ h; exact σ.symm.injective (e₀.injective (Subtype.ext h))
    · intro z hz
      obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
      refine ⟨σ (e₀.symm ⟨z, hzU⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hza
      · simp
  obtain ⟨T, hT_eq⟩ := Finset.card_eq_one.mp hT1
  have hTmem : T ∈ T3 := hT_eq ▸ Finset.mem_singleton_self T
  have hTLU : T ∈ LU := (Finset.mem_filter.mp hTmem).1
  have hTcard : (T ∩ U).card = 3 := (Finset.mem_filter.mp hTmem).2
  obtain ⟨σ, hσT⟩ := exists_equiv_image_eq (projOf (Equiv.refl _) T) ({0, 1, 2} : Finset (Fin 6))
    (by rw [hproj_card, hTcard]; decide)
  let pt : Fin 6 → Fin n := fun i => (e₀ (σ.symm i)).1
  have hptU : ∀ i, pt i ∈ U := fun i => (e₀ (σ.symm i)).2
  have hpt_inj : Function.Injective pt := fun i j h => σ.symm.injective (e₀.injective (Subtype.ext h))
  have hptT : ∀ i : Fin 6, pt i ∈ T ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
    intro i; rw [← hσT, Finset.mem_map]
    exact ⟨fun h => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
      fun ⟨j, hj, hji⟩ => by have : σ.symm i = j := by rw [← hji]; simp
                             dsimp only [pt]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
  have hT_U : T ∩ U = {pt 0, pt 1, pt 2} := by
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzT, hzU⟩
      obtain ⟨i, hpi⟩ : ∃ i : Fin 6, pt i = z := ⟨σ (e₀.symm ⟨z, hzU⟩), by simp [pt]⟩
      have hiT := (hptT i).mp (hpi.symm ▸ hzT)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiT
      rcases hiT with rfl | rfl | rfl <;> simp [hpi]
    · rintro (rfl | rfl | rfl) <;> exact ⟨(hptT _).mpr (by decide), hptU _⟩
  let lineOf : ∀ (i j : Fin 6), i ≠ j → Finset (Fin n) := fun i j hij =>
    (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose
  have hline_sp : ∀ (i j : Fin 6) (hij : i ≠ j), lineOf i j hij ∈ LU ∧ pt i ∈ lineOf i j hij ∧ pt j ∈ lineOf i j hij :=
    fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.1
  have hline_uq : ∀ (i j : Fin 6) (hij : i ≠ j) (a : Finset (Fin n)), a ∈ LU → pt i ∈ a → pt j ∈ a → a = lineOf i j hij :=
    fun i j hij a ha hi hj => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.2 a ⟨ha, hi, hj⟩
  have hcard2_neT : ∀ a ∈ LU, a ≠ T → (a ∩ U).card = 2 := by
    intro a ha hne
    have h2 := (Finset.mem_filter.mp ha).2; have h3 := hle3 a ha
    have hne3 : (a ∩ U).card ≠ 3 := fun h => hne (Finset.mem_singleton.mp (hT_eq ▸ Finset.mem_filter.mpr ⟨ha, h⟩))
    omega
  let f : Fin 3 → Fin 3 → Finset (Fin n) := fun i j =>
    lineOf ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
  let tri : Fin 3 → Finset (Fin n) := fun c =>
    lineOf ⟨3 + (c + 1 : Fin 3).val, by omega⟩ ⟨3 + (c + 2 : Fin 3).val, by omega⟩
      (fun h => by have h1 := congrArg Fin.val h; dsimp only at h1
                   have h2 : (c + 1 : Fin 3) ≠ c + 2 := by fin_cases c <;> decide
                   exact h2 (Fin.ext (by omega)))
  have hf_U : ∀ i j : Fin 3, f i j ∩ U = {pt ⟨i.val, by omega⟩, pt ⟨3 + j.val, by omega⟩} := by
    intro i j
    have hs := hline_sp ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hneT : f i j ≠ T := fun h => by
      dsimp only [f] at h
      have := (hptT ⟨3 + j.val, by omega⟩).mp (h ▸ hs.2.2); fin_cases j <;> simp at this
    have hsub : ({pt ⟨i.val, by omega⟩, pt ⟨3 + j.val, by omega⟩} : Finset (Fin n)) ⊆ f i j ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega),
              hcard2_neT _ hs.1 hneT])).symm
  have htri_U : ∀ c : Fin 3, tri c ∩ U =
      {pt ⟨3 + (c + 1 : Fin 3).val, by omega⟩, pt ⟨3 + (c + 2 : Fin 3).val, by omega⟩} := by
    intro c
    have hne_idx : (⟨3 + (c + 1 : Fin 3).val, by omega⟩ : Fin 6) ≠ ⟨3 + (c + 2 : Fin 3).val, by omega⟩ := fun h => by
      have h1 := congrArg Fin.val h; dsimp only at h1
      have h2 : (c + 1 : Fin 3) ≠ c + 2 := by fin_cases c <;> decide
      exact h2 (Fin.ext (by omega))
    have hs := hline_sp _ _ hne_idx
    have hneT : tri c ≠ T := fun h => by
      dsimp only [tri] at h
      have := (hptT ⟨3 + (c + 1 : Fin 3).val, by omega⟩).mp (h ▸ hs.2.1); fin_cases c <;> simp at this
    have hsub : ({pt ⟨3 + (c + 1 : Fin 3).val, by omega⟩, pt ⟨3 + (c + 2 : Fin 3).val, by omega⟩} : Finset (Fin n)) ⊆ tri c ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair (fun h => hne_idx (hpt_inj h)), hcard2_neT _ hs.1 hneT])).symm
  have hLU_classify : ∀ a ∈ LU, a = T ∨ (∃ c : Fin 3, a = tri c) ∨ (∃ i j : Fin 3, a = f i j) := by
    intro a haLU
    by_cases haT : a = T
    · exact Or.inl haT
    · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (hcard2_neT a haLU haT)
      have hxU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
      have hyU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
      have hxa := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
      have hya := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
      obtain ⟨ix, hpx⟩ : ∃ ix : Fin 6, pt ix = x := ⟨σ (e₀.symm ⟨x, hxU⟩), by simp [pt]⟩
      obtain ⟨iy, hpy⟩ : ∃ iy : Fin 6, pt iy = y := ⟨σ (e₀.symm ⟨y, hyU⟩), by simp [pt]⟩
      have hixy : ix ≠ iy := fun h => hxy (hpx ▸ hpy ▸ congrArg pt h)
      have hix6 := ix.isLt; have hiy6 := iy.isLt
      by_cases hx3 : ix.val < 3 <;> by_cases hy3 : iy.val < 3
      · exfalso
        have h1 : ix ∈ ({0, 1, 2} : Finset (Fin 6)) :=
          (show ∀ k : Fin 6, k.val < 3 → k ∈ ({0, 1, 2} : Finset (Fin 6)) by decide) ix hx3
        have h2 : iy ∈ ({0, 1, 2} : Finset (Fin 6)) :=
          (show ∀ k : Fin 6, k.val < 3 → k ∈ ({0, 1, 2} : Finset (Fin 6)) by decide) iy hy3
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ T := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptT ix).mpr h1⟩
          · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptT iy).mpr h2⟩
        have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
          T (Finset.mem_erase.mp (Finset.mem_filter.mp hTLU).1).2 haT
        have h2le : 2 ≤ (a ∩ T).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
        omega
      · refine Or.inr (Or.inr ⟨⟨ix.val, hx3⟩, ⟨iy.val - 3, by omega⟩, ?_⟩)
        exact hline_uq _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) a haLU
          (by have : (⟨ix.val, by omega⟩ : Fin 6) = ix := Fin.ext rfl; rw [this, hpx]; exact hxa)
          (by have : (⟨3 + (iy.val - 3), by omega⟩ : Fin 6) = iy := Fin.ext (by dsimp only; omega); rw [this, hpy]; exact hya)
      · refine Or.inr (Or.inr ⟨⟨iy.val, hy3⟩, ⟨ix.val - 3, by omega⟩, ?_⟩)
        exact hline_uq _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) a haLU
          (by have : (⟨iy.val, by omega⟩ : Fin 6) = iy := Fin.ext rfl; rw [this, hpy]; exact hya)
          (by have : (⟨3 + (ix.val - 3), by omega⟩ : Fin 6) = ix := Fin.ext (by dsimp only; omega); rw [this, hpx]; exact hxa)
      · refine Or.inr (Or.inl ?_)
        let cx : Fin 3 := ⟨ix.val - 3, by omega⟩
        let cy : Fin 3 := ⟨iy.val - 3, by omega⟩
        have hcxy : cx ≠ cy := fun h => hixy (Fin.ext (by have := congrArg Fin.val h; dsimp only [cx, cy] at this; omega))
        let c : Fin 3 := -(cx + cy)
        have hcp : (c + 1 = cx ∧ c + 2 = cy) ∨ (c + 1 = cy ∧ c + 2 = cx) :=
          (show ∀ a c : Fin 3, a ≠ c →
            (-(a + c) + 1 = a ∧ -(a + c) + 2 = c) ∨ (-(a + c) + 1 = c ∧ -(a + c) + 2 = a) by decide) cx cy hcxy
        refine ⟨c, ?_⟩
        rcases hcp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
          dsimp only [cx, cy] at h1v h2v
          exact hline_uq _ _ (fun h => by have h3 := congrArg Fin.val h; dsimp only at h3; exact (show ∀ k : Fin 3, k + 1 ≠ k + 2 by decide) c (Fin.ext (by omega))) a haLU
            (by have : (⟨3 + (c + 1 : Fin 3).val, by omega⟩ : Fin 6) = ix := Fin.ext (by dsimp only; omega); rw [this, hpx]; exact hxa)
            (by have : (⟨3 + (c + 2 : Fin 3).val, by omega⟩ : Fin 6) = iy := Fin.ext (by dsimp only; omega); rw [this, hpy]; exact hya)
        · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
          dsimp only [cx, cy] at h1v h2v
          exact hline_uq _ _ (fun h => by have h3 := congrArg Fin.val h; dsimp only at h3; exact (show ∀ k : Fin 3, k + 1 ≠ k + 2 by decide) c (Fin.ext (by omega))) a haLU
            (by have : (⟨3 + (c + 1 : Fin 3).val, by omega⟩ : Fin 6) = iy := Fin.ext (by dsimp only; omega); rw [this, hpy]; exact hya)
            (by have : (⟨3 + (c + 2 : Fin 3).val, by omega⟩ : Fin 6) = ix := Fin.ext (by dsimp only; omega); rw [this, hpx]; exact hxa)
  have hf_card : ∀ i j, (f i j ∩ U).card = 2 := fun i j => by
    rw [hf_U, Finset.card_pair (fun h => by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)]
  have hf_disj : ∀ i₁ j₁ i₂ j₂ : Fin 3, i₁ ≠ i₂ → j₁ ≠ j₂ → Disjoint (f i₁ j₁ ∩ U) (f i₂ j₂ ∩ U) := by
    intro i₁ j₁ i₂ j₂ hi hj
    rw [hf_U, hf_U, Finset.disjoint_left]
    intro z h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hi (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega))
    · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
    · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
    · exact hj (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega))
  have hf_meet : ∀ i₁ j₁ i₂ j₂ : Fin 3, (i₁ = i₂ ∨ j₁ = j₂) → (i₁, j₁) ≠ (i₂, j₂) →
      ((f i₁ j₁ ∩ U) ∩ (f i₂ j₂ ∩ U)).Nonempty := by
    intro i₁ j₁ i₂ j₂ hor _
    rw [hf_U, hf_U]; rcases hor with rfl | rfl
    · exact ⟨pt ⟨i₁.val, by omega⟩, by simp⟩
    · exact ⟨pt ⟨3 + j₁.val, by omega⟩, by simp⟩
  have hf_LU : ∀ i j, f i j ∈ LU := fun i j =>
    (hline_sp ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).1
  have htri_LU : ∀ c, tri c ∈ LU := fun c =>
    (hline_sp ⟨3 + (c + 1 : Fin 3).val, by omega⟩ ⟨3 + (c + 2 : Fin 3).val, by omega⟩
      (fun h => by have h1 := congrArg Fin.val h; dsimp only at h1
                   have h2 : (c + 1 : Fin 3) ≠ c + 2 := by fin_cases c <;> decide
                   exact h2 (Fin.ext (by omega)))).1
  have hboth := k33_both_sides_bounds L b hb hlin f hf_LU hf_disj hf_meet
  have hsideP := k33_side_coloring L b hb hlin hu6 f hf_LU hf_card hf_disj hf_meet false
  have hsideM := k33_side_coloring L b hb hlin hu6 f hf_LU hf_card hf_disj hf_meet true
  let TP := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col false r i))
  let TM := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col true r i))
  let PP := b.filter (fun x => x ∉ TP ∧ ∃ r : Fin 3, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col false r i))).card)
  let PM := b.filter (fun x => x ∉ TM ∧ ∃ r : Fin 3, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col true r i))).card)
  have hboth' : (TP.card = 0 ∨ TM.card = 0) ∧ 3 * (TP.card + TM.card) + 2 * (PP.card + PM.card) ≤ 9 ∧
      b₀.card + (TP.card + TM.card + PP.card + PM.card) ≤ b.card := hboth
  have hsideP_len : ((List.finRange 3).flatMap (fun r =>
      tripleClasses (f 0 (k33Col false r 0)) (f 1 (k33Col false r 1)) (f 2 (k33Col false r 2)))).length =
      3 + 2 * TP.card + PP.card := hsideP.1
  have hsideP_nf : ((List.finRange 3).flatMap (fun r =>
      tripleClasses (f 0 (k33Col false r 0)) (f 1 (k33Col false r 1)) (f 2 (k33Col false r 2)))).countP
      (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 * TP.card + 2 * PP.card := hsideP.2.1
  have hsideM_len : ((List.finRange 3).flatMap (fun r =>
      tripleClasses (f 0 (k33Col true r 0)) (f 1 (k33Col true r 1)) (f 2 (k33Col true r 2)))).length =
      3 + 2 * TM.card + PM.card := hsideM.1
  have hsideM_nf : ((List.finRange 3).flatMap (fun r =>
      tripleClasses (f 0 (k33Col true r 0)) (f 1 (k33Col true r 1)) (f 2 (k33Col true r 2)))).countP
      (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 * TM.card + 2 * PM.card := hsideM.2.1
  -- 3-color {T, tri 0, tri 1, tri 2} with 3 non-full classes (via p3_surviving_edge on tri 0 — T — tri 1)
  have hT_tri : Disjoint T (tri 0) ∨ Disjoint T (tri 1) := by
    have hd1 : Disjoint (tri 0 ∩ U) (T ∩ U) := by
      rw [htri_U, hT_U, Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;>
        (have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)
    have hd2 : Disjoint (T ∩ U) (tri 1 ∩ U) := by
      rw [hT_U, htri_U, Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
        (have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)
    have hm : ((tri 0 ∩ U) ∩ (tri 1 ∩ U)).Nonempty := by
      refine ⟨pt 5, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;> (rw [htri_U]; simp)
    have hne : tri 0 ≠ tri 1 := by
      intro heq
      have h1 : pt 4 ∈ tri 0 ∩ U := by rw [htri_U]; simp
      rw [heq, htri_U] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h <;> (have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)
    exact (p3_surviving_edge L b hb hlin (Finset.mem_filter.mp (htri_LU 0)).1
      (Finset.mem_filter.mp hTLU).1 (Finset.mem_filter.mp (htri_LU 1)).1 hne hd1 hd2 hm).imp (fun hd => hd.symm) id
  let clsΔ : List (Finset (Finset (Fin n))) :=
    if Disjoint T (tri 0) then [{T, tri 0}, {tri 1}, {tri 2}] else [{T, tri 1}, {tri 0}, {tri 2}]
  have hclsΔ_len : clsΔ.length = 3 := by dsimp only [clsΔ]; split_ifs <;> rfl
  have hclsΔ_nf : clsΔ.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 := by
    have hU6 : U.card = 6 := hu6
    have hle5 : ∀ c : Fin 3, (({T, tri c} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
      intro c
      have h := (Finset.card_union_le (T ∩ U) (tri c ∩ U))
      have htc : (tri c ∩ U).card = 2 := by
        rw [htri_U, Finset.card_pair (fun h => by
          have h1 := congrArg Fin.val (hpt_inj h); dsimp only at h1
          have h2 : (c + 1 : Fin 3) ≠ c + 2 := by fin_cases c <;> decide
          exact h2 (Fin.ext (by omega)))]
      have heq : ({T, tri c} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U) = (T ∩ U) ∪ (tri c ∩ U) := by simp
      rw [heq]; omega
    have ht2 : ∀ c : Fin 3, (({tri c} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := fun c => by
      have htc : (tri c ∩ U).card = 2 := by
        rw [htri_U, Finset.card_pair (fun h => by
          have h1 := congrArg Fin.val (hpt_inj h); dsimp only at h1
          have h2 : (c + 1 : Fin 3) ≠ c + 2 := by fin_cases c <;> decide
          exact h2 (Fin.ext (by omega)))]
      simp [htc, hU6]
    dsimp only [clsΔ]; split_ifs <;> simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hle5, ht2, ite_true]
  have hclsΔ_cov : ∀ a, (a = T ∨ ∃ c : Fin 3, a = tri c) → ∃ C ∈ clsΔ, a ∈ C := by
    intro a ha; rcases ha with ha | ⟨c, ha⟩
    · rw [ha]; dsimp only [clsΔ]; split_ifs
      · exact ⟨{T, tri 0}, by simp, by simp⟩
      · exact ⟨{T, tri 1}, by simp, by simp⟩
    · rw [ha]; fin_cases c <;> dsimp only [clsΔ] <;> split_ifs
      · exact ⟨{T, tri 0}, by simp, by simp⟩
      · exact ⟨{tri 0}, by simp, by simp⟩
      · exact ⟨{tri 1}, by simp, by simp⟩
      · exact ⟨{T, tri 1}, by simp, by simp⟩
      · exact ⟨{tri 2}, by simp, by simp⟩
      · exact ⟨{tri 2}, by simp, by simp⟩
  have hclsΔ_ind : ∀ C ∈ clsΔ, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y := by
    intro C hC; dsimp only [clsΔ] at hC; split_ifs at hC with hd0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · intro x hx y hy hne; simp at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact hd0
        · exact hd0.symm
        · exact (hne rfl).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
    · have hd1 := hT_tri.resolve_left hd0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · intro x hx y hy hne; simp at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact hd1
        · exact hd1.symm
        · exact (hne rfl).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
  -- Now split on min(costP, costM): 0, 1, or 2!
  by_cases hcP0 : 2 * TP.card + PP.card = 0
  · let cls := (List.finRange 3).flatMap (fun r => tripleClasses (f 0 (k33Col false r 0)) (f 1 (k33Col false r 1)) (f 2 (k33Col false r 2))) ++ clsΔ
    refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
      (by simp only [cls, List.length_append, hsideP_len, hclsΔ_len]; omega) ?_ ?_
      (by intro h; simp only [cls, List.length_append, hsideP_len, hclsΔ_len] at h; omega)
    · intro a haLU
      rcases hLU_classify a haLU with ha | ⟨c, ha⟩ | ⟨i, j, ha⟩
      · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov T (Or.inl rfl); exact ⟨C, List.mem_append_right _ hC, hm⟩
      · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov (tri c) (Or.inr ⟨c, rfl⟩); exact ⟨C, List.mem_append_right _ hC, hm⟩
      · rw [ha]; obtain ⟨C, hC, hm⟩ := hsideP.2.2.1 i j; exact ⟨C, List.mem_append_left _ hC, hm⟩
    · intro C hC; simp only [cls, List.mem_append] at hC
      rcases hC with hC | hC; exact hsideP.2.2.2 C hC; exact hclsΔ_ind C hC
  · by_cases hcM0 : 2 * TM.card + PM.card = 0
    · let cls := (List.finRange 3).flatMap (fun r => tripleClasses (f 0 (k33Col true r 0)) (f 1 (k33Col true r 1)) (f 2 (k33Col true r 2))) ++ clsΔ
      refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
        (by simp only [cls, List.length_append, hsideM_len, hclsΔ_len]; omega) ?_ ?_
        (by intro h; simp only [cls, List.length_append, hsideM_len, hclsΔ_len] at h; omega)
      · intro a haLU
        rcases hLU_classify a haLU with ha | ⟨c, ha⟩ | ⟨i, j, ha⟩
        · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov T (Or.inl rfl); exact ⟨C, List.mem_append_right _ hC, hm⟩
        · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov (tri c) (Or.inr ⟨c, rfl⟩); exact ⟨C, List.mem_append_right _ hC, hm⟩
        · rw [ha]; obtain ⟨C, hC, hm⟩ := hsideM.2.2.1 i j; exact ⟨C, List.mem_append_left _ hC, hm⟩
      · intro C hC; simp only [cls, List.mem_append] at hC
        rcases hC with hC | hC; exact hsideM.2.2.2 C hC; exact hclsΔ_ind C hC
    · -- Both costs ≥ 1, so TP + PP ≥ 1 and TM + PM ≥ 1 -> b₀.card ≤ b.card - 2 (≤ 5 when b.card = 7)!
      by_cases hcP1 : 2 * TP.card + PP.card = 1
      · let cls := (List.finRange 3).flatMap (fun r => tripleClasses (f 0 (k33Col false r 0)) (f 1 (k33Col false r 1)) (f 2 (k33Col false r 2))) ++ clsΔ
        refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
          (by simp only [cls, List.length_append, hsideP_len, hclsΔ_len]; omega) ?_ ?_ ?_
        · intro a haLU
          rcases hLU_classify a haLU with ha | ⟨c, ha⟩ | ⟨i, j, ha⟩
          · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov T (Or.inl rfl); exact ⟨C, List.mem_append_right _ hC, hm⟩
          · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov (tri c) (Or.inr ⟨c, rfl⟩); exact ⟨C, List.mem_append_right _ hC, hm⟩
          · rw [ha]; obtain ⟨C, hC, hm⟩ := hsideP.2.2.1 i j; exact ⟨C, List.mem_append_left _ hC, hm⟩
        · intro C hC; simp only [cls, List.mem_append] at hC
          rcases hC with hC | hC; exact hsideP.2.2.2 C hC; exact hclsΔ_ind C hC
        · intro hlen_eq
          change b₀.card ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card))
          simp only [cls, List.length_append, List.countP_append, hsideP_len, hsideP_nf, hclsΔ_len, hclsΔ_nf] at hlen_eq ⊢
          have hb2 := hboth'.2.2; omega
      · by_cases hcM1 : 2 * TM.card + PM.card = 1
        · let cls := (List.finRange 3).flatMap (fun r => tripleClasses (f 0 (k33Col true r 0)) (f 1 (k33Col true r 1)) (f 2 (k33Col true r 2))) ++ clsΔ
          refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
            (by simp only [cls, List.length_append, hsideM_len, hclsΔ_len]; omega) ?_ ?_ ?_
          · intro a haLU
            rcases hLU_classify a haLU with ha | ⟨c, ha⟩ | ⟨i, j, ha⟩
            · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov T (Or.inl rfl); exact ⟨C, List.mem_append_right _ hC, hm⟩
            · rw [ha]; obtain ⟨C, hC, hm⟩ := hclsΔ_cov (tri c) (Or.inr ⟨c, rfl⟩); exact ⟨C, List.mem_append_right _ hC, hm⟩
            · rw [ha]; obtain ⟨C, hC, hm⟩ := hsideM.2.2.1 i j; exact ⟨C, List.mem_append_left _ hC, hm⟩
          · intro C hC; simp only [cls, List.mem_append] at hC
            rcases hC with hC | hC; exact hsideM.2.2.2 C hC; exact hclsΔ_ind C hC
          · intro hlen_eq
            change b₀.card ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card))
            simp only [cls, List.length_append, List.countP_append, hsideM_len, hsideM_nf, hclsΔ_len, hclsΔ_nf] at hlen_eq ⊢
            have hb2 := hboth'.2.2; omega
        · -- Both costs ≥ 2! By hboth' (TP = 0 ∨ TM = 0 and 3(TP+TM) + 2(PP+PM) ≤ 9), one side has cost = 2!
          have hone2 : 2 * TP.card + PP.card = 2 ∨ 2 * TM.card + PM.card = 2 := by
            have h1 := hboth'.1; have h9 := hboth'.2.1; omega
          rcases hone2 with h2 | h2
          · obtain ⟨cls, hlen, hcov', hind', hnf'⟩ := k33_one_triple_absorb L b hb hlin hu6 pt hptU hpt_inj
              T hTLU hT_U tri htri_LU htri_U f hf_LU hf_U false h2
            refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls (by omega)
              (fun a ha => hcov' a (hLU_classify a ha)) hind' ?_
            intro hlen_eq
            change b₀.card ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card))
            change 5 ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) at hnf'
            have hb2 := hboth'.2.2; omega
          · obtain ⟨cls, hlen, hcov', hind', hnf'⟩ := k33_one_triple_absorb L b hb hlin hu6 pt hptU hpt_inj
              T hTLU hT_U tri htri_LU htri_U f hf_LU hf_U true h2
            refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls (by omega)
              (fun a ha => hcov' a (hLU_classify a ha)) hind' ?_
            intro hlen_eq
            change b₀.card ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card))
            change 5 ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) at hnf'
            have hb2 := hboth'.2.2; omega

/-- Case `(n₄, n₃) = (0, 2)` for `u = 6` and `7 ≤ |b|`: 2 triples (disjoint or intersecting). -/
theorem u6_two_triples_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb7 : 7 ≤ b.card)
    (hle3 : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ (Finset.univ \ b)).card ≤ 3)
    (hT2 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => (a ∩ (Finset.univ \ b)).card = 3)).card = 2) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let b₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  let Q4 := LU.filter (fun a => (a ∩ U).card = 4)
  let T3 := LU.filter (fun a => (a ∩ U).card = 3)
  change ∀ a ∈ LU, (a ∩ U).card ≤ 3 at hle3
  change T3.card = 2 at hT2
  obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (Fin 6) = Fintype.card ↥U by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hu6.symm)
  let projOf : (Fin 6 ≃ Fin 6) → Finset (Fin n) → Finset (Fin 6) :=
    fun σ a => Finset.univ.filter (fun i : Fin 6 => (e₀ (σ.symm i)).1 ∈ a)
  have hproj_card : ∀ (σ : Fin 6 ≃ Fin 6) (a : Finset (Fin n)), (projOf σ a).card = (a ∩ U).card := by
    intro σ a
    apply Finset.card_bij (fun i _ => (e₀ (σ.symm i)).1)
    · intro i hi; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (e₀ (σ.symm i)).2⟩
    · intro i₁ _ i₂ _ h; exact σ.symm.injective (e₀.injective (Subtype.ext h))
    · intro z hz
      obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
      refine ⟨σ (e₀.symm ⟨z, hzU⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hza
      · simp
  obtain ⟨T₁, T₂, hT12, hT_eq⟩ := Finset.card_eq_two.mp hT2
  have hT1m : T₁ ∈ T3 := hT_eq ▸ Finset.mem_insert_self T₁ {T₂}
  have hT2m : T₂ ∈ T3 := hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂)
  have hT1_LU : T₁ ∈ LU := (Finset.mem_filter.mp hT1m).1
  have hT2_LU : T₂ ∈ LU := (Finset.mem_filter.mp hT2m).1
  have hT1_c : (T₁ ∩ U).card = 3 := (Finset.mem_filter.mp hT1m).2
  have hT2_c : (T₂ ∩ U).card = 3 := (Finset.mem_filter.mp hT2m).2
  let A1 := projOf (Equiv.refl _) T₁
  let A2 := projOf (Equiv.refl _) T₂
  have hA1c : A1.card = 3 := (hproj_card _ T₁).trans hT1_c
  have hA2c : A2.card = 3 := (hproj_card _ T₂).trans hT2_c
  have hA12_le1 : (A1 ∩ A2).card ≤ 1 := by
    have hle : (A1 ∩ A2).card ≤ (T₁ ∩ T₂).card := by
      have : (A1 ∩ A2).card = ((T₁ ∩ U) ∩ (T₂ ∩ U)).card := by
        apply Finset.card_bij (fun i _ => (e₀ i).1)
        · intro i hi; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (e₀ i).2⟩,
            Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, (e₀ i).2⟩⟩
        · intro _ _ _ _ h; exact e₀.injective (Subtype.ext h)
        · intro z hz; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
          refine ⟨e₀.symm ⟨z, (Finset.mem_inter.mp h1).2⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp h1).1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp h2).1⟩
      rw [this]
      exact Finset.card_le_card fun z hz => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
    exact hle.trans (hlin T₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hT1_LU).1).2
      T₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hT2_LU).1).2 hT12)
  have hcard2_other : ∀ a ∈ LU, a ≠ T₁ → a ≠ T₂ → (a ∩ U).card = 2 := by
    intro a ha h1 h2
    have ha2 := (Finset.mem_filter.mp ha).2; have ha3 := hle3 a ha
    have hne3 : (a ∩ U).card ≠ 3 := fun h => by
      have hm : a ∈ T3 := Finset.mem_filter.mpr ⟨ha, h⟩
      rw [hT_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> contradiction
    omega
  by_cases hdisj12 : (A1 ∩ A2).card = 0
  · -- Subcase 2a: 2 disjoint triples ({0,1,2}, {3,4,5}) + K_{3,3}
    have hd1 : (A1 \ A2).card = 3 := by have := Finset.card_sdiff_add_card_inter A1 A2; omega
    have hd2 : (A2 \ A1).card = 3 := by have := Finset.card_sdiff_add_card_inter A2 A1; rw [Finset.inter_comm] at this; omega
    obtain ⟨σ, hσ1, hσ2⟩ := exists_equiv_pair_eq A1 A2 ({0, 1, 2} : Finset (Fin 6)) ({3, 4, 5} : Finset (Fin 6))
      (by rw [hdisj12]; decide) (by rw [hd1]; decide) (by rw [hd2]; decide)
    let pt : Fin 6 → Fin n := fun i => (e₀ (σ.symm i)).1
    have hptU : ∀ i, pt i ∈ U := fun i => (e₀ (σ.symm i)).2
    have hpt_inj : Function.Injective pt := fun i j h => σ.symm.injective (e₀.injective (Subtype.ext h))
    have hptT1 : ∀ i : Fin 6, pt i ∈ T₁ ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
      intro i; rw [← hσ1, Finset.mem_map]
      exact ⟨fun h => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
        fun ⟨j, hj, hji⟩ => by have : σ.symm i = j := by rw [← hji]; simp
                               dsimp only [pt]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
    have hptT2 : ∀ i : Fin 6, pt i ∈ T₂ ↔ i ∈ ({3, 4, 5} : Finset (Fin 6)) := by
      intro i; rw [← hσ2, Finset.mem_map]
      exact ⟨fun h => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
        fun ⟨j, hj, hji⟩ => by have : σ.symm i = j := by rw [← hji]; simp
                               dsimp only [pt]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
    let lineOf : ∀ (i j : Fin 6), i ≠ j → Finset (Fin n) := fun i j hij =>
      (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose
    have hline_sp : ∀ (i j : Fin 6) (hij : i ≠ j), lineOf i j hij ∈ LU ∧ pt i ∈ lineOf i j hij ∧ pt j ∈ lineOf i j hij :=
      fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.1
    have hline_uq : ∀ (i j : Fin 6) (hij : i ≠ j) (a : Finset (Fin n)), a ∈ LU → pt i ∈ a → pt j ∈ a → a = lineOf i j hij :=
      fun i j hij a ha hi hj => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.2 a ⟨ha, hi, hj⟩
    let f : Fin 3 → Fin 3 → Finset (Fin n) := fun i j =>
      lineOf ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hf_U : ∀ i j : Fin 3, f i j ∩ U = {pt ⟨i.val, by omega⟩, pt ⟨3 + j.val, by omega⟩} := by
      intro i j
      have hs := hline_sp ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have hne1 : f i j ≠ T₁ := fun h => by
        dsimp only [f] at h
        have := (hptT1 ⟨3 + j.val, by omega⟩).mp (h ▸ hs.2.2); fin_cases j <;> simp at this
      have hne2 : f i j ≠ T₂ := fun h => by
        dsimp only [f] at h
        have := (hptT2 ⟨i.val, by omega⟩).mp (h ▸ hs.2.1); fin_cases i <;> simp at this
      have hsub : ({pt ⟨i.val, by omega⟩, pt ⟨3 + j.val, by omega⟩} : Finset (Fin n)) ⊆ f i j ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega),
                hcard2_other _ hs.1 hne1 hne2])).symm
    have hf_card : ∀ i j, (f i j ∩ U).card = 2 := fun i j => by
      rw [hf_U, Finset.card_pair (fun h => by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega)]
    have hf_disj : ∀ i₁ j₁ i₂ j₂ : Fin 3, i₁ ≠ i₂ → j₁ ≠ j₂ → Disjoint (f i₁ j₁ ∩ U) (f i₂ j₂ ∩ U) := by
      intro i₁ j₁ i₂ j₂ hi hj
      rw [hf_U, hf_U, Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hi (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega))
      · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
      · have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
      · exact hj (Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega))
    have hf_meet : ∀ i₁ j₁ i₂ j₂ : Fin 3, (i₁ = i₂ ∨ j₁ = j₂) → (i₁, j₁) ≠ (i₂, j₂) →
        ((f i₁ j₁ ∩ U) ∩ (f i₂ j₂ ∩ U)).Nonempty := by
      intro i₁ j₁ i₂ j₂ hor _
      rw [hf_U, hf_U]; rcases hor with rfl | rfl
      · exact ⟨pt ⟨i₁.val, by omega⟩, by simp⟩
      · exact ⟨pt ⟨3 + j₁.val, by omega⟩, by simp⟩
    have hLU_cls : ∀ a ∈ LU, a = T₁ ∨ a = T₂ ∨ ∃ i j : Fin 3, a = f i j := by
      intro a haLU
      by_cases ha1 : a = T₁
      · exact Or.inl ha1
      · by_cases ha2 : a = T₂
        · exact Or.inr (Or.inl ha2)
        · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (hcard2_other a haLU ha1 ha2)
          have hxU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
          have hyU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
          have hxa := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
          have hya := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
          obtain ⟨ix, hpx⟩ : ∃ ix : Fin 6, pt ix = x := ⟨σ (e₀.symm ⟨x, hxU⟩), by simp [pt]⟩
          obtain ⟨iy, hpy⟩ : ∃ iy : Fin 6, pt iy = y := ⟨σ (e₀.symm ⟨y, hyU⟩), by simp [pt]⟩
          have hix6 := ix.isLt; have hiy6 := iy.isLt
          by_cases hx3 : ix.val < 3 <;> by_cases hy3 : iy.val < 3
          · exfalso
            have h1 : ix ∈ ({0, 1, 2} : Finset (Fin 6)) :=
              (show ∀ k : Fin 6, k.val < 3 → k ∈ ({0, 1, 2} : Finset (Fin 6)) by decide) ix hx3
            have h2 : iy ∈ ({0, 1, 2} : Finset (Fin 6)) :=
              (show ∀ k : Fin 6, k.val < 3 → k ∈ ({0, 1, 2} : Finset (Fin 6)) by decide) iy hy3
            have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ T₁ := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptT1 ix).mpr h1⟩
              · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptT1 iy).mpr h2⟩
            have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
              T₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hT1_LU).1).2 ha1
            have h2le : 2 ≤ (a ∩ T₁).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            omega
          · refine Or.inr (Or.inr ⟨⟨ix.val, hx3⟩, ⟨iy.val - 3, by omega⟩, ?_⟩)
            exact hline_uq _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) a haLU
              (by have : (⟨ix.val, by omega⟩ : Fin 6) = ix := Fin.ext rfl; rw [this, hpx]; exact hxa)
              (by have : (⟨3 + (iy.val - 3), by omega⟩ : Fin 6) = iy := Fin.ext (by dsimp only; omega); rw [this, hpy]; exact hya)
          · refine Or.inr (Or.inr ⟨⟨iy.val, hy3⟩, ⟨ix.val - 3, by omega⟩, ?_⟩)
            exact hline_uq _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) a haLU
              (by have : (⟨iy.val, by omega⟩ : Fin 6) = iy := Fin.ext rfl; rw [this, hpy]; exact hya)
              (by have : (⟨3 + (ix.val - 3), by omega⟩ : Fin 6) = ix := Fin.ext (by dsimp only; omega); rw [this, hpx]; exact hxa)
          · exfalso
            have h1 : ix ∈ ({3, 4, 5} : Finset (Fin 6)) :=
              (show ∀ k : Fin 6, ¬ k.val < 3 → k ∈ ({3, 4, 5} : Finset (Fin 6)) by decide) ix hx3
            have h2 : iy ∈ ({3, 4, 5} : Finset (Fin 6)) :=
              (show ∀ k : Fin 6, ¬ k.val < 3 → k ∈ ({3, 4, 5} : Finset (Fin 6)) by decide) iy hy3
            have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ T₂ := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptT2 ix).mpr h1⟩
              · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptT2 iy).mpr h2⟩
            have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
              T₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hT2_LU).1).2 ha2
            have h2le : 2 ≤ (a ∩ T₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            omega
    have hboth := k33_both_sides_bounds L b hb hlin f
      (fun i j => (hline_sp ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).1)
      hf_disj hf_meet
    have hsideP := k33_side_coloring L b hb hlin hu6 f
      (fun i j => (hline_sp ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).1)
      hf_card hf_disj hf_meet false
    have hsideM := k33_side_coloring L b hb hlin hu6 f
      (fun i j => (hline_sp ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).1)
      hf_card hf_disj hf_meet true
    let TP := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col false r i))
    let TM := b.filter (fun x => ∃ r : Fin 3, ∀ i : Fin 3, x ∈ f i (k33Col true r i))
    let PP := b.filter (fun x => x ∉ TP ∧ ∃ r : Fin 3, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col false r i))).card)
    let PM := b.filter (fun x => x ∉ TM ∧ ∃ r : Fin 3, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ f i (k33Col true r i))).card)
    have hboth' : (TP.card = 0 ∨ TM.card = 0) ∧ 3 * (TP.card + TM.card) + 2 * (PP.card + PM.card) ≤ 9 ∧
        b₀.card + (TP.card + TM.card + PP.card + PM.card) ≤ b.card := hboth
    have hsideP_len : ((List.finRange 3).flatMap (fun r =>
        tripleClasses (f 0 (k33Col false r 0)) (f 1 (k33Col false r 1)) (f 2 (k33Col false r 2)))).length =
        3 + 2 * TP.card + PP.card := hsideP.1
    have hsideP_nf : ((List.finRange 3).flatMap (fun r =>
        tripleClasses (f 0 (k33Col false r 0)) (f 1 (k33Col false r 1)) (f 2 (k33Col false r 2)))).countP
        (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 * TP.card + 2 * PP.card := hsideP.2.1
    have hsideM_len : ((List.finRange 3).flatMap (fun r =>
        tripleClasses (f 0 (k33Col true r 0)) (f 1 (k33Col true r 1)) (f 2 (k33Col true r 2)))).length =
        3 + 2 * TM.card + PM.card := hsideM.1
    have hsideM_nf : ((List.finRange 3).flatMap (fun r =>
        tripleClasses (f 0 (k33Col true r 0)) (f 1 (k33Col true r 1)) (f 2 (k33Col true r 2)))).countP
        (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 3 * TM.card + 2 * PM.card := hsideM.2.1
    -- Pure arithmetic: either costP ≤ 2 or costM ≤ 2, and when the chosen side has cost = 2 (len = 7),
    -- nf = 2 + (3*T + 2*P) ≥ 5 ≥ 7 - (TP + TM + PP + PM) ≥ b₀.card!
    have hchoose : (2 * TP.card + PP.card ≤ 2 ∧ (2 * TP.card + PP.card = 2 → 7 ≤ 2 + 3 * TP.card + 2 * PP.card + (TP.card + TM.card + PP.card + PM.card))) ∨
        (2 * TM.card + PM.card ≤ 2 ∧ (2 * TM.card + PM.card = 2 → 7 ≤ 2 + 3 * TM.card + 2 * PM.card + (TP.card + TM.card + PP.card + PM.card))) :=
      (show ∀ a c d e : ℕ, (a = 0 ∨ c = 0) → 3 * (a + c) + 2 * (d + e) ≤ 9 →
        (2 * a + d ≤ 2 ∧ (2 * a + d = 2 → 7 ≤ 2 + 3 * a + 2 * d + (a + c + d + e))) ∨
        (2 * c + e ≤ 2 ∧ (2 * c + e = 2 → 7 ≤ 2 + 3 * c + 2 * e + (a + c + d + e))) by omega)
        TP.card TM.card PP.card PM.card hboth'.1 hboth'.2.1
    have hT12_nf : ([{T₁}, {T₂}] : List (Finset (Finset (Fin n)))).countP
        (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 2 := by
      have hU6 : U.card = 6 := hu6
      have h1 : (({T₁} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by simp [hT1_c, hU6]
      have h2 : (({T₂} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by simp [hT2_c, hU6]
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, h1, h2, ite_true]
    rcases hchoose with ⟨hcP, hnfP⟩ | ⟨hcM, hnfM⟩
    · let cls := (List.finRange 3).flatMap (fun r => tripleClasses (f 0 (k33Col false r 0)) (f 1 (k33Col false r 1)) (f 2 (k33Col false r 2))) ++ [{T₁}, {T₂}]
      refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
        (by simp only [cls, List.length_append, hsideP_len, List.length_cons, List.length_nil]; omega) ?_ ?_ ?_
      · intro a haLU
        rcases hLU_cls a haLU with ha | ha | ⟨i, j, ha⟩
        · rw [ha]; exact ⟨{T₁}, by simp [cls], by simp⟩
        · rw [ha]; exact ⟨{T₂}, by simp [cls], by simp⟩
        · rw [ha]; obtain ⟨C, hC, hm⟩ := hsideP.2.2.1 i j; exact ⟨C, List.mem_append_left _ hC, hm⟩
      · intro C hC; simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with hC | rfl | rfl
        · exact hsideP.2.2.2 C hC
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · intro hlen_eq
        change b₀.card ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card))
        simp only [cls, List.length_append, List.countP_append, hsideP_len, hsideP_nf, hT12_nf,
          List.length_cons, List.length_nil] at hlen_eq ⊢
        have hb2 := hboth'.2.2
        have hc2 : 2 * TP.card + PP.card = 2 := by omega
        have := hnfP hc2; omega
    · let cls := (List.finRange 3).flatMap (fun r => tripleClasses (f 0 (k33Col true r 0)) (f 1 (k33Col true r 1)) (f 2 (k33Col true r 2))) ++ [{T₁}, {T₂}]
      refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls
        (by simp only [cls, List.length_append, hsideM_len, List.length_cons, List.length_nil]; omega) ?_ ?_ ?_
      · intro a haLU
        rcases hLU_cls a haLU with ha | ha | ⟨i, j, ha⟩
        · rw [ha]; exact ⟨{T₁}, by simp [cls], by simp⟩
        · rw [ha]; exact ⟨{T₂}, by simp [cls], by simp⟩
        · rw [ha]; obtain ⟨C, hC, hm⟩ := hsideM.2.2.1 i j; exact ⟨C, List.mem_append_left _ hC, hm⟩
      · intro C hC; simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with hC | rfl | rfl
        · exact hsideM.2.2.2 C hC
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · intro hlen_eq
        change b₀.card ≤ cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card))
        simp only [cls, List.length_append, List.countP_append, hsideM_len, hsideM_nf, hT12_nf,
          List.length_cons, List.length_nil] at hlen_eq ⊢
        have hb2 := hboth'.2.2
        have hc2 : 2 * TM.card + PM.card = 2 := by omega
        have := hnfM hc2; omega
  · -- Subcase 2b: 2 intersecting triples ({0,1,2}, {0,3,4}) -> 4 disjoint pairs + 3 singletons = 7 non-full classes!
    have hint1 : (A1 ∩ A2).card = 1 := by omega
    have hd1 : (A1 \ A2).card = 2 := by have := Finset.card_sdiff_add_card_inter A1 A2; omega
    have hd2 : (A2 \ A1).card = 2 := by have := Finset.card_sdiff_add_card_inter A2 A1; rw [Finset.inter_comm] at this; omega
    obtain ⟨σ₀, hσ1, hσ2⟩ := exists_equiv_pair_eq A1 A2 ({0, 1, 2} : Finset (Fin 6)) ({0, 3, 4} : Finset (Fin 6))
      (by rw [hint1]; decide) (by rw [hd1]; decide) (by rw [hd2]; decide)
    -- Apply p3_surviving_edge to T₁ with {3,5}/{4,5} and T₂ with {1,5}/{2,5}, then swap 3↔4 and/or 1↔2 so
    -- T₁ is disjoint from {3,5} and T₂ is disjoint from {1,5}!
    let pt0 : Fin 6 → Fin n := fun i => (e₀ (σ₀.symm i)).1
    have hpt0U : ∀ i, pt0 i ∈ U := fun i => (e₀ (σ₀.symm i)).2
    have hpt0_inj : Function.Injective pt0 := fun i j h => σ₀.symm.injective (e₀.injective (Subtype.ext h))
    let ln0 : ∀ (i j : Fin 6), i ≠ j → Finset (Fin n) := fun i j hij =>
      (existsUnique_LU_of_pair L b hlin hcov (hpt0U i) (hpt0U j) (fun h => hij (hpt0_inj h))).choose
    have hln0_sp : ∀ (i j : Fin 6) (hij : i ≠ j), ln0 i j hij ∈ LU ∧ pt0 i ∈ ln0 i j hij ∧ pt0 j ∈ ln0 i j hij :=
      fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hpt0U i) (hpt0U j) (fun h => hij (hpt0_inj h))).choose_spec.1
    -- Swap 1↔2 if ¬ Disjoint T₂ (ln0 1 5), swap 3↔4 if ¬ Disjoint T₁ (ln0 3 5)
    let b1 : Bool := decide (Disjoint T₂ (ln0 1 5 (by decide)))
    let b2 : Bool := decide (Disjoint T₁ (ln0 3 5 (by decide)))
    let sw12 : Fin 6 ≃ Fin 6 := if b1 then Equiv.refl (Fin 6) else swapFin6 1 2
    let sw34 : Fin 6 ≃ Fin 6 := if b2 then Equiv.refl (Fin 6) else swapFin6 3 4
    let σ : Fin 6 ≃ Fin 6 := σ₀.trans (sw12.trans sw34)
    let pt : Fin 6 → Fin n := fun i => (e₀ (σ.symm i)).1
    have hptU : ∀ i, pt i ∈ U := fun i => (e₀ (σ.symm i)).2
    have hpt_inj : Function.Injective pt := fun i j h => σ.symm.injective (e₀.injective (Subtype.ext h))
    have hsw_T1 : ∀ i : Fin 6, sw12.symm (sw34.symm i) ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) :=
      swapFin6_trans_mem_012 b1 b2
    have hsw_T2 : ∀ i : Fin 6, sw12.symm (sw34.symm i) ∈ ({0, 3, 4} : Finset (Fin 6)) ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) :=
      swapFin6_trans_mem_034 b1 b2
    have hptT1 : ∀ i : Fin 6, pt i ∈ T₁ ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
      intro i
      have h0 : ∀ k : Fin 6, pt0 k ∈ T₁ ↔ k ∈ ({0, 1, 2} : Finset (Fin 6)) := by
        intro k; rw [← hσ1, Finset.mem_map]
        exact ⟨fun h => ⟨σ₀.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
          fun ⟨j, hj, hji⟩ => by have : σ₀.symm k = j := by rw [← hji]; simp
                                 dsimp only [pt0]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
      change pt0 (sw12.symm (sw34.symm i)) ∈ T₁ ↔ _
      rw [h0, hsw_T1]
    have hptT2 : ∀ i : Fin 6, pt i ∈ T₂ ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) := by
      intro i
      have h0 : ∀ k : Fin 6, pt0 k ∈ T₂ ↔ k ∈ ({0, 3, 4} : Finset (Fin 6)) := by
        intro k; rw [← hσ2, Finset.mem_map]
        exact ⟨fun h => ⟨σ₀.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
          fun ⟨j, hj, hji⟩ => by have : σ₀.symm k = j := by rw [← hji]; simp
                                 dsimp only [pt0]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
      change pt0 (sw12.symm (sw34.symm i)) ∈ T₂ ↔ _
      rw [h0, hsw_T2]
    have hT1_U : T₁ ∩ U = {pt 0, pt 1, pt 2} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzT, hzU⟩
        obtain ⟨i, hpi⟩ : ∃ i : Fin 6, pt i = z := ⟨σ (e₀.symm ⟨z, hzU⟩), by simp [pt]⟩
        have hi := (hptT1 i).mp (hpi.symm ▸ hzT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [hpi]
      · rintro (rfl | rfl | rfl) <;> exact ⟨(hptT1 _).mpr (by decide), hptU _⟩
    have hT2_U : T₂ ∩ U = {pt 0, pt 3, pt 4} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzT, hzU⟩
        obtain ⟨i, hpi⟩ : ∃ i : Fin 6, pt i = z := ⟨σ (e₀.symm ⟨z, hzU⟩), by simp [pt]⟩
        have hi := (hptT2 i).mp (hpi.symm ▸ hzT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [hpi]
      · rintro (rfl | rfl | rfl) <;> exact ⟨(hptT2 _).mpr (by decide), hptU _⟩
    let lineOf : ∀ (i j : Fin 6), i ≠ j → Finset (Fin n) := fun i j hij =>
      (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose
    have hline_sp : ∀ (i j : Fin 6) (hij : i ≠ j), lineOf i j hij ∈ LU ∧ pt i ∈ lineOf i j hij ∧ pt j ∈ lineOf i j hij :=
      fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.1
    have hline_uq : ∀ (i j : Fin 6) (hij : i ≠ j) (a : Finset (Fin n)), a ∈ LU → pt i ∈ a → pt j ∈ a → a = lineOf i j hij :=
      fun i j hij a ha hi hj => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.2 a ⟨ha, hi, hj⟩
    have hline_U : ∀ (i j : Fin 6) (hij : i ≠ j),
        ¬ (i ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 6))) →
        ¬ (i ∈ ({0, 3, 4} : Finset (Fin 6)) ∧ j ∈ ({0, 3, 4} : Finset (Fin 6))) →
        lineOf i j hij ∩ U = {pt i, pt j} := by
      intro i j hij hnot1 hnot2
      have hs := hline_sp i j hij
      have hne1 : lineOf i j hij ≠ T₁ := fun h => hnot1 ⟨(hptT1 i).mp (h ▸ hs.2.1), (hptT1 j).mp (h ▸ hs.2.2)⟩
      have hne2 : lineOf i j hij ≠ T₂ := fun h => hnot2 ⟨(hptT2 i).mp (h ▸ hs.2.1), (hptT2 j).mp (h ▸ hs.2.2)⟩
      have hsub : ({pt i, pt j} : Finset (Fin n)) ⊆ lineOf i j hij ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hs.2.1, hptU i⟩
        · exact Finset.mem_inter.mpr ⟨hs.2.2, hptU j⟩
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (fun h => hij (hpt_inj h)), hcard2_other _ hs.1 hne1 hne2])).symm
    let l05 := lineOf 0 5 (by decide)
    let l15 := lineOf 1 5 (by decide)
    let l25 := lineOf 2 5 (by decide)
    let l35 := lineOf 3 5 (by decide)
    let l45 := lineOf 4 5 (by decide)
    let l13 := lineOf 1 3 (by decide)
    let l14 := lineOf 1 4 (by decide)
    let l23 := lineOf 2 3 (by decide)
    let l24 := lineOf 2 4 (by decide)
    have hU05 : l05 ∩ U = {pt 0, pt 5} := hline_U 0 5 (by decide) (by decide) (by decide)
    have hU15 : l15 ∩ U = {pt 1, pt 5} := hline_U 1 5 (by decide) (by decide) (by decide)
    have hU25 : l25 ∩ U = {pt 2, pt 5} := hline_U 2 5 (by decide) (by decide) (by decide)
    have hU35 : l35 ∩ U = {pt 3, pt 5} := hline_U 3 5 (by decide) (by decide) (by decide)
    have hU45 : l45 ∩ U = {pt 4, pt 5} := hline_U 4 5 (by decide) (by decide) (by decide)
    have hU13 : l13 ∩ U = {pt 1, pt 3} := hline_U 1 3 (by decide) (by decide) (by decide)
    have hU14 : l14 ∩ U = {pt 1, pt 4} := hline_U 1 4 (by decide) (by decide) (by decide)
    have hU23 : l23 ∩ U = {pt 2, pt 3} := hline_U 2 3 (by decide) (by decide) (by decide)
    have hU24 : l24 ∩ U = {pt 2, pt 4} := hline_U 2 4 (by decide) (by decide) (by decide)
    -- Helper: U-disjointness of two lines given their exact U-traces
    have hd_pair : ∀ (a₁ a₂ : Finset (Fin n)) (i₁ j₁ i₂ j₂ : Fin 6),
        a₁ ∩ U = {pt i₁, pt j₁} → a₂ ∩ U = {pt i₂, pt j₂} →
        i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ → Disjoint (a₁ ∩ U) (a₂ ∩ U) := by
      intro a₁ a₂ i₁ j₁ i₂ j₂ h1 h2 c1 c2 c3 c4
      rw [h1, h2, Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact c1 (hpt_inj h)
      · exact c2 (hpt_inj h)
      · exact c3 (hpt_inj h)
      · exact c4 (hpt_inj h)
    have hne_pair : ∀ (a₁ a₂ : Finset (Fin n)) (i₁ j₁ i₂ j₂ : Fin 6),
        a₁ ∩ U = {pt i₁, pt j₁} → a₂ ∩ U = {pt i₂, pt j₂} →
        (i₁ ≠ i₂ ∧ i₁ ≠ j₂) → a₁ ≠ a₂ := by
      intro a₁ a₂ i₁ j₁ i₂ j₂ h1 h2 hc heq
      have hm : pt i₁ ∈ a₂ ∩ U := by rw [← heq, h1]; simp
      rw [h2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact hc.1 (hpt_inj h)
      · exact hc.2 (hpt_inj h)
    -- Verify Disjoint T₁ l35 and Disjoint T₂ l15 by our choice of sw34, sw12!
    have hd_T1_35 : Disjoint T₁ l35 := by
      -- First show Disjoint T₁ l35 ∨ Disjoint T₁ l45 via p3_surviving_edge
      have hd_or : Disjoint T₁ l35 ∨ Disjoint T₁ l45 := by
        have hd1 : Disjoint (l35 ∩ U) (T₁ ∩ U) := by
          rw [hU35, hT1_U, Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h | h <;> (have := hpt_inj h; contradiction)
        have hd2 : Disjoint (T₁ ∩ U) (l45 ∩ U) := by
          rw [hT1_U, hU45, Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h <;> (have := hpt_inj h; contradiction)
        exact (p3_surviving_edge L b hb hlin (Finset.mem_filter.mp (hline_sp 3 5 (by decide)).1).1
          (Finset.mem_filter.mp hT1_LU).1 (Finset.mem_filter.mp (hline_sp 4 5 (by decide)).1).1
          (hne_pair l35 l45 3 5 4 5 hU35 hU45 (by decide)) hd1 hd2
          ⟨pt 5, by rw [hU35, hU45]; simp⟩).imp (fun hd => hd.symm) id
      by_cases h35 : Disjoint T₁ (ln0 3 5 (by decide))
      · have hb2 : b2 = true := decide_eq_true h35
        have hpt3 : pt 3 = pt0 3 := congrArg pt0 ((swapFin6_trans_symm_vals b1 b2).2.1 hb2)
        have hpt5 : pt 5 = pt0 5 := congrArg pt0 (swapFin6_trans_symm_vals b1 b2).1
        have heq : l35 = ln0 3 5 (by decide) :=
          (hline_uq 3 5 (by decide) (ln0 3 5 (by decide)) (hln0_sp 3 5 (by decide)).1
            (hpt3.symm ▸ (hln0_sp 3 5 (by decide)).2.1) (hpt5.symm ▸ (hln0_sp 3 5 (by decide)).2.2)).symm
        exact heq ▸ h35
      · have hb2 : b2 = false := decide_eq_false h35
        have hpt4 : pt 4 = pt0 3 := congrArg pt0 ((swapFin6_trans_symm_vals b1 b2).2.2.1 hb2)
        have hpt5 : pt 5 = pt0 5 := congrArg pt0 (swapFin6_trans_symm_vals b1 b2).1
        have heq : l45 = ln0 3 5 (by decide) :=
          (hline_uq 4 5 (by decide) (ln0 3 5 (by decide)) (hln0_sp 3 5 (by decide)).1
            (hpt4.symm ▸ (hln0_sp 3 5 (by decide)).2.1) (hpt5.symm ▸ (hln0_sp 3 5 (by decide)).2.2)).symm
        exact hd_or.resolve_right (heq ▸ h35)
    have hd_T2_15 : Disjoint T₂ l15 := by
      have hd_or : Disjoint T₂ l15 ∨ Disjoint T₂ l25 := by
        have hd1 : Disjoint (l15 ∩ U) (T₂ ∩ U) := by
          rw [hU15, hT2_U, Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h | h <;> (have := hpt_inj h; contradiction)
        have hd2 : Disjoint (T₂ ∩ U) (l25 ∩ U) := by
          rw [hT2_U, hU25, Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h <;> (have := hpt_inj h; contradiction)
        exact (p3_surviving_edge L b hb hlin (Finset.mem_filter.mp (hline_sp 1 5 (by decide)).1).1
          (Finset.mem_filter.mp hT2_LU).1 (Finset.mem_filter.mp (hline_sp 2 5 (by decide)).1).1
          (hne_pair l15 l25 1 5 2 5 hU15 hU25 (by decide)) hd1 hd2
          ⟨pt 5, by rw [hU15, hU25]; simp⟩).imp (fun hd => hd.symm) id
      by_cases h15 : Disjoint T₂ (ln0 1 5 (by decide))
      · have hb1 : b1 = true := decide_eq_true h15
        have hpt1 : pt 1 = pt0 1 := congrArg pt0 ((swapFin6_trans_symm_vals b1 b2).2.2.2.1 hb1)
        have hpt5 : pt 5 = pt0 5 := congrArg pt0 (swapFin6_trans_symm_vals b1 b2).1
        have heq : l15 = ln0 1 5 (by decide) :=
          (hline_uq 1 5 (by decide) (ln0 1 5 (by decide)) (hln0_sp 1 5 (by decide)).1
            (hpt1.symm ▸ (hln0_sp 1 5 (by decide)).2.1) (hpt5.symm ▸ (hln0_sp 1 5 (by decide)).2.2)).symm
        exact heq ▸ h15
      · have hb1 : b1 = false := decide_eq_false h15
        have hpt2 : pt 2 = pt0 1 := congrArg pt0 ((swapFin6_trans_symm_vals b1 b2).2.2.2.2 hb1)
        have hpt5 : pt 5 = pt0 5 := congrArg pt0 (swapFin6_trans_symm_vals b1 b2).1
        have heq : l25 = ln0 1 5 (by decide) :=
          (hline_uq 2 5 (by decide) (ln0 1 5 (by decide)) (hln0_sp 1 5 (by decide)).1
            (hpt2.symm ▸ (hln0_sp 1 5 (by decide)).2.1) (hpt5.symm ▸ (hln0_sp 1 5 (by decide)).2.2)).symm
        exact hd_or.resolve_right (heq ▸ h15)
    -- Two P₃ paths: (l45 — l13 — l24) and (l25 — l14 — l23)
    have hpA : Disjoint l45 l13 ∨ Disjoint l13 l24 :=
      p3_surviving_edge L b hb hlin (Finset.mem_filter.mp (hline_sp 4 5 (by decide)).1).1
        (Finset.mem_filter.mp (hline_sp 1 3 (by decide)).1).1 (Finset.mem_filter.mp (hline_sp 2 4 (by decide)).1).1
        (hne_pair l45 l24 5 4 2 4 (by rw [hU45, Finset.pair_comm]) hU24 (by decide))
        (hd_pair l45 l13 4 5 1 3 hU45 hU13 (by decide) (by decide) (by decide) (by decide))
        (hd_pair l13 l24 1 3 2 4 hU13 hU24 (by decide) (by decide) (by decide) (by decide))
        ⟨pt 4, by rw [hU45, hU24]; simp⟩
    have hpB : Disjoint l25 l14 ∨ Disjoint l14 l23 :=
      p3_surviving_edge L b hb hlin (Finset.mem_filter.mp (hline_sp 2 5 (by decide)).1).1
        (Finset.mem_filter.mp (hline_sp 1 4 (by decide)).1).1 (Finset.mem_filter.mp (hline_sp 2 3 (by decide)).1).1
        (hne_pair l25 l23 5 2 2 3 (by rw [hU25, Finset.pair_comm]) hU23 (by decide))
        (hd_pair l25 l14 2 5 1 4 hU25 hU14 (by decide) (by decide) (by decide) (by decide))
        (hd_pair l14 l23 1 4 2 3 hU14 hU23 (by decide) (by decide) (by decide) (by decide))
        ⟨pt 2, by rw [hU25, hU23]; simp⟩
    let clsA : List (Finset (Finset (Fin n))) := if Disjoint l45 l13 then [{l45, l13}, {l24}] else [{l13, l24}, {l45}]
    let clsB : List (Finset (Finset (Fin n))) := if Disjoint l25 l14 then [{l25, l14}, {l23}] else [{l14, l23}, {l25}]
    let cls := [{T₁, l35}, {T₂, l15}, {l05}] ++ clsA ++ clsB
    have hlen7 : cls.length = 7 := by dsimp only [cls, clsA, clsB]; split_ifs <;> rfl
    refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls (by omega) ?_ ?_ ?_
    · intro a haLU
      by_cases ha1 : a = T₁
      · exact ⟨{T₁, l35}, by simp [cls], by simp [ha1]⟩
      · by_cases ha2 : a = T₂
        · exact ⟨{T₂, l15}, by simp [cls], by simp [ha2]⟩
        · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (hcard2_other a haLU ha1 ha2)
          have hxU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
          have hyU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
          have hxa := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
          have hya := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
          obtain ⟨ix, hpx⟩ : ∃ ix : Fin 6, pt ix = x := ⟨σ (e₀.symm ⟨x, hxU⟩), by simp [pt]⟩
          obtain ⟨iy, hpy⟩ : ∃ iy : Fin 6, pt iy = y := ⟨σ (e₀.symm ⟨y, hyU⟩), by simp [pt]⟩
          have hixy : ix ≠ iy := fun h => hxy (hpx ▸ hpy ▸ congrArg pt h)
          have hnoT1 : ¬ (ix ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ iy ∈ ({0, 1, 2} : Finset (Fin 6))) := by
            rintro ⟨h1, h2⟩
            have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ T₁ := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptT1 ix).mpr h1⟩
              · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptT1 iy).mpr h2⟩
            have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
              T₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hT1_LU).1).2 ha1
            have h2le : 2 ≤ (a ∩ T₁).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            omega
          have hnoT2 : ¬ (ix ∈ ({0, 3, 4} : Finset (Fin 6)) ∧ iy ∈ ({0, 3, 4} : Finset (Fin 6))) := by
            rintro ⟨h1, h2⟩
            have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ T₂ := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptT2 ix).mpr h1⟩
              · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptT2 iy).mpr h2⟩
            have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
              T₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hT2_LU).1).2 ha2
            have h2le : 2 ≤ (a ∩ T₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            omega
          have hpair :
              (ix = 0 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 0) ∨
              (ix = 1 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 1) ∨
              (ix = 2 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 2) ∨
              (ix = 3 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 3) ∨
              (ix = 4 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 4) ∨
              (ix = 1 ∧ iy = 3) ∨ (ix = 3 ∧ iy = 1) ∨
              (ix = 1 ∧ iy = 4) ∨ (ix = 4 ∧ iy = 1) ∨
              (ix = 2 ∧ iy = 3) ∨ (ix = 3 ∧ iy = 2) ∨
              (ix = 2 ∧ iy = 4) ∨ (ix = 4 ∧ iy = 2) :=
            (show ∀ p q : Fin 6, p ≠ q →
              ¬ (p ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ q ∈ ({0, 1, 2} : Finset (Fin 6))) →
              ¬ (p ∈ ({0, 3, 4} : Finset (Fin 6)) ∧ q ∈ ({0, 3, 4} : Finset (Fin 6))) →
              (p = 0 ∧ q = 5) ∨ (p = 5 ∧ q = 0) ∨
              (p = 1 ∧ q = 5) ∨ (p = 5 ∧ q = 1) ∨
              (p = 2 ∧ q = 5) ∨ (p = 5 ∧ q = 2) ∨
              (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) ∨
              (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 4) ∨
              (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
              (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1) ∨
              (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) ∨
              (p = 2 ∧ q = 4) ∨ (p = 4 ∧ q = 2) by decide) ix iy hixy hnoT1 hnoT2
          have hcases : a = l05 ∨ a = l15 ∨ a = l25 ∨ a = l35 ∨ a = l45 ∨ a = l13 ∨ a = l14 ∨ a = l23 ∨ a = l24 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (hline_uq 0 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))
            · exact Or.inl (hline_uq 0 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))
            · exact Or.inr (Or.inl (hline_uq 1 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)))
            · exact Or.inr (Or.inl (hline_uq 1 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)))
            · exact Or.inr (Or.inr (Or.inl (hline_uq 2 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))))
            · exact Or.inr (Or.inr (Or.inl (hline_uq 2 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 3 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 3 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 4 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 4 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 1 3 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 1 3 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 1 4 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 1 4 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 2 3 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 2 3 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hline_uq 2 4 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hline_uq 2 4 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)))))))))
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨{l05}, by simp [cls], by simp⟩
          · exact ⟨{T₂, l15}, by simp [cls], by simp⟩
          · dsimp only [cls, clsB]; split_ifs
            · exact ⟨{l25, l14}, by simp, by simp⟩
            · exact ⟨{l25}, by simp, by simp⟩
          · exact ⟨{T₁, l35}, by simp [cls], by simp⟩
          · dsimp only [cls, clsA]; split_ifs
            · exact ⟨{l45, l13}, by simp, by simp⟩
            · exact ⟨{l45}, by simp, by simp⟩
          · dsimp only [cls, clsA]; split_ifs
            · exact ⟨{l45, l13}, by simp, by simp⟩
            · exact ⟨{l13, l24}, by simp, by simp⟩
          · dsimp only [cls, clsB]; split_ifs
            · exact ⟨{l25, l14}, by simp, by simp⟩
            · exact ⟨{l14, l23}, by simp, by simp⟩
          · dsimp only [cls, clsB]; split_ifs
            · exact ⟨{l23}, by simp, by simp⟩
            · exact ⟨{l14, l23}, by simp, by simp⟩
          · dsimp only [cls, clsA]; split_ifs
            · exact ⟨{l24}, by simp, by simp⟩
            · exact ⟨{l13, l24}, by simp, by simp⟩
    · intro C hC
      simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with ((rfl | rfl | rfl) | hC) | hC
      · intro x hx y hy hne; simp at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact hd_T1_35
        · exact hd_T1_35.symm
        · exact (hne rfl).elim
      · intro x hx y hy hne; simp at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact hd_T2_15
        · exact hd_T2_15.symm
        · exact (hne rfl).elim
      · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · dsimp only [clsA] at hC; split_ifs at hC with hdA
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · intro x hx y hy hne; simp at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hdA | exact hdA.symm
          · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
        · have hdA2 := hpA.resolve_left hdA
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · intro x hx y hy hne; simp at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hdA2 | exact hdA2.symm
          · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · dsimp only [clsB] at hC; split_ifs at hC with hdB
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · intro x hx y hy hne; simp at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hdB | exact hdB.symm
          · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
        · have hdB2 := hpB.resolve_left hdB
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · intro x hx y hy hne; simp at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hdB2 | exact hdB2.symm
          · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
    · intro hlen_eq
      have hU6 : U.card = 6 := hu6
      have hpair_lt : ∀ x y : Finset (Fin n), (x ∩ U).card ≤ 3 → (y ∩ U).card ≤ 2 →
          (({x, y} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card < U.card := by
        intro x y hx hy
        have hle : (({x, y} : Finset (Finset (Fin n))).biUnion (fun a => a ∩ U)).card ≤ (x ∩ U).card + (y ∩ U).card := by
          calc _ = ((x ∩ U) ∪ (y ∩ U)).card := by simp
            _ ≤ _ := Finset.card_union_le _ _
        omega
      have hc2_of : ∀ (a : Finset (Fin n)) (i j : Fin 6), i ≠ j → a ∩ U = {pt i, pt j} → (a ∩ U).card = 2 := by
        intro a i j hij h; rw [h, Finset.card_pair (fun h' => hij (hpt_inj h'))]
      have hall_nf : cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 7 := by
        rw [← hlen7]
        refine List.countP_eq_length.mpr fun C hC => ?_
        simp only [decide_eq_true_eq]
        simp only [cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with ((rfl | rfl | rfl) | hC) | hC
        · exact hpair_lt T₁ l35 (le_of_eq hT1_c) (le_of_eq (hc2_of l35 3 5 (by decide) hU35))
        · exact hpair_lt T₂ l15 (le_of_eq hT2_c) (le_of_eq (hc2_of l15 1 5 (by decide) hU15))
        · simp [hc2_of l05 0 5 (by decide) hU05, hU6]
        · dsimp only [clsA] at hC; split_ifs at hC <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl)
          · exact hpair_lt l45 l13 (by have := hc2_of l45 4 5 (by decide) hU45; omega) (le_of_eq (hc2_of l13 1 3 (by decide) hU13))
          · simp [hc2_of l24 2 4 (by decide) hU24, hU6]
          · exact hpair_lt l13 l24 (by have := hc2_of l13 1 3 (by decide) hU13; omega) (le_of_eq (hc2_of l24 2 4 (by decide) hU24))
          · simp [hc2_of l45 4 5 (by decide) hU45, hU6]
        · dsimp only [clsB] at hC; split_ifs at hC <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl)
          · exact hpair_lt l25 l14 (by have := hc2_of l25 2 5 (by decide) hU25; omega) (le_of_eq (hc2_of l14 1 4 (by decide) hU14))
          · simp [hc2_of l23 2 3 (by decide) hU23, hU6]
          · exact hpair_lt l14 l23 (by have := hc2_of l14 1 4 (by decide) hU14; omega) (le_of_eq (hc2_of l23 2 3 (by decide) hU23))
          · simp [hc2_of l25 2 5 (by decide) hU25, hU6]
      rw [hall_nf]; have hb7' : b.card = 7 := by omega
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hb7')

/-- Case `(n₄, n₃) = (0, 3)` for `u = 6` and `7 ≤ |b|`: 3 triples in triangle configuration. -/
theorem u6_three_triples_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb7 : 7 ≤ b.card)
    (hle3 : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ (Finset.univ \ b)).card ≤ 3)
    (hT3 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => (a ∩ (Finset.univ \ b)).card = 3)).card = 3) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let b₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  let Q4 := LU.filter (fun a => (a ∩ U).card = 4)
  let T3 := LU.filter (fun a => (a ∩ U).card = 3)
  change ∀ a ∈ LU, (a ∩ U).card ≤ 3 at hle3
  change T3.card = 3 at hT3
  obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (Fin 6) = Fintype.card ↥U by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hu6.symm)
  let projOf : (Fin 6 ≃ Fin 6) → Finset (Fin n) → Finset (Fin 6) :=
    fun σ a => Finset.univ.filter (fun i : Fin 6 => (e₀ (σ.symm i)).1 ∈ a)
  have hproj_card : ∀ (σ : Fin 6 ≃ Fin 6) (a : Finset (Fin n)), (projOf σ a).card = (a ∩ U).card := by
    intro σ a
    apply Finset.card_bij (fun i _ => (e₀ (σ.symm i)).1)
    · intro i hi; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (e₀ (σ.symm i)).2⟩
    · intro i₁ _ i₂ _ h; exact σ.symm.injective (e₀.injective (Subtype.ext h))
    · intro z hz
      obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
      refine ⟨σ (e₀.symm ⟨z, hzU⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hza
      · simp
  -- Partition all 9 lines into 3 disjoint P₃ paths -> 6-coloring!
  obtain ⟨T₁, T₂, T₃, h12, h13, h23, hT_eq⟩ := Finset.card_eq_three.mp hT3
  have hT1m : T₁ ∈ T3 := by rw [hT_eq]; simp
  have hT2m : T₂ ∈ T3 := by rw [hT_eq]; simp
  have hT3m : T₃ ∈ T3 := by rw [hT_eq]; simp
  have hT1_LU : T₁ ∈ LU := (Finset.mem_filter.mp hT1m).1
  have hT2_LU : T₂ ∈ LU := (Finset.mem_filter.mp hT2m).1
  have hT3_LU : T₃ ∈ LU := (Finset.mem_filter.mp hT3m).1
  have hT1_c : (T₁ ∩ U).card = 3 := (Finset.mem_filter.mp hT1m).2
  have hT2_c : (T₂ ∩ U).card = 3 := (Finset.mem_filter.mp hT2m).2
  have hT3_c : (T₃ ∩ U).card = 3 := (Finset.mem_filter.mp hT3m).2
  let A1 := projOf (Equiv.refl _) T₁
  let A2 := projOf (Equiv.refl _) T₂
  let A3 := projOf (Equiv.refl _) T₃
  have hA1c : A1.card = 3 := (hproj_card _ T₁).trans hT1_c
  have hA2c : A2.card = 3 := (hproj_card _ T₂).trans hT2_c
  have hA3c : A3.card = 3 := (hproj_card _ T₃).trans hT3_c
  have hA_inter_le1 : ∀ X Y : Finset (Fin n), X ∈ LU → Y ∈ LU → X ≠ Y →
      (projOf (Equiv.refl _) X ∩ projOf (Equiv.refl _) Y).card ≤ 1 := by
    intro X Y hX hY hne
    have : (projOf (Equiv.refl _) X ∩ projOf (Equiv.refl _) Y).card = ((X ∩ U) ∩ (Y ∩ U)).card := by
      apply Finset.card_bij (fun i _ => (e₀ i).1)
      · intro i hi; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (e₀ i).2⟩,
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, (e₀ i).2⟩⟩
      · intro _ _ _ _ h; exact e₀.injective (Subtype.ext h)
      · intro z hz; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        refine ⟨e₀.symm ⟨z, (Finset.mem_inter.mp h1).2⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp h1).1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp h2).1⟩
    rw [this]
    have hsub : (X ∩ U) ∩ (Y ∩ U) ⊆ X ∩ Y := fun z hz => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
    exact (Finset.card_le_card hsub).trans (hlin X (Finset.mem_erase.mp (Finset.mem_filter.mp hX).1).2
      Y (Finset.mem_erase.mp (Finset.mem_filter.mp hY).1).2 hne)
  -- Any two of A1, A2, A3 must intersect in 1 point (if A1 ∩ A2 = ∅ then A1 ∪ A2 = univ, forcing |A3 ∩ A1| ≥ 2 or |A3 ∩ A2| ≥ 2!)
  have hA12_1 : (A1 ∩ A2).card = 1 := by
    have hle : (A1 ∩ A2).card ≤ 1 := hA_inter_le1 T₁ T₂ hT1_LU hT2_LU h12
    by_contra hne1
    have h0 : (A1 ∩ A2).card = 0 := by omega
    have huniv : A1 ∪ A2 = Finset.univ := Finset.eq_univ_of_card _ (by
      have := Finset.card_union_add_card_inter A1 A2; simp [hA1c, hA2c, h0, Fintype.card_fin] at this ⊢; omega)
    have h3eq : A3 = (A3 ∩ A1) ∪ (A3 ∩ A2) := by
      rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    have hle2 : A3.card ≤ (A3 ∩ A1).card + (A3 ∩ A2).card := by
      calc A3.card = ((A3 ∩ A1) ∪ (A3 ∩ A2)).card := congrArg Finset.card h3eq
        _ ≤ _ := Finset.card_union_le _ _
    have h31 : (A3 ∩ A1).card ≤ 1 := hA_inter_le1 T₃ T₁ hT3_LU hT1_LU h13.symm
    have h32 : (A3 ∩ A2).card ≤ 1 := hA_inter_le1 T₃ T₂ hT3_LU hT2_LU h23.symm
    omega
  have hd1 : (A1 \ A2).card = 2 := by have := Finset.card_sdiff_add_card_inter A1 A2; omega
  have hd2 : (A2 \ A1).card = 2 := by have := Finset.card_sdiff_add_card_inter A2 A1; rw [Finset.inter_comm] at this; omega
  obtain ⟨σ₀, hσ1, hσ2⟩ := exists_equiv_pair_eq A1 A2 ({0, 1, 2} : Finset (Fin 6)) ({0, 3, 4} : Finset (Fin 6))
    (by rw [hA12_1]; decide) (by rw [hd1]; decide) (by rw [hd2]; decide)
  let B3 := A3.map σ₀.toEmbedding
  have hB3_card : B3.card = 3 := by simp [B3, hA3c]
  have hB3_1 : (B3 ∩ ({0, 1, 2} : Finset (Fin 6))).card ≤ 1 := by
    rw [← hσ1, ← Finset.map_inter, Finset.card_map]; exact hA_inter_le1 T₃ T₁ hT3_LU hT1_LU h13.symm
  have hB3_2 : (B3 ∩ ({0, 3, 4} : Finset (Fin 6))).card ≤ 1 := by
    rw [← hσ2, ← Finset.map_inter, Finset.card_map]; exact hA_inter_le1 T₃ T₂ hT3_LU hT2_LU h23.symm
  -- B3 must be one of {1,3,5}, {1,4,5}, {2,3,5}, {2,4,5}!
  have hB3_cases : B3 = {1, 3, 5} ∨ B3 = {1, 4, 5} ∨ B3 = {2, 3, 5} ∨ B3 = {2, 4, 5} :=
    fin6_third_triple B3 hB3_card hB3_1 hB3_2
  let b1 : Bool := decide ((1 : Fin 6) ∈ B3)
  let b2 : Bool := decide ((3 : Fin 6) ∈ B3)
  let sw12 : Fin 6 ≃ Fin 6 := if b1 then Equiv.refl (Fin 6) else swapFin6 1 2
  let sw34 : Fin 6 ≃ Fin 6 := if b2 then Equiv.refl (Fin 6) else swapFin6 3 4
  let σ : Fin 6 ≃ Fin 6 := σ₀.trans (sw12.trans sw34)
  let pt : Fin 6 → Fin n := fun i => (e₀ (σ.symm i)).1
  have hptU : ∀ i, pt i ∈ U := fun i => (e₀ (σ.symm i)).2
  have hpt_inj : Function.Injective pt := fun i j h => σ.symm.injective (e₀.injective (Subtype.ext h))
  have hmap_comp : ∀ S : Finset (Fin 6),
      S.map σ.toEmbedding = (S.map σ₀.toEmbedding).map (sw12.trans sw34).toEmbedding := by
    intro S; ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, σ, Equiv.trans_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨σ₀ a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  have hmap_T1 : A1.map σ.toEmbedding = {0, 1, 2} := by
    rw [hmap_comp A1, hσ1]; exact swapFin6_trans_map_012 b1 b2
  have hmap_T2 : A2.map σ.toEmbedding = {0, 3, 4} := by
    rw [hmap_comp A2, hσ2]; exact swapFin6_trans_map_034 b1 b2
  have hmap_T3 : A3.map σ.toEmbedding = {1, 3, 5} := by
    rw [hmap_comp A3]; exact swapFin6_trans_map_B3 B3 hB3_cases
  have hpt_of_map : ∀ (X : Finset (Fin n)) (S : Finset (Fin 6)),
      (projOf (Equiv.refl _) X).map σ.toEmbedding = S → ∀ i : Fin 6, pt i ∈ X ↔ i ∈ S := by
    intro X S hmap i; rw [← hmap, Finset.mem_map]
    exact ⟨fun h => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩,
      fun ⟨j, hj, hji⟩ => by have : σ.symm i = j := by rw [← hji]; simp
                             dsimp only [pt]; rw [this]; exact (Finset.mem_filter.mp hj).2⟩
  have hptT1 := hpt_of_map T₁ {0, 1, 2} hmap_T1
  have hptT2 := hpt_of_map T₂ {0, 3, 4} hmap_T2
  have hptT3 := hpt_of_map T₃ {1, 3, 5} hmap_T3
  have hT_U : ∀ (X : Finset (Fin n)) (a₁ a₂ a₃ : Fin 6), (∀ i, pt i ∈ X ↔ i ∈ ({a₁, a₂, a₃} : Finset (Fin 6))) →
      X ∩ U = {pt a₁, pt a₂, pt a₃} := by
    intro X a₁ a₂ a₃ hX
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzX, hzU⟩
      obtain ⟨i, hpi⟩ : ∃ i : Fin 6, pt i = z := ⟨σ (e₀.symm ⟨z, hzU⟩), by simp [pt]⟩
      have hi := (hX i).mp (hpi.symm ▸ hzX)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [hpi]
    · rintro (rfl | rfl | rfl) <;> exact ⟨(hX _).mpr (by simp), hptU _⟩
  have hT1_U := hT_U T₁ 0 1 2 hptT1
  have hT2_U := hT_U T₂ 0 3 4 hptT2
  have hT3_U := hT_U T₃ 1 3 5 hptT3
  let lineOf : ∀ (i j : Fin 6), i ≠ j → Finset (Fin n) := fun i j hij =>
    (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose
  have hline_sp : ∀ (i j : Fin 6) (hij : i ≠ j), lineOf i j hij ∈ LU ∧ pt i ∈ lineOf i j hij ∧ pt j ∈ lineOf i j hij :=
    fun i j hij => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.1
  have hline_uq : ∀ (i j : Fin 6) (hij : i ≠ j) (a : Finset (Fin n)), a ∈ LU → pt i ∈ a → pt j ∈ a → a = lineOf i j hij :=
    fun i j hij a ha hi hj => (existsUnique_LU_of_pair L b hlin hcov (hptU i) (hptU j) (fun h => hij (hpt_inj h))).choose_spec.2 a ⟨ha, hi, hj⟩
  have hcard2_other : ∀ a ∈ LU, a ≠ T₁ → a ≠ T₂ → a ≠ T₃ → (a ∩ U).card = 2 := by
    intro a ha h1 h2 h3
    have ha2 := (Finset.mem_filter.mp ha).2; have ha3 := hle3 a ha
    have hne3 : (a ∩ U).card ≠ 3 := fun h => by
      have hm : a ∈ T3 := Finset.mem_filter.mpr ⟨ha, h⟩
      rw [hT_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> contradiction
    omega
  have hline_U : ∀ (i j : Fin 6) (hij : i ≠ j),
      ¬ (i ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ (i ∈ ({0, 3, 4} : Finset (Fin 6)) ∧ j ∈ ({0, 3, 4} : Finset (Fin 6))) →
      ¬ (i ∈ ({1, 3, 5} : Finset (Fin 6)) ∧ j ∈ ({1, 3, 5} : Finset (Fin 6))) →
      lineOf i j hij ∩ U = {pt i, pt j} := by
    intro i j hij h1 h2 h3
    have hs := hline_sp i j hij
    have hne1 : lineOf i j hij ≠ T₁ := fun h => h1 ⟨(hptT1 i).mp (h ▸ hs.2.1), (hptT1 j).mp (h ▸ hs.2.2)⟩
    have hne2 : lineOf i j hij ≠ T₂ := fun h => h2 ⟨(hptT2 i).mp (h ▸ hs.2.1), (hptT2 j).mp (h ▸ hs.2.2)⟩
    have hne3 : lineOf i j hij ≠ T₃ := fun h => h3 ⟨(hptT3 i).mp (h ▸ hs.2.1), (hptT3 j).mp (h ▸ hs.2.2)⟩
    have hsub : ({pt i, pt j} : Finset (Fin n)) ⊆ lineOf i j hij ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hs.2.1, hptU i⟩
      · exact Finset.mem_inter.mpr ⟨hs.2.2, hptU j⟩
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair (fun h => hij (hpt_inj h)), hcard2_other _ hs.1 hne1 hne2 hne3])).symm
  let l45 := lineOf 4 5 (by decide)
  let l23 := lineOf 2 3 (by decide)
  let l25 := lineOf 2 5 (by decide)
  let l14 := lineOf 1 4 (by decide)
  let l24 := lineOf 2 4 (by decide)
  let l05 := lineOf 0 5 (by decide)
  have hU45 := hline_U 4 5 (by decide) (by decide) (by decide) (by decide)
  have hU23 := hline_U 2 3 (by decide) (by decide) (by decide) (by decide)
  have hU25 := hline_U 2 5 (by decide) (by decide) (by decide) (by decide)
  have hU14 := hline_U 1 4 (by decide) (by decide) (by decide) (by decide)
  have hU24 := hline_U 2 4 (by decide) (by decide) (by decide) (by decide)
  have hU05 := hline_U 0 5 (by decide) (by decide) (by decide) (by decide)
  -- 3 disjoint P₃ paths: (T₁ — l45 — l23), (T₂ — l25 — l14), (T₃ — l24 — l05)
  have hp_tri : ∀ (X M Y : Finset (Fin n)) (a₁ a₂ a₃ m₁ m₂ y₁ y₂ w : Fin 6),
      X ∈ LU → M ∈ LU → Y ∈ LU →
      X ∩ U = {pt a₁, pt a₂, pt a₃} → M ∩ U = {pt m₁, pt m₂} → Y ∩ U = {pt y₁, pt y₂} →
      a₁ ≠ m₁ → a₁ ≠ m₂ → a₂ ≠ m₁ → a₂ ≠ m₂ → a₃ ≠ m₁ → a₃ ≠ m₂ →
      m₁ ≠ y₁ → m₁ ≠ y₂ → m₂ ≠ y₁ → m₂ ≠ y₂ →
      (w = a₁ ∨ w = a₂ ∨ w = a₃) → (w = y₁ ∨ w = y₂) →
      (a₁ ≠ y₁ ∧ a₁ ≠ y₂ ∨ a₂ ≠ y₁ ∧ a₂ ≠ y₂ ∨ a₃ ≠ y₁ ∧ a₃ ≠ y₂) →
      Disjoint X M ∨ Disjoint M Y := by
    intro X M Y a₁ a₂ a₃ m₁ m₂ y₁ y₂ w hX hM hY hXU hMU hYU c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 hwX hwY hneXY
    have hd1 : Disjoint (X ∩ U) (M ∩ U) := by
      rw [hXU, hMU, Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h
      · exact c1 (hpt_inj h)
      · exact c2 (hpt_inj h)
      · exact c3 (hpt_inj h)
      · exact c4 (hpt_inj h)
      · exact c5 (hpt_inj h)
      · exact c6 (hpt_inj h)
    have hd2 : Disjoint (M ∩ U) (Y ∩ U) := by
      rw [hMU, hYU, Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact d1 (hpt_inj h)
      · exact d2 (hpt_inj h)
      · exact d3 (hpt_inj h)
      · exact d4 (hpt_inj h)
    have hm : ((X ∩ U) ∩ (Y ∩ U)).Nonempty :=
      ⟨pt w, Finset.mem_inter.mpr ⟨by rw [hXU]; rcases hwX with rfl | rfl | rfl <;> simp,
                                   by rw [hYU]; rcases hwY with rfl | rfl <;> simp⟩⟩
    have hne : X ≠ Y := by
      intro heq
      rcases hneXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : pt a₁ ∈ Y ∩ U := by rw [← heq, hXU]; simp
        rw [hYU] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h; exact h1 (hpt_inj h); exact h2 (hpt_inj h)
      · have : pt a₂ ∈ Y ∩ U := by rw [← heq, hXU]; simp
        rw [hYU] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h; exact h1 (hpt_inj h); exact h2 (hpt_inj h)
      · have : pt a₃ ∈ Y ∩ U := by rw [← heq, hXU]; simp
        rw [hYU] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h; exact h1 (hpt_inj h); exact h2 (hpt_inj h)
    exact p3_surviving_edge L b hb hlin (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hM).1
      (Finset.mem_filter.mp hY).1 hne hd1 hd2 hm
  have hp1 : Disjoint T₁ l45 ∨ Disjoint l45 l23 :=
    hp_tri T₁ l45 l23 0 1 2 4 5 2 3 2 hT1_LU (hline_sp 4 5 (by decide)).1 (hline_sp 2 3 (by decide)).1
      hT1_U hU45 hU23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp2 : Disjoint T₂ l25 ∨ Disjoint l25 l14 :=
    hp_tri T₂ l25 l14 0 3 4 2 5 1 4 4 hT2_LU (hline_sp 2 5 (by decide)).1 (hline_sp 1 4 (by decide)).1
      hT2_U hU25 hU14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp3 : Disjoint T₃ l24 ∨ Disjoint l24 l05 :=
    hp_tri T₃ l24 l05 1 3 5 2 4 0 5 5 hT3_LU (hline_sp 2 4 (by decide)).1 (hline_sp 0 5 (by decide)).1
      hT3_U hU24 hU05 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c1 : List (Finset (Finset (Fin n))) := if Disjoint T₁ l45 then [{T₁, l45}, {l23}] else [{l45, l23}, {T₁}]
  let c2 : List (Finset (Finset (Fin n))) := if Disjoint T₂ l25 then [{T₂, l25}, {l14}] else [{l25, l14}, {T₂}]
  let c3 : List (Finset (Finset (Fin n))) := if Disjoint T₃ l24 then [{T₃, l24}, {l05}] else [{l24, l05}, {T₃}]
  let cls := c1 ++ c2 ++ c3
  have hlen6 : cls.length = 6 := by dsimp only [cls, c1, c2, c3]; split_ifs <;> rfl
  refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls (by omega) ?_ ?_ (by intro h; omega)
  · intro a haLU
    by_cases ha1 : a = T₁
    · dsimp only [cls, c1]; split_ifs
      · exact ⟨{T₁, l45}, by simp, by simp [ha1]⟩
      · exact ⟨{T₁}, by simp, by simp [ha1]⟩
    · by_cases ha2 : a = T₂
      · dsimp only [cls, c2]; split_ifs
        · exact ⟨{T₂, l25}, by simp, by simp [ha2]⟩
        · exact ⟨{T₂}, by simp, by simp [ha2]⟩
      · by_cases ha3 : a = T₃
        · dsimp only [cls, c3]; split_ifs
          · exact ⟨{T₃, l24}, by simp, by simp [ha3]⟩
          · exact ⟨{T₃}, by simp, by simp [ha3]⟩
        · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (hcard2_other a haLU ha1 ha2 ha3)
          have hxU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
          have hyU := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
          have hxa := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).1
          have hya := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
          obtain ⟨ix, hpx⟩ : ∃ ix : Fin 6, pt ix = x := ⟨σ (e₀.symm ⟨x, hxU⟩), by simp [pt]⟩
          obtain ⟨iy, hpy⟩ : ∃ iy : Fin 6, pt iy = y := ⟨σ (e₀.symm ⟨y, hyU⟩), by simp [pt]⟩
          have hixy : ix ≠ iy := fun h => hxy (hpx ▸ hpy ▸ congrArg pt h)
          have hno : ∀ (X : Finset (Fin n)) (S : Finset (Fin 6)), X ∈ LU → a ≠ X → (∀ k, pt k ∈ X ↔ k ∈ S) →
              ¬ (ix ∈ S ∧ iy ∈ S) := by
            intro X S hX hneX hptX ⟨h1, h2⟩
            have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ X := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxa, hpx ▸ (hptX ix).mpr h1⟩
              · exact Finset.mem_inter.mpr ⟨hya, hpy ▸ (hptX iy).mpr h2⟩
            have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
              X (Finset.mem_erase.mp (Finset.mem_filter.mp hX).1).2 hneX
            have h2le : 2 ≤ (a ∩ X).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            omega
          have hno1 := hno T₁ {0, 1, 2} hT1_LU ha1 hptT1
          have hno2 := hno T₂ {0, 3, 4} hT2_LU ha2 hptT2
          have hno3 := hno T₃ {1, 3, 5} hT3_LU ha3 hptT3
          have hpair := fin6_three_triples_edges ix iy hixy hno1 hno2 hno3
          have hcases : a = l45 ∨ a = l23 ∨ a = l25 ∨ a = l14 ∨ a = l24 ∨ a = l05 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (hline_uq 4 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))
            · exact Or.inl (hline_uq 4 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))
            · exact Or.inr (Or.inl (hline_uq 2 3 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)))
            · exact Or.inr (Or.inl (hline_uq 2 3 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)))
            · exact Or.inr (Or.inr (Or.inl (hline_uq 2 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))))
            · exact Or.inr (Or.inr (Or.inl (hline_uq 2 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 1 4 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 1 4 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 2 4 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hline_uq 2 4 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hline_uq 0 5 (by decide) a haLU (hpx ▸ hxa) (hpy ▸ hya))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hline_uq 0 5 (by decide) a haLU (hpy ▸ hya) (hpx ▸ hxa))))))
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
          · dsimp only [cls, c1]; split_ifs
            · exact ⟨{T₁, l45}, by simp, by simp⟩
            · exact ⟨{l45, l23}, by simp, by simp⟩
          · dsimp only [cls, c1]; split_ifs
            · exact ⟨{l23}, by simp, by simp⟩
            · exact ⟨{l45, l23}, by simp, by simp⟩
          · dsimp only [cls, c2]; split_ifs
            · exact ⟨{T₂, l25}, by simp, by simp⟩
            · exact ⟨{l25, l14}, by simp, by simp⟩
          · dsimp only [cls, c2]; split_ifs
            · exact ⟨{l14}, by simp, by simp⟩
            · exact ⟨{l25, l14}, by simp, by simp⟩
          · dsimp only [cls, c3]; split_ifs
            · exact ⟨{T₃, l24}, by simp, by simp⟩
            · exact ⟨{l24, l05}, by simp, by simp⟩
          · dsimp only [cls, c3]; split_ifs
            · exact ⟨{l05}, by simp, by simp⟩
            · exact ⟨{l24, l05}, by simp, by simp⟩
  · intro C hC
    simp only [cls, List.mem_append] at hC
    rcases hC with (hC | hC) | hC
    · dsimp only [c1] at hC; split_ifs at hC with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl
        · intro x hx y hy hne; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hd | exact hd.symm
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · have hd2 := hp1.resolve_left hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl
        · intro x hx y hy hne; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hd2 | exact hd2.symm
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
    · dsimp only [c2] at hC; split_ifs at hC with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl
        · intro x hx y hy hne; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hd | exact hd.symm
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · have hd2 := hp2.resolve_left hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl
        · intro x hx y hy hne; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hd2 | exact hd2.symm
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
    · dsimp only [c3] at hC; split_ifs at hC with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl
        · intro x hx y hy hne; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hd | exact hd.symm
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
      · have hd2 := hp3.resolve_left hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; rcases hC with rfl | rfl
        · intro x hx y hy hne; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | exact hd2 | exact hd2.symm
        · intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim

/-- Complete analytic proof for `u = 6` and `7 ≤ |b|` covering all 10 linear spaces on 6 points. -/
theorem u6_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb7 : 7 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let b₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  have hsum := sum_choose_two_LU L b hlin hcov
  change ∑ a ∈ LU, (a ∩ U).card.choose 2 = U.card.choose 2 at hsum
  rw [hu6] at hsum
  have hsum15 : ∑ a ∈ LU, (a ∩ U).card.choose 2 = 15 := hsum
  -- Case 0: |LU| ≤ 7 (covers 1 hex, 1 quint, 4 triples K4 at once!)
  by_cases hLU7 : LU.card ≤ 7
  · let cls := LU.toList.map (fun a => ({a} : Finset (Finset (Fin n))))
    have hcls_len : cls.length = LU.card := by simp [cls]
    refine color_of_class_list L b hb hsize hlin hcov (by rw [hu6]; omega) cls (by omega) ?_ ?_ ?_
    · intro a haLU
      exact ⟨{a}, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr haLU, rfl⟩, Finset.mem_singleton_self a⟩
    · intro C hC
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hC
      intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
    · intro hlen_eq
      have hLU_eq7 : LU.card = 7 := by omega
      have hb_eq7 : b.card = 7 := by omega
      -- Since |LU| = 7, every a ∈ LU has (a ∩ U).card < 6 (if = 6 then choose 6 2 = 15 forces |LU| = 1!)
      have hlt6 : ∀ a ∈ LU, (a ∩ U).card < 6 := by
        intro a ha
        have hle6 : (a ∩ U).card ≤ 6 := hu6 ▸ Finset.card_le_card Finset.inter_subset_right
        by_contra hge
        have heq6 : (a ∩ U).card = 6 := by omega
        have hother : ∑ x ∈ LU.erase a, (x ∩ U).card.choose 2 = 0 := by
          have hadd := Finset.add_sum_erase LU (fun x => (x ∩ U).card.choose 2) ha
          rw [heq6] at hadd; omega
        have hle_er : (LU.erase a).card ≤ ∑ x ∈ LU.erase a, (x ∩ U).card.choose 2 := by
          calc (LU.erase a).card = ∑ _x ∈ LU.erase a, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun x hx => by
                have h2c : (2 : ℕ).choose 2 = 1 := rfl
                exact h2c ▸ Nat.choose_le_choose 2 (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        have her := Finset.card_erase_add_one ha
        omega
      have hall_nf : cls.countP (fun C => decide ((C.biUnion (fun a => a ∩ U)).card < U.card)) = 7 := by
        have hU6 : U.card = 6 := hu6
        rw [List.countP_eq_length.mpr (fun C hC => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hC
          have := hlt6 a (Finset.mem_toList.mp ha)
          simp only [Finset.singleton_biUnion, decide_eq_true_eq]; omega)]
        omega
      rw [hall_nf]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hb_eq7)
  -- Now |LU| ≥ 8: every line has |a ∩ U| ∈ {2, 3, 4}
  have hterm_ge1 : ∀ a ∈ LU, 1 ≤ (a ∩ U).card.choose 2 := fun a ha => by
    have h2c : (2 : ℕ).choose 2 = 1 := rfl
    exact h2c ▸ Nat.choose_le_choose 2 (Finset.mem_filter.mp ha).2
  have hsum_excess : ∑ a ∈ LU, ((a ∩ U).card.choose 2 - 1) + LU.card = 15 := by
    have h := Finset.sum_add_distrib (s := LU) (f := fun a => (a ∩ U).card.choose 2 - 1) (g := fun _ => 1)
    have hcongr : ∑ a ∈ LU, ((a ∩ U).card.choose 2 - 1 + 1) = ∑ a ∈ LU, (a ∩ U).card.choose 2 :=
      Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hterm_ge1 a ha)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h; omega
  have hle4 : ∀ a ∈ LU, (a ∩ U).card ≤ 4 := by
    intro a ha; by_contra hgt
    have h5 : 5 ≤ (a ∩ U).card := by omega
    have hch : 10 ≤ (a ∩ U).card.choose 2 := by
      have h5c : (5 : ℕ).choose 2 = 10 := rfl
      exact h5c ▸ Nat.choose_le_choose 2 h5
    have hle := Finset.single_le_sum (f := fun x => (x ∩ U).card.choose 2 - 1) (fun _ _ => Nat.zero_le _) ha
    omega
  let Q4 := LU.filter (fun a => (a ∩ U).card = 4)
  let T3 := LU.filter (fun a => (a ∩ U).card = 3)
  have hQ4_le1 : Q4.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a₁ h₁ a₂ h₂ => ?_
    by_contra hne
    have hsub1 : a₁ ∩ U ⊆ U := Finset.inter_subset_right
    have hsub2 : a₂ ∩ U ⊆ U := Finset.inter_subset_right
    have hu := Finset.card_union_add_card_inter (a₁ ∩ U) (a₂ ∩ U)
    have hule : ((a₁ ∩ U) ∪ (a₂ ∩ U)).card ≤ 6 := hu6 ▸ Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hc1 := (Finset.mem_filter.mp h₁).2
    have hc2 := (Finset.mem_filter.mp h₂).2
    have h2le : 2 ≤ (a₁ ∩ a₂).card := by
      have hsub : (a₁ ∩ U) ∩ (a₂ ∩ U) ⊆ a₁ ∩ a₂ := fun z hz =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
      exact (by omega : 2 ≤ ((a₁ ∩ U) ∩ (a₂ ∩ U)).card).trans (Finset.card_le_card hsub)
    have := hlin a₁ (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      a₂ (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2 hne
    omega
  -- Branch on Q4.card = 1 vs Q4.card = 0
  by_cases hQ4_1 : Q4.card = 1
  · exact u6_quad_colorable L b hb hsize hlin hcov hu6 hb7 hle4 hQ4_1
  · have hQ4_0 : Q4.card = 0 := by omega
    have hle3 : ∀ a ∈ LU, (a ∩ U).card ≤ 3 := by
      intro a ha
      have h4 := hle4 a ha
      have hne4 : (a ∩ U).card ≠ 4 := fun h => by
        have hm : a ∈ Q4 := Finset.mem_filter.mpr ⟨ha, h⟩
        rw [Finset.card_eq_zero.mp hQ4_0] at hm; exact Finset.notMem_empty _ hm
      omega
    have hT3_le3 : T3.card ≤ 3 := by
      have hge : 2 * T3.card ≤ ∑ a ∈ LU, ((a ∩ U).card.choose 2 - 1) := by
        calc 2 * T3.card = ∑ _a ∈ T3, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ T3, ((a ∩ U).card.choose 2 - 1) := Finset.sum_le_sum fun a ha => by
              rw [(Finset.mem_filter.mp ha).2]; decide
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      omega
    have hT3_cases : T3.card = 0 ∨ T3.card = 1 ∨ T3.card = 2 ∨ T3.card = 3 := by omega
    rcases hT3_cases with hT0 | hT1 | hT2 | hT3
    · have hall2 : ∀ a ∈ LU, (a ∩ U).card = 2 := by
        intro a ha
        have h2 := (Finset.mem_filter.mp ha).2; have h3 := hle3 a ha
        have hne3 : (a ∩ U).card ≠ 3 := fun h => by
          have hm : a ∈ T3 := Finset.mem_filter.mpr ⟨ha, h⟩
          rw [Finset.card_eq_zero.mp hT0] at hm; exact Finset.notMem_empty _ hm
        omega
      exact u6_k6_colorable L b hb hsize hlin hcov hu6 hb7 hall2
    · exact u6_one_triple_colorable L b hb hsize hlin hcov hu6 hb7 hle3 hT1
    · exact u6_two_triples_colorable L b hb hsize hlin hcov hu6 hb7 hle3 hT2
    · exact u6_three_triples_colorable L b hb hsize hlin hcov hu6 hb7 hle3 hT3

/-- Analytic proof for `u = 4` and `7 ≤ |b|` (`|L_U| ≤ choose 4 2 = 6 < |b|`). -/
theorem u4_colorable {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu4 : (Finset.univ \ b).card = 4)
    (hb7 : 7 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have hsum := sum_choose_two_LU L b hlin hcov
  change ∑ a ∈ LU, (a ∩ U).card.choose 2 = U.card.choose 2 at hsum
  rw [hu4] at hsum
  have hLU_le6 : LU.card ≤ 6 := by
    have h1 : LU.card ≤ ∑ a ∈ LU, (a ∩ U).card.choose 2 := by
      calc LU.card = ∑ _a ∈ LU, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun a ha => by
            have h2c : (2 : ℕ).choose 2 = 1 := rfl
            exact h2c ▸ Nat.choose_le_choose 2 (Finset.mem_filter.mp ha).2
    have h42 : Nat.choose 4 2 = 6 := rfl
    omega
  obtain ⟨eLU⟩ := Fintype.card_eq.mp (show Fintype.card ↥LU = Fintype.card (Fin LU.card) by
    rw [Fintype.card_coe, Fintype.card_fin])
  refine E19H3Near.color_of_small_outside (k := LU.card) L b hb hsize hlin hcov ∅
    (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun _ h => (Finset.notMem_empty _ h).elim) ?_ (by omega)
  refine ⟨fun A => eLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hne _ hcol => ?_⟩
  exact hne (Subtype.ext (congrArg (fun z : LU => z.1) (eLU.injective hcol)))

end E19H2Leaf

end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro L hsize hlin hcov _ _ _ hle9 _ ⟨b, hb, hb7⟩
  have hb9 : b.card ≤ 9 := hle9 b hb
  have hbu : b.card + (Finset.univ \ b).card = 13 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  by_cases hb9' : b.card = 9
  · exact E19H2Leaf.u4_colorable L b hb hsize hlin hcov (by omega) hb7
  · by_cases hb8' : b.card = 8
    · exact E19H2Leaf.u5_colorable L b hb hsize hlin hcov (by omega) hb7
    · exact E19H2Leaf.u6_colorable L b hb hsize hlin hcov (by omega) hb7
