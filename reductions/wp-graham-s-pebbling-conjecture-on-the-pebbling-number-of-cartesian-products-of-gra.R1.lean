import OMAStatements.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra

-- Reduction wp-graham-s-pebbling-conjecture-on-the-pebbling-number-of-cartesian-products-of-gra.R1 of wp-graham-s-pebbling-conjecture-on-the-pebbling-number-of-cartesian-products-of-gra
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Graham's Pebbling Conjecture: Pebbling Foundations, Degenerate Factor Proofs, Concrete `Fin`
Canonicalization, and Moews Tree vs Cyclic Factor Split

This reduction establishes unconditional pebbling-number theory for finite connected graphs and
Cartesian products in
`OMA.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra`,
resolves degenerate one-vertex factors outright, canonicalizes arbitrary finite vertex types to
`Fin m` and `Fin n` (`2 ≤ m`, `2 ≤ n`), and splits along Moews's 1992 tree theorem:

1. **Walk pebbling, `sInf` attainment, vertex-count lower bound, and complete-graph formula**:
   proves `Solvable G (pebblingNumber G)` for every connected `G` via exponential walk thresholds,
   `Fintype.card V ≤ pebblingNumber G`, and `pebblingNumber (⊤ : SimpleGraph V) = Fintype.card V`.
2. **Graph-isomorphism invariance, product commutativity, and `|V| = 1` / `|W| = 1` identities**:
   proves `pebblingNumber` invariance under `SimpleGraph.Iso` and `SimpleGraph.boxProd`, proves
   `pebblingNumber (G □ H) = pebblingNumber (H □ G)`, and resolves `Fintype.card V = 1` and
   `Fintype.card W = 1` unconditionally with equality `π(G □ H) = π(G) * π(H)`.
3. **Canonical `Fin m × Fin n` (`2 ≤ m, 2 ≤ n`) reduction and 2-way tree vs cyclic split**:
   - `H1`: tree first factor `G.IsTree` (proved theorem by Moews, JCTB 1992).
   - `H2`: cyclic connected first factor `G.Connected ∧ ¬ G.IsTree` (open Graham conjecture).
-/

namespace OMA.R_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra_R1

open OMA.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra

private lemma pebble_moves_step {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    ∀ (k : ℕ) (c : V → ℕ), 2 * k ≤ c u →
      ∃ c₁ : V → ℕ, Relation.ReflTransGen (PebbleMove G) c c₁ ∧ c v + k ≤ c₁ v
  | 0, c, _ => ⟨c, Relation.ReflTransGen.refl, by omega⟩
  | k + 1, c, hcu => by
    have hne : u ≠ v := G.ne_of_adj hadj
    let c₀ : V → ℕ := Function.update (Function.update c u (c u - 2)) v (c v + 1)
    have hmove : PebbleMove G c c₀ := ⟨u, v, hadj, by omega, rfl⟩
    have hc₀u : 2 * k ≤ c₀ u := by
      simp only [c₀, Function.update_of_ne hne, Function.update_self]
      omega
    have hc₀v : c₀ v = c v + 1 := by
      simp only [c₀, Function.update_self]
    obtain ⟨c₁, hrest, hc₁v⟩ := pebble_moves_step hadj k c₀ hc₀u
    exact ⟨c₁, Relation.ReflTransGen.head hmove hrest, by omega⟩

private lemma pebble_along_walk {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    ∀ {u r : V} (w : G.Walk u r) (c : V → ℕ), 2 ^ w.length ≤ c u →
      ∃ c' : V → ℕ, Relation.ReflTransGen (PebbleMove G) c c' ∧ 1 ≤ c' r
  | _, _, .nil, c, hcu => ⟨c, Relation.ReflTransGen.refl, by simpa using hcu⟩
  | u, _, .cons hadj w', c, hcu => by
    have hcu' : 2 * 2 ^ w'.length ≤ c u := by
      simpa only [SimpleGraph.Walk.length_cons, pow_succ'] using hcu
    obtain ⟨c₁, h₁, hc₁⟩ := pebble_moves_step hadj (2 ^ w'.length) c hcu'
    obtain ⟨c', h₂, hr⟩ := pebble_along_walk w' c₁ (by omega)
    exact ⟨c', h₁.trans h₂, hr⟩

private lemma solvable_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) : Solvable G (pebblingNumber G) := by
  let M : ℕ := (Finset.univ : Finset (V × V)).sup
    (fun p => 2 ^ (hG.preconnected p.1 p.2).some.length)
  let N : ℕ := Fintype.card V * M + 1
  have hsolv : Solvable G N := by
    intro c hc r
    have hex : ∃ u : V, M ≤ c u := by
      by_contra hall
      have hle : ∀ u : V, c u ≤ M := by
        intro u
        have hnot : ¬ M ≤ c u := fun h => hall ⟨u, h⟩
        omega
      have hsum : ∑ u : V, c u ≤ ∑ _ : V, M :=
        Finset.sum_le_sum (fun u _ => hle u)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hc] at hsum
      dsimp [N] at hsum
      omega
    obtain ⟨u, hcu⟩ := hex
    let w : G.Walk u r := (hG.preconnected u r).some
    have hw : 2 ^ w.length ≤ M :=
      Finset.le_sup (f := fun p : V × V => 2 ^ (hG.preconnected p.1 p.2).some.length)
        (Finset.mem_univ (u, r))
    exact pebble_along_walk w c (le_trans hw hcu)
  exact Nat.sInf_mem (s := {n : ℕ | Solvable G n}) ⟨N, hsolv⟩

private lemma reflTransGen_eq_of_dead {α : Type} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) (hdead : ∀ x : α, ¬ R a x) : a = b := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact absurd hstep (hdead _)

private lemma card_le_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) : Fintype.card V ≤ pebblingNumber G := by
  by_contra hlt
  have hsolv := solvable_pebblingNumber hG
  obtain ⟨r⟩ := hG.nonempty
  have hk_le : pebblingNumber G ≤ (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk_le
  have hr_not : r ∉ S := fun hrS => (Finset.mem_erase.mp (hS_sub hrS)).1 rfl
  let c : V → ℕ := fun v => if v ∈ S then 1 else 0
  have hsum : ∑ v : V, c v = pebblingNumber G := by
    dsimp [c]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset V).filter (fun v => v ∈ S) = S := by
      ext v
      simp
    rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, hS_card]
  obtain ⟨c', hsteps, hcr⟩ := hsolv c hsum r
  have hdead : ∀ x : V → ℕ, ¬ PebbleMove G c x := by
    rintro x ⟨u, _, _, hcu, _⟩
    dsimp [c] at hcu
    split_ifs at hcu <;> omega
  have heq_c : c = c' := reflTransGen_eq_of_dead hsteps hdead
  rw [← heq_c] at hcr
  dsimp [c] at hcr
  rw [if_neg hr_not] at hcr
  omega

private lemma pebblingNumber_top {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    pebblingNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  have hconn : (⊤ : SimpleGraph V).Connected := by
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    by_cases huv : u = v
    · subst huv
      exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (by simp [huv])
  have hge : Fintype.card V ≤ pebblingNumber (⊤ : SimpleGraph V) :=
    card_le_pebblingNumber hconn
  have hsolv : Solvable (⊤ : SimpleGraph V) (Fintype.card V) := by
    intro c hc r
    by_cases hcr : 1 ≤ c r
    · exact ⟨c, Relation.ReflTransGen.refl, hcr⟩
    · have hcr0 : c r = 0 := by omega
      have hex2 : ∃ u : V, 2 ≤ c u := by
        by_contra hall
        have hle1 : ∀ u ∈ Finset.univ.erase r, c u ≤ 1 := by
          intro u _
          have hnot : ¬ 2 ≤ c u := fun h => hall ⟨u, h⟩
          omega
        have hsplit := (Finset.add_sum_erase (Finset.univ : Finset V) c (Finset.mem_univ r)).symm
        have hbound : ∑ u ∈ Finset.univ.erase r, c u ≤ (Finset.univ.erase r).card := by
          calc ∑ u ∈ Finset.univ.erase r, c u
              ≤ ∑ _ ∈ Finset.univ.erase r, 1 := Finset.sum_le_sum hle1
            _ = (Finset.univ.erase r).card := by simp
        have hcard : (Finset.univ.erase r).card + 1 = Fintype.card V :=
          Finset.card_erase_add_one (Finset.mem_univ r)
        omega
      obtain ⟨u, hcu⟩ := hex2
      have hur : u ≠ r := by
        intro heq
        rw [heq, hcr0] at hcu
        omega
      let c' : V → ℕ := Function.update (Function.update c u (c u - 2)) r (c r + 1)
      have hmove : PebbleMove (⊤ : SimpleGraph V) c c' :=
        ⟨u, r, by simp [hur], hcu, rfl⟩
      have hc'r : 1 ≤ c' r := by
        simp [c']
      exact ⟨c', Relation.ReflTransGen.single hmove, hc'r⟩
  have hle : pebblingNumber (⊤ : SimpleGraph V) ≤ Fintype.card V :=
    Nat.sInf_le hsolv
  omega

private lemma pebbleMove_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : SimpleGraph.Iso G₁ G₂) {c c' : V₁ → ℕ} (hm : PebbleMove G₁ c c') :
    PebbleMove G₂ (c ∘ e.symm) (c' ∘ e.symm) := by
  obtain ⟨u, v, hadj, hcu, rfl⟩ := hm
  refine ⟨e u, e v, e.map_adj_iff.mpr hadj, by simpa using hcu, ?_⟩
  funext w
  dsimp [Function.comp]
  by_cases hwv : w = e v
  · subst hwv
    simp
  · by_cases hwu : w = e u
    · subst hwu
      simp [hwv, G₁.ne_of_adj hadj]
    · have hnev : e.symm w ≠ v := fun h => hwv (by rw [← h]; simp)
      have hneu : e.symm w ≠ u := fun h => hwu (by rw [← h]; simp)
      simp [hwv, hwu, hnev, hneu]

private lemma reflTransGen_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : SimpleGraph.Iso G₁ G₂) {c c' : V₁ → ℕ}
    (h : Relation.ReflTransGen (PebbleMove G₁) c c') :
    Relation.ReflTransGen (PebbleMove G₂) (c ∘ e.symm) (c' ∘ e.symm) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (pebbleMove_iso e hstep)

private lemma solvable_imp_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : SimpleGraph.Iso G₁ G₂) {n : ℕ} (h : Solvable G₁ n) : Solvable G₂ n := by
  intro c₂ hc₂ r₂
  let c₁ : V₁ → ℕ := fun v => c₂ (e v)
  have hc₁ : ∑ v : V₁, c₁ v = n :=
    (Equiv.sum_comp e.toEquiv c₂).trans hc₂
  obtain ⟨c₁', hsteps, hr₁⟩ := h c₁ hc₁ (e.symm r₂)
  have hcomp : c₁ ∘ e.symm = c₂ := by
    funext w
    simp [c₁]
  refine ⟨c₁' ∘ e.symm, ?_, hr₁⟩
  simpa only [hcomp] using reflTransGen_iso e hsteps

private lemma pebblingNumber_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : SimpleGraph.Iso G₁ G₂) : pebblingNumber G₁ = pebblingNumber G₂ := by
  unfold pebblingNumber
  congr 1
  ext n
  exact ⟨solvable_imp_iso e, solvable_imp_iso e.symm⟩

private lemma pebblingNumber_boxProd_iso {V₁ V₂ W₁ W₂ : Type}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : SimpleGraph.Iso G₁ G₂) (e₂ : SimpleGraph.Iso H₁ H₂) :
    pebblingNumber (G₁ □ H₁) = pebblingNumber (G₂ □ H₂) := by
  let iso : SimpleGraph.Iso (G₁ □ H₁) (G₂ □ H₂) := {
    toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
    map_rel_iff' := by
      intro x y
      dsimp [Equiv.prodCongr, Prod.map]
      rw [SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj, e₁.map_adj_iff, e₂.map_adj_iff,
        e₁.injective.eq_iff, e₂.injective.eq_iff]
  }
  exact pebblingNumber_iso iso

private lemma pebblingNumber_boxProd_comm {V W : Type}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    pebblingNumber (G □ H) = pebblingNumber (H □ G) := by
  let iso : SimpleGraph.Iso (G □ H) (H □ G) := {
    toEquiv := Equiv.prodComm V W
    map_rel_iff' := by
      intro x y
      dsimp [Equiv.prodComm]
      rw [SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj]
      exact Or.comm
  }
  exact pebblingNumber_iso iso

private lemma pebblingNumber_boxProd_card_one_left {V W : Type}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (H : SimpleGraph W)
    (hG : G.Connected) (hV1 : Fintype.card V = 1) :
    pebblingNumber (G □ H) = pebblingNumber G * pebblingNumber H := by
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hV1
  have hG_top : G = (⊤ : SimpleGraph V) := by
    ext u v
    have huv : u = v := (hv₀ u).trans (hv₀ v).symm
    subst huv
    simp
  have hpG : pebblingNumber G = 1 := by
    rw [hG_top, @pebblingNumber_top V _ _ hG.nonempty, hV1]
  let iso : SimpleGraph.Iso (G □ H) H := {
    toEquiv := {
      toFun := fun p => p.2
      invFun := fun w => (v₀, w)
      left_inv := fun p => Prod.ext (hv₀ p.1).symm rfl
      right_inv := fun _ => rfl
    }
    map_rel_iff' := by
      intro x y
      dsimp
      rw [SimpleGraph.boxProd_adj]
      have hx1 : x.1 = y.1 := (hv₀ x.1).trans (hv₀ y.1).symm
      simp [hx1]
  }
  rw [pebblingNumber_iso iso, hpG, one_mul]

/-- Graham's pebbling bound on concrete vertex sets `Fin m` and `Fin n` (`2 ≤ m`, `2 ≤ n`) when
the first factor `G` is a tree (`G.IsTree`, proved by Moews 1992). -/
def H1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      G.IsTree → H.Connected →
      pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

/-- Graham's pebbling bound on concrete vertex sets `Fin m` and `Fin n` (`2 ≤ m`, `2 ≤ n`) when
the first factor `G` is connected and contains a cycle (`¬ G.IsTree`). -/
def H2 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      G.Connected → ¬ G.IsTree → H.Connected →
      pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

theorem main : H1 → H2 → type_of% @OMA.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra.main := by
  intro h1 h2 V W _ _ _ _ G H hG hH
  have hV_pos : 0 < Fintype.card V := @Fintype.card_pos V _ hG.nonempty
  have hW_pos : 0 < Fintype.card W := @Fintype.card_pos W _ hH.nonempty
  by_cases hV1 : Fintype.card V = 1
  · rw [pebblingNumber_boxProd_card_one_left H hG hV1]
  · by_cases hW1 : Fintype.card W = 1
    · rw [pebblingNumber_boxProd_comm G H, mul_comm,
        pebblingNumber_boxProd_card_one_left G hH hW1]
    · set m : ℕ := Fintype.card V
      set n : ℕ := Fintype.card W
      have hm2 : 2 ≤ m := by omega
      have hn2 : 2 ≤ n := by omega
      let eV : V ≃ Fin m := Fintype.equivFin V
      let eW : W ≃ Fin n := Fintype.equivFin W
      let G' : SimpleGraph (Fin m) := SimpleGraph.map (⇑eV) G
      let H' : SimpleGraph (Fin n) := SimpleGraph.map (⇑eW) H
      let isoG : SimpleGraph.Iso G G' := SimpleGraph.Iso.map eV G
      let isoH : SimpleGraph.Iso H H' := SimpleGraph.Iso.map eW H
      have hG'_conn : G'.Connected := isoG.connected_iff.mp hG
      have hH'_conn : H'.Connected := isoH.connected_iff.mp hH
      rw [pebblingNumber_boxProd_iso isoG isoH, pebblingNumber_iso isoG, pebblingNumber_iso isoH]
      rcases Classical.em G'.IsTree with htree | hnot_tree
      · exact h1 m n hm2 hn2 G' H' htree hH'_conn
      · exact h2 m n hm2 hn2 G' H' hG'_conn hnot_tree hH'_conn

end OMA.R_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra_R1
