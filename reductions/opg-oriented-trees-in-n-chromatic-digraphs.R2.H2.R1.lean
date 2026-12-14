import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2

/-!
# Structural reduction of `opg-oriented-trees-in-n-chromatic-digraphs.R2.H2`

For all `k ≥ 4`, we establish three unconditional reductions for Burr's conjecture:

1. **Gallai–Hasse–Roy–Vitaver theorem (all directed paths)**: every digraph `D` with chromatic
   number at least `k` (hence at least `2k - 2`) contains a simple directed path on `k` vertices,
   discharging every oriented tree `T` of order `k` with `∀ x, outdeg_T(x) ≤ 1 ∧ indeg_T(x) ≤ 1`.
2. **All oriented stars `K_{1, k-1}`**: every digraph `D` with chromatic number at least `2k - 2`
   contains every oriented star of order `k` (pure out-stars, pure in-stars, and every mixed
   `(a, b)`-star with `a + b = k - 1`), via a three-way degree/degeneracy partition and greedy
   extension.
3. **Minimum-degree critical reduction**: any digraph `D` with chromatic number at least `2k - 2`
   contains an induced subdigraph `D'` with chromatic number at least `2k - 2` and minimum
   undirected degree at least `2k - 3`.

The remaining non-star, non-directed-path oriented trees of order `k ≥ 4` split into:
* `H1`: `k = 4` (non-monotone orientations of `P_4` in `6`-chromatic digraphs of minimum degree `≥ 5`).
* `H2`: `k ≥ 5` (non-star, non-directed-path oriented trees of order `k ≥ 5` in `(2k - 2)`-chromatic
  digraphs of minimum degree `≥ 2k - 3`).
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2
open SimpleGraph

/-! ### Part 1: General degeneracy, greedy extension, and minimum-degree subdigraph -/

/-- If every nonempty subset `S ⊆ A` has a vertex with at most `d` neighbours in `S`, then `G`
admits a proper `(d + 1)`-colouring on `A`. -/
private lemma coloring_on_of_degen {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A : Finset V)
    (h : ∀ S : Finset V, S ⊆ A → S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w := by
  have key : ∀ S : Finset V, S ⊆ A →
      ∃ c : V → Fin (d + 1), ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSA
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h S hSA hne
      have hsub : S.erase v ⊆ A := (Finset.erase_subset v S).trans hSA
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hsub
      have hex : ∃ k : Fin (d + 1), k ∉ (S.filter (fun w => G.Adj v w)).image c := by
        by_contra hk
        push Not at hk
        have h1 : (Finset.univ : Finset (Fin (d + 1))) ⊆ (S.filter (fun w => G.Adj v w)).image c :=
          fun k _ => hk k
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_image_le (s := S.filter (fun w => G.Adj v w)) (f := c)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw huw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj huw).symm
        rw [Function.update_self, Function.update_of_ne hwv]
        intro hkc
        exact hk (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, hkc.symm⟩)
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          intro hkc
          exact hk (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, hkc⟩)
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
  exact key A Finset.Subset.rfl

/-- If `G` admits a proper `m`-colouring on `A` and every vertex outside `A` has strictly fewer
than `m` neighbours in `G`, then `G` is `m`-colourable. -/
private lemma colorable_of_coloring_on_low_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V)
    (hcA : ∃ c : V → Fin m, ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w)
    (hlow : ∀ v ∉ A, (Finset.univ.filter (fun w => G.Adj v w)).card < m) :
    G.Colorable m := by
  have key : ∀ B : Finset V, A ⊆ B →
      ∃ c : V → Fin m, ∀ u ∈ B, ∀ w ∈ B, G.Adj u w → c u ≠ c w := by
    intro B hAB
    have hstep : ∀ n : ℕ, ∀ B : Finset V, A ⊆ B → (B \ A).card = n →
        ∃ c : V → Fin m, ∀ u ∈ B, ∀ w ∈ B, G.Adj u w → c u ≠ c w := by
      intro n
      induction n with
      | zero =>
        intro B hAB hcard
        have hBA : B = A := by
          ext x
          constructor
          · intro hx
            by_contra hxA
            have hmem : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
            have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
            omega
          · exact fun hx => hAB hx
        rwa [hBA]
      | succ n ih =>
        intro B hAB hcard
        have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hAB' : A ⊆ B.erase v := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxv => hvA (hxv ▸ hx), hAB hx⟩
        have hsdiff : (B.erase v) \ A = (B \ A).erase v := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          tauto
        have hcard' : ((B.erase v) \ A).card = n := by
          rw [hsdiff, Finset.card_erase_of_mem hv]
          omega
        obtain ⟨c, hc⟩ := ih (B.erase v) hAB' hcard'
        have hdeg : (B.filter (fun w => G.Adj v w)).card < m := by
          calc (B.filter (fun w => G.Adj v w)).card
              ≤ (Finset.univ.filter (fun w => G.Adj v w)).card :=
                Finset.card_le_card (fun w hw =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
            _ < m := hlow v hvA
        have hex : ∃ col : Fin m, col ∉ (B.filter (fun w => G.Adj v w)).image c := by
          by_contra hcol
          push Not at hcol
          have h1 : (Finset.univ : Finset (Fin m)) ⊆ (B.filter (fun w => G.Adj v w)).image c :=
            fun col _ => hcol col
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_image_le (s := B.filter (fun w => G.Adj v w)) (f := c)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          omega
        obtain ⟨col, hcol⟩ := hex
        refine ⟨Function.update c v col, ?_⟩
        intro u hu w hw huw
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := (G.ne_of_adj huw).symm
          rw [Function.update_self, Function.update_of_ne hwv]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, heq.symm⟩)
        · by_cases hwv : w = v
          · subst hwv
            rw [Function.update_self, Function.update_of_ne huv]
            intro heq
            exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, heq⟩)
          · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
            exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
    exact hstep (B \ A).card B hAB rfl
  obtain ⟨c, hc⟩ := key Finset.univ (Finset.subset_univ A)
  exact ⟨SimpleGraph.Coloring.mk c
    (fun {u w} huw => hc u (Finset.mem_univ _) w (Finset.mem_univ _) huw)⟩

/-- If every vertex in `A` has out-degree at most `d` in `D`, then `SimpleGraph.fromRel D.Adj`
admits a proper `(2 * d + 1)`-colouring on `A`. -/
private lemma coloring_on_of_outdeg_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (d : ℕ) (A : Finset V)
    (hout : ∀ v ∈ A, (A.filter (fun w => v ≠ w ∧ R v w)).card ≤ d) :
    ∃ c : V → Fin (2 * d + 1),
      ∀ u ∈ A, ∀ w ∈ A, (SimpleGraph.fromRel R).Adj u w → c u ≠ c w := by
  classical
  apply coloring_on_of_degen (SimpleGraph.fromRel R) (2 * d) A
  intro S hSA hS
  by_contra hall
  push Not at hall
  have hsplit : ∀ v, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      (S.filter (fun w => v ≠ w ∧ R v w)).card + (S.filter (fun w => w ≠ v ∧ R w v)).card := by
    intro v
    calc _ ≤ ((S.filter (fun w => v ≠ w ∧ R v w)) ∪ (S.filter (fun w => w ≠ v ∧ R w v))).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.fromRel_adj] at hw
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hw with ⟨hwS, hne, hr | hr⟩
          · exact Or.inl ⟨hwS, hne, hr⟩
          · exact Or.inr ⟨hwS, Ne.symm hne, hr⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hin : ∑ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card =
      ∑ w ∈ S, (S.filter (fun v => w ≠ v ∧ R w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_out : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ S.card * d := by
    have hle : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ d := by
      intro v hv
      calc (S.filter (fun w => v ≠ w ∧ R v w)).card
          ≤ (A.filter (fun w => v ≠ w ∧ R v w)).card :=
            Finset.card_le_card (fun w hw =>
              Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
        _ ≤ d := hout v (hSA hv)
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul S (fun v => (S.filter (fun w => v ≠ w ∧ R v w)).card) d hle
  have hsum_le : ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      2 * (S.card * d) := by
    calc _ ≤ ∑ v ∈ S, ((S.filter (fun w => v ≠ w ∧ R v w)).card +
            (S.filter (fun w => w ≠ v ∧ R w v)).card) := Finset.sum_le_sum (fun v _ => hsplit v)
      _ = _ := Finset.sum_add_distrib
      _ ≤ S.card * d + S.card * d := by rw [hin]; exact add_le_add hsum_out hsum_out
      _ = 2 * (S.card * d) := by ring
  have hsum_ge : S.card * (2 * d + 1) ≤
      ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum S
        (fun v => (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card)
        (2 * d + 1) (fun v hv => hall v hv)
  have hpos := hS.card_pos
  nlinarith

/-- Any finite digraph `D` with chromatic number at least `m` (`1 ≤ m`) admits an induced
subdigraph `D'` on a subtype `U` with chromatic number at least `m` and minimum undirected degree
at least `m - 1`. -/
private lemma exists_minDegree_subdigraph {V : Type} [Fintype V] (D : Digraph V) (m : ℕ)
    (hm : 1 ≤ m)
    (hχ : ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ (U : Finset V),
      let D' : Digraph ↥U := ⟨fun a b => D.Adj a.1 b.1⟩
      ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D'.Adj).chromaticNumber ∧
      ∀ v : ↥U, m - 1 ≤ ((SimpleGraph.fromRel D'.Adj).neighborSet v).ncard := by
  classical
  let G := SimpleGraph.fromRel D.Adj
  have ind_step : ∀ U : Finset V,
      ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1)).chromaticNumber →
      ∃ U' : Finset V, U' ⊆ U ∧
        ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel (fun a b : ↥U' => D.Adj a.1 b.1)).chromaticNumber ∧
        ∀ v : ↥U', m - 1 ≤
          ((SimpleGraph.fromRel (fun a b : ↥U' => D.Adj a.1 b.1)).neighborSet v).ncard := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hχU
      let GU : SimpleGraph ↥U := SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1)
      by_cases hall : ∀ v : ↥U, m - 1 ≤ (GU.neighborSet v).ncard
      · exact ⟨U, Finset.Subset.rfl, hχU, hall⟩
      · push Not at hall
        obtain ⟨v0, hv0⟩ := hall
        let U1 := U.erase v0.1
        let GU1 : SimpleGraph ↥U1 := SimpleGraph.fromRel (fun a b : ↥U1 => D.Adj a.1 b.1)
        have hχU1 : ((m : ℕ) : ℕ∞) ≤ GU1.chromaticNumber := by
          by_contra hlt
          push Not at hlt
          have hle : GU1.chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := by
            cases hcn : GU1.chromaticNumber with
            | top => rw [hcn] at hlt; exact absurd hlt (not_lt.mpr le_top)
            | coe c =>
              rw [hcn] at hlt
              have hc : c < m := by exact_mod_cast hlt
              exact_mod_cast (show c ≤ m - 1 by omega)
          have hcol1 : GU1.Colorable (m - 1) := by
            have hle' : GU1.chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := hle
            exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle'
          obtain ⟨c1⟩ := hcol1
          -- Extend `c1` to `v0` using the fact that `v0` has `< m - 1` neighbours in `GU`.
          let N0 : Finset ↥U := GU.neighborFinset v0
          have hN0_card : N0.card < m - 1 := by
            rw [← Set.ncard_coe_finset, coe_neighborFinset]
            exact hv0
          let c_ext : ↥U → Fin (m - 1) := fun w =>
            if hw : w.1 = v0.1 then ⟨0, by omega⟩
            else c1 ⟨w.1, Finset.mem_erase.mpr ⟨hw, w.2⟩⟩
          have hex : ∃ col : Fin (m - 1), col ∉ N0.image c_ext := by
            by_contra hno
            push Not at hno
            have h1 : (Finset.univ : Finset (Fin (m - 1))) ⊆ N0.image c_ext := fun k _ => hno k
            have h2 := Finset.card_le_card h1
            have h3 := Finset.card_image_le (s := N0) (f := c_ext)
            simp only [Finset.card_univ, Fintype.card_fin] at h2
            omega
          obtain ⟨col, hcol⟩ := hex
          have hcolU : GU.Colorable (m - 1) := by
            refine ⟨SimpleGraph.Coloring.mk (Function.update c_ext v0 col) ?_⟩
            intro a b hab
            by_cases ha : a = v0
            · subst ha
              have hba : b ≠ a := (GU.ne_of_adj hab).symm
              rw [Function.update_self, Function.update_of_ne hba]
              intro heq
              exact hcol (Finset.mem_image.mpr ⟨b, (mem_neighborFinset GU a b).mpr hab, heq.symm⟩)
            · by_cases hb : b = v0
              · subst hb
                rw [Function.update_self, Function.update_of_ne ha]
                intro heq
                exact hcol (Finset.mem_image.mpr ⟨a, (mem_neighborFinset GU b a).mpr hab.symm, heq⟩)
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                have ha1 : a.1 ≠ v0.1 := fun h => ha (Subtype.ext h)
                have hb1 : b.1 ≠ v0.1 := fun h => hb (Subtype.ext h)
                dsimp [c_ext]
                rw [dif_neg ha1, dif_neg hb1]
                apply c1.valid
                rcases hab with ⟨hne, hadj⟩
                refine ⟨fun h => hne (Subtype.ext (congrArg (fun z : ↥U1 => z.1) h)), hadj⟩
          have hleU := le_trans hχU hcolU.chromaticNumber_le
          have hnat : m ≤ m - 1 := by exact_mod_cast hleU
          omega
        obtain ⟨U', hU'sub, hχ', hdeg'⟩ := ih U1 (Finset.erase_ssubset v0.2) hχU1
        exact ⟨U', hU'sub.trans (Finset.erase_subset v0.1 U), hχ', hdeg'⟩
  -- Transfer `hχ` from `V` to `Finset.univ : Finset V`.
  have hχ_univ : ((m : ℕ) : ℕ∞) ≤
      (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber := by
    by_contra hlt
    push Not at hlt
    have hle : (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber ≤
        ((m - 1 : ℕ) : ℕ∞) := by
      cases hcn : (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber with
      | top => rw [hcn] at hlt; exact absurd hlt (not_lt.mpr le_top)
      | coe c =>
        rw [hcn] at hlt
        have hc : c < m := by exact_mod_cast hlt
        exact_mod_cast (show c ≤ m - 1 by omega)
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    have hcolG : (SimpleGraph.fromRel D.Adj).Colorable (m - 1) := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) ?_⟩
      intro a b hab
      apply c.valid
      rcases hab with ⟨hne, h⟩
      exact ⟨fun h' => hne (congrArg Subtype.val h'), h⟩
    have hnat : m ≤ m - 1 := by exact_mod_cast le_trans hχ hcolG.chromaticNumber_le
    omega
  obtain ⟨U', -, hχ', hdeg'⟩ := ind_step Finset.univ hχ_univ
  exact ⟨U', hχ', hdeg'⟩

/-! ### Part 2: All oriented stars `K_{1, k-1}` -/

/-- In an oriented star with center `r`, every arc of `T` is incident to `r`. -/
private lemma star_arc_incident_center {k : ℕ} {T : Digraph (Fin k)}
    (hT : IsOrientedTree T) (r : Fin k)
    (hstar : ∀ x : Fin k, x ≠ r → T.Adj r x ∨ T.Adj x r) :
    ∀ a b : Fin k, T.Adj a b → a = r ∨ b = r := by
  intro a b hab
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨har, hbr⟩
  have hne_ab : a ≠ b := by
    rintro rfl
    exact hT.1 a a hab hab
  let GT := SimpleGraph.fromRel T.Adj
  have hra : GT.Adj r a := ⟨har.symm, hstar a har⟩
  have hrb : GT.Adj r b := ⟨hbr.symm, hstar b hbr⟩
  have hab' : GT.Adj a b := ⟨hne_ab, Or.inl hab⟩
  let p1 : GT.Walk r b := Walk.cons hrb Walk.nil
  let p2 : GT.Walk r b := Walk.cons hra (Walk.cons hab' Walk.nil)
  have hp1 : p1.IsPath := by
    rw [Walk.isPath_def]
    simp [p1, hbr.symm]
  have hp2 : p2.IsPath := by
    rw [Walk.isPath_def]
    simp [p2, har.symm, hbr.symm, hne_ab]
  obtain ⟨p, -, huniq⟩ := hT.2.existsUnique_path r b
  have heq : p1 = p2 := (huniq p1 hp1).trans (huniq p2 hp2).symm
  have hlen := congrArg Walk.length heq
  simp [p1, p2] at hlen

/-- Every digraph `D` with chromatic number at least `2k - 2` (`2 ≤ k`) contains every oriented
star of order `k` (out-star, in-star, or any mixed `(a, b)`-star). -/
lemma contains_oriented_star {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (hχ : ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (hT : IsOrientedTree T)
    (hstar : ∃ r : Fin k, ∀ x : Fin k, x ≠ r → T.Adj r x ∨ T.Adj x r) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨r, hr⟩ := hstar
  let O_T : Finset (Fin k) := Finset.univ.filter (fun x => T.Adj r x)
  let I_T : Finset (Fin k) := Finset.univ.filter (fun x => T.Adj x r)
  have hdisj_T : Disjoint O_T I_T := by
    rw [Finset.disjoint_left]
    intro x hxO hxI
    exact hT.1 r x (Finset.mem_filter.mp hxO).2 (Finset.mem_filter.mp hxI).2
  have hunion_T : O_T ∪ I_T = Finset.univ.erase r := by
    ext x
    simp only [O_T, I_T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h) hx
      · rw [hx] at h; exact hT.1 r r h h
      · rw [hx] at h; exact hT.1 r r h h
    · exact hr x
  set a := O_T.card with ha_def
  set b := I_T.card with hb_def
  have hab_sum : a + b = k - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj_T
    rw [hunion_T, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Fintype.card_fin] at h1
    omega
  by_contra hno
  -- Every vertex `v` fails at least one of the three Hall-type degree conditions.
  have hdeg_fail : ∀ v : V,
      (Finset.univ.filter (fun w => v ≠ w ∧ D.Adj v w)).card < a ∨
      (Finset.univ.filter (fun w => w ≠ v ∧ D.Adj w v)).card < b ∨
      (Finset.univ.filter (fun w => (SimpleGraph.fromRel D.Adj).Adj v w)).card < k - 1 := by
    intro v
    by_contra hok
    push Not at hok
    rcases hok with ⟨hout, hin, htot⟩
    let Np : Finset V := Finset.univ.filter (fun w => v ≠ w ∧ D.Adj v w)
    let Nm : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ D.Adj w v)
    have htot_eq : Np ∪ Nm = Finset.univ.filter (fun w => (SimpleGraph.fromRel D.Adj).Adj v w) := by
      ext w
      simp only [Np, Nm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.fromRel_adj]
      tauto
    have hPQ : ∃ P Q : Finset V, P ⊆ Np ∧ Q ⊆ Nm ∧ P.card = a ∧ Q.card = b ∧ Disjoint P Q := by
      let SO := Np \ Nm
      by_cases hSO : a ≤ SO.card
      · obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hSO
        obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hin
        refine ⟨P, Q, hPsub.trans Finset.sdiff_subset, hQsub, hPcard, hQcard, ?_⟩
        rw [Finset.disjoint_left]
        intro w hwP hwQ
        exact (Finset.mem_sdiff.mp (hPsub hwP)).2 (hQsub hwQ)
      · have hBoth : a - SO.card ≤ (Np ∩ Nm).card := by
          have hpart : SO.card + (Np ∩ Nm).card = Np.card := Finset.card_sdiff_add_card_inter Np Nm
          have hout' : a ≤ Np.card := hout
          omega
        obtain ⟨Bsub, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hBoth
        let P := SO ∪ Bsub
        have hSO_B_disj : Disjoint SO Bsub := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp (hBsub hw2)).2
        have hPcard : P.card = a := by
          rw [Finset.card_union_of_disjoint hSO_B_disj, hBcard]
          omega
        have hPsub : P ⊆ Np := by
          intro w hw
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · exact (Finset.mem_sdiff.mp hw1).1
          · exact (Finset.mem_inter.mp (hBsub hw2)).1
        have hNm_rem : b ≤ (Nm \ P).card := by
          have hdisj : Disjoint P (Nm \ P) := Finset.disjoint_sdiff
          have hsub : Np ∪ Nm ⊆ P ∪ (Nm \ P) ∪ (Np \ P) := by
            intro w hw
            by_cases hwP : w ∈ P
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwP)
            · rcases Finset.mem_union.mp hw with hw1 | hw2
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw1, hwP⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw2, hwP⟩))
          have hNp_sdiff : Np \ P ⊆ Nm \ P := by
            intro w hw
            have hwNp := (Finset.mem_sdiff.mp hw).1
            have hwP := (Finset.mem_sdiff.mp hw).2
            refine Finset.mem_sdiff.mpr ⟨?_, hwP⟩
            by_contra hwNm
            exact hwP (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwNp, hwNm⟩))
          have hcov : Np ∪ Nm ⊆ P ∪ (Nm \ P) := by
            intro w hw
            by_cases hwP : w ∈ P
            · exact Finset.mem_union_left _ hwP
            · rcases Finset.mem_union.mp hw with hw1 | hw2
              · exact Finset.mem_union_right _ (hNp_sdiff (Finset.mem_sdiff.mpr ⟨hw1, hwP⟩))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw2, hwP⟩)
          have hcard_le := Finset.card_le_card hcov
          rw [htot_eq, Finset.card_union_of_disjoint hdisj, hPcard] at hcard_le
          omega
        obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hNm_rem
        refine ⟨P, Q, hPsub, hQsub.trans Finset.sdiff_subset, hPcard, hQcard, ?_⟩
        rw [Finset.disjoint_left]
        intro w hwP hwQ
        exact (Finset.mem_sdiff.mp (hQsub hwQ)).2 hwP
    obtain ⟨P, Q, hPsub, hQsub, hPcard, hQcard, hPQ_disj⟩ := hPQ
    have hv_not_P : v ∉ P := fun hvP => (Finset.mem_filter.mp (hPsub hvP)).2.1 rfl
    have hv_not_Q : v ∉ Q := fun hvQ => (Finset.mem_filter.mp (hQsub hvQ)).2.1 rfl
    have heO : Nonempty (↥O_T ≃ ↥P) := by
      rw [← Fintype.card_eq]
      simp [Fintype.card_coe, hPcard, ha_def]
    have heI : Nonempty (↥I_T ≃ ↥Q) := by
      rw [← Fintype.card_eq]
      simp [Fintype.card_coe, hQcard, hb_def]
    obtain ⟨eO⟩ := heO
    obtain ⟨eI⟩ := heI
    let f : Fin k → V := fun x =>
      if hxO : x ∈ O_T then (eO ⟨x, hxO⟩).1
      else if hxI : x ∈ I_T then (eI ⟨x, hxI⟩).1
      else v
    apply hno
    refine ⟨f, ?_, ?_⟩
    · intro x y hxy
      dsimp [f] at hxy
      by_cases hxO : x ∈ O_T <;> by_cases hyO : y ∈ O_T
      · rw [dif_pos hxO, dif_pos hyO] at hxy
        exact congrArg Subtype.val (eO.injective (Subtype.ext hxy))
      · by_cases hyI : y ∈ I_T
        · rw [dif_pos hxO, dif_neg hyO, dif_pos hyI] at hxy
          exact absurd (hxy ▸ (eI ⟨y, hyI⟩).2) (Finset.disjoint_left.mp hPQ_disj (eO ⟨x, hxO⟩).2)
        · rw [dif_pos hxO, dif_neg hyO, dif_neg hyI] at hxy
          exact absurd (hxy ▸ (eO ⟨x, hxO⟩).2) hv_not_P
      · by_cases hxI : x ∈ I_T
        · rw [dif_neg hxO, dif_pos hxI, dif_pos hyO] at hxy
          exact absurd (hxy.symm ▸ (eI ⟨x, hxI⟩).2) (Finset.disjoint_left.mp hPQ_disj (eO ⟨y, hyO⟩).2)
        · rw [dif_neg hxO, dif_neg hxI, dif_pos hyO] at hxy
          exact absurd (hxy.symm ▸ (eO ⟨y, hyO⟩).2) hv_not_P
      · by_cases hxI : x ∈ I_T <;> by_cases hyI : y ∈ I_T
        · rw [dif_neg hxO, dif_pos hxI, dif_neg hyO, dif_pos hyI] at hxy
          exact congrArg Subtype.val (eI.injective (Subtype.ext hxy))
        · rw [dif_neg hxO, dif_pos hxI, dif_neg hyO, dif_neg hyI] at hxy
          exact absurd (hxy ▸ (eI ⟨x, hxI⟩).2) hv_not_Q
        · rw [dif_neg hxO, dif_neg hxI, dif_neg hyO, dif_pos hyI] at hxy
          exact absurd (hxy.symm ▸ (eI ⟨y, hyI⟩).2) hv_not_Q
        · have hxr : x = r := by
            by_contra hne
            have hmem : x ∈ O_T ∪ I_T := by
              rw [hunion_T]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact hxO h1
            · exact hxI h2
          have hyr : y = r := by
            by_contra hne
            have hmem : y ∈ O_T ∪ I_T := by
              rw [hunion_T]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact hyO h1
            · exact hyI h2
          exact hxr.trans hyr.symm
    · intro x y hxy
      rcases star_arc_incident_center hT r hr x y hxy with rfl | rfl
      · have hrO : x ∉ O_T := fun h => hT.1 x x (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h).2
        have hrI : x ∉ I_T := fun h => hT.1 x x (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h).2
        have hyO : y ∈ O_T := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
        have hfx : f x = v := by simp [f, hrO, hrI]
        have hfy : f y = (eO ⟨y, hyO⟩).1 := by simp [f, hyO]
        rw [hfx, hfy]
        exact (Finset.mem_filter.mp (hPsub (eO ⟨y, hyO⟩).2)).2.2
      · have hrO : y ∉ O_T := fun h => hT.1 y y (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h).2
        have hrI : y ∉ I_T := fun h => hT.1 y y (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h).2
        have hxI : x ∈ I_T := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
        have hxO : x ∉ O_T := fun h => Finset.disjoint_left.mp hdisj_T h hxI
        have hfx : f x = (eI ⟨x, hxI⟩).1 := by simp [f, hxO, hxI]
        have hfy : f y = v := by simp [f, hrO, hrI]
        rw [hfx, hfy]
        exact (Finset.mem_filter.mp (hQsub (eI ⟨x, hxI⟩).2)).2.2
  -- Three-way partition: `V₁` (low out-degree), `V₂` (low in-degree), `V \ (V₁ ∪ V₂)` (low total degree).
  let V1 : Finset V := Finset.univ.filter (fun v =>
    (Finset.univ.filter (fun w => v ≠ w ∧ D.Adj v w)).card < a)
  let V2 : Finset V := (Finset.univ \ V1).filter (fun v =>
    (Finset.univ.filter (fun w => w ≠ v ∧ D.Adj w v)).card < b)
  have hlow : ∀ v ∉ V1 ∪ V2,
      (Finset.univ.filter (fun w => (SimpleGraph.fromRel D.Adj).Adj v w)).card < 2 * k - 3 := by
    intro v hv
    have hv1 : v ∉ V1 := fun h => hv (Finset.mem_union_left _ h)
    have hv2 : v ∉ V2 := fun h => hv (Finset.mem_union_right _ h)
    have hge1 : a ≤ (Finset.univ.filter (fun w => v ≠ w ∧ D.Adj v w)).card := by
      by_contra hlt
      exact hv1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    have hge2 : b ≤ (Finset.univ.filter (fun w => w ≠ v ∧ D.Adj w v)).card := by
      by_contra hlt
      exact hv2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv1⟩, by omega⟩)
    rcases hdeg_fail v with h1 | h2 | h3
    · omega
    · omega
    · omega
  have hcolA : ∃ c : V → Fin (2 * k - 3),
      ∀ u ∈ V1 ∪ V2, ∀ w ∈ V1 ∪ V2, (SimpleGraph.fromRel D.Adj).Adj u w → c u ≠ c w := by
    by_cases ha0 : a = 0
    · have hV1_empty : V1 = ∅ := by
        ext v; simp [V1, ha0]
      have hb_eq : b = k - 1 := by omega
      have hV2_in : ∀ v ∈ V2, (V2.filter (fun w => v ≠ w ∧ D.Adj w v)).card ≤ k - 2 := by
        intro v hv
        have hlt := (Finset.mem_filter.mp hv).2
        calc (V2.filter (fun w => v ≠ w ∧ D.Adj w v)).card
            ≤ (Finset.univ.filter (fun w => w ≠ v ∧ D.Adj w v)).card :=
              Finset.card_le_card (fun w hw => by
                simp only [Finset.mem_filter] at hw ⊢
                exact ⟨Finset.mem_univ w, Ne.symm hw.2.1, hw.2.2⟩)
          _ ≤ k - 2 := by omega
      obtain ⟨c, hc⟩ := coloring_on_of_outdeg_le (fun x y => D.Adj y x) (k - 2) V2 hV2_in
      refine ⟨fun v => ⟨(c v).1, by have := (c v).2; omega⟩, ?_⟩
      intro u hu w hw huw
      rw [hV1_empty, Finset.empty_union] at hu hw
      intro heq
      have hval : (c u).1 = (c w).1 := congrArg (fun z : Fin (2 * k - 3) => z.1) heq
      have hrev : (SimpleGraph.fromRel (fun x y => D.Adj y x)).Adj u w := by
        rcases huw with ⟨hne, h1 | h2⟩
        · exact ⟨hne, Or.inr h1⟩
        · exact ⟨hne, Or.inl h2⟩
      exact hc u hu w hw hrev (Fin.ext hval)
    · by_cases hb0 : b = 0
      · have hV2_empty : V2 = ∅ := by
          ext v; simp [V2, hb0]
        have ha_eq : a = k - 1 := by omega
        have hV1_out : ∀ v ∈ V1, (V1.filter (fun w => v ≠ w ∧ D.Adj v w)).card ≤ k - 2 := by
          intro v hv
          have hlt := (Finset.mem_filter.mp hv).2
          calc (V1.filter (fun w => v ≠ w ∧ D.Adj v w)).card
              ≤ (Finset.univ.filter (fun w => v ≠ w ∧ D.Adj v w)).card :=
                Finset.card_le_card (fun w hw =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
            _ ≤ k - 2 := by omega
        obtain ⟨c, hc⟩ := coloring_on_of_outdeg_le D.Adj (k - 2) V1 hV1_out
        refine ⟨fun v => ⟨(c v).1, by have := (c v).2; omega⟩, ?_⟩
        intro u hu w hw huw
        rw [hV2_empty, Finset.union_empty] at hu hw
        intro heq
        exact hc u hu w hw huw (Fin.ext (congrArg (fun z : Fin (2 * k - 3) => z.1) heq))
      · have hV1_out : ∀ v ∈ V1, (V1.filter (fun w => v ≠ w ∧ D.Adj v w)).card ≤ a - 1 := by
          intro v hv
          have hlt := (Finset.mem_filter.mp hv).2
          calc (V1.filter (fun w => v ≠ w ∧ D.Adj v w)).card
              ≤ (Finset.univ.filter (fun w => v ≠ w ∧ D.Adj v w)).card :=
                Finset.card_le_card (fun w hw =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
            _ ≤ a - 1 := by omega
        have hV2_in : ∀ v ∈ V2, (V2.filter (fun w => v ≠ w ∧ D.Adj w v)).card ≤ b - 1 := by
          intro v hv
          have hlt := (Finset.mem_filter.mp hv).2
          calc (V2.filter (fun w => v ≠ w ∧ D.Adj w v)).card
              ≤ (Finset.univ.filter (fun w => w ≠ v ∧ D.Adj w v)).card :=
                Finset.card_le_card (fun w hw => by
                  simp only [Finset.mem_filter] at hw ⊢
                  exact ⟨Finset.mem_univ w, Ne.symm hw.2.1, hw.2.2⟩)
            _ ≤ b - 1 := by omega
        obtain ⟨c1, hc1⟩ := coloring_on_of_outdeg_le D.Adj (a - 1) V1 hV1_out
        obtain ⟨c2, hc2⟩ := coloring_on_of_outdeg_le (fun x y => D.Adj y x) (b - 1) V2 hV2_in
        refine ⟨fun v =>
          if v ∈ V1 then ⟨(c1 v).1, by have := (c1 v).2; omega⟩
          else ⟨(2 * (a - 1) + 1) + (c2 v).1, by have := (c2 v).2; omega⟩, ?_⟩
        intro u hu w hw huw
        by_cases hu1 : u ∈ V1 <;> by_cases hw1 : w ∈ V1
        · simp only [if_pos hu1, if_pos hw1]
          intro heq
          exact hc1 u hu1 w hw1 huw (Fin.ext (congrArg (fun z : Fin (2 * k - 3) => z.1) heq))
        · simp only [if_pos hu1, if_neg hw1]
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          have := (c1 u).2
          omega
        · simp only [if_neg hu1, if_pos hw1]
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          have := (c1 w).2
          omega
        · simp only [if_neg hu1, if_neg hw1]
          have hu2 : u ∈ V2 := by
            rcases Finset.mem_union.mp hu with h | h
            · exact absurd h hu1
            · exact h
          have hw2 : w ∈ V2 := by
            rcases Finset.mem_union.mp hw with h | h
            · exact absurd h hw1
            · exact h
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          have hrev : (SimpleGraph.fromRel (fun x y => D.Adj y x)).Adj u w := by
            rcases huw with ⟨hne, h1 | h2⟩
            · exact ⟨hne, Or.inr h1⟩
            · exact ⟨hne, Or.inl h2⟩
          exact hc2 u hu2 w hw2 hrev (Fin.ext (by omega))
  have hcol := colorable_of_coloring_on_low_deg (SimpleGraph.fromRel D.Adj) (2 * k - 3)
    (V1 ∪ V2) hcolA hlow
  have hle := le_trans hχ hcol.chromaticNumber_le
  have hnat : 2 * k - 2 ≤ 2 * k - 3 := by exact_mod_cast hle
  omega

/-! ### Part 3: Gallai–Hasse–Roy–Vitaver theorem (all directed paths) -/

/-- Adding a single arc `(u, v)` to a relation `R`: any `TransGen` path either avoids `(u, v)`
or passes through `u` and `v` via `ReflTransGen R`. -/
private lemma transGen_insert_arc {V : Type} (R : V → V → Prop) (u v : V) :
    ∀ a b : V, Relation.TransGen (fun x y => R x y ∨ (x = u ∧ y = v)) a b →
      Relation.TransGen R a b ∨ (Relation.ReflTransGen R a u ∧ Relation.ReflTransGen R v b) := by
  intro a b hab
  induction hab with
  | single h =>
    rcases h with hR | ⟨rfl, rfl⟩
    · exact Or.inl (Relation.TransGen.single hR)
    · exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    rcases ih with hR | ⟨h1, h2⟩
    · rcases hstep with hR2 | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.tail hR hR2)
      · exact Or.inr ⟨hR.to_reflTransGen, Relation.ReflTransGen.refl⟩
    · rcases hstep with hR2 | ⟨_, rfl⟩
      · exact Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hR2⟩
      · exact Or.inr ⟨h1, Relation.ReflTransGen.refl⟩

/-- **Gallai–Hasse–Roy–Vitaver theorem**: every finite digraph `D` with chromatic number at least
`k` (`2 ≤ k`) contains a simple directed path on `k` vertices. -/
lemma exists_dirPath_of_chromaticNumber {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V]
    (D : Digraph V) (hχ : ((k : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ g : Fin k → V, Function.Injective g ∧
      ∀ (i : ℕ) (hi : i + 1 < k), D.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
  classical
  by_contra hno
  let Darcs : Finset (V × V) := Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ D.Adj p.1 p.2)
  let IsAcyclic : Finset (V × V) → Prop :=
    fun E => ∀ v : V, ¬ Relation.TransGen (fun x y => (x, y) ∈ E) v v
  let Good : Finset (Finset (V × V)) := Darcs.powerset.filter (fun E => IsAcyclic E)
  have hempty : (∅ : Finset (V × V)) ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro v hv
    cases hv with
    | single h => simp at h
    | tail _ h => simp at h
  obtain ⟨E, hE_mem, hE_max⟩ := Finset.exists_max_image Good Finset.card ⟨∅, hempty⟩
  have hE_sub : E ⊆ Darcs := Finset.mem_powerset.mp (Finset.mem_filter.mp hE_mem).1
  have hE_acyc : IsAcyclic E := (Finset.mem_filter.mp hE_mem).2
  -- Every chain in `E` has distinct vertices, hence strictly fewer than `k` vertices.
  have hchain_inj : ∀ {m : ℕ} (p : Fin m → V),
      (∀ (i : ℕ) (hi : i + 1 < m), (p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) ∈ E) →
      Function.Injective p := by
    intro m p hp i j hij
    have hreach : ∀ (a b : ℕ) (hab : a < b) (hb : b < m),
        Relation.TransGen (fun x y => (x, y) ∈ E) (p ⟨a, by omega⟩) (p ⟨b, hb⟩) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases heq : a = b
        · subst heq
          exact Relation.TransGen.single (hp a hb)
        · exact Relation.TransGen.tail (ih (by omega) (by omega)) (hp b hb)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have htr := hreach i.1 j.1 hlt j.2
      rw [show (⟨i.1, _⟩ : Fin m) = i from Fin.ext rfl,
          show (⟨j.1, _⟩ : Fin m) = j from Fin.ext rfl, hij] at htr
      exact hE_acyc (p j) htr
    · have htr := hreach j.1 i.1 hgt i.2
      rw [show (⟨j.1, _⟩ : Fin m) = j from Fin.ext rfl,
          show (⟨i.1, _⟩ : Fin m) = i from Fin.ext rfl, hij] at htr
      exact hE_acyc (p j) htr
  have hchain_lt : ∀ {m : ℕ} (p : Fin (m + 1) → V),
      (∀ (i : ℕ) (hi : i + 1 < m + 1), (p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) ∈ E) →
      m < k - 1 := by
    intro m p hp
    by_contra hge
    have hkm : k ≤ m + 1 := by omega
    let g : Fin k → V := fun i => p ⟨i.1, by omega⟩
    apply hno
    refine ⟨g, ?_, ?_⟩
    · intro i j hij
      have := hchain_inj p hp hij
      exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.1) this)
    · intro i hi
      have hmem : (p ⟨i, by omega⟩, p ⟨i + 1, by omega⟩) ∈ E := hp i (by omega)
      exact (Finset.mem_filter.mp (hE_sub hmem)).2.2
  -- Define `col v` as the maximum length of an `E`-chain ending at `v`.
  let Chains (v : V) : Finset ℕ :=
    (Finset.range (k - 1)).filter (fun m =>
      ∃ p : Fin (m + 1) → V, p ⟨m, Nat.lt_succ_self m⟩ = v ∧
        ∀ (i : ℕ) (hi : i + 1 < m + 1), (p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) ∈ E)
  have hChains_ne : ∀ v : V, (Chains v).Nonempty := by
    intro v
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact ⟨fun _ => v, rfl, fun i hi => by omega⟩
  let colNat (v : V) : ℕ := (Chains v).max' (hChains_ne v)
  have hcol_lt : ∀ v : V, colNat v < k - 1 := fun v =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (Chains v) (hChains_ne v))).1
  have hcol_step : ∀ u v : V, (u, v) ∈ E → colNat u < colNat v := by
    intro u v huv
    have hmem_u := Finset.max'_mem (Chains u) (hChains_ne u)
    obtain ⟨p, hpu, hp⟩ := (Finset.mem_filter.mp hmem_u).2
    let m := (Chains u).max' (hChains_ne u)
    let q : Fin (m + 1 + 1) → V := fun i =>
      if hi : i.1 < m + 1 then p ⟨i.1, hi⟩ else v
    have hq_end : q ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = v := by
      simp [q]
    have hq_chain : ∀ (i : ℕ) (hi : i + 1 < m + 1 + 1),
        (q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ∈ E := by
      intro i hi
      by_cases him : i + 1 < m + 1
      · simp only [q, dif_pos (show i < m + 1 by omega), dif_pos him]
        exact hp i him
      · have hieq : i = m := by omega
        simp only [q, dif_pos (show i < m + 1 by omega), dif_neg him]
        have hpeq : p ⟨i, by omega⟩ = u := by
          rw [show (⟨i, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext hieq]
          exact hpu
        rw [hpeq]
        exact huv
    have hm1_lt : m + 1 < k - 1 := hchain_lt q hq_chain
    have hm1_mem : m + 1 ∈ Chains v :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, ⟨q, hq_end, hq_chain⟩⟩
    have hle : m + 1 ≤ colNat v := Finset.le_max' (Chains v) (m + 1) hm1_mem
    change m < colNat v
    omega
  have hcol_trans : ∀ u v : V, Relation.TransGen (fun x y => (x, y) ∈ E) u v →
      colNat u < colNat v := by
    intro u v huv
    induction huv with
    | single h => exact hcol_step _ _ h
    | tail _ hstep ih => exact lt_trans ih (hcol_step _ _ hstep)
  have hcol_adj : ∀ u v : V, u ≠ v → D.Adj u v → colNat u ≠ colNat v := by
    intro u v hne huv
    by_cases hmem : (u, v) ∈ E
    · exact ne_of_lt (hcol_step u v hmem)
    · -- By maximality of `E`, `insert (u, v) E` must contain a directed cycle.
      let E' := insert (u, v) E
      have hE'_sub : E' ⊆ Darcs := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpE
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, huv⟩
        · exact hE_sub hpE
      have hE'_not_acyc : ¬ IsAcyclic E' := by
        intro hacyc
        have hE'_mem : E' ∈ Good :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE'_sub, hacyc⟩
        have hle := hE_max E' hE'_mem
        have hcard : E'.card = E.card + 1 := Finset.card_insert_of_notMem hmem
        omega
      dsimp only [IsAcyclic] at hE'_not_acyc
      push Not at hE'_not_acyc
      obtain ⟨x, hx⟩ := hE'_not_acyc
      have hmono : ∀ a b : V, Relation.TransGen (fun x y => (x, y) ∈ E') a b →
          Relation.TransGen (fun x y => (x, y) ∈ E ∨ (x = u ∧ y = v)) a b := by
        intro a b hab
        induction hab with
        | single h =>
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact Relation.TransGen.single (Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩)
          · exact Relation.TransGen.single (Or.inl h2)
        | tail _ h ih =>
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact Relation.TransGen.tail ih (Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩)
          · exact Relation.TransGen.tail ih (Or.inl h2)
      have hx' := hmono x x hx
      rcases transGen_insert_arc (fun a b => (a, b) ∈ E) u v x x hx' with hcy | ⟨hxu, hvx⟩
      · exact absurd hcy (hE_acyc x)
      · have hvu_rt : Relation.ReflTransGen (fun a b => (a, b) ∈ E) v u := hvx.trans hxu
        have hvu : Relation.TransGen (fun a b => (a, b) ∈ E) v u := by
          cases Relation.reflTransGen_iff_eq_or_transGen.mp hvu_rt with
          | inl hEq => exact absurd hEq hne
          | inr hT => exact hT
        exact ne_of_gt (hcol_trans v u hvu)
  have hcol : (SimpleGraph.fromRel D.Adj).Colorable (k - 1) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨colNat v, hcol_lt v⟩) ?_⟩
    intro u v huv
    rcases huv with ⟨hne, h1 | h2⟩
    · intro heq
      exact hcol_adj u v hne h1 (congrArg Fin.val heq)
    · intro heq
      exact hcol_adj v u (Ne.symm hne) h2 (congrArg Fin.val heq).symm
  have hle := le_trans hχ hcol.chromaticNumber_le
  have hnat : k ≤ k - 1 := by exact_mod_cast hle
  omega

/-- Build a backward walk along a sequence of adjacent vertices. -/
private def buildBackWalk {α : Type*} {G : SimpleGraph α} {L : ℕ} (hL : 1 ≤ L)
    (p : Fin (L + 1) → α)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) :
    ∀ (m : ℕ) (hm : m ≤ L - 1), G.Walk (p ⟨1 + m, by omega⟩) (p ⟨1, by omega⟩)
  | 0, _ => Walk.nil
  | t + 1, ht => Walk.cons (hadj (1 + t) (by omega)).symm (buildBackWalk hL p hadj t (by omega))

private lemma buildBackWalk_length {α : Type*} {G : SimpleGraph α} {L : ℕ} (hL : 1 ≤ L)
    (p : Fin (L + 1) → α)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) :
    ∀ (m : ℕ) (hm : m ≤ L - 1), (buildBackWalk hL p hadj m hm).length = m
  | 0, _ => rfl
  | t + 1, ht => by
      rw [buildBackWalk, Walk.length_cons, buildBackWalk_length hL p hadj t (by omega)]

private lemma buildBackWalk_support {α : Type*} {G : SimpleGraph α} {L : ℕ} (hL : 1 ≤ L)
    (p : Fin (L + 1) → α)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) :
    ∀ (m : ℕ) (hm : m ≤ L - 1),
      (buildBackWalk hL p hadj m hm).support =
        (List.range (m + 1)).map (fun t => p ⟨1 + m - t, by omega⟩)
  | 0, _ => by simp [buildBackWalk]
  | t + 1, ht => by
      rw [buildBackWalk, Walk.support_cons, buildBackWalk_support hL p hadj t (by omega)]
      rw [List.range_succ_eq_map (n := t + 1), List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.mem_range] at ha
      dsimp
      congr 1
      exact Fin.ext (by dsimp; omega)

/-- Any oriented tree `T` on `Fin k` (`1 ≤ k`) in which every vertex has out-degree `≤ 1` and
in-degree `≤ 1` is a directed path: there is a bijection `p : Fin k → Fin k` sending every arc
of `T` to a consecutive step `p i → p (i + 1)`. -/
private lemma orientedTree_dirPath_structure {k : ℕ} (hk : 1 ≤ k) {T : Digraph (Fin k)}
    (hT : IsOrientedTree T)
    (hdeg : ∀ a b c : Fin k, (T.Adj a b → T.Adj a c → b = c) ∧ (T.Adj b a → T.Adj c a → b = c)) :
    ∃ p : Fin k → Fin k, Function.Injective p ∧
      ∀ a b : Fin k, T.Adj a b →
        ∃ (i : ℕ) (hi : i + 1 < k), a = p ⟨i, by omega⟩ ∧ b = p ⟨i + 1, hi⟩ := by
  classical
  -- First, `T.Adj` has no directed cycle (since `fromRel T.Adj` is a tree and `T` has no opposite arcs).
  have hT_acyc : ∀ x : Fin k, ¬ Relation.TransGen T.Adj x x := by
    intro x hx
    -- Extract a minimal-length directed cycle in `T`.
    have hexL : ∃ L : ℕ, 1 ≤ L ∧ ∃ (y : Fin k) (p : Fin (L + 1) → Fin k),
        p ⟨0, Nat.zero_lt_succ L⟩ = y ∧ p ⟨L, Nat.lt_succ_self L⟩ = y ∧
        ∀ (i : ℕ) (hi : i + 1 < L + 1), T.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
      have hbuild : ∀ a b : Fin k, Relation.TransGen T.Adj a b →
          ∃ L : ℕ, 1 ≤ L ∧ ∃ p : Fin (L + 1) → Fin k,
            p ⟨0, Nat.zero_lt_succ L⟩ = a ∧ p ⟨L, Nat.lt_succ_self L⟩ = b ∧
            ∀ (i : ℕ) (hi : i + 1 < L + 1), T.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
        intro a b hab
        induction hab with
        | @single b' h =>
          refine ⟨1, le_rfl, fun i => if i.1 = 0 then a else b', rfl, by simp, ?_⟩
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact h
        | @tail b c _ hbc ih =>
          obtain ⟨L, hL, p, hp0, hpL, hp⟩ := ih
          refine ⟨L + 1, by omega,
            fun i => if hi : i.1 < L + 1 then p ⟨i.1, hi⟩ else c,
            by simpa using hp0, by simp, ?_⟩
          intro i hi
          by_cases him : i + 1 < L + 1
          · simp only [dif_pos (show i < L + 1 by omega), dif_pos him]
            exact hp i him
          · have hiL : i = L := by omega
            simp only [dif_pos (show i < L + 1 by omega), dif_neg him]
            have hpeq : p ⟨i, by omega⟩ = b := by
              rw [show (⟨i, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext hiL]
              exact hpL
            rw [hpeq]
            exact hbc
      obtain ⟨L, hL, p, hp0, hpL, hp⟩ := hbuild x x hx
      exact ⟨L, hL, x, p, hp0, hpL, hp⟩
    let L0 := Nat.find hexL
    have hL0 := Nat.find_spec hexL
    rcases hL0 with ⟨hL0_ge1, y0, p, hp0, hpL, hp⟩
    have hmin : ∀ L', 1 ≤ L' →
        (∃ (y : Fin k) (q : Fin (L' + 1) → Fin k),
          q ⟨0, Nat.zero_lt_succ L'⟩ = y ∧ q ⟨L', Nat.lt_succ_self L'⟩ = y ∧
          ∀ (i : ℕ) (hi : i + 1 < L' + 1), T.Adj (q ⟨i, by omega⟩) (q ⟨i + 1, hi⟩)) →
        L0 ≤ L' := fun L' h1 h2 => Nat.find_min' hexL ⟨h1, h2⟩
    have hL0_ne1 : L0 ≠ 1 := by
      intro h1
      have h01 := hp 0 (by omega)
      have hpeq : p ⟨1, by omega⟩ = p ⟨0, by omega⟩ := by
        calc p ⟨1, by omega⟩ = p ⟨L0, Nat.lt_succ_self L0⟩ := congrArg p (Fin.ext h1.symm)
          _ = y0 := hpL
          _ = p ⟨0, Nat.zero_lt_succ L0⟩ := hp0.symm
      rw [hpeq] at h01
      exact hT.1 _ _ h01 h01
    have hL0_ne2 : L0 ≠ 2 := by
      intro h2
      have h01 := hp 0 (by omega)
      have h12 := hp 1 (by omega)
      have hpeq : p ⟨2, by omega⟩ = p ⟨0, by omega⟩ := by
        calc p ⟨2, by omega⟩ = p ⟨L0, Nat.lt_succ_self L0⟩ := congrArg p (Fin.ext h2.symm)
          _ = y0 := hpL
          _ = p ⟨0, Nat.zero_lt_succ L0⟩ := hp0.symm
      rw [hpeq] at h12
      exact hT.1 _ _ h01 h12
    have hL0_ge3 : 3 ≤ L0 := by omega
    -- Minimality implies `p 0, ..., p (L0 - 1)` are pairwise distinct.
    have hp_inj : ∀ (i j : ℕ) (hi : i < L0) (hj : j < L0),
        p ⟨i, by omega⟩ = p ⟨j, by omega⟩ → i = j := by
      intro i j hi hj hij
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
      let L' := j - i
      have hL'_ge1 : 1 ≤ L' := by omega
      have hL'_lt : L' < L0 := by omega
      let q : Fin (L' + 1) → Fin k := fun t => p ⟨i + t.1, by omega⟩
      have hq0 : q ⟨0, Nat.zero_lt_succ L'⟩ = p ⟨i, by omega⟩ := by simp [q]
      have hqL : q ⟨L', Nat.lt_succ_self L'⟩ = p ⟨i, by omega⟩ := by
        have h1 : q ⟨L', Nat.lt_succ_self L'⟩ = p ⟨j, by omega⟩ :=
          congrArg p (Fin.ext (by dsimp; omega))
        exact h1.trans hij.symm
      have hle := hmin L' hL'_ge1 ⟨p ⟨i, by omega⟩, q, hq0, hqL,
        fun t ht => by
          dsimp [q]
          have hstep := hp (i + t) (by omega)
          simpa [add_assoc] using hstep⟩
      omega
    -- Construct two distinct paths in `fromRel T.Adj` from `p 0` to `p 1`:
    -- length-1 path `p 0 - p 1` and length-(L0 - 1) path `p L0 (= p 0) - p (L0 - 1) - ... - p 1`.
    let GT := SimpleGraph.fromRel T.Adj
    have hT_adj : ∀ (i : ℕ) (hi : i + 1 < L0 + 1),
        GT.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
      intro i hi
      have h := hp i hi
      refine ⟨?_, Or.inl h⟩
      intro heq
      rw [heq] at h
      exact hT.1 _ _ h h
    let w1 : GT.Walk (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) :=
      Walk.cons (hT_adj 0 (by omega)) Walk.nil
    have hpL_eq : p ⟨1 + (L0 - 1), by omega⟩ = p ⟨0, by omega⟩ := by
      calc p ⟨1 + (L0 - 1), by omega⟩ = p ⟨L0, Nat.lt_succ_self L0⟩ := congrArg p (Fin.ext (by dsimp; omega))
        _ = y0 := hpL
        _ = p ⟨0, by omega⟩ := hp0.symm
    let w2 : GT.Walk (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) :=
      (buildBackWalk hL0_ge1 p hT_adj (L0 - 1) le_rfl).copy hpL_eq rfl
    have hw1_path : w1.IsPath := by
      rw [Walk.isPath_def]
      simp only [w1, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_singleton]
      refine ⟨?_, by simp⟩
      intro h
      exact absurd (hp_inj 0 1 (by omega) (by omega) h) (by omega)
    have hw2_path : w2.IsPath := by
      rw [Walk.isPath_def, Walk.support_copy, buildBackWalk_support hL0_ge1 p hT_adj (L0 - 1) le_rfl,
        List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · omega
      · have hpa : p ⟨1 + (L0 - 1) - a, by omega⟩ = p ⟨0, by omega⟩ := by
          rw [show (⟨1 + (L0 - 1) - a, by omega⟩ : Fin (L0 + 1)) = ⟨1 + (L0 - 1), by omega⟩
            from Fin.ext (by dsimp; omega)]
          exact hpL_eq
        rw [hpa] at hab
        have := hp_inj 0 (1 + (L0 - 1) - b) (by omega) (by omega) hab
        omega
      · have hpb : p ⟨1 + (L0 - 1) - b, by omega⟩ = p ⟨0, by omega⟩ := by
          rw [show (⟨1 + (L0 - 1) - b, by omega⟩ : Fin (L0 + 1)) = ⟨1 + (L0 - 1), by omega⟩
            from Fin.ext (by dsimp; omega)]
          exact hpL_eq
        rw [hpb] at hab
        have := hp_inj (1 + (L0 - 1) - a) 0 (by omega) (by omega) hab
        omega
      · have := hp_inj (1 + (L0 - 1) - a) (1 + (L0 - 1) - b) (by omega) (by omega) hab
        omega
    obtain ⟨w, -, huniq⟩ := hT.2.existsUnique_path (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)
    have heq : w1 = w2 := (huniq w1 hw1_path).trans (huniq w2 hw2_path).symm
    have hlen1 : w1.length = 1 := rfl
    have hlen2 : w2.length = L0 - 1 :=
      (Walk.length_copy _ hpL_eq rfl).trans (buildBackWalk_length hL0_ge1 p hT_adj (L0 - 1) le_rfl)
    have hlen := congrArg Walk.length heq
    rw [hlen1, hlen2] at hlen
    omega
  -- Since `T` is acyclic on finite nonempty `Fin k`, there exists a source `s` (in-degree `0`).
  have hsource : ∃ s : Fin k, ∀ x : Fin k, ¬ T.Adj x s := by
    by_contra hno
    push Not at hno
    let step_in : Fin k → Fin k := fun v => Classical.choose (hno v)
    have hstep_in : ∀ v : Fin k, T.Adj (step_in v) v := fun v => Classical.choose_spec (hno v)
    let seq : ℕ → Fin k := fun t => step_in^[t] ⟨0, by omega⟩
    have hnot_inj : ¬ Function.Injective seq := by
      intro hinj
      have hcard : (Finset.image seq (Finset.range (k + 1))).card = k + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      have hle := Finset.card_le_univ (Finset.image seq (Finset.range (k + 1)))
      rw [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (by omega)
    have hreach : ∀ d : ℕ, 1 ≤ d → Relation.TransGen T.Adj (seq (a + d)) (seq a) := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0
          exact Relation.TransGen.single (by
            simpa [seq, Function.iterate_succ_apply'] using hstep_in (seq a))
        · have h1 : T.Adj (seq (a + (d + 1))) (seq (a + d)) := by
            rw [show a + (d + 1) = (a + d) + 1 by omega]
            simpa [seq, Function.iterate_succ_apply'] using hstep_in (seq (a + d))
          exact Relation.TransGen.head h1 (ih (by omega))
    have hcy := hreach (b - a) (by omega)
    rw [show a + (b - a) = b by omega, hab] at hcy
    exact hT_acyc (seq b) hcy
  obtain ⟨s, hs⟩ := hsource
  -- Follow unique outgoing arcs from `s`.
  let nextOpt : Fin k → Option (Fin k) := fun v =>
    if h : ∃ w, T.Adj v w then some (Classical.choose h) else none
  have hnext_some : ∀ v w, nextOpt v = some w → T.Adj v w := by
    intro v w hw
    dsimp [nextOpt] at hw
    split_ifs at hw with h
    · injection hw with heq
      rw [← heq]
      exact Classical.choose_spec h
  let walk : ℕ → Option (Fin k) := Nat.rec (some s) (fun _ acc => acc.bind nextOpt)
  have hwalk_succ : ∀ t : ℕ, walk (t + 1) = (walk t).bind nextOpt := fun _ => rfl
  -- Every vertex `x : Fin k` appears in `walk t` for some `t`, by connectedness of `fromRel T.Adj`.
  have hwalk_step : ∀ t u v, walk t = some u → T.Adj u v → walk (t + 1) = some v := by
    intro t u v hu huv
    rw [hwalk_succ, hu]
    dsimp [Option.bind, nextOpt]
    rw [dif_pos ⟨v, huv⟩]
    congr 1
    exact (hdeg u _ v).1 (Classical.choose_spec (⟨v, huv⟩ : ∃ w, T.Adj u w)) huv
  have hwalk_reach : ∀ x : Fin k, Relation.ReflTransGen (SimpleGraph.fromRel T.Adj).Adj s x →
      ∃ t : ℕ, walk t = some x := by
    intro x hx
    induction hx with
    | refl => exact ⟨0, rfl⟩
    | @tail u v _ huv ih =>
      obtain ⟨t, ht⟩ := ih
      rcases huv with ⟨-, h1 | h2⟩
      · exact ⟨t + 1, hwalk_step t u v ht h1⟩
      · cases t with
        | zero =>
          change some s = some u at ht
          injection ht with hsu
          rw [← hsu] at h2
          exact absurd h2 (hs v)
        | succ t' =>
          rw [hwalk_succ] at ht
          cases hwt' : walk t' with
          | none => rw [hwt'] at ht; exact absurd ht (by simp)
          | some w =>
            rw [hwt'] at ht
            dsimp [Option.bind] at ht
            have hwu : T.Adj w u := hnext_some w u ht
            have hvw : w = v := (hdeg u w v).2 hwu h2
            exact ⟨t', hvw ▸ hwt'⟩
  have hall_reach : ∀ x : Fin k, ∃ t : ℕ, walk t = some x := by
    intro x
    have hconn : (SimpleGraph.fromRel T.Adj).Reachable s x := hT.2.connected s x
    obtain ⟨w⟩ := hconn
    have hrt : ∀ {a b : Fin k}, (SimpleGraph.fromRel T.Adj).Walk a b →
        Relation.ReflTransGen (SimpleGraph.fromRel T.Adj).Adj a b := by
      intro a b w0
      induction w0 with
      | nil => exact Relation.ReflTransGen.refl
      | cons h _ ih => exact Relation.ReflTransGen.head h ih
    exact hwalk_reach x (hrt w)
  have hwalk_none_mono : ∀ t d : ℕ, walk t = none → walk (t + d) = none := by
    intro t d ht
    induction d with
    | zero => simpa using ht
    | succ d ih =>
      rw [← add_assoc, hwalk_succ, ih]
      rfl
  have hwalk_trans : ∀ a b : ℕ, a < b → ∀ u v : Fin k,
      walk a = some u → walk b = some v → Relation.TransGen T.Adj u v := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      intro u v hu hv
      rw [hwalk_succ] at hv
      cases hwb : walk b with
      | none => rw [hwb] at hv; exact absurd hv (by simp)
      | some w =>
        rw [hwb] at hv
        dsimp [Option.bind] at hv
        have hwv : T.Adj w v := hnext_some w v hv
        by_cases heq : a = b
        · subst heq
          rw [hu] at hwb
          injection hwb with huw
          rw [huw]
          exact Relation.TransGen.single hwv
        · exact Relation.TransGen.tail (ih (by omega) u w hu hwb) hwv
  have hwalk_inj : ∀ a b : ℕ, ∀ v : Fin k, walk a = some v → walk b = some v → a = b := by
    intro a b v ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hT_acyc v (hwalk_trans a b hlt v v ha hb)
    · exact hT_acyc v (hwalk_trans b a hgt v v hb ha)
  -- Every `t < k` has `walk t ≠ none`; otherwise fewer than `k` vertices would be reached.
  have hwalk_some : ∀ t : ℕ, t < k → ∃ v : Fin k, walk t = some v := by
    intro t ht
    cases hwt : walk t with
    | some v => exact ⟨v, rfl⟩
    | none =>
      exfalso
      have hsub : (Finset.univ : Finset (Fin k)) ⊆
          (Finset.range t).biUnion (fun i =>
            match walk i with | none => ∅ | some v => {v}) := by
        intro x _
        obtain ⟨j, hj⟩ := hall_reach x
        have hjlt : j < t := by
          by_contra hge
          have hnone := hwalk_none_mono t (j - t) hwt
          rw [show t + (j - t) = j by omega, hj] at hnone
          exact absurd hnone (by simp)
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjlt, ?_⟩
        rw [hj]
        simp
      have hcard1 := Finset.card_le_card hsub
      have hcard2 : ((Finset.range t).biUnion (fun i =>
            match walk i with | none => ∅ | some v => {v})).card ≤
          ∑ i ∈ Finset.range t, (match walk i with | none => (∅ : Finset (Fin k)) | some v => {v}).card :=
        Finset.card_biUnion_le
      have hcard3 : ∑ i ∈ Finset.range t,
          (match walk i with | none => (∅ : Finset (Fin k)) | some v => {v}).card ≤ t := by
        have hle : ∀ i ∈ Finset.range t,
            (match walk i with | none => (∅ : Finset (Fin k)) | some v => {v}).card ≤ 1 := by
          intro i _
          cases walk i <;> simp
        simpa using Finset.sum_le_card_nsmul (Finset.range t) _ 1 hle
      rw [Finset.card_univ, Fintype.card_fin] at hcard1
      omega
  let p : Fin k → Fin k := fun i => Classical.choose (hwalk_some i.1 i.2)
  have hp_spec : ∀ i : Fin k, walk i.1 = some (p i) := fun i =>
    Classical.choose_spec (hwalk_some i.1 i.2)
  have hp_inj : Function.Injective p := by
    intro i j hij
    have h1 := hp_spec i
    have h2 := hp_spec j
    rw [hij] at h1
    exact Fin.ext (hwalk_inj i.1 j.1 (p j) h1 h2)
  have hp_bij : Function.Bijective p := Finite.injective_iff_bijective.mp hp_inj
  refine ⟨p, hp_inj, ?_⟩
  intro a b hab
  obtain ⟨i, rfl⟩ := hp_bij.2 a
  obtain ⟨j, rfl⟩ := hp_bij.2 b
  have hstep : walk (i.1 + 1) = some (p j) := hwalk_step i.1 (p i) (p j) (hp_spec i) hab
  have heq : i.1 + 1 = j.1 := hwalk_inj (i.1 + 1) j.1 (p j) hstep (hp_spec j)
  have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext heq.symm
  exact ⟨i.1, by omega, rfl, congrArg p hj_eq⟩

/-- Every digraph `D` with chromatic number at least `2k - 2` (`2 ≤ k`) contains every directed
path of order `k`. -/
lemma contains_dirPath {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (hχ : ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (hT : IsOrientedTree T)
    (hdeg : ∀ a b c : Fin k, (T.Adj a b → T.Adj a c → b = c) ∧ (T.Adj b a → T.Adj c a → b = c)) :
    ContainsSubdigraph D T := by
  have hχk : ((k : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber :=
    le_trans (by exact_mod_cast (show k ≤ 2 * k - 2 by omega)) hχ
  obtain ⟨g, hg_inj, hg_adj⟩ := exists_dirPath_of_chromaticNumber hk D hχk
  obtain ⟨p, hp_inj, hp_arc⟩ := orientedTree_dirPath_structure (by omega) hT hdeg
  let e : Fin k ≃ Fin k := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
  refine ⟨fun x => g (e.symm x), hg_inj.comp e.symm.injective, ?_⟩
  intro a b hab
  obtain ⟨i, hi, ha, hb⟩ := hp_arc a b hab
  have ha' : e.symm a = ⟨i, by omega⟩ := by
    apply e.injective
    simp [e, ha]
  have hb' : e.symm b = ⟨i + 1, hi⟩ := by
    apply e.injective
    simp [e, hb]
  dsimp
  rw [ha', hb']
  exact hg_adj i hi

/-! ### Part 4: Reduced hypotheses and main theorem -/

/-- `H1`: Order `k = 4`, remaining non-star, non-directed-path oriented trees (non-monotone
orientations of `P_4`) in `6`-chromatic digraphs of minimum undirected degree at least `5`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((6 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    (∀ v : V, 5 ≤ ((SimpleGraph.fromRel D.Adj).neighborSet v).ncard) →
    ∀ T : Digraph (Fin 4), IsOrientedTree T →
      ¬ (∃ r : Fin 4, ∀ x : Fin 4, x ≠ r → T.Adj r x ∨ T.Adj x r) →
      ¬ (∀ a b c : Fin 4, (T.Adj a b → T.Adj a c → b = c) ∧ (T.Adj b a → T.Adj c a → b = c)) →
      ContainsSubdigraph D T

/-- `H2`: Order `k ≥ 5`, remaining non-star, non-directed-path oriented trees in `(2k - 2)`-chromatic
digraphs of minimum undirected degree at least `2k - 3`. -/
def H2 : Prop :=
  ∀ (k : ℕ), 5 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    (∀ v : V, 2 * k - 3 ≤ ((SimpleGraph.fromRel D.Adj).neighborSet v).ncard) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      ¬ (∃ r : Fin k, ∀ x : Fin k, x ≠ r → T.Adj r x ∨ T.Adj x r) →
      ¬ (∀ a b c : Fin k, (T.Adj a b → T.Adj a c → b = c) ∧ (T.Adj b a → T.Adj c a → b = c)) →
      ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2.H2 := by
  intro h1 h2 k hk V _ D hχ T hT
  by_cases hstar : ∃ r : Fin k, ∀ x : Fin k, x ≠ r → T.Adj r x ∨ T.Adj x r
  · exact contains_oriented_star (by omega) D hχ T hT hstar
  · by_cases hpath : ∀ a b c : Fin k,
        (T.Adj a b → T.Adj a c → b = c) ∧ (T.Adj b a → T.Adj c a → b = c)
    · exact contains_dirPath (by omega) D hχ T hT hpath
    · obtain ⟨U, hχU, hdegU⟩ := exists_minDegree_subdigraph D (2 * k - 2) (by omega) hχ
      let D' : Digraph ↥U := ⟨fun a b => D.Adj a.1 b.1⟩
      have hlift : ContainsSubdigraph D' T → ContainsSubdigraph D T := by
        rintro ⟨f, hf_inj, hf_adj⟩
        exact ⟨fun x => (f x).1, fun a b hab => hf_inj (Subtype.ext hab),
          fun a b hab => hf_adj a b hab⟩
      apply hlift
      by_cases hk4 : k = 4
      · subst hk4
        exact h1 ↥U D' hχU hdegU T hT hstar hpath
      · exact h2 k (by omega) ↥U D' hχU hdegU T hT hstar hpath

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1
