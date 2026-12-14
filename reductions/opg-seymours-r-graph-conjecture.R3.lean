import OMAStatements.S_opg_seymours_r_graph_conjecture

-- Reduction opg-seymours-r-graph-conjecture.R3 of Seymour's r-graph conjecture
-- Credit: @bigdegenenergy
--
-- Splits Seymour's r-graph conjecture into:
--   H1: König's edge-colouring theorem (1916) for finite r-regular bipartite multigraphs
--       (presented via two vertex parts U, W and endpoint maps fst : E → U, snd : E → W,
--       yielding a sharp r-edge-colouring without needing the odd-cut hypothesis).
--   H2: Seymour's r-graph conjecture for non-bipartite r-graphs with r ≥ 2.
--
-- The combination proof shows that any cut A ⊆ V containing all edges induces an r-regular
-- bipartite multigraph between {v // v ∈ A} and {v // v ∉ A} whose r-edge-colouring lifts
-- into Fin (r + 1), and that every loopless r-regular multigraph with r ≤ 1 is bipartite.

namespace OMA.R_opg_seymours_r_graph_conjecture_R3

private lemma existsUnique_mem_of_cross {V : Type} [DecidableEq V] (A : Finset V) (z : Sym2 V)
    (hz : (∃ v : V, v ∈ z ∧ v ∈ A) ∧ ∃ v : V, v ∈ z ∧ v ∉ A) :
    (∃! u : {v : V // v ∈ A}, u.1 ∈ z) ∧ (∃! w : {v : V // v ∉ A}, w.1 ∈ z) := by
  induction z using Sym2.ind with
  | h a b =>
    rcases hz with ⟨⟨v₁, hv₁z, hv₁A⟩, ⟨v₂, hv₂z, hv₂nA⟩⟩
    rw [Sym2.mem_iff] at hv₁z hv₂z
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · rcases hv₂z with rfl | rfl <;> contradiction
    · refine ⟨⟨⟨a, ha⟩, by simp, ?_⟩, ⟨⟨b, hb⟩, by simp, ?_⟩⟩
      · rintro ⟨u, huA⟩ huz
        rw [Sym2.mem_iff] at huz
        rcases huz with rfl | rfl
        · rfl
        · exact absurd huA hb
      · rintro ⟨w, hwnA⟩ hwz
        rw [Sym2.mem_iff] at hwz
        rcases hwz with rfl | rfl
        · exact absurd ha hwnA
        · rfl
    · refine ⟨⟨⟨b, hb⟩, by simp, ?_⟩, ⟨⟨a, ha⟩, by simp, ?_⟩⟩
      · rintro ⟨u, huA⟩ huz
        rw [Sym2.mem_iff] at huz
        rcases huz with rfl | rfl
        · exact absurd huA ha
        · rfl
      · rintro ⟨w, hwnA⟩ hwz
        rw [Sym2.mem_iff] at hwz
        rcases hwz with rfl | rfl
        · rfl
        · exact absurd hb hwnA
    · rcases hv₁z with rfl | rfl <;> contradiction

private lemma bipartite_of_le_one {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (r : ℕ) (hr : r ≤ 1)
    (hreg : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = r) :
    ∃ A : Finset V, ∀ e : E, (∃ v : V, v ∈ ends e ∧ v ∈ A) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ A := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · refine ⟨∅, fun e => ?_⟩
    rcases Sym2.mk_surjective (ends e) with ⟨⟨a, b⟩, hab⟩
    have ha : a ∈ ends e := by rw [← hab]; simp
    have hpos : 0 < (Finset.univ.filter (fun e' => a ∈ ends e')).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ha⟩⟩
    have hzero := hreg a
    omega
  · have huniq : ∀ (v : V) (e₁ e₂ : E), v ∈ ends e₁ → v ∈ ends e₂ → e₁ = e₂ := by
      intro v e₁ e₂ h₁ h₂
      exact Finset.card_le_one_iff.mp (hreg v).le
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, h₁⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, h₂⟩)
    obtain ⟨φ⟩ : Nonempty (V ≃ Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
    refine ⟨Finset.univ.filter (fun v => ∃ e : E, v ∈ ends e ∧ ∀ w, w ∈ ends e → φ v ≤ φ w),
      fun e => ?_⟩
    have hdiag := hloop e
    rcases Sym2.mk_surjective (ends e) with ⟨⟨a, b⟩, hab⟩
    change s(a, b) = ends e at hab
    have hne : a ≠ b := by rw [← hab] at hdiag; simpa using hdiag
    have ha_end : a ∈ ends e := by rw [← hab]; simp
    have hb_end : b ∈ ends e := by rw [← hab]; simp
    rcases lt_or_gt_of_ne (φ.injective.ne hne) with hlt | hlt
    · refine ⟨⟨a, ha_end, ?_⟩, ⟨b, hb_end, ?_⟩⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ a, e, ha_end, fun w hw => ?_⟩
        rw [← hab, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact le_rfl
        · exact hlt.le
      · rw [Finset.mem_filter]
        rintro ⟨_, e', hb_e', hmin⟩
        have he' : e' = e := huniq b e' e hb_e' hb_end
        subst he'
        exact not_le_of_gt hlt (hmin a ha_end)
    · refine ⟨⟨b, hb_end, ?_⟩, ⟨a, ha_end, ?_⟩⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ b, e, hb_end, fun w hw => ?_⟩
        rw [← hab, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hlt.le
        · exact le_rfl
      · rw [Finset.mem_filter]
        rintro ⟨_, e', ha_e', hmin⟩
        have he' : e' = e := huniq a e' e ha_e' ha_end
        subst he'
        exact not_le_of_gt hlt (hmin b hb_end)

/-- **König's edge-colouring theorem for regular bipartite multigraphs (1916).**
Every finite `r`-regular bipartite multigraph, given by finite vertex parts `U` and `W`, a
finite edge type `E`, and endpoint maps `fst : E → U` and `snd : E → W` such that every vertex
in `U` and every vertex in `W` lies on `r` edges, admits a proper `r`-edge-colouring. -/
def H1 : Prop :=
  ∀ (U W E : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype E]
    (fst : E → U) (snd : E → W) (r : ℕ),
    (∀ u : U, (Finset.univ.filter fun e => fst e = u).card = r) →
    (∀ w : W, (Finset.univ.filter fun e => snd e = w).card = r) →
    ∃ c : E → Fin r, ∀ e f, e ≠ f → (fst e = fst f ∨ snd e = snd f) → c e ≠ c f

/-- **Seymour's `r`-graph conjecture for non-bipartite `r`-graphs (`r ≥ 2`).**
Every finite loopless non-bipartite `r`-regular multigraph with `r ≥ 2` in which every odd
vertex set has at least `r` edges leaving it is `(r + 1)`-edge-colourable. Non-bipartiteness
is expressed by requiring that for every vertex subset `A`, some edge has both ends in `A`
or both ends outside `A`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ A : Finset V, ∃ e : E, (∀ v : V, v ∈ ends e → v ∈ A) ∨ (∀ v : V, v ∈ ends e → v ∉ A)) →
    ∀ r : ℕ, 2 ≤ r →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = r) →
      (∀ X : Finset V, Odd X.card →
        r ≤ (Finset.univ.filter fun e =>
          (∃ v : V, v ∈ ends e ∧ v ∈ X) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ X).card) →
      ∃ c : E → Fin (r + 1), ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

lemma color_of_bipartite (h1 : H1) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (A : Finset V)
    (hcross : ∀ e : E, (∃ v : V, v ∈ ends e ∧ v ∈ A) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ A)
    (r : ℕ) (hreg : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = r) :
    ∃ c : E → Fin (r + 1), ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f := by
  have hu : ∀ e : E, ∃! u : {v : V // v ∈ A}, u.1 ∈ ends e :=
    fun e => (existsUnique_mem_of_cross A (ends e) (hcross e)).1
  have hw : ∀ e : E, ∃! w : {v : V // v ∉ A}, w.1 ∈ ends e :=
    fun e => (existsUnique_mem_of_cross A (ends e) (hcross e)).2
  obtain ⟨c, hc⟩ := h1 {v : V // v ∈ A} {v : V // v ∉ A} E
    (fun e => (hu e).choose) (fun e => (hw e).choose) r
    (fun u => by simp_rw [(hu _).choose_eq_iff]; exact hreg u.1)
    (fun w => by simp_rw [(hw _).choose_eq_iff]; exact hreg w.1)
  refine ⟨fun e => (c e).castSucc, fun e f hef ⟨v, hve, hvf⟩ heq => ?_⟩
  apply hc e f hef _ (Fin.castSucc_inj.mp heq)
  by_cases hvA : v ∈ A
  · left
    rw [((hu e).choose_eq_iff (a := ⟨v, hvA⟩)).mpr hve,
        ((hu f).choose_eq_iff (a := ⟨v, hvA⟩)).mpr hvf]
  · right
    rw [((hw e).choose_eq_iff (a := ⟨v, hvA⟩)).mpr hve,
        ((hw f).choose_eq_iff (a := ⟨v, hvA⟩)).mpr hvf]

theorem of_H1_H2 : H1 → H2 → ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ r : ℕ,
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = r) →
      (∀ X : Finset V, Odd X.card →
        r ≤ (Finset.univ.filter fun e =>
          (∃ v : V, v ∈ ends e ∧ v ∈ X) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ X).card) →
      ∃ c : E → Fin (r + 1), ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f := by
  intro h1 h2 V E _ _ _ ends hloop r hreg hodd
  by_cases hbip : ∃ A : Finset V,
      ∀ e : E, (∃ v : V, v ∈ ends e ∧ v ∈ A) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ A
  · rcases hbip with ⟨A, hA⟩
    exact color_of_bipartite h1 ends A hA r hreg
  · have hr2 : 2 ≤ r := by
      by_contra hr
      exact hbip (bipartite_of_le_one ends hloop r (by omega) hreg)
    refine h2 V E ends hloop (fun A => ?_) r hr2 hreg hodd
    have hnot : ¬ ∀ e : E, (∃ v : V, v ∈ ends e ∧ v ∈ A) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ A :=
      fun hA => hbip ⟨A, hA⟩
    rcases not_forall.mp hnot with ⟨e, he⟩
    refine ⟨e, ?_⟩
    by_cases hA1 : ∃ v : V, v ∈ ends e ∧ v ∈ A
    · left
      intro v hv
      by_contra hvA
      exact he ⟨hA1, ⟨v, hv, hvA⟩⟩
    · right
      intro v hv hvA
      exact hA1 ⟨v, hv, hvA⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_r_graph_conjecture.main :=
  of_H1_H2

end OMA.R_opg_seymours_r_graph_conjecture_R3
