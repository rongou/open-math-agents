import OMAStatements.S_mo_144081

/-!
# Gilbert–Pollak Steiner-point degree pruning and three-terminal reduction

Any minimum spanning tree on `P ∪ S` can be pruned by repeatedly eliminating Steiner vertices of
degree at most `2` (deleting leaves and shortcutting degree-`2` Steiner vertices via the Euclidean
triangle inequality) until every remaining Steiner vertex has degree at least `3`. Handshaking in a
tree then forces at most `P.card - 2` Steiner vertices to remain.

Consequently:
- for `P.card = 2`, no Steiner points remain and the bound holds unconditionally;
- for `P.card = 3`, at most one Steiner point remains, reducing the bound to the classical
  three-point Euclidean Fermat–Torricelli / Gilbert–Pollak inequality (`H1`);
- for `4 ≤ P.card`, the infimum over arbitrary finite Steiner sets reduces to disjoint Steiner sets
  of cardinality at most `P.card - 2` (`H2`).

Reference: E. N. Gilbert and H. O. Pollak, *Steiner minimal trees*, SIAM J. Appl. Math. 16 (1968),
1–29.

-- Credit: @bigdegenenergy
-/

namespace OMA.R_mo_144081_R2

open OMA.S_mo_144081

/-- Three-point Gilbert–Pollak / Fermat–Torricelli inequality in the Euclidean plane: when `[a, b]`
is a longest side of `{a, b, c}`, the sum of distances from any point `x` to `a`, `b`, `c` is at
least `(√3 / 2) * (dist a c + dist b c)`. -/
def H1 : Prop :=
  ∀ a b c x : EuclideanSpace ℝ (Fin 2),
    dist a c ≤ dist a b → dist b c ≤ dist a b →
      Real.sqrt 3 / 2 * (dist a c + dist b c) ≤ dist x a + dist x b + dist x c

/-- Bounded-Steiner-set Gilbert–Pollak inequality for four or more terminals: for any finite set
`P` of at least four points in the plane and any disjoint set `S` of at most `P.card - 2` Steiner
points, `(√3 / 2) * mstLength P ≤ mstLength (P ∪ S)`. -/
def H2 : Prop :=
  ∀ P S : Finset (EuclideanSpace ℝ (Fin 2)), 4 ≤ P.card → Disjoint P S → S.card ≤ P.card - 2 →
    Real.sqrt 3 / 2 * mstLength P ≤ mstLength (P ∪ S)

section Pruning

open Classical

private lemma sym2_dist_nonneg {Q : Finset (EuclideanSpace ℝ (Fin 2))} (e : Sym2 Q) :
    0 ≤ Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩ e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact dist_nonneg (x := (x : EuclideanSpace ℝ (Fin 2))) (y := (y : EuclideanSpace ℝ (Fin 2)))

private lemma mst_le_graph (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (G : SimpleGraph Q) [dec : DecidableRel G.Adj] (hG : G.Connected) :
    mstLength Q ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩ e := by
  unfold mstLength
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact Finset.sum_nonneg fun e _ => sym2_dist_nonneg e
  · exact ⟨G, dec, hG, rfl⟩

private lemma mst_attained (Q : Finset (EuclideanSpace ℝ (Fin 2))) (hQ : Q.Nonempty) :
    ∃ G : SimpleGraph Q, G.Connected ∧ mstLength Q =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩ e := by
  let w : Sym2 Q → ℝ := Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩
  let cost (G : SimpleGraph Q) : ℝ := ∑ e ∈ G.edgeFinset, w e
  let s : Set ℝ := {a | ∃ G : SimpleGraph Q, ∃ _ : DecidableRel G.Adj, G.Connected ∧
    a = ∑ e ∈ G.edgeFinset, w e}
  have hs : s = cost '' {G | G.Connected} := by
    ext a
    constructor
    · rintro ⟨G, inst, hG, rfl⟩
      refine ⟨G, hG, ?_⟩
      rw [Subsingleton.elim inst (fun x y => Classical.propDecidable (G.Adj x y))]
    · rintro ⟨G, hG, rfl⟩
      exact ⟨G, inferInstance, hG, rfl⟩
  have : Nonempty Q := hQ.to_subtype
  have hne : s.Nonempty := ⟨_, (⊤ : SimpleGraph Q), inferInstance, SimpleGraph.connected_top, rfl⟩
  have hfin : s.Finite := hs ▸ (Set.toFinite _).image cost
  obtain ⟨G, inst, hconn, heq⟩ := hne.csInf_mem hfin
  rw [Subsingleton.elim inst (fun x y => Classical.propDecidable (G.Adj x y))] at heq
  exact ⟨G, hconn, heq⟩

private lemma mstLength_nonneg (Q : Finset (EuclideanSpace ℝ (Fin 2))) (hQ : Q.Nonempty) :
    0 ≤ mstLength Q := by
  obtain ⟨G, _, heq⟩ := mst_attained Q hQ
  rw [heq]
  exact Finset.sum_nonneg fun e _ => sym2_dist_nonneg e

private lemma reachable_comap_of_not_mem_support {V W : Type*} {G : SimpleGraph V}
    (ι : W ↪ V) (s : V) (heb : ∀ v : V, v ≠ s → ∃ x : W, ι x = v)
    {a b : V} (w : G.Walk a b) (hw : s ∉ w.support) :
    ∀ (x y : W), ι x = a → ι y = b → (G.comap ι).Reachable x y := by
  induction w with
  | nil =>
    intro x y hx hy
    cases ι.injective (hx.trans hy.symm)
    exact SimpleGraph.Reachable.rfl
  | @cons u v c h p ih =>
    intro x y hx hy
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
    have hvs : v ≠ s := fun hvs => hw.2 (hvs ▸ p.start_mem_support)
    obtain ⟨z, hz⟩ := heb v hvs
    have hadj : (G.comap ι).Adj x z := by
      change G.Adj (ι x) (ι z)
      rwa [hx, hz]
    exact hadj.reachable.trans (ih hw.2 z y hz hy)

private lemma reachable_bypass_of_isPath {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ι : W ↪ V) (s : V) (hι : ∀ x : W, ι x ≠ s) (heb : ∀ v : V, v ≠ s → ∃ x : W, ι x = v)
    (hle : G.comap ι ≤ H)
    (hbypass : ∀ u v : W, G.Adj s (ι u) → G.Adj s (ι v) → H.Reachable u v)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ∀ (x y : W), ι x = a → ι y = b → H.Reachable x y := by
  induction p with
  | nil =>
    intro x y hx hy
    cases ι.injective (hx.trans hy.symm)
    exact SimpleGraph.Reachable.rfl
  | @cons a m b h q ih =>
    intro x y hx hy
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    by_cases hms : m = s
    · cases hms
      cases q with
      | nil => exact absurd hy (hι y)
      | @cons _ n _ h₂ r =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp
        obtain ⟨w, hw⟩ := heb n (G.ne_of_adj h₂).symm
        have hxw : H.Reachable x w := by
          apply hbypass
          · rw [hx]; exact h.symm
          · rw [hw]; exact h₂
        have hwy : (G.comap ι).Reachable w y :=
          reachable_comap_of_not_mem_support ι s heb r hp.1.2 w y hw hy
        exact hxw.trans (SimpleGraph.Reachable.mono hle hwy)
    · obtain ⟨z, hz⟩ := heb m hms
      have hxz : H.Adj x z := hle (by change G.Adj (ι x) (ι z); rwa [hx, hz])
      exact hxz.reachable.trans (ih hp.1 z y hz hy)

private lemma erase_steiner_deg_le_two (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : 2 ≤ U.card) (G : SimpleGraph U) (hG : G.Connected)
    (s : U) (hdeg : G.degree s ≤ 2) :
    ∃ H : SimpleGraph (U.erase (s : EuclideanSpace ℝ (Fin 2))), H.Connected ∧
      (∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨(dist : U.erase (s : EuclideanSpace ℝ (Fin 2)) → _ → ℝ), dist_comm⟩ e) ≤
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : U → U → ℝ), dist_comm⟩ e := by
  let U' := U.erase (s : EuclideanSpace ℝ (Fin 2))
  let wU : Sym2 U → ℝ := Sym2.lift ⟨(dist : U → U → ℝ), dist_comm⟩
  let wU' : Sym2 U' → ℝ := Sym2.lift ⟨(dist : U' → U' → ℝ), dist_comm⟩
  let ι : U' ↪ U := ⟨fun v => ⟨v.1, Finset.erase_subset _ _ v.2⟩,
    fun x y h => Subtype.ext (congrArg (Subtype.val : U → _) h)⟩
  have hι : ∀ x : U', ι x ≠ s := by
    intro x h
    have hx := (Finset.mem_erase.mp x.2).1
    exact hx (congrArg Subtype.val h)
  have heb : ∀ v : U, v ≠ s → ∃ x : U', ι x = v := by
    intro v hvs
    have hvne : (v : EuclideanSpace ℝ (Fin 2)) ≠ (s : EuclideanSpace ℝ (Fin 2)) :=
      fun h => hvs (Subtype.ext h)
    exact ⟨⟨v.1, Finset.mem_erase.mpr ⟨hvne, v.2⟩⟩, Subtype.ext rfl⟩
  have hU'ne : Nonempty U' := by
    apply Finset.Nonempty.to_subtype
    apply Finset.card_pos.mp
    have hc : U'.card = U.card - 1 := Finset.card_erase_of_mem s.2
    omega
  let E₀ : Finset (Sym2 U) := (G.comap ι).edgeFinset.map ι.sym2Map
  have hE₀_sub : E₀ ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      exact he'
  have hE₀_not_mem : ∀ e ∈ E₀, s ∉ e := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.inductionOn with
    | _ x y =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.mem_iff, not_or]
      exact ⟨(hι x).symm, (hι y).symm⟩
  have hE₀_sum : ∑ e ∈ (G.comap ι).edgeFinset, wU' e = ∑ e ∈ E₀, wU e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ x y => rfl
  have hdeg' : (G.neighborFinset s).card ≤ 2 := hdeg
  by_cases hle1 : (G.neighborFinset s).card ≤ 1
  · refine ⟨G.comap ι, ?_, ?_⟩
    · refine ⟨fun x y => ?_⟩
      obtain ⟨p, hp⟩ := (hG (ι x) (ι y)).exists_isPath
      refine reachable_bypass_of_isPath ι s hι heb le_rfl (fun u v hu hv => ?_) p hp x y rfl rfl
      have hu' : ι u ∈ G.neighborFinset s := by simpa using hu
      have hv' : ι v ∈ G.neighborFinset s := by simpa using hv
      cases ι.injective (Finset.card_le_one.mp hle1 (ι u) hu' (ι v) hv')
      exact SimpleGraph.Reachable.rfl
    · change ∑ e ∈ (G.comap ι).edgeFinset, wU' e ≤ ∑ e ∈ G.edgeFinset, wU e
      rw [hE₀_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hE₀_sub fun e _ _ => sym2_dist_nonneg e
  · have heq2 : (G.neighborFinset s).card = 2 := by omega
    obtain ⟨u, v, huv, hneigh⟩ := Finset.card_eq_two.mp heq2
    have hsu : G.Adj s u := by
      have hm : u ∈ G.neighborFinset s := hneigh ▸ Finset.mem_insert_self u {v}
      simpa using hm
    have hsv : G.Adj s v := by
      have hm : v ∈ G.neighborFinset s :=
        hneigh ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      simpa using hm
    obtain ⟨u', hu'⟩ := heb u (G.ne_of_adj hsu).symm
    obtain ⟨v', hv'⟩ := heb v (G.ne_of_adj hsv).symm
    have hu'v' : u' ≠ v' := fun h => huv (hu'.symm.trans ((congrArg ι h).trans hv'))
    let H : SimpleGraph U' := G.comap ι ⊔ SimpleGraph.fromEdgeSet {s(u', v')}
    have hadj_uv : H.Adj u' v' := by simp [H, hu'v']
    refine ⟨H, ?_, ?_⟩
    · refine ⟨fun x y => ?_⟩
      obtain ⟨p, hp⟩ := (hG (ι x) (ι y)).exists_isPath
      refine reachable_bypass_of_isPath ι s hι heb le_sup_left
        (fun a b ha hb => ?_) p hp x y rfl rfl
      have ha_mem : ι a ∈ G.neighborFinset s := by simpa using ha
      have hb_mem : ι b ∈ G.neighborFinset s := by simpa using hb
      have ha' : ι a = u ∨ ι a = v := by simpa [hneigh] using ha_mem
      have hb' : ι b = u ∨ ι b = v := by simpa [hneigh] using hb_mem
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · cases ι.injective (ha'.trans hb'.symm); exact SimpleGraph.Reachable.rfl
      · cases ι.injective (ha'.trans hu'.symm); cases ι.injective (hb'.trans hv'.symm)
        exact hadj_uv.reachable
      · cases ι.injective (ha'.trans hv'.symm); cases ι.injective (hb'.trans hu'.symm)
        exact hadj_uv.symm.reachable
      · cases ι.injective (ha'.trans hb'.symm); exact SimpleGraph.Reachable.rfl
    · have hH_sub : H.edgeFinset ⊆ insert s(u', v') (G.comap ι).edgeFinset := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ x y =>
          rw [SimpleGraph.mem_edgeFinset] at he
          change (G.comap ι).Adj x y ∨ (SimpleGraph.fromEdgeSet {s(u', v')}).Adj x y at he
          rcases he with he | he
          · exact Finset.mem_insert_of_mem (SimpleGraph.mem_edgeFinset.mpr he)
          · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at he
            exact Finset.mem_insert.mpr (Or.inl he.1)
      have hH_le : ∑ e ∈ H.edgeFinset, wU' e ≤
          wU' s(u', v') + ∑ e ∈ (G.comap ι).edgeFinset, wU' e := by
        calc
          ∑ e ∈ H.edgeFinset, wU' e ≤
              ∑ e ∈ insert s(u', v') (G.comap ι).edgeFinset, wU' e :=
            Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun e _ _ => sym2_dist_nonneg e
          _ ≤ wU' s(u', v') + ∑ e ∈ (G.comap ι).edgeFinset, wU' e := by
            by_cases hm : s(u', v') ∈ (G.comap ι).edgeFinset
            · rw [Finset.insert_eq_of_mem hm]
              linarith [sym2_dist_nonneg s(u', v')]
            · rw [Finset.sum_insert hm]
      have hpair_ne : (s(s, u) : Sym2 U) ≠ s(s, v) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact huv rfl
        · exact G.ne_of_adj hsv rfl
      have hdisj : Disjoint E₀ ({s(s, u), s(s, v)} : Finset (Sym2 U)) := by
        rw [Finset.disjoint_right]
        intro e he he₀
        have hsnot := hE₀_not_mem e he₀
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact hsnot (Sym2.mem_mk_left _ _)
      have hsub_all : E₀ ∪ ({s(s, u), s(s, v)} : Finset (Sym2 U)) ⊆ G.edgeFinset := by
        rw [Finset.union_subset_iff]
        refine ⟨hE₀_sub, ?_⟩
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact SimpleGraph.mem_edgeFinset.mpr hsu
        · exact SimpleGraph.mem_edgeFinset.mpr hsv
      have hG_ge : (∑ e ∈ E₀, wU e) + (wU s(s, u) + wU s(s, v)) ≤
          ∑ e ∈ G.edgeFinset, wU e := by
        calc
          (∑ e ∈ E₀, wU e) + (wU s(s, u) + wU s(s, v)) =
              (∑ e ∈ E₀, wU e) + ∑ e ∈ ({s(s, u), s(s, v)} : Finset (Sym2 U)), wU e := by
            rw [Finset.sum_pair hpair_ne]
          _ = ∑ e ∈ E₀ ∪ ({s(s, u), s(s, v)} : Finset (Sym2 U)), wU e :=
            (Finset.sum_union hdisj).symm
          _ ≤ ∑ e ∈ G.edgeFinset, wU e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun e _ _ => sym2_dist_nonneg e
      have htri : wU' s(u', v') ≤ wU s(s, u) + wU s(s, v) := by
        change dist (u' : EuclideanSpace ℝ (Fin 2)) (v' : EuclideanSpace ℝ (Fin 2)) ≤
          dist (s : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) +
          dist (s : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
        have hu_eq : (u' : EuclideanSpace ℝ (Fin 2)) = (u : EuclideanSpace ℝ (Fin 2)) :=
          congrArg Subtype.val hu'
        have hv_eq : (v' : EuclideanSpace ℝ (Fin 2)) = (v : EuclideanSpace ℝ (Fin 2)) :=
          congrArg Subtype.val hv'
        rw [hu_eq, hv_eq, dist_comm (s : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))]
        exact dist_triangle _ _ _
      have hgoal : ∑ e ∈ H.edgeFinset, wU' e ≤ ∑ e ∈ G.edgeFinset, wU e := by
        linarith
      convert hgoal

private lemma exists_pruned_tree (P Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hPQ : P ⊆ Q) (hP : 2 ≤ P.card) (G : SimpleGraph Q) (hG : G.Connected) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ U ∧ U ⊆ Q ∧
      ∃ T : SimpleGraph U, T.IsTree ∧
        (∀ v : U, (v : EuclideanSpace ℝ (Fin 2)) ∉ P → 3 ≤ T.degree v) ∧
        (∑ e ∈ T.edgeFinset, Sym2.lift ⟨(dist : U → U → ℝ), dist_comm⟩ e) ≤
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩ e := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    have hQcard : 2 ≤ Q.card := hP.trans (Finset.card_le_card hPQ)
    have : Nonempty Q := (Finset.card_pos.mp (by omega)).to_subtype
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have hT_le : (∑ e ∈ T.edgeFinset, Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩ e) ≤
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩ e :=
      Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG)
        fun e _ _ => sym2_dist_nonneg e
    by_cases hall : ∀ v : Q, (v : EuclideanSpace ℝ (Fin 2)) ∉ P → 3 ≤ T.degree v
    · exact ⟨Q, hPQ, Finset.Subset.rfl, T, hT, hall, hT_le⟩
    · push Not at hall
      obtain ⟨s, hsP, hsdeg⟩ := hall
      have hP_sub : P ⊆ Q.erase (s : EuclideanSpace ℝ (Fin 2)) := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hsP (h ▸ hx), hPQ hx⟩
      obtain ⟨H, hHconn, hHle⟩ := erase_steiner_deg_le_two Q hQcard T hT.connected s (by omega)
      obtain ⟨U, hPU, hUQ', T', hT', hall', hT'le⟩ :=
        ih (Q.erase (s : EuclideanSpace ℝ (Fin 2))) (Finset.erase_ssubset s.2) hP_sub H hHconn
      exact ⟨U, hPU, hUQ'.trans (Finset.erase_subset _ _), T', hT', hall',
        (hT'le.trans hHle).trans hT_le⟩

private lemma steiner_card_le_sub_two (P U : Finset (EuclideanSpace ℝ (Fin 2)))
    (hPU : P ⊆ U) (hP : 2 ≤ P.card) (T : SimpleGraph U) (hT : T.IsTree)
    (hdeg3 : ∀ v : U, (v : EuclideanSpace ℝ (Fin 2)) ∉ P → 3 ≤ T.degree v) :
    (U \ P).card ≤ P.card - 2 := by
  have hUcard : 2 ≤ U.card := hP.trans (Finset.card_le_card hPU)
  have hdeg1 : ∀ v : U, 1 ≤ T.degree v := by
    intro v
    have hF : 1 < Fintype.card U := by
      rw [Fintype.card_coe]
      omega
    obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card hF v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hwv
    | @cons _ u _ h _ =>
      exact Finset.card_pos.mpr ⟨u, by simpa using h⟩
  have hlow : ∀ v : U, 1 + (if (v : EuclideanSpace ℝ (Fin 2)) ∉ P then 2 else 0) ≤ T.degree v := by
    intro v
    by_cases hv : (v : EuclideanSpace ℝ (Fin 2)) ∈ P
    · simp only [hv, not_true_eq_false, ↓reduceIte, add_zero]
      exact hdeg1 v
    · simp only [hv, not_false_eq_true, ↓reduceIte]
      have := hdeg3 v hv
      omega
  have hsum_le : ∑ v : U, (1 + if (v : EuclideanSpace ℝ (Fin 2)) ∉ P then 2 else 0) ≤
      ∑ v : U, T.degree v := Finset.sum_le_sum fun v _ => hlow v
  have hfilter_card : (Finset.univ.filter fun v : U => (v : EuclideanSpace ℝ (Fin 2)) ∉ P).card =
      (U \ P).card := by
    refine Finset.card_bij (fun v _ => (v : EuclideanSpace ℝ (Fin 2))) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_sdiff.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hxU, hxP⟩ := Finset.mem_sdiff.mp hx
      exact ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP⟩, rfl⟩
  have hsum_lhs : ∑ v : U, (1 + if (v : EuclideanSpace ℝ (Fin 2)) ∉ P then 2 else 0) =
      U.card + 2 * (U \ P).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hfilter_card,
      smul_eq_mul, mul_comm]
  have hshake : ∑ v : U, T.degree v = 2 * T.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges T
  have htree_edges : T.edgeFinset.card + 1 = U.card := by
    simpa using hT.card_edgeFinset
  have hpart : (U \ P).card + P.card = U.card := Finset.card_sdiff_add_card_eq_card hPU
  omega

private lemma mstLength_three_le (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P.card = 3) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P = {a, b, c} ∧
      dist a c ≤ dist a b ∧ dist b c ≤ dist a b ∧
      mstLength P ≤ dist a c + dist b c := by
  have ordered : ∀ x y z : EuclideanSpace ℝ (Fin 2),
      x ≠ y → x ≠ z → y ≠ z → P = {x, y, z} →
      dist x z ≤ dist x y → dist y z ≤ dist x y →
      mstLength P ≤ dist x z + dist y z := by
    intro x y z _ hxz hyz hPeq _ _
    have hxP : x ∈ P := by simp [hPeq]
    have hyP : y ∈ P := by simp [hPeq]
    have hzP : z ∈ P := by simp [hPeq]
    let x' : P := ⟨x, hxP⟩
    let y' : P := ⟨y, hyP⟩
    let z' : P := ⟨z, hzP⟩
    have hx'z' : x' ≠ z' := fun h => hxz (congrArg Subtype.val h)
    have hy'z' : y' ≠ z' := fun h => hyz (congrArg Subtype.val h)
    let G : SimpleGraph P := SimpleGraph.fromEdgeSet {s(x', z'), s(y', z')}
    have hadj_xz : G.Adj x' z' := by simp [G, hx'z']
    have hadj_yz : G.Adj y' z' := by simp [G, hy'z']
    have hconn : G.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨z', fun w => ?_⟩
      have hw : (w : EuclideanSpace ℝ (Fin 2)) ∈ ({x, y, z} : Finset _) := hPeq ▸ w.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw
      · have : w = x' := Subtype.ext hw
        rw [this]; exact hadj_xz.symm.reachable
      · have : w = y' := Subtype.ext hw
        rw [this]; exact hadj_yz.symm.reachable
      · have : w = z' := Subtype.ext hw
        rw [this]
    have hsub : G.edgeFinset ⊆ ({s(x', z'), s(y', z')} : Finset (Sym2 P)) := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      have he' : e ∈ (SimpleGraph.fromEdgeSet {s(x', z'), s(y', z')}).edgeSet := he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
      simpa using he'.1
    let wP : Sym2 P → ℝ := Sym2.lift ⟨(dist : P → P → ℝ), dist_comm⟩
    have hmstG : mstLength P ≤ ∑ e ∈ G.edgeFinset, wP e := by
      convert mst_le_graph P G hconn
    calc
      mstLength P ≤ ∑ e ∈ G.edgeFinset, wP e := hmstG
      _ ≤ ∑ e ∈ ({s(x', z'), s(y', z')} : Finset (Sym2 P)), wP e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => sym2_dist_nonneg e
      _ ≤ wP s(x', z') + wP s(y', z') := by
        by_cases hm : (s(x', z') : Sym2 P) ∈ ({s(y', z')} : Finset (Sym2 P))
        · rw [Finset.insert_eq_of_mem hm, Finset.sum_singleton]
          linarith [sym2_dist_nonneg s(x', z')]
        · rw [Finset.sum_insert hm, Finset.sum_singleton]
      _ = dist x z + dist y z := rfl
  obtain ⟨x, y, z, hxy, hxz, hyz, hPeq⟩ := Finset.card_eq_three.mp hP
  rcases le_total (dist x y) (dist x z) with h1 | h1
  · rcases le_total (dist x z) (dist y z) with h2 | h2
    · have hp : P = {y, z, x} := by ext t; simp [hPeq]; tauto
      have hd1 : dist y x ≤ dist y z := by rw [dist_comm y x]; exact h1.trans h2
      exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, hp, hd1, by rw [dist_comm z x]; exact h2,
        ordered y z x hyz hxy.symm hxz.symm hp hd1 (by rw [dist_comm z x]; exact h2)⟩
    · have hp : P = {x, z, y} := by ext t; simp [hPeq]; tauto
      have hd2 : dist z y ≤ dist x z := by rw [dist_comm z y]; exact h2
      exact ⟨x, z, y, hxz, hxy, hyz.symm, hp, h1, hd2,
        ordered x z y hxz hxy hyz.symm hp h1 hd2⟩
  · rcases le_total (dist x y) (dist y z) with h2 | h2
    · have hp : P = {y, z, x} := by ext t; simp [hPeq]; tauto
      have hd1 : dist y x ≤ dist y z := by rw [dist_comm y x]; exact h2
      have hd2 : dist z x ≤ dist y z := by rw [dist_comm z x]; exact h1.trans h2
      exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, hp, hd1, hd2,
        ordered y z x hyz hxy.symm hxz.symm hp hd1 hd2⟩
    · exact ⟨x, y, z, hxy, hxz, hyz, hPeq, h1, h2, ordered x y z hxy hxz hyz hPeq h1 h2⟩

private lemma star_three_le_tree (P U : Finset (EuclideanSpace ℝ (Fin 2)))
    (a b c x : EuclideanSpace ℝ (Fin 2))
    (hPcard : P.card = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hPeq : P = {a, b, c})
    (hPU : P ⊆ U) (hsdiff : U \ P = {x})
    (T : SimpleGraph U) (hdeg3 : ∀ v : U, (v : EuclideanSpace ℝ (Fin 2)) ∉ P → 3 ≤ T.degree v) :
    dist x a + dist x b + dist x c ≤
      ∑ e ∈ T.edgeFinset, Sym2.lift ⟨(dist : U → U → ℝ), dist_comm⟩ e := by
  have hxmem : x ∈ U \ P := hsdiff ▸ Finset.mem_singleton_self x
  obtain ⟨hxU, hxP⟩ := Finset.mem_sdiff.mp hxmem
  have hUcard : U.card = 4 := by
    have hpart := Finset.card_sdiff_add_card_eq_card hPU
    have hscard : (U \ P).card = 1 := by rw [hsdiff, Finset.card_singleton]
    omega
  have haP : a ∈ P := by simp [hPeq]
  have hbP : b ∈ P := by simp [hPeq]
  have hcP : c ∈ P := by simp [hPeq]
  let x' : U := ⟨x, hxU⟩
  let a' : U := ⟨a, hPU haP⟩
  let b' : U := ⟨b, hPU hbP⟩
  let c' : U := ⟨c, hPU hcP⟩
  have hnsub : T.neighborFinset x' ⊆ Finset.univ.erase x' := by
    intro v hv
    have hadj : T.Adj x' v := by simpa using hv
    exact Finset.mem_erase.mpr ⟨(T.ne_of_adj hadj).symm, Finset.mem_univ v⟩
  have hncard : (Finset.univ.erase x').card ≤ (T.neighborFinset x').card := by
    have herase : (Finset.univ.erase x').card = U.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x'), Finset.card_univ, Fintype.card_coe]
    have hxdeg : 3 ≤ (T.neighborFinset x').card := hdeg3 x' hxP
    omega
  have hneq : T.neighborFinset x' = Finset.univ.erase x' :=
    Finset.eq_of_subset_of_card_le hnsub hncard
  have hadj_of_memP : ∀ y : U, (y : EuclideanSpace ℝ (Fin 2)) ∈ P → T.Adj x' y := by
    intro y hyP
    have hyx : y ≠ x' := by
      intro h
      apply hxP
      have hv : (y : EuclideanSpace ℝ (Fin 2)) = x := congrArg Subtype.val h
      rwa [← hv]
    have hmem : y ∈ T.neighborFinset x' := hneq ▸ Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
    simpa using hmem
  have hxa : T.Adj x' a' := hadj_of_memP a' haP
  have hxb : T.Adj x' b' := hadj_of_memP b' hbP
  have hxc : T.Adj x' c' := hadj_of_memP c' hcP
  have he_ab : (s(x', a') : Sym2 U) ≠ s(x', b') := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hab (congrArg Subtype.val h)
    · have hv : x = b := congrArg Subtype.val h
      exact hxP (hv ▸ hbP)
  have he_ac : (s(x', a') : Sym2 U) ≠ s(x', c') := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hac (congrArg Subtype.val h)
    · have hv : x = c := congrArg Subtype.val h
      exact hxP (hv ▸ hcP)
  have he_bc : (s(x', b') : Sym2 U) ≠ s(x', c') := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hbc (congrArg Subtype.val h)
    · have hv : x = c := congrArg Subtype.val h
      exact hxP (hv ▸ hcP)
  have hsub3 : ({s(x', a'), s(x', b'), s(x', c')} : Finset (Sym2 U)) ⊆ T.edgeFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact SimpleGraph.mem_edgeFinset.mpr hxa
    · exact SimpleGraph.mem_edgeFinset.mpr hxb
    · exact SimpleGraph.mem_edgeFinset.mpr hxc
  let wU : Sym2 U → ℝ := Sym2.lift ⟨(dist : U → U → ℝ), dist_comm⟩
  calc
    dist x a + dist x b + dist x c =
        wU s(x', a') + (wU s(x', b') + wU s(x', c')) := by ring_nf; rfl
    _ = ∑ e ∈ ({s(x', a'), s(x', b'), s(x', c')} : Finset (Sym2 U)), wU e := by
      rw [Finset.sum_insert (by simp [he_ab, he_ac]), Finset.sum_pair he_bc]
    _ ≤ ∑ e ∈ T.edgeFinset, wU e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun e _ _ => sym2_dist_nonneg e

end Pruning

theorem main : H1 → H2 → type_of% @OMA.S_mo_144081.main := by
  classical
  intro h1 h2 P hP
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  apply le_csInf (show {L | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), L = mstLength (P ∪ S)}.Nonempty from
    ⟨_, ∅, rfl⟩)
  rintro _ ⟨S, rfl⟩
  have hPSne : (P ∪ S).Nonempty := hPne.mono Finset.subset_union_left
  obtain ⟨G, hGconn, hGcost⟩ := mst_attained (P ∪ S) hPSne
  obtain ⟨U, hPU, _, T, hT, hdeg3, hTle⟩ :=
    exists_pruned_tree P (P ∪ S) Finset.subset_union_left hP G hGconn
  have hScard : (U \ P).card ≤ P.card - 2 := steiner_card_le_sub_two P U hPU hP T hT hdeg3
  have hU_le_PS : mstLength U ≤ mstLength (P ∪ S) :=
    (mst_le_graph U T hT.connected).trans (hGcost ▸ hTle)
  have hsqrt : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  by_cases h4 : 4 ≤ P.card
  · have hUeq : P ∪ (U \ P) = U := Finset.union_sdiff_of_subset hPU
    exact (hUeq ▸ h2 P (U \ P) h4 Finset.disjoint_sdiff hScard).trans hU_le_PS
  · by_cases hs0 : (U \ P).card = 0
    · have hs_empty : U \ P = ∅ := Finset.card_eq_zero.mp hs0
      have hUeq : U = P := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs_empty) hPU
      have hnonneg : 0 ≤ mstLength P := mstLength_nonneg P hPne
      have hPlen : mstLength P ≤ mstLength (P ∪ S) := hUeq ▸ hU_le_PS
      nlinarith
    · have hP3 : P.card = 3 := by omega
      have hs1 : (U \ P).card = 1 := by omega
      obtain ⟨x, hsx⟩ := Finset.card_eq_one.mp hs1
      obtain ⟨a, b, c, hab, hac, hbc, hPeq, hdac, hdbc, hmst3⟩ := mstLength_three_le P hP3
      have hstar : dist x a + dist x b + dist x c ≤ mstLength (P ∪ S) :=
        (star_three_le_tree P U a b c x hP3 hab hac hbc hPeq hPU hsx T hdeg3).trans (hGcost ▸ hTle)
      have hfp : Real.sqrt 3 / 2 * (dist a c + dist b c) ≤ dist x a + dist x b + dist x c :=
        h1 a b c x hdac hdbc
      have hpos : 0 ≤ Real.sqrt 3 / 2 := by positivity
      calc
        Real.sqrt 3 / 2 * mstLength P ≤ Real.sqrt 3 / 2 * (dist a c + dist b c) :=
          mul_le_mul_of_nonneg_left hmst3 hpos
        _ ≤ dist x a + dist x b + dist x c := hfp
        _ ≤ mstLength (P ∪ S) := hstar

end OMA.R_mo_144081_R2
