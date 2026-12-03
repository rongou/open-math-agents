import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1

/-!
# Excluding degree excess two in a vertex-6-critical graph

We specialize the end-block argument in Proposition 3 of A. V. Kostochka and
M. Stiebitz, *A list version of Dirac's theorem on the number of edges in
colour-critical graphs*, Journal of Graph Theory 39 (2002), 165–177,
https://doi.org/10.1002/jgt.998.

Force distinct colours on the at most two vertices of degree greater than five
and take a minimal set on which this fails. An end block of the low vertices
has an uncolourable degree-list assignment. Its lists are equal, and the block
is complete by the Lovász form of Brooks' theorem. Its interior therefore has
a common closed neighbourhood of size six. A missing edge in that neighbourhood
allows us to reuse a boundary colour and extend a colouring over the interior.

The reduction is due to @shunendo181-boop. The greedy ordering and Lovász cherry
argument below are adapted from section 4
of @carterleffen's `proofs/opg-behzads-conjecture.R2.H1.R1.H2.lean`.
-/
namespace OMA.DiracTwo
open SimpleGraph
variable {V : Type} [Fintype V]

open Classical in
/-- Degree of a vertex with classical decidability. -/
private noncomputable def dg (H : SimpleGraph V) (z : V) : ℕ :=
  (Finset.univ.filter (H.Adj z)).card

private lemma dg_eq_card {H : SimpleGraph V} (z : V) [DecidablePred (H.Adj z)] :
    dg H z = (Finset.univ.filter (H.Adj z)).card := by
  unfold dg; congr 1; ext; simp

private lemma induce_reachable_of_base_walk {W : Type} {H : SimpleGraph W} {Q : Set W}
    {a b : W} (p : H.Walk a b) (hQ : ∀ v ∈ p.support, v ∈ Q) :
    (H.induce Q).Reachable ⟨a, hQ a (Walk.start_mem_support p)⟩
      ⟨b, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x ∈ Q := hQ x (by simp)
    have hy : y ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

private lemma induce_reachable_of_walk {W : Type} {H : SimpleGraph W} {P Q : Set W}
    {a b : P} (p : (H.induce P).Walk a b) (hQ : ∀ v ∈ p.support, v.1 ∈ Q) :
    (H.induce Q).Reachable ⟨a.1, hQ a (Walk.start_mem_support p)⟩
      ⟨b.1, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x.1 ∈ Q := hQ x (by simp)
    have hy : y.1 ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

/-- Reverse-distance greedy list colouring of a connected subset `T` towards root `r ∈ T`,
extending any proper colouring `c₀` on `V \ T` to all of `V \ {r}`. -/
private lemma color_connected_to_root {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset (Fin 5)) (r : V) :
    ∀ (n : ℕ) (T : Finset V), T.card = n → ∀ (hr : r ∈ T),
      (∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩) →
      (∀ v ∈ T, v ≠ r → dg G v ≤ (L v).card) →
      ∀ c₀ : V → Fin 5, (∀ u ∉ T, ∀ v ∉ T, G.Adj u v → c₀ u ≠ c₀ v) →
      ∃ c : V → Fin 5,
        (∀ v ∉ T, c v = c₀ v) ∧
        (∀ v ∈ T, v ≠ r → c v ∈ L v) ∧
        (∀ u v, G.Adj u v → u ≠ r → v ≠ r → c u ≠ c v) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hcard hr hreach hdeg c₀ hc₀
  by_cases hall : ∀ w ∈ T, w = r
  · refine ⟨c₀, fun _ _ => rfl, fun v hv hne => absurd (hall v hv) hne, ?_⟩
    intro u v huv hur hvr
    have hu : u ∉ T := fun h => hur (hall u h)
    have hv : v ∉ T := fun h => hvr (hall v h)
    exact hc₀ u hu v hv huv
  push Not at hall
  obtain ⟨w₀, hw₀T, hw₀ne⟩ := hall
  set GT := G.induce (T : Set V) with hGT
  have hexw : ∀ v (hv : v ∈ T), ∃ k, ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = k := by
    intro v hv
    obtain ⟨p⟩ := hreach v hv
    exact ⟨p.length, p, rfl⟩
  let distT : V → ℕ := fun v => if hv : v ∈ T then Nat.find (hexw v hv) else 0
  have hdist_spec : ∀ v (hv : v ∈ T), ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = distT v := by
    intro v hv; simp only [distT, dif_pos hv]; exact Nat.find_spec (hexw v hv)
  have hdist_min : ∀ v (hv : v ∈ T) (p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩), distT v ≤ p.length := by
    intro v hv p; simp only [distT, dif_pos hv]; exact Nat.find_min' (hexw v hv) ⟨p, rfl⟩
  have hdist_r : distT r = 0 :=
    Nat.eq_zero_of_le_zero (hdist_min r hr Walk.nil)
  have hdist_pos : ∀ v (hv : v ∈ T), v ≠ r → 1 ≤ distT v := by
    intro v hv hne
    obtain ⟨p, hp⟩ := hdist_spec v hv
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  obtain ⟨u, huT, humax⟩ := Finset.exists_max_image T distT ⟨r, hr⟩
  have hdu1 : 1 ≤ distT u := (hdist_pos w₀ hw₀T hw₀ne).trans (humax w₀ hw₀T)
  have hune : u ≠ r := fun h => by rw [h, hdist_r] at hdu1; omega
  set T' := T.erase u with hT'
  have hr' : r ∈ T' := Finset.mem_erase.mpr ⟨hune.symm, hr⟩
  have hcard' : T'.card < n := by
    rw [← hcard, hT', Finset.card_erase_of_mem huT]
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
    omega
  -- `u` has a neighbour in `T'`, obtained from the last step of a shortest walk `r → u`.
  have hu_nb : ∃ w ∈ T', G.Adj u w := by
    obtain ⟨pu, _⟩ := hdist_spec u huT
    cases pu.reverse with
    | nil => exact absurd rfl hune
    | @cons _ w _ hadj _ =>
      have hwu : w.1 ≠ u := (G.ne_of_adj hadj).symm
      exact ⟨w.1, Finset.mem_erase.mpr ⟨hwu, w.2⟩, hadj⟩
  -- Every `v ∈ T'` remains reachable from `r` inside `G[T']`.
  have hreach' : ∀ v (hv : v ∈ T'), (G.induce (T' : Set V)).Reachable ⟨r, hr'⟩ ⟨v, hv⟩ := by
    intro v hv'
    have hvT : v ∈ T := Finset.mem_of_mem_erase hv'
    have hvu : v ≠ u := (Finset.mem_erase.mp hv').1
    obtain ⟨pv, hpv⟩ := hdist_spec v hvT
    have hnot_u : ⟨u, huT⟩ ∉ pv.support := by
      intro hmem
      have hspec := Walk.take_spec pv hmem
      have hlen := congrArg Walk.length hspec
      rw [Walk.length_append] at hlen
      have hdrop_pos : 1 ≤ (pv.dropUntil ⟨u, huT⟩ hmem).length := by
        cases pv.dropUntil ⟨u, huT⟩ hmem with
        | nil => exact absurd rfl hvu
        | cons _ _ => simp
      have hle_take : distT u ≤ (pv.takeUntil ⟨u, huT⟩ hmem).length :=
        hdist_min u huT (pv.takeUntil ⟨u, huT⟩ hmem)
      have hmax_v : distT v ≤ distT u := humax v hvT
      omega
    have hQ : ∀ x ∈ pv.support, x.1 ∈ (T' : Set V) := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, x.2⟩
      intro hxu
      have hxe : x = ⟨u, huT⟩ := Subtype.ext hxu
      exact hnot_u (hxe ▸ hx)
    exact induce_reachable_of_walk pv hQ
  -- Colour `u` avoiding already-coloured neighbours in `V \ T`.
  obtain ⟨w, hwT', huw⟩ := hu_nb
  have hwT : w ∈ T := Finset.mem_of_mem_erase hwT'
  set Nout := Finset.univ.filter (fun v => G.Adj u v ∧ v ∉ T) with hNout
  have hNout_card : Nout.card < (L u).card := by
    have hsub : Nout ⊆ (Finset.univ.filter (G.Adj u)).erase w := by
      intro v hv
      simp only [hNout, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hv.2 (h ▸ hwT), hv.1⟩
    have hmw : w ∈ Finset.univ.filter (G.Adj u) := by simp [huw]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmw] at h1
    have hd := hdeg u huT hune
    rw [dg_eq_card] at hd
    have hpos : 1 ≤ (Finset.univ.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨w, hmw⟩
    omega
  set Forb := Nout.image c₀ with hForb
  obtain ⟨col, hcol_mem, hcol_not⟩ : ∃ col ∈ L u, col ∉ Forb := by
    by_contra! h
    have := Finset.card_le_card (show L u ⊆ Forb from h)
    have hbound := Finset.card_image_le (s := Nout) (f := c₀)
    dsimp only [Forb] at *
    omega
  have hcol_ne : ∀ v, v ∉ T → G.Adj u v → col ≠ c₀ v := by
    intro v hv huv h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNout, huv, hv], h.symm⟩)
  let c₁ : V → Fin 5 := Function.update c₀ u col
  have hc₁ : ∀ a ∉ T', ∀ b ∉ T', G.Adj a b → c₁ a ≠ c₁ b := by
    intro a ha b hb hab
    have ha' : a = u ∨ a ∉ T := by
      by_cases h : a = u
      · exact Or.inl h
      · exact Or.inr (fun hT => ha (Finset.mem_erase.mpr ⟨h, hT⟩))
    have hb' : b = u ∨ b ∉ T := by
      by_cases h : b = u
      · exact Or.inl h
      · exact Or.inr (fun hT => hb (Finset.mem_erase.mpr ⟨h, hT⟩))
    rcases ha' with rfl | haT <;> rcases hb' with rfl | hbT
    · exact absurd hab (G.loopless.irrefl _)
    · have hbu : b ≠ a := fun h => hbT (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne hbu]
      exact hcol_ne b hbT hab
    · have hau : a ≠ b := fun h => haT (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne hau]
      exact (hcol_ne a haT hab.symm).symm
    · have hau : a ≠ u := fun h => haT (h ▸ huT)
      have hbu : b ≠ u := fun h => hbT (h ▸ huT)
      simp only [c₁, Function.update_of_ne hau, Function.update_of_ne hbu]
      exact hc₀ a haT b hbT hab
  obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := ih T'.card hcard' T' rfl hr' hreach'
    (fun v hv => hdeg v (Finset.mem_of_mem_erase hv)) c₁ hc₁
  refine ⟨c, ?_, ?_, hc_prop⟩
  · intro v hv
    have hvu : v ≠ u := fun h => hv (h ▸ huT)
    have hv' : v ∉ T' := fun h => hv (Finset.mem_of_mem_erase h)
    rw [hc_out v hv']
    dsimp only [c₁]
    rw [Function.update_of_ne hvu]
  · intro v hv hvr
    by_cases hvu : v = u
    · subst hvu
      have hu' : v ∉ T' := Finset.notMem_erase v T
      rw [hc_out v hu']
      dsimp only [c₁]
      rw [Function.update_self]
      exact hcol_mem
    · exact hc_lt v (Finset.mem_erase.mpr ⟨hvu, hv⟩) hvr

/-- A proper cut-component pair `(c, C)` of a graph `H`: `c ∉ C`, `C` is a nonempty proper
union of components of `H - c` (in fact connected), with no edges between `C` and `W \ (C ∪ {c})`. -/
private def IsCutComp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (c : W) (C : Finset W) : Prop :=
  c ∉ C ∧ C.Nonempty ∧ ((Finset.univ.erase c) \ C).Nonempty ∧
  (∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C ∨ v = c)

/-- If `c` is a cut-vertex of `H` and `u₀ ≠ c`, the connected component of `u₀` in `H - c`
forms a cut-component pair `(c, C)` with `u₀ ∈ C`. -/
private lemma cutComp_of_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (c : W) (hcut : ¬ (H.induce {w | w ≠ c}).Connected)
    (u₀ : W) (hu₀ : u₀ ≠ c) :
    ∃ C : Finset W, IsCutComp H c C ∧ u₀ ∈ C ∧
      ∀ v, v ∈ C ↔ ∃ hv : v ≠ c, (H.induce {w | w ≠ c}).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩ := by
  classical
  set Hc := H.induce {w : W | w ≠ c} with hHc
  have hne : Nonempty {w : W | w ≠ c} := ⟨⟨u₀, hu₀⟩⟩
  have hdis : ∃ w₀ : {w : W | w ≠ c}, ¬ Hc.Reachable ⟨u₀, hu₀⟩ w₀ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨⟨w₀, hw₀⟩, hw₀_not⟩ := hdis
  let C : Finset W := Finset.univ.filter (fun v => ∃ hv : v ≠ c, Hc.Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
  · exact ⟨u₀, by simp [C, hu₀]⟩
  · refine ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw₀, Finset.mem_univ _⟩, ?_⟩⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨_, hr⟩; exact hw₀_not hr
  · intro u hu v huv
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨huc, hreach_u⟩ := hu
    by_cases hvc : v = c
    · exact Or.inr hvc
    · refine Or.inl ?_
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvc, hreach_u.trans (Adj.reachable (show Hc.Adj ⟨u, huc⟩ ⟨v, hvc⟩ from huv))⟩
  · simp [C, hu₀]
  · intro v; simp [C]

/-- Minimal cut-component lemma (Lovász): if `(c, C)` is a cut-component pair of connected `H`
with no cut-component pair `(c', C')` having `C' ⊂ C`, then no vertex of `C` is a cut-vertex of `H`. -/
private lemma minimal_cutComp_no_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) {c : W} {C : Finset W}
    (hCC : IsCutComp H c C)
    (hmin : ∀ c' C', IsCutComp H c' C' → ¬ (C' ⊂ C)) :
    ∀ x ∈ C, (H.induce {w | w ≠ x}).Connected := by
  classical
  intro x hxC
  by_contra hcut
  have hcx : c ≠ x := fun h => hCC.1 (h ▸ hxC)
  set Hx := H.induce {w : W | w ≠ x} with hHx
  -- Every vertex `w ∉ C` reaches `c` in `H - x`.
  have hout_reach : ∀ w (hw : w ∉ C), Hx.Reachable ⟨w, fun h => hw (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
    intro w hw
    have aux : ∀ a d (p : H.Walk a d) (hd : d = c) (ha : a ∉ C),
        Hx.Reachable ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
      intro a d p
      induction p with
      | nil =>
        intro hd ha
        subst hd
        exact Reachable.refl _
      | @cons a b d hab rest ih =>
        intro hd ha
        by_cases hac : a = c
        · subst hac; exact Reachable.refl _
        · have hb : b ∉ C := by
            intro hbC
            rcases hCC.2.2.2 b hbC a hab.symm with haC | rfl
            · exact ha haC
            · exact hac rfl
          have hstep : Hx.Adj ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨b, fun h => hb (h ▸ hxC)⟩ := hab
          exact (Adj.reachable hstep).trans (ih hd hb)
    obtain ⟨p⟩ := hconn w c
    exact aux w c p rfl hw
  -- Since `H - x` is disconnected, some `u₀ ≠ x` cannot reach `c` in `H - x`.
  have hne_x : Nonempty {w : W | w ≠ x} := ⟨⟨c, hcx⟩⟩
  have hdis : ∃ u₀ : {w : W | w ≠ x}, ¬ Hx.Reachable u₀ ⟨c, hcx⟩ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).trans (hall b).symm⟩
  obtain ⟨⟨u₀, hu₀⟩, hu₀_not⟩ := hdis
  obtain ⟨C', hC', _, hC'_iff⟩ := cutComp_of_cutVertex x hcut u₀ hu₀
  have hsub : C' ⊆ C := by
    intro w hw
    by_contra hwC
    obtain ⟨hwx, hreach_u₀w⟩ := (hC'_iff w).mp hw
    exact hu₀_not (hreach_u₀w.trans (hout_reach w hwC))
  have hssub : C' ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hC'.1 (heq ▸ hxC)⟩
  exact hmin x C' hC' hssub

/-- Every non-complete 2-connected graph of minimum degree at least three has a cherry `x - y - z` with
`¬ G.Adj x z` and `G - {x, z}` connected. -/
private lemma exists_good_cherry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hmin : ∀ v, 3 ≤ dg G v) (hnon : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) (h2conn : ∀ x : V, (G.induce {v | v ≠ x}).Connected) :
    ∃ y x z : V, x ≠ z ∧ G.Adj y x ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      (G.induce {v | v ≠ x ∧ v ≠ z}).Connected := by
  classical
  -- First suppose that deleting any two vertices preserves connectivity.
  by_cases h3conn : ∀ a b : V, (G.induce {v | v ≠ a ∧ v ≠ b}).Connected
  · by_contra hno
    push Not at hno
    have hcl : ∀ y x z, x ≠ z → G.Adj y x → G.Adj y z → G.Adj x z := by
      intro y x z hxz hyx hyz
      by_contra hnot
      exact hno y x z hxz hyx hyz hnot (h3conn x z)
    obtain ⟨u, v, huv, hnon⟩ := hnon
    have walk_clique {r t : V} (p : G.Walk r t) : r = t ∨ G.Adj r t := by
      induction p with
      | nil => exact Or.inl rfl
      | @cons r s t hrs _ ih =>
        rcases ih with rfl | hst
        · exact Or.inr hrs
        · by_cases h : r = t
          · exact Or.inl h
          · exact Or.inr (hcl s r t h hrs.symm hst)
    exact (walk_clique (hconn u v).some).elim huv hnon
  -- Now choose a separating pair `{a, b}`.
  push Not at h3conn
  obtain ⟨a, b, hab_cut⟩ := h3conn
  have hab : a ≠ b := by
    rintro rfl
    have heq : {v : V | v ≠ a ∧ v ≠ a} = {v : V | v ≠ a} := by ext v; simp
    rw [heq] at hab_cut
    exact hab_cut (h2conn a)
  let W := {v : V | v ≠ a}
  set H : SimpleGraph W := G.induce W with hH
  have hHconn : H.Connected := h2conn a
  let bW : W := ⟨b, hab.symm⟩
  have hbW_cut : ¬ (H.induce {w : W | w ≠ bW}).Connected := by
    intro hconn_Hb
    apply hab_cut
    have hne : Nonempty {v : V | v ≠ a ∧ v ≠ b} := by
      obtain ⟨⟨⟨v, hva⟩, hvb⟩⟩ := hconn_Hb.nonempty
      exact ⟨⟨v, hva, fun h => hvb (Subtype.ext h)⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : (⟨u.1, u.2.1⟩ : W) ≠ bW := fun h => u.2.2 (congrArg Subtype.val h)
    have hv : (⟨v.1, v.2.1⟩ : W) ≠ bW := fun h => v.2.2 (congrArg Subtype.val h)
    obtain ⟨p⟩ := hconn_Hb ⟨⟨u.1, u.2.1⟩, hu⟩ ⟨⟨v.1, v.2.1⟩, hv⟩
    have hwalk : ∀ x y : {w : W | w ≠ bW}, (H.induce {w : W | w ≠ bW}).Walk x y →
        (G.induce {v : V | v ≠ a ∧ v ≠ b}).Reachable
          ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
          ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩ := by
      intro x y q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x' y' z' hxy _ ih =>
        have hGadj : G.Adj x'.1.1 y'.1.1 := by simpa [hH] using hxy
        exact (Adj.reachable (show (G.induce {v : V | v ≠ a ∧ v ≠ b}).Adj
          ⟨x'.1.1, x'.1.2, fun h => x'.2 (Subtype.ext h)⟩
          ⟨y'.1.1, y'.1.2, fun h => y'.2 (Subtype.ext h)⟩ from hGadj)).trans ih
    exact hwalk _ _ p
  -- Pick a cut-component pair `(c₁, C₁)` of `H` of minimum cardinality.
  have hex_pair : ∃ p : W × Finset W, IsCutComp H p.1 p.2 := by

    have hex_u : ∃ u : W, u ≠ bW := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {a, b} := by
        intro v _
        by_cases hva : v = a
        · simp [hva]
        · have := hall ⟨v, hva⟩
          have hvb : v = b := congrArg Subtype.val this
          simp [hvb]
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      rw [Finset.card_univ] at this; omega
    obtain ⟨u₀, hu₀⟩ := hex_u
    obtain ⟨C₀, hC₀, _, _⟩ := cutComp_of_cutVertex bW hbW_cut u₀ hu₀
    exact ⟨(bW, C₀), hC₀⟩
  let Pairs1 : Finset (W × Finset W) := Finset.univ.filter (fun p => IsCutComp H p.1 p.2)
  have hP1ne : Pairs1.Nonempty := by
    obtain ⟨p, hp⟩ := hex_pair
    exact ⟨p, by simp [Pairs1, hp]⟩
  obtain ⟨⟨c₁, C₁⟩, hP1mem, hP1min⟩ := Finset.exists_min_image Pairs1 (fun p => p.2.card) hP1ne
  simp only [Pairs1, Finset.mem_filter, Finset.mem_univ, true_and] at hP1mem
  have hC₁_nocut : ∀ x ∈ C₁, (H.induce {w | w ≠ x}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hP1mem fun c' C' hCC' hss => by
      have hmem : (c', C') ∈ Pairs1 := by simp [Pairs1, hCC']
      have hle := hP1min (c', C') hmem
      have hlt := Finset.card_lt_card hss
      dsimp only at hle; omega
  -- Pick a second cut-component pair `(c₂, C₂)` disjoint from `C₁` of minimum cardinality.
  have hc₁_cut : ¬ (H.induce {w : W | w ≠ c₁}).Connected := by
    intro hconn1
    obtain ⟨u₁, hu₁⟩ := hP1mem.2.1
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    have hu₁ne : u₁ ≠ c₁ := fun h => hP1mem.1 (h ▸ hu₁)
    obtain ⟨p⟩ := hconn1 ⟨u₁, hu₁ne⟩ ⟨w₁, hw₁.1⟩
    have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
        x.1 ∈ C₁ → y.1 ∈ C₁ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        intro hxC
        rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
        · exact ih hyC
        · exact absurd hyc y'.2
    exact hw₁.2 (hstay _ _ p hu₁)
  let Pairs2 : Finset (W × Finset W) :=
    Finset.univ.filter (fun p => IsCutComp H p.1 p.2 ∧ Disjoint p.2 C₁)
  have hP2ne : Pairs2.Nonempty := by
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    obtain ⟨C₀, hC₀, _, hC₀_iff⟩ := cutComp_of_cutVertex c₁ hc₁_cut w₁ hw₁.1
    have hdisj : Disjoint C₀ C₁ := by
      rw [Finset.disjoint_left]
      intro u hu0 hu1
      obtain ⟨huc, hreach⟩ := (hC₀_iff u).mp hu0
      obtain ⟨p⟩ := hreach.symm
      have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
          x.1 ∈ C₁ → y.1 ∈ C₁ := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x' y' _ hxy _ ih =>
          intro hxC
          rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
          · exact ih hyC
          · exact absurd hyc y'.2
      exact hw₁.2 (hstay _ _ p hu1)
    exact ⟨(c₁, C₀), by simp [Pairs2, hC₀, hdisj]⟩
  obtain ⟨⟨c₂, C₂⟩, hP2mem, hP2min⟩ := Finset.exists_min_image Pairs2 (fun p => p.2.card) hP2ne
  simp only [Pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hP2mem
  obtain ⟨hC₂_cc, hdisj21⟩ := hP2mem
  have hC₂_nocut : ∀ z ∈ C₂, (H.induce {w | w ≠ z}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hC₂_cc fun c' C' hCC' hss => by
      have hdisj' : Disjoint C' C₁ := Finset.disjoint_of_subset_left hss.subset hdisj21
      have hmem : (c', C') ∈ Pairs2 := by simp [Pairs2, hCC', hdisj']
      have hle := hP2min (c', C') hmem
      have hlt := Finset.card_lt_card hss
      dsimp only at hle; omega
  have hc₁_not_C₂ : c₁ ∉ C₂ := fun h => hc₁_cut (hC₂_nocut c₁ h)
  -- Each of `C₁, C₂` contains a neighbour of `a` in `G` (by 2-connectivity of `G`).
  have hex_adj_a : ∀ c C, IsCutComp H c C → ∃ u ∈ C, G.Adj a u.1 := by
    intro c C hCC
    by_contra hno
    push Not at hno
    obtain ⟨u₀, hu₀⟩ := hCC.2.1
    have hu₀ne : u₀.1 ≠ c.1 := fun h => hCC.1 (Subtype.ext h ▸ hu₀)
    have hane : a ≠ c.1 := c.2.symm
    obtain ⟨p⟩ := (h2conn c.1) ⟨u₀.1, hu₀ne⟩ ⟨a, hane⟩
    have hstay : ∀ x y : {v : V | v ≠ c.1}, (G.induce {v : V | v ≠ c.1}).Walk x y →
        (∃ hxa : x.1 ≠ a, (⟨x.1, hxa⟩ : W) ∈ C) →
        (∃ hya : y.1 ≠ a, (⟨y.1, hya⟩ : W) ∈ C) := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        rintro ⟨hxa, hxC⟩
        have hya : y'.1 ≠ a := fun h => hno ⟨x'.1, hxa⟩ hxC (h ▸ hxy.symm)
        have hHad : H.Adj ⟨x'.1, hxa⟩ ⟨y'.1, hya⟩ := hxy
        rcases hCC.2.2.2 _ hxC _ hHad with hyC | hyc
        · exact ih ⟨hya, hyC⟩
        · exact absurd (congrArg Subtype.val hyc) y'.2
    obtain ⟨haa, _⟩ := hstay _ _ p ⟨u₀.2, hu₀⟩
    exact haa rfl
  obtain ⟨x, hxC₁, hax⟩ := hex_adj_a c₁ C₁ hP1mem
  obtain ⟨z, hzC₂, haz⟩ := hex_adj_a c₂ C₂ hC₂_cc
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hdisj21 (h ▸ hzC₂) hxC₁
  have hxz_val : x.1 ≠ z.1 := fun h => hxz (Subtype.ext h)
  have hnot_adj : ¬ G.Adj x.1 z.1 := by
    intro hadj
    rcases hP1mem.2.2.2 x hxC₁ z hadj with hz1 | hzc1
    · exact Finset.disjoint_left.mp hdisj21 hzC₂ hz1
    · exact hc₁_not_C₂ (hzc1 ▸ hzC₂)
  -- Show `H - {x, z}` is connected (every `w ∈ W \ {x, z}` reaches `c₁`).
  have hc₁x : c₁ ≠ x := fun h => hP1mem.1 (h ▸ hxC₁)
  have hc₁z : c₁ ≠ z := fun h => hc₁_not_C₂ (h ▸ hzC₂)
  have hH_xz_reach : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
      (H.induce {u : W | u ≠ x ∧ u ≠ z}).Reachable ⟨w, hwx, hwz⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
    intro w hwx hwz
    by_cases hwC₁ : w ∈ C₁
    · -- Walk in `H - x` from `w ∈ C₁` to `c₁` stays in `C₁ ∪ {c₁}`, hence avoids `z`.
      obtain ⟨p⟩ := (hC₁_nocut x hxC₁) ⟨w, hwx⟩ ⟨c₁, hc₁x⟩
      have hne_z_of_in : ∀ t : W, (t ∈ C₁ ∨ t = c₁) → t ≠ z := by
        intro t ht htz
        rcases ht with h1 | h1
        · exact Finset.disjoint_left.mp hdisj21 hzC₂ (htz ▸ h1)
        · exact hc₁z (h1.symm.trans htz)
      have aux : ∀ u v : {t : W | t ≠ x}, (q : (H.induce {t : W | t ≠ x}).Walk u v) →
          v = ⟨c₁, hc₁x⟩ → (hu : u.1 ∈ C₁ ∨ u.1 = c₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, u.2, hne_z_of_in u.1 hu⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, u.2, hne_z_of_in u.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have huC : u'.1 ∈ C₁ := hu.resolve_right huc
            have hv : v'.1 ∈ C₁ ∨ v'.1 = c₁ := hP1mem.2.2.2 u'.1 huC v'.1 huv
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ ⟨v'.1, v'.2, hne_z_of_in v'.1 hv⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwx⟩ ⟨c₁, hc₁x⟩ p rfl (Or.inl hwC₁)
    · -- Walk in `H - z` from `w ∉ C₁` to `c₁` never enters `C₁` before hitting `c₁`, hence avoids `x`.
      obtain ⟨p⟩ := (hC₂_nocut z hzC₂) ⟨w, hwz⟩ ⟨c₁, hc₁z⟩
      have hne_x_of_out : ∀ t : W, t ∉ C₁ → t ≠ x := fun t ht htx => ht (htx ▸ hxC₁)
      have aux : ∀ u v : {t : W | t ≠ z}, (q : (H.induce {t : W | t ≠ z}).Walk u v) →
          v = ⟨c₁, hc₁z⟩ → (hu : u.1 ∉ C₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, hne_x_of_out u.1 hu, u.2⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, hne_x_of_out u.1 hu, u.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have hv : v'.1 ∉ C₁ := by
              intro hvC
              rcases hP1mem.2.2.2 v'.1 hvC u'.1 huv.symm with huC | rfl
              · exact hu huC
              · exact huc rfl
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ ⟨v'.1, hne_x_of_out v'.1 hv, v'.2⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwz⟩ ⟨c₁, hc₁z⟩ p rfl hwC₁
  -- Lift connectedness from `H - {x, z}` to `G - {x.1, z.1}` using `3 ≤ deg(a)`.
  refine ⟨a, x.1, z.1, hxz_val, hax, haz, hnot_adj, ?_⟩
  have hc₁_mem : c₁.1 ≠ x.1 ∧ c₁.1 ≠ z.1 :=
    ⟨fun h => hc₁x (Subtype.ext h), fun h => hc₁z (Subtype.ext h)⟩
  have hne_Gxz : Nonempty {v : V | v ≠ x.1 ∧ v ≠ z.1} := ⟨⟨c₁.1, hc₁_mem⟩⟩
  have hreach_c₁ : ∀ v : {v : V | v ≠ x.1 ∧ v ≠ z.1},
      (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable v ⟨c₁.1, hc₁_mem⟩ := by
    have hlift : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
        (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable
          ⟨w.1, fun h => hwx (Subtype.ext h), fun h => hwz (Subtype.ext h)⟩ ⟨c₁.1, hc₁_mem⟩ := by
      intro w hwx hwz
      obtain ⟨p⟩ := hH_xz_reach w hwx hwz
      have aux : ∀ u v : {t : W | t ≠ x ∧ t ≠ z},
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Walk u v →
          (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Reachable
            ⟨u.1.1, fun h => u.2.1 (Subtype.ext h), fun h => u.2.2 (Subtype.ext h)⟩
            ⟨v.1.1, fun h => v.2.1 (Subtype.ext h), fun h => v.2.2 (Subtype.ext h)⟩ := by
        intro u v q
        induction q with
        | nil => exact Reachable.refl _
        | @cons u' v' _ huv _ ih =>
          have hGadj : G.Adj u'.1.1 v'.1.1 := by simpa [hH] using huv
          exact (Adj.reachable (show (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
            ⟨u'.1.1, fun h => u'.2.1 (Subtype.ext h), fun h => u'.2.2 (Subtype.ext h)⟩
            ⟨v'.1.1, fun h => v'.2.1 (Subtype.ext h), fun h => v'.2.2 (Subtype.ext h)⟩
            from hGadj)).trans ih
      exact aux _ _ p
    intro ⟨v, hvx, hvz⟩
    by_cases hva : v = a
    · subst hva
      have hex_nb : ∃ u, G.Adj v u ∧ u ≠ x.1 ∧ u ≠ z.1 := by
        by_contra hno
        push Not at hno
        have hsub : Finset.univ.filter (G.Adj v) ⊆ {x.1, z.1} := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          by_cases h1 : u = x.1
          · simp [h1]
          · simp [hno u hu h1]
        have h1 := (Finset.card_le_card hsub).trans Finset.card_le_two
        have hlow := hmin v; rw [dg_eq_card] at hlow
        omega
      obtain ⟨u, hvu, hux, huz⟩ := hex_nb
      have hua : u ≠ v := (G.ne_of_adj hvu).symm
      have hstep : (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
          ⟨v, hvx, hvz⟩ ⟨u, hux, huz⟩ := hvu
      exact (Adj.reachable hstep).trans
        (hlift ⟨u, hua⟩ (fun h => hux (congrArg Subtype.val h))
          (fun h => huz (congrArg Subtype.val h)))
    · exact hlift ⟨v, hva⟩ (fun h => hvx (congrArg Subtype.val h))
        (fun h => hvz (congrArg Subtype.val h))
  exact ⟨fun u v => (hreach_c₁ u).trans (hreach_c₁ v).symm⟩


private def ListColorable (G : SimpleGraph V) (L : V → Finset (Fin 5)) : Prop :=
  ∃ c : V → Fin 5, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

end OMA.DiracTwo

namespace OMA.DiracTwo
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pick_outside {A B : Finset (Fin 5)} (h : B.card < A.card) :
    ∃ k ∈ A, k ∉ B := by
  by_contra! hsub
  exact (not_le_of_gt h) (Finset.card_le_card hsub)

private lemma complete_greedy (G : SimpleGraph V) (L : V → Finset (Fin 5))
    (hdeg : ∀ v, dg G v ≤ (L v).card) (T : Finset V) (r : V) (hr : r ∈ T)
    (hc : (G.induce (T : Set V)).Connected) (c₀ : V → Fin 5)
    (h₀ : ∀ u ∉ T, ∀ v ∉ T, G.Adj u v → c₀ u ≠ c₀ v)
    (hL₀ : ∀ v ∉ T, c₀ v ∈ L v)
    (hfinish : ∀ c : V → Fin 5, (∀ v ∉ T, c v = c₀ v) →
      ∃ k ∈ L r, ∀ u, G.Adj r u → k ≠ c u) : ListColorable G L := by
  classical
  obtain ⟨c, hout, hL, hproper⟩ := color_connected_to_root G L r T.card T rfl hr
    (fun v hv => hc ⟨r, hr⟩ ⟨v, hv⟩) (fun v _ _ => hdeg v) c₀ h₀
  obtain ⟨k, hk, hfree⟩ := hfinish c hout
  refine ⟨Function.update c r k, ?_, ?_⟩
  · intro v
    by_cases h : v = r
    · subst v; simpa using hk
    · rw [Function.update_of_ne h]
      by_cases hv : v ∈ T
      · exact hL v hv h
      · rw [hout v hv]; exact hL₀ v hv
  · intro u v huv
    by_cases hu : u = r <;> by_cases hv : v = r
    · exact (huv.ne (hu.trans hv.symm)).elim
    · subst u; simpa [hv] using hfree v huv
    · subst v; simpa [hu] using (hfree u huv.symm).symm
    · simpa [hu, hv] using hproper u v huv hu hv

private lemma drop_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin 5)) (c : V → Fin 5) {r x : V}
    (hdeg : dg G r ≤ (L r).card) (hrx : G.Adj r x)
    (hdrop : c x ∉ L r ∨ ∃ z, x ≠ z ∧ G.Adj r z ∧ c x = c z) :
    ∃ k ∈ L r, ∀ u, G.Adj r u → k ≠ c u := by
  let N := G.neighborFinset r
  have hx : x ∈ N := (G.mem_neighborFinset _ _).mpr hrx
  have hcard : ((N.erase x).image c).card < (L r).card := by
    have := Finset.card_image_le (s := N.erase x) (f := c)
    have hpos := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Finset.card_erase_of_mem hx] at this
    have hN : N.card = dg G r := by
      dsimp only [N]; rw [neighborFinset_eq_filter, dg_eq_card]
    omega
  obtain ⟨k, hk, hnot⟩ := pick_outside hcard
  have hfree u (hu : u ≠ x) (hru : G.Adj r u) : k ≠ c u := by
    rintro rfl
    exact hnot (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
      ⟨hu, (G.mem_neighborFinset _ _).mpr hru⟩))
  refine ⟨k, hk, fun u hu => ?_⟩
  by_cases he : u = x
  · subst u
    rcases hdrop with h | ⟨z, hxz, hrz, e⟩
    · exact fun hkc => h (hkc ▸ hk)
    · rw [e]; exact hfree z hxz.symm hrz
  · exact hfree u he hu

/-- A non-colourable degree-list assignment on a 2-connected graph has
equal lists. When those lists have at least three colours the block is complete. -/
private lemma bad_block (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset (Fin 5))
    (hdeg : ∀ v, dg G v ≤ (L v).card) (hc : G.Connected)
    (h2 : ∀ x : V, (G.induce {w | w ≠ x}).Connected)
    (h₃ : ∃ v, 3 ≤ (L v).card) (hn : ¬ ListColorable G L) :
    (∀ x y, L x = L y) ∧ (∀ x y : V, x ≠ y → G.Adj x y) := by
  classical
  have mono {x y : V} (hxy : G.Adj x y) : L x ⊆ L y := by
    intro k hk
    by_contra hky
    let T := (Finset.univ : Finset V).erase x
    have heq : (T : Set V) = {v | v ≠ x} := by ext v; simp [T]
    have hy : y ∈ T := Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_univ _⟩
    apply hn
    apply complete_greedy G L hdeg T y hy (heq ▸ h2 x) (fun _ => k)
    · intro u hu v hv huv
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hu hv
      exact (huv.ne (hu.trans hv.symm)).elim
    · intro v hv
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hv
      simpa only [hv] using hk
    · intro c hout
      have hcx : c x = k := hout x (Finset.notMem_erase _ _)
      exact drop_neighbor G L c (hdeg y) hxy.symm (Or.inl (hcx ▸ hky))
  have eqL (x y : V) : L x = L y := by
    obtain ⟨p⟩ := hc x y
    induction p with
    | nil => rfl
    | cons h _ ih => exact (Finset.Subset.antisymm (mono h) (mono h.symm)).trans ih
  refine ⟨eqL, ?_⟩
  have full (r : V) : (L r).card ≤ dg G r := by
    by_contra! h
    apply hn
    have hconn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
      have : Nonempty ((Finset.univ : Finset V) : Set V) :=
        ⟨⟨r, Finset.mem_univ _⟩⟩
      exact ⟨fun u v => induce_reachable_of_base_walk (hc u.1 v.1).some
        (fun _ _ => Finset.mem_univ _)⟩
    apply complete_greedy G L hdeg Finset.univ r (Finset.mem_univ _) hconn (fun _ => 0)
    · intro u hu; exact (hu (Finset.mem_univ _)).elim
    · intro u hu; exact (hu (Finset.mem_univ _)).elim
    · intro c _
      have hcard : ((G.neighborFinset r).image c).card < (L r).card := by
        apply lt_of_le_of_lt Finset.card_image_le
        rwa [neighborFinset_eq_filter, ← dg_eq_card]
      obtain ⟨k, hk, hnot⟩ := pick_outside hcard
      exact ⟨k, hk, fun u hu e => hnot (e ▸ Finset.mem_image_of_mem c
        ((G.mem_neighborFinset r u).mpr hu))⟩
  by_contra! hnon
  obtain ⟨v, hv⟩ := h₃
  have hmin (x : V) : 3 ≤ dg G x := (eqL v x ▸ hv).trans (full x)
  have hcV : 3 ≤ Fintype.card V := by
    have h := G.degree_lt_card_verts v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← dg_eq_card] at h
    exact (hmin v).trans h.le
  obtain ⟨y, x, z, hxz, hyx, hyz, hxz', hconn⟩ :=
    exists_good_cherry G hc hcV hmin hnon h2
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (L x).card by rw [← eqL v x]; omega)
  let T := (Finset.univ.erase x).erase z
  have heq : (T : Set V) = {w | w ≠ x ∧ w ≠ z} := by ext w; simp [T]
  apply hn
  apply complete_greedy G L hdeg T y (by simp [T, hyx.ne, hyz.ne]) (heq ▸ hconn) (fun _ => k)
  · intro u hu v hv huv
    have hout (w : V) (hw : w ∉ T) : w = x ∨ w = z := by
      by_cases hz : w = z
      · exact Or.inr hz
      · exact Or.inl (by simpa [T,hz] using hw)
    rcases hout u hu with rfl | rfl <;> rcases hout v hv with rfl | rfl
    · exact (huv.ne rfl).elim
    · exact (hxz' huv).elim
    · exact (hxz' huv.symm).elim
    · exact (huv.ne rfl).elim
  · intro w _; exact eqL x w ▸ hk
  · intro c hout
    have hcx : c x = k := hout x (by simp [T])
    have hcz : c z = k := hout z (by simp [T])
    exact drop_neighbor G L c (hdeg y) hyx (Or.inr ⟨z, hxz, hyz, hcx.trans hcz.symm⟩)
end OMA.DiracTwo

namespace OMA.DiracTwo
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private def EndSet (G : SimpleGraph V) (L : Finset V) (c : V) (C : Finset V) : Prop :=
  c ∈ L ∧ c ∉ C ∧ C.Nonempty ∧ C ⊆ L ∧
  ∀ x ∈ C, ∀ y ∈ L, G.Adj x y → y ∈ C ∨ y = c

private lemma end_block (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V)
    (hL : 2 ≤ L.card) (hmin : ∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card) :
    ∃ c C, EndSet G L c C ∧
      (∀ x ∈ insert c C, (G.induce (((insert c C).erase x : Finset V) : Set V)).Connected) ∧
      4 ≤ (insert c C).card := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  let pairs := (Finset.univ : Finset (V × Finset V)).filter fun p => EndSet G L p.1 p.2
  have hp : (a, L.erase a) ∈ pairs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, Finset.notMem_erase _ _,
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega), Finset.erase_subset _ _, ?_⟩
    intro x hx y hy _
    by_cases h : y = a
    · exact Or.inr h
    · exact Or.inl (Finset.mem_erase.mpr ⟨h, hy⟩)
  obtain ⟨⟨c,C⟩, hC, hleast⟩ := Finset.exists_min_image pairs (fun p => p.2.card) ⟨_, hp⟩
  have hE : EndSet G L c C := (Finset.mem_filter.mp hC).2
  let B := insert c C
  have hsize : 4 ≤ B.card := by
    obtain ⟨v,hv⟩ := hE.2.2.1
    have hsub : L.filter (G.Adj v) ⊆ B.erase v := by
      intro w hw
      obtain ⟨hwL, h⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_erase.mpr ⟨h.ne.symm, ?_⟩
      rcases hE.2.2.2.2 v hv w hwL h with hw | rfl
      · exact Finset.mem_insert_of_mem hw
      · exact Finset.mem_insert_self _ _
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hv : v ∈ B)] at this
    have := hmin v (hE.2.2.2.1 hv)
    dsimp only [B] at *
    omega
  refine ⟨c, C, hE, ?_, hsize⟩
  intro x hx
  let T := B.erase x
  have hT : 0 < T.card := by
    change 0 < (B.erase x).card
    rw [Finset.card_erase_of_mem (show x ∈ B from hx)]
    omega
  have : Nonempty (T : Set V) := by
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hT
    exact ⟨⟨w,hw⟩⟩
  let J := G.induce (T : Set V)
  change J.Connected
  by_contra hn
  obtain ⟨u,v,huv,hanchor⟩ : ∃ u v : (T : Set V), ¬ J.Reachable u v ∧ (c ∈ T → v.1 = c) := by
    by_cases hcT : c ∈ T
    · by_contra! h
      exact hn ⟨fun u v => by
        have huc : J.Reachable u ⟨c,hcT⟩ := by by_contra hh; exact (h u ⟨c,hcT⟩ hh).2 rfl
        have hvc : J.Reachable v ⟨c,hcT⟩ := by by_contra hh; exact (h v ⟨c,hcT⟩ hh).2 rfl
        exact huc.trans hvc.symm⟩
    · by_contra! h
      exact hn ⟨fun u v => by by_contra hh; exact hcT (h u v hh).1⟩
  let D := T.filter fun w => ∃ hw : w ∈ T, J.Reachable u ⟨w,hw⟩
  have hu : u.1 ∈ D := Finset.mem_filter.mpr ⟨u.2, u.2, Reachable.refl _⟩
  have hv : v.1 ∉ D := fun h => huv (Finset.mem_filter.mp h).2.choose_spec
  have hcD : c ∉ D := by
    intro h
    exact hv (hanchor (Finset.mem_filter.mp h).1 ▸ h)
  have hDC : D ⊆ C := by
    intro w hw
    have hwB := Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
    exact (Finset.mem_insert.mp hwB).resolve_left (fun e => hcD (e ▸ hw))
  have hstrict : D ⊂ C := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hDC, ?_⟩
    intro heq
    by_cases hxc : x = c
    · have hvc : v.1 ≠ c := fun h => (Finset.mem_erase.mp v.2).1 (h.trans hxc.symm)
      have hvC := (Finset.mem_insert.mp (Finset.mem_of_mem_erase v.2)).resolve_left hvc
      exact hv (heq ▸ hvC)
    · have hxC := (Finset.mem_insert.mp hx).resolve_left hxc
      have hxD : x ∈ D := heq ▸ hxC
      exact Finset.notMem_erase x B (Finset.mem_filter.mp hxD).1
  have hnew : EndSet G L x D := by
    refine ⟨?_, fun h => Finset.notMem_erase x B (Finset.mem_filter.mp h).1,
      ⟨_,hu⟩, hDC.trans hE.2.2.2.1, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | h
      · exact hE.1
      · exact hE.2.2.2.1 h
    · intro w hw y hy hwy
      by_cases hyx : y = x
      · exact Or.inr hyx
      · have hyB : y ∈ B := by
          rcases hE.2.2.2.2 w (hDC hw) y hy hwy with h | rfl
          · exact Finset.mem_insert_of_mem h
          · exact Finset.mem_insert_self _ _
        have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hyx,hyB⟩
        obtain ⟨hwT,hwreach⟩ := (Finset.mem_filter.mp hw).2
        exact Or.inl (Finset.mem_filter.mpr ⟨hyT, hyT, hwreach.trans
          (Adj.reachable (show J.Adj ⟨w,hwT⟩ ⟨y,hyT⟩ from hwy))⟩)
  exact (not_le_of_gt (Finset.card_lt_card hstrict)) (hleast (x,D)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩))

end OMA.DiracTwo

namespace OMA.DiracTwo
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private def ProperOn (G : SimpleGraph V) (f : V → Fin 5) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

private def Feasible (G : SimpleGraph V) (H S : Finset V) : Prop :=
  ∃ f : V → Fin 5, ProperOn G f S ∧ Set.InjOn f (H : Set V)

/-- Fix distinct colours on the high vertices. In a minimal non-colourable
set containing them, all neighbours of every low vertex are still present. -/
private lemma critical_frame (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (hH : H.card ≤ 2) (hlow : ∀ v ∉ H, G.degree v = 5) (hn : ¬ G.Colorable 5) :
    ∃ U : Finset V, H ⊆ U ∧ ¬ Feasible G H U ∧
      (∀ x ∈ U \ H, Feasible G H (U.erase x)) ∧
      (∀ x ∈ U \ H, ∀ y, G.Adj x y → y ∈ U) ∧
      2 ≤ (U \ H).card ∧ (∀ x ∈ U \ H, 3 ≤ ((U \ H).filter (G.Adj x)).card) := by
  classical
  let P := (Finset.univ : Finset (Finset V)).filter fun U => H ⊆ U ∧ ¬ Feasible G H U
  have hp : (Finset.univ : Finset V) ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _, ?_⟩
    rintro ⟨f,hf,_⟩
    exact hn ⟨Coloring.mk f (fun h => hf _ (Finset.mem_univ _) _ (Finset.mem_univ _) h)⟩
  obtain ⟨U,hu,hsmall⟩ := Finset.exists_min_image P Finset.card ⟨_,hp⟩
  obtain ⟨hHU,hbad⟩ := (Finset.mem_filter.mp hu).2
  have hcrit (x : V) (hx : x ∈ U \ H) : Feasible G H (U.erase x) := by
    by_contra hb
    have hh : H ⊆ U.erase x := fun v hv => Finset.mem_erase.mpr
      ⟨fun e => (Finset.mem_sdiff.mp hx).2 (e ▸ hv),hHU hv⟩
    have hle := hsmall (U.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh,hb⟩)
    exact (not_le_of_gt (Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_sdiff.mp hx).1))) hle
  have hclosed (x : V) (hx : x ∈ U \ H) : G.neighborFinset x ⊆ U := by
    let N := U.filter (G.Adj x)
    have h5 : 5 ≤ N.card := by
      by_contra! h
      obtain ⟨f,hf,hinj⟩ := hcrit x hx
      obtain ⟨k,hk⟩ : ∃ k : Fin 5, k ∉ N.image f := by
        by_contra! hall
        have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ N.image f from fun k _ => hall k)
        simp only [Finset.card_univ,Fintype.card_fin] at hle
        have := Finset.card_image_le (s := N) (f := f)
        omega
      let g := Function.update f x k
      have hfree v (hv : v ∈ U) (ha : G.Adj x v) : k ≠ f v :=
        fun e => hk (e ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hv,ha⟩))
      apply hbad
      refine ⟨g, ?_, ?_⟩
      · intro v hv w hw hvw
        by_cases h₁ : v = x <;> by_cases h₂ : w = x
        · exact (hvw.ne (h₁.trans h₂.symm)).elim
        · subst v; simpa [g,h₂] using hfree w hw hvw
        · subst w; simpa [g,h₁] using (hfree v hv hvw.symm).symm
        · simpa [g,h₁,h₂] using hf v (Finset.mem_erase.mpr ⟨h₁,hv⟩) w (Finset.mem_erase.mpr ⟨h₂,hw⟩) hvw
      · intro v hv w hw e
        have h₁ : v ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hv)
        have h₂ : w ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hw)
        exact hinj hv hw (by simpa [g,h₁,h₂] using e)
    have hsub : N ⊆ G.neighborFinset x := fun v hv => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2
    have he := Finset.eq_of_subset_of_card_le hsub (by
      rw [card_neighborFinset_eq_degree,hlow x (Finset.mem_sdiff.mp hx).2]; exact h5)
    rw [← he]
    exact Finset.filter_subset _ _
  have hmin (x : V) (hx : x ∈ U \ H) : 3 ≤ ((U \ H).filter (G.Adj x)).card := by
    have hsub : G.neighborFinset x ⊆ (U \ H).filter (G.Adj x) ∪ H := by
      intro v hv
      by_cases h : v ∈ H
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hclosed x hx hv,h⟩,(G.mem_neighborFinset _ _).mp hv⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree, hlow x (Finset.mem_sdiff.mp hx).2] at hle
    omega
  have hne : (U \ H).Nonempty := by
    by_contra! he
    have heq : U = H := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      he) hHU
    have hle : Fintype.card H ≤ Fintype.card (Fin 5) := by simp; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    let f (v : V) := if h : v ∈ H then e ⟨v,h⟩ else 0
    have hf : Set.InjOn f (H : Set V) := by
      intro x hx y hy h
      change x ∈ H at hx
      change y ∈ H at hy
      simp only [f,dif_pos hx,dif_pos hy] at h
      exact congrArg Subtype.val (e.injective h)
    exact hbad ⟨f, fun x hx y hy h => fun eq => h.ne (hf (heq ▸ hx) (heq ▸ hy) eq),hf⟩
  obtain ⟨x,hx⟩ := hne
  have := (hmin x hx).trans (Finset.card_filter_le _ _)
  exact ⟨U,hHU,hbad,hcrit,fun x hx y hy => hclosed x hx ((G.mem_neighborFinset _ _).mpr hy),
    by omega,hmin⟩
end OMA.DiracTwo

namespace OMA.DiracTwo
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]




private lemma palette_room {p i : ℕ} (hi : i < 6 - p) : p ≤ 5 - i := by omega

/-- If two boundary vertices of a six-vertex set can be given suitable colours,
the vertices joined to every other vertex in the set can be coloured injectively. -/
private lemma reduce_six (G : SimpleGraph V) [DecidableRel G.Adj] (K X : Finset V)
    (hX : X ⊆ K) (hp : 3 ≤ X.card) (hK : K.card = 6)
    (hsat : ∀ x ∈ X, ∀ w, G.Adj x w ↔ w ∈ K ∧ w ≠ x)
    {s t : V} (hs : s ∈ K \ X) (ht : t ∈ K \ X) (hst : s ≠ t)
    (hmissing : ¬ G.Adj s t) (hmax : ∀ v, G.degree v ≤ 7)
    (hsum : G.degree s + G.degree t ≤ 8 + X.card)
    (hcrit : (G.induce {w : V | w ≠ s}).Colorable 5) : G.Colorable 5 := by
  classical
  obtain ⟨col⟩ := hcrit
  let f (v : V) := if h : v = s then (0 : Fin 5) else col ⟨v,h⟩
  let U := insert s (insert t X)
  let N := K \ X
  let E (v : V) := (G.neighborFinset v) \ U
  let A (v : V) := Finset.univ \ (E v).image f
  have havail (z : V) (hz : z ∈ K \ X) : 5 + X.card ≤ (A z).card + G.degree z := by
    have hsub : X ⊆ G.neighborFinset z := by
      intro x hx
      exact (G.mem_neighborFinset _ _).mpr (((hsat x hx z).mpr
        ⟨(Finset.mem_sdiff.mp hz).1, fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hx)⟩).symm)
    have hdis : Disjoint X (E z) := Finset.disjoint_left.mpr fun x hx hxe =>
      (Finset.mem_sdiff.mp hxe).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    have hbound := Finset.card_le_card (Finset.union_subset hsub
      (Finset.sdiff_subset : E z ⊆ G.neighborFinset z))
    rw [Finset.card_union_of_disjoint hdis, card_neighborFinset_eq_degree] at hbound
    have hcA : (A z).card = 5 - ((E z).image f).card := by simp [A, Finset.card_sdiff_of_subset]
    have := Finset.card_image_le (s := E z) (f := f)
    omega
  have hAs := havail s hs
  have hAt := havail t ht
  have hspos := hmax s
  have htpos := hmax t
  obtain ⟨ks₀,hks₀⟩ := Finset.card_pos.mp (by omega : 0 < (A s).card)
  obtain ⟨kt₀,hkt₀⟩ := Finset.card_pos.mp (by omega : 0 < (A t).card)
  have hN : N.card = 6 - X.card := by simp [N, Finset.card_sdiff_of_subset hX, hK]
  have choose_colors : ∃ ks ∈ A s, ∃ kt ∈ A t,
      ks = kt ∨ ∃ w ∈ N, w ≠ s ∧ w ≠ t ∧ (ks = f w ∨ kt = f w) := by
    by_cases h : Disjoint (A s) (A t)
    · have hsize := Finset.card_le_univ (A s ∪ A t)
      rw [Finset.card_union_of_disjoint h, Fintype.card_fin] at hsize
      have hfull : A s ∪ A t = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint h, Fintype.card_fin]
        omega
      have hp3 : X.card = 3 := by omega
      have hn3 : N.card = 3 := by rw [hN,hp3]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < ((N.erase s).erase t).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hst.symm,ht⟩), Finset.card_erase_of_mem (show s ∈ N from hs),hn3]
        decide)
      obtain ⟨hwt,hws,hwN⟩ := (show w ≠ t ∧ w ≠ s ∧ w ∈ N by simpa [and_assoc] using hw)
      have := Finset.mem_union.mp (show f w ∈ A s ∪ A t by rw [hfull]; exact Finset.mem_univ _)
      rcases this with hk | hk
      · exact ⟨f w,hk,kt₀,hkt₀,Or.inr ⟨w,hwN,hws,hwt,Or.inl rfl⟩⟩
      · exact ⟨ks₀,hks₀,f w,hk,Or.inr ⟨w,hwN,hws,hwt,Or.inr rfl⟩⟩
    · obtain ⟨k, hk, hk'⟩ := Finset.not_disjoint_iff.mp h
      exact ⟨k,hk,k,hk',Or.inl rfl⟩
  obtain ⟨ks,hks,kt,hkt,hcollision⟩ := choose_colors
  let g (v : V) := if v = s then ks else if v = t then kt else f v
  have hfree {z k} (hk : k ∈ A z) {w} (hz : G.Adj z w) (hw : w ∉ U) : k ≠ f w := by
    intro he
    exact (Finset.mem_sdiff.mp hk).2 (he ▸ Finset.mem_image_of_mem f
      (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hz,hw⟩))
  have hg : ∀ u ∉ X, ∀ v ∉ X, G.Adj u v → g u ≠ g v := by
    intro u hu v hv huv
    by_cases hus : u = s
    · subst u
      have hvs := huv.ne.symm
      have hvt : v ≠ t := fun h => hmissing (h ▸ huv)
      simpa only [g, if_pos, if_neg hvs, if_neg hvt] using hfree hks huv (by simp [U,hvs,hvt,hv])
    by_cases hut : u = t
    · subst u
      have hvt := huv.ne.symm
      have hvs : v ≠ s := fun h => hmissing (h ▸ huv.symm)
      simpa only [g, if_neg hst.symm, if_pos, if_neg hvs, if_neg hvt] using
        hfree hkt huv (by simp [U,hvs,hvt,hv])
    by_cases hvs : v = s
    · subst v
      simpa only [g, if_pos, if_neg hus, if_neg hut] using
        (hfree hks huv.symm (by simp [U,hus,hut,hu])).symm
    by_cases hvt : v = t
    · subst v
      simpa only [g, if_neg hst.symm, if_pos, if_neg hus, if_neg hut] using
        (hfree hkt huv.symm (by simp [U,hus,hut,hu])).symm
    simpa only [g,if_neg hus,if_neg hut,if_neg hvs,if_neg hvt,f,dif_neg hus,dif_neg hvs] using
      col.valid (show (G.induce {w : V | w ≠ s}).Adj ⟨u,hus⟩ ⟨v,hvs⟩ from huv)
  have hdup : ∃ z ∈ N, ∃ w ∈ N, z ≠ w ∧ g z = g w := by
    rcases hcollision with e | ⟨w,hw,hws,hwt,hsw | htw⟩
    · exact ⟨s,hs,t,ht,hst,by simp [g,hst.symm,e]⟩
    · exact ⟨s,hs,w,hw,hws.symm,by simp [g,hws,hwt,hsw]⟩
    · exact ⟨t,ht,w,hw,hwt.symm,by simp [g,hws,hwt,hst.symm,htw]⟩
  let P := Finset.univ \ N.image g
  have hP : X.card ≤ P.card := by
    obtain ⟨z,hz,w,hw,hzw,he⟩ := hdup
    have hfail : ¬ Set.InjOn g (N : Set V) := fun h => hzw (h hz hw he)
    have him : (N.image g).card < N.card := lt_of_le_of_ne Finset.card_image_le
      (fun hh => hfail (Finset.card_image_iff.mp hh))
    dsimp only [P]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    exact palette_room (hN ▸ him)
  obtain ⟨e⟩ : Nonempty (X ↪ P) := Function.Embedding.nonempty_of_card_le (by simpa using hP)
  let F (v : V) := if h : v ∈ X then (e ⟨v,h⟩).1 else g v
  have cross {u v} (hu : u ∈ X) (hv : v ∉ X) (huv : G.Adj u v) : F u ≠ F v := by
    simp only [F, dif_pos hu, dif_neg hv]
    intro he
    have hN' : v ∈ N := Finset.mem_sdiff.mpr ⟨((hsat u hu v).mp huv).1,hv⟩
    exact (Finset.mem_sdiff.mp (e ⟨u,hu⟩).2).2 (he ▸ Finset.mem_image_of_mem g hN')
  refine ⟨Coloring.mk F (fun {u v} huv => ?_)⟩
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · intro h
    simp only [F,dif_pos hu,dif_pos hv] at h
    exact huv.ne (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · exact cross hu hv huv
  · exact (cross hv hu huv.symm).symm
  · simpa only [F,dif_neg hu,dif_neg hv] using hg u hu v hv huv

end OMA.DiracTwo

namespace OMA.DiracTwo
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma dg_induce_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : (S : Set V)) [DecidablePred (G.Adj v.1)] :
    dg (G.induce (S : Set V)) v = (S.filter (G.Adj v.1)).card := by
  classical
  rw [dg_eq_card]
  have hbij : (Finset.univ.filter ((G.induce (S : Set V)).Adj v)).image Subtype.val =
      S.filter (G.Adj v.1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      comap_adj, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, hadj, rfl⟩; exact ⟨hy, hadj⟩
    · rintro ⟨hx, hadj⟩; exact ⟨⟨x, hx⟩, hadj, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]

/-- A non-colourable low end block is complete. Its non-cut vertices have
equal lists, hence identical neighbours in the distinctly coloured high set. -/
private lemma extract_six (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (hH : H.card ≤ 2) (hlow : ∀ v ∉ H, G.degree v = 5) (hn : ¬ G.Colorable 5) :
    ∃ (K C : Finset V) (c : V), K.card = 6 ∧ 3 ≤ C.card ∧ C ⊆ K ∧
      K \ C ⊆ insert c H ∧ (∀ x ∈ C, ∀ w, G.Adj x w ↔ w ∈ K ∧ w ≠ x) := by
  classical
  obtain ⟨U,hHU,hbad,hcrit,hclosed,hsize,hmin⟩ := critical_frame G H hH hlow hn
  obtain ⟨c,C,hC,hconn,hfour⟩ := end_block G (U \ H) hsize hmin
  let B := insert c C
  have hB : B ⊆ U \ H := Finset.insert_subset hC.1 hC.2.2.2.1
  obtain ⟨r, hr⟩ := hC.2.2.1
  have hrB : r ∈ B := Finset.mem_insert_of_mem hr
  obtain ⟨f,hf,hinj⟩ := hcrit r (hB hrB)
  let W := (B : Set V)
  let J := G.induce W
  let E (v : V) := (U \ B).filter (G.Adj v)
  let A (x : W) := Finset.univ \ (E x.1).image f
  have haway {v : V} (hv : v ∈ C) : E v ⊆ H := by
    intro w hw
    obtain ⟨hwU,hvw⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwU,hwB⟩ := Finset.mem_sdiff.mp hwU
    by_contra hwH
    rcases hC.2.2.2.2 v hv w (Finset.mem_sdiff.mpr ⟨hwU,hwH⟩) hvw with h | h
    · exact hwB (Finset.mem_insert_of_mem h)
    · exact hwB (h ▸ Finset.mem_insert_self _ _)
  have hcA (v : W) : (A v).card = 5 - ((E v.1).image f).card := by
    dsimp only [A]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hdeg (v : W) : dg J v ≤ (A v).card := by
    have hdis : Disjoint (B.filter (G.Adj v.1)) (E v.1) :=
      Finset.disjoint_left.mpr fun w hw he => (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
        (Finset.mem_filter.mp hw).1
    have hsub : B.filter (G.Adj v.1) ∪ E v.1 ⊆ G.neighborFinset v.1 :=
      Finset.union_subset (fun w h => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp h).2)
        (fun w h => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp h).2)
    have hbound := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis,card_neighborFinset_eq_degree,
      hlow _ (Finset.mem_sdiff.mp (hB v.2)).2] at hbound
    have := Finset.card_image_le (s := E v.1) (f := f)
    rw [hcA, show dg J v = (B.filter (G.Adj v.1)).card from dg_induce_eq G B v]
    omega
  have h2 (x : W) : (J.induce {w | w ≠ x}).Connected := by
    let T := B.erase x.1
    let inc : G.induce (T : Set V) →g J.induce {w | w ≠ x} := {
      toFun := fun v => ⟨⟨v.1,Finset.mem_of_mem_erase v.2⟩,
        fun h => (Finset.mem_erase.mp v.2).1 (congrArg Subtype.val h)⟩
      map_rel' := fun h => h }
    exact (hconn x.1 x.2).map inc (fun v =>
      ⟨⟨v.1.1,Finset.mem_erase.mpr ⟨fun h => v.2 (Subtype.ext h),v.1.2⟩⟩,rfl⟩)
  have hJ : J.Connected := by
    have : Nonempty W := ⟨⟨r,hrB⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨x,hxB,hxu,hxv⟩ : ∃ x ∈ B, x ≠ u.1 ∧ x ≠ v.1 := by
      by_contra! h
      have hsub : B ⊆ {u.1,v.1} := by
        intro w hw
        by_cases he : w = u.1
        · simp [he]
        · simp [h w hw he]
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      change 4 ≤ B.card at hfour
      omega
    let inc : G.induce ((B.erase x : Finset V) : Set V) →g J := {
      toFun := fun y => ⟨y.1,Finset.mem_of_mem_erase y.2⟩
      map_rel' := fun h => h }
    exact ((hconn x hxB) ⟨u.1,Finset.mem_erase.mpr ⟨hxu.symm,u.2⟩⟩
      ⟨v.1,Finset.mem_erase.mpr ⟨hxv.symm,v.2⟩⟩).map inc
  have h₃ : 3 ≤ (A ⟨r,hrB⟩).card := by
    have := (Finset.card_image_le (s := E r) (f := f)).trans ((Finset.card_le_card (haway hr)).trans hH)
    rw [hcA]
    change 3 ≤ 5 - ((E r).image f).card
    omega
  have hnlist : ¬ ListColorable J A := by
    rintro ⟨g,hg,hproper⟩
    let F (v : V) := if hv : v ∈ B then g ⟨v,hv⟩ else f v
    have cross {u v} (hu : u ∈ B) (hv : v ∉ B) (hvU : v ∈ U) (huv : G.Adj u v) : F u ≠ F v := by
      simp only [F,dif_pos hu,dif_neg hv]
      intro he
      exact (Finset.mem_sdiff.mp (hg ⟨u,hu⟩)).2 (he ▸ Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU,hv⟩,huv⟩))
    apply hbad
    refine ⟨F, ?_, ?_⟩
    · intro u huU v hvU huv
      by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
      · simpa only [F,dif_pos hu,dif_pos hv] using hproper ⟨u,hu⟩ ⟨v,hv⟩ huv
      · exact cross hu hv hvU huv
      · exact (cross hv hu huU huv.symm).symm
      · have hur : u ≠ r := fun h => hu (h ▸ hrB)
        have hvr : v ≠ r := fun h => hv (h ▸ hrB)
        simpa [F,hu,hv] using hf u (Finset.mem_erase.mpr ⟨hur,huU⟩) v
          (Finset.mem_erase.mpr ⟨hvr,hvU⟩) huv
    · intro u hu v hv he
      have huB : u ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 hu
      have hvB : v ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 hv
      exact hinj hu hv (by simpa [F,huB,hvB] using he)
  obtain ⟨hEq,hclique⟩ := bad_block J A hdeg hJ h2 ⟨⟨r,hrB⟩,h₃⟩ hnlist
  have hEeq {v} (hv : v ∈ C) : E v = E r := by
    have hvB : v ∈ B := Finset.mem_insert_of_mem hv
    have he := hEq ⟨v,hvB⟩ ⟨r,hrB⟩
    have heim : (E v).image f = (E r).image f := by
      ext k
      have hk := Finset.ext_iff.mp he k
      simpa [A] using (not_congr hk)
    ext w
    constructor
    · intro hw
      obtain ⟨y,hy,hyf⟩ := Finset.mem_image.mp (heim ▸ Finset.mem_image_of_mem f hw)
      exact hinj (haway hr hy) (haway hv hw) hyf ▸ hy
    · intro hw
      obtain ⟨y,hy,hyf⟩ := Finset.mem_image.mp (heim.symm ▸ Finset.mem_image_of_mem f hw)
      exact hinj (haway hv hy) (haway hr hw) hyf ▸ hy
  let K := B ∪ E r
  have hsat {v} (hv : v ∈ C) (w : V) : G.Adj v w ↔ w ∈ K ∧ w ≠ v := by
    have hvB : v ∈ B := Finset.mem_insert_of_mem hv
    constructor
    · intro ha
      refine ⟨?_,ha.ne.symm⟩
      by_cases hw : w ∈ B
      · exact Finset.mem_union_left _ hw
      · apply Finset.mem_union_right
        rw [← hEeq hv]
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hclosed _ (hB hvB) _ ha,hw⟩,ha⟩
    · rintro ⟨hw,hne⟩
      rcases Finset.mem_union.mp hw with hb | he
      · exact hclique ⟨v,hvB⟩ ⟨w,hb⟩ (fun e => hne (congrArg Subtype.val e).symm)
      · rw [← hEeq hv] at he
        exact (Finset.mem_filter.mp he).2
  have hk : r ∈ K := Finset.mem_union_left _ hrB
  have he : G.neighborFinset r = K.erase r := by
    ext w; simp [hsat hr, and_comm]
  have h6 := Finset.card_erase_of_mem hk
  rw [← he,card_neighborFinset_eq_degree,hlow r (Finset.mem_sdiff.mp (hB hrB)).2] at h6
  have hp := Finset.card_insert_of_notMem hC.2.1
  refine ⟨K,C,c,by omega,by omega,fun x hx => Finset.mem_union_left _ (Finset.mem_insert_of_mem hx),?_,
    fun _ hx w => hsat hx w⟩
  intro w hw
  obtain ⟨hwK,hwC⟩ := Finset.mem_sdiff.mp hw
  rcases Finset.mem_union.mp hwK with hwB | hwE
  · exact (Finset.mem_insert.mp hwB).resolve_right hwC ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (haway hr hwE)
end OMA.DiracTwo

namespace OMA.DiracTwo
open SimpleGraph

theorem solve : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1.H3 := by
  intro V _ _ G _ hcard hn hcrit hmin hsum
  classical
  let e (v : V) := G.degree v - 5
  let H := Finset.univ.filter fun v => 0 < e v
  have he (v : V) : G.degree v = 5 + e v := by
    have := hmin v
    dsimp only [e]
    omega
  have total (S : Finset V) : ∑ v ∈ S, e v ≤ 2 := by
    calc
      _ ≤ ∑ v, e v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 := hsum
  have hH : H.card ≤ 2 := by
    calc
      H.card = ∑ _v ∈ H, 1 := by simp
      _ ≤ ∑ v ∈ H, e v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ ≤ 2 := total H
  have hlow (v : V) (hv : v ∉ H) : G.degree v = 5 := by
    have h : ¬ 0 < e v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have := he v
    omega
  obtain ⟨K,C,c,h6,hsize,hCK,hout,hCsat⟩ := extract_six G H hH hlow hn
  let X := K.filter fun x => G.degree x = 5 ∧ ∀ y ∈ K, x ≠ y → G.Adj x y
  have hXK : X ⊆ K := Finset.filter_subset _ _
  have hCX : C ⊆ X := by
    intro x hx
    have hk := hCK hx
    have heq : G.neighborFinset x = K.erase x := by ext w; simp [hCsat x hx, and_comm]
    refine Finset.mem_filter.mpr ⟨hk, ?_, fun y hy h => (hCsat x hx y).mpr ⟨hy,h.symm⟩⟩
    rw [← card_neighborFinset_eq_degree,heq,Finset.card_erase_of_mem hk,h6]
  have hp := hsize.trans (Finset.card_le_card hCX)
  have hsat (x : V) (hx : x ∈ X) (w : V) : G.Adj x w ↔ w ∈ K ∧ w ≠ x := by
    obtain ⟨hxK,hd,hu⟩ := Finset.mem_filter.mp hx
    have hsub : K.erase x ⊆ G.neighborFinset x := by
      intro y hy
      obtain ⟨hxy,hyK⟩ := Finset.mem_erase.mp hy
      exact (G.mem_neighborFinset _ _).mpr (hu y hyK hxy.symm)
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem hxK,h6,card_neighborFinset_eq_degree,hd])
    rw [← G.mem_neighborFinset x w, ← heq, Finset.mem_erase, and_comm]
  let N := K \ X
  have hN : N.card = 6 - X.card := by dsimp only [N]; rw [Finset.card_sdiff_of_subset hXK,h6]
  have hNX : N ⊆ insert c H := fun v hv =>
    hout (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,fun h => (Finset.mem_sdiff.mp hv).2 (hCX h)⟩)
  have nonedge : ∃ s ∈ K, ∃ t ∈ K, s ≠ t ∧ ¬ G.Adj s t := by
    by_contra! h
    obtain ⟨w, hw⟩ : ∃ w, w ∉ K := by
      by_contra! hall
      have := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ K from fun v _ => hall v)
      rw [Finset.card_univ,h6] at this
      omega
    obtain ⟨f⟩ := hcrit w
    let g (x : K) := f ⟨x.1,fun h => hw (h ▸ x.2)⟩
    have hi : Function.Injective g := by
      intro x y heq
      by_contra hne
      have hadj := h x.1 x.2 y.1 y.2 (fun he => hne (Subtype.ext he))
      exact f.valid (show (G.induce {v : V | v ≠ w}).Adj
        ⟨x.1,fun h => hw (h ▸ x.2)⟩ ⟨y.1,fun h => hw (h ▸ y.2)⟩ from hadj) heq
    have := Fintype.card_le_of_injective g hi
    simp [h6] at this
  have liftN {s t : V} (hs : s ∈ K) (ht : t ∈ K) (hst : s ≠ t) (ha : ¬ G.Adj s t) : s ∈ N :=
    Finset.mem_sdiff.mpr ⟨hs, fun hx => ha ((hsat s hx t).mpr ⟨ht,hst.symm⟩)⟩
  have pair : ∃ s ∈ N, ∃ t ∈ N, s ≠ t ∧ ¬ G.Adj s t ∧ G.degree s + G.degree t ≤ 8 + X.card := by
    by_cases h4 : 4 ≤ X.card
    · obtain ⟨s,hs,t,ht,hst,ha⟩ := nonedge
      have hh := total {s,t}
      simp only [Finset.sum_pair hst] at hh
      exact ⟨s,liftN hs ht hst ha,t,liftN ht hs hst.symm (fun h => ha h.symm),hst,ha,
        by rw [he s, he t]; omega⟩
    · have h3 : N.card = 3 := by omega
      obtain ⟨s, hs, hsH⟩ : ∃ s ∈ N, s ∉ H := by
        by_contra! h
        have := Finset.card_le_card h
        omega
      have hsc : s = c := (Finset.mem_insert.mp (hNX hs)).resolve_right hsH
      obtain ⟨hsK,hsX⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨t, htK, hst, ha⟩ : ∃ t ∈ K, s ≠ t ∧ ¬ G.Adj s t := by
        by_contra! h
        exact hsX (Finset.mem_filter.mpr ⟨hsK,hlow s hsH,h⟩)
      have ht := liftN htK hsK hst.symm (fun h => ha h.symm)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < ((N.erase s).erase t).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hst.symm,ht⟩),Finset.card_erase_of_mem hs,h3]; decide)
      obtain ⟨hwt,hws,hwN⟩ := (show w ≠ t ∧ w ≠ s ∧ w ∈ N by simpa [and_assoc] using hw)
      have hwH := (Finset.mem_insert.mp (hNX hwN)).resolve_left (hsc ▸ hws)
      have hwpos := (Finset.mem_filter.mp hwH).2
      have hb := total {s,t,w}
      simp [hst,hws.symm,hwt.symm] at hb
      exact ⟨s,hs,t,ht,hst,ha,by rw [he s,he t]; omega⟩
  obtain ⟨s, hs, t, ht, hst, ha, hbudget⟩ := pair
  have hmax (v : V) : G.degree v ≤ 7 := by
    have ht := total {v}
    simp only [Finset.sum_singleton] at ht
    rw [he]; omega
  exact hn (reduce_six G K X hXK hp h6 hsat hs ht hst ha hmax hbudget (hcrit s))
end OMA.DiracTwo

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1.H3 := OMA.DiracTwo.solve
