import FormalConjectures.ErdosProblems.«544»

-- Credit: @Ethant35
/-!
# Shared neighborhoods in a Ramsey extension

Keep the ordinary graph C. Each independent blocker N i becomes the set of neighbors
available to the two copies of index i. An ordinary vertex
belonging to several blockers must choose a side. A private vertex gets
both sides. Opposite copies of distinct indices are adjacent.

The local lemma is applied only to traces left after all private hits have
been removed. One small witness W can cover many different choices of T,B.
No bound on the total number of traces or the total overlap of blockers is
required. Even a single pair of shared vertices works as a witness if it is
disjoint from the other witnesses (take its weight to be one half).

For example, take opposite vertices of a square as the two indices, and
the other two as the ordinary graph. Both blockers are the whole ordinary
graph. At k = 3 there is one trace, of size two. For the analogous choice
in a pentagon, the common neighbor need not be discarded and no trace is
needed because every critical set has a private hit.
-/

namespace OMA.R_Erdos544_erdos_544_parts_i_R3
open SimpleGraph Filter

/-- A near-critical ordinary graph and independent blockers of its largest
independent sets. A trace certificate is needed only for T,B of combined
size k+1 without a private hit. The order budget counts both copies. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, ∃ (o r : ℕ) (C : SimpleGraph (Fin o))
    (N : Fin r → Finset (Fin o)) (F : Finset (Finset (Fin o))) (p : Finset (Fin o) → ℝ),
    classicalRamsey 3 k + d ≤ o + 2*r + 1 ∧ C.CliqueFree 3 ∧
    (∀ i, Cᶜ.IsClique ↑(N i)) ∧
    (∀ W ∈ F, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * p W *
        ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V)) ∧
    ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      T.card < k ∧
      (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i) ∧
      ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
        (∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ ∀ j, x ∈ N j → i = j) ∨
        ∃ W ∈ F, ∀ x ∈ W, x ∈ T ∧ ∃ i ∈ B, x ∈ N i

/-- Finite asymmetric Lovász local lemma for Property B. A random coloring
makes a nonempty W monochromatic with probability 2 / 2^|W|. Events on
sets disjoint from W are jointly independent of the event for W. -/
def H2 : Prop :=
  ∀ (o : ℕ) (F : Finset (Finset (Fin o))) (p : Finset (Fin o) → ℝ),
    (∀ W ∈ F, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * p W *
        ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V)) →
    ∃ c : Fin o → Bool, ∀ W ∈ F, ∀ b, ∃ x ∈ W, c x = b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L8-L15 (via LTS Wiki)
lemma fc_mono {n m k l : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L17-L37 (via LTS Wiki)
lemma fc_choose (k l : ℕ) :
    ∀ G : SimpleGraph (Fin ((l + k).choose l)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  classical
  let c (s : Finset (Fin ((l + k).choose l))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose l k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L39-L52 (via LTS Wiki)
lemma lt_R {n k l : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree l) :
    n < SimpleGraph.classicalRamsey k l := by
  have heq : SimpleGraph.classicalRamsey k l = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} := by
    simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.classicalRamsey k l ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} :=
    heq ▸ Nat.sInf_mem ⟨_, fc_choose k l⟩
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact fc_mono hle hmem G ⟨hG1, hG2⟩

-- The two-sided graph argument below adapts the separated-anchor construction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L82-L224 (via LTS Wiki)
set_option maxHeartbeats 900000 in
lemma extend {k o r : ℕ} (C : SimpleGraph (Fin o)) (N : Fin r → Finset (Fin o))
    (c : Fin o → Bool) (tri : C.CliqueFree 3)
    (block : ∀ i, Cᶜ.IsClique ↑(N i))
    (small : ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      T.card < k ∧ (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i))
    (cover : ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
      ∀ b : Bool, ∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ (c x = b ∨ ∀ j, x ∈ N j → i = j)) :
    o + 2*r < classicalRamsey 3 (k+1) := by
  classical
  let link (x : Fin o) (z : Bool × Fin r) :=
    x ∈ N z.2 ∧ (c x = z.1 ∨ ∀ j, x ∈ N j → z.2 = j)
  let E : Fin o ⊕ (Bool × Fin r) → Fin o ⊕ (Bool × Fin r) → Prop := fun u v =>
    match u, v with
    | .inl x, .inl y => C.Adj x y
    | .inl x, .inr z => link x z
    | .inr z, .inl x => link x z
    | .inr z, .inr w => z.1 ≠ w.1 ∧ z.2 ≠ w.2
  let G : SimpleGraph (Fin o ⊕ (Bool × Fin r)) :=
    { Adj := E
      symm := ⟨fun u v h => by
        rcases u with x | z <;> rcases v with y | w
        · exact C.adj_symm h
        · exact h
        · exact h
        · exact ⟨Ne.symm h.1, Ne.symm h.2⟩⟩
      loopless := ⟨fun u h => by
        rcases u with x | z
        · exact C.irrefl h
        · exact h.1 rfl⟩ }
  have two : ∀ x y z, C.Adj x y → link x z → link y z → False := by
    intro x y z xy hx hy
    exact ((C.compl_adj x y).mp (block z.2 hx.1 hy.1 xy.ne)).2 xy
  have one : ∀ x z w, link x z → link x w → E (.inr z) (.inr w) → False := by
    intro x z w hz hw hzw
    change z.1 ≠ w.1 ∧ z.2 ≠ w.2 at hzw
    rcases hz.2 with hz' | hz'
    · rcases hw.2 with hw' | hw'
      · exact hzw.1 (hz'.symm.trans hw')
      · exact hzw.2 (hw' z.2 hz.1).symm
    · exact hzw.2 (hz' w.2 hw.1)
  have htri : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
    rcases u with x | z <;> rcases v with y | a <;> rcases w with t | d
    · exact tri {x, y, t} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
    · exact two x y d huv huw hvw
    · exact two x t a huw huv hvw
    · exact one x a d huv huw hvw
    · exact two y t z hvw huv huw
    · exact one y z d huv hvw huw
    · exact one t z a huw hvw huv
    · have hab : z.1 ≠ a.1 := huv.1
      have hac : z.1 ≠ d.1 := huw.1
      have hbc : a.1 ≠ d.1 := hvw.1
      revert hab hac hbc
      cases z.1 <;> cases a.1 <;> cases d.1 <;> simp
  have hind : Gᶜ.CliqueFree (k+1) := by
    intro s hs
    have no : ∀ u ∈ s, ∀ v ∈ s, ¬ E u v := by
      intro u hu v hv
      by_cases h : u = v
      · subst v
        exact fun he => G.irrefl he
      exact ((G.compl_adj u v).mp (hs.1 hu hv h)).2
    have hT : Cᶜ.IsClique ↑s.toLeft := by
      intro x hx y hy hxy
      exact (C.compl_adj x y).mpr
        ⟨hxy, no _ (Finset.mem_toLeft.mp hx) _ (Finset.mem_toLeft.mp hy)⟩
    have total : s.toLeft.card + s.toRight.card = k + 1 :=
      Finset.card_toLeft_add_card_toRight.trans hs.2
    have miss : ∀ x ∈ s.toLeft, ∀ z ∈ s.toRight, ¬ link x z := by
      intro x hx z hz
      exact no _ (Finset.mem_toLeft.mp hx) _ (Finset.mem_toRight.mp hz)
    by_cases same : ∃ b, ∀ z ∈ s.toRight, z.1 = b
    · obtain ⟨b, hb⟩ := same
      let B := s.toRight.image Prod.snd
      have cardB : B.card = s.toRight.card := by
        apply Finset.card_image_of_injOn
        intro z hz w hw eq
        exact Prod.ext ((hb z hz).trans (hb w hw).symm) eq
      obtain ⟨x, hx, i, hi, hn, hc⟩ := cover s.toLeft hT B (by omega) b
      obtain ⟨⟨a, j⟩, hz, rfl⟩ := Finset.mem_image.mp hi
      have hab : a = b := hb (a, j) hz
      subst b
      exact miss x hx (a, j) hz ⟨hn, hc⟩
    · have both (b : Bool) : ∃ i, (b, i) ∈ s.toRight := by
        by_contra! hn
        apply same
        refine ⟨!b, ?_⟩
        intro ⟨d, i⟩ hd
        have hd' : d ≠ b := fun eq => hn i (eq ▸ hd)
        revert hd'
        cases d <;> cases b <;> simp
      have matched (i j : Fin r) (hi : (false, i) ∈ s.toRight)
          (hj : (true, j) ∈ s.toRight) : i = j := by
        by_contra hij
        exact no _ (Finset.mem_toRight.mp hi) _ (Finset.mem_toRight.mp hj) ⟨show false ≠ true by decide, hij⟩
      obtain ⟨i, hi⟩ := both false
      obtain ⟨j, hj⟩ := both true
      obtain rfl := matched i j hi hj
      have subset : s.toRight ⊆ {(false, i), (true, i)} := by
        rintro ⟨b, l⟩ hl
        cases b
        · have := matched l i hl hj
          simp [this]
        · have := matched i l hi hl
          simp [this]
      have few : s.toRight.card ≤ 2 :=
        (Finset.card_le_card subset).trans Finset.card_le_two
      obtain ⟨lt, hit⟩ := small s.toLeft hT
      obtain ⟨x, hx, hxN⟩ := hit (by omega) i
      have hz : (c x, i) ∈ s.toRight := by cases c x <;> assumption
      exact miss x hx (c x, i) hz ⟨hxN, Or.inl rfl⟩
  have card : Fintype.card (Fin o ⊕ (Bool × Fin r)) = o + 2*r := by
    simp [Fintype.card_sum, Fintype.card_prod]
  let e := Fintype.equivFinOfCardEq card
  let f : G.comap e.symm.toEmbedding ↪g G := SimpleGraph.Embedding.comap e.symm.toEmbedding G
  exact lt_R ⟨_, htri.comap f.isContained, hind.comap f.complEquiv.isContained⟩

theorem main : H1 → H2 → type_of% @Erdos544.erdos_544.parts.i := by
  intro hosts split
  apply tendsto_atTop.2
  intro x
  obtain ⟨d, hd⟩ := exists_nat_ge x
  filter_upwards [hosts d] with k hk
  obtain ⟨o, r, C, N, F, p, room, tri, block, hp, ctrl⟩ := hk
  obtain ⟨c, hc⟩ := split o F p hp
  have lower : o + 2*r < classicalRamsey 3 (k+1) := by
    apply extend C N c tri block
    · exact fun T hT => ⟨(ctrl T hT).1, (ctrl T hT).2.1⟩
    intro T hT B size b
    rcases (ctrl T hT).2.2 B size with ⟨y, hy, i, hi, hn, hpriv⟩ | ⟨W, hW, trace⟩
    · exact ⟨y, hy, i, hi, hn, Or.inr hpriv⟩
    · obtain ⟨y, hy, hcol⟩ := hc W hW b
      obtain ⟨ht, i, hi, hn⟩ := trace y hy
      exact ⟨y, ht, i, hi, hn, Or.inl hcol⟩
  have z : classicalRamsey 3 k + d ≤ classicalRamsey 3 (k+1) := by omega
  have zr : (classicalRamsey 3 k : ℝ) + d ≤ classicalRamsey 3 (k+1) := by exact_mod_cast z
  linarith

end OMA.R_Erdos544_erdos_544_parts_i_R3
