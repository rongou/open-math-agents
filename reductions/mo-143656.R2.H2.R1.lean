import OMAReductions.R_mo_143656_R2

/-!
# Critical configurations for Royle's three layers

Source: https://mathoverflow.net/questions/143656
Parent: reductions/mo-143656.R2.lean by @csjune.

Take a smallest non-six-colorable induced subgraph of the proposed union.
It meets the removed block. The coloring of the remainder need not be fixed.

A vertex may leave a layer clique if this loses no edges. Maximize the number
of occupied labels under such refinements. Every nonsingleton incidence now
has a witness adjacent in that layer alone. Thus two fibers sharing at least
two vertices each extend strictly beyond their intersection. This eliminates
multiplicity four and forces both fibers to be full at multiplicity three.
The new label type has room for a separate label at every vertex.

In the linear case either a split produced a singleton, or the critical graph
retains only one vertex of the removed block, leaving two fibers unsaturated.
The three remaining questions are indexed by maximum intersection size.

All three have the same additional restrictions. A clique separator would let
us permute colors and glue two smaller colorings. In every coloring after any
one vertex is deleted, every pair of colors must link two of its neighbors
by an alternating path with no other neighbor in its interior. Otherwise a
single exchange frees a color. The paths in the hypotheses use a directed
relation to enforce the interior condition.

Finally, a coloring of the union gives an injection for every Hall test.
-/

namespace OMA.R_mo_143656_R2_H2_R1

open Finset

section Exchange

variable {V : Type} {E : V → V → Prop}

/-- Exchange two colors on a union of components of the two-color graph. -/
lemma exchange_proper (R : Set V) (E : V → V → Prop) (c : V → Fin 6)
    (a b : Fin 6) (U : Set V) [DecidablePred (· ∈ U)]
    (hc : R.Pairwise (fun v w => E v w → c v ≠ c w))
    (closed : ∀ v ∈ R, ∀ w ∈ R, E v w → (c v = a ∨ c v = b) →
      (c w = a ∨ c w = b) → (v ∈ U ↔ w ∈ U)) :
    R.Pairwise (fun v w => E v w →
      (if v ∈ U then Equiv.swap a b (c v) else c v) ≠
      (if w ∈ U then Equiv.swap a b (c w) else c w)) := by
  intro v hv w hw ne edge
  have diff := hc hv hw ne edge
  have fixed (u : V) (h : ¬ (c u = a ∨ c u = b)) :
      Equiv.swap a b (c u) = c u :=
    Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2
  have swapped := (Equiv.swap a b).injective.ne diff
  by_cases p : c v = a ∨ c v = b
  · by_cases q : c w = a ∨ c w = b
    · simp only [closed v hv w hw edge p q]
      split <;> assumption
    · rw [fixed w q] at swapped ⊢
      simp only [ite_self]
      split <;> assumption
  · rw [fixed v p] at swapped ⊢
    simp only [ite_self]
    split <;> assumption

/-- If all neighbors avoid one color, put that color at the deleted vertex. -/
lemma fill_vertex [DecidableEq V] (sym : ∀ u v, E u v → E v u)
    (S : Finset V) (x : V) (c : V → Fin 6)
    (hc : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (a : Fin 6) (free : ∀ v ∈ S.erase x, E x v → c v ≠ a) :
    ∃ d : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → d v ≠ d w) := by
  refine ⟨fun v => if v = x then a else c v, ?_⟩
  intro v hv w hw ne edge
  by_cases vx : v = x
  · subst v
    simpa [Ne.symm ne] using (free w (mem_erase.mpr ⟨ne.symm, hw⟩) edge).symm
  by_cases wx : w = x
  · subst w
    simpa [vx] using free v (mem_erase.mpr ⟨vx, hv⟩) (sym v x edge)
  simpa [vx, wx] using hc (mem_erase.mpr ⟨vx, hv⟩) (mem_erase.mpr ⟨wx, hw⟩) ne edge

/-- The path can be trimmed to have no internal neighbor of x. The last two
implications on each arc require a neighbor at its tail to have color a and a
neighbor at its head to have color b. No internal vertex can satisfy both. -/
lemma external_path [DecidableEq V] (sym : ∀ u v, E u v → E v u)
    (S : Finset V) (x : V)
    (bad : ¬ ∃ d : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → d v ≠ d w))
    (c : V → Fin 6)
    (hc : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (a b : Fin 6) (_ab : a ≠ b) :
    ∃ u ∈ S.erase x, ∃ v ∈ S.erase x, E x u ∧ E x v ∧ c u = a ∧ c v = b ∧
      Relation.ReflTransGen (fun p q => p ∈ S.erase x ∧ q ∈ S.erase x ∧ E p q ∧
        (c p = a ∨ c p = b) ∧ (c q = a ∨ c q = b) ∧
        (E x p → c p = a) ∧ (E x q → c q = b)) u v := by
  classical
  let arc (p q : V) := p ∈ S.erase x ∧ q ∈ S.erase x ∧ E p q ∧
    (c p = a ∨ c p = b) ∧ (c q = a ∨ c q = b) ∧
    (E x p → c p = a) ∧ (E x q → c q = b)
  let U : Set V := {v | ∃ u ∈ S.erase x, E x u ∧ c u = a ∧ Relation.ReflTransGen arc u v}
  have start (v) (hv : v ∈ S.erase x) (h : E x v) (ha : c v = a) : v ∈ U :=
    ⟨v, hv, h, ha, .refl⟩
  by_contra noPath
  have stop (v) (hv : v ∈ S.erase x) (h : E x v) (hb : c v = b) : v ∉ U := by
    rintro ⟨u, hu, near, ha, path⟩
    exact noPath ⟨u, hu, v, hv, near, h, ha, hb, path⟩
  have step (p) (hp : p ∈ S.erase x) (q) (hq : q ∈ S.erase x)
      (e : E p q) (cp : c p = a ∨ c p = b) (cq : c q = a ∨ c q = b)
      (up : p ∈ U) : q ∈ U := by
    by_cases h : E x q ∧ c q = a
    · exact start q hq h.1 h.2
    have out : E x p → c p = a := fun ep => cp.resolve_right fun bp => stop p hp ep bp up
    have into : E x q → c q = b := fun eq => cq.resolve_left fun aq => h ⟨eq, aq⟩
    obtain ⟨u, hu, eu, au, path⟩ := up
    exact ⟨u, hu, eu, au, path.tail (show arc p q from ⟨hp, hq, e, cp, cq, out, into⟩)⟩
  have proper := exchange_proper (↑(S.erase x)) E c a b U hc
    (fun p hp q hq e cp cq => ⟨step p hp q hq e cp cq, step q hq p hp (sym p q e) cq cp⟩)
  apply bad
  apply fill_vertex sym S x _ proper a
  intro v hv edge
  split
  · intro eq
    have h : c v = b := (Equiv.swap a b).injective (eq.trans (Equiv.swap_apply_right a b).symm)
    exact stop v hv edge h ‹v ∈ U›
  · exact fun eq => ‹v ∉ U› (start v hv edge eq)

end Exchange

section Separator

variable {V : Type} [DecidableEq V] {E : V → V → Prop}

/-- Match the two palettes on a separator which induces a clique. -/
lemma glue (sym : ∀ u v, E u v → E v u)
    (A B : Finset V) (clique : (↑(A ∩ B) : Set V).Pairwise E)
    (sep : ∀ v ∈ A, ∀ w ∈ B, E v w → v ∈ B ∨ w ∈ A)
    (left : ∃ c : V → Fin 6, (A : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (right : ∃ c : V → Fin 6, (B : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) :
    ∃ c : V → Fin 6, (↑(A ∪ B) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) := by
  obtain ⟨f, hf⟩ := left
  obtain ⟨g, hg⟩ := right
  have injF : Function.Injective (fun x : ↥(A ∩ B) => f x) := by
    intro x y he
    apply Subtype.ext
    by_contra ne
    exact hf (mem_inter.mp x.2).1 (mem_inter.mp y.2).1 ne (clique x.2 y.2 ne) he
  have injG : Function.Injective (fun x : ↥(A ∩ B) => g x) := by
    intro x y he
    apply Subtype.ext
    by_contra ne
    exact hg (mem_inter.mp x.2).2 (mem_inter.mp y.2).2 ne (clique x.2 y.2 ne) he
  obtain ⟨σ, agree⟩ := Equiv.Perm.exists_extending_pair _ _ injG injF
  let c (v : V) := if v ∈ A then f v else σ (g v)
  have ca (v) (hv : v ∈ A) : c v = f v := if_pos hv
  have cb (v) (hv : v ∈ B) : c v = σ (g v) := by
    by_cases h : v ∈ A
    · exact (ca v h).trans (agree ⟨v, mem_inter.mpr ⟨h, hv⟩⟩).symm
    · exact if_neg h
  refine ⟨c, ?_⟩
  intro v hv w hw ne edge
  have cover : (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    rcases mem_union.mp hv with va | vb <;> rcases mem_union.mp hw with wa | wb
    · exact .inl ⟨va, wa⟩
    · exact (sep v va w wb edge).elim (fun h => .inr ⟨h, wb⟩) (fun h => .inl ⟨va, h⟩)
    · exact (sep w wa v vb (sym v w edge)).elim (fun h => .inr ⟨vb, h⟩) (fun h => .inl ⟨h, wa⟩)
    · exact .inr ⟨vb, wb⟩
  rcases cover with ⟨va, wa⟩ | ⟨vb, wb⟩
  · rw [ca v va, ca w wa]
    exact hf va wa ne edge
  · rw [cb v vb, cb w wb]
    exact σ.injective.ne (hg vb wb ne edge)

end Separator

/-- Among descriptions of the same graph by refinements of the original
partitions, maximize the total number of occupied labels. We allow a changed
description only if a singleton fiber is present. Every split used below
creates such a singleton, so this extra condition costs nothing. -/
lemma simplify_layers {V A : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (L : Fin 3 → V → A) (embed : A ↪ V) :
    ∃ M : Fin 3 → V → V,
      (∀ h v w, M h v = M h w → L h v = L h w) ∧
      (∀ v ∈ S, ∀ w ∈ S, (∃ h, L h v = L h w) → ∃ h, M h v = M h w) ∧
      ((∀ h v w, L h v = L h w → M h v = M h w) ∨
        ∃ v ∈ S, ∃ h, (S.filter (fun w => M h w = M h v)).card = 1) ∧
      ∀ v ∈ S, ∀ h, 1 < (S.filter (fun w => M h w = M h v)).card →
        ∃ w ∈ S, w ≠ v ∧ M h w = M h v ∧ ∀ l, M l w = M l v → l = h := by
  classical
  let eligible (M : Fin 3 → V → V) :=
    (∀ h v w, M h v = M h w → L h v = L h w) ∧
    (∀ v ∈ S, ∀ w ∈ S, (∃ h, L h v = L h w) → ∃ h, M h v = M h w) ∧
    ((∀ h v w, L h v = L h w → M h v = M h w) ∨
      ∃ v ∈ S, ∃ h, (S.filter (fun w => M h w = M h v)).card = 1)
  let score (M : Fin 3 → V → V) := ∑ h, (S.image (M h)).card
  have init : eligible (fun h v => embed (L h v)) := by
    refine ⟨fun _ _ _ e => embed.injective e, ?_, .inl fun _ _ _ e => congrArg embed e⟩
    rintro v _ w _ ⟨h, e⟩
    exact ⟨h, congrArg embed e⟩
  obtain ⟨M, ok, best⟩ := exists_max_image (univ.filter eligible) score
    ⟨_, mem_filter.mpr ⟨mem_univ _, init⟩⟩
  obtain ⟨refines, covers, shape⟩ := (mem_filter.mp ok).2
  refine ⟨M, refines, covers, shape, ?_⟩
  intro v hv h large
  obtain ⟨u, hu, uv⟩ := exists_mem_ne large v
  obtain ⟨us, same⟩ := mem_filter.mp hu
  have spare : ∃ t, t ∉ univ.image (M h) := by
    by_contra! full
    have le : univ ⊆ univ.image (M h) := fun t _ => full t
    have inj := card_image_iff.mp (le_antisymm card_image_le (card_le_card le))
    exact uv (inj (mem_univ _) (mem_univ _) same)
  obtain ⟨t, fresh⟩ := spare
  by_contra redundant
  let D (l : Fin 3) (x : V) := if l = h ∧ x = v then t else M l x
  have atV : D h v = t := if_pos ⟨rfl, rfl⟩
  have away (l x) (no : ¬ (l = h ∧ x = v)) : D l x = M l x := if_neg no
  have fresh' (w) : M h w ≠ t := fun e => fresh (mem_image.mpr ⟨w, mem_univ _, e⟩)
  have splitOff (x) (eq : D h x = D h v) : x = v := by
    by_contra ne
    rw [atV, away h x (fun p => ne p.2)] at eq
    exact fresh' x eq
  have other (w) (hw : w ∈ S) (ne : w ≠ v) (eq : M h w = M h v) :
      ∃ l, D l w = D l v := by
    by_contra no
    apply redundant
    refine ⟨w, hw, ne, eq, ?_⟩
    intro l e
    by_contra lh
    apply no
    exact ⟨l, by simpa only [D, lh, false_and, if_false] using e⟩
  have good : eligible D := by
    refine ⟨?_, ?_, .inr ⟨v, hv, h, ?_⟩⟩
    · intro l x y e
      by_cases a : l = h ∧ x = v
      · obtain ⟨rfl, rfl⟩ := a
        exact congrArg (L _) (splitOff y e.symm).symm
      by_cases b : l = h ∧ y = v
      · obtain ⟨rfl, rfl⟩ := b
        exact congrArg (L _) (splitOff x e)
      rw [away l x a, away l y b] at e
      exact refines l x y e
    · intro x hx y hy near
      obtain ⟨l, el⟩ := covers x hx y hy near
      by_cases xy : x = y
      · exact ⟨l, congrArg (D l) xy⟩
      by_cases a : l = h ∧ x = v
      · rw [a.1, a.2] at el
        obtain ⟨r, er⟩ := other y hy (fun e => xy (a.2.trans e.symm)) el.symm
        exact ⟨r, a.2.symm ▸ er.symm⟩
      by_cases b : l = h ∧ y = v
      · rw [b.1, b.2] at el
        obtain ⟨r, er⟩ := other x hx (fun e => xy (e.trans b.2.symm)) el
        exact ⟨r, b.2.symm ▸ er⟩
      exact ⟨l, (away l x a).trans (el.trans (away l y b).symm)⟩
    · have eq : S.filter (fun x => D h x = D h v) = {v} := by
        ext w
        exact ⟨fun hw => mem_singleton.mpr (splitOff w (mem_filter.mp hw).2),
          fun hw => by rw [mem_singleton.mp hw]; exact mem_filter.mpr ⟨hv, rfl⟩⟩
      rw [eq, card_singleton]
  have sub (l) : S.image (M l) ⊆ S.image (D l) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    by_cases cond : l = h ∧ x = v
    · rw [cond.1, cond.2]
      exact mem_image.mpr ⟨u, us, (away h u (fun p => uv p.2)).trans same⟩
    exact mem_image.mpr ⟨x, hx, away l x cond⟩
  have strict : S.image (M h) ⊂ S.image (D h) :=
    ⟨sub h, fun back => fresh (image_mono (M h) (subset_univ S) (back (mem_image.mpr ⟨v, hv, atV⟩)))⟩
  have more : score M < score D :=
    sum_lt_sum (fun l _ => card_le_card (sub l)) ⟨h, mem_univ _, card_lt_card strict⟩
  exact (not_lt.mpr (best D (mem_filter.mpr ⟨mem_univ _, good⟩))) more

section Counting

variable {k : ℕ} (L : Fin 3 → Fin (4*k) → Fin (4*k))

/-- Two coincident coordinates consume two slots for every member of their
intersection. Count their union only once, then add the third fiber. -/
lemma degree_bound
    (S : Finset (Fin (4*k)))
    (size : ∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4)
    (x : Fin (4*k)) (hx : x ∈ S)
    (i j : Fin 3) (ij : i ≠ j) :
    (let F := fun h => S.filter (fun v => L h v = L h x)
     ((S.erase x).filter (fun v => ∃ h, L h x = L h v)).card +
       (F i ∩ F j).card ≤ (F i).card + (F j).card + 2) := by
  let F := fun h => S.filter (fun v => L h v = L h x)
  obtain ⟨t, ti, tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
  have cap : (F t).card ≤ 4 := size t x
  have mem (h) : x ∈ F h := mem_filter.mpr ⟨hx, rfl⟩
  have sub : (S.erase x).filter (fun v => ∃ h, L h x = L h v) ⊆
      ((F i ∪ F j).erase x) ∪ (F t).erase x := by
    intro v hv
    obtain ⟨he, h, hh⟩ := mem_filter.mp hv
    obtain ⟨ne, hs⟩ := mem_erase.mp he
    have vh : v ∈ F h := mem_filter.mpr ⟨hs, hh.symm⟩
    have cases : h = i ∨ h = j ∨ h = t := by omega
    rcases cases with rfl | rfl | rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨ne, mem_union_left _ vh⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨ne, mem_union_right _ vh⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨ne, vh⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  have hi : x ∈ F i ∪ F j := mem_union_left _ (mem i)
  rw [card_erase_of_mem hi, card_erase_of_mem (mem t)] at bd
  have := card_union_add_card_inter (F i) (F j)
  have pos := card_pos.mpr (show (F i ∪ F j).Nonempty from ⟨x, hi⟩)
  change _ + (F i ∩ F j).card ≤ (F i).card + (F j).card + 2
  omega

end Counting
/-- Linear case with a singleton or two unsaturated fibers through x. -/
def H1 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4*k) → Fin (4*k)),
    Function.Injective (fun v i => L i v) →
    ∀ (S : Finset (Fin (4*k))) (x : Fin (4*k)) (i j : Fin 3), x ∈ S → i ≠ j →
    let F := fun h y => S.filter (fun v => L h v = L h y)
    let E := fun u v => ∃ h, L h u = L h v
    let N := fun y => (S.erase y).filter (E y)
    let P := fun (y : Fin (4*k)) (c : Fin (4*k) → Fin 6) =>
      (↑(S.erase y) : Set _).Pairwise (fun v w => E v w → c v ≠ c w)
    (∀ h y, (F h y).card ≤ 4) →
    (∀ v ∈ S, ∀ h, 1 < (F h v).card →
      ∃ w ∈ S, w ≠ v ∧ L h w = L h v ∧ ∀ l, L l w = L l v → l = h) →
    (F i x ∩ F j x).card = 1 →
    ((F i x).card = 1 ∨ ((F i x).card ≤ 3 ∧ (F j x).card ≤ 3)) →
    (∀ y ∈ S, ∀ h l, h ≠ l → (F h y ∩ F l y).card ≤ 1) →
    (N x).card ≤ 7 →
    (∀ y ∈ S, 6 ≤ (N y).card) →
    (∀ A B : Finset (Fin (4*k)), A ⊂ S → B ⊂ S → A ∪ B = S →
      (↑(A ∩ B) : Set _).Pairwise E →
      ∃ v ∈ A, ∃ w ∈ B, E v w ∧ v ∉ B ∧ w ∉ A) →
    (∀ y ∈ S, ∃ c, P y c) →
    (∀ y ∈ S, ∀ c, P y c → ∀ a b : Fin 6, a ≠ b →
      ∃ u ∈ S.erase y, ∃ v ∈ S.erase y, E y u ∧ E y v ∧ c u = a ∧ c v = b ∧
        Relation.ReflTransGen (fun p q => p ∈ S.erase y ∧ q ∈ S.erase y ∧ E p q ∧
          (c p = a ∨ c p = b) ∧ (c q = a ∨ c q = b) ∧
          (E y p → c p = a) ∧ (E y q → c q = b)) u v) → False

/-- Maximum intersection two. Both fibers have at least three members. -/
def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4*k) → Fin (4*k)),
    Function.Injective (fun v i => L i v) →
    ∀ (S : Finset (Fin (4*k))) (x : Fin (4*k)) (i j : Fin 3), x ∈ S → i ≠ j →
    let F := fun h y => S.filter (fun v => L h v = L h y)
    let E := fun u v => ∃ h, L h u = L h v
    let N := fun y => (S.erase y).filter (E y)
    let P := fun (y : Fin (4*k)) (c : Fin (4*k) → Fin 6) =>
      (↑(S.erase y) : Set _).Pairwise (fun v w => E v w → c v ≠ c w)
    (∀ h y, (F h y).card ≤ 4) →
    (∀ v ∈ S, ∀ h, 1 < (F h v).card →
      ∃ w ∈ S, w ≠ v ∧ L h w = L h v ∧ ∀ l, L l w = L l v → l = h) →
    (F i x ∩ F j x).card = 2 →
    2 < (F i x).card → 2 < (F j x).card →
    (∀ y ∈ S, ∀ h l, h ≠ l → (F h y ∩ F l y).card ≤ 2) →
    (N x).card ≤ 8 →
    (∀ y ∈ S, 6 ≤ (N y).card) →
    (∀ A B : Finset (Fin (4*k)), A ⊂ S → B ⊂ S → A ∪ B = S →
      (↑(A ∩ B) : Set _).Pairwise E →
      ∃ v ∈ A, ∃ w ∈ B, E v w ∧ v ∉ B ∧ w ∉ A) →
    (∀ y ∈ S, ∃ c, P y c) →
    (∀ y ∈ S, ∀ c, P y c → ∀ a b : Fin 6, a ≠ b →
      ∃ u ∈ S.erase y, ∃ v ∈ S.erase y, E y u ∧ E y v ∧ c u = a ∧ c v = b ∧
        Relation.ReflTransGen (fun p q => p ∈ S.erase y ∧ q ∈ S.erase y ∧ E p q ∧
          (c p = a ∨ c p = b) ∧ (c q = a ∨ c q = b) ∧
          (E y p → c p = a) ∧ (E y q → c q = b)) u v) → False

/-- Maximum intersection three. Both fibers are full. -/
def H3 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4*k) → Fin (4*k)),
    Function.Injective (fun v i => L i v) →
    ∀ (S : Finset (Fin (4*k))) (x : Fin (4*k)) (i j : Fin 3), x ∈ S → i ≠ j →
    let F := fun h y => S.filter (fun v => L h v = L h y)
    let E := fun u v => ∃ h, L h u = L h v
    let N := fun y => (S.erase y).filter (E y)
    let P := fun (y : Fin (4*k)) (c : Fin (4*k) → Fin 6) =>
      (↑(S.erase y) : Set _).Pairwise (fun v w => E v w → c v ≠ c w)
    (∀ h y, (F h y).card ≤ 4) →
    (∀ v ∈ S, ∀ h, 1 < (F h v).card →
      ∃ w ∈ S, w ≠ v ∧ L h w = L h v ∧ ∀ l, L l w = L l v → l = h) →
    (F i x ∩ F j x).card = 3 →
    3 < (F i x).card → 3 < (F j x).card →
    (∀ y ∈ S, ∀ h l, h ≠ l → (F h y ∩ F l y).card ≤ 3) →
    (N x).card ≤ 7 →
    (∀ y ∈ S, 6 ≤ (N y).card) →
    (∀ A B : Finset (Fin (4*k)), A ⊂ S → B ⊂ S → A ∪ B = S →
      (↑(A ∩ B) : Set _).Pairwise E →
      ∃ v ∈ A, ∃ w ∈ B, E v w ∧ v ∉ B ∧ w ∉ A) →
    (∀ y ∈ S, ∃ c, P y c) →
    (∀ y ∈ S, ∀ c, P y c → ∀ a b : Fin 6, a ≠ b →
      ∃ u ∈ S.erase y, ∃ v ∈ S.erase y, E y u ∧ E y v ∧ c u = a ∧ c v = b ∧
        Relation.ReflTransGen (fun p q => p ∈ S.erase y ∧ q ∈ S.erase y ∧ E p q ∧
          (c p = a ∨ c p = b) ∧ (c q = a ∨ c q = b) ∧
          (E y p → c p = a) ∧ (E y q → c q = b)) u v) → False


/-- In a minimal representation, two nontrivially overlapping fibers must each
extend strictly past their intersection. -/
lemma protrudes {V : Type} [DecidableEq V] (L : Fin 3 → V → V) (S : Finset V)
    (essential : ∀ v ∈ S, ∀ h, 1 < (S.filter (fun w => L h w = L h v)).card →
      ∃ w ∈ S, w ≠ v ∧ L h w = L h v ∧ ∀ l, L l w = L l v → l = h)
    (z : V) (hz : z ∈ S) (h l : Fin 3) (hl : h ≠ l) :
    let F := fun i => S.filter (fun v => L i v = L i z)
    1 < (F h ∩ F l).card → (F h ∩ F l).card < (F h).card := by
  intro F many
  obtain ⟨w, hw, _, eq, only⟩ := essential z hz h (many.trans_le (card_le_card inter_subset_left))
  apply card_lt_card
  refine ⟨inter_subset_left, fun back => ?_⟩
  have inside : w ∈ F h := mem_filter.mpr ⟨hw, eq⟩
  exact hl (only l (mem_filter.mp (mem_inter.mp (back inside)).2).2).symm

set_option maxHeartbeats 1000000 in
lemma rule_out (h1 : H1) (h2 : H2) (h3 : H3)
    {k : ℕ} (L : Fin 3 → Fin (4*k) → Fin (4*k)) (S : Finset (Fin (4*k)))
    (inj : Function.Injective (fun v i => L i v))
    (cap : ∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4)
    (essential : ∀ v ∈ S, ∀ h, 1 < (S.filter (fun w => L h w = L h v)).card →
      ∃ w ∈ S, w ≠ v ∧ L h w = L h v ∧ ∀ l, L l w = L l v → l = h)
    (mark : let F := fun h y => S.filter (fun v => L h v = L h y)
            ∃ x ∈ S, ∃ i j, i ≠ j ∧ ((F i x).card = 1 ∨
              ((F i x).card ≤ 3 ∧ (F j x).card ≤ 3) ∨ 1 < (F i x ∩ F j x).card))
    (bad : ¬ ∃ c : Fin (4*k) → Fin 6, (S : Set _).Pairwise
      (fun v w => (∃ h, L h v = L h w) → c v ≠ c w))
    (minimal : ∀ T ⊂ S, ∃ c : Fin (4*k) → Fin 6, (T : Set _).Pairwise
      (fun v w => (∃ h, L h v = L h w) → c v ≠ c w)) : False := by
  classical
  obtain ⟨x, hx, i, j, ij, shape⟩ := mark
  let E (v w : Fin (4*k)) := ∃ h, L h v = L h w
  have sym : ∀ v w, E v w → E w v := by
    rintro v w ⟨h, e⟩
    exact ⟨h, e.symm⟩
  let good (S : Finset (Fin (4*k))) := ∃ c : Fin (4*k) → Fin 6,
    (S : Set _).Pairwise (fun v w => E v w → c v ≠ c w)
  have del (y) (hy : y ∈ S) : good (S.erase y) := minimal _ (erase_ssubset hy)
  have paths (y) (_hy : y ∈ S) := external_path sym S y bad
  let N := fun y => (S.erase y).filter (E y)
  have low (y) (hy : y ∈ S) : 6 ≤ (N y).card := by
    obtain ⟨c, hc⟩ := del y hy
    have all : univ ⊆ (N y).image c := by
      intro a _
      by_contra miss
      exact bad (fill_vertex sym S y c hc a fun v hv e he =>
        miss (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, e⟩, he⟩))
    simpa using (card_le_card all).trans card_image_le
  have cut (A B : Finset (Fin (4*k))) (sa : A ⊂ S) (sb : B ⊂ S) (cover : A ∪ B = S)
      (cl : (↑(A ∩ B) : Set _).Pairwise E) :
      ∃ v ∈ A, ∃ w ∈ B, E v w ∧ v ∉ B ∧ w ∉ A := by
    by_contra none
    have sep : ∀ v ∈ A, ∀ w ∈ B, E v w → v ∈ B ∨ w ∈ A := by
      intro v va w wb e
      by_cases vb : v ∈ B
      · exact Or.inl vb
      exact Or.inr (Classical.byContradiction fun wa => none ⟨v, va, w, wb, e, vb, wa⟩)
    have h := glue sym A B cl sep (minimal A sa) (minimal B sb)
    rw [cover] at h
    exact bad h
  let F := fun h y => S.filter (fun v => L h v = L h y)
  let choices := (S ×ˢ (univ ×ˢ univ : Finset (Fin 3 × Fin 3))).filter
    (fun p => p.2.1 ≠ p.2.2)
  have choice (y) (hy : y ∈ S) (h l : Fin 3) (hl : h ≠ l) : (y,h,l) ∈ choices :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hy, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩, hl⟩
  let score := fun p : Fin (4*k) × Fin 3 × Fin 3 => (F p.2.1 p.1 ∩ F p.2.2 p.1).card
  obtain ⟨⟨z,h,l⟩, hzhl, high⟩ := exists_max_image choices score ⟨_, choice x hx i j ij⟩
  have hz : z ∈ S := (mem_product.mp (mem_filter.mp hzhl).1).1
  have hl : h ≠ l := (mem_filter.mp hzhl).2
  let m := (F h z ∩ F l z).card
  have top (y) (hy : y ∈ S) (p q : Fin 3) (pq : p ≠ q) :
      (F p y ∩ F q y).card ≤ m := high _ (choice y hy p q pq)
  have base : x ∈ F i x ∩ F j x :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨hx, rfl⟩, mem_filter.mpr ⟨hx, rfl⟩⟩
  have pos : 0 < (F i x ∩ F j x).card := card_pos.mpr ⟨_, base⟩
  have one := top x hx i j ij
  by_cases many : 1 < m
  · have a : m < (F h z).card := protrudes L S essential z hz h l hl many
    have b : m < (F l z).card := by
      have flip : (F l z ∩ F h z).card = m := congrArg Finset.card (inter_comm _ _)
      rw [← flip]
      exact protrudes L S essential z hz l h hl.symm (flip.symm ▸ many)
    have bound : (N z).card + m ≤ 10 :=
      (degree_bound L S cap z hz h l hl).trans (Nat.add_le_add_right (Nat.add_le_add (cap h z) (cap l z)) 2)
    have small : m < 4 := a.trans_le (cap h z)
    rcases (show m = 2 ∨ m = 3 by omega) with e | e
    · rw [e] at top a b
      exact h2 k L inj S z h l hz hl cap essential e a b top
        (by change (N z).card ≤ 8; omega) low cut del paths
    · rw [e] at top a b
      exact h3 k L inj S z h l hz hl cap essential e a b top
        (by change (N z).card ≤ 7; omega) low cut del paths
  · have eq : (F i x ∩ F j x).card = 1 := by omega
    have weak : (F i x).card = 1 ∨ ((F i x).card ≤ 3 ∧ (F j x).card ≤ 3) :=
      shape.imp_right (fun rest => rest.resolve_right (by rw [eq]; omega))
    have up : (N x).card ≤ 7 := by
      have aux : (N x).card + (F i x ∩ F j x).card ≤ (F i x).card + (F j x).card + 2 :=
        degree_bound L S cap x hx i j ij
      have f : (F j x).card ≤ 4 := cap j x
      rcases weak with e | ⟨fi, fj⟩ <;> omega
    rw [show m = 1 by omega] at top
    exact h1 k L inj S x i j hx ij cap essential eq weak top up low cut del paths

set_option maxHeartbeats 1500000 in
lemma color_union (h1 : H1) (h2 : H2) (h3 : H3)
    {k : ℕ} (L : Fin 3 → Fin (4*k) → Fin k)
    (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (inj : Function.Injective (fun v i => L i v))
    (R Q : Finset (Fin (4*k))) (i j : Fin 3) (ij : i ≠ j)
    (two : 2 ≤ Q.card)
    (shared : ∀ v ∈ Q, ∀ w ∈ Q, L i v = L i w ∧ L j v = L j w)
    (hr : ∃ c : Fin (4*k) → Fin 6,
      (R : Set _).Pairwise (fun v w => (∃ h, L h v = L h w) → c v ≠ c w)) :
    ∃ c : Fin (4*k) → Fin 6,
      (↑(R ∪ Q) : Set _).Pairwise (fun v w => (∃ h, L h v = L h w) → c v ≠ c w) := by
  classical
  let E (v w : Fin (4*k)) := ∃ h, L h v = L h w
  let good (S : Finset (Fin (4*k))) := ∃ c : Fin (4*k) → Fin 6,
    (S : Set _).Pairwise (fun v w => E v w → c v ≠ c w)
  by_contra fail
  let badSets := (R ∪ Q).powerset.filter (fun S => ¬ good S)
  have ex : badSets.Nonempty := ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fail⟩⟩
  obtain ⟨S, hS, least⟩ := exists_min_image badSets Finset.card ex
  obtain ⟨sub, bad⟩ := mem_filter.mp hS
  have sub' := mem_powerset.mp sub
  have minimal (T : Finset (Fin (4*k))) (lt : T ⊂ S) : good T := by
    by_contra notGood
    have := least T (mem_filter.mpr ⟨mem_powerset.mpr (lt.1.trans sub'), notGood⟩)
    exact (not_lt.mpr this) (card_lt_card lt)
  have meet : ∃ x ∈ S, x ∈ Q := by
    by_contra no
    apply bad
    have sr : S ⊆ R := fun x hx => (mem_union.mp (sub' hx)).resolve_right fun q => no ⟨x, hx, q⟩
    obtain ⟨c, hc⟩ := hr
    exact ⟨c, fun _ hv _ hw => hc (sr hv) (sr hw)⟩
  obtain ⟨x, hx, xq⟩ := meet
  let embed : Fin k ↪ Fin (4*k) := Fin.castLEEmb (by omega)
  obtain ⟨M, back, cover, mode, essential⟩ := simplify_layers S L embed
  have simple : Function.Injective (fun v i => M i v) := by
    intro v w e
    exact inj (funext fun h => back h v w (congrFun e h))
  let F := fun h y => S.filter (fun v => M h v = M h y)
  have cap (h y) : (F h y).card ≤ 4 := by
    have le : F h y ⊆ univ.filter (fun v => L h v = L h y) :=
      fun v hv => mem_filter.mpr ⟨mem_univ _, back h v y (mem_filter.mp hv).2⟩
    simpa only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, size] using card_le_card le
  apply rule_out h1 h2 h3 M S simple cap essential
  · rcases mode with same | ⟨v, hv, p, single⟩
    · refine ⟨x, hx, i, j, ij, Or.inr ?_⟩
      obtain ⟨w, wq, ne⟩ := exists_mem_ne (show 1 < Q.card by omega) x
      obtain ⟨wi, wj⟩ := shared w wq x xq
      by_cases ws : w ∈ S
      · have member (v) (vs : v ∈ S) (vi : L i v = L i x) (vj : L j v = L j x) :
            v ∈ F i x ∩ F j x :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨vs, same i v x vi⟩, mem_filter.mpr ⟨vs, same j v x vj⟩⟩
        exact Or.inr (one_lt_card.mpr ⟨w, member w ws wi wj, x, member x hx rfl rfl, ne⟩)
      · have small (p) (hp : L p w = L p x) : (F p x).card ≤ 3 := by
          have disj : Disjoint {w} S := disjoint_singleton_left.mpr ws
          have bd := OMA.R_mo_143656_R2.exterior_count (L p) (size p) S {w} disj (L p x)
            (fun v hv => (congrArg (L p) (mem_singleton.mp hv)).trans hp)
          rw [card_singleton] at bd
          have le : F p x ⊆ S.filter (fun v => L p v = L p x) := by
            intro v hv
            exact mem_filter.mpr ⟨(mem_filter.mp hv).1, back p v x (mem_filter.mp hv).2⟩
          exact (card_le_card le).trans (Nat.le_of_succ_le_succ bd)
        exact Or.inl ⟨small i wi, small j wj⟩
    · obtain ⟨q, pq⟩ := (by decide : ∀ p : Fin 3, ∃ q, p ≠ q) p
      exact ⟨v, hv, p, q, pq, Or.inl single⟩
  · rintro ⟨c, hc⟩
    apply bad
    exact ⟨c, fun v hv w hw ne e => hc hv hw ne (cover v hv w hw e)⟩
  · intro T lt
    obtain ⟨c, hc⟩ := minimal T lt
    refine ⟨c, ?_⟩
    rintro v hv w hw ne ⟨h, e⟩
    exact hc hv hw ne ⟨h, back h v w e⟩

/-- The colors on Q themselves witness all the required Hall inequalities. -/
theorem main : H1 → H2 → H3 → OMA.R_mo_143656_R2.H2 := by
  intro h1 h2 h3 k L size inj R Q i j t a b ij _ _ disj two _ inside _ _ hr
  have shared (v) (hv : v ∈ Q) (w) (hw : w ∈ Q) : L i v = L i w ∧ L j v = L j w :=
    ⟨(inside v hv).1.trans (inside w hw).1.symm, (inside v hv).2.trans (inside w hw).2.symm⟩
  obtain ⟨c, hc⟩ := color_union h1 h2 h3 L size inj R Q i j ij two shared hr
  have left (v) (hv : v ∈ R) : v ∈ R ∪ Q := mem_union_left _ hv
  have right (v : Q) : v.val ∈ R ∪ Q := mem_union_right _ v.property
  refine ⟨c, fun v hv w hw => hc (left v hv) (left w hw), ?_⟩
  intro common privateColors T _ _
  apply card_le_card_of_injOn (fun v : Q => c v.val)
  · intro v hv
    apply mem_biUnion.mpr
    refine ⟨v, hv, mem_compl.mpr ?_⟩
    intro banned
    have avoid (w) (hw : w ∈ R) (eq : c w = c v.val) (e : ∃ h, L h w = L h v.val) : False :=
      hc (left w hw) (right v) (fun d => disjoint_left.mp disj v.property (d ▸ hw)) e eq
    rcases mem_union.mp banned with common | own
    · obtain ⟨w, hw, eq⟩ := mem_image.mp common
      obtain ⟨wr, wi | wj⟩ := mem_filter.mp hw
      · exact avoid w wr eq ⟨i, wi.trans (inside _ v.property).1.symm⟩
      · exact avoid w wr eq ⟨j, wj.trans (inside _ v.property).2.symm⟩
    · obtain ⟨w, hw, eq⟩ := mem_image.mp own
      exact avoid w (mem_filter.mp hw).1 eq ⟨t, (mem_filter.mp hw).2⟩
  · intro v _ w _ eq
    apply Subtype.ext
    by_contra ne
    exact hc (right v) (right w) ne ⟨i, (shared _ v.property _ w.property).1⟩ eq

end OMA.R_mo_143656_R2_H2_R1
