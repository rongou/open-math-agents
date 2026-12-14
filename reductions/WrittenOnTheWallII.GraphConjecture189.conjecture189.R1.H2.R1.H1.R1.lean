import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1
import Mathlib

/-!
# Written on the Wall II, Conjecture 189: discharging all separable diameter-4 graphs

This reduction proves that every finite simple connected separable graph of diameter 4 satisfying
`∀ x, distEven G x ≤ 1 + secondSmallestDegree G` admits a Hamiltonian path, using neither the
triangle, size, nor independent-set neighborhood hypotheses.

Proof summary (single-cut, block-cut-tree-free):
- **Root-preserving Bondy-Chvatal closure (`Cut189.clique_closure`)**: adding any non-edge `xy`
  inside a finset `S` with `d_F(x) + d_F(y) ≥ |S|` preserves the set of starting vertices of
  spanning paths of `S`.
- **Parity side bound (`Cut189.side_bound`)**: at any cut vertex `c` and deletion component `U`,
  for every `y ∉ U`, `dist(u, y) = 1 + dist(c, y)` for a neighbor `u ∈ U` of `c`, partitioning
  `Uᶜ` across `E(c)` and `E(u)` and forcing `|Uᶜ| ≤ 2σ` whenever `U` contains a high vertex
  (equality `2σ + 1` contradicts diameter 4).
- **No low pendant (`Cut189.no_low_pendant`)**: both sides of a single cut `c` have order `≤ 2σ`,
  yielding rooted paths from `c` that glue to a Hamiltonian path.
- **Low pendant (`Cut189.low_pendant`)**: forces tight order `n = 2σ + 2` and disjoint partition
  `V \ {z, c} = A ⊔ K` (`|A| = σ - 1`, `|K| = σ + 1`); completing `K` and `H × A` via
  root-preserving closure and interleaving a maximal `A`-path with gateways recovers a spanning
  path from `z`.

The remaining 2-connected diameter-4 case is split by minimum degree into `H1` (`G.minDegree ≤ 2`)
and `H2` (`3 ≤ G.minDegree`), mirroring `R1.H1.R1`. Both subcases are non-vacuous (for instance,
clique blow-ups of `P_5` with part sizes `(1,2,2,3,1)` and `(1,3,2,3,1)` realize `H1` and `H2`
respectively).
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1_H1_R1

open SimpleGraph

/-- 2-connected diameter-4 graphs with a triangle and minimum degree at most 2. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.diam = 4 →
    (∀ c : V, (G.induce (({c} : Set V)ᶜ)).Connected) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.minDegree + secondSmallestDegree G + 1 < Fintype.card V →
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) →
    G.minDegree ≤ 2 →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- 2-connected diameter-4 graphs with a triangle and minimum degree at least 3. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.diam = 4 →
    (∀ c : V, (G.induce (({c} : Set V)ᶜ)).Connected) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.minDegree + secondSmallestDegree G + 1 < Fintype.card V →
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) →
    3 ≤ G.minDegree →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

namespace Cut189
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private structure Bank (G : SimpleGraph V) (c : V) (U : Finset V) : Prop where
  ne : U.Nonempty
  root : c ∉ U
  closed : ∀ ⦃x y⦄, x ∈ U → G.Adj x y → y ∈ U ∨ y = c

private theorem banks [Nontrivial V] {c : V} (hn : ¬(G.induce (({c} : Set V)ᶜ)).Connected) :
    ∃ U D : Finset V, Bank G c U ∧ Bank G c D ∧ ∀ x, x ∈ D ↔ x ≠ c ∧ x ∉ U := by
  classical
  let T := ({c} : Set V)ᶜ
  haveI : Nonempty T := by
    obtain ⟨d, hd⟩ := exists_ne c
    exact ⟨⟨d, hd⟩⟩
  have hnp : ¬(G.induce T).Preconnected := fun h => hn ⟨h⟩
  change ¬∀ a b : T, (G.induce T).Reachable a b at hnp
  push Not at hnp
  obtain ⟨a,b,hab⟩ := hnp
  let U := Finset.univ.filter (fun x : V => ∃ h : x ∈ T, (G.induce T).Reachable a ⟨x,h⟩)
  let D := Finset.univ.filter (fun x : V => x ≠ c ∧ x ∉ U)
  have memU (x : V) : x ∈ U ↔ ∃ h : x ∈ T, (G.induce T).Reachable a ⟨x,h⟩ := by simp [U]
  have memD (x : V) : x ∈ D ↔ x ≠ c ∧ x ∉ U := by simp [D]
  have edgeU {x y : V} (hx : x ∈ U) (hxy : G.Adj x y) (hy : y ≠ c) : y ∈ U := by
    obtain ⟨h,hr⟩ := (memU _).mp hx
    exact (memU _).mpr ⟨hy, hr.trans ((induce_adj.mpr hxy).reachable)⟩
  refine ⟨U,D, ⟨⟨a,(memU _).mpr ⟨a.property,.refl _⟩⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,memD⟩
  · intro h
    obtain ⟨h',-⟩ := (memU _).mp h
    exact h' rfl
  · intro x y hx hxy
    exact or_iff_not_imp_right.mpr (edgeU hx hxy)
  · refine ⟨b,(memD _).mpr ⟨b.property, fun h => ?_⟩⟩
    exact hab ((memU _).mp h).choose_spec
  · exact fun h => ((memD _).mp h).1 rfl
  · intro x y hx hxy
    obtain ⟨hxc,hx⟩ := (memD _).mp hx
    by_cases hy : y = c
    · exact Or.inr hy
    · exact Or.inl ((memD _).mpr ⟨hy, fun hyU => hx (edgeU hyU hxy.symm hxc)⟩)

private theorem propagation (hc : G.Connected) {P : V → Prop} {a : V} (ha : P a)
    (step : ∀ ⦃x y⦄, P x → G.Adj x y → P y) (y : V) : P y := by
  obtain ⟨p⟩ := hc a y
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih (step ha h)

private theorem Bank.neighbor {c U} (B : Bank G c U) (hc : G.Connected) : ∃ u ∈ U, G.Adj c u := by
  by_contra! h
  obtain ⟨a,ha⟩ := B.ne
  apply B.root
  apply propagation hc ha _ c
  intro x y hx hxy
  rcases B.closed hx hxy with hy|rfl
  · exact hy
  · exact False.elim (h x hx hxy.symm)

private theorem Bank.hit {c U} (B : Bank G c U) {x y} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) : c ∈ p.support := by
  induction p with
  | nil => contradiction
  | cons h p ih =>
    rcases B.closed hx h with h|rfl
    · simp [ih h hy]
    · simp

private theorem Bank.cross {c U} (B : Bank G c U) (hc : G.Connected) {x y} (hx : x ∈ U) (hy : y ∉ U) :
    G.dist x y = G.dist x c + G.dist c y := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  apply le_antisymm hc.dist_triangle
  have h := B.hit p hx hy
  have hlen := congrArg Walk.length (p.take_spec h)
  rw [Walk.length_append, hp] at hlen
  exact hlen ▸ Nat.add_le_add (dist_le (p.takeUntil c h)) (dist_le (p.dropUntil c h))

private noncomputable def ev (G : SimpleGraph V) (x : V) : Finset V := by
  classical exact Finset.univ.filter (fun y => Even (G.dist x y))

private theorem mem_ev {x y : V} : y ∈ ev G x ↔ Even (G.dist x y) := by classical simp [ev]

private theorem ev_card (x : V) : (ev G x).card = G.distEven x := by classical rfl

variable [DecidableRel G.Adj]

private theorem Bank.size {c U} (B : Bank G c U) {x} (hx : x ∈ U) : G.degree x ≤ U.card := by
  have h : G.neighborFinset x ⊆ (insert c U).erase x := by
    intro y hy
    have hxy := (G.mem_neighborFinset _ _).mp hy
    exact Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_insert.mpr (B.closed hx hxy).symm⟩
  have h' := Finset.card_le_card h
  simpa [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hx), Finset.card_insert_of_notMem B.root] using h'

private theorem Bank.cover {c U u} (B : Bank G c U) (hc : G.Connected) (hu : u ∈ U) (hcu : G.Adj c u) :
    insert u Uᶜ ⊆ ev G c ∪ ev G u := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hout
  · simp [mem_ev]
  · have h := B.cross hc hu (Finset.mem_compl.mp hout)
    rw [dist_eq_one_iff_adj.mpr hcu.symm, Nat.add_comm] at h
    simp only [Finset.mem_union, mem_ev, h, Nat.even_add_one]
    exact em _

private theorem Bank.bound {c U s} (B : Bank G c U) (hc : G.Connected) (hd : G.diam = 4)
    (he : ∀ x, G.distEven x ≤ 1+s) (hhigh : ∃ x ∈ U, s ≤ G.degree x)
    {v : V} (hv : v ∉ U) (hcv : G.Adj c v) : Uᶜ.card ≤ 2*s := by
  classical
  obtain ⟨u,hu,hcu⟩ := B.neighbor hc
  obtain ⟨x,hx,hsx⟩ := hhigh
  have hsize := hsx.trans (B.size hx)
  have hsup := B.cover hc hu hcu
  have hcap : (ev G c ∪ ev G u).card ≤ 2*s+2 := by
    have h := Finset.card_union_le (ev G c) (ev G u)
    rw [ev_card, ev_card] at h
    have := he c
    have := he u
    omega
  have hu' : u ∉ Uᶜ := by simpa using hu
  have hcount := Finset.card_le_card hsup
  rw [Finset.card_insert_of_notMem hu'] at hcount
  by_contra! hbad
  have hsat := Finset.eq_of_subset_of_card_le hsup (by rw [Finset.card_insert_of_notMem hu']; omega)
  have noTwo (w : V) (hw : w ∈ U) : G.dist c w ≠ 2 := by
    intro hdw
    have : w ∈ ev G c := mem_ev.mpr (hdw ▸ (by decide : Even 2))
    have h' := hsat.symm ▸ (Finset.mem_union_left (ev G u) this)
    rcases Finset.mem_insert.mp h' with rfl|hw'
    · have := dist_eq_one_iff_adj.mpr hcu
      omega
    · exact (Finset.mem_compl.mp hw') hw
  have nearU : ∀ w, w ∈ U → G.dist c w ≤ 1 := by
    apply propagation hc (a := c) (P := fun w => w ∈ U → G.dist c w ≤ 1) (by simp)
    intro a b ha hab hb
    rcases B.closed hb hab.symm with ha'|rfl
    · have ht := hc.dist_triangle (u := c) (v := a) (w := b)
      rw [dist_eq_one_iff_adj.mpr hab] at ht
      have := ha ha'
      have := noTwo b hb
      omega
    · exact (dist_eq_one_iff_adj.mpr hab).le
  have oneU {w} (hw : w ∈ U) : G.dist w c = 1 := by
    rw [dist_comm]
    have := nearU w hw
    have hn : G.dist c w ≠ 0 := fun h => B.root ((hc.dist_eq_zero_iff.mp h).symm ▸ hw)
    omega
  have hsub : insert v U ⊆ ev G v := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simp [mem_ev]
    · apply mem_ev.mpr
      rw [dist_comm, B.cross hc hw hv, oneU hw, dist_eq_one_iff_adj.mpr hcv]
      decide
  have hsat' := Finset.eq_of_subset_of_card_le hsub (by
    rw [ev_card, Finset.card_insert_of_notMem hv]; have := he v; omega)
  have nearW : ∀ w, w ∉ U → G.dist v w ≤ 1 := by
    apply propagation hc (a := v) (P := fun w => w ∉ U → G.dist v w ≤ 1) (by simp)
    intro a b ha hab hb
    by_cases ha' : a ∈ U
    · rcases B.closed ha' hab with h|rfl
      · contradiction
      · exact (dist_eq_one_iff_adj.mpr hcv.symm).le
    · have ht := hc.dist_triangle (u := v) (v := a) (w := b)
      rw [dist_eq_one_iff_adj.mpr hab] at ht
      have := ha ha'
      by_contra! hn
      have hd2 : G.dist v b = 2 := by omega
      have hb' : b ∈ ev G v := mem_ev.mpr (hd2 ▸ (by decide : Even 2))
      rw [← hsat'] at hb'
      rcases Finset.mem_insert.mp hb' with rfl|h
      · simp at hd2
      · contradiction
  haveI : Nonempty V := ⟨v⟩
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  rw [hd] at hab
  have crossle {i j} (hi : i ∈ U) (hj : j ∉ U) : G.dist i j ≤ 3 := by
    rw [B.cross hc hi hj, oneU hi]
    have h := hc.dist_triangle (u := c) (v := v) (w := j)
    rw [dist_eq_one_iff_adj.mpr hcv] at h
    have := nearW j hj
    omega
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · have h := hc.dist_triangle (u := a) (v := c) (w := b)
    have := nearU b hb
    rw [oneU ha] at h
    omega
  · have := crossle ha hb; omega
  · have h := crossle hb ha; rw [dist_comm] at h; omega
  · have h := hc.dist_triangle (u := a) (v := v) (w := b)
    rw [dist_comm (u := a) (v := v)] at h
    have := nearW a ha
    have := nearW b hb
    omega

private def From (F : SimpleGraph V) (S : Finset V) (r : V) :=
  ∃ l : List V, l.head? = some r ∧ l.Nodup ∧ l.toFinset = S ∧ l.IsChain F.Adj

private noncomputable def nb (F : SimpleGraph V) (S : Finset V) (x : V) : Finset V := by
  classical exact S.filter (F.Adj x)

private theorem mem_nb {F : SimpleGraph V} {S : Finset V} {x y : V} : y ∈ nb F S x ↔ y ∈ S ∧ F.Adj x y := by
  classical simp [nb]

private def flip (a b i : ℕ) := if a ≤ i ∧ i ≤ b then a+b-i else i

private theorem flip_flip (a b i : ℕ) : flip a b (flip a b i) = i := by
  unfold flip; split_ifs <;> omega

private theorem flip_lt {a b m i : ℕ} (hb : b < m) (hi : i < m) : flip a b i < m := by
  unfold flip; split_ifs <;> omega

private theorem flip_chain {F : SimpleGraph V} {f : ℕ → V} {a b m : ℕ}
    (hab : a ≤ b) (hb : b < m)
    (left : ∀ j, j+1 = a → F.Adj (f j) (f b))
    (right : b+1 < m → F.Adj (f a) (f (b+1)))
    (other : ∀ j, j+1 < m → j+1 ≠ a → j ≠ b → F.Adj (f j) (f (j+1)))
    (i : ℕ) (hi : i+1 < m) : F.Adj (f (flip a b i)) (f (flip a b (i+1))) := by
  unfold flip
  split_ifs with h h' h'
  · let j := a+b-(i+1)
    have he : a+b-i = j+1 := by dsimp [j]; omega
    rw [he]; apply Adj.symm
    exact other j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)
  · have he : b = i := by omega
    subst b; rw [show a+i-i = a by omega]; exact right hi
  · have he : i+1 = a := by omega
    rw [show a+b-(i+1) = b by omega]; exact left i he
  · exact other i hi (by omega) (by omega)

private theorem splice {F : SimpleGraph V} {S : Finset V} {f : ℕ → V} {m k : ℕ}
    (hk : k+1 < m) (enum : ∀ y, y ∈ S ↔ ∃ i < m, f i = y)
    (inj : ∀ i < m, ∀ j < m, f i = f j → i = j)
    (old : ∀ j, j+1 < m → j ≠ k → F.Adj (f j) (f (j+1)))
    (deg : S.card ≤ (nb F S (f k)).card + (nb F S (f (k+1))).card)
    (hm : S.card = m) : From F S (f 0) := by
  classical
  suffices ex : ∃ a b, 0 < a ∧ a ≤ b ∧ b < m ∧ ∀ i, i+1 < m → F.Adj (f (flip a b i)) (f (flip a b (i+1))) by
    obtain ⟨a,b,ha,hab,hb,hh⟩ := ex
    let g (i : Fin m) := f (flip a b i)
    have h0 : 0 < m := by omega
    refine ⟨List.ofFn g, ?_, List.nodup_ofFn.mpr ?_, ?_, List.isChain_iff_getElem.mpr ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using h0)]
      simp [g,flip,ha.ne']
    · intro i j hij
      have eq' := inj _ (flip_lt hb i.isLt) _ (flip_lt hb j.isLt) hij
      exact Fin.ext (by simpa only [flip_flip] using congrArg (flip a b) eq')
    · ext y
      simp only [List.mem_toFinset, List.mem_ofFn, enum]
      constructor
      · rintro ⟨i,hi⟩; exact ⟨_, flip_lt hb i.isLt, hi⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨⟨flip a b i,flip_lt hb hi⟩, by simp [g,flip_flip]⟩
    · intro i hi; simp only [List.length_ofFn] at hi
      simpa only [List.getElem_ofFn,g] using hh i hi
  by_cases hend : F.Adj (f k) (f (m-1))
  · refine ⟨k+1,m-1,by omega,by omega,by omega,flip_chain (by omega) (by omega) ?_ ?_ ?_⟩
    · intro j hj; rwa [show j=k by omega]
    · omega
    · intro j hj ha _; exact old j hj (by omega)
  let I := Finset.range (m-1)
  let X := I.filter (fun j => F.Adj (f k) (f j))
  let Y := I.filter (fun j => F.Adj (f (k+1)) (f (j+1)))
  have hX : nb F S (f k) ⊆ X.image f := by
    intro y hy; obtain ⟨hy,hky⟩ := mem_nb.mp hy
    obtain ⟨i,hi,rfl⟩ := (enum _).mp hy
    have hne : i ≠ m-1 := fun he => hend (he ▸ hky)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hky⟩,rfl⟩
  have hY : nb F S (f (k+1)) ⊆ insert (f 0) (Y.image fun j => f (j+1)) := by
    intro y hy; obtain ⟨hy,hky⟩ := mem_nb.mp hy
    obtain ⟨i,hi,rfl⟩ := (enum _).mp hy
    cases i with
    | zero => simp
    | succ j => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hky⟩,rfl⟩)
  have xle := (Finset.card_le_card hX).trans Finset.card_image_le
  have yle := (Finset.card_le_card hY).trans (Finset.card_insert_le ..)
  have yimg := Finset.card_image_le (s := Y) (f := fun j => f (j+1))
  have sub : X ∪ Y ⊆ I.erase k := by
    intro j hj
    rcases Finset.mem_union.mp hj with h|h <;> obtain ⟨hi,ha⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_erase.mpr ⟨fun e => ha.ne (congrArg f e.symm), hi⟩
    · exact Finset.mem_erase.mpr ⟨fun e => ha.ne (e ▸ rfl),hi⟩
  have hov : ¬Disjoint X Y := by
    intro h
    have hle := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint h, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : k < m-1))] at hle
    simp only [I,Finset.card_range] at hle
    omega
  obtain ⟨i,hiX,hiY⟩ := Finset.not_disjoint_iff.mp hov
  obtain ⟨hi,ex⟩ := Finset.mem_filter.mp hiX
  have ey := (Finset.mem_filter.mp hiY).2
  have hi' := Finset.mem_range.mp hi
  have hik : i ≠ k := fun e => ex.ne (congrArg f e.symm)
  rcases lt_or_gt_of_ne hik with h|h
  · refine ⟨i+1,k,by omega,by omega,by omega,flip_chain (by omega) (by omega) ?_ ?_ ?_⟩
    · intro j hj; rw [show j=i by omega]; exact ex.symm
    · exact fun _ => ey.symm
    · intro j hj _ hjk; exact old j hj hjk
  · refine ⟨k+1,i,by omega,by omega,by omega,flip_chain (by omega) (by omega) ?_ ?_ ?_⟩
    · intro j hj; rw [show j=k by omega]; exact ex
    · exact fun _ => ey
    · intro j hj hjk _; exact old j hj (by omega)

private theorem unadd {F : SimpleGraph V} {x y r : V} {S : Finset V}
    (legal : S.card ≤ (nb F S x).card + (nb F S y).card) (path : From (F ⊔ edge x y) S r) : From F S r := by
  classical
  obtain ⟨l,head,nd,sup,chain⟩ := path
  by_cases allold : l.IsChain F.Adj
  · exact ⟨l,head,nd,sup,allold⟩
  rw [List.isChain_iff_getElem] at allold chain
  push Not at allold
  obtain ⟨k,hk,hbad⟩ := allold
  let f := fun i => l.getD i r
  have hf {i} (hi : i < l.length) : f i = l[i] := List.getD_eq_getElem _ _ hi
  have ein {i} (hi : i+1 < l.length) (h : ¬F.Adj (f i) (f (i+1))) :
      (f i = x ∧ f (i+1) = y) ∨ (f i = y ∧ f (i+1) = x) := by
    have he := chain i hi
    rw [sup_adj, ← hf (by omega), ← hf hi] at he
    exact (edge_adj .. |>.mp (he.resolve_left h)).1
  have ek := ein hk (by simpa only [hf hk, hf (by omega : k < l.length)] using hbad)
  have inj {i j} (hi : i < l.length) (hj : j < l.length) (h : f i = f j) : i = j :=
    nd.getElem_inj_iff.mp (by simpa only [hf hi,hf hj] using h)
  have hroot : f 0 = r := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at head
    exact (hf (by omega)).trans (Option.some.inj head)
  rw [← hroot]; apply splice hk
  · intro w; rw [← sup,List.mem_toFinset,List.mem_iff_getElem]
    constructor <;> rintro ⟨i,hi,h⟩ <;> exact ⟨i,hi,by simpa only [hf hi] using h⟩
  · exact fun i hi j hj => inj hi hj
  · intro j hj hjk
    by_contra h
    have ej := ein hj h
    have hcases : (f j = f k ∧ f (j+1) = f (k+1)) ∨ (f j = f (k+1) ∧ f (j+1) = f k) := by rcases ej with h|h <;> rcases ek with hh|hh <;> grind
    rcases hcases with h|h
    · exact hjk (inj (by omega) (by omega) h.1)
    · have := inj (by omega) hk h.1; have := inj hj (by omega) h.2; omega
  · rcases ek with ⟨h,h'⟩|⟨h,h'⟩ <;> simpa [h,h',Nat.add_comm] using legal
  · rw [← sup,List.toFinset_card_of_nodup nd]

private theorem nb_mono {F H : SimpleGraph V} (h : F ≤ H) (S : Finset V) (x : V) : (nb F S x).card ≤ (nb H S x).card :=
  Finset.card_le_card fun _ hy => mem_nb.mpr ⟨(mem_nb.mp hy).1,h (mem_nb.mp hy).2⟩

private noncomputable def missing (F H : SimpleGraph V) : Finset (V × V) := by
  classical exact Finset.univ.filter (fun p => H.Adj p.1 p.2 ∧ ¬ F.Adj p.1 p.2)

private theorem closure {S : Finset V} {r : V} (F H : SimpleGraph V) (leFH : F ≤ H)
    (legal : ∀ x y, H.Adj x y → ¬ F.Adj x y → S.card ≤ (nb F S x).card + (nb F S y).card)
    (path : From H S r) : From F S r := by
  classical
  by_cases done : H ≤ F
  · exact (le_antisymm leFH done) ▸ path
  change ¬∀ ⦃x y⦄, H.Adj x y → F.Adj x y at done
  push Not at done
  obtain ⟨x,y,hxy,hn⟩ := done
  let F' := F ⊔ edge x y
  have hF : F ≤ F' := le_sup_left
  have add : F'.Adj x y := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hxy.ne⟩)
  have hlt : (missing F' H).card < (missing F H).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_of_subset (s₂ := (missing F H)) (s₁ := (missing F' H)) ?_ |>.mpr
    · exact ⟨(x,y),by simp [missing,hxy,hn],by simp [missing,add]⟩
    · intro ⟨i,j⟩ hij; simp only [missing, Finset.mem_filter,Finset.mem_univ,true_and] at *
      exact ⟨hij.1,fun h => hij.2 (hF h)⟩
  have hH : F' ≤ H := by
    apply sup_le leFH
    intro i j h; rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hxy
    · exact hxy.symm
  apply unadd (legal x y hxy hn)
  apply closure F' H hH _ path
  intro i j hij hn'
  exact (legal i j hij (fun h => hn' (hF h))).trans (Nat.add_le_add (nb_mono hF _ _) (nb_mono hF _ _))
termination_by (missing F H).card

private def fill (F : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj x y := F.Adj x y ∨ (x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A) ∧ x ≠ y
  symm := by constructor; rintro x y (h|⟨h,n⟩); exact Or.inl h.symm; exact Or.inr ⟨by tauto,n.symm⟩
  loopless := ⟨by simp⟩

private theorem le_fill (F : SimpleGraph V) (A B : Finset V) : F ≤ fill F A B := fun _ _ => Or.inl

private theorem clique_closure {S Q : Finset V} {s r} (F : SimpleGraph V) (hm : S.card ≤ 2*s)
    (hQ : ∀ x ∈ Q, s ≤ (nb F S x).card) : From (fill F Q Q) S r → From F S r := by
  apply closure _ _ (le_fill ..)
  intro x y h hn
  obtain ⟨hq,hne⟩ := h.resolve_left hn
  have hq' : x ∈ Q ∧ y ∈ Q := hq.elim id id
  have := hQ _ hq'.1; have := hQ _ hq'.2; omega

private theorem clique_chain {F : SimpleGraph V} {Q : Finset V} {l : List V}
    (h : l.Nodup) (hQ : l.toFinset ⊆ Q) : l.IsChain (fill F Q Q).Adj := by
  apply List.Pairwise.isChain
  exact List.Pairwise.imp_of_mem (fun ha hb hn => Or.inr ⟨Or.inl ⟨hQ (List.mem_toFinset.mpr ha),hQ (List.mem_toFinset.mpr hb)⟩,hn⟩) h

private theorem cliqueFrom (F : SimpleGraph V) {Q : Finset V} {q} (hq : q ∈ Q) : From (fill F Q Q) Q q := by
  let l := q :: (Q.erase q).toList
  have nd : l.Nodup := by simp [l,Finset.nodup_toList]
  have sup : l.toFinset = Q := by simp [l,hq]
  exact ⟨l,rfl,nd,sup,clique_chain nd sup.subset⟩

private theorem From.cons {F : SimpleGraph V} {S : Finset V} {x y : V} (p : From F S y)
    (hx : x ∉ S) (hxy : F.Adj x y) : From F (insert x S) x := by
  obtain ⟨l,h,nd,sup,chain⟩ := p
  refine ⟨x :: l,rfl,List.nodup_cons.mpr ⟨?_,nd⟩,by simp [sup],List.isChain_cons.mpr ⟨?_,chain⟩⟩
  · exact fun hm => hx (sup ▸ List.mem_toFinset.mpr hm)
  · simpa [h] using hxy

private theorem cliqueToEnd {F : SimpleGraph V} {Q : Finset V} {p q z : V} (hp : p ∈ Q) (hq : q ∈ Q)
    (hpq : p ≠ q) (hz : z ∉ Q) (hqz : F.Adj q z) : From (fill F Q Q) (insert z Q) p := by
  let l := (p :: ((Q.erase p).erase q).toList) ++ [q]
  have nd : l.Nodup := by simp [l,List.nodup_append,hpq,Finset.nodup_toList]; tauto
  have sup : l.toFinset = Q := by ext w; simp [l]; grind
  have ch := clique_chain (F := F) nd sup.subset
  refine ⟨l ++ [z],by simp [l],List.nodup_append.mpr ⟨nd,by simp,?_⟩,by simp [sup], ch.append (by simp) ?_⟩
  · intro a ha b hb; simp only [List.mem_singleton] at hb; subst b
    exact fun e => hz (e ▸ sup ▸ List.mem_toFinset.mpr ha)
  · have hl : l.getLast? = some q := List.getLast?_concat
    simpa [hl] using (show (fill F Q Q).Adj q z from Or.inl hqz)

private theorem bank_nb {c U} (B : Bank G c U) {x} (hx : x ∈ U) : nb G (insert c U) x = G.neighborFinset x := by
  ext y
  rw [mem_nb,G.mem_neighborFinset]; exact and_iff_right_of_imp fun h => Finset.mem_insert.mpr (B.closed hx h).symm

private theorem small_bank {c U s} (B : Bank G c U) (hc : G.Connected) (hm : (insert c U).card ≤ 2*s)
    (pair : ∀ x y : V, x ≠ y → s ≤ G.degree x ∨ s ≤ G.degree y)
    (hlo : ∀ z, G.degree z < s → 2 ≤ G.degree z) : From G (insert c U) c := by
  obtain ⟨u,hu,hcu⟩ := B.neighbor hc
  by_cases allhi : ∀ x ∈ U, s ≤ G.degree x
  · apply clique_closure G hm (Q := U)
    · intro x hx; simpa [bank_nb B hx] using allhi x hx
    · exact (cliqueFrom G hu).cons B.root (Or.inl hcu)
  push Not at allhi
  obtain ⟨z,hz,low⟩ := allhi
  let Q := U.erase z
  have ins : insert z Q = U := Finset.insert_erase hz
  apply clique_closure G hm (Q := Q)
  · intro x hx; obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
    simpa [bank_nb B hx] using (pair x z hn).resolve_right (by omega)
  have two : 1 < (G.neighborFinset z).card := by
    rw [G.card_neighborFinset_eq_degree]
    have := hlo z low
    omega
  have zQ : z ∉ Q := Finset.notMem_erase z U
  by_cases hcz : G.Adj c z
  · obtain ⟨q,hq,hn⟩ := Finset.exists_mem_ne two c
    have hzq := (G.mem_neighborFinset ..).mp hq
    have hqQ : q ∈ Q := Finset.mem_erase.mpr ⟨hzq.ne.symm,(B.closed hz hzq).resolve_right hn⟩
    apply From.cons _ B.root (Or.inl hcz)
    rw [← ins]; exact (cliqueFrom G hqQ).cons zQ (Or.inl hzq)
  · have huQ : u ∈ Q := Finset.mem_erase.mpr ⟨fun e => hcz (e ▸ hcu),hu⟩
    obtain ⟨q,hq,hn⟩ := Finset.exists_mem_ne two u
    have hzq := (G.mem_neighborFinset ..).mp hq
    have hqQ : q ∈ Q := Finset.mem_erase.mpr ⟨hzq.ne.symm,(B.closed hz hzq).resolve_right (fun e => hcz (e ▸ hzq.symm))⟩
    apply From.cons _ B.root (Or.inl hcu)
    rw [← ins]; exact cliqueToEnd huQ hqQ hn.symm zQ hzq.symm

private theorem degree_pair (x y : V) (hne : x ≠ y) :
    G.secondSmallestDegree ≤ G.degree x ∨ G.secondSmallestDegree ≤ G.degree y := by
  by_contra! h
  obtain ⟨hx, hy⟩ := h
  let seq := G.degreeSequence
  have hlen : 2 ≤ seq.length := by
    have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hne⟩
    simpa [seq, SimpleGraph.degreeSequence] using hcard
  have hsorted : seq.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hget : seq[1]'(by omega) = G.secondSmallestDegree := by
    have hlen' : 1 < G.degreeSequence.length := by change 2 ≤ G.degreeSequence.length at hlen; omega
    rw [SimpleGraph.secondSmallestDegree, List.getD_eq_getElem _ _ hlen']
  have htail : seq.tail.filter (· < G.secondSmallestDegree) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    have hj' : j + 1 < seq.length := by
      have := List.length_tail (l := seq)
      omega
    have h1 : seq[1]'(by omega) ≤ seq[j + 1]'hj' := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsorted) 1 (j + 1) (by omega) hj' (by omega)
    have hget' : seq.tail[j] = seq[j + 1]'hj' := List.getElem_tail hj
    simp only [decide_eq_true_eq]
    omega
  have hcount_le : (seq.filter (· < G.secondSmallestDegree)).length ≤ 1 := by
    cases hseq : seq with
    | nil => simp [hseq] at hlen
    | cons a t =>
      simp only [hseq, List.tail_cons] at htail
      simp only [List.filter_cons, htail]
      split_ifs <;> simp
  have hperm : (seq : Multiset ℕ) = Multiset.map (fun v => G.degree v) Finset.univ.val :=
    Multiset.sort_eq _ _
  have h1 : ((seq.filter (· < G.secondSmallestDegree) : List ℕ) : Multiset ℕ) =
      (Multiset.map (fun v => G.degree v) Finset.univ.val).filter (· < G.secondSmallestDegree) := by
    rw [← Multiset.filter_coe, hperm]
  have h2 : (seq.filter (· < G.secondSmallestDegree)).length =
      (Finset.univ.filter (fun v => G.degree v < G.secondSmallestDegree)).card := by
    have := congrArg Multiset.card h1
    simpa [Multiset.filter_map, Finset.card_def] using this
  have hsub : ({x, y} : Finset V) ⊆ Finset.univ.filter (fun v => G.degree v < G.secondSmallestDegree) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [hx, hy]
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h3
  omega

private theorem pos_degree [Nontrivial V] (hc : G.Connected) (x : V) : 1 ≤ G.degree x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hc x y
  cases p with
  | nil => exact absurd rfl hy
  | @cons _ z _ hxz _ =>
    have : z ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hxz
    exact Finset.card_pos.mpr ⟨z, this⟩

private theorem list_hamiltonian [Nonempty V] {l : List V} (nd : l.Nodup)
    (sup : l.toFinset = Finset.univ) (ch : l.IsChain G.Adj) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hne : l ≠ [] := by
    rintro rfl
    obtain ⟨v⟩ := ‹Nonempty V›
    have : v ∈ (∅ : Finset V) := by simpa [← sup] using Finset.mem_univ v
    exact Finset.notMem_empty v this
  let p := Walk.ofSupport l hne ch
  have hsup : p.support = l := Walk.support_ofSupport hne ch
  have hp : p.IsPath := Walk.IsPath.mk' (by rw [hsup]; exact nd)
  exact ⟨_, _, p, hp.isHamiltonian_of_mem fun w => by
    rw [hsup, ← List.mem_toFinset, sup]
    exact Finset.mem_univ w⟩

private theorem glue_banks [Nonempty V] {c : V} {U D : Finset V}
    (hcU : c ∉ U) (hcD : c ∉ D) (hDU : ∀ x, x ∈ D ↔ x ≠ c ∧ x ∉ U)
    (h1 : From G (insert c U) c) (h2 : From G (insert c D) c) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨l1, head1, nd1, sup1, ch1⟩ := h1
  obtain ⟨l2, head2, nd2, sup2, ch2⟩ := h2
  cases l1 with
  | nil => simp at head1
  | cons a xs =>
    simp only [List.head?_cons, Option.some.injEq] at head1
    subst a
    cases l2 with
    | nil => simp at head2
    | cons b ys =>
      simp only [List.head?_cons, Option.some.injEq] at head2
      subst b
      obtain ⟨hc_xs, nd_xs⟩ := List.nodup_cons.mp nd1
      have hxs_sub : xs.toFinset = U := by
        ext x
        constructor
        · intro hx
          have hx' : x ∈ insert c U := sup1 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem c (List.mem_toFinset.mp hx))
          rcases Finset.mem_insert.mp hx' with rfl | h
          · exact absurd (List.mem_toFinset.mp hx) hc_xs
          · exact h
        · intro hx
          have hx' : x ∈ (c :: xs).toFinset := sup1.symm ▸ Finset.mem_insert_of_mem hx
          rcases List.mem_cons.mp (List.mem_toFinset.mp hx') with rfl | h
          · exact absurd hx hcU
          · exact List.mem_toFinset.mpr h
      let l := xs.reverse ++ (c :: ys)
      have nd : l.Nodup := by
        apply List.nodup_append.mpr
        refine ⟨List.nodup_reverse.mpr nd_xs, nd2, ?_⟩
        intro x hx y hy hxy
        subst hxy
        have hxU : x ∈ U := hxs_sub ▸ List.mem_toFinset.mpr (List.mem_reverse.mp hx)
        have hxD : x ∈ insert c D := sup2 ▸ List.mem_toFinset.mpr hy
        rcases Finset.mem_insert.mp hxD with rfl | hxD'
        · exact hcU hxU
        · exact ((hDU x).mp hxD').2 hxU
      have sup : l.toFinset = Finset.univ := by
        ext x
        simp only [l, List.toFinset_append, List.toFinset_reverse, Finset.mem_union, Finset.mem_univ, iff_true,
          hxs_sub, sup2, Finset.mem_insert, hDU]
        tauto
      have ch : l.IsChain G.Adj := by
        have hch_xs : xs.IsChain G.Adj := (List.isChain_cons.mp ch1).2
        have hrev : xs.reverse.IsChain G.Adj :=
          List.isChain_reverse.mpr (hch_xs.imp fun _ _ h => h.symm)
        apply hrev.append ch2
        intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst y
        rw [List.getLast?_reverse] at hx
        have h1' := (List.isChain_cons.mp ch1).1 x hx
        exact h1'.symm
      exact list_hamiltonian nd sup ch

private theorem no_low_pendant [Nontrivial V] (hc : G.Connected) (hd : G.diam = 4)
    (he : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hcut : ∃ c : V, ¬ (G.induce (({c} : Set V)ᶜ)).Connected)
    (hlo : ∀ z, G.degree z < G.secondSmallestDegree → 2 ≤ G.degree z) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  let s := G.secondSmallestDegree
  obtain ⟨c, hn⟩ := hcut
  obtain ⟨U, D, BU, BD, hDU⟩ := banks hn
  have hUc : Uᶜ = insert c D := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_insert, hDU]
    by_cases hxc : x = c
    · subst hxc; simp [BU.root]
    · simp [hxc]
  have hDc : Dᶜ = insert c U := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_insert, hDU]
    by_cases hxc : x = c
    · subst hxc; simp [BD.root]
    · simp [hxc]
  have hhigh : ∀ {W}, Bank G c W → ∃ x ∈ W, s ≤ G.degree x := by
    intro W BW
    by_contra! hall
    obtain ⟨z, hz⟩ := BW.ne
    have hsing : W = {z} := by
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hne
        rcases degree_pair (G := G) y z hne with hy' | hz'
        · exact absurd hy' (not_le_of_gt (hall y hy))
        · exact absurd hz' (not_le_of_gt (hall z hz))
      · rintro rfl; exact hz
    have hdeg1 : G.degree z ≤ 1 := by
      have := BW.size hz
      simpa [hsing] using this
    have := hlo z (hall z hz)
    omega
  obtain ⟨u, hu, hcu⟩ := BU.neighbor hc
  obtain ⟨d, hd', hcd⟩ := BD.neighbor hc
  have hd_notU : d ∉ U := ((hDU d).mp hd').2
  have hu_notD : u ∉ D := fun huD => ((hDU u).mp huD).2 hu
  have hboundD : (insert c D).card ≤ 2 * s := hUc ▸ BU.bound hc hd he (hhigh BU) hd_notU hcd
  have hboundU : (insert c U).card ≤ 2 * s := hDc ▸ BD.bound hc hd he (hhigh BD) hu_notD hcu
  have h1 : From G (insert c U) c := small_bank BU hc hboundU (degree_pair (G := G)) hlo
  have h2 : From G (insert c D) c := small_bank BD hc hboundD (degree_pair (G := G)) hlo
  exact glue_banks BU.root BD.root hDU h1 h2

private theorem walk_getVert_dist (hc : G.Connected) {a b : V} (p : G.Walk a b) (k : ℕ) (hk : k ≤ p.length) :
    G.dist a (p.getVert k) ≤ k ∧ G.dist (p.getVert k) b ≤ p.length - k := by
  induction p generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | @cons u v w huv q ih =>
    cases k with
    | zero =>
      simp only [Walk.getVert_zero, dist_self, Nat.zero_le, Nat.sub_zero, true_and]
      exact dist_le (Walk.cons huv q)
    | succ k' =>
      simp only [Walk.length_cons] at hk ⊢
      have hk' : k' ≤ q.length := by omega
      obtain ⟨h1, h2⟩ := ih k' hk'
      rw [Walk.getVert_cons_succ]
      constructor
      · have htri := hc.dist_triangle (u := u) (v := v) (w := q.getVert k')
        have hstep : G.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
        omega
      · simpa only [Nat.add_sub_add_right] using h2

private theorem maximal_chain (F : SimpleGraph V) (A : Finset V) (hA : A.Nonempty) :
    ∃ l : List V, ∃ hne : l ≠ [], l.Nodup ∧ l.toFinset ⊆ A ∧ l.IsChain F.Adj ∧
      ∀ y ∈ A, F.Adj (l.getLast hne) y → y ∈ l.toFinset := by
  classical
  have aux : ∀ n (l : List V) (hne : l ≠ []),
      l.Nodup → l.toFinset ⊆ A → l.IsChain F.Adj → (A \ l.toFinset).card ≤ n →
      ∃ l' : List V, ∃ hne' : l' ≠ [], l'.Nodup ∧ l'.toFinset ⊆ A ∧ l'.IsChain F.Adj ∧
        ∀ y ∈ A, F.Adj (l'.getLast hne') y → y ∈ l'.toFinset := by
    intro n
    induction n with
    | zero =>
      intro l hne nd sub ch hcard
      refine ⟨l, hne, nd, sub, ch, ?_⟩
      intro y hy _
      have hempty : A \ l.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      by_contra hy'
      have : y ∈ A \ l.toFinset := Finset.mem_sdiff.mpr ⟨hy, hy'⟩
      rw [hempty] at this
      exact Finset.notMem_empty y this
    | succ n ih =>
      intro l hne nd sub ch hcard
      by_cases hex : ∃ y ∈ A \ l.toFinset, F.Adj (l.getLast hne) y
      · obtain ⟨y, hy, hadj⟩ := hex
        obtain ⟨hyA, hyl⟩ := Finset.mem_sdiff.mp hy
        let l' := l ++ [y]
        have hne' : l' ≠ [] := by simp [l']
        have nd' : l'.Nodup := by
          apply List.nodup_append.mpr
          refine ⟨nd, List.nodup_singleton y, ?_⟩
          rintro a ha b hb rfl
          simp only [List.mem_singleton] at hb
          subst a
          exact hyl (List.mem_toFinset.mpr ha)
        have sub' : l'.toFinset ⊆ A := by
          intro x hx
          simp only [l', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          rcases hx with hx | rfl
          · exact sub hx
          · exact hyA
        have ch' : l'.IsChain F.Adj := by
          apply ch.append (List.isChain_singleton y)
          intro a ha b hb
          rw [List.getLast?_eq_some_getLast hne] at ha
          simp only [Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst a; subst b
          exact hadj
        have hlt : (A \ l'.toFinset).card < (A \ l.toFinset).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨y, hy, ?_⟩
            simp [l']
          · intro x hx
            obtain ⟨hxA, hxl'⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨hxA, fun hxl => hxl' (by simp [l', hxl])⟩
        exact ih l' hne' nd' sub' ch' (by omega)
      · push Not at hex
        refine ⟨l, hne, nd, sub, ch, ?_⟩
        intro y hy hadj
        by_contra hyl
        exact hex y (Finset.mem_sdiff.mpr ⟨hy, hyl⟩) hadj
  obtain ⟨a0, ha0⟩ := hA
  exact aux (A \ ({a0} : Finset V)).card [a0] (List.cons_ne_nil _ _) (List.nodup_singleton a0)
    (by simpa using ha0) (List.isChain_singleton a0) (by simp)

private def weave (h0 : V) : List V → List V → List V
  | [], _ => [h0]
  | b :: bs, h :: hs => h0 :: b :: weave h bs hs
  | _ :: _, [] => [h0]

private theorem weave_head (h0 : V) (bs hs : List V) : (weave h0 bs hs).head? = some h0 := by
  cases bs <;> cases hs <;> rfl

private theorem weave_props (F : SimpleGraph V) (A H : Finset V)
    (hbip : ∀ a ∈ A, ∀ h ∈ H, F.Adj a h) :
    ∀ (bs : List V) (h0 : V) (hs : List V),
      bs.length = hs.length →
      bs.Nodup → (h0 :: hs).Nodup →
      Disjoint bs.toFinset (h0 :: hs).toFinset →
      bs.toFinset ⊆ A → (h0 :: hs).toFinset ⊆ H →
      (weave h0 bs hs).Nodup ∧
      (weave h0 bs hs).toFinset = bs.toFinset ∪ (h0 :: hs).toFinset ∧
      (weave h0 bs hs).IsChain F.Adj ∧
      ∃ hl ∈ (h0 :: hs), (weave h0 bs hs).getLast? = some hl := by
  intro bs
  induction bs with
  | nil =>
    intro h0 hs hlen _ _ _ _ hH
    cases hs with
    | nil =>
      refine ⟨List.nodup_singleton h0, by simp [weave], List.isChain_singleton h0, h0, by simp, rfl⟩
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    intro h0 hs hlen ndB ndH disj subA subH
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hb_bs, nd_bs⟩ := List.nodup_cons.mp ndB
      obtain ⟨hh0_hs, nd_hs⟩ := List.nodup_cons.mp ndH
      have hdisj' : Disjoint bs.toFinset (h :: hs).toFinset := by
        apply Finset.disjoint_left.mpr
        intro x hx1 hx2
        have hx1' : x ∈ (b :: bs).toFinset := List.mem_toFinset.mpr (List.mem_cons_of_mem b (List.mem_toFinset.mp hx1))
        have hx2' : x ∈ (h0 :: h :: hs).toFinset := List.mem_toFinset.mpr (List.mem_cons_of_mem h0 (List.mem_toFinset.mp hx2))
        exact Finset.disjoint_left.mp disj hx1' hx2'
      have subA' : bs.toFinset ⊆ A := fun x hx =>
        subA (List.mem_toFinset.mpr (List.mem_cons_of_mem b (List.mem_toFinset.mp hx)))
      have subH' : (h :: hs).toFinset ⊆ H := fun x hx =>
        subH (List.mem_toFinset.mpr (List.mem_cons_of_mem h0 (List.mem_toFinset.mp hx)))
      obtain ⟨ndW, supW, chW, hl, hhl, hlastW⟩ := ih h hs hlen nd_bs nd_hs hdisj' subA' subH'
      have hbA : b ∈ A := subA (by simp)
      have hh0H : h0 ∈ H := subH (by simp)
      have hhH : h ∈ H := subH (by simp)
      have hb_not_W : b ∉ weave h bs hs := by
        intro hbW
        have hbW' : b ∈ bs.toFinset ∪ (h :: hs).toFinset := supW ▸ List.mem_toFinset.mpr hbW
        rcases Finset.mem_union.mp hbW' with hb1 | hb2
        · exact hb_bs (List.mem_toFinset.mp hb1)
        · have hb2' : b ∈ (h0 :: h :: hs).toFinset :=
            List.mem_toFinset.mpr (List.mem_cons_of_mem h0 (List.mem_toFinset.mp hb2))
          exact Finset.disjoint_left.mp disj (List.mem_toFinset.mpr (List.mem_cons_self ..)) hb2'
      have hh0_not_W : h0 ∉ b :: weave h bs hs := by
        intro hh0W
        rcases List.mem_cons.mp hh0W with rfl | hh0W'
        · exact Finset.disjoint_left.mp disj
            (List.mem_toFinset.mpr (List.mem_cons_self ..))
            (List.mem_toFinset.mpr (List.mem_cons_self ..))
        · have hh0W'' : h0 ∈ bs.toFinset ∪ (h :: hs).toFinset := supW ▸ List.mem_toFinset.mpr hh0W'
          rcases Finset.mem_union.mp hh0W'' with h1 | h2
          · have h1' : h0 ∈ (b :: bs).toFinset :=
              List.mem_toFinset.mpr (List.mem_cons_of_mem b (List.mem_toFinset.mp h1))
            exact Finset.disjoint_left.mp disj h1' (List.mem_toFinset.mpr (List.mem_cons_self ..))
          · exact hh0_hs (List.mem_toFinset.mp h2)
      refine ⟨?_, ?_, ?_, hl, List.mem_cons_of_mem h0 hhl, ?_⟩
      · exact List.nodup_cons.mpr ⟨hh0_not_W, List.nodup_cons.mpr ⟨hb_not_W, ndW⟩⟩
      · ext x
        simp only [weave, List.toFinset_cons, supW, Finset.mem_insert, Finset.mem_union]
        tauto
      · apply List.isChain_cons.mpr
        refine ⟨by simp [(hbip b hbA h0 hh0H).symm], List.isChain_cons.mpr ⟨?_, chW⟩⟩
        rw [weave_head]
        simpa using hbip b hbA h hhH
      · simp only [weave]
        have hneW : weave h bs hs ≠ [] := by
          intro heq
          have := weave_head h bs hs
          simp [heq] at this
        have hneBW : b :: weave h bs hs ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_cons_of_ne_nil hneBW, List.getLast?_cons_of_ne_nil hneW]
        exact hlastW

private theorem low_pendant [Nontrivial V] (hc : G.Connected) (hd : G.diam = 4)
    (he : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    {z : V} (hz_low : G.degree z < G.secondSmallestDegree) (hz_deg1 : G.degree z = 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let s := G.secondSmallestDegree
  have hs2 : 2 ≤ s := by omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (show (G.neighborFinset z).card = 1 by simpa using hz_deg1)
  have hzc : G.Adj z c := (G.mem_neighborFinset z c).mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hcz : G.Adj c z := hzc.symm
  have hne_zc : z ≠ c := hzc.ne
  have hz_adj : ∀ y, G.Adj z y ↔ y = c := fun y => by
    rw [← G.mem_neighborFinset, hc_eq, Finset.mem_singleton]
  have Bz : Bank G c {z} := {
    ne := Finset.singleton_nonempty z
    root := by simp [hne_zc.symm]
    closed := fun x y hx hxy => Or.inr ((hz_adj y).mp (Finset.mem_singleton.mp hx ▸ hxy))
  }
  have hcardV : Fintype.card V ≤ 2 * s + 2 := by
    have hcov := Bz.cover hc (Finset.mem_singleton_self z) hcz
    have huniv : insert z ({z} : Finset V)ᶜ = Finset.univ := by
      ext x; simp [em]
    rw [huniv] at hcov
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (ev G c) (ev G z)
    rw [Finset.card_univ] at h1
    rw [ev_card, ev_card] at h2
    have := he c
    have := he z
    omega
  have hhigh : ∀ x, x ≠ z → s ≤ G.degree x := fun x hx =>
    (degree_pair (G := G) x z hx).resolve_right (by omega)
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  rw [hd] at hab
  have hab_z : a = z ∨ b = z := by
    by_contra! hne
    obtain ⟨haz, hbz⟩ := hne
    have hda : s ≤ G.degree a := hhigh a haz
    have hdb : s ≤ G.degree b := hhigh b hbz
    let Ba := insert a (G.neighborFinset a)
    let Bb := insert b (G.neighborFinset b)
    have hBa : Ba.card = G.degree a + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a), G.card_neighborFinset_eq_degree]
    have hBb : Bb.card = G.degree b + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self b), G.card_neighborFinset_eq_degree]
    have hdist_ball : ∀ x y, y ∈ insert x (G.neighborFinset x) → G.dist x y ≤ 1 := by
      intro x y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp
      · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset ..).mp hy')).le
    have hdisj : Disjoint Ba Bb := by
      apply Finset.disjoint_left.mpr
      intro w hwa hwb
      have h1 := hdist_ball a w hwa
      have h2 := hdist_ball b w hwb
      rw [SimpleGraph.dist_comm] at h2
      have htri := hc.dist_triangle (u := a) (v := w) (w := b)
      omega
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
    rw [hab] at hp
    let m := p.getVert 2
    obtain ⟨hm1, hm2⟩ := walk_getVert_dist hc p 2 (by omega)
    have hm1' : G.dist a m ≤ 2 := hm1
    have hm2' : G.dist m b ≤ 2 := by simpa [m, hp] using hm2
    have hma : m ∉ Ba := fun hm => by
      have := hdist_ball a m hm
      have htri := hc.dist_triangle (u := a) (v := m) (w := b)
      omega
    have hmb : m ∉ Bb := fun hm => by
      have := hdist_ball b m hm
      rw [SimpleGraph.dist_comm] at this
      have htri := hc.dist_triangle (u := a) (v := m) (w := b)
      omega
    have hbig := Finset.card_le_card (Finset.subset_univ (insert m (Ba ∪ Bb)))
    rw [Finset.card_insert_of_notMem (by simp [hma, hmb]), Finset.card_union_of_disjoint hdisj,
      Finset.card_univ] at hbig
    omega
  have hexv : ∃ v : V, G.dist z v = 4 := by
    rcases hab_z with rfl | rfl
    · exact ⟨b, hab⟩
    · exact ⟨a, SimpleGraph.dist_comm.trans hab⟩
  obtain ⟨v, hzv⟩ := hexv
  have hvz : v ≠ z := by rintro rfl; simp at hzv
  have hcv : G.dist c v = 3 := by
    have hcross := Bz.cross hc (Finset.mem_singleton_self z) (by simpa using hvz)
    rw [dist_eq_one_iff_adj.mpr hzc] at hcross
    omega
  let J : Finset V := (Finset.univ.erase z).erase c
  let A : Finset V := (G.neighborFinset c).erase z
  let K : Finset V := insert v (G.neighborFinset v)
  have hc_notJ : c ∉ J := Finset.notMem_erase c _
  have hz_notJ : z ∉ J := fun h => Finset.notMem_erase z Finset.univ (Finset.mem_of_mem_erase h)
  have hJ_card_eq : J.card + 2 = Fintype.card V := by
    have h1 : c ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨hne_zc.symm, Finset.mem_univ c⟩
    have h2 : J.card + 1 = (Finset.univ.erase z).card := Finset.card_erase_add_one h1
    have h3 := Finset.card_erase_add_one (Finset.mem_univ z)
    rw [Finset.card_univ] at h3
    omega
  have hAJ : A ⊆ J := by
    intro x hx
    obtain ⟨hxz, hxc⟩ := Finset.mem_erase.mp hx
    have hadj := (G.mem_neighborFinset ..).mp hxc
    exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩⟩
  have hK_dist : ∀ x ∈ K, G.dist v x ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset ..).mp hx')).le
  have hKJ : K ⊆ J := by
    intro x hx
    have hdx := hK_dist x hx
    have hxc : x ≠ c := by
      rintro rfl
      rw [SimpleGraph.dist_comm] at hdx
      omega
    have hxz : x ≠ z := by
      rintro rfl
      rw [SimpleGraph.dist_comm] at hdx
      omega
    exact Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩⟩
  have hdisj_AK : Disjoint A K := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxK
    have h1 : G.dist c x = 1 := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hxA))
    have h2 : G.dist x v ≤ 1 := SimpleGraph.dist_comm.le.trans (hK_dist x hxK)
    have htri := hc.dist_triangle (u := c) (v := x) (w := v)
    omega
  have hA_ge : s - 1 ≤ A.card := by
    have hzNc : z ∈ G.neighborFinset c := (G.mem_neighborFinset ..).mpr hcz
    have h1 : A.card + 1 = (G.neighborFinset c).card := Finset.card_erase_add_one hzNc
    rw [G.card_neighborFinset_eq_degree] at h1
    have h2 := hhigh c hne_zc.symm
    omega
  have hK_ge : s + 1 ≤ K.card := by
    have h1 : K.card = G.degree v + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), G.card_neighborFinset_eq_degree]
    have h2 := hhigh v hvz
    omega
  have hAK_sub : A ∪ K ⊆ J := Finset.union_subset hAJ hKJ
  have hAK_card : (A ∪ K).card = A.card + K.card := Finset.card_union_of_disjoint hdisj_AK
  have hAK_le : (A ∪ K).card ≤ J.card := Finset.card_le_card hAK_sub
  have hJ_card : J.card = 2 * s := by omega
  have hA_card : A.card = s - 1 := by omega
  have hK_card : K.card = s + 1 := by omega
  have hAK_eq : A ∪ K = J := Finset.eq_of_subset_of_card_le hAK_sub (by omega)
  have hdegK : ∀ x ∈ K, s ≤ (nb G J x).card := by
    intro x hx
    have hnb : nb G J x = G.neighborFinset x := by
      ext y
      rw [mem_nb, G.mem_neighborFinset]
      refine and_iff_right_of_imp fun hxy => ?_
      have hyz : y ≠ z := by
        rintro rfl
        have : x = c := (hz_adj x).mp hxy.symm
        exact hc_notJ (this ▸ hKJ hx)
      have hyc : y ≠ c := by
        rintro rfl
        have hxA : x ∈ A := Finset.mem_erase.mpr ⟨fun e => hz_notJ (e ▸ hKJ hx), (G.mem_neighborFinset ..).mpr hxy.symm⟩
        exact Finset.disjoint_left.mp hdisj_AK hxA hx
      exact Finset.mem_erase.mpr ⟨hyc, Finset.mem_erase.mpr ⟨hyz, Finset.mem_univ y⟩⟩
    rw [hnb, G.card_neighborFinset_eq_degree]
    exact hhigh x fun e => hz_notJ (e ▸ hKJ hx)
  have hdegA : ∀ a ∈ A, s - 1 ≤ (nb G J a).card := by
    intro a ha
    have hsub : G.neighborFinset a ⊆ insert c (nb G J a) := by
      intro y hy
      have hay := (G.mem_neighborFinset ..).mp hy
      by_cases hyc : y = c
      · exact Finset.mem_insert.mpr (Or.inl hyc)
      · apply Finset.mem_insert_of_mem
        have hyz : y ≠ z := by
          rintro rfl
          have : a = c := (hz_adj a).mp hay.symm
          exact hc_notJ (this ▸ hAJ ha)
        exact mem_nb.mpr ⟨Finset.mem_erase.mpr ⟨hyc, Finset.mem_erase.mpr ⟨hyz, Finset.mem_univ y⟩⟩, hay⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le c (nb G J a)
    rw [G.card_neighborFinset_eq_degree] at h1
    have h3 := hhigh a fun e => hz_notJ (e ▸ hAJ ha)
    omega
  let F1 := fill G K K
  let H : Finset V := K.filter (fun x => ∃ a ∈ A, G.Adj x a)
  let F2 := fill F1 H A
  have hHK : H ⊆ K := Finset.filter_subset _ _
  have hle1 : G ≤ F1 := le_fill G K K
  have hle2 : F1 ≤ F2 := le_fill F1 H A
  have hdegH_F1 : ∀ h ∈ H, s + 1 ≤ (nb F1 J h).card := by
    intro h hh
    obtain ⟨hhK, a, haA, hha⟩ := Finset.mem_filter.mp hh
    have hsub : insert a (K.erase h) ⊆ nb F1 J h := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyK
      · exact mem_nb.mpr ⟨hAJ haA, Or.inl hha⟩
      · obtain ⟨hyh, hyK'⟩ := Finset.mem_erase.mp hyK
        exact mem_nb.mpr ⟨hKJ hyK', Or.inr ⟨Or.inl ⟨hhK, hyK'⟩, hyh.symm⟩⟩
    have ha_notK : a ∉ K.erase h := fun h' =>
      Finset.disjoint_left.mp hdisj_AK haA (Finset.mem_of_mem_erase h')
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha_notK, Finset.card_erase_of_mem hhK] at h1
    omega
  have hA_bound : ∀ a ∈ A, A.card ≤ (nb F2 A a).card + H.card := by
    intro a ha
    have hsub : nb G J a ⊆ nb F2 A a ∪ H := by
      intro y hy
      obtain ⟨hyJ, hay⟩ := mem_nb.mp hy
      rw [← hAK_eq] at hyJ
      rcases Finset.mem_union.mp hyJ with hyA | hyK
      · exact Finset.mem_union_left H (mem_nb.mpr ⟨hyA, hle2 (hle1 hay)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyK, a, ha, hay.symm⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (nb F2 A a) H
    have h3 := hdegA a ha
    omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, hne, ndl, subl, chl, hmax⟩ := maximal_chain F2 A hA_ne
  let e := l.getLast hne
  have he_mem : e ∈ l.toFinset := List.mem_toFinset.mpr (List.getLast_mem hne)
  have heA : e ∈ A := subl he_mem
  have hnb_sub : insert e (nb F2 A e) ⊆ l.toFinset := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact he_mem
    · obtain ⟨hyA, hey⟩ := mem_nb.mp hy'
      exact hmax y hyA hey
  have he_notnb : e ∉ nb F2 A e := fun h => (mem_nb.mp h).2.ne rfl
  have hl_ge : (nb F2 A e).card + 1 ≤ l.toFinset.card := by
    have := Finset.card_le_card hnb_sub
    rw [Finset.card_insert_of_notMem he_notnb] at this
    exact this
  let B : Finset V := A \ l.toFinset
  have hBA : B.card + l.toFinset.card = A.card := by
    have := Finset.card_sdiff_add_card_eq_card subl
    simpa [B] using this
  have hH_ge : B.card + 1 ≤ H.card := by
    have := hA_bound e heA
    omega
  let used := H.toList.take (B.card + 1)
  have hused_len : used.length = B.card + 1 := by
    rw [List.length_take_of_le]
    simpa using hH_ge
  have hused_nd : used.Nodup := (Finset.nodup_toList H).sublist (List.take_sublist _ _)
  have hused_subH : used.toFinset ⊆ H := by
    intro x hx
    exact (Finset.mem_toList (s := H)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  cases hused : used with
  | nil => simp [hused] at hused_len
  | cons h0 hs =>
    rw [hused] at hused_len hused_nd hused_subH
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hused_len
    have hbip : ∀ a ∈ A, ∀ h ∈ H, F2.Adj a h := fun a ha h hh =>
      Or.inr ⟨Or.inr ⟨ha, hh⟩, fun e => Finset.disjoint_left.mp hdisj_AK ha (hHK (e ▸ hh))⟩
    have hB_toFinset : B.toList.toFinset = B := by ext x; simp
    have hdisj_Bused : Disjoint B.toList.toFinset (h0 :: hs).toFinset := by
      rw [hB_toFinset]
      apply Finset.disjoint_left.mpr
      intro x hxB hxH
      exact Finset.disjoint_left.mp hdisj_AK (Finset.sdiff_subset hxB) (hHK (hused_subH hxH))
    have hB_subA : B.toList.toFinset ⊆ A := by
      rw [hB_toFinset]
      exact Finset.sdiff_subset
    obtain ⟨ndW, supW, chW, hl, hhl, hlastW⟩ :=
      weave_props F2 A H hbip B.toList h0 hs
        (by rw [Finset.length_toList, hused_len])
        (Finset.nodup_toList B) hused_nd hdisj_Bused hB_subA hused_subH
    rw [hB_toFinset] at supW
    let w := weave h0 B.toList hs
    have supW' : w.toFinset = B ∪ (h0 :: hs).toFinset := supW
    let Krest := K \ (h0 :: hs).toFinset
    let tail := Krest.toList
    have ndTail : tail.Nodup := Finset.nodup_toList Krest
    have supTail : tail.toFinset = Krest := by ext x; simp [tail]
    have chTail : tail.IsChain F2.Adj :=
      (clique_chain (F := G) (Q := K) ndTail (supTail.symm ▸ Finset.sdiff_subset)).imp (fun _ _ h => hle2 h)
    let L := l ++ (w ++ tail)
    have ndWT : (w ++ tail).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨ndW, ndTail, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have hx' : x ∈ B ∪ (h0 :: hs).toFinset := supW' ▸ List.mem_toFinset.mpr hx
      have hy' : x ∈ Krest := supTail ▸ List.mem_toFinset.mpr hy
      obtain ⟨hxK, hx_notU⟩ := Finset.mem_sdiff.mp hy'
      rcases Finset.mem_union.mp hx' with hxB | hxU
      · exact Finset.disjoint_left.mp hdisj_AK (Finset.sdiff_subset hxB) hxK
      · exact hx_notU hxU
    have ndL : L.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨ndl, ndWT, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have hxl : x ∈ l.toFinset := List.mem_toFinset.mpr hx
      have hxWT : x ∈ (B ∪ (h0 :: hs).toFinset) ∪ Krest := by
        have h1 : x ∈ (w ++ tail).toFinset := List.mem_toFinset.mpr hy
        rwa [List.toFinset_append, supW', supTail] at h1
      rcases Finset.mem_union.mp hxWT with hxW | hxT
      · rcases Finset.mem_union.mp hxW with hxB | hxU
        · exact (Finset.mem_sdiff.mp hxB).2 hxl
        · exact Finset.disjoint_left.mp hdisj_AK (subl hxl) (hHK (hused_subH hxU))
      · exact Finset.disjoint_left.mp hdisj_AK (subl hxl) (Finset.sdiff_subset hxT)
    have supL : L.toFinset = J := by
      rw [← hAK_eq]
      ext x
      simp only [L, List.toFinset_append, supW', supTail, B, Krest, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hx | (⟨hx, _⟩ | hx) | ⟨hx, _⟩)
        · exact Or.inl (subl hx)
        · exact Or.inl hx
        · exact Or.inr (hHK (hused_subH hx))
        · exact Or.inr hx
      · rintro (hxA | hxK)
        · by_cases hxl : x ∈ l.toFinset
          · exact Or.inl hxl
          · exact Or.inr (Or.inl (Or.inl ⟨hxA, hxl⟩))
        · by_cases hxU : x ∈ (h0 :: hs).toFinset
          · exact Or.inr (Or.inl (Or.inr hxU))
          · exact Or.inr (Or.inr ⟨hxK, hxU⟩)
    have chWT : (w ++ tail).IsChain F2.Adj := by
      apply chW.append chTail
      intro x hx y hy
      rw [hlastW] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst x
      have hy_mem : y ∈ tail := List.mem_of_head? hy
      have hyK : y ∈ Krest := supTail ▸ List.mem_toFinset.mpr hy_mem
      obtain ⟨hyK', hy_notU⟩ := Finset.mem_sdiff.mp hyK
      have hhlU : hl ∈ (h0 :: hs).toFinset := List.mem_toFinset.mpr hhl
      have hhlK : hl ∈ K := hHK (hused_subH hhlU)
      have hne_hy : hl ≠ y := fun e => hy_notU (e ▸ hhlU)
      exact hle2 (Or.inr ⟨Or.inl ⟨hhlK, hyK'⟩, hne_hy⟩)
    have chL : L.IsChain F2.Adj := by
      apply chl.append chWT
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hne] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst x
      have hw_ne : w ≠ [] := by
        intro heq
        have := weave_head h0 B.toList hs
        simp [w, heq] at this
      rw [List.head?_append_of_ne_nil _ hw_ne, weave_head] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst y
      exact hbip e heA h0 (hused_subH (by simp))
    let a0 := l.head hne
    have ha0A : a0 ∈ A := subl (List.mem_toFinset.mpr (List.head_mem hne))
    have hheadL : L.head? = some a0 := by
      rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne]
    have hF2 : From F2 J a0 := ⟨L, hheadL, ndL, supL, chL⟩
    have hF1 : From F1 J a0 := by
      apply closure F1 F2 hle2 _ hF2
      intro x y hxy hn
      obtain ⟨hpair, _⟩ := hxy.resolve_left hn
      rcases hpair with ⟨hxH, hyA⟩ | ⟨hxA, hyH⟩
      · have h1 := hdegH_F1 x hxH
        have h2 := (hdegA y hyA).trans (nb_mono hle1 J y)
        omega
      · have h1 := (hdegA x hxA).trans (nb_mono hle1 J x)
        have h2 := hdegH_F1 y hyH
        omega
    have hG : From G J a0 := clique_closure G (by omega) hdegK hF1
    have hca0 : G.Adj c a0 := (G.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase ha0A)
    have hG_c : From G (insert c J) c := hG.cons hc_notJ hca0
    have hz_notcJ : z ∉ insert c J := by simp [hne_zc, hz_notJ]
    have hG_z : From G (insert z (insert c J)) z := hG_c.cons hz_notcJ hzc
    have huniv : insert z (insert c J) = Finset.univ := by
      ext x
      simp only [J, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
      tauto
    rw [huniv] at hG_z
    obtain ⟨lf, _, ndf, supf, chf⟩ := hG_z
    exact list_hamiltonian ndf supf chf

end Cut189

private theorem separable_diam4_hamiltonian
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : G.diam = 4)
    (he : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hcut : ∃ c : V, ¬ (G.induce (({c} : Set V)ᶜ)).Connected) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  by_cases hlo : ∀ z, G.degree z < G.secondSmallestDegree → 2 ≤ G.degree z
  · exact Cut189.no_low_pendant hc hd he hcut hlo
  · push Not at hlo
    obtain ⟨z, hz_low, hz_lt2⟩ := hlo
    have hz_pos := Cut189.pos_degree hc z
    exact Cut189.low_pendant hc hd he hz_low (by omega)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ _ G _ hc hd htri hnL hnU he hhall
  by_cases h2c : ∀ c : V, (G.induce (({c} : Set V)ᶜ)).Connected
  · by_cases hdeg : G.minDegree ≤ 2
    · exact h1 G hc hd h2c htri hnL hnU hdeg he hhall
    · exact h2 G hc hd h2c htri hnL hnU (by omega) he hhall
  · push Not at h2c
    exact separable_diam4_hamiltonian G hc hd he h2c

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1_H1_R1
