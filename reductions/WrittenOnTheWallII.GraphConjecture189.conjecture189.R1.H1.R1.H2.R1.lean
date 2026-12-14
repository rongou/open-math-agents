import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1
import Mathlib

/-!
# Written on the Wall II, Conjecture 189: discharging all separable diameter-3 (δ ≥ 3) graphs

This reduction proves the stronger all-diameters separable theorem: every finite simple connected
separable graph with `2 ≤ G.minDegree` and `∀ x, distEven G x ≤ 1 + secondSmallestDegree G`
admits a Hamiltonian path. In particular, every separable graph in `R1.H1.R1.H2` (`diam = 3`,
`3 ≤ G.minDegree`) is traceable without using the triangle, size, or Hall hypotheses.

Proof summary:
- At any cut vertex `c` with two deletion components `U, D`, the cut-distance parity identity gives
  `|Uᶜ| ≤ 2σ + 1` and `|Dᶜ| ≤ 2σ + 1`.
- **Non-equality (`|Uᶜ| ≤ 2σ` and `|Dᶜ| ≤ 2σ`)**: root-preserving Bondy-Chvatal closure
  (`Cut189.small_bank`) produces spanning paths from `c` on both sides, which glue at `c`.
- **Tight equality (`|W| = 2σ + 1`)**: forces `U ∪ {c}` to be a clique of order `σ + 1`, every
  `y ∈ A = N(c) ∩ (W \ {c})` to be universal in `W`, and `|A| = |B| = σ` (`B = (W \ {c}) \ A`),
  yielding an explicit Hamiltonian path traversing `U`, `c`, and alternating `A` and `B`.

The remaining 2-connected diameter-3 (`3 ≤ G.minDegree`) case is split into `H1` (`|V| ≤ 2σ + 2`)
and `H2` (`2σ + 2 < |V|`). Both subcases are non-vacuous (for instance, the `P_4` clique blow-up
with part sizes `(1,3,2,2)` realizes `H1` with `n = 8 = 2σ + 2`, and the `C_7` clique blow-up with
part size `2` realizes `H2` with `n = 14 > 12 = 2σ + 2`).
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1

open SimpleGraph

/-- 2-connected diameter-3 graphs with a triangle, `3 ≤ δ`, and order at most `2σ + 2`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.diam = 3 →
    (∀ c : V, (G.induce (({c} : Set V)ᶜ)).Connected) →
    G.minDegree + secondSmallestDegree G + 1 < Fintype.card V →
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) →
    Fintype.card V ≤ 2 * secondSmallestDegree G + 2 →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) →
    3 ≤ G.minDegree →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- 2-connected diameter-3 graphs with a triangle, `3 ≤ δ`, and order strictly greater than `2σ + 2`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.diam = 3 →
    (∀ c : V, (G.induce (({c} : Set V)ᶜ)).Connected) →
    G.minDegree + secondSmallestDegree G + 1 < Fintype.card V →
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) →
    2 * secondSmallestDegree G + 2 < Fintype.card V →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) →
    3 ≤ G.minDegree →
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

-- In the limiting case of the parity count there is no room for a vertex
-- at distance two from the root on the opposite bank.
private theorem Bank.tight {c U s} (B : Bank G c U) (hc : G.Connected)
    (he : ∀ x, G.distEven x ≤ 1+s) (hbad : 2*s < Uᶜ.card) :
    Uᶜ.card = 2*s+1 ∧ ∀ w ∈ U, G.dist w c = 1 := by
  classical
  obtain ⟨u,hu,hcu⟩ := B.neighbor hc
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
  refine ⟨by omega, ?_⟩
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
  intro w hw
  rw [dist_comm]
  have := nearU w hw
  have hn : G.dist c w ≠ 0 := fun h => B.root ((hc.dist_eq_zero_iff.mp h).symm ▸ hw)
  omega

private theorem Bank.nearW {c U s} (B : Bank G c U) (hc : G.Connected)
    (he : ∀ x, G.distEven x ≤ 1+s) (hsize : s ≤ U.card)
    (oneU : ∀ w ∈ U, G.dist w c = 1) {v} (hv : v ∉ U) (hcv : G.Adj c v) :
    ∀ w, w ∉ U → G.dist v w ≤ 1 := by
  classical
  have hsub : insert v U ⊆ ev G v := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simp [mem_ev]
    · apply mem_ev.mpr
      rw [dist_comm, B.cross hc hw hv, oneU w hw, dist_eq_one_iff_adj.mpr hcv]
      decide
  have hsat' := Finset.eq_of_subset_of_card_le hsub (by
    rw [ev_card, Finset.card_insert_of_notMem hv]; have := he v; omega)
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

private theorem Bank.large {c U} (B : Bank G c U) (hδ : 2 ≤ G.minDegree) : G.secondSmallestDegree ≤ U.card := by
  obtain ⟨u, hu⟩ := B.ne
  have h2 := hδ.trans ((G.minDegree_le_degree u).trans (B.size hu))
  obtain ⟨v,hv,hne⟩ := Finset.exists_mem_ne h2 u
  exact (degree_pair v u hne).elim (·.trans (B.size hv)) (·.trans (B.size hu))

private theorem rooted_bank {c U D} (B : Bank G c U) (Bd : Bank G c D)
    (part : ∀ x, x ∈ D ↔ x ≠ c ∧ x ∉ U) (hc : G.Connected) (hδ : 2 ≤ G.minDegree)
    (he : ∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) : From G (insert c D) c := by
  classical
  let s := G.secondSmallestDegree
  by_cases small : (insert c D).card ≤ 2*s
  · exact small_bank Bd hc small degree_pair (fun x _ => hδ.trans (G.minDegree_le_degree x))
  have comp : insert c D = Uᶜ := by
    ext x
    simp only [Finset.mem_insert, part, Finset.mem_compl]
    by_cases h : x = c <;> simp [h,B.root]
  have hbad : 2*s < Uᶜ.card := by rw [← comp]; omega
  obtain ⟨ht, oneU⟩ := B.tight hc he hbad
  rw [← comp, Finset.card_insert_of_notMem Bd.root] at ht
  have hD : D.card = 2*s := by omega
  obtain ⟨v, hv, hcv⟩ := Bd.neighbor hc
  let A := D.filter (G.Adj c)
  have univA {a w} (ha : a ∈ A) (hw : w ∈ D) (hn : a ≠ w) : G.Adj a w := by
    obtain ⟨had,hca⟩ := Finset.mem_filter.mp ha
    have h := B.nearW hc he (B.large hδ) oneU ((part _).mp had).2 hca w ((part _).mp hw).2
    have hn' := mt hc.dist_eq_zero_iff.mp hn
    exact dist_eq_one_iff_adj.mp (by omega)
  have sub : insert c (D \ A) ⊆ ev G c := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simp [mem_ev]
    obtain ⟨hd,ha⟩ := Finset.mem_sdiff.mp hw
    have hne := ((part _).mp hd).1.symm
    have nonzero := mt hc.dist_eq_zero_iff.mp hne
    have nonone : G.dist c w ≠ 1 := fun eq => ha (Finset.mem_filter.mpr ⟨hd,dist_eq_one_iff_adj.mp eq⟩)
    have h := B.nearW hc he (B.large hδ) oneU ((part v).mp hv).2 hcv w ((part w).mp hd).2
    have ht' := hc.dist_triangle (u := c) (v := v) (w := w)
    rw [dist_eq_one_iff_adj.mpr hcv] at ht'
    exact mem_ev.mpr (show G.dist c w = 2 by omega ▸ (by decide : Even 2))
  have hcnot : c ∉ D \ A := fun h => Bd.root (Finset.mem_sdiff.mp h).1
  have hb := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hcnot, ev_card, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hb
  have hcCap : G.distEven c ≤ 1+s := he c
  have haSize : s ≤ A.card := by dsimp only [A]; omega
  apply From.cons _ Bd.root hcv
  apply clique_closure G (Q := D) (s := s) hD.le _ (cliqueFrom G hv)
  intro x hx
  by_cases hax : x ∈ A
  · have hsub : D.erase x ⊆ nb G D x := by
      intro w hw
      obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hw
      exact mem_nb.mpr ⟨hd,univA hax hd hne.symm⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at h
    omega
  · apply haSize.trans (Finset.card_le_card ?_)
    intro w hw
    exact mem_nb.mpr ⟨(Finset.mem_filter.mp hw).1,(univA hw hx (fun e => hax (e ▸ hw))).symm⟩

end Cut189

open Cut189

private theorem separable_minDegree_ge_two_hamiltonian
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected)
    (hδ : 2 ≤ G.minDegree)
    (he : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hcut : ∃ c : V, ¬ (G.induce (({c} : Set V)ᶜ)).Connected) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨c,hn⟩ := hcut
  obtain ⟨U,D,B,Bd,part⟩ := banks hn
  have revpart (x : V) : x ∈ U ↔ x ≠ c ∧ x ∉ D := by
    rw [part]; by_cases h : x = c <;> simp [h,B.root]
  obtain ⟨l,hl,nl,sl,cl⟩ := rooted_bank Bd B revpart hc hδ he
  obtain ⟨m,hm,nm,sm,cm⟩ := rooted_bank B Bd part hc hδ he
  obtain ⟨k,rfl⟩ := List.head?_eq_some_iff.mp hm
  have memL (x : V) : x ∈ l ↔ x = c ∨ x ∈ U := by
    rw [← List.mem_toFinset, sl, Finset.mem_insert]
  have memK (x : V) : x ∈ k ↔ x ∈ D := by
    have h : x = c ∨ x ∈ k ↔ x = c ∨ x ∈ D := by
      simpa using (show x ∈ (c :: k).toFinset ↔ x ∈ insert c D from sm ▸ Iff.rfl)
    by_cases hx : x = c
    · simp [hx,nm.notMem,Bd.root]
    · simpa [hx] using h
  let t := l.reverse ++ k
  have ht : t.IsChain G.Adj := by
    have left : l.reverse.IsChain G.Adj := List.isChain_reverse.mpr (cl.imp (fun {_ _} h => h.symm))
    apply left.append cm.of_cons
    simpa [List.getLast?_reverse,hl] using (List.isChain_cons.mp cm).1
  have nt : t.Nodup := by
    apply List.nodup_append.mpr ⟨by simpa using nl,nm.of_cons,?_⟩
    intro a ha b hb e
    subst b
    have hd := (part _).mp ((memK a).mp hb)
    exact ((memL _).mp (List.mem_reverse.mp ha)).elim hd.1 hd.2
  have mt (x : V) : x ∈ t := by
    simp only [t,List.mem_append,List.mem_reverse,memL,memK,part]
    tauto
  have ne : t ≠ [] := by
    intro h
    have hmem := mt c
    rw [h] at hmem
    exact List.not_mem_nil hmem
  refine ⟨_,_,Walk.ofSupport t ne ht,?_⟩
  intro x
  rw [Walk.support_ofSupport]
  exact List.count_eq_one_of_mem nt (mt x)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hc hd hnL hnU he hhall htri hδ
  by_cases h2c : ∀ c : V, (G.induce (({c} : Set V)ᶜ)).Connected
  · by_cases hord : Fintype.card V ≤ 2 * secondSmallestDegree G + 2
    · exact h1 G hc hd h2c hnL hnU hord he hhall htri hδ
    · exact h2 G hc hd h2c hnL hnU (by omega) he hhall htri hδ
  · push Not at h2c
    exact separable_minDegree_ge_two_hamiltonian G hc (by omega) he h2c

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1
