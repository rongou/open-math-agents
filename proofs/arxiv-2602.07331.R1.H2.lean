import OMAReductions.R_arxiv_2602_07331_R1
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Chain

/-!
# Step H2 of the reduction R1 of arXiv:2602.07331

Every `d`-connected graph on more than `d` vertices, `d ≥ 4`, in which no vertex has `d`
neighbours on a cycle avoiding it, is the complete bipartite graph `K_{d,d}`.
(P. Aboulker, Excluding 4-wheels, arXiv:1202.3549, Theorem 4.3 and the remark after its proof.)

Plan of the proof.

* `Conn`, `Sep`, `Cert`: walks avoiding a set, the separation property given by
  `d`-connectivity, and Watkins-Mesner certificates (a `d`-set containing `z` that separates
  `d` neighbours of `z` pairwise).
* `endgame`: certificates for all vertices force `K_{d,d}`. A certificate with a singleton class
  gives the graph by an uncrossing argument (`singleton_case`); otherwise a class can always be
  enlarged (`grow`, the maximal-component argument of Aboulker), which is impossible.
* `PL`, `IsCyc`, `Circ`: paths and cycles as vertex lists, and an abstract cyclic list with
  forward distances and arcs.
* `fan_exists`: the fan lemma (Menger), by the augmentation argument of Böhme, Göring and
  Harant.
* `config_exists`: around some vertex `x₀` of a set `X` of `k + 1` vertices on no common cycle
  of a `k`-connected graph there is a cycle through the rest of `X` whose bridge at `x₀` has
  exactly `k` attachments, one in each segment (a bridge-shrinking induction).
* `wm_abstract`: the theorem of Watkins and Mesner (Canad. J. Math. 19 (1967), Theorem 1,
  necessity): the attachment set separates `X` pairwise. The cycles through `X` are built by an
  ear insertion (`ear`), a two-switch (`gen1`) and a three-switch (in `sp_case`).
* `wm_cert`, `main_thm`: the theorem applied to `G - z` and the neighbours of `z`.
-/

open SimpleGraph

namespace Wheel2602

section Basic

variable {V : Type} {G : SimpleGraph V}

/-- `a` and `b` are joined by a walk that avoids `T`. -/
def Conn (G : SimpleGraph V) (T : Finset V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ T

theorem Conn.refl {T : Finset V} {a : V} (ha : a ∉ T) : Conn G T a a := by
  refine ⟨Walk.nil, fun v hv => ?_⟩
  rw [Walk.support_nil, List.mem_singleton] at hv
  rw [hv]
  exact ha

theorem Conn.left {T : Finset V} {a b : V} (h : Conn G T a b) : a ∉ T := by
  obtain ⟨p, hp⟩ := h
  exact hp a p.start_mem_support

theorem Conn.right {T : Finset V} {a b : V} (h : Conn G T a b) : b ∉ T := by
  obtain ⟨p, hp⟩ := h
  exact hp b p.end_mem_support

theorem Conn.symm {T : Finset V} {a b : V} (h : Conn G T a b) : Conn G T b a := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun v hv => hp v ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hv
  exact hv

theorem Conn.trans {T : Finset V} {a b c : V} (h₁ : Conn G T a b) (h₂ : Conn G T b c) :
    Conn G T a c := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p.append q, fun v hv => ?_⟩
  rw [Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · exact hp v hv
  · exact hq v hv

theorem Conn.adj {T : Finset V} {a b : V} (ha : a ∉ T) (hb : b ∉ T) (h : G.Adj a b) :
    Conn G T a b := by
  refine ⟨Walk.cons h Walk.nil, fun v hv => ?_⟩
  rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
  rcases hv with hv | hv
  · rw [hv]; exact ha
  · rw [hv]; exact hb

theorem Conn.step {T : Finset V} {a b c : V} (h : Conn G T a b) (hbc : G.Adj b c) (hc : c ∉ T) :
    Conn G T a c :=
  h.trans (Conn.adj h.right hc hbc)

theorem Conn.closed {T : Finset V} {F : V → Prop} {a b : V} (h : Conn G T a b) (ha : F a)
    (hF : ∀ v w, F v → G.Adj v w → w ∉ T → F w) : F b := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj p ih =>
    refine ih (hF _ _ ha hadj (hp _ ?_)) (fun v hv => hp v ?_)
    · rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support
    · rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hv

theorem Conn.transfer {T T2 : Finset V} {x a : V} (havoid : ∀ v, Conn G T x v → v ∉ T2)
    (h : Conn G T x a) : Conn G T2 x a := by
  have hx : Conn G T x x := Conn.refl h.left
  have key : Conn G T x a ∧ Conn G T2 x a := by
    refine h.closed (F := fun v => Conn G T x v ∧ Conn G T2 x v)
      ⟨hx, Conn.refl (havoid x hx)⟩ ?_
    intro v w hv hvw hw
    exact ⟨hv.1.step hvw hw, hv.2.step hvw (havoid w (hv.1.step hvw hw))⟩
  exact key.2

/-- The separation property that `d`-connectivity gives. -/
def Sep (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ (F : V → Prop) (B : Finset V) (f u : V), F f → f ∉ B → ¬ F u → u ∉ B →
    (∀ v w, F v → G.Adj v w → F w ∨ w ∈ B) → d ≤ B.card

theorem sep_of_conn {d : ℕ}
    (hconn : ∀ W : Finset V, W.card < d → (G.induce {v | v ∉ W}).Connected) : Sep G d := by
  intro F B f u hf hfB hu huB hcl
  by_contra hlt
  have hc := hconn B (Nat.lt_of_not_le hlt)
  obtain ⟨p⟩ := hc.preconnected ⟨f, hfB⟩ ⟨u, huB⟩
  have key : ∀ (a b : {v | v ∉ B}), (G.induce {v | v ∉ B}).Walk a b → F a.1 → F b.1 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c b hadj q ih =>
      intro ha
      apply ih
      have hadj' : G.Adj a.1 c.1 := hadj
      rcases hcl _ _ ha hadj' with h | h
      · exact h
      · exact absurd h c.2
  exact hu (key _ _ p hf)

/-- A Watkins-Mesner certificate: `T` separates the `d` neighbours `X` of `z` pairwise. -/
def Cert (G : SimpleGraph V) (d : ℕ) (z : V) (X T : Finset V) : Prop :=
  X.card = d ∧ T.card = d ∧ z ∈ T ∧ (∀ x ∈ X, G.Adj z x) ∧ (∀ x ∈ X, x ∉ T) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ Conn G T x y

theorem Cert.nbr {d : ℕ} (hsep : Sep G d) (hd : 2 ≤ d) {z : V} {X T : Finset V}
    (hc : Cert G d z X T) {x t : V} (hx : x ∈ X) (ht : t ∈ T) :
    ∃ v, Conn G T x v ∧ G.Adj v t := by
  classical
  obtain ⟨hXc, hTc, -, -, hXT, hsepX⟩ := hc
  obtain ⟨x', hx', hne⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) x
  have h1 : d ≤ (T.filter (fun t => ∃ v, Conn G T x v ∧ G.Adj v t)).card := by
    refine hsep (fun v => Conn G T x v) _ x x' (Conn.refl (hXT x hx)) ?_ ?_ ?_ ?_
    · intro h
      exact hXT x hx (Finset.mem_of_mem_filter _ h)
    · exact fun h => hsepX x hx x' hx' hne.symm h
    · intro h
      exact hXT x' hx' (Finset.mem_of_mem_filter _ h)
    · intro v w hv hvw
      by_cases hw : w ∈ T
      · right
        exact Finset.mem_filter.mpr ⟨hw, v, hv, hvw⟩
      · left
        exact hv.step hvw hw
  have h2 : T.filter (fun t => ∃ v, Conn G T x v ∧ G.Adj v t) = T :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have h3 : t ∈ T.filter (fun t => ∃ v, Conn G T x v ∧ G.Adj v t) := by
    rw [h2]
    exact ht
  exact (Finset.mem_filter.mp h3).2

/-- Pigeonhole: pairwise disjoint classes, one for each element of `A`, each meeting `B`,
with `|B| ≤ |A|`, cover `B`. -/
theorem pigeon {A B : Finset V} (K : V → V → Prop) (hcard : B.card ≤ A.card)
    (hdisj : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ b, K a b → ¬ K a' b)
    (hne : ∀ a ∈ A, ∃ b ∈ B, K a b) : ∀ b ∈ B, ∃ a ∈ A, K a b := by
  classical
  have hne' : ∀ a, ∃ b, a ∈ A → (b ∈ B ∧ K a b) := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨b, hb, hk⟩ := hne a ha
      exact ⟨b, fun _ => ⟨hb, hk⟩⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose f hf using hne'
  have hinj : Set.InjOn f (A : Set V) := by
    intro a ha a' ha' heq
    by_contra hne2
    have h1 := (hf a ha).2
    have h2 := (hf a' ha').2
    rw [← heq] at h2
    exact hdisj a ha a' ha' hne2 _ h1 h2
  have hsub : A.image f ⊆ B := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact (hf a ha).1
  have hcard2 : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have heq : A.image f = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro b hb
  rw [← heq] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨a, ha, (hf a ha).2⟩

end Basic

end Wheel2602

namespace Wheel2602

section Endgame

variable {V : Type} {G : SimpleGraph V}

open Classical in
/-- The vertices joined to `a` by a walk avoiding `T`. -/
noncomputable def comp [Fintype V] (G : SimpleGraph V) (T : Finset V) (a : V) : Finset V :=
  Finset.univ.filter (fun v => Conn G T a v)

theorem mem_comp [Fintype V] {T : Finset V} {a v : V} : v ∈ comp G T a ↔ Conn G T a v := by
  simp [comp]

/-- Two disjoint `d`-sets with complete adjacency between them and nothing else. -/
theorem kdd_iso {d : ℕ} (X R : Finset V) (hX : X.card = d) (hR : R.card = d)
    (hcover : ∀ v, v ∈ X ∨ v ∈ R) (hdisj : ∀ v ∈ X, v ∉ R)
    (hNX : ∀ x ∈ X, ∀ w, G.Adj x w ↔ w ∈ R) (hNR : ∀ r ∈ R, ∀ w, G.Adj r w ↔ w ∈ X) :
    Nonempty (G ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  classical
  have eX : {x // x ∈ X} ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hX)
  have eR : {x // x ∈ R} ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hR)
  have hR' : ∀ v, v ∉ X → v ∈ R := fun v hv => (hcover v).resolve_left hv
  let f : V → Fin d ⊕ Fin d := fun v =>
    if h : v ∈ X then Sum.inl (eX ⟨v, h⟩) else Sum.inr (eR ⟨v, hR' v h⟩)
  let g : Fin d ⊕ Fin d → V := fun s =>
    Sum.elim (fun i => (eX.symm i).1) (fun j => (eR.symm j).1) s
  have hgf : ∀ v, g (f v) = v := by
    intro v
    by_cases h : v ∈ X
    · simp [f, g, h]
    · simp [f, g, h]
  have hfg : ∀ s, f (g s) = s := by
    intro s
    rcases s with i | j
    · have h : (eX.symm i).1 ∈ X := (eX.symm i).2
      simp [f, g, h]
    · have h1 : (eR.symm j).1 ∈ R := (eR.symm j).2
      have h : (eR.symm j).1 ∉ X := fun hx => hdisj _ hx h1
      simp [f, g, h]
  refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_⟩⟩
  intro a b
  change (completeBipartiteGraph (Fin d) (Fin d)).Adj (f a) (f b) ↔ G.Adj a b
  by_cases ha : a ∈ X
  · by_cases hb : b ∈ X
    · have h1 : ¬ G.Adj a b := fun h => hdisj b hb ((hNX a ha b).mp h)
      simp [completeBipartiteGraph, f, ha, hb, h1]
    · have h1 : G.Adj a b := (hNX a ha b).mpr (hR' b hb)
      simp [completeBipartiteGraph, f, ha, hb, h1]
  · by_cases hb : b ∈ X
    · have h1 : G.Adj a b := (hNR a (hR' a ha) b).mpr hb
      simp [completeBipartiteGraph, f, ha, hb, h1]
    · have h1 : ¬ G.Adj a b := fun h => hb ((hNR a (hR' a ha) b).mp h)
      simp [completeBipartiteGraph, f, ha, hb, h1]

/-- If some certificate has a singleton class, the graph is `K_{d,d}`. -/
theorem singleton_case {d : ℕ} (hsep : Sep G d) (hd : 4 ≤ d)
    (hWM : ∀ z X, X.card = d → (∀ x ∈ X, G.Adj z x) → ∃ T, Cert G d z X T)
    {z : V} {X T : Finset V} (hc : Cert G d z X T) {x₁ : V} (hx₁ : x₁ ∈ X)
    (hsing : ∀ v, Conn G T x₁ v → v = x₁) :
    Nonempty (G ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  classical
  have hc' := hc
  obtain ⟨hXc, hTc, hzT, -, hXT, hXsep⟩ := hc
  -- a vertex with singleton class has neighbourhood exactly `T`
  have hN : ∀ x ∈ X, (∀ v, Conn G T x v → v = x) → ∀ w, G.Adj x w ↔ w ∈ T := by
    intro x hx hs w
    constructor
    · intro hxw
      by_contra hw
      have h1 := hs w (Conn.adj (hXT x hx) hw hxw)
      rw [h1] at hxw
      exact G.irrefl hxw
    · intro hw
      obtain ⟨v, hv, hvt⟩ := hc'.nbr hsep (by omega) hx hw
      have h1 := hs v hv
      rw [h1] at hvt
      exact hvt
  have hN1 := hN x₁ hx₁ hsing
  obtain ⟨P, hP⟩ := hWM x₁ T hTc (fun t ht => (hN1 t).mpr ht)
  obtain ⟨-, hPc, hx₁P, -, hTP, hTsep⟩ := hP
  have hx₁T : x₁ ∉ T := hXT x₁ hx₁
  have hnotK : ∀ x ∈ X, x ≠ x₁ → ¬ Conn G T x x₁ := fun x hx hne => hXsep x hx x₁ hx₁ hne
  have hPe : (P.erase x₁).card = d - 1 := by
    rw [Finset.card_erase_of_mem hx₁P, hPc]
  -- Step 1
  have step1 : ∀ x ∈ X, x ≠ x₁ → ∀ r ∈ T, ∀ v, Conn G T x v → Conn G P r v →
      ∀ p ∈ P, p ≠ x₁ → Conn G T x p := by
    intro x hx hne r hr v₀ hv₀T hv₀P
    have h1 : d ≤ (insert r (P.filter (fun p => Conn G T x p))).card := by
      refine hsep (fun v => Conn G T x v ∧ Conn G P r v) _ v₀ x₁ ⟨hv₀T, hv₀P⟩ ?_ ?_ ?_ ?_
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · rw [h] at hv₀T
          exact hv₀T.right hr
        · exact hv₀P.right (Finset.mem_of_mem_filter _ h)
      · exact fun h => hnotK x hx hne h.1
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · rw [h] at hx₁T
          exact hx₁T hr
        · exact hnotK x hx hne (Finset.mem_filter.mp h).2
      · intro v w hv hvw
        by_cases hwT : w ∈ T
        · right
          have h2 : Conn G P r w := hv.2.step hvw (hTP w hwT)
          have h3 : w = r := by
            by_contra hwr
            exact hTsep r hr w hwT (Ne.symm hwr) h2
          rw [h3]
          exact Finset.mem_insert_self _ _
        · have h2 : Conn G T x w := hv.1.step hvw hwT
          by_cases hwP : w ∈ P
          · right
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwP, h2⟩)
          · left
            exact ⟨h2, hv.2.step hvw hwP⟩
    have h2 : P.filter (fun p => Conn G T x p) ⊆ P.erase x₁ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_erase.mpr ⟨?_, hp'.1⟩
      intro h
      rw [h] at hp'
      exact hnotK x hx hne hp'.2
    have h3 := Finset.card_insert_le r (P.filter (fun p => Conn G T x p))
    have h4 : P.filter (fun p => Conn G T x p) = P.erase x₁ :=
      Finset.eq_of_subset_of_card_le h2 (by omega)
    intro p hp hpne
    have h5 : p ∈ P.filter (fun p => Conn G T x p) := by
      rw [h4]
      exact Finset.mem_erase.mpr ⟨hpne, hp⟩
    exact (Finset.mem_filter.mp h5).2
  -- Step 2
  have step2 : ∀ x ∈ X, x ≠ x₁ → ∀ r ∈ T, ∀ v, Conn G T x v → ¬ Conn G P r v := by
    intro xs hxs hnes rs hrs vs hvsT hvsP
    have hs := step1 xs hxs hnes rs hrs vs hvsT hvsP
    have hcard : 0 < ((X.erase x₁).erase xs).card := by
      have h1 : (X.erase x₁).card = d - 1 := by
        rw [Finset.card_erase_of_mem hx₁, hXc]
      have h2 : xs ∈ X.erase x₁ := Finset.mem_erase.mpr ⟨hnes, hxs⟩
      rw [Finset.card_erase_of_mem h2, h1]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    have hxxs : x ≠ xs := (Finset.mem_erase.mp hx).1
    have hx2 := (Finset.mem_erase.mp hx).2
    have hxx₁ : x ≠ x₁ := (Finset.mem_erase.mp hx2).1
    have hxX : x ∈ X := (Finset.mem_erase.mp hx2).2
    obtain ⟨v, hv, hvz⟩ := hc'.nbr hsep (by omega) hxX hzT
    obtain ⟨p, hp, hpne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) x₁
    have hvP : v ∉ P := by
      intro hvP
      have hvne : v ≠ x₁ := by
        intro h
        rw [h] at hv
        exact hnotK x hxX hxx₁ hv
      exact hXsep xs hxs x hxX (Ne.symm hxxs) ((hs v hvP hvne).trans hv.symm)
    have h1 : Conn G P z v := Conn.adj (hTP z hzT) hvP hvz.symm
    have h2 := step1 x hxX hxx₁ z hzT v hv h1 p hp hpne
    exact hXsep xs hxs x hxX (Ne.symm hxxs) ((hs p hp hpne).trans h2.symm)
  -- Step 3
  have step3 : ∀ x ∈ X, x ≠ x₁ → ∀ v, Conn G T x v → v ∈ P := by
    intro x hx hne v₀ hv₀
    by_contra hv₀P
    have h1 : d ≤ (P.filter (fun p => Conn G T x p)).card := by
      refine hsep (fun v => Conn G T x v ∧ v ∉ P) _ v₀ x₁ ⟨hv₀, hv₀P⟩ ?_ ?_ ?_ ?_
      · intro h
        exact hv₀P (Finset.mem_of_mem_filter _ h)
      · exact fun h => h.2 hx₁P
      · intro h
        exact hnotK x hx hne (Finset.mem_filter.mp h).2
      · intro v w hv hvw
        by_cases hwT : w ∈ T
        · exfalso
          exact step2 x hx hne w hwT v hv.1 (Conn.adj (hTP w hwT) hv.2 hvw.symm)
        · have h2 : Conn G T x w := hv.1.step hvw hwT
          by_cases hwP : w ∈ P
          · right
            exact Finset.mem_filter.mpr ⟨hwP, h2⟩
          · left
            exact ⟨h2, hwP⟩
    have h2 : P.filter (fun p => Conn G T x p) ⊆ P.erase x₁ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_erase.mpr ⟨?_, hp'.1⟩
      intro h
      rw [h] at hp'
      exact hnotK x hx hne hp'.2
    have h3 := Finset.card_le_card h2
    omega
  -- Step 4
  have hXP : X = P := by
    refine Finset.eq_of_subset_of_card_le ?_ (by omega)
    intro x hx
    by_cases hxx : x = x₁
    · rw [hxx]
      exact hx₁P
    · exact step3 x hx hxx x (Conn.refl (hXT x hx))
  have hsingAll : ∀ x ∈ X, ∀ v, Conn G T x v → v = x := by
    intro x hx v hv
    by_cases hxx : x = x₁
    · rw [hxx] at hv ⊢
      exact hsing v hv
    · have hvP := step3 x hx hxx v hv
      rw [← hXP] at hvP
      by_contra hvx
      exact hXsep x hx v hvP (Ne.symm hvx) hv
  have hNX : ∀ x ∈ X, ∀ w, G.Adj x w ↔ w ∈ T := fun x hx => hN x hx (hsingAll x hx)
  -- Step 5
  have step5 : ∀ r ∈ T, ∀ v, Conn G P r v → v = r := by
    intro r hr v₀ hv₀
    by_contra hv₀r
    have h1 : d ≤ ({r} : Finset V).card := by
      refine hsep (fun v => Conn G P r v ∧ v ≠ r) _ v₀ x₁ ⟨hv₀, hv₀r⟩ ?_ ?_ ?_ ?_
      · intro h
        exact hv₀r (Finset.mem_singleton.mp h)
      · exact fun h => h.1.right hx₁P
      · intro h
        rw [Finset.mem_singleton.mp h] at hx₁T
        exact hx₁T hr
      · intro v w hv hvw
        by_cases hwr : w = r
        · right
          rw [hwr]
          exact Finset.mem_singleton_self _
        · left
          refine ⟨?_, hwr⟩
          by_cases hwP : w ∈ P
          · exfalso
            rw [← hXP] at hwP
            have hvT : v ∈ T := (hNX w hwP v).mp hvw.symm
            exact hTsep r hr v hvT (Ne.symm hv.2) hv.1
          · exact hv.1.step hvw hwP
    rw [Finset.card_singleton] at h1
    omega
  have hNR : ∀ r ∈ T, ∀ w, G.Adj r w ↔ w ∈ X := by
    intro r hr w
    constructor
    · intro hrw
      by_contra hw
      rw [hXP] at hw
      have h1 := step5 r hr w (Conn.adj (hTP r hr) hw hrw)
      rw [h1] at hrw
      exact G.irrefl hrw
    · intro hw
      exact ((hNX w hw r).mpr hr).symm
  -- Step 6
  have hcover : ∀ v, v ∈ X ∨ v ∈ T := by
    intro v₀
    by_contra hv₀
    have hv₀X : v₀ ∉ X := fun h => hv₀ (Or.inl h)
    have hv₀T : v₀ ∉ T := fun h => hv₀ (Or.inr h)
    have h1 : d ≤ (∅ : Finset V).card := by
      refine hsep (fun v => v ∉ X ∧ v ∉ T) _ v₀ x₁ ⟨hv₀X, hv₀T⟩ ?_ ?_ ?_ ?_
      · exact Finset.notMem_empty _
      · exact fun h => h.1 hx₁
      · exact Finset.notMem_empty _
      · intro v w hv hvw
        left
        constructor
        · intro hw
          exact hv.2 ((hNX w hw v).mp hvw.symm)
        · intro hw
          exact hv.1 ((hNR w hw v).mp hvw.symm)
    rw [Finset.card_empty] at h1
    omega
  exact kdd_iso X T hXc hTc hcover hXT hNX hNR

end Endgame

end Wheel2602

namespace Wheel2602

section Endgame2

variable {V : Type} {G : SimpleGraph V}

/-- If no certificate has a singleton class, a class can always be enlarged. -/
theorem grow [Fintype V] {d : ℕ} (hsep : Sep G d) (hd : 4 ≤ d)
    (hdeg : ∀ x z, G.Adj x z → ∃ Y : Finset V, Y.card = d ∧ z ∈ Y ∧ ∀ y ∈ Y, G.Adj x y)
    (hWM : ∀ z X, X.card = d → (∀ x ∈ X, G.Adj z x) → ∃ T, Cert G d z X T)
    (hall : ∀ z X T, Cert G d z X T → ∀ x ∈ X, ∃ v, Conn G T x v ∧ v ≠ x)
    {z : V} {X T : Finset V} (hc : Cert G d z X T) {x₁ : V} (hx₁ : x₁ ∈ X) :
    ∃ z' X' T' x', Cert G d z' X' T' ∧ x' ∈ X' ∧
      (comp G T x₁).card < (comp G T' x').card := by
  classical
  have hc' := hc
  obtain ⟨hXc, hTc, hzT, hzX, hXT, hXsep⟩ := hc
  obtain ⟨x₂, hx₂, hne21⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) x₁
  obtain ⟨v₀, hv₀, hv₀ne⟩ := hall z X T hc' x₂ hx₂
  obtain ⟨Y, hYc, hzY, hYadj⟩ := hdeg x₂ z (hzX x₂ hx₂).symm
  obtain ⟨T2, hc2⟩ := hWM x₂ Y hYc hYadj
  have hc2' := hc2
  obtain ⟨-, hT2c, hx₂T2, -, hYT2, hYsep⟩ := hc2
  have hx₂T : x₂ ∉ T := hXT x₂ hx₂
  have hzT2 : z ∉ T2 := hYT2 z hzY
  have hdisjK : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∀ v, Conn G T x v → ¬ Conn G T x' v :=
    fun x hx x' hx' hne v h1 h2 => hXsep x hx x' hx' hne (h1.trans h2.symm)
  -- a class of the second certificate that contains no vertex of `T \ {z}` lies in the class of `x₂`
  have hsubK : ∀ y ∈ Y, y ≠ z → (¬ ∃ s ∈ T, s ≠ z ∧ Conn G T2 y s) →
      ∀ v, Conn G T2 y v → Conn G T x₂ v := by
    intro y hy hyz hno
    have hyT : y ∉ T := fun h => hno ⟨y, h, hyz, Conn.refl (hYT2 y hy)⟩
    have hyK : Conn G T x₂ y := Conn.adj hx₂T hyT (hYadj y hy)
    intro v hv
    have key : Conn G T x₂ v ∧ Conn G T2 y v := by
      refine hv.closed (F := fun v => Conn G T x₂ v ∧ Conn G T2 y v)
        ⟨hyK, Conn.refl (hYT2 y hy)⟩ ?_
      intro v w hvF hvw hw2
      have h2' : Conn G T2 y w := hvF.2.step hvw hw2
      refine ⟨?_, h2'⟩
      by_cases hwT : w ∈ T
      · exfalso
        by_cases hwz : w = z
        · rw [hwz] at h2'
          exact hYsep y hy z hzY hyz h2'
        · exact hno ⟨w, hwT, hwz, h2'⟩
      · exact hvF.1.step hvw hwT
    exact key.1
  -- Claim A
  have claimA : ∀ y ∈ Y, y ≠ z → ∀ v, Conn G T2 y v → Conn G T x₂ v := by
    intro y₁ hy₁ hy₁z
    by_contra hnot
    have hi : ∃ s ∈ T, s ≠ z ∧ Conn G T2 y₁ s := by
      by_contra hno
      exact hnot (hsubK y₁ hy₁ hy₁z hno)
    obtain ⟨s₁, hs₁T, hs₁z, hs₁⟩ := hi
    -- (ii) every other class of the first certificate meets `T2`
    have hii : ∀ x ∈ X.erase x₂, ∃ t ∈ T2.erase x₂, Conn G T x t := by
      intro x hxe
      have hxne : x ≠ x₂ := (Finset.mem_erase.mp hxe).1
      have hx : x ∈ X := (Finset.mem_erase.mp hxe).2
      by_contra hno
      have havoid : ∀ v, Conn G T x v → v ∉ T2 := by
        intro v hv hv2
        refine hno ⟨v, Finset.mem_erase.mpr ⟨?_, hv2⟩, hv⟩
        intro h
        rw [h] at hv
        exact hXsep x hx x₂ hx₂ hxne hv
      obtain ⟨vs, hvs, hvs_adj⟩ := hc'.nbr hsep (by omega) hx hs₁T
      obtain ⟨vz, hvz, hvz_adj⟩ := hc'.nbr hsep (by omega) hx hzT
      have h1 : Conn G T2 s₁ vs := Conn.adj hs₁.right (havoid _ hvs) hvs_adj.symm
      have h2 : Conn G T2 vs vz :=
        (Conn.transfer havoid hvs).symm.trans (Conn.transfer havoid hvz)
      have h3 : Conn G T2 vz z := Conn.adj (havoid _ hvz) hzT2 hvz_adj
      exact hYsep y₁ hy₁ z hzY hy₁z (hs₁.trans (h1.trans (h2.trans h3)))
    -- (iii) pigeonhole
    have hcards : (T2.erase x₂).card ≤ (X.erase x₂).card := by
      rw [Finset.card_erase_of_mem hx₂T2, Finset.card_erase_of_mem hx₂, hT2c, hXc]
    have hiii : ∀ t ∈ T2.erase x₂, ∃ x ∈ X.erase x₂, Conn G T x t := by
      refine pigeon (fun x t => Conn G T x t) hcards ?_ hii
      intro a ha a' ha' hne b h1 h2
      exact hdisjK a (Finset.mem_erase.mp ha).2 a' (Finset.mem_erase.mp ha').2 hne b h1 h2
    have hT2K : ∀ t ∈ T2, t ≠ x₂ → ¬ Conn G T x₂ t := by
      intro t ht htne h
      obtain ⟨x, hxe, hxt⟩ := hiii t (Finset.mem_erase.mpr ⟨htne, ht⟩)
      exact hdisjK x (Finset.mem_erase.mp hxe).2 x₂ hx₂ (Finset.mem_erase.mp hxe).1 t hxt h
    have hT2adj : ∀ t ∈ T2, t ≠ x₂ → ∀ v, Conn G T x₂ v → ¬ G.Adj v t := by
      intro t ht htne v hv hvt
      obtain ⟨x, hxe, hxt⟩ := hiii t (Finset.mem_erase.mpr ⟨htne, ht⟩)
      exact hT2K t ht htne (hv.step hvt hxt.right)
    -- (iv)
    have hiv : ∀ y ∈ Y, y ≠ z → ∃ s ∈ T, s ≠ z ∧ Conn G T2 y s := by
      intro y hy hyz
      by_contra hno
      have hsub := hsubK y hy hyz hno
      have h1 : d ≤ ({x₂} : Finset V).card := by
        refine hsep (fun v => Conn G T2 y v) _ y z (Conn.refl (hYT2 y hy)) ?_ ?_ ?_ ?_
        · intro h
          rw [Finset.mem_singleton.mp h] at hy
          exact hYT2 x₂ hy hx₂T2
        · exact hYsep y hy z hzY hyz
        · intro h
          rw [Finset.mem_singleton.mp h] at hzT
          exact hx₂T hzT
        · intro v w hv hvw
          by_cases hw : w ∈ T2
          · by_cases hwx : w = x₂
            · right
              rw [hwx]
              exact Finset.mem_singleton_self _
            · exfalso
              exact hT2adj w hw hwx v (hsub v hv) hvw
          · left
            exact hv.step hvw hw
      rw [Finset.card_singleton] at h1
      omega
    -- a second class
    have hcardY : 0 < ((Y.erase z).erase y₁).card := by
      have h1 : (Y.erase z).card = d - 1 := by
        rw [Finset.card_erase_of_mem hzY, hYc]
      have h2 : y₁ ∈ Y.erase z := Finset.mem_erase.mpr ⟨hy₁z, hy₁⟩
      rw [Finset.card_erase_of_mem h2, h1]
      omega
    obtain ⟨y₂, hy₂e⟩ := Finset.card_pos.mp hcardY
    have hy₂y₁ : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂e).1
    have hy₂z : y₂ ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂e).2).1
    have hy₂ : y₂ ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂e).2).2
    obtain ⟨s₂, hs₂T, hs₂z, hs₂⟩ := hiv y₂ hy₂ hy₂z
    have hs₁s₂ : s₁ ≠ s₂ := by
      intro h
      rw [← h] at hs₂
      exact hYsep y₁ hy₁ y₂ hy₂ (Ne.symm hy₂y₁) (hs₁.trans hs₂.symm)
    have hzz : Conn G T2 z z := Conn.refl hzT2
    -- (vi)
    have hv₀T2 : v₀ ∉ T2 := fun h => hT2K v₀ h hv₀ne hv₀
    have h1 : d ≤ (insert x₂ (T.filter (fun t => Conn G T2 v₀ t))).card := by
      refine hsep (fun v => Conn G T2 v₀ v ∧ Conn G T x₂ v) _ v₀ x₁
        ⟨Conn.refl hv₀T2, hv₀⟩ ?_ ?_ ?_ ?_
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hv₀ne h
        · exact hv₀.right (Finset.mem_of_mem_filter _ h)
      · exact fun h => hXsep x₂ hx₂ x₁ hx₁ hne21 h.2
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hne21 h.symm
        · exact hXT x₁ hx₁ (Finset.mem_of_mem_filter _ h)
      · intro v w hv hvw
        by_cases hw2 : w ∈ T2
        · by_cases hwx : w = x₂
          · right
            rw [hwx]
            exact Finset.mem_insert_self _ _
          · exfalso
            exact hT2adj w hw2 hwx v hv.2 hvw
        · have h1' : Conn G T2 v₀ w := hv.1.step hvw hw2
          by_cases hwT : w ∈ T
          · right
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwT, h1'⟩)
          · left
            exact ⟨h1', hv.2.step hvw hwT⟩
    -- two elements of `T` outside the class of `v₀`
    have htwo : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ Conn G T2 v₀ a ∧ ¬ Conn G T2 v₀ b := by
      by_cases hqz : Conn G T2 v₀ z
      · refine ⟨s₁, hs₁T, s₂, hs₂T, hs₁s₂, ?_, ?_⟩
        · intro h
          exact hYsep y₁ hy₁ z hzY hy₁z (hs₁.trans (h.symm.trans hqz))
        · intro h
          exact hYsep y₂ hy₂ z hzY hy₂z (hs₂.trans (h.symm.trans hqz))
      · by_cases hq1 : Conn G T2 v₀ s₁
        · refine ⟨z, hzT, s₂, hs₂T, Ne.symm hs₂z, hqz, ?_⟩
          intro h
          exact hYsep y₁ hy₁ y₂ hy₂ (Ne.symm hy₂y₁)
            (hs₁.trans (hq1.symm.trans (h.trans hs₂.symm)))
        · exact ⟨z, hzT, s₁, hs₁T, Ne.symm hs₁z, hqz, hq1⟩
    obtain ⟨a, haT, b, hbT, hab, hqa, hqb⟩ := htwo
    have hsubf : T.filter (fun t => Conn G T2 v₀ t) ⊆ (T.erase a).erase b := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ht'.1⟩⟩
      · intro h
        rw [h] at ht'
        exact hqb ht'.2
      · intro h
        rw [h] at ht'
        exact hqa ht'.2
    have hcard2 : ((T.erase a).erase b).card = d - 2 := by
      have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hbT⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haT, hTc]
      omega
    have h2 := Finset.card_le_card hsubf
    have h3 := Finset.card_insert_le x₂ (T.filter (fun t => Conn G T2 v₀ t))
    omega
  -- Claim B
  have claimB : ∀ x ∈ X, x ≠ x₂ → ∀ v, Conn G T x v → Conn G T2 z v := by
    intro x hx hxne
    obtain ⟨y₁, hy₁, hy₁z⟩ := Finset.exists_mem_ne (by omega : 1 < Y.card) z
    have havoid : ∀ v, Conn G T x v → v ∉ T2 := by
      intro v hv hv2
      obtain ⟨u, hu, hu_adj⟩ := hc2'.nbr hsep (by omega) hy₁ hv2
      have huK := claimA y₁ hy₁ hy₁z u hu
      exact hdisjK x₂ hx₂ x hx (Ne.symm hxne) v (huK.step hu_adj hv.right) hv
    obtain ⟨vz, hvz, hvz_adj⟩ := hc'.nbr hsep (by omega) hx hzT
    intro v hv
    exact (Conn.adj hzT2 (havoid _ hvz) hvz_adj.symm).trans
      ((Conn.transfer havoid hvz).symm.trans (Conn.transfer havoid hv))
  refine ⟨x₂, Y, T2, z, hc2', hzY, ?_⟩
  apply Finset.card_lt_card
  have hsub : comp G T x₁ ⊆ comp G T2 z := by
    intro v hv
    exact mem_comp.mpr (claimB x₁ hx₁ hne21.symm v (mem_comp.mp hv))
  rw [Finset.ssubset_iff_of_subset hsub]
  exact ⟨z, mem_comp.mpr (Conn.refl hzT2), fun h => (mem_comp.mp h).right hzT⟩

/-- The end of the argument: Watkins-Mesner certificates for all vertices force `K_{d,d}`. -/
theorem endgame [Fintype V] {d : ℕ} (hsep : Sep G d) (hd : 4 ≤ d)
    (hdeg : ∀ x z, G.Adj x z → ∃ Y : Finset V, Y.card = d ∧ z ∈ Y ∧ ∀ y ∈ Y, G.Adj x y)
    (hedge : ∃ x z, G.Adj x z)
    (hWM : ∀ z X, X.card = d → (∀ x ∈ X, G.Adj z x) → ∃ T, Cert G d z X T) :
    Nonempty (G ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  by_cases hex : ∃ z X T x₁, Cert G d z X T ∧ x₁ ∈ X ∧ ∀ v, Conn G T x₁ v → v = x₁
  · obtain ⟨z, X, T, x₁, hc, hx₁, hs⟩ := hex
    exact singleton_case hsep hd hWM hc hx₁ hs
  · exfalso
    have hall : ∀ z X T, Cert G d z X T → ∀ x ∈ X, ∃ v, Conn G T x v ∧ v ≠ x := by
      intro z X T hc x hx
      by_contra h
      refine hex ⟨z, X, T, x, hc, hx, fun v hv => ?_⟩
      by_contra hne
      exact h ⟨v, hv, hne⟩
    have key : ∀ k, ∀ z X T x₁, Cert G d z X T → x₁ ∈ X →
        Fintype.card V - (comp G T x₁).card ≤ k → False := by
      intro k
      induction k with
      | zero =>
        intro z X T x₁ hc hx₁ hk
        obtain ⟨z', X', T', x', -, -, hlt⟩ := grow hsep hd hdeg hWM hall hc hx₁
        have h1 := Finset.card_le_univ (comp G T' x')
        omega
      | succ k ih =>
        intro z X T x₁ hc hx₁ hk
        obtain ⟨z', X', T', x', hc', hx', hlt⟩ := grow hsep hd hdeg hWM hall hc hx₁
        have h1 := Finset.card_le_univ (comp G T' x')
        exact ih z' X' T' x' hc' hx' (by omega)
    obtain ⟨x, z, hxz⟩ := hedge
    obtain ⟨Y, hYc, hzY, hYadj⟩ := hdeg x z hxz
    obtain ⟨T, hc⟩ := hWM x Y hYc hYadj
    exact key _ x Y T z hc hzY le_rfl

end Endgame2

end Wheel2602

namespace Wheel2602

section Paths

variable {W : Type} {H : SimpleGraph W}

/-- `l` is the vertex list of a path of `H` from `a` to `b`. -/
def PL (H : SimpleGraph W) (a b : W) (l : List W) : Prop :=
  l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain H.Adj ∧ l.Nodup

theorem PL.mem_left {a b : W} {l : List W} (h : PL H a b l) : a ∈ l :=
  List.mem_of_mem_head? (Option.mem_def.mpr h.1)

theorem PL.mem_right {a b : W} {l : List W} (h : PL H a b l) : b ∈ l :=
  List.mem_of_getLast? h.2.1

theorem PL.chain {a b : W} {l : List W} (h : PL H a b l) : l.IsChain H.Adj := h.2.2.1

theorem PL.nodup {a b : W} {l : List W} (h : PL H a b l) : l.Nodup := h.2.2.2

theorem PL.eq_cons {a b : W} {l : List W} (h : PL H a b l) : ∃ t, l = a :: t :=
  List.head?_eq_some_iff.mp h.1

theorem PL.eq_concat {a b : W} {l : List W} (h : PL H a b l) : ∃ s, l = s ++ [b] :=
  List.getLast?_eq_some_iff.mp h.2.1

theorem PL.single (a : W) : PL H a a [a] :=
  ⟨rfl, rfl, List.isChain_singleton a, List.nodup_singleton a⟩

theorem PL.eq_of_single {a b c : W} (h : PL H a b [c]) : a = c ∧ b = c := by
  obtain ⟨h1, h2, -, -⟩ := h
  simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem PL.cons {a b c : W} {l : List W} (h : PL H b c l) (hab : H.Adj a b) (ha : a ∉ l) :
    PL H a c (a :: l) := by
  obtain ⟨t, rfl⟩ := h.eq_cons
  refine ⟨rfl, ?_, ?_, List.nodup_cons.mpr ⟨ha, h.nodup⟩⟩
  · rw [List.getLast?_cons_cons]
    exact h.2.1
  · refine h.chain.cons ?_
    intro y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    exact hab

theorem PL.tail {a b y : W} {t : List W} (h : PL H a b (a :: y :: t)) :
    PL H y b (y :: t) ∧ H.Adj a y := by
  obtain ⟨-, h2, h3, h4⟩ := h
  rw [List.getLast?_cons_cons] at h2
  refine ⟨⟨rfl, h2, h3.tail, (List.nodup_cons.mp h4).2⟩, ?_⟩
  exact h3.rel_head? (by simp)

theorem PL.reverse {a b : W} {l : List W} (h : PL H a b l) : PL H b a l.reverse := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, List.nodup_reverse.mpr h4⟩
  · rw [List.head?_reverse]
    exact h2
  · rw [List.getLast?_reverse]
    exact h1
  · rw [List.isChain_reverse]
    exact h3.imp (fun _ _ hab => hab.symm)

theorem PL.append {a b c : W} {l₁ l₂ : List W} (h₁ : PL H a b l₁) (h₂ : PL H b c l₂)
    (hd : ∀ v ∈ l₁, v ∈ l₂ → v = b) : PL H a c (l₁ ++ l₂.tail) := by
  obtain ⟨t, rfl⟩ := h₂.eq_cons
  obtain ⟨s, rfl⟩ := h₁.eq_concat
  have hbt : b ∉ t := (List.nodup_cons.mp h₂.nodup).1
  rw [List.tail_cons]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h₁.1
    rw [List.append_assoc]
    rw [List.head?_append] at this ⊢
    cases hs : s.head? with
    | none =>
      rw [hs] at this
      simpa using this
    | some x =>
      rw [hs] at this
      simpa using this
  · cases t with
    | nil =>
      rw [List.append_nil]
      have h2 := h₂.2.1
      rw [List.getLast?_singleton] at h2
      rw [List.getLast?_concat]
      exact h2
    | cons y t' =>
      have h2 := h₂.2.1
      rw [List.getLast?_cons_cons] at h2
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y t')]
      exact h2
  · refine h₁.chain.append h₂.chain.tail ?_
    intro x hx y hy
    rw [List.getLast?_concat] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    rw [← hx]
    exact h₂.chain.rel_head? hy
  · refine List.nodup_append.mpr ⟨h₁.nodup, (List.nodup_cons.mp h₂.nodup).2, ?_⟩
    intro v hv w hw hvw
    rw [← hvw] at hw
    have := hd v hv (List.mem_cons_of_mem _ hw)
    rw [this] at hw
    exact hbt hw

theorem PL.mem_append {a b c : W} {l₁ l₂ : List W} (h₁ : PL H a b l₁) (h₂ : PL H b c l₂)
    {v : W} : v ∈ l₁ ++ l₂.tail ↔ v ∈ l₁ ∨ v ∈ l₂ := by
  obtain ⟨t, rfl⟩ := h₂.eq_cons
  rw [List.tail_cons, List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · rw [h]
      exact Or.inl h₁.mem_right
    · exact Or.inr h

theorem PL.split {a b v : W} {l : List W} (h : PL H a b l) (hv : v ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ l₂.tail ∧ PL H a v l₁ ∧ PL H v b l₂ ∧ (∀ w ∈ l₁, w ∈ l₂ → w = v) ∧
      (∀ w ∈ l₁, w ∈ l) ∧ (∀ w ∈ l₂, w ∈ l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : s ++ v :: t = (s ++ [v]) ++ t := by simp
  have h4' := List.nodup_append.mp h4
  refine ⟨s ++ [v], v :: t, by simp, ⟨?_, List.getLast?_concat, ?_, ?_⟩,
    ⟨rfl, ?_, h3.right_of_append, h4'.2.1⟩, ?_, ?_, ?_⟩
  · rw [List.head?_append] at h1 ⊢
    cases hs : s.head? with
    | none =>
      rw [hs] at h1
      simpa using h1
    | some x =>
      rw [hs] at h1
      simpa using h1
  · rw [e1] at h3
    exact h3.left_of_append
  · rw [e1] at h4
    exact (List.nodup_append.mp h4).1
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v t)] at h2
    exact h2
  · intro w hw1 hw2
    rcases List.mem_append.mp hw1 with hw1 | hw1
    · exact absurd rfl (h4'.2.2 w hw1 w hw2)
    · exact List.mem_singleton.mp hw1
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_left _ hw
    · rw [List.mem_singleton.mp hw]
      exact List.mem_append_right _ (List.mem_cons_self)
  · intro w hw
    exact List.mem_append_right _ hw

theorem PL.dropLast {a b : W} {l : List W} (h : PL H a b l) (hlen : 2 ≤ l.length) :
    ∃ q, PL H a q l.dropLast ∧ H.Adj q b ∧ l = l.dropLast ++ [b] ∧ b ∉ l.dropLast := by
  obtain ⟨s, rfl⟩ := h.eq_concat
  obtain ⟨h1, -, h3, h4⟩ := h
  rw [List.dropLast_concat]
  have hs : s ≠ [] := by
    intro hs
    rw [hs] at hlen
    simp at hlen
  obtain ⟨s', q, rfl⟩ : ∃ s' q, s = s' ++ [q] := by
    rcases List.eq_nil_or_concat s with h | ⟨s', q, h⟩
    · exact absurd h hs
    · exact ⟨s', q, by rw [h, List.concat_eq_append]⟩
  have h4' := List.nodup_append.mp h4
  refine ⟨q, ⟨?_, List.getLast?_concat, h3.left_of_append, h4'.1⟩, ?_, rfl, ?_⟩
  · rw [List.head?_append] at h1
    cases hs2 : (s' ++ [q]).head? with
    | none =>
      rw [List.head?_eq_none_iff] at hs2
      exact absurd hs2 hs
    | some x =>
      rw [hs2] at h1
      simpa using h1
  · have := (List.isChain_append.mp h3).2.2
    exact this q List.getLast?_concat b (by simp)
  · intro hb
    exact h4'.2.2 b hb b (List.mem_singleton_self b) rfl

theorem PL.conn {T : Finset W} : ∀ {l : List W} {a b : W}, PL H a b l → (∀ v ∈ l, v ∉ T) →
    Conn H T a b
  | [], a, b, h, _ => by
    have := h.1
    simp at this
  | [x], a, b, h, hT => by
    obtain ⟨rfl, rfl⟩ := h.eq_of_single
    exact Conn.refl (hT _ (List.mem_singleton_self _))
  | x :: y :: t, a, b, h, hT => by
    obtain ⟨t', ht'⟩ := h.eq_cons
    have hxa : x = a := (List.cons.inj ht').1
    subst hxa
    obtain ⟨h', hadj⟩ := h.tail
    have ih := PL.conn h' (fun v hv => hT v (List.mem_cons_of_mem _ hv))
    exact (Conn.adj (hT _ List.mem_cons_self) (hT _ (List.mem_cons_of_mem _ List.mem_cons_self))
      hadj).trans ih

theorem PL.of_conn {T : Finset W} {a b : W} (h : Conn H T a b) :
    ∃ l, PL H a b l ∧ ∀ v ∈ l, v ∉ T := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil =>
    refine ⟨[_], PL.single _, fun v hv => ?_⟩
    rw [List.mem_singleton.mp hv]
    exact hp _ (by simp)
  | @cons a m c hadj p ih =>
    obtain ⟨l, hl, hlT⟩ := ih (fun v hv => hp v (by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hv))
    by_cases ha : a ∈ l
    · obtain ⟨l₁, l₂, -, -, h2, -, -, hsub⟩ := hl.split ha
      exact ⟨l₂, h2, fun v hv => hlT v (hsub v hv)⟩
    · refine ⟨a :: l, hl.cons hadj ha, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with hv | hv
      · rw [hv]
        exact hp a (by simp)
      · exact hlT v hv

/-- `l` is the vertex list of a cycle of `H`. -/
def IsCyc (H : SimpleGraph W) (l : List W) : Prop :=
  ∃ a b, PL H a b l ∧ H.Adj b a ∧ 3 ≤ l.length

theorem IsCyc.nodup {l : List W} (h : IsCyc H l) : l.Nodup := by
  obtain ⟨a, b, h1, -, -⟩ := h
  exact h1.nodup

end Paths

end Wheel2602

namespace Wheel2602

section Circular

variable {W : Type} {H : SimpleGraph W}

/-- An abstract cyclic vertex list: forward distances and forward arcs. -/
structure Circ (H : SimpleGraph W) where
  mem : W → Prop
  len : ℕ
  fd : W → W → ℕ
  arc : W → W → List W
  fd_self : ∀ a, mem a → fd a a = 0
  fd_lt : ∀ a b, mem a → mem b → fd a b < len
  fd_pos : ∀ a b, mem a → mem b → a ≠ b → 0 < fd a b
  fd_add : ∀ a b e, mem a → mem b → mem e →
    fd a b + fd b e = fd a e ∨ fd a b + fd b e = fd a e + len
  mem_arc : ∀ a b, mem a → mem b → ∀ v, v ∈ arc a b ↔ mem v ∧ fd a v ≤ fd a b
  pl_arc : ∀ a b, mem a → mem b → PL H a b (arc a b)

/-- The same cyclic list read backwards. -/
def Circ.rev (C : Circ H) : Circ H where
  mem := C.mem
  len := C.len
  fd := fun a b => C.fd b a
  arc := fun a b => (C.arc b a).reverse
  fd_self := C.fd_self
  fd_lt := fun a b ha hb => C.fd_lt b a hb ha
  fd_pos := fun a b ha hb hab => C.fd_pos b a hb ha (Ne.symm hab)
  fd_add := fun a b e ha hb he => by
    rcases C.fd_add e b a he hb ha with h | h
    · left
      omega
    · right
      omega
  mem_arc := fun a b ha hb v => by
    rw [List.mem_reverse, C.mem_arc b a hb ha]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have h1 := C.fd_add b v a hb hv ha
      have h2 := C.fd_lt v a hv ha
      omega
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have h1 := C.fd_add b v a hb hv ha
      have h2 := C.fd_lt b v hb hv
      omega
  pl_arc := fun a b ha hb => (C.pl_arc b a hb ha).reverse

theorem Circ.fd_inj (C : Circ H) {a b e : W} (ha : C.mem a) (hb : C.mem b) (he : C.mem e)
    (h : C.fd a b = C.fd a e) : b = e := by
  by_contra hne
  have h1 := C.fd_add a b e ha hb he
  have h2 := C.fd_pos b e hb he hne
  have h3 := C.fd_lt b e hb he
  omega

theorem Circ.fd_sum (C : Circ H) {a b : W} (ha : C.mem a) (hb : C.mem b) (hne : a ≠ b) :
    C.fd a b + C.fd b a = C.len := by
  have h1 := C.fd_add a b a ha hb ha
  have h2 := C.fd_self a ha
  have h3 := C.fd_pos a b ha hb hne
  omega

/-- Membership in a forward arc, in the coordinates of a base point, without wrap. -/
theorem Circ.mem_arc_q (C : Circ H) {sp a b : W} (hsp : C.mem sp) (ha : C.mem a) (hb : C.mem b)
    (hab : C.fd sp a ≤ C.fd sp b) (v : W) :
    v ∈ C.arc a b ↔ C.mem v ∧ C.fd sp a ≤ C.fd sp v ∧ C.fd sp v ≤ C.fd sp b := by
  rw [C.mem_arc a b ha hb]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    have h1 := C.fd_add sp a v hsp ha hv
    have h2 := C.fd_add sp a b hsp ha hb
    have h3 := C.fd_lt a b ha hb
    have h4 := C.fd_lt sp b hsp hb
    have h5 := C.fd_lt sp v hsp hv
    omega
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    have h1 := C.fd_add sp a v hsp ha hv
    have h2 := C.fd_add sp a b hsp ha hb
    have h3 := C.fd_lt a b ha hb
    have h4 := C.fd_lt a v ha hv
    omega

/-- Membership in a forward arc that wraps past the base point. -/
theorem Circ.mem_arc_wrap (C : Circ H) {sp a b : W} (hsp : C.mem sp) (ha : C.mem a)
    (hb : C.mem b) (hba : C.fd sp b < C.fd sp a) (v : W) :
    v ∈ C.arc a b ↔ C.mem v ∧ (C.fd sp a ≤ C.fd sp v ∨ C.fd sp v ≤ C.fd sp b) := by
  rw [C.mem_arc a b ha hb]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    have h1 := C.fd_add sp a v hsp ha hv
    have h2 := C.fd_add sp a b hsp ha hb
    have h3 := C.fd_lt a b ha hb
    have h4 := C.fd_lt sp a hsp ha
    have h5 := C.fd_lt sp v hsp hv
    omega
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    have h1 := C.fd_add sp a v hsp ha hv
    have h2 := C.fd_add sp a b hsp ha hb
    have h3 := C.fd_lt a b ha hb
    have h4 := C.fd_lt a v ha hv
    have h5 := C.fd_lt sp a hsp ha
    have h6 := C.fd_lt sp v hsp hv
    omega

/-- The configuration around the vertex `x₀`: a cyclic list through the other vertices of `X`,
alternating with the separator `S`, and the class of `x₀`. -/
structure Ctx (H : SimpleGraph W) (k : ℕ) (X S : Finset W) (x₀ : W) (C : Circ H) : Prop where
  hk : 3 ≤ k
  hx₀ : x₀ ∈ X
  hx₀C : ¬ C.mem x₀
  hXC : ∀ x ∈ X, x ≠ x₀ → C.mem x
  hSC : ∀ s ∈ S, C.mem s
  hSX : ∀ s ∈ S, s ∉ X
  hS : S.card = k
  hX : X.card = k + 1
  alt : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∃ x ∈ X, C.mem x ∧ 0 < C.fd s x ∧ C.fd s x < C.fd s s'
  alt' : ∀ x ∈ X, ∀ x' ∈ X, C.mem x → C.mem x' → x ≠ x' →
    ∃ s ∈ S, 0 < C.fd x s ∧ C.fd x s < C.fd x x'
  hD : ∀ v, Conn H S x₀ v → ¬ C.mem v
  flex : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∃ I : List W, PL H s s' I ∧ x₀ ∈ I ∧
    ∀ v ∈ I, v ≠ s → v ≠ s' → Conn H S x₀ v

theorem Ctx.rev {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} (h : Ctx H k X S x₀ C) :
    Ctx H k X S x₀ C.rev where
  hk := h.hk
  hx₀ := h.hx₀
  hx₀C := h.hx₀C
  hXC := h.hXC
  hSC := h.hSC
  hSX := h.hSX
  hS := h.hS
  hX := h.hX
  alt := by
    intro s hs s' hs' hne
    obtain ⟨x, hx, hxm, h1, h2⟩ := h.alt s' hs' s hs (Ne.symm hne)
    refine ⟨x, hx, hxm, ?_, ?_⟩
    · have hxs : x ≠ s := fun e => h.hSX s hs (e ▸ hx)
      exact C.fd_pos x s hxm (h.hSC s hs) hxs
    · have h3 := C.fd_add s' x s (h.hSC s' hs') hxm (h.hSC s hs)
      have h4 := C.fd_lt x s hxm (h.hSC s hs)
      change C.fd x s < C.fd s' s
      omega
  alt' := by
    intro x hx x' hx' hxm hxm' hne
    obtain ⟨s, hs, h1, h2⟩ := h.alt' x' hx' x hx hxm' hxm (Ne.symm hne)
    refine ⟨s, hs, ?_, ?_⟩
    · have hsx : s ≠ x := fun e => h.hSX s hs (e ▸ hx)
      exact C.fd_pos s x (h.hSC s hs) hxm hsx
    · have h3 := C.fd_add x' s x hxm' (h.hSC s hs) hxm
      have h4 := C.fd_lt s x (h.hSC s hs) hxm
      change C.fd s x < C.fd x' x
      omega
  hD := h.hD
  flex := h.flex

/-- `sp` is the first vertex of `S` after `c`. -/
def IsNext (C : Circ H) (S : Finset W) (c sp : W) : Prop :=
  sp ∈ S ∧ ∀ s ∈ S, C.fd c sp ≤ C.fd c s

/-- `sm` is the last vertex of `S` before `c`. -/
def IsPrev (C : Circ H) (S : Finset W) (c sm : W) : Prop :=
  sm ∈ S ∧ ∀ s ∈ S, C.fd sm c ≤ C.fd s c

theorem frame_facts {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} (h : Ctx H k X S x₀ C)
    {c sp sm : W} (hc : c ∈ X) (hcx : c ≠ x₀) (hsp : IsNext C S c sp) (hsm : IsPrev C S c sm) :
    C.mem c ∧ C.mem sp ∧ C.mem sm ∧ sp ≠ sm ∧ C.fd sp sm < C.fd sp c ∧
      (∀ s ∈ S, C.fd sp s ≤ C.fd sp sm) ∧
      (∀ x ∈ X, x ≠ x₀ → x ≠ c → 0 < C.fd sp x ∧ C.fd sp x < C.fd sp sm) := by
  have hcm : C.mem c := h.hXC c hc hcx
  obtain ⟨hspS, hspmin⟩ := hsp
  obtain ⟨hsmS, hsmmin⟩ := hsm
  have hspm := h.hSC sp hspS
  have hsmm := h.hSC sm hsmS
  have hcS : ∀ s ∈ S, c ≠ s := fun s hs e => h.hSX s hs (e ▸ hc)
  have hcc := C.fd_self c hcm
  -- every `s ∈ S` lies between `sp` and `sm`, seen from `c`
  have hS2 : ∀ s ∈ S, C.fd c s ≤ C.fd c sm := by
    intro s hs
    have h1 := hsmmin s hs
    have h2 := C.fd_sum hcm (h.hSC s hs) (hcS s hs)
    have h3 := C.fd_sum hcm hsmm (hcS sm hsmS)
    omega
  have hne : sp ≠ sm := by
    intro e
    obtain ⟨s, hs, hssp⟩ := Finset.exists_mem_ne (by have := h.hS; have := h.hk; omega : 1 < S.card) sp
    have h1 := hspmin s hs
    have h2 := hS2 s hs
    rw [← e] at h2
    exact hssp (C.fd_inj hcm (h.hSC s hs) hspm (by omega))
  have hXpos : ∀ x ∈ X, x ≠ x₀ → x ≠ c → C.fd c sp < C.fd c x ∧ C.fd c x < C.fd c sm := by
    intro x hx hxx hxc
    have hxm := h.hXC x hx hxx
    have hxsp : x ≠ sp := fun e => h.hSX sp hspS (e ▸ hx)
    have hxsm : x ≠ sm := fun e => h.hSX sm hsmS (e ▸ hx)
    constructor
    · by_contra hlt
      have hne1 : C.fd c x ≠ C.fd c sp := fun e => hxsp (C.fd_inj hcm hxm hspm e)
      obtain ⟨s, hs, h1, h2⟩ := h.alt' c hc x hx hcm hxm (Ne.symm hxc)
      have h3 := hspmin s hs
      omega
    · by_contra hlt
      have hne1 : C.fd c x ≠ C.fd c sm := fun e => hxsm (C.fd_inj hcm hxm hsmm e)
      obtain ⟨s, hs, h1, h2⟩ := h.alt' x hx c hc hxm hcm hxc
      have h3 := hS2 s hs
      have h4 := C.fd_add c x s hcm hxm (h.hSC s hs)
      have h5 := C.fd_sum hcm hxm (Ne.symm hxc)
      omega
  -- change of base point from `c` to `sp`
  have hq : ∀ v, C.mem v → C.fd c sp ≤ C.fd c v → C.fd sp v + C.fd c sp = C.fd c v := by
    intro v hv hle
    have h1 := C.fd_add c sp v hcm hspm hv
    have h2 := C.fd_lt sp v hspm hv
    omega
  have hqc : C.fd sp c + C.fd c sp = C.len := by
    have h1 := C.fd_sum hcm hspm (hcS sp hspS)
    omega
  have hqsm := hq sm hsmm (hspmin sm hsmS)
  have hsmlt := C.fd_lt c sm hcm hsmm
  refine ⟨hcm, hspm, hsmm, hne, by omega, ?_, ?_⟩
  · intro s hs
    have h1 := hq s (h.hSC s hs) (hspmin s hs)
    have h2 := hS2 s hs
    omega
  · intro x hx hxx hxc
    obtain ⟨h1, h2⟩ := hXpos x hx hxx hxc
    have h3 := hq x (h.hXC x hx hxx) (by omega)
    omega

/-- A path from `c` to `e ∈ Y` that meets `Y` only in `e`. -/
def Leg (H : SimpleGraph W) (c : W) (Y : Finset W) (e : W) (l : List W) : Prop :=
  PL H c e l ∧ e ∈ Y ∧ ∀ v ∈ l, v ∈ Y → v = e

/-- A fan: paths from `c` to distinct vertices of `Y`, sharing only `c`. -/
structure Fan (H : SimpleGraph W) (c : W) (Y : Finset W) where
  ends : Finset W
  leg : W → List W
  hleg : ∀ e ∈ ends, Leg H c Y e (leg e)
  hdisj : ∀ e ∈ ends, ∀ e' ∈ ends, e ≠ e' → ∀ v ∈ leg e, v ∈ leg e' → v = c

theorem three_le_length {l : List W} {a b c : W} (ha : a ∈ l) (hb : b ∈ l)
    (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ l.length := by
  classical
  have h1 : ({a, b, c} : Finset W) ⊆ l.toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [List.mem_toFinset]
    rcases hv with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have h2 : ({a, b, c} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hbc
    · simp [hab, hac]
  have h3 := Finset.card_le_card h1
  have h4 := List.toFinset_card_le l
  omega

/-- A leg avoids the class of `x₀`, and so does everything on it. -/
theorem leg_avoid {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} (h : Ctx H k X S x₀ C)
    {c : W} (hcm : C.mem c) {Y : Finset W} (hSY : ∀ s ∈ S, s ∈ Y) (hYC : ∀ v ∈ Y, C.mem v)
    {e : W} {l : List W} (hl : Leg H c Y e l) : ∀ v ∈ l, ¬ Conn H S x₀ v := by
  intro v hv hconn
  obtain ⟨hpl, heY, hlY⟩ := hl
  by_cases hve : v = e
  · rw [hve] at hconn
    exact h.hD e hconn (hYC e heY)
  · obtain ⟨l₁, l₂, -, h1, h2, h3, hsub1, -⟩ := hpl.split hv
    have hav : ∀ w ∈ l₁, w ∉ S := by
      intro w hw hwS
      have hwe : w = e := hlY w (hsub1 w hw) (hSY w hwS)
      rw [hwe] at hw
      exact hve (h3 e hw h2.mem_right).symm
    exact h.hD c (hconn.trans (h1.conn hav).symm) hcm

end Circular

end Wheel2602

namespace Wheel2602

section Necessity

variable {W : Type} {H : SimpleGraph W}

/-- The frame of a vertex `c ≠ x₀` of `X`: its two neighbouring separator vertices and the part
`Y` of the cyclic list that is not strictly between them. -/
structure Frame (H : SimpleGraph W) (k : ℕ) (X S : Finset W) (x₀ : W) (C : Circ H)
    (c sp sm : W) (Y : Finset W) : Prop where
  ctx : Ctx H k X S x₀ C
  hc : c ∈ X
  hcx : c ≠ x₀
  hsp : IsNext C S c sp
  hsm : IsPrev C S c sm
  hY : ∀ v, v ∈ Y ↔ C.mem v ∧ C.fd sp v ≤ C.fd sp sm

theorem Frame.facts {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) :
    C.mem c ∧ C.mem sp ∧ C.mem sm ∧ sp ≠ sm ∧ C.fd sp sm < C.fd sp c ∧
      (∀ s ∈ S, C.fd sp s ≤ C.fd sp sm) ∧
      (∀ x ∈ X, x ≠ x₀ → x ≠ c → 0 < C.fd sp x ∧ C.fd sp x < C.fd sp sm) :=
  frame_facts F.ctx F.hc F.hcx F.hsp F.hsm

/-- In `Y`, the coordinates of the reversed frame are the complements. -/
theorem Frame.q_rev {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) {v : W} (hv : C.mem v) (hq : C.fd sp v ≤ C.fd sp sm) :
    C.fd v sm + C.fd sp v = C.fd sp sm := by
  obtain ⟨-, hspm, hsmm, -, -, -, -⟩ := F.facts
  have h1 := C.fd_add sp v sm hspm hv hsmm
  have h2 := C.fd_lt v sm hv hsmm
  omega

theorem Frame.rev {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) : Frame H k X S x₀ C.rev c sm sp Y where
  ctx := F.ctx.rev
  hc := F.hc
  hcx := F.hcx
  hsp := F.hsm
  hsm := F.hsp
  hY := by
    intro v
    obtain ⟨-, hspm, hsmm, -, -, -, -⟩ := F.facts
    rw [F.hY v]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have h1 := F.q_rev hv h
      change C.fd v sm ≤ C.fd sp sm
      omega
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have h0 : C.fd v sm ≤ C.fd sp sm := h
      have h1 := C.fd_add sp v sm hspm hv hsmm
      have h2 := C.fd_lt sp v hspm hv
      omega

/-- Two legs ending in a common closed segment give a cycle through `X`. -/
theorem ear {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l)
    {a b : W} {la lb : List W} (hla : Leg H c Y a la) (hlb : Leg H c Y b lb)
    (hdisj : ∀ v ∈ la, v ∈ lb → v = c) (hab : C.fd sp a < C.fd sp b)
    (hfree : ∀ x ∈ X, x ≠ x₀ → x ≠ c → C.fd sp x ≤ C.fd sp a ∨ C.fd sp b ≤ C.fd sp x) :
    False := by
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  have hSY : ∀ s ∈ S, s ∈ Y := fun s hs => (F.hY s).mpr ⟨F.ctx.hSC s hs, hSq s hs⟩
  have hYC : ∀ v ∈ Y, C.mem v := fun v hv => ((F.hY v).mp hv).1
  have av_a := leg_avoid F.ctx hcm hSY hYC hla
  have av_b := leg_avoid F.ctx hcm hSY hYC hlb
  obtain ⟨hpa, haY, hlaY⟩ := hla
  obtain ⟨hpb, hbY, hlbY⟩ := hlb
  have ham := hYC a haY
  have hbm := hYC b hbY
  have hbq := ((F.hY b).mp hbY).2
  have hP1 : PL H sp a (C.arc sp a) := C.pl_arc sp a hspm ham
  have hP2 : PL H a c la.reverse := hpa.reverse
  have hP4 : PL H b sm (C.arc b sm) := C.pl_arc b sm hbm hsmm
  obtain ⟨I, hI, hx₀I, hID⟩ := F.ctx.flex sm F.hsm.1 sp F.hsp.1 (Ne.symm hne)
  have hx₀sp : x₀ ≠ sp := fun e => F.ctx.hx₀C (e ▸ hspm)
  have hx₀sm : x₀ ≠ sm := fun e => F.ctx.hx₀C (e ▸ hsmm)
  have hIlen : 2 ≤ I.length := by
    have := three_le_length hI.mem_left hI.mem_right hx₀I (Ne.symm hne) (Ne.symm hx₀sm)
      (Ne.symm hx₀sp)
    omega
  obtain ⟨q', hP5, hq'sp, hIeq, hspnot⟩ := hI.dropLast hIlen
  have m1 : ∀ v, v ∈ C.arc sp a ↔ C.mem v ∧ C.fd sp v ≤ C.fd sp a :=
    fun v => C.mem_arc sp a hspm ham v
  have m4 : ∀ v, v ∈ C.arc b sm ↔ C.mem v ∧ C.fd sp b ≤ C.fd sp v ∧ C.fd sp v ≤ C.fd sp sm :=
    C.mem_arc_q hspm hbm hsmm hbq
  have m5 : ∀ v, v ∈ I.dropLast → v = sm ∨ Conn H S x₀ v := by
    intro v hv
    have hvI : v ∈ I := by
      rw [hIeq]
      exact List.mem_append_left _ hv
    by_cases h1 : v = sm
    · exact Or.inl h1
    · exact Or.inr (hID v hvI h1 (fun e => hspnot (e ▸ hv)))
  have h12 : PL H sp c (C.arc sp a ++ la.reverse.tail) := hP1.append hP2 (by
    intro v hv1 hv2
    rw [List.mem_reverse] at hv2
    have h1 := (m1 v).mp hv1
    exact hlaY v hv2 ((F.hY v).mpr ⟨h1.1, by omega⟩))
  have mem12 : ∀ v, v ∈ C.arc sp a ++ la.reverse.tail ↔ v ∈ C.arc sp a ∨ v ∈ la := by
    intro v
    rw [hP1.mem_append hP2, List.mem_reverse]
  have h123 : PL H sp b (C.arc sp a ++ la.reverse.tail ++ lb.tail) := h12.append hpb (by
    intro v hv1 hv2
    rcases (mem12 v).mp hv1 with h | h
    · exfalso
      have h1 := (m1 v).mp h
      have hvb := hlbY v hv2 ((F.hY v).mpr ⟨h1.1, by omega⟩)
      rw [hvb] at h1
      omega
    · exact hdisj v h hv2)
  have mem123 : ∀ v, v ∈ C.arc sp a ++ la.reverse.tail ++ lb.tail ↔
      (v ∈ C.arc sp a ∨ v ∈ la) ∨ v ∈ lb := by
    intro v
    rw [h12.mem_append hpb, mem12]
  have h1234 : PL H sp sm (C.arc sp a ++ la.reverse.tail ++ lb.tail ++ (C.arc b sm).tail) :=
    h123.append hP4 (by
      intro v hv1 hv2
      obtain ⟨hvm, hv2a, hv2b⟩ := (m4 v).mp hv2
      rcases (mem123 v).mp hv1 with (h | h) | h
      · exfalso
        have h1 := (m1 v).mp h
        omega
      · exfalso
        have hva := hlaY v h ((F.hY v).mpr ⟨hvm, hv2b⟩)
        rw [hva] at hv2a
        omega
      · exact hlbY v h ((F.hY v).mpr ⟨hvm, hv2b⟩))
  have mem1234 : ∀ v, v ∈ C.arc sp a ++ la.reverse.tail ++ lb.tail ++ (C.arc b sm).tail ↔
      ((v ∈ C.arc sp a ∨ v ∈ la) ∨ v ∈ lb) ∨ v ∈ C.arc b sm := by
    intro v
    rw [h123.mem_append hP4, mem123]
  have hfin : PL H sp q' (C.arc sp a ++ la.reverse.tail ++ lb.tail ++ (C.arc b sm).tail ++
      I.dropLast.tail) := h1234.append hP5 (by
    intro v hv1 hv2
    rcases m5 v hv2 with h5 | h5
    · exact h5
    · exfalso
      rcases (mem1234 v).mp hv1 with ((h | h) | h) | h
      · exact F.ctx.hD v h5 ((m1 v).mp h).1
      · exact av_a v h h5
      · exact av_b v h h5
      · exact F.ctx.hD v h5 ((m4 v).mp h).1)
  have memfin : ∀ v, v ∈ C.arc sp a ++ la.reverse.tail ++ lb.tail ++ (C.arc b sm).tail ++
      I.dropLast.tail ↔ (((v ∈ C.arc sp a ∨ v ∈ la) ∨ v ∈ lb) ∨ v ∈ C.arc b sm) ∨
        v ∈ I.dropLast := by
    intro v
    rw [h1234.mem_append hP5, mem1234]
  have hx₀in : x₀ ∈ I.dropLast := by
    rw [hIeq] at hx₀I
    rcases List.mem_append.mp hx₀I with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hx₀sp
  have hcin : c ∈ lb := hpb.mem_left
  apply hNC
  refine ⟨_, ⟨sp, q', hfin, hq'sp, ?_⟩, ?_⟩
  · have hspc : sp ≠ c := fun e => F.ctx.hSX sp F.hsp.1 (e ▸ F.hc)
    exact three_le_length hfin.mem_left ((memfin c).mpr (Or.inl (Or.inl (Or.inr hcin))))
      ((memfin x₀).mpr (Or.inr hx₀in)) hspc (Ne.symm hx₀sp) F.hcx
  · intro x hx
    rw [memfin]
    by_cases hxx : x = x₀
    · rw [hxx]
      exact Or.inr hx₀in
    · by_cases hxc : x = c
      · rw [hxc]
        exact Or.inl (Or.inl (Or.inr hcin))
      · obtain ⟨-, hxq⟩ := hXq x hx hxx hxc
        have hxm := F.ctx.hXC x hx hxx
        rcases hfree x hx hxx hxc with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl ((m1 x).mpr ⟨hxm, h⟩))))
        · exact Or.inl (Or.inr ((m4 x).mpr ⟨hxm, h, by omega⟩))

/-- The two-switch: a leg to a vertex `e` just before `s ∈ S` and a leg to `τ` beyond all
remaining vertices of `X` give a cycle through `X`. -/
theorem gen1 {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l)
    {e τ s : W} {le lτ : List W} (hle : Leg H c Y e le) (hlτ : Leg H c Y τ lτ)
    (hdisj : ∀ v ∈ le, v ∈ lτ → v = c) (hs : s ∈ S) (hes : C.fd sp e < C.fd sp s)
    (hsτ : C.fd sp s ≤ C.fd sp τ)
    (hcov : ∀ x ∈ X, x ≠ x₀ → x ≠ c →
      C.fd sp x ≤ C.fd sp e ∨ (C.fd sp s ≤ C.fd sp x ∧ C.fd sp x ≤ C.fd sp τ)) : False := by
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  have hSY : ∀ s ∈ S, s ∈ Y := fun s hs => (F.hY s).mpr ⟨F.ctx.hSC s hs, hSq s hs⟩
  have hYC : ∀ v ∈ Y, C.mem v := fun v hv => ((F.hY v).mp hv).1
  have av_e := leg_avoid F.ctx hcm hSY hYC hle
  have av_τ := leg_avoid F.ctx hcm hSY hYC hlτ
  obtain ⟨hpe, heY, hleY⟩ := hle
  obtain ⟨hpτ, hτY, hlτY⟩ := hlτ
  have hem := hYC e heY
  have hτm := hYC τ hτY
  have hτq := ((F.hY τ).mp hτY).2
  have hsmem := F.ctx.hSC s hs
  have hq0 := C.fd_self sp hspm
  have hssp : s ≠ sp := by
    intro e1
    rw [e1] at hes
    omega
  have hP1 : PL H sp e (C.arc sp e) := C.pl_arc sp e hspm hem
  have hP2 : PL H e c le.reverse := hpe.reverse
  have hP4 : PL H τ s (C.arc s τ).reverse := (C.pl_arc s τ hsmem hτm).reverse
  obtain ⟨I, hI, hx₀I, hID⟩ := F.ctx.flex s hs sp F.hsp.1 hssp
  have hx₀sp : x₀ ≠ sp := fun e1 => F.ctx.hx₀C (e1 ▸ hspm)
  have hx₀s : x₀ ≠ s := fun e1 => F.ctx.hx₀C (e1 ▸ hsmem)
  have hIlen : 2 ≤ I.length := by
    have := three_le_length hI.mem_left hI.mem_right hx₀I hssp (Ne.symm hx₀s) (Ne.symm hx₀sp)
    omega
  obtain ⟨q', hP5, hq'sp, hIeq, hspnot⟩ := hI.dropLast hIlen
  have m1 : ∀ v, v ∈ C.arc sp e ↔ C.mem v ∧ C.fd sp v ≤ C.fd sp e :=
    fun v => C.mem_arc sp e hspm hem v
  have m4 : ∀ v, v ∈ (C.arc s τ).reverse ↔
      C.mem v ∧ C.fd sp s ≤ C.fd sp v ∧ C.fd sp v ≤ C.fd sp τ := by
    intro v
    rw [List.mem_reverse]
    exact C.mem_arc_q hspm hsmem hτm hsτ v
  have m5 : ∀ v, v ∈ I.dropLast → v = s ∨ Conn H S x₀ v := by
    intro v hv
    have hvI : v ∈ I := by
      rw [hIeq]
      exact List.mem_append_left _ hv
    by_cases h1 : v = s
    · exact Or.inl h1
    · exact Or.inr (hID v hvI h1 (fun e1 => hspnot (e1 ▸ hv)))
  have h12 : PL H sp c (C.arc sp e ++ le.reverse.tail) := hP1.append hP2 (by
    intro v hv1 hv2
    rw [List.mem_reverse] at hv2
    have h1 := (m1 v).mp hv1
    exact hleY v hv2 ((F.hY v).mpr ⟨h1.1, by omega⟩))
  have mem12 : ∀ v, v ∈ C.arc sp e ++ le.reverse.tail ↔ v ∈ C.arc sp e ∨ v ∈ le := by
    intro v
    rw [hP1.mem_append hP2, List.mem_reverse]
  have h123 : PL H sp τ (C.arc sp e ++ le.reverse.tail ++ lτ.tail) := h12.append hpτ (by
    intro v hv1 hv2
    rcases (mem12 v).mp hv1 with h | h
    · exfalso
      have h1 := (m1 v).mp h
      have hvb := hlτY v hv2 ((F.hY v).mpr ⟨h1.1, by omega⟩)
      rw [hvb] at h1
      omega
    · exact hdisj v h hv2)
  have mem123 : ∀ v, v ∈ C.arc sp e ++ le.reverse.tail ++ lτ.tail ↔
      (v ∈ C.arc sp e ∨ v ∈ le) ∨ v ∈ lτ := by
    intro v
    rw [h12.mem_append hpτ, mem12]
  have h1234 : PL H sp s (C.arc sp e ++ le.reverse.tail ++ lτ.tail ++
      (C.arc s τ).reverse.tail) := h123.append hP4 (by
    intro v hv1 hv2
    obtain ⟨hvm, hv2a, hv2b⟩ := (m4 v).mp hv2
    rcases (mem123 v).mp hv1 with (h | h) | h
    · exfalso
      have h1 := (m1 v).mp h
      omega
    · exfalso
      have hva := hleY v h ((F.hY v).mpr ⟨hvm, by omega⟩)
      rw [hva] at hv2a
      omega
    · exact hlτY v h ((F.hY v).mpr ⟨hvm, by omega⟩))
  have mem1234 : ∀ v, v ∈ C.arc sp e ++ le.reverse.tail ++ lτ.tail ++
      (C.arc s τ).reverse.tail ↔
      ((v ∈ C.arc sp e ∨ v ∈ le) ∨ v ∈ lτ) ∨ v ∈ (C.arc s τ).reverse := by
    intro v
    rw [h123.mem_append hP4, mem123]
  have hfin : PL H sp q' (C.arc sp e ++ le.reverse.tail ++ lτ.tail ++
      (C.arc s τ).reverse.tail ++ I.dropLast.tail) := h1234.append hP5 (by
    intro v hv1 hv2
    rcases m5 v hv2 with h5 | h5
    · exact h5
    · exfalso
      rcases (mem1234 v).mp hv1 with ((h | h) | h) | h
      · exact F.ctx.hD v h5 ((m1 v).mp h).1
      · exact av_e v h h5
      · exact av_τ v h h5
      · exact F.ctx.hD v h5 ((m4 v).mp h).1)
  have memfin : ∀ v, v ∈ C.arc sp e ++ le.reverse.tail ++ lτ.tail ++
      (C.arc s τ).reverse.tail ++ I.dropLast.tail ↔
      (((v ∈ C.arc sp e ∨ v ∈ le) ∨ v ∈ lτ) ∨ v ∈ (C.arc s τ).reverse) ∨ v ∈ I.dropLast := by
    intro v
    rw [h1234.mem_append hP5, mem1234]
  have hx₀in : x₀ ∈ I.dropLast := by
    rw [hIeq] at hx₀I
    rcases List.mem_append.mp hx₀I with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hx₀sp
  have hcin : c ∈ lτ := hpτ.mem_left
  apply hNC
  refine ⟨_, ⟨sp, q', hfin, hq'sp, ?_⟩, ?_⟩
  · have hspc : sp ≠ c := fun e1 => F.ctx.hSX sp F.hsp.1 (e1 ▸ F.hc)
    exact three_le_length hfin.mem_left ((memfin c).mpr (Or.inl (Or.inl (Or.inr hcin))))
      ((memfin x₀).mpr (Or.inr hx₀in)) hspc (Ne.symm hx₀sp) F.hcx
  · intro x hx
    rw [memfin]
    by_cases hxx : x = x₀
    · rw [hxx]
      exact Or.inr hx₀in
    · by_cases hxc : x = c
      · rw [hxc]
        exact Or.inl (Or.inl (Or.inr hcin))
      · have hxm := F.ctx.hXC x hx hxx
        rcases hcov x hx hxx hxc with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl ((m1 x).mpr ⟨hxm, h⟩))))
        · exact Or.inl (Or.inr ((m4 x).mpr ⟨hxm, h.1, h.2⟩))

end Necessity

end Wheel2602

namespace Wheel2602

section Necessity2

variable {W : Type} {H : SimpleGraph W}

/-- Counting lemma: points of `E`, pairwise separated by points of `M` and each with a point of
`M` at or after it, are at most as many as the points of `M`. -/
theorem inj_count {E M : Finset W} (q : W → ℕ) (hq : ∀ e ∈ E, ∀ e' ∈ E, q e = q e' → e = e')
    (hE : ∀ e ∈ E, ∃ x ∈ M, q e ≤ q x)
    (hsep : ∀ e ∈ E, ∀ e' ∈ E, q e < q e' → ∃ y ∈ M, q e < q y ∧ q y < q e') :
    E.card ≤ M.card := by
  classical
  have hmin : ∀ e, ∃ x, e ∈ E → (x ∈ M ∧ q e ≤ q x ∧ ∀ y ∈ M, q e ≤ q y → q x ≤ q y) := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨x0, hx0, hx0q⟩ := hE e he
      have hne : (M.filter (fun x => q e ≤ q x)).Nonempty :=
        ⟨x0, Finset.mem_filter.mpr ⟨hx0, hx0q⟩⟩
      obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image _ q hne
      exact ⟨x, fun _ => ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2,
        fun y hy hy2 => hxmin y (Finset.mem_filter.mpr ⟨hy, hy2⟩)⟩⟩
    · exact ⟨e, fun h => absurd h he⟩
  choose f hf using hmin
  refine Finset.card_le_card_of_injOn f (fun e he => (hf e (Finset.mem_coe.mp he)).1) ?_
  intro e he0 e' he0' hfe
  have he : e ∈ E := Finset.mem_coe.mp he0
  have he' : e' ∈ E := Finset.mem_coe.mp he0'
  by_contra hne
  have hqne : q e ≠ q e' := fun h => hne (hq e he e' he' h)
  rcases Nat.lt_or_gt_of_ne hqne with hlt | hgt
  · obtain ⟨y, hy, h1, h2⟩ := hsep e he e' he' hlt
    have h3 := (hf e he).2.2 y hy (by omega)
    have h4 := (hf e' he').2.1
    rw [hfe] at h3
    omega
  · obtain ⟨y, hy, h1, h2⟩ := hsep e' he' e he hgt
    have h3 := (hf e' he').2.2 y hy (by omega)
    have h4 := (hf e he).2.1
    rw [← hfe] at h3
    omega

/-- Change of base point for forward distances. -/
theorem Circ.fd_base (C : Circ H) {sp a b : W} (hsp : C.mem sp) (ha : C.mem a) (hb : C.mem b) :
    (C.fd sp a ≤ C.fd sp b → C.fd a b + C.fd sp a = C.fd sp b) ∧
      (C.fd sp b < C.fd sp a → C.fd a b + C.fd sp a = C.fd sp b + C.len) := by
  have h1 := C.fd_add sp a b hsp ha hb
  have h2 := C.fd_lt a b ha hb
  have h3 := C.fd_lt sp b hsp hb
  constructor
  · intro h
    omega
  · intro h
    omega

/-- The first vertex after the start, along a path, that satisfies `P`. -/
theorem PL.first_hit (P : W → Prop) : ∀ {l : List W} {a b : W}, PL H a b l → P b → a ≠ b →
    ∃ d l₁ l₂, PL H a d l₁ ∧ PL H d b l₂ ∧ P d ∧ d ≠ a ∧ (∀ w ∈ l₁, w ∈ l) ∧
      (∀ w ∈ l₂, w ∈ l) ∧ (∀ w ∈ l₁, w ∈ l₂ → w = d) ∧ (∀ w ∈ l₁, w ≠ a → w ≠ d → ¬ P w)
  | [], a, b, h, _, _ => by
    have := h.1
    simp at this
  | [x], a, b, h, _, hab => by
    obtain ⟨rfl, rfl⟩ := h.eq_of_single
    exact absurd rfl hab
  | x :: y :: t, a, b, h, hPb, hab => by
    obtain ⟨t', ht'⟩ := h.eq_cons
    have hxa : x = a := (List.cons.inj ht').1
    subst hxa
    obtain ⟨h', hadj⟩ := h.tail
    have hnd := h.nodup
    have hxnot : x ∉ y :: t := (List.nodup_cons.mp hnd).1
    have hxy : x ≠ y := fun e => hxnot (e ▸ List.mem_cons_self)
    by_cases hPy : P y
    · refine ⟨y, [x, y], y :: t, (PL.single y).cons hadj (by simpa using hxy), h', hPy,
        Ne.symm hxy, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]
          exact List.mem_cons_self
        · rw [List.mem_singleton.mp hw]
          exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro w hw
        exact List.mem_cons_of_mem _ hw
      · intro w hw1 hw2
        rcases List.mem_cons.mp hw1 with hw | hw
        · rw [hw] at hw2
          exact absurd hw2 hxnot
        · exact List.mem_singleton.mp hw
      · intro w hw hwa hwd
        rcases List.mem_cons.mp hw with hw | hw
        · exact absurd hw hwa
        · exact absurd (List.mem_singleton.mp hw) hwd
    · have hyb : y ≠ b := fun e => hPy (e ▸ hPb)
      obtain ⟨d, l₁, l₂, h1, h2, hPd, hdy, hs1, hs2, hd12, hint⟩ := PL.first_hit P h' hPb hyb
      have hxl₁ : x ∉ l₁ := fun hx => hxnot (hs1 x hx)
      refine ⟨d, x :: l₁, l₂, h1.cons hadj hxl₁, h2, hPd, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        rw [e] at h1
        exact hxl₁ h1.mem_right
      · intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs1 w hw)
      · intro w hw
        exact List.mem_cons_of_mem _ (hs2 w hw)
      · intro w hw1 hw2
        rcases List.mem_cons.mp hw1 with hw | hw
        · rw [hw] at hw2
          exact absurd (hs2 x hw2) hxnot
        · exact hd12 w hw hw2
      · intro w hw hwa hwd
        rcases List.mem_cons.mp hw with hw | hw
        · exact absurd hw hwa
        · by_cases hwy : w = y
          · rw [hwy]
            exact hPy
          · exact hint w hw hwy hwd

/-- Every vertex of `X` other than `x₀` has a frame. -/
theorem exists_frame {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} (h : Ctx H k X S x₀ C)
    {c : W} (hc : c ∈ X) (hcx : c ≠ x₀) : ∃ sp sm Y, Frame H k X S x₀ C c sp sm Y := by
  classical
  have hSne : S.Nonempty := by
    apply Finset.card_pos.mp
    have := h.hS
    have := h.hk
    omega
  obtain ⟨sp, hsp, hspmin⟩ := Finset.exists_min_image S (fun s => C.fd c s) hSne
  obtain ⟨sm, hsm, hsmmin⟩ := Finset.exists_min_image S (fun s => C.fd s c) hSne
  refine ⟨sp, sm, (C.arc sp sm).toFinset, h, hc, hcx, ⟨hsp, hspmin⟩, ⟨hsm, hsmmin⟩, ?_⟩
  intro v
  rw [List.mem_toFinset]
  exact C.mem_arc sp sm (h.hSC sp hsp) (h.hSC sm hsm) v

/-- A fan of `k` legs has an end in every closed segment of the frame. -/
theorem seg_end {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l)
    (Φ : Fan H c Y) (hΦ : Φ.ends.card = k) (t : ℕ) :
    ∃ e ∈ Φ.ends, ∀ x ∈ X, x ≠ x₀ → x ≠ c →
      (C.fd sp x < t → C.fd sp x < C.fd sp e) ∧ (t < C.fd sp x → C.fd sp e < C.fd sp x) := by
  classical
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  have hYC : ∀ v ∈ Y, C.mem v := fun v hv => ((F.hY v).mp hv).1
  have hendm : ∀ e ∈ Φ.ends, C.mem e := fun e he => hYC e (Φ.hleg e he).2.1
  have hsepE : ∀ e ∈ Φ.ends, ∀ e' ∈ Φ.ends, C.fd sp e < C.fd sp e' →
      ∃ y ∈ X, y ≠ x₀ ∧ y ≠ c ∧ C.fd sp e < C.fd sp y ∧ C.fd sp y < C.fd sp e' := by
    intro e he e' he' hlt
    by_contra hno
    have hee' : e ≠ e' := by
      intro h
      rw [h] at hlt
      omega
    refine ear F hNC (Φ.hleg e he) (Φ.hleg e' he') (Φ.hdisj e he e' he' hee') hlt ?_
    intro x hx hxx hxc
    by_contra hcon
    exact hno ⟨x, hx, hxx, hxc, by omega, by omega⟩
  have c1 : (Φ.ends.filter (fun e => ∃ x ∈ X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ C.fd sp x < t),
      C.fd sp e ≤ C.fd sp x)).card ≤
      (X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ C.fd sp x < t)).card := by
    refine inj_count (fun v => C.fd sp v) ?_ ?_ ?_
    · intro e he e' he' heq
      exact C.fd_inj hspm (hendm e (Finset.mem_filter.mp he).1)
        (hendm e' (Finset.mem_filter.mp he').1) heq
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e he e' he' hlt
      obtain ⟨y, hy, hyx, hyc, h1, h2⟩ :=
        hsepE e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 hlt
      obtain ⟨x, hx, hxq⟩ := (Finset.mem_filter.mp he').2
      have hx' := (Finset.mem_filter.mp hx).2.2.2
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyx, hyc, by omega⟩, h1, h2⟩
  have c2 : (Φ.ends.filter (fun e => ∃ x ∈ X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ t < C.fd sp x),
      C.fd sp x ≤ C.fd sp e)).card ≤
      (X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ t < C.fd sp x)).card := by
    refine inj_count (fun v => C.len - C.fd sp v) ?_ ?_ ?_
    · intro e he e' he' heq
      have hem := hendm e (Finset.mem_filter.mp he).1
      have hem' := hendm e' (Finset.mem_filter.mp he').1
      have h1 := C.fd_lt sp e hspm hem
      have h2 := C.fd_lt sp e' hspm hem'
      have heq' : C.len - C.fd sp e = C.len - C.fd sp e' := heq
      exact C.fd_inj hspm hem hem' (by omega)
    · intro e he
      obtain ⟨x, hx, hxq⟩ := (Finset.mem_filter.mp he).2
      refine ⟨x, hx, ?_⟩
      omega
    · intro e he e' he' hlt
      have hem := hendm e (Finset.mem_filter.mp he).1
      have hem' := hendm e' (Finset.mem_filter.mp he').1
      have b1 := C.fd_lt sp e hspm hem
      have b2 := C.fd_lt sp e' hspm hem'
      have hlt' : C.len - C.fd sp e < C.len - C.fd sp e' := hlt
      obtain ⟨y, hy, hyx, hyc, h1, h2⟩ :=
        hsepE e' (Finset.mem_filter.mp he').1 e (Finset.mem_filter.mp he).1 (by omega)
      obtain ⟨x, hx, hxq⟩ := (Finset.mem_filter.mp he').2
      have hx' := (Finset.mem_filter.mp hx).2.2.2
      refine ⟨y, Finset.mem_filter.mpr ⟨hy, hyx, hyc, by omega⟩, ?_, ?_⟩
      · omega
      · omega
  have c3 : (X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ C.fd sp x < t)).card +
      (X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ t < C.fd sp x)).card ≤ k - 1 := by
    have hdisj : Disjoint (X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ C.fd sp x < t))
        (X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ t < C.fd sp x)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have a1 := (Finset.mem_filter.mp h1).2.2.2
      have a2 := (Finset.mem_filter.mp h2).2.2.2
      omega
    have hsub : X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ C.fd sp x < t) ∪
        X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ t < C.fd sp x) ⊆ (X.erase x₀).erase c := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have a := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨a.2.2.1, Finset.mem_erase.mpr ⟨a.2.1, a.1⟩⟩
      · have a := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨a.2.2.1, Finset.mem_erase.mpr ⟨a.2.1, a.1⟩⟩
    have hcard : ((X.erase x₀).erase c).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨F.hcx, F.hc⟩),
        Finset.card_erase_of_mem F.ctx.hx₀, F.ctx.hX]
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    omega
  by_contra hno
  have hcover : Φ.ends ⊆
      Φ.ends.filter (fun e => ∃ x ∈ X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ C.fd sp x < t),
        C.fd sp e ≤ C.fd sp x) ∪
      Φ.ends.filter (fun e => ∃ x ∈ X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ t < C.fd sp x),
        C.fd sp x ≤ C.fd sp e) := by
    intro e he
    by_contra hnot
    apply hno
    refine ⟨e, he, fun x hx hxx hxc => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · by_contra h2
      exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨he, x, Finset.mem_filter.mpr ⟨hx, hxx, hxc, h1⟩, by omega⟩))
    · by_contra h2
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨he, x, Finset.mem_filter.mpr ⟨hx, hxx, hxc, h1⟩, by omega⟩))
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le
    (Φ.ends.filter (fun e => ∃ x ∈ X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ C.fd sp x < t),
      C.fd sp e ≤ C.fd sp x))
    (Φ.ends.filter (fun e => ∃ x ∈ X.filter (fun x => x ≠ x₀ ∧ x ≠ c ∧ t < C.fd sp x),
      C.fd sp x ≤ C.fd sp e))
  have hk := F.ctx.hk
  omega

end Necessity2

end Wheel2602

namespace Wheel2602

section Necessity3

variable {W : Type} {H : SimpleGraph W}

theorem PL.self_eq {a : W} {l : List W} (h : PL H a a l) : ∀ v ∈ l, v = a := by
  obtain ⟨t, rfl⟩ := h.eq_cons
  cases t with
  | nil =>
    intro v hv
    exact List.mem_singleton.mp hv
  | cons y t' =>
    exfalso
    have h2 := h.2.1
    rw [List.getLast?_cons_cons] at h2
    exact (List.nodup_cons.mp h.nodup).1 (List.mem_of_getLast? h2)

/-- In a fan of `k` legs, every separator vertex other than the two neighbours of `c` is an
end. -/
theorem mid_end {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l)
    (Φ : Fan H c Y) (hΦ : Φ.ends.card = k) {s : W} (hs : s ∈ S) (hssp : s ≠ sp)
    (hssm : s ≠ sm) : s ∈ Φ.ends := by
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  have hYC : ∀ v ∈ Y, C.mem v := fun v hv => ((F.hY v).mp hv).1
  have hendm : ∀ e ∈ Φ.ends, C.mem e := fun e he => hYC e (Φ.hleg e he).2.1
  have hendq : ∀ e ∈ Φ.ends, C.fd sp e ≤ C.fd sp sm :=
    fun e he => ((F.hY e).mp (Φ.hleg e he).2.1).2
  have hsmem := F.ctx.hSC s hs
  have hsq := hSq s hs
  have hq0 := C.fd_self sp hspm
  have hℓlt := C.fd_lt sp sm hspm hsmm
  have hqs_lt : C.fd sp s < C.fd sp sm := by
    have hne' : C.fd sp s ≠ C.fd sp sm := fun e => hssm (C.fd_inj hspm hsmem hsmm e)
    omega
  obtain ⟨e, he, hprop⟩ := seg_end F hNC Φ hΦ (C.fd sp s)
  by_contra hns
  have hes : e ≠ s := by
    intro h
    rw [h] at he
    exact hns he
  have hem := hendm e he
  have hqne : C.fd sp e ≠ C.fd sp s := fun h => hes (C.fd_inj hspm hem hsmem h)
  obtain ⟨x1, hx1, hx1m, h11, h12⟩ := F.ctx.alt s hs sm F.hsm.1 hssm
  obtain ⟨x2, hx2, hx2m, h21, h22⟩ := F.ctx.alt sp F.hsp.1 s hs (Ne.symm hssp)
  have hx1x₀ : x1 ≠ x₀ := by
    intro e1
    rw [e1] at hx1m
    exact F.ctx.hx₀C hx1m
  have hx2x₀ : x2 ≠ x₀ := by
    intro e1
    rw [e1] at hx2m
    exact F.ctx.hx₀C hx2m
  have hx1q : C.fd sp s < C.fd sp x1 ∧ C.fd sp x1 < C.fd sp sm := by
    have a1 := C.fd_base hspm hsmem hx1m
    have a2 := C.fd_base hspm hsmem hsmm
    have a4 := C.fd_lt sp x1 hspm hx1m
    omega
  have hx1c : x1 ≠ c := by
    intro e1
    rw [e1] at hx1q
    omega
  have hx2c : x2 ≠ c := by
    intro e1
    rw [e1] at h22
    omega
  have hxne : ∀ x ∈ X, x ≠ x₀ → C.fd sp x ≠ C.fd sp s := by
    intro x hx hxx h
    have hxs' : x = s := C.fd_inj hspm (F.ctx.hXC x hx hxx) hsmem h
    rw [hxs'] at hx
    exact F.ctx.hSX s hs hx
  rcases Nat.lt_or_gt_of_ne hqne with hlt | hgt
  · obtain ⟨τ, hτ, hτprop⟩ := seg_end F hNC Φ hΦ (C.fd sp sm)
    have hτx1 := (hτprop x1 hx1 hx1x₀ hx1c).1 hx1q.2
    have heτ : e ≠ τ := by
      intro h
      rw [h] at hlt
      omega
    refine gen1 F hNC (Φ.hleg e he) (Φ.hleg τ hτ) (Φ.hdisj e he τ hτ heτ) hs hlt (by omega) ?_
    intro x hx hxx hxc
    obtain ⟨hxpos, hxlt⟩ := hXq x hx hxx hxc
    have p1 := hprop x hx hxx hxc
    have p2 := (hτprop x hx hxx hxc).1 hxlt
    have p3 := hxne x hx hxx
    by_cases hxs : C.fd sp x < C.fd sp s
    · left
      have := p1.1 hxs
      omega
    · right
      omega
  · obtain ⟨σ, hσ, hσprop⟩ := seg_end F hNC Φ hΦ 0
    have hσx2 := (hσprop x2 hx2 hx2x₀ hx2c).2 h21
    have heσ : e ≠ σ := by
      intro h
      rw [h] at hgt
      omega
    have hσm := hendm σ hσ
    have r_e := F.q_rev hem (hendq e he)
    have r_s := F.q_rev hsmem hsq
    have r_σ := F.q_rev hσm (hendq σ hσ)
    refine gen1 F.rev hNC (Φ.hleg e he) (Φ.hleg σ hσ) (Φ.hdisj e he σ hσ heσ) hs
      (show C.fd e sm < C.fd s sm by omega) (show C.fd s sm ≤ C.fd σ sm by omega) ?_
    intro x hx hxx hxc
    obtain ⟨hxpos, hxlt⟩ := hXq x hx hxx hxc
    have hxm := F.ctx.hXC x hx hxx
    have r_x := F.q_rev hxm (by omega)
    have p1 := hprop x hx hxx hxc
    have p2 := (hσprop x hx hxx hxc).2 hxpos
    have p3 := hxne x hx hxx
    show C.fd x sm ≤ C.fd e sm ∨ (C.fd s sm ≤ C.fd x sm ∧ C.fd x sm ≤ C.fd σ sm)
    by_cases hxs : C.fd sp s < C.fd sp x
    · left
      have := p1.2 hxs
      omega
    · right
      omega

/-- A vertex of `Y` outside `S` shares a closed segment with a vertex of `S`. -/
theorem seg_cases {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (F : Frame H k X S x₀ C c sp sm Y) {w : W} (hwY : w ∈ Y) (hwS : w ∉ S) :
    (∃ s ∈ S, C.fd sp w < C.fd sp s ∧ ∀ x ∈ X, x ≠ x₀ → x ≠ c →
        C.fd sp x ≤ C.fd sp w ∨ C.fd sp s < C.fd sp x) ∨
    (∃ s ∈ S, C.fd sp s < C.fd sp w ∧ ∀ x ∈ X, x ≠ x₀ → x ≠ c →
        C.fd sp x < C.fd sp s ∨ C.fd sp w ≤ C.fd sp x) := by
  classical
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  obtain ⟨hwm, hwq⟩ := (F.hY w).mp hwY
  have hq0 := C.fd_self sp hspm
  have hwsp : w ≠ sp := by
    intro e
    rw [e] at hwS
    exact hwS F.hsp.1
  have hwsm : w ≠ sm := by
    intro e
    rw [e] at hwS
    exact hwS F.hsm.1
  have hwpos := C.fd_pos sp w hspm hwm (Ne.symm hwsp)
  have hwlt : C.fd sp w < C.fd sp sm := by
    have : C.fd sp w ≠ C.fd sp sm := fun e => hwsm (C.fd_inj hspm hwm hsmm e)
    omega
  have hAne : (S.filter (fun s => C.fd sp w < C.fd sp s)).Nonempty :=
    ⟨sm, Finset.mem_filter.mpr ⟨F.hsm.1, hwlt⟩⟩
  have hBne : (S.filter (fun s => C.fd sp s < C.fd sp w)).Nonempty :=
    ⟨sp, Finset.mem_filter.mpr ⟨F.hsp.1, by omega⟩⟩
  obtain ⟨sb, hsb, hsbmin⟩ := Finset.exists_min_image _ (fun s => C.fd sp s) hAne
  obtain ⟨sa, hsa, hsamax⟩ := Finset.exists_max_image _ (fun s => C.fd sp s) hBne
  have hsb' := Finset.mem_filter.mp hsb
  have hsa' := Finset.mem_filter.mp hsa
  by_cases hA : ∀ x ∈ X, x ≠ x₀ → x ≠ c → C.fd sp x ≤ C.fd sp w ∨ C.fd sp sb < C.fd sp x
  · exact Or.inl ⟨sb, hsb'.1, hsb'.2, hA⟩
  · right
    refine ⟨sa, hsa'.1, hsa'.2, ?_⟩
    have hx1 : ∃ x1 ∈ X, x1 ≠ x₀ ∧ x1 ≠ c ∧ C.fd sp w < C.fd sp x1 ∧
        C.fd sp x1 ≤ C.fd sp sb := by
      by_contra hno
      apply hA
      intro x hx hxx hxc
      by_contra hcon
      exact hno ⟨x, hx, hxx, hxc, by omega, by omega⟩
    obtain ⟨x1, hx1, hx1x, hx1c, h1a, h1b⟩ := hx1
    intro x2 hx2 hx2x hx2c
    by_contra hcon
    have hx1m := F.ctx.hXC x1 hx1 hx1x
    have hx2m := F.ctx.hXC x2 hx2 hx2x
    have hx12 : x2 ≠ x1 := by
      intro e
      rw [e] at hcon
      omega
    obtain ⟨s, hs, hs1, hs2⟩ := F.ctx.alt' x2 hx2 x1 hx1 hx2m hx1m hx12
    have hsm' := F.ctx.hSC s hs
    have b1 := C.fd_base hspm hx2m hsm'
    have b2 := C.fd_base hspm hx2m hx1m
    have b3 := C.fd_lt sp s hspm hsm'
    have b4 := C.fd_lt sp x1 hspm hx1m
    have hsq : C.fd sp x2 < C.fd sp s ∧ C.fd sp s < C.fd sp x1 := by omega
    have hsw : C.fd sp s ≠ C.fd sp w := by
      intro e
      have hsw' : s = w := C.fd_inj hspm hsm' hwm e
      rw [hsw'] at hs
      exact hwS hs
    rcases Nat.lt_or_gt_of_ne hsw with h | h
    · have := hsamax s (Finset.mem_filter.mpr ⟨hs, h⟩)
      omega
    · have := hsbmin s (Finset.mem_filter.mpr ⟨hs, h⟩)
      omega

end Necessity3

end Wheel2602

namespace Wheel2602

section Necessity4

variable {W : Type} {H : SimpleGraph W}

/-- A leg ending in the first closed segment, but not in its separator vertex, is impossible. -/
theorem sp_case {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (hfan : ∀ (c : W) (Y : Finset W), c ∉ Y → k ≤ Y.card → ∃ Φ : Fan H c Y, Φ.ends.card = k)
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l)
    {e : W} {le : List W} (hle : Leg H c Y e le) (heS : e ∉ S)
    (hfirst : ∀ x ∈ X, x ≠ x₀ → x ≠ c → C.fd sp e ≤ C.fd sp x) : False := by
  classical
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  have hSY : ∀ s ∈ S, s ∈ Y := fun s hs => (F.hY s).mpr ⟨F.ctx.hSC s hs, hSq s hs⟩
  have hYC : ∀ v ∈ Y, C.mem v := fun v hv => ((F.hY v).mp hv).1
  have av_e := leg_avoid F.ctx hcm hSY hYC hle
  obtain ⟨hpe, heY, hleY⟩ := hle
  obtain ⟨hem, heq⟩ := (F.hY e).mp heY
  have hq0 := C.fd_self sp hspm
  have hesp : e ≠ sp := by
    intro h
    rw [h] at heS
    exact heS F.hsp.1
  have hepos := C.fd_pos sp e hspm hem (Ne.symm hesp)
  have hce : c ≠ e := by
    intro h
    rw [h] at hlc
    omega
  have hclt := C.fd_lt sp c hspm hcm
  have hℓlt := C.fd_lt sp sm hspm hsmm
  -- the last vertex of the cyclic list on the leg, before `e`
  obtain ⟨d, l₁, l₂, h1, h2, hdm, hde, hs1, hs2, hd12, hint⟩ :=
    PL.first_hit (fun v => C.mem v) hpe.reverse hcm (Ne.symm hce)
  have hs1' : ∀ w ∈ l₁, w ∈ le := fun w hw => List.mem_reverse.mp (hs1 w hw)
  have hΘ : PL H d e l₁.reverse := h1.reverse
  have hdle : d ∈ le := hs1' d h1.mem_right
  have hdY : d ∉ Y := fun h => hde (hleY d hdle h)
  have hdq : C.fd sp sm < C.fd sp d := by
    by_contra hcon
    exact hdY ((F.hY d).mpr ⟨hdm, by omega⟩)
  have hdlt := C.fd_lt sp d hspm hdm
  by_cases hdc : C.fd sp d < C.fd sp c
  · -- the leg re-enters the arc of `c` before `c`: an ear
    have mA : ∀ v, v ∈ C.arc c sp ↔
        C.mem v ∧ (C.fd sp c ≤ C.fd sp v ∨ C.fd sp v ≤ C.fd sp sp) :=
      C.mem_arc_wrap hspm hcm hspm (by omega)
    have mB : ∀ v, v ∈ C.arc d c ↔ C.mem v ∧ C.fd sp d ≤ C.fd sp v ∧ C.fd sp v ≤ C.fd sp c :=
      C.mem_arc_q hspm hdm hcm (by omega)
    have hL1 : Leg H c Y sp (C.arc c sp) := by
      refine ⟨C.pl_arc c sp hcm hspm, hSY sp F.hsp.1, ?_⟩
      intro v hv hvY
      obtain ⟨hvm, hvq⟩ := (mA v).mp hv
      have := ((F.hY v).mp hvY).2
      exact C.fd_inj hspm hvm hspm (by omega)
    have hB : PL H c d (C.arc d c).reverse := (C.pl_arc d c hdm hcm).reverse
    have hL2pl : PL H c e ((C.arc d c).reverse ++ l₁.reverse.tail) := hB.append hΘ (by
      intro v hv1 hv2
      rw [List.mem_reverse] at hv1 hv2
      obtain ⟨hvm, hva, hvb⟩ := (mB v).mp hv1
      by_contra hvd
      have hve : v ≠ e := by
        intro h
        rw [h] at hva
        omega
      exact hint v hv2 hve hvd hvm)
    have memL2 : ∀ v, v ∈ (C.arc d c).reverse ++ l₁.reverse.tail ↔ v ∈ C.arc d c ∨ v ∈ l₁ := by
      intro v
      rw [hB.mem_append hΘ, List.mem_reverse, List.mem_reverse]
    have hL2 : Leg H c Y e ((C.arc d c).reverse ++ l₁.reverse.tail) := by
      refine ⟨hL2pl, heY, ?_⟩
      intro v hv hvY
      rcases (memL2 v).mp hv with h | h
      · exfalso
        obtain ⟨hvm, hva, hvb⟩ := (mB v).mp h
        have := ((F.hY v).mp hvY).2
        omega
      · exact hleY v (hs1' v h) hvY
    refine ear F hNC hL1 hL2 ?_ (by omega) ?_
    · intro v hv1 hv2
      obtain ⟨hvm, hvq⟩ := (mA v).mp hv1
      rcases (memL2 v).mp hv2 with h | h
      · obtain ⟨-, hva, hvb⟩ := (mB v).mp h
        exact C.fd_inj hspm hvm hcm (by omega)
      · exfalso
        by_cases hve : v = e
        · rw [hve] at hvq
          omega
        · by_cases hvd : v = d
          · rw [hvd] at hvq
            omega
          · exact hint v h hve hvd hvm
    · intro x hx hxx hxc
      right
      exact hfirst x hx hxx hxc
  · -- main case: a third vertex of `X`
    have hcd : C.fd sp c ≤ C.fd sp d := by omega
    have hMcard : ((X.erase x₀).erase c).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨F.hcx, F.hc⟩),
        Finset.card_erase_of_mem F.ctx.hx₀, F.ctx.hX]
      omega
    have hk := F.ctx.hk
    obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < ((X.erase x₀).erase c).card)
    obtain ⟨y2, hy2, hy21⟩ :=
      Finset.exists_mem_ne (by omega : 1 < ((X.erase x₀).erase c).card) y1
    have hpick : ∃ x1 c', x1 ∈ X ∧ x1 ≠ x₀ ∧ x1 ≠ c ∧ c' ∈ X ∧ c' ≠ x₀ ∧ c' ≠ c ∧
        C.fd sp x1 < C.fd sp c' := by
      have m1 := Finset.mem_erase.mp hy1
      have m1' := Finset.mem_erase.mp m1.2
      have m2 := Finset.mem_erase.mp hy2
      have m2' := Finset.mem_erase.mp m2.2
      have hne12 : C.fd sp y1 ≠ C.fd sp y2 := fun h =>
        hy21 (C.fd_inj hspm (F.ctx.hXC y2 m2'.2 m2'.1) (F.ctx.hXC y1 m1'.2 m1'.1) h.symm)
      rcases Nat.lt_or_gt_of_ne hne12 with h | h
      · exact ⟨y1, y2, m1'.2, m1'.1, m1.1, m2'.2, m2'.1, m2.1, h⟩
      · exact ⟨y2, y1, m2'.2, m2'.1, m2.1, m1'.2, m1'.1, m1.1, h⟩
    obtain ⟨x1, c', hx1, hx1x, hx1c, hc', hc'x, hc'c, hx1c'⟩ := hpick
    have hx1m := F.ctx.hXC x1 hx1 hx1x
    have hc'm := F.ctx.hXC c' hc' hc'x
    obtain ⟨sp', sm', Y', F'⟩ := exists_frame F.ctx hc' hc'x
    obtain ⟨-, hsp'm, hsm'm, hne', hlc', hSq', hXq'⟩ := F'.facts
    have hc'q := hXq c' hc' hc'x hc'c
    have hx1q := hXq x1 hx1 hx1x hx1c
    have he1 := hfirst x1 hx1 hx1x hx1c
    have hsp'S := F'.hsp.1
    have hsm'S := F'.hsm.1
    have hsp'q : C.fd sp c' < C.fd sp sp' ∧ C.fd sp sp' ≤ C.fd sp sm := by
      have a1 := F'.hsp.2 sm F.hsm.1
      have b1 := C.fd_base hspm hc'm hsmm
      have b2 := C.fd_base hspm hc'm hsp'm
      have b3 := hSq sp' hsp'S
      have b4 : C.fd sp sp' ≠ C.fd sp c' := by
        intro h
        have h' : sp' = c' := C.fd_inj hspm hsp'm hc'm h
        rw [h'] at hsp'S
        exact F.ctx.hSX c' hsp'S hc'
      omega
    have hsm'q : C.fd sp x1 < C.fd sp sm' ∧ C.fd sp sm' < C.fd sp c' := by
      obtain ⟨s, hs, hs1', hs2'⟩ := F.ctx.alt' x1 hx1 c' hc' hx1m hc'm (by
        intro h
        rw [h] at hx1c'
        omega)
      have hsmem := F.ctx.hSC s hs
      have a1 := F'.hsm.2 s hs
      have b1 := C.fd_base hspm hx1m hsmem
      have b2 := C.fd_base hspm hx1m hc'm
      have b3 := C.fd_base hspm hsmem hc'm
      have b4 := C.fd_base hspm hsm'm hc'm
      have b5 := C.fd_lt sp s hspm hsmem
      have b6 := C.fd_lt sp sm' hspm hsm'm
      have b7 := hSq sm' hsm'S
      have b9 : C.fd sp sm' ≠ C.fd sp c' := by
        intro h
        have h' : sm' = c' := C.fd_inj hspm hsm'm hc'm h
        rw [h'] at hsm'S
        exact F.ctx.hSX c' hsm'S hc'
      omega
    have hgap : ∀ x ∈ X, x ≠ x₀ → x ≠ c' →
        C.fd sp x < C.fd sp sm' ∨ C.fd sp sp' < C.fd sp x := by
      intro x hx hxx hxc'
      have hxm := F.ctx.hXC x hx hxx
      obtain ⟨g1, g2⟩ := hXq' x hx hxx hxc'
      have b1 := C.fd_base hspm hsp'm hxm
      have b2 := C.fd_base hspm hsp'm hsm'm
      have b3 := C.fd_lt sp x hspm hxm
      omega
    have hY'q : ∀ v, C.mem v →
        (v ∈ Y' ↔ (C.fd sp sp' ≤ C.fd sp v ∨ C.fd sp v ≤ C.fd sp sm')) := by
      intro v hvm
      rw [F'.hY v]
      have b1 := C.fd_base hspm hsp'm hvm
      have b2 := C.fd_base hspm hsp'm hsm'm
      have b3 := C.fd_lt sp v hspm hvm
      constructor
      · rintro ⟨-, h⟩
        omega
      · intro h
        exact ⟨hvm, by omega⟩
    have hSY' : ∀ s ∈ S, s ∈ Y' := fun s hs => (F'.hY s).mpr ⟨F.ctx.hSC s hs, hSq' s hs⟩
    have hYC' : ∀ v ∈ Y', C.mem v := fun v hv => ((F'.hY v).mp hv).1
    have hc'Y' : c' ∉ Y' := by
      intro h
      have := (hY'q c' hc'm).mp h
      omega
    obtain ⟨Φ', hΦ'⟩ := hfan c' Y' hc'Y' (by
      rw [← F.ctx.hS]
      exact Finset.card_le_card hSY')
    have hspsp' : sp ≠ sp' := by
      intro h
      rw [← h] at hsp'q
      omega
    have hspsm' : sp ≠ sm' := by
      intro h
      rw [← h] at hsm'q
      omega
    have hspE := mid_end F' hNC Φ' hΦ' F.hsp.1 hspsp' hspsm'
    obtain ⟨ρ, hρ, hρprop⟩ := seg_end F' hNC Φ' hΦ' 0
    have hΛ1 := Φ'.hleg sp hspE
    have hΛ2 := Φ'.hleg ρ hρ
    have hρY' := hΛ2.2.1
    have hρm := hYC' ρ hρY'
    have hsp'c : sp' ≠ c := by
      intro h
      rw [h] at hsp'S
      exact F.ctx.hSX c hsp'S F.hc
    have hρc := (hρprop c F.hc F.hcx (Ne.symm hc'c)).2 (C.fd_pos sp' c hsp'm hcm hsp'c)
    have hρq : C.fd sp sp' ≤ C.fd sp ρ ∧ C.fd sp ρ < C.fd sp c := by
      have b1 := C.fd_base hspm hsp'm hρm
      have b2 := C.fd_base hspm hsp'm hcm
      have b3 := (hY'q ρ hρm).mp hρY'
      omega
    have hρX : ∀ x ∈ X, x ≠ x₀ → x ≠ c' → C.fd sp sp' < C.fd sp x →
        C.fd sp ρ < C.fd sp x := by
      intro x hx hxx hxc' hlt
      have hxm := F.ctx.hXC x hx hxx
      have hsp'x : sp' ≠ x := by
        intro h
        rw [h] at hsp'S
        exact F.ctx.hSX x hsp'S hx
      have g := (hρprop x hx hxx hxc').2 (C.fd_pos sp' x hsp'm hxm hsp'x)
      have b1 := C.fd_base hspm hsp'm hρm
      have b2 := C.fd_base hspm hsp'm hxm
      omega
    have heY' : e ∈ Y' := (hY'q e hem).mpr (Or.inr (by omega))
    have heΛ1 : e ∉ Φ'.leg sp := fun h => hesp (hΛ1.2.2 e h heY')
    have hρe : ρ ≠ e := by
      intro h
      rw [h] at hρq
      omega
    have hρsp : ρ ≠ sp := by
      intro h
      rw [h] at hρq
      omega
    have heΛ2 : e ∉ Φ'.leg ρ := fun h => hρe (hΛ2.2.2 e h heY').symm
    have av1 := leg_avoid F.ctx hc'm hSY' hYC' hΛ1
    have av2 := leg_avoid F.ctx hc'm hSY' hYC' hΛ2
    by_cases hW : ∃ w ∈ l₁, w ≠ e ∧ w ≠ d ∧ (w ∈ Φ'.leg sp ∨ w ∈ Φ'.leg ρ)
    · -- the rest of the leg meets a leg of `c'`
      obtain ⟨w0, hw0, hw0e, hw0d, hw0P⟩ := hW
      obtain ⟨la, lb, -, ha1, ha2, hab12, hasub, -⟩ := h1.split hw0
      obtain ⟨w, m1, m2, hm1, hm2, hwP, hwe, hms1, hms2, hm12, hmint⟩ :=
        PL.first_hit (fun v => v ∈ Φ'.leg sp ∨ v ∈ Φ'.leg ρ) ha1 hw0P (Ne.symm hw0e)
      have hΨ : PL H w e m1.reverse := hm1.reverse
      have hm1le : ∀ v ∈ m1, v ∈ l₁ := fun v hv => hasub v (hms1 v hv)
      have hdm1 : d ∉ m1 := by
        intro h
        exact hw0d (hab12 d (hms1 d h) ha2.mem_right).symm
      have hwl₁ : w ∈ l₁ := hm1le w hm1.mem_right
      have hwd : w ≠ d := by
        intro h
        rw [h] at hm1
        exact hdm1 hm1.mem_right
      have hwoff : ¬ C.mem w := hint w hwl₁ hwe hwd
      have hΨP : ∀ v ∈ m1, v ≠ w → ¬ (v ∈ Φ'.leg sp ∨ v ∈ Φ'.leg ρ) := by
        intro v hv hvw
        by_cases hve : v = e
        · rw [hve]
          exact fun h => h.elim heΛ1 heΛ2
        · exact hmint v hv hve hvw
      have hΨY' : ∀ v ∈ m1, v ∈ Y' → v = e := by
        intro v hv hvY'
        by_contra hve
        have hvd : v ≠ d := by
          intro h
          rw [h] at hv
          exact hdm1 hv
        exact hint v (hm1le v hv) hve hvd (hYC' v hvY')
      by_cases hw2 : w ∈ Φ'.leg ρ
      · -- an ear for `c'`
        obtain ⟨n1, n2, -, hn1, hn2, hn12, hnsub1, -⟩ := hΛ2.1.split hw2
        have hL2pl : PL H c' e (n1 ++ m1.reverse.tail) := hn1.append hΨ (by
          intro v hv1 hv2
          rw [List.mem_reverse] at hv2
          by_contra hvw
          exact hΨP v hv2 hvw (Or.inr (hnsub1 v hv1)))
        have memL2 : ∀ v, v ∈ n1 ++ m1.reverse.tail ↔ v ∈ n1 ∨ v ∈ m1 := by
          intro v
          rw [hn1.mem_append hΨ, List.mem_reverse]
        have hρn1 : ρ ∉ n1 := by
          intro h
          have hρw := hn12 ρ h hn2.mem_right
          rw [hρw] at hρm
          exact hwoff hρm
        have hL2 : Leg H c' Y' e (n1 ++ m1.reverse.tail) := by
          refine ⟨hL2pl, heY', ?_⟩
          intro v hv hvY'
          rcases (memL2 v).mp hv with h | h
          · exfalso
            have hvρ := hΛ2.2.2 v (hnsub1 v h) hvY'
            rw [hvρ] at h
            exact hρn1 h
          · exact hΨY' v h hvY'
        refine ear F' hNC hΛ1 hL2 ?_ ?_ ?_
        · intro v hv1 hv2
          rcases (memL2 v).mp hv2 with h | h
          · exact Φ'.hdisj sp hspE ρ hρ (Ne.symm hρsp) v hv1 (hnsub1 v h)
          · have hvw : v = w := by
              by_contra hvw
              exact hΨP v h hvw (Or.inl hv1)
            rw [hvw] at hv1 ⊢
            exact Φ'.hdisj sp hspE ρ hρ (Ne.symm hρsp) w hv1 hw2
        · have b1 := C.fd_base hspm hsp'm hspm
          have b2 := C.fd_base hspm hsp'm hem
          omega
        · intro x hx hxx hxc'
          have hxm := F.ctx.hXC x hx hxx
          have b1 := C.fd_base hspm hsp'm hspm
          have b2 := C.fd_base hspm hsp'm hem
          have b3 := C.fd_base hspm hsp'm hxm
          have b4 := C.fd_lt sp x hspm hxm
          by_cases hxc : x = c
          · left
            rw [hxc] at b3 b4 ⊢
            omega
          · have h5 := hfirst x hx hxx hxc
            rcases hgap x hx hxx hxc' with g | g
            · right
              omega
            · left
              omega
      · -- a two-switch for `c'`, read backwards
        have hw1 : w ∈ Φ'.leg sp := hwP.resolve_right hw2
        obtain ⟨n1, n2, -, hn1, hn2, hn12, hnsub1, -⟩ := hΛ1.1.split hw1
        have hLepl : PL H c' e (n1 ++ m1.reverse.tail) := hn1.append hΨ (by
          intro v hv1 hv2
          rw [List.mem_reverse] at hv2
          by_contra hvw
          exact hΨP v hv2 hvw (Or.inl (hnsub1 v hv1)))
        have memL : ∀ v, v ∈ n1 ++ m1.reverse.tail ↔ v ∈ n1 ∨ v ∈ m1 := by
          intro v
          rw [hn1.mem_append hΨ, List.mem_reverse]
        have hspn1 : sp ∉ n1 := by
          intro h
          have hspw := hn12 sp h hn2.mem_right
          rw [hspw] at hspm
          exact hwoff hspm
        have hLe : Leg H c' Y' e (n1 ++ m1.reverse.tail) := by
          refine ⟨hLepl, heY', ?_⟩
          intro v hv hvY'
          rcases (memL v).mp hv with h | h
          · exfalso
            have hvsp := hΛ1.2.2 v (hnsub1 v h) hvY'
            rw [hvsp] at h
            exact hspn1 h
          · exact hΨY' v h hvY'
        have c1 := C.fd_base hspm hem hsm'm
        have c2 := C.fd_base hspm hspm hsm'm
        have c3 := C.fd_base hspm hρm hsm'm
        have c4 := C.fd_lt sp ρ hspm hρm
        refine gen1 F'.rev hNC hLe hΛ2 ?_ F.hsp.1 (show C.fd e sm' < C.fd sp sm' by omega)
          (show C.fd sp sm' ≤ C.fd ρ sm' by omega) ?_
        · intro v hv1 hv2
          rcases (memL v).mp hv1 with h | h
          · exact Φ'.hdisj sp hspE ρ hρ (Ne.symm hρsp) v (hnsub1 v h) hv2
          · exfalso
            by_cases hvw : v = w
            · rw [hvw] at hv2
              exact hw2 hv2
            · exact hΨP v h hvw (Or.inr hv2)
        · intro x hx hxx hxc'
          have hxm := F.ctx.hXC x hx hxx
          have c5 := C.fd_base hspm hxm hsm'm
          have c6 := C.fd_lt sp x hspm hxm
          show C.fd x sm' ≤ C.fd e sm' ∨ (C.fd sp sm' ≤ C.fd x sm' ∧ C.fd x sm' ≤ C.fd ρ sm')
          by_cases hxc : x = c
          · right
            rw [hxc] at c5 c6 ⊢
            omega
          · have h5 := hfirst x hx hxx hxc
            rcases hgap x hx hxx hxc' with g | g
            · left
              omega
            · right
              have h6 := hρX x hx hxx hxc' g
              omega
    · -- the three-switch
      have hQ1 : PL H sp c' (Φ'.leg sp).reverse := hΛ1.1.reverse
      have hQ2 : PL H c' ρ (Φ'.leg ρ) := hΛ2.1
      have hQ3 : PL H ρ d (C.arc ρ d) := C.pl_arc ρ d hρm hdm
      have hQ5 : PL H e sm' (C.arc e sm') := C.pl_arc e sm' hem hsm'm
      obtain ⟨I, hI, hx₀I, hID⟩ := F.ctx.flex sm' hsm'S sp F.hsp.1 (Ne.symm hspsm')
      have hx₀sp : x₀ ≠ sp := by
        intro e1
        rw [e1] at F
        exact F.ctx.hx₀C hspm
      have hx₀sm' : x₀ ≠ sm' := by
        intro e1
        rw [← e1] at hsm'm
        exact F.ctx.hx₀C hsm'm
      have hIlen : 2 ≤ I.length := by
        have := three_le_length hI.mem_left hI.mem_right hx₀I (Ne.symm hspsm')
          (Ne.symm hx₀sm') (Ne.symm hx₀sp)
        omega
      obtain ⟨q', hQ6, hq'sp, hIeq, hspnot⟩ := hI.dropLast hIlen
      have m3 : ∀ v, v ∈ C.arc ρ d ↔ C.mem v ∧ C.fd sp ρ ≤ C.fd sp v ∧ C.fd sp v ≤ C.fd sp d :=
        C.mem_arc_q hspm hρm hdm (by omega)
      have m5 : ∀ v, v ∈ C.arc e sm' ↔
          C.mem v ∧ C.fd sp e ≤ C.fd sp v ∧ C.fd sp v ≤ C.fd sp sm' :=
        C.mem_arc_q hspm hem hsm'm (by omega)
      have m6 : ∀ v, v ∈ I.dropLast → v = sm' ∨ Conn H S x₀ v := by
        intro v hv
        have hvI : v ∈ I := by
          rw [hIeq]
          exact List.mem_append_left _ hv
        by_cases h1' : v = sm'
        · exact Or.inl h1'
        · exact Or.inr (hID v hvI h1' (fun e1 => hspnot (e1 ▸ hv)))
      have hl₁cases : ∀ v ∈ l₁, v = e ∨ v = d ∨
          (¬ C.mem v ∧ v ∉ Φ'.leg sp ∧ v ∉ Φ'.leg ρ) := by
        intro v hv
        by_cases hve : v = e
        · exact Or.inl hve
        · by_cases hvd : v = d
          · exact Or.inr (Or.inl hvd)
          · refine Or.inr (Or.inr ⟨hint v hv hve hvd, ?_, ?_⟩)
            · exact fun h => hW ⟨v, hv, hve, hvd, Or.inl h⟩
            · exact fun h => hW ⟨v, hv, hve, hvd, Or.inr h⟩
      have h12 : PL H sp ρ ((Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail) := hQ1.append hQ2 (by
        intro v hv1 hv2
        rw [List.mem_reverse] at hv1
        exact Φ'.hdisj sp hspE ρ hρ (Ne.symm hρsp) v hv1 hv2)
      have mem12 : ∀ v, v ∈ (Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ↔
          v ∈ Φ'.leg sp ∨ v ∈ Φ'.leg ρ := by
        intro v
        rw [hQ1.mem_append hQ2, List.mem_reverse]
      have h123 : PL H sp d ((Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail) :=
        h12.append hQ3 (by
          intro v hv1 hv2
          obtain ⟨hvm, hva, hvb⟩ := (m3 v).mp hv2
          have hvY' : v ∈ Y' := (hY'q v hvm).mpr (Or.inl (by omega))
          rcases (mem12 v).mp hv1 with h | h
          · exfalso
            have hvsp := hΛ1.2.2 v h hvY'
            rw [hvsp] at hva
            omega
          · exact hΛ2.2.2 v h hvY')
      have mem123 : ∀ v, v ∈ (Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail ↔
          (v ∈ Φ'.leg sp ∨ v ∈ Φ'.leg ρ) ∨ v ∈ C.arc ρ d := by
        intro v
        rw [h12.mem_append hQ3, mem12]
      have h1234 : PL H sp e ((Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail ++
          l₁.reverse.tail) := h123.append hΘ (by
        intro v hv1 hv2
        rw [List.mem_reverse] at hv2
        rcases hl₁cases v hv2 with h | h | h
        · exfalso
          rw [h] at hv1
          rcases (mem123 e).mp hv1 with (h' | h') | h'
          · exact heΛ1 h'
          · exact heΛ2 h'
          · have := (m3 e).mp h'
            omega
        · exact h
        · exfalso
          rcases (mem123 v).mp hv1 with (h' | h') | h'
          · exact h.2.1 h'
          · exact h.2.2 h'
          · exact h.1 ((m3 v).mp h').1)
      have mem1234 : ∀ v, v ∈ (Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail ++
          l₁.reverse.tail ↔ ((v ∈ Φ'.leg sp ∨ v ∈ Φ'.leg ρ) ∨ v ∈ C.arc ρ d) ∨ v ∈ l₁ := by
        intro v
        rw [h123.mem_append hΘ, mem123, List.mem_reverse]
      have h12345 : PL H sp sm' ((Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail ++
          l₁.reverse.tail ++ (C.arc e sm').tail) := h1234.append hQ5 (by
        intro v hv1 hv2
        obtain ⟨hvm, hva, hvb⟩ := (m5 v).mp hv2
        have hvY' : v ∈ Y' := (hY'q v hvm).mpr (Or.inr hvb)
        rcases (mem1234 v).mp hv1 with ((h | h) | h) | h
        · exfalso
          have hvsp := hΛ1.2.2 v h hvY'
          rw [hvsp] at hva
          omega
        · exfalso
          have hvρ := hΛ2.2.2 v h hvY'
          rw [hvρ] at hvb
          omega
        · exfalso
          have := (m3 v).mp h
          omega
        · rcases hl₁cases v h with h' | h' | h'
          · exact h'
          · exfalso
            rw [h'] at hvb
            omega
          · exact absurd hvm h'.1)
      have mem12345 : ∀ v, v ∈ (Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail ++
          l₁.reverse.tail ++ (C.arc e sm').tail ↔
          (((v ∈ Φ'.leg sp ∨ v ∈ Φ'.leg ρ) ∨ v ∈ C.arc ρ d) ∨ v ∈ l₁) ∨ v ∈ C.arc e sm' := by
        intro v
        rw [h1234.mem_append hQ5, mem1234]
      have hfin : PL H sp q' ((Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail ++
          l₁.reverse.tail ++ (C.arc e sm').tail ++ I.dropLast.tail) := h12345.append hQ6 (by
        intro v hv1 hv2
        rcases m6 v hv2 with h6 | h6
        · exact h6
        · exfalso
          rcases (mem12345 v).mp hv1 with (((h | h) | h) | h) | h
          · exact av1 v h h6
          · exact av2 v h h6
          · exact F.ctx.hD v h6 ((m3 v).mp h).1
          · exact av_e v (hs1' v h) h6
          · exact F.ctx.hD v h6 ((m5 v).mp h).1)
      have memfin : ∀ v, v ∈ (Φ'.leg sp).reverse ++ (Φ'.leg ρ).tail ++ (C.arc ρ d).tail ++
          l₁.reverse.tail ++ (C.arc e sm').tail ++ I.dropLast.tail ↔
          ((((v ∈ Φ'.leg sp ∨ v ∈ Φ'.leg ρ) ∨ v ∈ C.arc ρ d) ∨ v ∈ l₁) ∨ v ∈ C.arc e sm') ∨
            v ∈ I.dropLast := by
        intro v
        rw [h12345.mem_append hQ6, mem12345]
      have hx₀in : x₀ ∈ I.dropLast := by
        rw [hIeq] at hx₀I
        rcases List.mem_append.mp hx₀I with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) hx₀sp
      have hc'in : c' ∈ Φ'.leg ρ := hΛ2.1.mem_left
      apply hNC
      refine ⟨_, ⟨sp, q', hfin, hq'sp, ?_⟩, ?_⟩
      · have hspc' : sp ≠ c' := by
          intro e1
          rw [← e1] at hc'
          exact F.ctx.hSX sp F.hsp.1 hc'
        exact three_le_length hfin.mem_left
          ((memfin c').mpr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc'in))))))
          ((memfin x₀).mpr (Or.inr hx₀in)) hspc' (Ne.symm hx₀sp) hc'x
      · intro x hx
        rw [memfin]
        by_cases hxx : x = x₀
        · rw [hxx]
          exact Or.inr hx₀in
        · by_cases hxc' : x = c'
          · rw [hxc']
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc'in))))
          · have hxm := F.ctx.hXC x hx hxx
            by_cases hxc : x = c
            · rw [hxc]
              exact Or.inl (Or.inl (Or.inl (Or.inr ((m3 c).mpr ⟨hcm, by omega, by omega⟩))))
            · have h5 := hfirst x hx hxx hxc
              have h6 := hXq x hx hxx hxc
              rcases hgap x hx hxx hxc' with g | g
              · exact Or.inl (Or.inr ((m5 x).mpr ⟨hxm, h5, by omega⟩))
              · have h7 := hρX x hx hxx hxc' g
                exact Or.inl (Or.inl (Or.inl (Or.inr ((m3 x).mpr ⟨hxm, by omega, by omega⟩))))

end Necessity4

end Wheel2602

namespace Wheel2602

section Necessity5

variable {W : Type} {H : SimpleGraph W}

/-- A leg ending just before a separator vertex `s`, at a vertex outside `S`, is impossible. -/
theorem bad_alpha {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (hfan : ∀ (c : W) (Y : Finset W), c ∉ Y → k ≤ Y.card → ∃ Φ : Fan H c Y, Φ.ends.card = k)
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l)
    {w s : W} {lw : List W} (hlw : Leg H c Y w lw) (hwS : w ∉ S) (hs : s ∈ S)
    (hws : C.fd sp w < C.fd sp s)
    (hfree : ∀ x ∈ X, x ≠ x₀ → x ≠ c → C.fd sp x ≤ C.fd sp w ∨ C.fd sp s < C.fd sp x)
    (hτ : s ≠ sm → ∃ τ lτ, Leg H c Y τ lτ ∧ (∀ v ∈ lw, v ∈ lτ → v = c) ∧
      ∀ x ∈ X, x ≠ x₀ → x ≠ c → C.fd sp x < C.fd sp τ) : False := by
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  obtain ⟨hwm, hwq⟩ := (F.hY w).mp hlw.2.1
  have hsmem := F.ctx.hSC s hs
  by_cases hssm : s = sm
  · rw [hssm] at hfree
    refine sp_case hfan F.rev hNC hlw hwS ?_
    intro x hx hxx hxc
    obtain ⟨-, hxlt⟩ := hXq x hx hxx hxc
    have hxm := F.ctx.hXC x hx hxx
    have r1 := F.q_rev hwm hwq
    have r2 := F.q_rev hxm (by omega)
    show C.fd w sm ≤ C.fd x sm
    rcases hfree x hx hxx hxc with h | h
    · omega
    · omega
  · obtain ⟨τ, lτ, hlτ, hdisj, hτprop⟩ := hτ hssm
    obtain ⟨x1, hx1, hx1m, h11, h12⟩ := F.ctx.alt s hs sm F.hsm.1 hssm
    have hx1x₀ : x1 ≠ x₀ := by
      intro e1
      rw [e1] at hx1m
      exact F.ctx.hx₀C hx1m
    have hsq := hSq s hs
    have hx1q : C.fd sp s < C.fd sp x1 ∧ C.fd sp x1 < C.fd sp sm := by
      have a1 := C.fd_base hspm hsmem hx1m
      have a2 := C.fd_base hspm hsmem hsmm
      have a4 := C.fd_lt sp x1 hspm hx1m
      have a5 := C.fd_lt sp sm hspm hsmm
      omega
    have hx1c : x1 ≠ c := by
      intro e1
      rw [e1] at hx1q
      omega
    have hτx1 := hτprop x1 hx1 hx1x₀ hx1c
    refine gen1 F hNC hlw hlτ hdisj hs hws (by omega) ?_
    intro x hx hxx hxc
    rcases hfree x hx hxx hxc with h | h
    · exact Or.inl h
    · have := hτprop x hx hxx hxc
      exact Or.inr ⟨by omega, by omega⟩

/-- All ends of a fan of `k` legs lie in `S`. -/
theorem star {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (hfan : ∀ (c : W) (Y : Finset W), c ∉ Y → k ≤ Y.card → ∃ Φ : Fan H c Y, Φ.ends.card = k)
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l)
    (Φ : Fan H c Y) (hΦ : Φ.ends.card = k) : ∀ e ∈ Φ.ends, e ∈ S := by
  intro e he
  by_contra heS
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  have hYC : ∀ v ∈ Y, C.mem v := fun v hv => ((F.hY v).mp hv).1
  have hendm : ∀ e ∈ Φ.ends, C.mem e := fun e he => hYC e (Φ.hleg e he).2.1
  have hendq : ∀ e ∈ Φ.ends, C.fd sp e ≤ C.fd sp sm :=
    fun e he => ((F.hY e).mp (Φ.hleg e he).2.1).2
  have hleg := Φ.hleg e he
  have heY := hleg.2.1
  have hem := hendm e he
  have heq := hendq e he
  have hq0 := C.fd_self sp hspm
  rcases seg_cases F heY heS with ⟨s, hs, hes, hfree⟩ | ⟨s, hs, hse, hfree⟩
  · refine bad_alpha hfan F hNC hleg heS hs hes hfree ?_
    intro hssm
    have hsmem := F.ctx.hSC s hs
    obtain ⟨τ, hτ, hτprop⟩ := seg_end F hNC Φ hΦ (C.fd sp sm)
    obtain ⟨x1, hx1, hx1m, h11, h12⟩ := F.ctx.alt s hs sm F.hsm.1 hssm
    have hx1x₀ : x1 ≠ x₀ := by
      intro e1
      rw [e1] at hx1m
      exact F.ctx.hx₀C hx1m
    have hsq := hSq s hs
    have hx1q : C.fd sp s < C.fd sp x1 ∧ C.fd sp x1 < C.fd sp sm := by
      have a1 := C.fd_base hspm hsmem hx1m
      have a2 := C.fd_base hspm hsmem hsmm
      have a4 := C.fd_lt sp x1 hspm hx1m
      have a5 := C.fd_lt sp sm hspm hsmm
      omega
    have hx1c : x1 ≠ c := by
      intro e1
      rw [e1] at hx1q
      omega
    have hτx1 := (hτprop x1 hx1 hx1x₀ hx1c).1 hx1q.2
    have heτ : e ≠ τ := by
      intro h
      rw [h] at hes
      omega
    exact ⟨τ, Φ.leg τ, Φ.hleg τ hτ, Φ.hdisj e he τ hτ heτ,
      fun x hx hxx hxc => (hτprop x hx hxx hxc).1 (hXq x hx hxx hxc).2⟩
  · have hsmem := F.ctx.hSC s hs
    have hsq := hSq s hs
    have r_e := F.q_rev hem heq
    have r_s := F.q_rev hsmem hsq
    refine bad_alpha hfan F.rev hNC hleg heS hs (show C.fd e sm < C.fd s sm by omega) ?_ ?_
    · intro x hx hxx hxc
      obtain ⟨-, hxlt⟩ := hXq x hx hxx hxc
      have r_x := F.q_rev (F.ctx.hXC x hx hxx) (by omega)
      show C.fd x sm ≤ C.fd e sm ∨ C.fd s sm < C.fd x sm
      rcases hfree x hx hxx hxc with h | h
      · right
        omega
      · left
        omega
    · intro hssp
      obtain ⟨σ, hσ, hσprop⟩ := seg_end F hNC Φ hΦ 0
      obtain ⟨x2, hx2, hx2m, h21, h22⟩ := F.ctx.alt sp F.hsp.1 s hs (Ne.symm hssp)
      have hx2x₀ : x2 ≠ x₀ := by
        intro e1
        rw [e1] at hx2m
        exact F.ctx.hx₀C hx2m
      have hx2c : x2 ≠ c := by
        intro e1
        rw [e1] at h22
        omega
      have hσx2 := (hσprop x2 hx2 hx2x₀ hx2c).2 h21
      have heσ : e ≠ σ := by
        intro h
        rw [h] at hse
        omega
      have r_σ := F.q_rev (hendm σ hσ) (hendq σ hσ)
      refine ⟨σ, Φ.leg σ, Φ.hleg σ hσ, Φ.hdisj e he σ hσ heσ, ?_⟩
      intro x hx hxx hxc
      obtain ⟨hxpos, hxlt⟩ := hXq x hx hxx hxc
      have r_x := F.q_rev (F.ctx.hXC x hx hxx) (by omega)
      have p := (hσprop x hx hxx hxc).2 hxpos
      show C.fd x sm < C.fd σ sm
      omega

/-- `S` separates `c` from the other vertices of `X`. -/
theorem final_sep {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H} {c sp sm : W} {Y : Finset W}
    (hfan : ∀ (c : W) (Y : Finset W), c ∉ Y → k ≤ Y.card → ∃ Φ : Fan H c Y, Φ.ends.card = k)
    (F : Frame H k X S x₀ C c sp sm Y) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l) :
    ∀ x' ∈ X, x' ≠ c → ¬ Conn H S c x' := by
  classical
  intro x' hx' hx'c hconn
  obtain ⟨hcm, hspm, hsmm, hne, hlc, hSq, hXq⟩ := F.facts
  have hSY : ∀ s ∈ S, s ∈ Y := fun s hs => (F.hY s).mpr ⟨F.ctx.hSC s hs, hSq s hs⟩
  have hYC : ∀ v ∈ Y, C.mem v := fun v hv => ((F.hY v).mp hv).1
  have hcY : c ∉ Y := by
    intro h
    have := ((F.hY c).mp h).2
    omega
  obtain ⟨Φ, hΦ⟩ := hfan c Y hcY (by
    rw [← F.ctx.hS]
    exact Finset.card_le_card hSY)
  have hstar := star hfan F hNC Φ hΦ
  have hends : Φ.ends = S := Finset.eq_of_subset_of_card_le hstar (by rw [hΦ, F.ctx.hS])
  have hSE : ∀ s ∈ S, s ∈ Φ.ends := by
    intro s hs
    rw [hends]
    exact hs
  have hx'x₀ : x' ≠ x₀ := by
    intro h
    rw [h] at hconn
    exact F.ctx.hD c hconn.symm hcm
  have hx'm := F.ctx.hXC x' hx' hx'x₀
  obtain ⟨hx'pos, hx'lt⟩ := hXq x' hx' hx'x₀ hx'c
  have hx'Y : x' ∈ Y := (F.hY x').mpr ⟨hx'm, by omega⟩
  obtain ⟨B, hB, hBS⟩ := PL.of_conn hconn
  obtain ⟨w, B1, B2, hB1, hB2, hwY, hwc, hBs1, hBs2, hB12, hBint⟩ :=
    PL.first_hit (fun v => v ∈ Y) hB hx'Y (Ne.symm hx'c)
  have hwS : w ∉ S := hBS w (hBs1 w hB1.mem_right)
  have hwm := hYC w hwY
  obtain ⟨hwm', hwq⟩ := (F.hY w).mp hwY
  have hPc : ∃ s ∈ S, c ∈ Φ.leg s :=
    ⟨sp, F.hsp.1, (Φ.hleg sp (hSE sp F.hsp.1)).1.mem_left⟩
  obtain ⟨e₀, l₁, l₂, h1, h2, hPe₀, he₀w, hs1, hs2, h12, hint⟩ :=
    PL.first_hit (fun v => ∃ s ∈ S, v ∈ Φ.leg s) hB1.reverse hPc hwc
  obtain ⟨s₀, hs₀, he₀leg⟩ := hPe₀
  have hs₀E := hSE s₀ hs₀
  have hleg₀ := Φ.hleg s₀ hs₀E
  have hl₁B : ∀ v ∈ l₁, v ∈ B1 := fun v hv => List.mem_reverse.mp (hs1 v hv)
  have hwfan : ∀ s ∈ S, w ∉ Φ.leg s := by
    intro s hs h
    have hws := (Φ.hleg s (hSE s hs)).2.2 w h hwY
    rw [hws] at hwS
    exact hwS hs
  have he₀S : e₀ ∉ S := hBS e₀ (hBs1 e₀ (hl₁B e₀ h1.mem_right))
  obtain ⟨n1, n2, -, hn1, hn2, hn12, hnsub1, -⟩ := hleg₀.1.split he₀leg
  have hB2' : PL H e₀ w l₁.reverse := h1.reverse
  have hLpl : PL H c w (n1 ++ l₁.reverse.tail) := hn1.append hB2' (by
    intro v hv1 hv2
    rw [List.mem_reverse] at hv2
    by_contra hve
    by_cases hvw : v = w
    · rw [hvw] at hv1
      exact hwfan s₀ hs₀ (hnsub1 w hv1)
    · exact hint v hv2 hvw hve ⟨s₀, hs₀, hnsub1 v hv1⟩)
  have memL : ∀ v, v ∈ n1 ++ l₁.reverse.tail ↔ v ∈ n1 ∨ v ∈ l₁ := by
    intro v
    rw [hn1.mem_append hB2', List.mem_reverse]
  have hs₀n1 : s₀ ∉ n1 := by
    intro h
    have hse := hn12 s₀ h hn2.mem_right
    rw [hse] at hs₀
    exact he₀S hs₀
  have hL : Leg H c Y w (n1 ++ l₁.reverse.tail) := by
    refine ⟨hLpl, hwY, ?_⟩
    intro v hv hvY
    rcases (memL v).mp hv with h | h
    · exfalso
      have hvs := hleg₀.2.2 v (hnsub1 v h) hvY
      rw [hvs] at h
      exact hs₀n1 h
    · by_contra hvw
      have hvB := hl₁B v h
      by_cases hvc : v = c
      · rw [hvc] at hvY
        exact hcY hvY
      · exact hBint v hvB hvc hvw hvY
  have hLdisj : ∀ s ∈ S, (s ≠ s₀ ∨ e₀ = c) → ∀ v ∈ n1 ++ l₁.reverse.tail, v ∈ Φ.leg s →
      v = c := by
    intro s hs hcond v hv hvs
    have hsE := hSE s hs
    rcases (memL v).mp hv with h | h
    · rcases hcond with hne0 | hec
      · exact Φ.hdisj s₀ hs₀E s hsE (Ne.symm hne0) v (hnsub1 v h) hvs
      · rw [hec] at hn1
        exact hn1.self_eq v h
    · have hve : v = e₀ := by
        by_contra hve
        by_cases hvw : v = w
        · rw [hvw] at hvs
          exact hwfan s hs hvs
        · exact hint v h hvw hve ⟨s, hs, hvs⟩
      rw [hve] at hvs ⊢
      rcases hcond with hne0 | hec
      · exact Φ.hdisj s₀ hs₀E s hsE (Ne.symm hne0) e₀ he₀leg hvs
      · exact hec
  rcases seg_cases F hwY hwS with ⟨s, hs, hws, hfree⟩ | ⟨s, hs, hsw, hfree⟩
  · by_cases hcond : s ≠ s₀ ∨ e₀ = c
    · refine ear F hNC hL (Φ.hleg s (hSE s hs)) (hLdisj s hs hcond) hws ?_
      intro x hx hxx hxc
      rcases hfree x hx hxx hxc with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · have hss₀ : s = s₀ := by
        by_contra h
        exact hcond (Or.inl h)
      refine bad_alpha hfan F hNC hL hwS hs hws hfree ?_
      intro hssm
      refine ⟨sm, Φ.leg sm, Φ.hleg sm (hSE sm F.hsm.1),
        hLdisj sm F.hsm.1 (Or.inl (by rw [← hss₀]; exact Ne.symm hssm)), ?_⟩
      intro x hx hxx hxc
      exact (hXq x hx hxx hxc).2
  · by_cases hcond : s ≠ s₀ ∨ e₀ = c
    · refine ear F hNC (Φ.hleg s (hSE s hs)) hL ?_ hsw ?_
      · intro v hv1 hv2
        exact hLdisj s hs hcond v hv2 hv1
      · intro x hx hxx hxc
        rcases hfree x hx hxx hxc with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
    · have hss₀ : s = s₀ := by
        by_contra h
        exact hcond (Or.inl h)
      have hsmem := F.ctx.hSC s hs
      have hsq := hSq s hs
      have r_w := F.q_rev hwm hwq
      have r_s := F.q_rev hsmem hsq
      have hq0 := C.fd_self sp hspm
      refine bad_alpha hfan F.rev hNC hL hwS hs (show C.fd w sm < C.fd s sm by omega) ?_ ?_
      · intro x hx hxx hxc
        obtain ⟨-, hxlt⟩ := hXq x hx hxx hxc
        have r_x := F.q_rev (F.ctx.hXC x hx hxx) (by omega)
        show C.fd x sm ≤ C.fd w sm ∨ C.fd s sm < C.fd x sm
        rcases hfree x hx hxx hxc with h | h
        · right
          omega
        · left
          omega
      · intro hssp
        refine ⟨sp, Φ.leg sp, Φ.hleg sp (hSE sp F.hsp.1),
          hLdisj sp F.hsp.1 (Or.inl (by rw [← hss₀]; exact Ne.symm hssp)), ?_⟩
        intro x hx hxx hxc
        obtain ⟨hxpos, hxlt⟩ := hXq x hx hxx hxc
        have r_x := F.q_rev (F.ctx.hXC x hx hxx) (by omega)
        have r_sp := F.q_rev hspm (by omega)
        show C.fd x sm < C.fd sp sm
        omega

/-- The Watkins-Mesner theorem, given the configuration around `x₀` and the fan lemma. -/
theorem wm_abstract {k : ℕ} {X S : Finset W} {x₀ : W} {C : Circ H}
    (hfan : ∀ (c : W) (Y : Finset W), c ∉ Y → k ≤ Y.card → ∃ Φ : Fan H c Y, Φ.ends.card = k)
    (hctx : Ctx H k X S x₀ C) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ Conn H S x y := by
  intro x hx y hy hxy hconn
  by_cases hxx : x = x₀
  · rw [hxx] at hconn hxy
    exact hctx.hD y hconn (hctx.hXC y hy (Ne.symm hxy))
  · obtain ⟨sp, sm, Y, F⟩ := exists_frame hctx hx hxx
    exact final_sep hfan F hNC y hy (Ne.symm hxy) hconn

end Necessity5

end Wheel2602

namespace Wheel2602

section FanLemma

variable {W : Type} {H : SimpleGraph W}

theorem conn_of_sep {k : ℕ} (hsep : Sep H k) {T : Finset W} (hT : T.card < k) {a b : W}
    (ha : a ∉ T) (hb : b ∉ T) : Conn H T a b := by
  by_contra h
  have h1 := hsep (fun v => Conn H T a v) T a b (Conn.refl ha) ha h hb (by
    intro v w hv hvw
    by_cases hw : w ∈ T
    · exact Or.inr hw
    · exact Or.inl (hv.step hvw hw))
  omega

/-- The first vertex after the start that satisfies `P`, with the two parts covering the path. -/
theorem PL.first_hit_cov (P : W → Prop) : ∀ {l : List W} {a b : W}, PL H a b l → P b → a ≠ b →
    ∃ d l₁ l₂, PL H a d l₁ ∧ PL H d b l₂ ∧ P d ∧ d ≠ a ∧ (∀ w ∈ l₁, w ∈ l) ∧
      (∀ w ∈ l₁, w ≠ a → w ≠ d → ¬ P w) ∧ (∀ w ∈ l, w ∈ l₁ ∨ w ∈ l₂)
  | [], a, b, h, _, _ => by
    have := h.1
    simp at this
  | [x], a, b, h, _, hab => by
    obtain ⟨rfl, rfl⟩ := h.eq_of_single
    exact absurd rfl hab
  | x :: y :: t, a, b, h, hPb, hab => by
    obtain ⟨t', ht'⟩ := h.eq_cons
    have hxa : x = a := (List.cons.inj ht').1
    subst hxa
    obtain ⟨h', hadj⟩ := h.tail
    have hnd := h.nodup
    have hxnot : x ∉ y :: t := (List.nodup_cons.mp hnd).1
    have hxy : x ≠ y := fun e => hxnot (e ▸ List.mem_cons_self)
    by_cases hPy : P y
    · refine ⟨y, [x, y], y :: t, (PL.single y).cons hadj (by simpa using hxy), h', hPy,
        Ne.symm hxy, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]
          exact List.mem_cons_self
        · rw [List.mem_singleton.mp hw]
          exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro w hw hwa hwd
        rcases List.mem_cons.mp hw with hw | hw
        · exact absurd hw hwa
        · exact absurd (List.mem_singleton.mp hw) hwd
      · intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]
          exact Or.inl List.mem_cons_self
        · exact Or.inr hw
    · have hyb : y ≠ b := fun e => hPy (e ▸ hPb)
      obtain ⟨d, l₁, l₂, h1, h2, hPd, hdy, hs1, hint, hcov⟩ :=
        PL.first_hit_cov P h' hPb hyb
      have hxl₁ : x ∉ l₁ := fun hx => hxnot (hs1 x hx)
      refine ⟨d, x :: l₁, l₂, h1.cons hadj hxl₁, h2, hPd, ?_, ?_, ?_, ?_⟩
      · intro e
        rw [e] at h1
        exact hxl₁ h1.mem_right
      · intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs1 w hw)
      · intro w hw hwa hwd
        rcases List.mem_cons.mp hw with hw | hw
        · exact absurd hw hwa
        · by_cases hwy : w = y
          · rw [hwy]
            exact hPy
          · exact hint w hw hwy hwd
      · intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]
          exact Or.inl List.mem_cons_self
        · rcases hcov w hw with h3 | h3
          · exact Or.inl (List.mem_cons_of_mem _ h3)
          · exact Or.inr h3

/-- A sub-fan, possibly for another target set. -/
def Fan.sub {x : W} {Y : Finset W} (Φ : Fan H x Y) (E' : Finset W) (hE' : E' ⊆ Φ.ends)
    (Y₂ : Finset W) (hY₂ : ∀ e ∈ E', Leg H x Y₂ e (Φ.leg e)) : Fan H x Y₂ where
  ends := E'
  leg := Φ.leg
  hleg := hY₂
  hdisj := fun e he e' he' => Φ.hdisj e (hE' he) e' (hE' he')

theorem Fan.insert_leg [DecidableEq W] {x : W} {Y : Finset W} (Φ : Fan H x Y) {y : W}
    {L : List W} (hL : Leg H x Y y L) (hy : y ∉ Φ.ends)
    (hd : ∀ e ∈ Φ.ends, ∀ u ∈ L, u ∈ Φ.leg e → u = x) :
    ∃ Φ' : Fan H x Y, Φ'.ends = insert y Φ.ends ∧ Φ'.leg y = L ∧
      ∀ e ∈ Φ.ends, Φ'.leg e = Φ.leg e := by
  obtain ⟨leg', hy1, hy2⟩ : ∃ leg' : W → List W, leg' y = L ∧ ∀ e, e ≠ y → leg' e = Φ.leg e :=
    ⟨fun e => if e = y then L else Φ.leg e, if_pos rfl, fun e h => if_neg h⟩
  refine ⟨⟨insert y Φ.ends, leg', ?_, ?_⟩, rfl, hy1, ?_⟩
  · intro e he
    by_cases hey : e = y
    · rw [hey, hy1]
      exact hL
    · rw [hy2 e hey]
      exact Φ.hleg e ((Finset.mem_insert.mp he).resolve_left hey)
  · intro e he e' he' hne u hu hu'
    by_cases hey : e = y
    · rw [hey, hy1] at hu
      have he'y : e' ≠ y := fun h => hne (hey.trans h.symm)
      rw [hy2 e' he'y] at hu'
      exact hd e' ((Finset.mem_insert.mp he').resolve_left he'y) u hu hu'
    · rw [hy2 e hey] at hu
      by_cases he'y : e' = y
      · rw [he'y, hy1] at hu'
        exact hd e ((Finset.mem_insert.mp he).resolve_left hey) u hu' hu
      · rw [hy2 e' he'y] at hu'
        exact Φ.hdisj e ((Finset.mem_insert.mp he).resolve_left hey) e'
          ((Finset.mem_insert.mp he').resolve_left he'y) hne u hu hu'
  · intro e he
    have hey : e ≠ y := by
      intro h
      rw [h] at he
      exact hy he
    exact hy2 e hey

end FanLemma

end Wheel2602

namespace Wheel2602

section FanLemma2

variable {W : Type} {H : SimpleGraph W}

/-- Augmentation step of the fan lemma (after Böhme, Göring and Harant): a fan with fewer than
`m` legs can be enlarged by one leg, keeping its ends. -/
theorem fan_aug [Fintype W] [DecidableEq W] {x : W} {m : ℕ} :
    ∀ (n : ℕ) (Y : Finset W), (Finset.univ \ Y).card ≤ n → x ∉ Y →
      (∀ T : Finset W, T.card < m → x ∉ T → ∃ y ∈ Y, y ∉ T ∧ Conn H T x y) →
      ∀ Φ : Fan H x Y, Φ.ends.card < m →
        ∃ Φ' : Fan H x Y, Φ'.ends.card = Φ.ends.card + 1 ∧ Φ.ends ⊆ Φ'.ends := by
  intro n
  induction n with
  | zero =>
    intro Y hn hxY hNS Φ hΦ
    exfalso
    have h1 : x ∈ Finset.univ \ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxY⟩
    have h2 := Finset.card_pos.mpr ⟨x, h1⟩
    omega
  | succ n ih =>
    intro Y hn hxY hNS Φ hΦ
    have hEY : ∀ e ∈ Φ.ends, e ∈ Y := fun e he => (Φ.hleg e he).2.1
    have hxE : x ∉ Φ.ends := fun h => hxY (hEY x h)
    obtain ⟨y0, hy0Y, hy0E, hconn⟩ := hNS Φ.ends hΦ hxE
    obtain ⟨R0, hR0, hR0E⟩ := PL.of_conn hconn
    have hxy0 : x ≠ y0 := by
      intro h
      rw [← h] at hy0Y
      exact hxY hy0Y
    obtain ⟨y, R, R', hR, -, hyY, hyx, hRs, -, -, hRint⟩ :=
      PL.first_hit (fun v => v ∈ Y) hR0 hy0Y hxy0
    have hyE : y ∉ Φ.ends := hR0E y (hRs y hR.mem_right)
    have hRY : ∀ u ∈ R, u ∈ Y → u = y := by
      intro u hu huY
      by_contra huy
      by_cases hux : u = x
      · rw [hux] at huY
        exact hxY huY
      · exact hRint u hu hux huy huY
    have hRleg : Leg H x Y y R := ⟨hR, hyY, hRY⟩
    by_cases hA : ∀ e ∈ Φ.ends, ∀ u ∈ R, u ∈ Φ.leg e → u = x
    · obtain ⟨Φ', hE', -, -⟩ := Φ.insert_leg hRleg hyE hA
      refine ⟨Φ', ?_, ?_⟩
      · rw [hE', Finset.card_insert_of_notMem hyE]
      · rw [hE']
        exact Finset.subset_insert _ _
    · have hB : ∃ e ∈ Φ.ends, ∃ u ∈ R, u ∈ Φ.leg e ∧ u ≠ x := by
        by_contra hno
        apply hA
        intro e he u hu hul
        by_contra hux
        exact hno ⟨e, he, u, hu, hul, hux⟩
      obtain ⟨e0, he0, u0, hu0R, hu0l, hu0x⟩ := hB
      have hPx : ∃ e ∈ Φ.ends, x ∈ Φ.leg e := ⟨e0, he0, (Φ.hleg e0 he0).1.mem_left⟩
      have hPy : ¬ ∃ e ∈ Φ.ends, y ∈ Φ.leg e := by
        rintro ⟨e, he, hye⟩
        have hye' := (Φ.hleg e he).2.2 y hye hyY
        rw [hye'] at hyE
        exact hyE he
      obtain ⟨v, l₁, l₂, hl₁, hl₂, hPv, hvy, hls1, hlint, hlcov⟩ :=
        PL.first_hit_cov (fun v => ∃ e ∈ Φ.ends, v ∈ Φ.leg e) hR.reverse hPx hyx
      have hl₁R : ∀ u ∈ l₁, u ∈ R := fun u hu => List.mem_reverse.mp (hls1 u hu)
      have hl₁P : ∀ u ∈ l₁, (∃ e ∈ Φ.ends, u ∈ Φ.leg e) → u = v := by
        intro u hu hP
        by_contra huv
        by_cases huy : u = y
        · rw [huy] at hP
          exact hPy hP
        · exact hlint u hu huy huv hP
      have hvx : v ≠ x := by
        intro hvx
        rw [hvx] at hl₂ hl₁P
        rcases hlcov u0 (List.mem_reverse.mpr hu0R) with h | h
        · exact hu0x (hl₁P u0 h ⟨e0, he0, hu0l⟩)
        · exact hu0x (hl₂.self_eq u0 h)
      have hvR : v ∈ R := hl₁R v hl₁.mem_right
      have hvY : v ∉ Y := fun h => hvy (hRY v hvR h)
      obtain ⟨e₁, he₁, hve₁⟩ := hPv
      have hleg₁ := Φ.hleg e₁ he₁
      obtain ⟨p₁, p₂, -, hp₁, hp₂, hp12, hps1, hps2⟩ := hleg₁.1.split hve₁
      have hvR' : PL H v y l₁.reverse := hl₁.reverse
      have hxl₁ : x ∉ l₁ := fun h => hvx (hl₁P x h hPx).symm
      have hxp₂ : x ∉ p₂ := fun h => hvx (hp12 x hp₁.mem_left h).symm
      have hcardpos := Finset.card_pos.mpr ⟨e₁, he₁⟩
      obtain ⟨Y', hY'⟩ : ∃ Y' : Finset W, ∀ u, u ∈ Y' ↔ u ∈ Y ∨ u ∈ p₂ ∨ u ∈ l₁ :=
        ⟨Y ∪ p₂.toFinset ∪ l₁.toFinset, by
          intro u
          simp⟩
      have hxY' : x ∉ Y' := by
        rw [hY']
        rintro (h | h | h)
        · exact hxY h
        · exact hxp₂ h
        · exact hxl₁ h
      have hcardY' : (Finset.univ \ Y').card ≤ n := by
        have hsub : Finset.univ \ Y' ⊂ Finset.univ \ Y := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvY⟩,
              fun h => (Finset.mem_sdiff.mp h).2 ((hY' v).mpr (Or.inr (Or.inl hp₂.mem_left)))⟩
          · intro u hu
            rw [Finset.mem_sdiff] at hu ⊢
            exact ⟨hu.1, fun h => hu.2 ((hY' u).mpr (Or.inl h))⟩
        have := Finset.card_lt_card hsub
        omega
      have hNS' : ∀ T : Finset W, T.card < m → x ∉ T → ∃ y ∈ Y', y ∉ T ∧ Conn H T x y := by
        intro T hT hxT
        obtain ⟨y1, hy1, hy1T, hc⟩ := hNS T hT hxT
        exact ⟨y1, (hY' y1).mpr (Or.inl hy1), hy1T, hc⟩
      have hsub1 : ∀ e ∈ Φ.ends.erase e₁, Leg H x Y' e (Φ.leg e) := by
        intro e he
        obtain ⟨hee₁, heE⟩ := Finset.mem_erase.mp he
        have hl := Φ.hleg e heE
        refine ⟨hl.1, (hY' e).mpr (Or.inl hl.2.1), ?_⟩
        intro u hu huY'
        rcases (hY' u).mp huY' with h | h | h
        · exact hl.2.2 u hu h
        · exfalso
          have hux := Φ.hdisj e heE e₁ he₁ hee₁ u hu (hps2 u h)
          rw [hux] at h
          exact hxp₂ h
        · exfalso
          have huv := hl₁P u h ⟨e, heE, hu⟩
          rw [huv] at hu
          exact hvx (Φ.hdisj e heE e₁ he₁ hee₁ v hu hve₁)
      have hp₁leg : Leg H x Y' v p₁ := by
        refine ⟨hp₁, (hY' v).mpr (Or.inr (Or.inl hp₂.mem_left)), ?_⟩
        intro u hu huY'
        rcases (hY' u).mp huY' with h | h | h
        · exfalso
          have hue := hleg₁.2.2 u (hps1 u hu) h
          rw [hue] at hu
          have hev := hp12 e₁ hu hp₂.mem_right
          rw [← hev] at hvY
          exact hvY hleg₁.2.1
        · exact hp12 u hu h
        · exact hl₁P u h ⟨e₁, he₁, hps1 u hu⟩
      have hvE1 : v ∉ Φ.ends.erase e₁ := fun h => hvY (hEY v (Finset.mem_erase.mp h).2)
      obtain ⟨Φ₁, hΦ₁E, -, -⟩ := (Φ.sub (Φ.ends.erase e₁) (Finset.erase_subset _ _) Y'
        hsub1).insert_leg hp₁leg hvE1 (by
          intro e he u hu hul
          obtain ⟨hee₁, heE⟩ := Finset.mem_erase.mp he
          exact Φ.hdisj e₁ he₁ e heE (Ne.symm hee₁) u (hps1 u hu) hul)
      have hΦ₁E' : Φ₁.ends = insert v (Φ.ends.erase e₁) := hΦ₁E
      have hΦ₁card : Φ₁.ends.card = Φ.ends.card := by
        rw [hΦ₁E', Finset.card_insert_of_notMem hvE1, Finset.card_erase_of_mem he₁]
        omega
      obtain ⟨Φ₂, hΦ₂card, hΦ₂sub⟩ := ih Y' hcardY' hxY' hNS' Φ₁ (by
        rw [hΦ₁card]
        exact hΦ)
      have hex : ∃ y₂ ∈ Φ₂.ends, y₂ ∉ Φ₁.ends := by
        by_contra hno
        have hsub : Φ₂.ends ⊆ Φ₁.ends := by
          intro u hu
          by_contra h
          exact hno ⟨u, hu, h⟩
        have := Finset.card_le_card hsub
        omega
      obtain ⟨y₂, hy₂, hy₂not⟩ := hex
      have hvΦ₂ : v ∈ Φ₂.ends := hΦ₂sub (by
        rw [hΦ₁E']
        exact Finset.mem_insert_self _ _)
      have hEΦ₂ : Φ.ends.erase e₁ ⊆ Φ₂.ends := fun e he => hΦ₂sub (by
        rw [hΦ₁E']
        exact Finset.mem_insert_of_mem he)
      have hy₂v : y₂ ≠ v := by
        intro h
        apply hy₂not
        rw [hΦ₁E', h]
        exact Finset.mem_insert_self _ _
      have hy₂E : y₂ ∉ Φ.ends.erase e₁ := fun h => hy₂not (by
        rw [hΦ₁E']
        exact Finset.mem_insert_of_mem h)
      have hQ := Φ₂.hleg v hvΦ₂
      have hQ₂ := Φ₂.hleg y₂ hy₂
      have hy₂Y' := (hY' y₂).mp hQ₂.2.1
      have hsub3 : ∀ e ∈ Φ.ends.erase e₁, Leg H x Y e (Φ₂.leg e) := by
        intro e he
        have hl := Φ₂.hleg e (hEΦ₂ he)
        exact ⟨hl.1, hEY e (Finset.mem_erase.mp he).2,
          fun u hu huY => hl.2.2 u hu ((hY' u).mpr (Or.inl huY))⟩
      obtain ⟨Φ₃, hΦ₃E, hΦ₃leg⟩ : ∃ Φ₃ : Fan H x Y, Φ₃.ends = Φ.ends.erase e₁ ∧
          ∀ e, Φ₃.leg e = Φ₂.leg e := ⟨Φ₂.sub (Φ.ends.erase e₁) hEΦ₂ Y hsub3, rfl, fun _ => rfl⟩
      have he₁3 : e₁ ∉ Φ₃.ends := by
        rw [hΦ₃E]
        exact Finset.notMem_erase e₁ _
      have hfinish : ∀ (Φ₅ : Fan H x Y) (z : W), z ∉ Φ.ends →
          Φ₅.ends = insert z (insert e₁ (Φ.ends.erase e₁)) →
          Φ₅.ends.card = Φ.ends.card + 1 ∧ Φ.ends ⊆ Φ₅.ends := by
        intro Φ₅ z hz hE5
        have hins : insert e₁ (Φ.ends.erase e₁) = Φ.ends := Finset.insert_erase he₁
        rw [hE5, hins]
        exact ⟨Finset.card_insert_of_notMem hz, Finset.subset_insert _ _⟩
      by_cases hy₂p : y₂ ∈ p₂
      · -- the new end lies on the tail of the old leg
        obtain ⟨t₁, t₂, -, ht₁, ht₂, ht12, hts1, hts2⟩ := hp₂.split hy₂p
        have hApl : PL H x e₁ (Φ₂.leg y₂ ++ t₂.tail) := hQ₂.1.append ht₂ (by
          intro u hu1 hu2
          exact hQ₂.2.2 u hu1 ((hY' u).mpr (Or.inr (Or.inl (hts2 u hu2)))))
        have memA : ∀ u, u ∈ Φ₂.leg y₂ ++ t₂.tail ↔ u ∈ Φ₂.leg y₂ ∨ u ∈ t₂ :=
          fun u => hQ₂.1.mem_append ht₂
        have hAleg : Leg H x Y e₁ (Φ₂.leg y₂ ++ t₂.tail) := by
          refine ⟨hApl, hleg₁.2.1, ?_⟩
          intro u hu huY
          rcases (memA u).mp hu with h | h
          · have huy₂ := hQ₂.2.2 u h ((hY' u).mpr (Or.inl huY))
            rw [huy₂] at huY ⊢
            exact hleg₁.2.2 y₂ (hps2 y₂ hy₂p) huY
          · exact hleg₁.2.2 u (hps2 u (hts2 u h)) huY
        have hBpl : PL H x y (Φ₂.leg v ++ l₁.reverse.tail) := hQ.1.append hvR' (by
          intro u hu1 hu2
          rw [List.mem_reverse] at hu2
          exact hQ.2.2 u hu1 ((hY' u).mpr (Or.inr (Or.inr hu2))))
        have memB : ∀ u, u ∈ Φ₂.leg v ++ l₁.reverse.tail ↔ u ∈ Φ₂.leg v ∨ u ∈ l₁ := by
          intro u
          rw [hQ.1.mem_append hvR', List.mem_reverse]
        have hBleg : Leg H x Y y (Φ₂.leg v ++ l₁.reverse.tail) := by
          refine ⟨hBpl, hyY, ?_⟩
          intro u hu huY
          rcases (memB u).mp hu with h | h
          · exfalso
            have huv := hQ.2.2 u h ((hY' u).mpr (Or.inl huY))
            rw [huv] at huY
            exact hvY huY
          · exact hRY u (hl₁R u h) huY
        obtain ⟨Φ₄, hΦ₄E, hΦ₄e₁, hΦ₄old⟩ := Φ₃.insert_leg hAleg he₁3 (by
          intro e he u hu hul
          rw [hΦ₃E] at he
          rw [hΦ₃leg e] at hul
          have heΦ₂ := hEΦ₂ he
          have hey₂ : e ≠ y₂ := by
            intro h
            rw [h] at he
            exact hy₂E he
          rcases (memA u).mp hu with h | h
          · exact Φ₂.hdisj y₂ hy₂ e heΦ₂ (Ne.symm hey₂) u h hul
          · exfalso
            have hue := (Φ₂.hleg e heΦ₂).2.2 u hul ((hY' u).mpr (Or.inr (Or.inl (hts2 u h))))
            rw [hue] at h
            exact (Finset.mem_erase.mp he).1
              (hleg₁.2.2 e (hps2 e (hts2 e h)) (hEY e (Finset.mem_erase.mp he).2)))
        have hy4 : y ∉ Φ₄.ends := by
          rw [hΦ₄E, hΦ₃E]
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · rw [h] at hyE
            exact hyE he₁
          · exact hyE (Finset.mem_erase.mp h).2
        obtain ⟨Φ₅, hΦ₅E, -, -⟩ := Φ₄.insert_leg hBleg hy4 (by
          intro e he u hu hul
          rw [hΦ₄E] at he
          rcases Finset.mem_insert.mp he with he | he
          · rw [he, hΦ₄e₁] at hul
            rcases (memB u).mp hu with h | h
            · rcases (memA u).mp hul with h' | h'
              · exact Φ₂.hdisj v hvΦ₂ y₂ hy₂ (Ne.symm hy₂v) u h h'
              · exfalso
                have huv := hQ.2.2 u h ((hY' u).mpr (Or.inr (Or.inl (hts2 u h'))))
                rw [huv] at h'
                exact hy₂v (ht12 v ht₁.mem_left h').symm
            · exfalso
              rcases (memA u).mp hul with h' | h'
              · have huy₂ := hQ₂.2.2 u h' ((hY' u).mpr (Or.inr (Or.inr h)))
                rw [huy₂] at h
                exact hy₂v (hl₁P y₂ h ⟨e₁, he₁, hps2 y₂ hy₂p⟩)
              · have huv := hl₁P u h ⟨e₁, he₁, hps2 u (hts2 u h')⟩
                rw [huv] at h'
                exact hy₂v (ht12 v ht₁.mem_left h').symm
          · rw [hΦ₄old e he, hΦ₃leg e] at hul
            rw [hΦ₃E] at he
            have heΦ₂ := hEΦ₂ he
            have hev : e ≠ v := by
              intro h
              rw [h] at he
              exact hvE1 he
            rcases (memB u).mp hu with h | h
            · exact Φ₂.hdisj v hvΦ₂ e heΦ₂ (Ne.symm hev) u h hul
            · exfalso
              have hue := (Φ₂.hleg e heΦ₂).2.2 u hul ((hY' u).mpr (Or.inr (Or.inr h)))
              rw [hue] at h
              have hey := hRY e (hl₁R e h) (hEY e (Finset.mem_erase.mp he).2)
              rw [hey] at he
              exact hyE (Finset.mem_erase.mp he).2)
        obtain ⟨h1, h2⟩ := hfinish Φ₅ y hyE (by rw [hΦ₅E, hΦ₄E, hΦ₃E])
        exact ⟨Φ₅, h1, h2⟩
      · -- the new end is not on the tail of the old leg
        have hApl : PL H x e₁ (Φ₂.leg v ++ p₂.tail) := hQ.1.append hp₂ (by
          intro u hu1 hu2
          exact hQ.2.2 u hu1 ((hY' u).mpr (Or.inr (Or.inl hu2))))
        have memA : ∀ u, u ∈ Φ₂.leg v ++ p₂.tail ↔ u ∈ Φ₂.leg v ∨ u ∈ p₂ :=
          fun u => hQ.1.mem_append hp₂
        have hAleg : Leg H x Y e₁ (Φ₂.leg v ++ p₂.tail) := by
          refine ⟨hApl, hleg₁.2.1, ?_⟩
          intro u hu huY
          rcases (memA u).mp hu with h | h
          · exfalso
            have huv := hQ.2.2 u h ((hY' u).mpr (Or.inl huY))
            rw [huv] at huY
            exact hvY huY
          · exact hleg₁.2.2 u (hps2 u h) huY
        obtain ⟨Φ₄, hΦ₄E, hΦ₄e₁, hΦ₄old⟩ := Φ₃.insert_leg hAleg he₁3 (by
          intro e he u hu hul
          rw [hΦ₃E] at he
          rw [hΦ₃leg e] at hul
          have heΦ₂ := hEΦ₂ he
          have hev : e ≠ v := by
            intro h
            rw [h] at he
            exact hvE1 he
          rcases (memA u).mp hu with h | h
          · exact Φ₂.hdisj v hvΦ₂ e heΦ₂ (Ne.symm hev) u h hul
          · exfalso
            have hue := (Φ₂.hleg e heΦ₂).2.2 u hul ((hY' u).mpr (Or.inr (Or.inl h)))
            rw [hue] at h
            exact (Finset.mem_erase.mp he).1
              (hleg₁.2.2 e (hps2 e h) (hEY e (Finset.mem_erase.mp he).2)))
        have hy₂e₁ : y₂ ≠ e₁ := by
          intro h
          rw [h] at hy₂p
          exact hy₂p hp₂.mem_right
        by_cases hy₂Y : y₂ ∈ Y
        · have hBleg : Leg H x Y y₂ (Φ₂.leg y₂) :=
            ⟨hQ₂.1, hy₂Y, fun u hu huY => hQ₂.2.2 u hu ((hY' u).mpr (Or.inl huY))⟩
          have hy₂Φ : y₂ ∉ Φ.ends := by
            intro h
            exact hy₂E (Finset.mem_erase.mpr ⟨hy₂e₁, h⟩)
          have hy4 : y₂ ∉ Φ₄.ends := by
            rw [hΦ₄E, hΦ₃E]
            intro h
            rcases Finset.mem_insert.mp h with h | h
            · exact hy₂e₁ h
            · exact hy₂E h
          obtain ⟨Φ₅, hΦ₅E, -, -⟩ := Φ₄.insert_leg hBleg hy4 (by
            intro e he u hu hul
            rw [hΦ₄E] at he
            rcases Finset.mem_insert.mp he with he | he
            · rw [he, hΦ₄e₁] at hul
              rcases (memA u).mp hul with h' | h'
              · exact Φ₂.hdisj y₂ hy₂ v hvΦ₂ hy₂v u hu h'
              · exfalso
                have huy₂ := hQ₂.2.2 u hu ((hY' u).mpr (Or.inr (Or.inl h')))
                rw [huy₂] at h'
                exact hy₂p h'
            · rw [hΦ₄old e he, hΦ₃leg e] at hul
              rw [hΦ₃E] at he
              have hey₂ : e ≠ y₂ := by
                intro h
                rw [h] at he
                exact hy₂E he
              exact Φ₂.hdisj y₂ hy₂ e (hEΦ₂ he) (Ne.symm hey₂) u hu hul)
          obtain ⟨h1, h2⟩ := hfinish Φ₅ y₂ hy₂Φ (by rw [hΦ₅E, hΦ₄E, hΦ₃E])
          exact ⟨Φ₅, h1, h2⟩
        · have hy₂l : y₂ ∈ l₁ := by
            rcases hy₂Y' with h | h | h
            · exact absurd h hy₂Y
            · exact absurd h hy₂p
            · exact h
          obtain ⟨r₁, r₂, -, hr₁, hr₂, hr12, hrs1, hrs2⟩ :=
            hvR'.split (List.mem_reverse.mpr hy₂l)
          have hr₂l : ∀ u ∈ r₂, u ∈ l₁ := fun u hu => List.mem_reverse.mp (hrs2 u hu)
          have hvr₂ : v ∉ r₂ := fun h => hy₂v (hr12 v hr₁.mem_left h).symm
          have hBpl : PL H x y (Φ₂.leg y₂ ++ r₂.tail) := hQ₂.1.append hr₂ (by
            intro u hu1 hu2
            exact hQ₂.2.2 u hu1 ((hY' u).mpr (Or.inr (Or.inr (hr₂l u hu2)))))
          have memB : ∀ u, u ∈ Φ₂.leg y₂ ++ r₂.tail ↔ u ∈ Φ₂.leg y₂ ∨ u ∈ r₂ :=
            fun u => hQ₂.1.mem_append hr₂
          have hBleg : Leg H x Y y (Φ₂.leg y₂ ++ r₂.tail) := by
            refine ⟨hBpl, hyY, ?_⟩
            intro u hu huY
            rcases (memB u).mp hu with h | h
            · exfalso
              have huy₂ := hQ₂.2.2 u h ((hY' u).mpr (Or.inl huY))
              rw [huy₂] at huY
              exact hy₂Y huY
            · exact hRY u (hl₁R u (hr₂l u h)) huY
          have hy4 : y ∉ Φ₄.ends := by
            rw [hΦ₄E, hΦ₃E]
            intro h
            rcases Finset.mem_insert.mp h with h | h
            · rw [h] at hyE
              exact hyE he₁
            · exact hyE (Finset.mem_erase.mp h).2
          obtain ⟨Φ₅, hΦ₅E, -, -⟩ := Φ₄.insert_leg hBleg hy4 (by
            intro e he u hu hul
            rw [hΦ₄E] at he
            rcases Finset.mem_insert.mp he with he | he
            · rw [he, hΦ₄e₁] at hul
              rcases (memB u).mp hu with h | h
              · rcases (memA u).mp hul with h' | h'
                · exact Φ₂.hdisj y₂ hy₂ v hvΦ₂ hy₂v u h h'
                · exfalso
                  have huy₂ := hQ₂.2.2 u h ((hY' u).mpr (Or.inr (Or.inl h')))
                  rw [huy₂] at h'
                  exact hy₂p h'
              · exfalso
                rcases (memA u).mp hul with h' | h'
                · have huv := hQ.2.2 u h' ((hY' u).mpr (Or.inr (Or.inr (hr₂l u h))))
                  rw [huv] at h
                  exact hvr₂ h
                · have huv := hl₁P u (hr₂l u h) ⟨e₁, he₁, hps2 u h'⟩
                  rw [huv] at h
                  exact hvr₂ h
            · rw [hΦ₄old e he, hΦ₃leg e] at hul
              rw [hΦ₃E] at he
              have heΦ₂ := hEΦ₂ he
              have hey₂ : e ≠ y₂ := by
                intro h
                rw [h] at he
                exact hy₂E he
              rcases (memB u).mp hu with h | h
              · exact Φ₂.hdisj y₂ hy₂ e heΦ₂ (Ne.symm hey₂) u h hul
              · exfalso
                have hue := (Φ₂.hleg e heΦ₂).2.2 u hul
                  ((hY' u).mpr (Or.inr (Or.inr (hr₂l u h))))
                rw [hue] at h
                have hey := hRY e (hl₁R e (hr₂l e h)) (hEY e (Finset.mem_erase.mp he).2)
                rw [hey] at he
                exact hyE (Finset.mem_erase.mp he).2)
          obtain ⟨h1, h2⟩ := hfinish Φ₅ y hyE (by rw [hΦ₅E, hΦ₄E, hΦ₃E])
          exact ⟨Φ₅, h1, h2⟩

/-- The fan lemma. -/
theorem fan_exists [Fintype W] [DecidableEq W] {k : ℕ} (hsep : Sep H k) (x : W)
    (Y : Finset W) (hxY : x ∉ Y) (hY : k ≤ Y.card) : ∃ Φ : Fan H x Y, Φ.ends.card = k := by
  have hNS : ∀ T : Finset W, T.card < k → x ∉ T → ∃ y ∈ Y, y ∉ T ∧ Conn H T x y := by
    intro T hT hxT
    obtain ⟨y, hy, hyT⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : T.card < Y.card)
    exact ⟨y, hy, hyT, conn_of_sep hsep hT hxT hyT⟩
  have key : ∀ j, j ≤ k → ∃ Φ : Fan H x Y, Φ.ends.card = j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨⟨∅, fun _ => [], fun e he => absurd he (Finset.notMem_empty e),
        fun e he => absurd he (Finset.notMem_empty e)⟩, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨Φ, hΦ⟩ := ih (by omega)
      obtain ⟨Φ', hΦ', -⟩ := fan_aug (Finset.univ \ Y).card Y le_rfl hxY hNS Φ (by omega)
      exact ⟨Φ', by omega⟩
  exact key k le_rfl

end FanLemma2

end Wheel2602

namespace Wheel2602

section Concrete

variable {W : Type} [DecidableEq W] {H : SimpleGraph W}

theorem idx_lt {Z : List W} {a : W} (h : a ∈ Z) : Z.idxOf a < Z.length :=
  List.idxOf_lt_length_of_mem h

theorem idx_inj {Z : List W} {a b : W} (ha : a ∈ Z) (hb : b ∈ Z)
    (h : Z.idxOf a = Z.idxOf b) : a = b := by
  have h1 : Z[Z.idxOf a]? = some a := List.getElem?_idxOf ha
  have h2 : Z[Z.idxOf b]? = some b := List.getElem?_idxOf hb
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

theorem getElem?_iff_idx {Z : List W} (hZ : Z.Nodup) {i : ℕ} {v : W} :
    Z[i]? = some v ↔ v ∈ Z ∧ Z.idxOf v = i := by
  constructor
  · intro h
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · rw [← hv]
      exact List.getElem_mem hi
    · rw [← hv]
      exact hZ.idxOf_getElem i hi
  · rintro ⟨hv, rfl⟩
    exact List.getElem?_idxOf hv

theorem mem_take_idx {Z : List W} (hZ : Z.Nodup) {n : ℕ} {v : W} :
    v ∈ Z.take n ↔ v ∈ Z ∧ Z.idxOf v < n := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_take] at hi
    by_cases hin : i < n
    · rw [if_pos hin] at hi
      obtain ⟨hv, hidx⟩ := (getElem?_iff_idx hZ).mp hi
      exact ⟨hv, by omega⟩
    · rw [if_neg hin] at hi
      cases hi
  · rintro ⟨hv, hlt⟩
    refine ⟨Z.idxOf v, ?_⟩
    rw [List.getElem?_take, if_pos hlt]
    exact List.getElem?_idxOf hv

theorem mem_drop_idx {Z : List W} (hZ : Z.Nodup) {n : ℕ} {v : W} :
    v ∈ Z.drop n ↔ v ∈ Z ∧ n ≤ Z.idxOf v := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_drop] at hi
    obtain ⟨hv, hidx⟩ := (getElem?_iff_idx hZ).mp hi
    exact ⟨hv, by omega⟩
  · rintro ⟨hv, hle⟩
    refine ⟨Z.idxOf v - n, ?_⟩
    rw [List.getElem?_drop]
    have h1 : n + (Z.idxOf v - n) = Z.idxOf v := by omega
    rw [h1]
    exact List.getElem?_idxOf hv

theorem mem_seg_idx {Z : List W} (hZ : Z.Nodup) {i m : ℕ} {v : W} :
    v ∈ (Z.drop i).take m ↔ v ∈ Z ∧ i ≤ Z.idxOf v ∧ Z.idxOf v < i + m := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [List.getElem?_take] at hj
    by_cases hjm : j < m
    · rw [if_pos hjm, List.getElem?_drop] at hj
      obtain ⟨hv, hidx⟩ := (getElem?_iff_idx hZ).mp hj
      exact ⟨hv, by omega, by omega⟩
    · rw [if_neg hjm] at hj
      cases hj
  · rintro ⟨hv, h1, h2⟩
    refine ⟨Z.idxOf v - i, ?_⟩
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]
    have h3 : i + (Z.idxOf v - i) = Z.idxOf v := by omega
    rw [h3]
    exact List.getElem?_idxOf hv

/-- Forward distance between two vertices of a list read cyclically. -/
def fdL (Z : List W) (a b : W) : ℕ :=
  if Z.idxOf a ≤ Z.idxOf b then Z.idxOf b - Z.idxOf a
  else Z.idxOf b + Z.length - Z.idxOf a

/-- Forward arc between two vertices of a list read cyclically. -/
def arcL (Z : List W) (a b : W) : List W :=
  if Z.idxOf a ≤ Z.idxOf b then (Z.drop (Z.idxOf a)).take (Z.idxOf b - Z.idxOf a + 1)
  else Z.drop (Z.idxOf a) ++ Z.take (Z.idxOf b + 1)

theorem mem_arcL {Z : List W} (hZ : Z.Nodup) {a b : W} (ha : a ∈ Z) (hb : b ∈ Z) (v : W) :
    v ∈ arcL Z a b ↔ v ∈ Z ∧ fdL Z a v ≤ fdL Z a b := by
  have hla := idx_lt ha
  have hlb := idx_lt hb
  unfold arcL fdL
  by_cases hab : Z.idxOf a ≤ Z.idxOf b
  · rw [if_pos hab, if_pos hab, mem_seg_idx hZ]
    constructor
    · rintro ⟨hv, h1, h2⟩
      refine ⟨hv, ?_⟩
      rw [if_pos h1]
      omega
    · rintro ⟨hv, h⟩
      have hlv := idx_lt hv
      by_cases h1 : Z.idxOf a ≤ Z.idxOf v
      · rw [if_pos h1] at h
        exact ⟨hv, h1, by omega⟩
      · rw [if_neg h1] at h
        omega
  · rw [if_neg hab, if_neg hab, List.mem_append, mem_drop_idx hZ, mem_take_idx hZ]
    constructor
    · rintro (⟨hv, h1⟩ | ⟨hv, h1⟩)
      · refine ⟨hv, ?_⟩
        have hlv := idx_lt hv
        rw [if_pos h1]
        omega
      · refine ⟨hv, ?_⟩
        have hlv := idx_lt hv
        by_cases h2 : Z.idxOf a ≤ Z.idxOf v
        · rw [if_pos h2]
          omega
        · rw [if_neg h2]
          omega
    · rintro ⟨hv, h⟩
      have hlv := idx_lt hv
      by_cases h1 : Z.idxOf a ≤ Z.idxOf v
      · exact Or.inl ⟨hv, h1⟩
      · rw [if_neg h1] at h
        exact Or.inr ⟨hv, by omega⟩

theorem pl_arcL {Z : List W} (hc : IsCyc H Z) {a b : W} (ha : a ∈ Z) (hb : b ∈ Z) :
    PL H a b (arcL Z a b) := by
  obtain ⟨z0, z1, hpl, hadj, hlen⟩ := hc
  have hla := idx_lt ha
  have hlb := idx_lt hb
  have h_a : Z[Z.idxOf a]? = some a := List.getElem?_idxOf ha
  have h_b : Z[Z.idxOf b]? = some b := List.getElem?_idxOf hb
  unfold arcL
  by_cases hab : Z.idxOf a ≤ Z.idxOf b
  · rw [if_pos hab]
    refine ⟨?_, ?_, (hpl.chain.drop _).take _,
      hpl.nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))⟩
    · rw [List.head?_take, if_neg (by omega), List.head?_drop]
      exact h_a
    · rw [List.getLast?_take, if_neg (by omega), List.getElem?_drop]
      have h1 : Z.idxOf a + (Z.idxOf b - Z.idxOf a + 1 - 1) = Z.idxOf b := by omega
      rw [h1, h_b]
      rfl
  · rw [if_neg hab]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.head?_append, List.head?_drop, h_a]
      rfl
    · rw [List.getLast?_append, List.getLast?_take, if_neg (by omega)]
      have h1 : Z.idxOf b + 1 - 1 = Z.idxOf b := by omega
      rw [h1, h_b]
      rfl
    · refine (hpl.chain.drop _).append (hpl.chain.take _) ?_
      intro x hx y hy
      rw [List.getLast?_drop, if_neg (by omega)] at hx
      rw [List.head?_take, if_neg (by omega)] at hy
      have hx' : x = z1 := by
        have h := hpl.2.1
        rw [Option.mem_def] at hx
        rw [hx] at h
        exact Option.some.inj h
      have hy' : y = z0 := by
        have h := hpl.1
        rw [Option.mem_def] at hy
        rw [hy] at h
        exact Option.some.inj h
      rw [hx', hy']
      exact hadj
    · refine List.nodup_append.mpr ⟨hpl.nodup.sublist (List.drop_sublist _ _),
        hpl.nodup.sublist (List.take_sublist _ _), ?_⟩
      intro v hv w hw hvw
      rw [← hvw] at hw
      have h1 := ((mem_drop_idx hpl.nodup).mp hv).2
      have h2 := ((mem_take_idx hpl.nodup).mp hw).2
      omega

/-- The cyclic structure of a cycle list. -/
theorem circ_exists {Z : List W} (hc : IsCyc H Z) : ∃ C : Circ H, ∀ v, C.mem v ↔ v ∈ Z := by
  have hZ := hc.nodup
  refine ⟨⟨fun v => v ∈ Z, Z.length, fdL Z, arcL Z, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v => Iff.rfl⟩
  · intro a _
    unfold fdL
    rw [if_pos le_rfl]
    omega
  · intro a b ha hb
    have h1 := idx_lt ha
    have h2 := idx_lt hb
    unfold fdL
    split_ifs <;> omega
  · intro a b ha hb hab
    have h1 := idx_lt ha
    have h2 := idx_lt hb
    have h3 : Z.idxOf a ≠ Z.idxOf b := fun h => hab (idx_inj ha hb h)
    unfold fdL
    split_ifs <;> omega
  · intro a b e ha hb he
    have h1 := idx_lt ha
    have h2 := idx_lt hb
    have h3 := idx_lt he
    unfold fdL
    split_ifs <;> omega
  · intro a b ha hb v
    exact mem_arcL hZ ha hb v
  · intro a b ha hb
    exact pl_arcL hc ha hb

end Concrete

end Wheel2602

namespace Wheel2602

section Config

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

omit [Fintype W] [DecidableEq W] in
/-- Some cycle exists. -/
theorem exists_cyc {k : ℕ} (hk : 3 ≤ k) (hsep : Sep H k) (X : Finset W) (hX : X.card = k + 1) :
    ∃ Z, IsCyc H Z := by
  classical
  obtain ⟨a, ha⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
  have hnb : ∃ b, H.Adj a b := by
    by_contra hno
    obtain ⟨u, hu, hua⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) a
    have h1 := hsep (fun v => v = a) ∅ a u rfl (Finset.notMem_empty a) hua
      (Finset.notMem_empty u) (by
        intro v w hv hvw
        rw [hv] at hvw
        exact absurd ⟨w, hvw⟩ hno)
    rw [Finset.card_empty] at h1
    omega
  obtain ⟨b, hab⟩ := hnb
  have hnb2 : ∃ b₂, b₂ ≠ b ∧ H.Adj a b₂ := by
    by_contra hno
    have hcard : 0 < ((X.erase a).erase b).card := by
      have h1 : (X.erase a).card = k := by
        rw [Finset.card_erase_of_mem ha, hX]
        omega
      have h2 := Finset.pred_card_le_card_erase (s := X.erase a) (a := b)
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
    have hub : u ≠ b := (Finset.mem_erase.mp hu).1
    have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have h1 := hsep (fun v => v = a) {b} a u rfl (by simpa using hab.ne) hua
      (by simpa using hub) (by
        intro v w hv hvw
        rw [hv] at hvw
        right
        by_contra hwb
        exact hno ⟨w, by simpa using hwb, hvw⟩)
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨b₂, hb₂b, hab₂⟩ := hnb2
  have hconn : Conn H {a} b b₂ := conn_of_sep hsep (by
    rw [Finset.card_singleton]
    omega) (by simpa using hab.ne.symm) (by simpa using hab₂.ne.symm)
  obtain ⟨P, hP, hPa⟩ := PL.of_conn hconn
  have haP : a ∉ P := fun h => hPa a h (Finset.mem_singleton_self a)
  refine ⟨a :: P, a, b₂, hP.cons hab haP, hab₂.symm, ?_⟩
  exact three_le_length List.mem_cons_self (List.mem_cons_of_mem _ hP.mem_left)
    (List.mem_cons_of_mem _ hP.mem_right) hab.ne hab₂.ne (Ne.symm hb₂b)

/-- One step of the bridge-shrinking argument: either the configuration around `x` exists, or
the cycle can be rerouted through the class of `x`. -/
theorem config_step {k : ℕ} (hk : 3 ≤ k) (hsep : Sep H k) (X : Finset W) (hX : X.card = k + 1)
    {Z : List W} (hZ : IsCyc H Z) {x : W} (hx : x ∈ X) (hxZ : x ∉ Z) :
    (∃ (S : Finset W) (C : Circ H), Ctx H k X S x C) ∨
    (∃ Z', IsCyc H Z' ∧ (∀ y ∈ X, y ∈ Z → y ∈ Z') ∧
      ((∃ y ∈ X, y ∉ Z ∧ y ∈ Z') ∨
        (x ∉ Z' ∧ (comp H Z'.toFinset x).card < (comp H Z.toFinset x).card))) := by
  classical
  obtain ⟨C, hCmem⟩ := circ_exists hZ
  have hZnd := hZ.nodup
  have hxT : x ∉ Z.toFinset := by simpa using hxZ
  obtain ⟨att, hatt⟩ : ∃ att : Finset W,
      ∀ v, v ∈ att ↔ v ∈ Z ∧ ∃ u, Conn H Z.toFinset x u ∧ H.Adj u v :=
    ⟨Finset.univ.filter (fun v => v ∈ Z ∧ ∃ u, Conn H Z.toFinset x u ∧ H.Adj u v), by
      intro v
      simp⟩
  have hDZ : ∀ u, Conn H Z.toFinset x u → u ∉ Z :=
    fun u hu h => hu.right (List.mem_toFinset.mpr h)
  have hmemC : ∀ v, v ∈ Z → C.mem v := fun v hv => (hCmem v).mpr hv
  have hattZ : ∀ a ∈ att, a ∈ Z := fun a ha => ((hatt a).mp ha).1
  by_cases hpair : ∃ n a a', a ∈ att ∧ a' ∈ att ∧ a ≠ a' ∧ C.fd a a' = n ∧
      ∀ y ∈ X, y ∈ Z → ¬ (0 < C.fd a y ∧ C.fd a y < C.fd a a')
  · right
    obtain ⟨n, ⟨a, a', ha, ha', hne, hfd, hfree⟩, hmin⟩ : ∃ n,
        (∃ a a', a ∈ att ∧ a' ∈ att ∧ a ≠ a' ∧ C.fd a a' = n ∧
          ∀ y ∈ X, y ∈ Z → ¬ (0 < C.fd a y ∧ C.fd a y < C.fd a a')) ∧
        ∀ n' < n, ¬ ∃ a a', a ∈ att ∧ a' ∈ att ∧ a ≠ a' ∧ C.fd a a' = n' ∧
          ∀ y ∈ X, y ∈ Z → ¬ (0 < C.fd a y ∧ C.fd a y < C.fd a a') :=
      ⟨Nat.find hpair, Nat.find_spec hpair, fun n' hn' => Nat.find_min hpair hn'⟩
    obtain ⟨haZ, u, hu, hua⟩ := (hatt a).mp ha
    obtain ⟨ha'Z, u', hu', hu'a'⟩ := (hatt a').mp ha'
    have ham := hmemC a haZ
    have ha'm := hmemC a' ha'Z
    have hinner : ∀ w ∈ att, ¬ (0 < C.fd a w ∧ C.fd a w < C.fd a a') := by
      rintro w hw ⟨h1, h2⟩
      have hwZ := hattZ w hw
      have haw : a ≠ w := by
        intro h
        rw [← h, C.fd_self a ham] at h1
        omega
      refine hmin (C.fd a w) (by omega) ⟨a, w, ha, hw, haw, rfl, ?_⟩
      rintro y hy hyZ ⟨g1, g2⟩
      exact hfree y hy hyZ ⟨g1, by omega⟩
    have huu' : Conn H Z.toFinset u u' := hu.symm.trans hu'
    obtain ⟨P, hP, hPZ⟩ := PL.of_conn huu'
    have hPoff : ∀ v ∈ P, v ∉ Z := fun v hv h => hPZ v hv (List.mem_toFinset.mpr h)
    have haP : a ∉ P := fun h => hPoff a h haZ
    have hP1 : PL H a u' (a :: P) := hP.cons hua.symm haP
    have hArc : PL H a' a (C.arc a' a) := C.pl_arc a' a ha'm ham
    have marc : ∀ v, v ∈ C.arc a' a ↔ v ∈ Z ∧ ¬ (0 < C.fd a v ∧ C.fd a v < C.fd a a') := by
      intro v
      rw [C.mem_arc a' a ha'm ham, hCmem]
      constructor
      · rintro ⟨hv, h⟩
        refine ⟨hv, ?_⟩
        have hvm := hmemC v hv
        have b1 := C.fd_add a a' v ham ha'm hvm
        have b2 := C.fd_sum ham ha'm hne
        have b3 := C.fd_lt a' v ha'm hvm
        have b4 := C.fd_lt a v ham hvm
        omega
      · rintro ⟨hv, h⟩
        refine ⟨hv, ?_⟩
        have hvm := hmemC v hv
        have b1 := C.fd_add a a' v ham ha'm hvm
        have b2 := C.fd_sum ham ha'm hne
        have b3 := C.fd_lt a' v ha'm hvm
        have b4 := C.fd_lt a v ham hvm
        have b5 := C.fd_pos a a' ham ha'm hne
        omega
    have hZ'pl : PL H a' u' (C.arc a' a ++ (a :: P).tail) := hArc.append hP1 (by
      intro v hv1 hv2
      have hvZ := ((marc v).mp hv1).1
      rcases List.mem_cons.mp hv2 with h | h
      · exact h
      · exact absurd hvZ (hPoff v h))
    have memZ' : ∀ v, v ∈ C.arc a' a ++ (a :: P).tail ↔ v ∈ C.arc a' a ∨ v ∈ P := by
      intro v
      rw [hArc.mem_append hP1, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · rw [h]
          exact Or.inl hArc.mem_right
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    have huP : u ∈ P := hP.mem_left
    have huoff := hPoff u huP
    have hZ'cyc : IsCyc H (C.arc a' a ++ (a :: P).tail) := by
      refine ⟨a', u', hZ'pl, hu'a', ?_⟩
      have h1 : a' ≠ u := by
        intro h
        rw [h] at ha'Z
        exact huoff ha'Z
      have h2 : a ≠ u := by
        intro h
        rw [h] at haZ
        exact huoff haZ
      exact three_le_length hZ'pl.mem_left ((memZ' a).mpr (Or.inl hArc.mem_right))
        ((memZ' u).mpr (Or.inr huP)) (Ne.symm hne) h1 h2
    refine ⟨_, hZ'cyc, ?_, ?_⟩
    · intro y hy hyZ
      exact (memZ' y).mpr (Or.inl ((marc y).mpr ⟨hyZ, hfree y hy hyZ⟩))
    · by_cases hPX : ∃ y ∈ P, y ∈ X
      · obtain ⟨y, hyP, hyX⟩ := hPX
        exact Or.inl ⟨y, hyX, hPoff y hyP, (memZ' y).mpr (Or.inr hyP)⟩
      · right
        have hxP : x ∉ P := fun h => hPX ⟨x, h, hx⟩
        have hxZ' : x ∉ C.arc a' a ++ (a :: P).tail := by
          rw [memZ']
          rintro (h | h)
          · exact hxZ ((marc x).mp h).1
          · exact hxP h
        refine ⟨hxZ', ?_⟩
        have hsubset : ∀ v, Conn H (C.arc a' a ++ (a :: P).tail).toFinset x v →
            Conn H Z.toFinset x v ∧ v ∉ P := by
          intro v hv
          refine hv.closed (F := fun v => Conn H Z.toFinset x v ∧ v ∉ P)
            ⟨Conn.refl hxT, hxP⟩ ?_
          intro v w hvF hvw hw
          have hwZ' : w ∉ C.arc a' a ++ (a :: P).tail := fun h => hw (List.mem_toFinset.mpr h)
          have hwP : w ∉ P := fun h => hwZ' ((memZ' w).mpr (Or.inr h))
          refine ⟨?_, hwP⟩
          by_cases hwZ : w ∈ Z
          · exfalso
            have hwatt : w ∈ att := (hatt w).mpr ⟨hwZ, v, hvF.1, hvw⟩
            have hwarc : w ∉ C.arc a' a := fun h => hwZ' ((memZ' w).mpr (Or.inl h))
            have hbetween : 0 < C.fd a w ∧ C.fd a w < C.fd a a' := by
              by_contra hcon
              exact hwarc ((marc w).mpr ⟨hwZ, hcon⟩)
            exact hinner w hwatt hbetween
          · exact hvF.1.step hvw (by simpa using hwZ)
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨u, mem_comp.mpr hu, fun h => (hsubset u (mem_comp.mp h)).2 huP⟩
        · intro v hv
          exact mem_comp.mpr (hsubset v (mem_comp.mp hv)).1
  · left
    have hnp : ∀ a ∈ att, ∀ a' ∈ att, a ≠ a' →
        ∃ y ∈ X, y ∈ Z ∧ 0 < C.fd a y ∧ C.fd a y < C.fd a a' := by
      intro a ha a' ha' hne
      by_contra hno
      apply hpair
      refine ⟨C.fd a a', a, a', ha, ha', hne, rfl, ?_⟩
      rintro y hy hyZ ⟨h1, h2⟩
      exact hno ⟨y, hy, hyZ, h1, h2⟩
    have hlenZ : 3 ≤ Z.length := by
      obtain ⟨_, _, _, _, h⟩ := hZ
      exact h
    have hu0 : ∃ u0 ∈ Z, u0 ∉ att := by
      by_contra hall
      have hall' : ∀ v ∈ Z, v ∈ att := by
        intro v hv
        by_contra h
        exact hall ⟨v, hv, h⟩
      obtain ⟨a, haZ⟩ : ∃ a, a ∈ Z := List.exists_mem_of_length_pos (by omega)
      have hne : (Z.toFinset.erase a).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr haZ),
          List.toFinset_card_of_nodup hZnd]
        omega
      obtain ⟨a', ha'e, ha'min⟩ := Finset.exists_min_image _ (fun v => C.fd a v) hne
      obtain ⟨ha'a, ha'Z⟩ := Finset.mem_erase.mp ha'e
      have ha'Z' := List.mem_toFinset.mp ha'Z
      obtain ⟨y, hy, hyZ, h1, h2⟩ := hnp a (hall' a haZ) a' (hall' a' ha'Z') (Ne.symm ha'a)
      have hya : y ≠ a := by
        intro h
        rw [h, C.fd_self a (hmemC a haZ)] at h1
        omega
      have h3 := ha'min y (Finset.mem_erase.mpr ⟨hya, List.mem_toFinset.mpr hyZ⟩)
      omega
    obtain ⟨u0, hu0Z, hu0att⟩ := hu0
    have hattk : k ≤ att.card := by
      refine hsep (fun v => Conn H Z.toFinset x v) att x u0 (Conn.refl hxT)
        (fun h => hxZ (hattZ x h)) (fun h => hDZ u0 h hu0Z) hu0att ?_
      intro v w hv hvw
      by_cases hwZ : w ∈ Z
      · exact Or.inr ((hatt w).mpr ⟨hwZ, v, hv, hvw⟩)
      · exact Or.inl (hv.step hvw (by simpa using hwZ))
    obtain ⟨XZ, hXZ⟩ : ∃ XZ : Finset W, ∀ y, y ∈ XZ ↔ y ∈ X ∧ y ∈ Z :=
      ⟨X.filter (fun y => y ∈ Z), by
        intro y
        simp⟩
    have hXZne : XZ.Nonempty := by
      obtain ⟨a, ha⟩ : att.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a', ha', haa'⟩ := Finset.exists_mem_ne (by omega : 1 < att.card) a
      obtain ⟨y, hy, hyZ, -, -⟩ := hnp a ha a' ha' (Ne.symm haa')
      exact ⟨y, (hXZ y).mpr ⟨hy, hyZ⟩⟩
    have hφ : ∀ a, ∃ y, y ∈ XZ ∧ ∀ y' ∈ XZ, C.fd a y ≤ C.fd a y' := by
      intro a
      obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image XZ (fun y => C.fd a y) hXZne
      exact ⟨y, hy, hymin⟩
    choose φ hφ1 hφ2 using hφ
    have hφm : ∀ a, C.mem (φ a) := fun a => hmemC (φ a) ((hXZ _).mp (hφ1 a)).2
    have hφkey : ∀ a ∈ att, ∀ a' ∈ att, a ≠ a' → φ a = φ a' →
        C.fd a' (φ a) ≤ C.fd a (φ a) → False := by
      intro a ha a' ha' hne heq hle
      have ham := hmemC a (hattZ a ha)
      have ha'm := hmemC a' (hattZ a' ha')
      obtain ⟨y, hy, hyZ, h1, h2⟩ := hnp a ha a' ha' hne
      have hy' := hφ2 a y ((hXZ y).mpr ⟨hy, hyZ⟩)
      have b1 := C.fd_add a a' (φ a) ham ha'm (hφm a)
      have b4 := C.fd_lt a a' ham ha'm
      omega
    have hφinj : ∀ a ∈ att, ∀ a' ∈ att, φ a = φ a' → a = a' := by
      intro a ha a' ha' heq
      by_contra hne
      rcases Nat.le_total (C.fd a' (φ a)) (C.fd a (φ a)) with h | h
      · exact hφkey a ha a' ha' hne heq h
      · refine hφkey a' ha' a ha (Ne.symm hne) heq.symm ?_
        rw [← heq]
        exact h
    have hφinjOn : Set.InjOn φ (att : Set W) :=
      fun a ha a' ha' h => hφinj a (Finset.mem_coe.mp ha) a' (Finset.mem_coe.mp ha') h
    have hcard1 : att.card ≤ XZ.card :=
      Finset.card_le_card_of_injOn φ (fun a _ => hφ1 a) hφinjOn
    have hXZsub : XZ ⊆ X.erase x := by
      intro y hy
      obtain ⟨hyX, hyZ⟩ := (hXZ y).mp hy
      refine Finset.mem_erase.mpr ⟨?_, hyX⟩
      intro h
      rw [h] at hyZ
      exact hxZ hyZ
    have hXecard : (X.erase x).card = k := by
      rw [Finset.card_erase_of_mem hx, hX]
      omega
    have hcard2 : XZ.card ≤ k := by
      have := Finset.card_le_card hXZsub
      omega
    have hattcard : att.card = k := by omega
    have hXZeq : XZ = X.erase x := Finset.eq_of_subset_of_card_le hXZsub (by omega)
    have hXonZ : ∀ y ∈ X, y ≠ x → y ∈ Z := by
      intro y hy hyx
      have h1 : y ∈ XZ := by
        rw [hXZeq]
        exact Finset.mem_erase.mpr ⟨hyx, hy⟩
      exact ((hXZ y).mp h1).2
    have hφsurj : ∀ y ∈ XZ, ∃ a ∈ att, φ a = y := by
      have himg : att.image φ = XZ := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          exact hφ1 a
        · rw [Finset.card_image_of_injOn hφinjOn]
          omega
      intro y hy
      rw [← himg] at hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a, ha, rfl⟩
    have hbefore : ∀ p, p ∈ Z → p ∈ XZ → ∀ yp ∈ XZ, yp ≠ p →
        ∀ a' ∈ att, φ a' = yp → C.fd p a' ≤ C.fd p yp := by
      intro p hpZ hpXZ yp hyp hypp a' ha' hφa'
      by_contra hgt
      have hpm := hmemC p hpZ
      have hym := hmemC yp ((hXZ yp).mp hyp).2
      have ha'm := hmemC a' (hattZ a' ha')
      have hmin := hφ2 a' p hpXZ
      rw [hφa'] at hmin
      have ha'p : a' ≠ p := by
        intro h
        rw [h, C.fd_self p hpm] at hgt
        omega
      have hypa' : yp ≠ a' := by
        intro h
        rw [h] at hgt
        omega
      have b0 := C.fd_pos p yp hpm hym (Ne.symm hypp)
      have b1 := C.fd_add p yp a' hpm hym ha'm
      have b2 := C.fd_sum ha'm hpm ha'p
      have b3 := C.fd_sum hym ha'm hypa'
      have b4 := C.fd_lt yp a' hym ha'm
      omega
    have hSX : ∀ s ∈ att, s ∉ X := by
      intro s hs hsX
      have hsZ := hattZ s hs
      have hsXZ : s ∈ XZ := (hXZ s).mpr ⟨hsX, hsZ⟩
      have hsm := hmemC s hsZ
      have hne2 : (XZ.erase s).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hsXZ]
        omega
      obtain ⟨yp, hype, hypmin⟩ := Finset.exists_min_image _ (fun y => C.fd s y) hne2
      obtain ⟨hyps, hypXZ⟩ := Finset.mem_erase.mp hype
      obtain ⟨a', ha', hφa'⟩ := hφsurj yp hypXZ
      have hle := hbefore s hsZ hsXZ yp hypXZ hyps a' ha' hφa'
      have hφs : φ s = s := by
        have h0 := hφ2 s s hsXZ
        rw [C.fd_self s hsm] at h0
        by_contra hne3
        have := C.fd_pos s (φ s) hsm (hφm s) (Ne.symm hne3)
        omega
      have ha's : a' ≠ s := by
        intro h
        rw [h, hφs] at hφa'
        exact hyps hφa'.symm
      obtain ⟨y, hy, hyZ, h1, h2⟩ := hnp s hs a' ha' (Ne.symm ha's)
      have hys : y ≠ s := by
        intro h
        rw [h, C.fd_self s hsm] at h1
        omega
      have h3 := hypmin y (Finset.mem_erase.mpr ⟨hys, (hXZ y).mpr ⟨hy, hyZ⟩⟩)
      omega
    have halt' : ∀ x1 ∈ X, ∀ x2 ∈ X, C.mem x1 → C.mem x2 → x1 ≠ x2 →
        ∃ s ∈ att, 0 < C.fd x1 s ∧ C.fd x1 s < C.fd x1 x2 := by
      intro x1 hx1 x2 hx2 hx1m hx2m hne
      have hx1Z := (hCmem x1).mp hx1m
      have hx2Z := (hCmem x2).mp hx2m
      have hx1XZ : x1 ∈ XZ := (hXZ x1).mpr ⟨hx1, hx1Z⟩
      have hx2XZ : x2 ∈ XZ := (hXZ x2).mpr ⟨hx2, hx2Z⟩
      have hne2 : (XZ.erase x1).Nonempty := ⟨x2, Finset.mem_erase.mpr ⟨Ne.symm hne, hx2XZ⟩⟩
      obtain ⟨yp, hype, hypmin⟩ := Finset.exists_min_image _ (fun y => C.fd x1 y) hne2
      obtain ⟨hypx1, hypXZ⟩ := Finset.mem_erase.mp hype
      obtain ⟨a', ha', hφa'⟩ := hφsurj yp hypXZ
      have hle := hbefore x1 hx1Z hx1XZ yp hypXZ hypx1 a' ha' hφa'
      have ha'm := hmemC a' (hattZ a' ha')
      have hypm := hmemC yp ((hXZ yp).mp hypXZ).2
      have ha'x1 : a' ≠ x1 := by
        intro h
        rw [h] at ha'
        exact hSX x1 ha' hx1
      have ha'yp : a' ≠ yp := by
        intro h
        rw [h] at ha'
        exact hSX yp ha' ((hXZ yp).mp hypXZ).1
      have h1 := C.fd_pos x1 a' hx1m ha'm (Ne.symm ha'x1)
      have h2 : C.fd x1 a' ≠ C.fd x1 yp := fun h => ha'yp (C.fd_inj hx1m ha'm hypm h)
      have h3 := hypmin x2 (Finset.mem_erase.mpr ⟨Ne.symm hne, hx2XZ⟩)
      exact ⟨a', ha', h1, by omega⟩
    have hxatt : x ∉ att := fun h => hxZ (hattZ x h)
    have hD : ∀ v, Conn H att x v → ¬ C.mem v := by
      intro v hv hvm
      have h1 : Conn H Z.toFinset x v := by
        refine hv.closed (F := fun v => Conn H Z.toFinset x v) (Conn.refl hxT) ?_
        intro v w hvF hvw hw
        by_cases hwZ : w ∈ Z
        · exact absurd ((hatt w).mpr ⟨hwZ, v, hvF, hvw⟩) hw
        · exact hvF.step hvw (by simpa using hwZ)
      exact hDZ v h1 ((hCmem v).mp hvm)
    obtain ⟨Φ, hΦ⟩ := fan_exists hsep x att hxatt hattk
    have hends : Φ.ends = att :=
      Finset.eq_of_subset_of_card_le (fun e he => (Φ.hleg e he).2.1) (by rw [hΦ, hattcard])
    have hlegconn : ∀ e ∈ Φ.ends, ∀ v ∈ Φ.leg e, v ≠ e → Conn H att x v := by
      intro e he v hv hve
      have hle := Φ.hleg e he
      obtain ⟨l₁, l₂, -, h1, h2, h3, hsub1, -⟩ := hle.1.split hv
      refine h1.conn ?_
      intro w hw hwatt
      have hwe := hle.2.2 w (hsub1 w hw) hwatt
      rw [hwe] at hw
      exact hve (h3 e hw h2.mem_right).symm
    have hflex : ∀ s ∈ att, ∀ s' ∈ att, s ≠ s' → ∃ I : List W, PL H s s' I ∧ x ∈ I ∧
        ∀ v ∈ I, v ≠ s → v ≠ s' → Conn H att x v := by
      intro s hs s' hs' hne
      have hsE : s ∈ Φ.ends := by
        rw [hends]
        exact hs
      have hs'E : s' ∈ Φ.ends := by
        rw [hends]
        exact hs'
      have hl := Φ.hleg s hsE
      have hl' := Φ.hleg s' hs'E
      have hpl : PL H s s' ((Φ.leg s).reverse ++ (Φ.leg s').tail) :=
        hl.1.reverse.append hl'.1 (by
          intro v hv1 hv2
          rw [List.mem_reverse] at hv1
          exact Φ.hdisj s hsE s' hs'E hne v hv1 hv2)
      have hmem : ∀ v, v ∈ (Φ.leg s).reverse ++ (Φ.leg s').tail ↔
          v ∈ Φ.leg s ∨ v ∈ Φ.leg s' := by
        intro v
        rw [hl.1.reverse.mem_append hl'.1, List.mem_reverse]
      refine ⟨_, hpl, (hmem x).mpr (Or.inl hl.1.mem_left), ?_⟩
      intro v hv hvs hvs'
      rcases (hmem v).mp hv with h | h
      · exact hlegconn s hsE v h hvs
      · exact hlegconn s' hs'E v h hvs'
    refine ⟨att, C, ?_⟩
    exact
      { hk := hk
        hx₀ := hx
        hx₀C := fun h => hxZ ((hCmem x).mp h)
        hXC := fun y hy hyx => hmemC y (hXonZ y hy hyx)
        hSC := fun s hs => hmemC s (hattZ s hs)
        hSX := hSX
        hS := hattcard
        hX := hX
        alt := by
          intro s hs s' hs' hne
          obtain ⟨y, hy, hyZ, h1, h2⟩ := hnp s hs s' hs' hne
          exact ⟨y, hy, hmemC y hyZ, h1, h2⟩
        alt' := halt'
        hD := hD
        flex := hflex }

/-- The configuration around some vertex of `X` exists when no cycle goes through `X`. -/
theorem config_exists {k : ℕ} (hk : 3 ≤ k) (hsep : Sep H k) (X : Finset W)
    (hX : X.card = k + 1) (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l) :
    ∃ (S : Finset W) (x₀ : W) (C : Circ H), Ctx H k X S x₀ C := by
  obtain ⟨Z₀, hZ₀⟩ := exists_cyc hk hsep X hX
  have hoff : ∀ Z, IsCyc H Z → ∃ x ∈ X, x ∉ Z := by
    intro Z hZ
    by_contra hno
    apply hNC
    refine ⟨Z, hZ, ?_⟩
    intro y hy
    by_contra hy'
    exact hno ⟨y, hy, hy'⟩
  have key : ∀ m n, ∀ Z, IsCyc H Z → ∀ x ∈ X, x ∉ Z →
      (X.filter (fun y => y ∉ Z)).card ≤ m → (comp H Z.toFinset x).card ≤ n →
      ∃ (S : Finset W) (x₀ : W) (C : Circ H), Ctx H k X S x₀ C := by
    intro m
    induction m with
    | zero =>
      intro n Z hZ x hx hxZ hm _
      exfalso
      have h1 : x ∈ X.filter (fun y => y ∉ Z) := Finset.mem_filter.mpr ⟨hx, hxZ⟩
      have h2 := Finset.card_pos.mpr ⟨x, h1⟩
      omega
    | succ m ihm =>
      intro n
      induction n with
      | zero =>
        intro Z hZ x hx hxZ _ hn
        exfalso
        have h1 : x ∈ comp H Z.toFinset x := mem_comp.mpr (Conn.refl (by simpa using hxZ))
        have h2 := Finset.card_pos.mpr ⟨x, h1⟩
        omega
      | succ n ihn =>
        intro Z hZ x hx hxZ hm hn
        rcases config_step hk hsep X hX hZ hx hxZ with ⟨S, C, hctx⟩ | ⟨Z', hZ', hsub, hcase⟩
        · exact ⟨S, x, C, hctx⟩
        · rcases hcase with ⟨y, hy, hyZ, hyZ'⟩ | ⟨hxZ', hlt⟩
          · have hfilter : (X.filter (fun y => y ∉ Z')).card ≤ m := by
              have hss : X.filter (fun y => y ∉ Z') ⊂ X.filter (fun y => y ∉ Z) := by
                rw [Finset.ssubset_iff_of_subset]
                · exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyZ⟩,
                    fun h => (Finset.mem_filter.mp h).2 hyZ'⟩
                · intro u hu
                  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
                  exact Finset.mem_filter.mpr ⟨hu1, fun h => hu2 (hsub u hu1 h)⟩
              have := Finset.card_lt_card hss
              omega
            obtain ⟨x', hx', hx'Z'⟩ := hoff Z' hZ'
            exact ihm (Fintype.card W) Z' hZ' x' hx' hx'Z' hfilter (Finset.card_le_univ _)
          · have hfilter : (X.filter (fun y => y ∉ Z')).card ≤ m + 1 := by
              refine le_trans (Finset.card_le_card ?_) hm
              intro u hu
              obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
              exact Finset.mem_filter.mpr ⟨hu1, fun h => hu2 (hsub u hu1 h)⟩
            exact ihn Z' hZ' x hx hxZ' hfilter (by omega)
  obtain ⟨x, hx, hxZ⟩ := hoff Z₀ hZ₀
  exact key _ _ Z₀ hZ₀ x hx hxZ le_rfl le_rfl

end Config

end Wheel2602

namespace Wheel2602

section Glue

/-- The Watkins-Mesner theorem for `k + 1` vertices of a `k`-connected graph, `k ≥ 3`. -/
theorem wm_full {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {k : ℕ}
    (hk : 3 ≤ k) (hsep : Sep H k) (X : Finset W) (hX : X.card = k + 1)
    (hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ X, x ∈ l) :
    ∃ S : Finset W, S.card = k ∧ (∀ x ∈ X, x ∉ S) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ Conn H S x y := by
  obtain ⟨S, x₀, C, hctx⟩ := config_exists hk hsep X hX hNC
  refine ⟨S, hctx.hS, fun x hx hxS => hctx.hSX x hxS hx, ?_⟩
  exact wm_abstract (fun c Y hc hY => fan_exists hsep c Y hc hY) hctx hNC

variable {V : Type} {G : SimpleGraph V}

theorem walk_of_PL : ∀ {l : List V} {a b : V}, PL G a b l → ∃ p : G.Walk a b, p.support = l
  | [], a, b, h => by
    have := h.1
    simp at this
  | [x], a, b, h => by
    obtain ⟨rfl, rfl⟩ := h.eq_of_single
    exact ⟨Walk.nil, rfl⟩
  | x :: y :: t, a, b, h => by
    obtain ⟨t', ht'⟩ := h.eq_cons
    have hxa : x = a := (List.cons.inj ht').1
    subst hxa
    obtain ⟨h', hadj⟩ := h.tail
    obtain ⟨p, hp⟩ := walk_of_PL h'
    exact ⟨Walk.cons hadj p, by rw [Walk.support_cons, hp]⟩

/-- A cycle list gives a cycle in the sense of `SimpleGraph.Walk.IsCycle`. -/
theorem cycle_of_IsCyc {l : List V} (h : IsCyc G l) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ u, u ∈ p.support ↔ u ∈ l := by
  obtain ⟨a, b, hpl, hadj, hlen⟩ := h
  obtain ⟨p, hp⟩ := walk_of_PL hpl
  refine ⟨b, Walk.cons hadj p, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def, hp]
      exact hpl.nodup
    · intro hmem
      cases p with
      | nil =>
        rw [Walk.support_nil] at hp
        rw [← hp] at hlen
        simp at hlen
      | cons h' p' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rw [Walk.support_cons] at hp
        have hnd : (a :: p'.support).Nodup := by
          rw [hp]
          exact hpl.nodup
        rcases hmem with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact h'.ne h2
          · subst h1
            have hp'path : p'.IsPath := (Walk.isPath_def p').mpr (List.nodup_cons.mp hnd).2
            have hp'nil : p'.Nil := Walk.isPath_iff_nil.mp hp'path
            have hlen0 : p'.length = 0 := Walk.length_eq_zero_iff.mpr hp'nil
            have hsl := Walk.length_support p'
            rw [← hp, List.length_cons] at hlen
            omega
        · exact (List.nodup_cons.mp hnd).1 (Walk.snd_mem_support_of_mem_edges p' hmem)
  · intro u
    rw [Walk.support_cons, hp, List.mem_cons]
    constructor
    · rintro (h | h)
      · rw [h]
        exact hpl.mem_right
      · exact h
    · exact fun h => Or.inr h

/-- Watkins-Mesner certificates for the neighbours of every vertex of a `d`-connected graph
without `d`-wheels. -/
theorem wm_cert [Fintype V] [DecidableEq V] {d : ℕ} (hd : 4 ≤ d) (hsepG : Sep G d)
    (hwheel : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ∀ z ∉ p.support,
      {u | G.Adj z u ∧ u ∈ p.support}.ncard < d) :
    ∀ z X, X.card = d → (∀ x ∈ X, G.Adj z x) → ∃ T, Cert G d z X T := by
  intro z X hXc hXadj
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph {v : V // v ≠ z}, ∀ a b, H.Adj a b ↔ G.Adj a.1 b.1 :=
    ⟨G.comap Subtype.val, fun _ _ => Iff.rfl⟩
  have hsepH : Sep H (d - 1) := by
    intro F B f u hf hfB hu huB hcl
    have h1 : f.1 ∉ insert z (B.image Subtype.val) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact f.2 h
      · obtain ⟨b, hb, hbf⟩ := Finset.mem_image.mp h
        have hbf' : b = f := Subtype.ext hbf
        rw [hbf'] at hb
        exact hfB hb
    have h2 : u.1 ∉ insert z (B.image Subtype.val) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact u.2 h
      · obtain ⟨b, hb, hbu⟩ := Finset.mem_image.mp h
        have hbu' : b = u := Subtype.ext hbu
        rw [hbu'] at hb
        exact huB hb
    have h3 : ¬ ∃ h : u.1 ≠ z, F ⟨u.1, h⟩ := by
      rintro ⟨h, hF⟩
      exact hu hF
    have h4 := hsepG (fun v => ∃ h : v ≠ z, F ⟨v, h⟩) (insert z (B.image Subtype.val)) f.1 u.1
      ⟨f.2, hf⟩ h1 h3 h2 (by
        rintro v w ⟨hv, hFv⟩ hvw
        by_cases hw : w = z
        · right
          rw [hw]
          exact Finset.mem_insert_self _ _
        · rcases hcl ⟨v, hv⟩ ⟨w, hw⟩ hFv ((hH _ _).mpr hvw) with h | h
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w, hw⟩, h, rfl⟩)))
    have h5 := Finset.card_insert_le z (B.image Subtype.val)
    have h6 := Finset.card_image_le (s := B) (f := Subtype.val)
    omega
  have hXz : ∀ x ∈ X, x ≠ z := by
    intro x hx h
    rw [h] at hx
    exact G.irrefl (hXadj z hx)
  obtain ⟨XH, hXH⟩ : ∃ XH : Finset {v : V // v ≠ z}, ∀ a, a ∈ XH ↔ a.1 ∈ X :=
    ⟨X.subtype (fun v => v ≠ z), fun a => Finset.mem_subtype⟩
  have hXHcard : XH.card = (d - 1) + 1 := by
    have himg : XH.image Subtype.val = X := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (hXH a).mp ha
      · intro hv
        exact ⟨⟨v, hXz v hv⟩, (hXH _).mpr hv, rfl⟩
    have h2 := Finset.card_image_of_injective XH Subtype.val_injective
    rw [himg] at h2
    omega
  have hNC : ¬ ∃ l, IsCyc H l ∧ ∀ x ∈ XH, x ∈ l := by
    rintro ⟨l, hl, hXl⟩
    have hcyc : IsCyc G (l.map Subtype.val) := by
      obtain ⟨a, b, hpl, hadj, hlen⟩ := hl
      refine ⟨a.1, b.1, ⟨?_, ?_, ?_, ?_⟩, (hH b a).mp hadj, by
        rw [List.length_map]
        exact hlen⟩
      · rw [List.head?_map, hpl.1]
        rfl
      · rw [List.getLast?_map, hpl.2.1]
        rfl
      · rw [List.isChain_map]
        exact hpl.chain.imp (fun a b h => (hH a b).mp h)
      · exact hpl.nodup.map Subtype.val_injective
    obtain ⟨v, p, hp, hsupp⟩ := cycle_of_IsCyc hcyc
    have hz : z ∉ p.support := by
      rw [hsupp, List.mem_map]
      rintro ⟨a, _, ha⟩
      exact a.2 ha
    have h1 := hwheel v p hp z hz
    have h2 : (X : Set V) ⊆ {u | G.Adj z u ∧ u ∈ p.support} := by
      intro x hx
      refine ⟨hXadj x hx, ?_⟩
      rw [hsupp, List.mem_map]
      exact ⟨⟨x, hXz x hx⟩, hXl _ ((hXH _).mpr hx), rfl⟩
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h3
    omega
  obtain ⟨S, hSc, hSX, hSsep⟩ := wm_full (by omega : 3 ≤ d - 1) hsepH XH hXHcard hNC
  have hzS : z ∉ S.image Subtype.val := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    exact a.2 ha
  refine ⟨insert z (S.image Subtype.val), hXc, ?_, Finset.mem_insert_self _ _, hXadj, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzS,
      Finset.card_image_of_injective S Subtype.val_injective, hSc]
    omega
  · intro x hx h
    rcases Finset.mem_insert.mp h with h | h
    · exact hXz x hx h
    · obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp h
      have haX : a ∈ XH := (hXH a).mpr (by
        rw [hax]
        exact hx)
      exact hSX a haX ha
  · intro x hx y hy hxy hconn
    have hlift : ∀ v, Conn G (insert z (S.image Subtype.val)) x v →
        ∃ hv : v ≠ z, Conn H S ⟨x, hXz x hx⟩ ⟨v, hv⟩ := by
      intro v hv
      refine hv.closed (F := fun v => ∃ hv : v ≠ z, Conn H S ⟨x, hXz x hx⟩ ⟨v, hv⟩)
        ⟨hXz x hx, Conn.refl (hSX _ ((hXH _).mpr hx))⟩ ?_
      rintro v w ⟨hv', hc⟩ hvw hw
      have hwz : w ≠ z := by
        intro h
        rw [h] at hw
        exact hw (Finset.mem_insert_self _ _)
      refine ⟨hwz, hc.step ((hH _ _).mpr hvw) ?_⟩
      intro hwS
      exact hw (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w, hwz⟩, hwS, rfl⟩))
    obtain ⟨hyz, hc⟩ := hlift y hconn
    exact hSsep ⟨x, hXz x hx⟩ ((hXH _).mpr hx) ⟨y, hyz⟩ ((hXH _).mpr hy)
      (fun h => hxy (congrArg Subtype.val h)) hc

/-- A `d`-connected graph on more than `d ≥ 4` vertices without a `d`-wheel is `K_{d,d}`. -/
theorem main_thm (n d : ℕ) (hd : 4 ≤ d) (hn : d < n) (G : SimpleGraph (Fin n))
    (hconn : ∀ W : Finset (Fin n), W.card < d → (G.induce {v | v ∉ W}).Connected)
    (hwheel : ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → ∀ z ∉ p.support,
      {u | G.Adj z u ∧ u ∈ p.support}.ncard < d) :
    Nonempty (G ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  classical
  have hsepG : Sep G d := sep_of_conn hconn
  have hdegN : ∀ x : Fin n, d ≤ (Finset.univ.filter (fun y => G.Adj x y)).card := by
    intro x
    by_cases h : ∃ u, u ≠ x ∧ ¬ G.Adj x u
    · obtain ⟨u, hux, hu⟩ := h
      refine hsepG (fun v => v = x) _ x u rfl ?_ hux ?_ ?_
      · simp
      · simpa using hu
      · intro v w hv hvw
        right
        rw [hv] at hvw
        simpa using hvw
    · have hsub : Finset.univ.erase x ⊆ Finset.univ.filter (fun y => G.Adj x y) := by
        intro u hu
        have hux := (Finset.mem_erase.mp hu).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hadj
        exact h ⟨u, hux, hadj⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at h1
      omega
  have hdeg : ∀ x z, G.Adj x z →
      ∃ Y : Finset (Fin n), Y.card = d ∧ z ∈ Y ∧ ∀ y ∈ Y, G.Adj x y := by
    intro x z hxz
    have hz : ({z} : Finset (Fin n)) ⊆ Finset.univ.filter (fun y => G.Adj x y) := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
    obtain ⟨Y, hzY, hYN, hYc⟩ := Finset.exists_subsuperset_card_eq hz (by
      rw [Finset.card_singleton]
      omega) (hdegN x)
    exact ⟨Y, hYc, hzY (Finset.mem_singleton_self z),
      fun y hy => (Finset.mem_filter.mp (hYN hy)).2⟩
  have hedge : ∃ x z, G.Adj x z := by
    have hpos : 0 < n := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by omega : 0 < d) (hdegN ⟨0, hpos⟩))
    exact ⟨⟨0, hpos⟩, z, (Finset.mem_filter.mp hz).2⟩
  exact endgame hsepG hd hdeg hedge (wm_cert hd hsepG hwheel)

end Glue

end Wheel2602

theorem OMA.solution : OMA.R_arxiv_2602_07331_R1.H2 := by
  intro n d hd hn G hconn hwheel
  exact Wheel2602.main_thm n d hd hn G hconn hwheel
