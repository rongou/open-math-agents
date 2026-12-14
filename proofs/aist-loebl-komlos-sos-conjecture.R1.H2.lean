import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R1

/-!
# Proof of `aist-loebl-komlos-sos-conjecture.R1.H2` (Loebl-Komlós-Sós for `4 ≤ k ≤ 7`)

Credit for parent reduction `aist-loebl-komlos-sos-conjecture.R1`: @Jakeybakeypants.

We prove the Loebl-Komlós-Sós conjecture for all `4 ≤ k ≤ 7` (in fact, for all `k ≤ 7` and
all `n ≥ 1`, without needing `2 * k < n` or connectedness at the top level) by combining two
classical elementary results:

1. **Piguet & Stein (2008)** (*"The Loebl-Komlós-Sós conjecture for trees of diameter 5 and for
   certain caterpillars"*, Electron. J. Combin. 15, R106 / arXiv:0712.3382, Theorem 2):
   every graph on `n ≥ 1` vertices with at least `n / 2` vertices of degree at least `k` contains
   every tree with `k` edges of diameter at most `5`.
2. **Bazgan, Li & Woźniak (2000)** (*"On the Loebl-Komlós-Sós conjecture"*, J. Graph Theory
   34(4), 269-276, Theorem 4 & Corollary 9):
   every graph on `n ≥ 1` vertices with at least `n / 2` vertices of degree at least `k` contains
   a path of length `k`, and hence also every tree obtained from a path of length `k - 1` by
   attaching a single leaf.

Every tree with `4 ≤ k ≤ 7` edges has longest path length `d ≤ k ≤ 7`:
* if `d ≤ 5`, its central edge `r₁ r₂` puts every vertex within distance `2` of `{r₁, r₂}`,
  handled by Piguet-Stein;
* if `d = k`, the tree is a path of length `k`, handled by Bazgan-Li-Woźniak Theorem 4;
* if `d = k - 1` (which occurs for `k = 7, d = 6`), the tree is a path of length `k - 1` plus
  one leaf, handled by shifting a path of length `k` in the `S`-independent subgraph.
-/

namespace LKS_H2

open SimpleGraph

/-! ### Section 1: Degree in a subset, double counting, and deleting `S-S` edges -/

/-- Degree of vertex `v` into a vertex subset `X`. -/
def degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborFinset v ∩ X).card

lemma degIn_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) :
    degIn G X v = (X.filter fun w => G.Adj v w).card := by
  unfold degIn
  congr 1
  ext w
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]

lemma degIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degIn G Finset.univ v = G.degree v := by
  unfold degIn
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]

lemma degIn_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) (v : Fin n) :
    degIn G X v ≤ degIn G Y v :=
  Finset.card_le_card (Finset.inter_subset_inter_left hXY)

lemma degIn_le_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) :
    degIn G X v ≤ G.degree v := by
  rw [← degIn_univ]
  exact degIn_mono G (Finset.subset_univ X) v

lemma degIn_union_of_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y) (v : Fin n) :
    degIn G (X ∪ Y) v = degIn G X v + degIn G Y v := by
  unfold degIn
  rw [Finset.inter_union_distrib_left]
  refine Finset.card_union_of_disjoint ?_
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hXY

lemma degIn_sdiff_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) (v : Fin n) :
    degIn G (Y \ X) v + degIn G X v = degIn G Y v := by
  rw [← degIn_union_of_disjoint G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hXY]

lemma degIn_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X : Finset (Fin n)} {v : Fin n} (h : ∀ w ∈ X, ¬ G.Adj v w) :
    degIn G X v = 0 := by
  rw [degIn_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h

/-- Double counting of edges between `X` and `Y`. -/
lemma sum_degIn_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) :
    ∑ x ∈ X, degIn G Y x = ∑ y ∈ Y, degIn G X y := by
  let E₁ := (X ×ˢ Y).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let E₂ := (Y ×ˢ X).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  have h1 : ∑ x ∈ X, degIn G Y x = E₁.card := by
    calc
      ∑ x ∈ X, degIn G Y x = ∑ x ∈ X, (Y.filter fun y => G.Adj x y).card :=
        Finset.sum_congr rfl fun x _ => degIn_eq_filter G Y x
      _ = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
      _ = E₁.card := by
        dsimp only [E₁]
        rw [Finset.card_filter, Finset.sum_product]
  have h2 : ∑ y ∈ Y, degIn G X y = E₂.card := by
    calc
      ∑ y ∈ Y, degIn G X y = ∑ y ∈ Y, (X.filter fun x => G.Adj y x).card :=
        Finset.sum_congr rfl fun y _ => degIn_eq_filter G X y
      _ = ∑ y ∈ Y, ∑ x ∈ X, if G.Adj y x then 1 else 0 :=
        Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
      _ = E₂.card := by
        dsimp only [E₂]
        rw [Finset.card_filter, Finset.sum_product]
  rw [h1, h2]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpXY, hadj⟩
    rcases Finset.mem_product.mp hpXY with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hadj.symm⟩
  · intro a _ b _ hab
    exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpYX, hadj⟩
    rcases Finset.mem_product.mp hpYX with ⟨hp1, hp2⟩
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hadj.symm⟩, rfl⟩

/-- Subgraph obtained from `G` by deleting all edges with both endpoints outside `L`. -/
def deleteSS {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u ∈ L ∨ v ∈ L)
  symm := ⟨fun _ _ ⟨h, ho⟩ => ⟨h.symm, ho.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

lemma deleteSS_le {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) :
    deleteSS G L ≤ G :=
  fun _ _ h => h.1

lemma deleteSS_indep {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n))
    {u v : Fin n} (hu : u ∉ L) (hv : v ∉ L) : ¬ (deleteSS G L).Adj u v := by
  rintro ⟨_, h | h⟩
  · exact hu h
  · exact hv h

lemma deleteSS_degree_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) [DecidableRel (deleteSS G L).Adj] {v : Fin n} (hv : v ∈ L) :
    (deleteSS G L).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  change (G.Adj v w ∧ (v ∈ L ∨ w ∈ L)) ↔ G.Adj v w
  simp [hv]

lemma deleteSS_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) [DecidableRel (deleteSS G L).Adj] (v : Fin n) :
    (deleteSS G L).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw => ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.1

lemma deleteSS_high_deg_eq {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (hL : L = Finset.univ.filter fun v : Fin n => k ≤ G.degree v)
    [DecidableRel (deleteSS G L).Adj] :
    (Finset.univ.filter fun v : Fin n => k ≤ (deleteSS G L).degree v) = L := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    have hle := deleteSS_degree_le G L v
    rw [hL]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, le_trans hv hle⟩
  · intro hv
    rw [deleteSS_degree_of_mem G L hv]
    rw [hL] at hv
    exact (Finset.mem_filter.mp hv).2

/-! ### Section 2: Partial embeddings, greedy extensions, and leaf extension -/

/-- A partial embedding of a subset `U` of vertices of `T` into `G`. -/
structure PartEmb {n k : ℕ} (T : SimpleGraph (Fin (k + 1))) (G : SimpleGraph (Fin n))
    (U : Finset (Fin (k + 1))) where
  toFun : Fin (k + 1) → Fin n
  injOn : Set.InjOn toFun (U : Set (Fin (k + 1)))
  mapAdj : ∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (toFun x) (toFun y)

def PartEmb.cast {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    {U U' : Finset (Fin (k + 1))} (h : U = U') (φ : PartEmb T G U) : PartEmb T G U' where
  toFun := φ.toFun
  injOn := h ▸ φ.injOn
  mapAdj := h ▸ φ.mapAdj

def PartEmb.toCopy {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    (φ : PartEmb T G Finset.univ) : T.Copy G :=
  ⟨⟨φ.toFun, fun {a b} hab => φ.mapAdj a (Finset.mem_univ a) b (Finset.mem_univ b) hab⟩,
   fun a b hab => φ.injOn (Finset.mem_coe.mpr (Finset.mem_univ a))
     (Finset.mem_coe.mpr (Finset.mem_univ b)) hab⟩

/-- Embed a single edge `r₁ r₂` of `T` onto an edge `u v` of `G`. -/
def partEmbEdge {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    {r₁ r₂ : Fin (k + 1)} (hT : T.Adj r₁ r₂) {u v : Fin n} (hG : G.Adj u v) :
    PartEmb T G {r₁, r₂} where
  toFun x := if x = r₁ then u else v
  injOn := by
    intro a ha b hb hab
    have hneT : r₁ ≠ r₂ := T.ne_of_adj hT
    have hneG : u ≠ v := G.ne_of_adj hG
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · simp only [ite_true, if_neg hneT.symm] at hab
      exact False.elim (hneG hab)
    · simp only [if_neg hneT.symm, ite_true] at hab
      exact False.elim (hneG hab.symm)
    · rfl
  mapAdj := by
    intro a ha b hb hab
    have hneT : r₁ ≠ r₂ := T.ne_of_adj hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (T.loopless.irrefl _ hab)
    · simpa [hneT.symm] using hG
    · simpa [hneT.symm] using hG.symm
    · exact False.elim (T.loopless.irrefl _ hab)

/-- Extend a partial embedding by one new vertex `w ∉ U` mapped to `z`. -/
def PartEmb.extendOne {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin (k + 1))} (φ : PartEmb T G U)
    {w : Fin (k + 1)} (hw : w ∉ U) {z : Fin n}
    (hz_fresh : z ∉ U.image φ.toFun)
    (hz_adj : ∀ u ∈ U, T.Adj w u → G.Adj z (φ.toFun u)) :
    PartEmb T G (insert w U) where
  toFun x := if x = w then z else φ.toFun x
  injOn := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with haw | haU <;> rcases hb with hbw | hbU
    · exact haw.trans hbw.symm
    · have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_pos haw, if_neg hbw] at hab
      exact False.elim (hz_fresh (hab ▸ Finset.mem_image_of_mem φ.toFun hbU))
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      simp only [if_neg haw, if_pos hbw] at hab
      exact False.elim (hz_fresh (hab.symm ▸ Finset.mem_image_of_mem φ.toFun haU))
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_neg haw, if_neg hbw] at hab
      exact φ.injOn (Finset.mem_coe.mpr haU) (Finset.mem_coe.mpr hbU) hab
  mapAdj := by
    intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with haw | haU <;> rcases hb with hbw | hbU
    · rw [haw, hbw] at hab
      exact False.elim (T.loopless.irrefl _ hab)
    · have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_pos haw, if_neg hbw]
      rw [haw] at hab
      exact hz_adj b hbU hab
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      simp only [if_neg haw, if_pos hbw]
      rw [hbw] at hab
      exact (hz_adj a haU hab.symm).symm
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_neg haw, if_neg hbw]
      exact φ.mapAdj a haU b hbU hab

/-- Extend a partial embedding by an independent set `W` of vertices, each having a unique
neighbor `p w ∈ U`, mapping `W` into `Target`. -/
lemma PartEmb.extendIndep {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Finset (Fin (k + 1))} (φ : PartEmb T G U)
    (W : Finset (Fin (k + 1))) (p : Fin (k + 1) → Fin (k + 1)) (Target : Finset (Fin n))
    (hdisj : Disjoint W U)
    (hindep : ∀ x ∈ W, ∀ y ∈ W, ¬ T.Adj x y)
    (hp_mem : ∀ w ∈ W, p w ∈ U)
    (hp_uniq : ∀ w ∈ W, ∀ u ∈ U, T.Adj w u → u = p w)
    (hcap : ∀ w ∈ W, W.card ≤ ((G.neighborFinset (φ.toFun (p w)) ∩ Target) \ (U.image φ.toFun)).card) :
    ∃ φ' : PartEmb T G (U ∪ W),
      (∀ u ∈ U, φ'.toFun u = φ.toFun u) ∧ (∀ w ∈ W, φ'.toFun w ∈ Target) := by
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨φ.cast (Finset.union_empty U).symm, fun u _ => rfl,
      fun w hw => False.elim (Finset.notMem_empty w hw)⟩
  | @insert w W' hwW' ih =>
    have hdisj' : Disjoint W' U := Disjoint.mono_left (Finset.subset_insert w W') hdisj
    have hindep' : ∀ x ∈ W', ∀ y ∈ W', ¬ T.Adj x y := fun x hx y hy =>
      hindep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hp_mem' : ∀ x ∈ W', p x ∈ U := fun x hx => hp_mem x (Finset.mem_insert_of_mem hx)
    have hp_uniq' : ∀ x ∈ W', ∀ u ∈ U, T.Adj x u → u = p x := fun x hx =>
      hp_uniq x (Finset.mem_insert_of_mem hx)
    have hcap' : ∀ x ∈ W',
        W'.card ≤ ((G.neighborFinset (φ.toFun (p x)) ∩ Target) \ (U.image φ.toFun)).card := by
      intro x hx
      have h1 := hcap x (Finset.mem_insert_of_mem hx)
      rw [Finset.card_insert_of_notMem hwW'] at h1
      omega
    obtain ⟨φ₁, hφ₁_U, hφ₁_T⟩ := ih hdisj' hindep' hp_mem' hp_uniq' hcap'
    let Avail : Finset (Fin n) := (G.neighborFinset (φ.toFun (p w)) ∩ Target) \ (U.image φ.toFun)
    have hAvail_card : W'.card + 1 ≤ Avail.card := by
      have h1 := hcap w (Finset.mem_insert_self w W')
      rw [Finset.card_insert_of_notMem hwW'] at h1
      exact h1
    have himg_card : (W'.image φ₁.toFun).card ≤ W'.card := Finset.card_image_le
    have hrem_pos : 0 < (Avail \ (W'.image φ₁.toFun)).card := by
      have hs := Finset.card_sdiff (s := W'.image φ₁.toFun) (t := Avail)
      have hinter : (W'.image φ₁.toFun ∩ Avail).card ≤ (W'.image φ₁.toFun).card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
    rcases Finset.mem_sdiff.mp hz with ⟨hzAvail, hzNotW'⟩
    rcases Finset.mem_sdiff.mp hzAvail with ⟨hzNT, hzNotU⟩
    rcases Finset.mem_inter.mp hzNT with ⟨hzN, hzT⟩
    have hw_notU : w ∉ U := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w W')
    have hw_notUW' : w ∉ U ∪ W' := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hw_notU, hwW'⟩
    have hz_fresh : z ∉ (U ∪ W').image φ₁.toFun := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxUW', hxz⟩
      rcases Finset.mem_union.mp hxUW' with hxU | hxW'
      · rw [hφ₁_U x hxU] at hxz
        exact hzNotU (hxz ▸ Finset.mem_image_of_mem φ.toFun hxU)
      · exact hzNotW' (hxz ▸ Finset.mem_image_of_mem φ₁.toFun hxW')
    have hz_adj : ∀ u ∈ U ∪ W', T.Adj w u → G.Adj z (φ₁.toFun u) := by
      intro u hu hwu
      rcases Finset.mem_union.mp hu with huU | huW'
      · have hup : u = p w := hp_uniq w (Finset.mem_insert_self w W') u huU hwu
        rw [hφ₁_U u huU, hup]
        exact ((G.mem_neighborFinset _ z).mp hzN).symm
      · exact False.elim (hindep w (Finset.mem_insert_self w W') u
          (Finset.mem_insert_of_mem huW') hwu)
    let φ₂ : PartEmb T G (insert w (U ∪ W')) := φ₁.extendOne hw_notUW' hz_fresh hz_adj
    have hunion : insert w (U ∪ W') = U ∪ insert w W' := (Finset.union_insert w U W').symm
    refine ⟨φ₂.cast hunion, ?_, ?_⟩
    · intro u hu
      have hne : u ≠ w := fun h => hw_notU (h ▸ hu)
      change (if u = w then z else φ₁.toFun u) = φ.toFun u
      rw [if_neg hne, hφ₁_U u hu]
    · intro x hx
      change (if x = w then z else φ₁.toFun x) ∈ Target
      rcases Finset.mem_insert.mp hx with rfl | hxW'
      · rw [if_pos rfl]; exact hzT
      · have hne : x ≠ w := fun h => hwW' (h ▸ hxW')
        rw [if_neg hne]; exact hφ₁_T x hxW'

/-- Leaf extension lemma (Piguet-Stein eq. (1)): if every vertex outside `U` is a leaf of `T`
whose unique neighbor lies in `U` and maps into `L = {v | k ≤ G.degree v}`, then `φ` extends to
a full copy `T.Copy G`. -/
lemma PartEmb.extendLeaves {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Finset (Fin (k + 1))} (φ : PartEmb T G U)
    (p : Fin (k + 1) → Fin (k + 1))
    (hp_mem : ∀ w, w ∉ U → p w ∈ U)
    (hp_uniq : ∀ w, w ∉ U → ∀ y, T.Adj w y → y = p w)
    (hp_deg : ∀ w, w ∉ U → k ≤ G.degree (φ.toFun (p w))) :
    Nonempty (T.Copy G) := by
  let W : Finset (Fin (k + 1)) := Finset.univ \ U
  have hdisj : Disjoint W U := Finset.sdiff_disjoint
  have hindep : ∀ x ∈ W, ∀ y ∈ W, ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
    have hyU : y ∉ U := (Finset.mem_sdiff.mp hy).2
    have heq := hp_uniq x hxU y hxy
    exact hyU (heq ▸ hp_mem x hxU)
  have hcap : ∀ w ∈ W,
      W.card ≤ ((G.neighborFinset (φ.toFun (p w)) ∩ Finset.univ) \ (U.image φ.toFun)).card := by
    intro w hw
    have hwU : w ∉ U := (Finset.mem_sdiff.mp hw).2
    rw [Finset.inter_univ]
    have hdeg : k ≤ (G.neighborFinset (φ.toFun (p w))).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hp_deg w hwU
    have hpw_img : φ.toFun (p w) ∈ U.image φ.toFun :=
      Finset.mem_image_of_mem φ.toFun (hp_mem w hwU)
    have hsub : (U.image φ.toFun) ∩ G.neighborFinset (φ.toFun (p w)) ⊆
        (U.image φ.toFun).erase (φ.toFun (p w)) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzU, hzN⟩
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset _ z).mp hzN)).symm, hzU⟩
    have hinter_le : ((U.image φ.toFun) ∩ G.neighborFinset (φ.toFun (p w))).card ≤ U.card - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpw_img, Finset.card_image_of_injOn φ.injOn] at h1
      exact h1
    have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨p w, hp_mem w hwU⟩
    have hW_card : W.card + U.card = k + 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      simpa [W, Finset.card_univ, Fintype.card_fin] using this
    have hs := Finset.card_sdiff (s := U.image φ.toFun) (t := G.neighborFinset (φ.toFun (p w)))
    omega
  obtain ⟨φ', _, _⟩ := φ.extendIndep W p Finset.univ hdisj hindep
    (fun w hw => hp_mem w (Finset.mem_sdiff.mp hw).2)
    (fun w hw u _ hwu => hp_uniq w (Finset.mem_sdiff.mp hw).2 u hwu)
    hcap
  have huniv : U ∪ W = Finset.univ := by
    dsimp only [W]
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ U)]
  exact ⟨(φ'.cast huniv).toCopy⟩

/-- Greedy embedding of any `k`-edge tree into any nonempty graph of minimum degree at least `k`. -/
lemma lks_of_min_deg {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n, k ≤ G.degree v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  classical
  have hstep : ∀ (r : ℕ) (U : Finset (Fin (k + 1))),
      (Finset.univ \ U).card = r → U.Nonempty → (T.induce (U : Set (Fin (k + 1)))).Connected →
      Nonempty (PartEmb T G U) → Nonempty (T.Copy G) := by
    intro r
    induction r with
    | zero =>
      intro U hcard _ _ ⟨φ⟩
      have huniv : U = Finset.univ := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        have hUcard : U.card = (Finset.univ : Finset (Fin (k + 1))).card := by omega
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ U) hUcard.ge
      exact ⟨(φ.cast huniv).toCopy⟩
    | succ r ih =>
      intro U hcard hUne hUconn ⟨φ⟩
      have hrem_ne : (Finset.univ \ U).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hUne
      obtain ⟨w₀, hw₀⟩ := hrem_ne
      have hw₀U : w₀ ∉ U := (Finset.mem_sdiff.mp hw₀).2
      obtain ⟨p, _⟩ := (hT.connected u₀ w₀).exists_isPath
      -- Find a boundary edge from U to univ \ U along walk p
      have hbdry : ∃ u ∈ U, ∃ w, w ∉ U ∧ T.Adj u w := by
        have hgo : ∀ {a b : Fin (k + 1)} (q : T.Walk a b), a ∈ U → b ∉ U →
            ∃ u ∈ U, ∃ w, w ∉ U ∧ T.Adj u w := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact False.elim (hb ha)
          | @cons a c b hac q' ihq =>
            intro haU hbU
            by_cases hcU : c ∈ U
            · exact ihq hcU hbU
            · exact ⟨a, haU, c, hcU, hac⟩
        exact hgo p hu₀ hw₀U
      obtain ⟨u, huU, w, hwU, huw⟩ := hbdry
      -- Uniqueness of w's neighbor in U (using connectedness of T[U] and acyclicity of T)
      have huniq : ∀ u' ∈ U, T.Adj w u' → u' = u := by
        intro u' hu'U hwu'
        by_contra hne
        obtain ⟨q, hq⟩ :=
          (hUconn ⟨u', Finset.mem_coe.mpr hu'U⟩ ⟨u, Finset.mem_coe.mpr huU⟩).exists_isPath
        let emb : T.induce (U : Set (Fin (k + 1))) →g T :=
          ⟨Subtype.val, fun h => h⟩
        let qT : T.Walk u' u := q.map emb
        have hqT_path : qT.IsPath :=
          (Walk.isPath_map_iff_of_injective (f := emb) Subtype.val_injective).mpr hq
        have hw_not_qT : w ∉ qT.support := by
          intro hmem
          rw [Walk.support_map] at hmem
          rcases List.mem_map.mp hmem with ⟨x, _, hxw⟩
          exact hwU (hxw ▸ Finset.mem_coe.mp x.2)
        have hcycle : (Walk.cons huw (Walk.cons hwu' qT)).IsCycle := by
          have h1 : (Walk.cons hwu' qT).IsPath :=
            (Walk.cons_isPath_iff hwu' qT).mpr ⟨hqT_path, hw_not_qT⟩
          have hnotmem : s(u, w) ∉ (Walk.cons hwu' qT).edges := by
            rw [Walk.edges_cons, List.mem_cons]
            rintro (heq | hmem)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact T.ne_of_adj huw h1
              · exact hne h1.symm
            · exact hw_not_qT (qT.snd_mem_support_of_mem_edges hmem)
          exact (Walk.cons_isCycle_iff (Walk.cons hwu' qT) huw).mpr ⟨h1, hnotmem⟩
        exact hT.isAcyclic _ hcycle
      -- Pick a fresh neighbor z of φ u
      have hU_lt : U.card ≤ k := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        rw [Finset.card_univ, Fintype.card_fin] at hs
        omega
      have hφu_img : φ.toFun u ∈ U.image φ.toFun := Finset.mem_image_of_mem φ.toFun huU
      have hsub : (U.image φ.toFun) ∩ G.neighborFinset (φ.toFun u) ⊆
          (U.image φ.toFun).erase (φ.toFun u) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzU, hzN⟩
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ z).mp hzN)).symm, hzU⟩
      have hrem_nb : 0 < (G.neighborFinset (φ.toFun u) \ (U.image φ.toFun)).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hφu_img, Finset.card_image_of_injOn φ.injOn] at h1
        have hdeg : k ≤ (G.neighborFinset (φ.toFun u)).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hmin (φ.toFun u)
        have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, huU⟩
        rw [Finset.card_sdiff]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_nb
      rcases Finset.mem_sdiff.mp hz with ⟨hzN, hzFresh⟩
      have hzu : G.Adj z (φ.toFun u) := ((G.mem_neighborFinset _ z).mp hzN).symm
      let φ' := φ.extendOne hwU hzFresh fun u' hu'U hwu' => by
        rw [huniq u' hu'U hwu']
        exact hzu
      have hcard' : (Finset.univ \ insert w U).card = r := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert w U))
        rw [Finset.card_insert_of_notMem hwU] at h2
        omega
      have hUconn' : (T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1)))).Connected := by
        have hne' : Nonempty ↥((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
          ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w U)⟩⟩
        refine Connected.mk fun x y => ?_
        have hreach_u : ∀ a : ↥((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1))),
            (T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1)))).Reachable
              a ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem huU)⟩ := by
          intro a
          have ha := Finset.mem_insert.mp (Finset.mem_coe.mp a.2)
          rcases ha with haw | haU
          · have hadj : (T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1)))).Adj
                a ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem huU)⟩ := by
              change T.Adj a.1 u
              rw [haw]; exact huw.symm
            exact hadj.reachable
          · let inc : T.induce (U : Set (Fin (k + 1))) →g
                T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
              ⟨fun t => ⟨t.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp t.2))⟩,
                fun h => h⟩
            have hr := (hUconn ⟨a.1, Finset.mem_coe.mpr haU⟩ ⟨u, Finset.mem_coe.mpr huU⟩).map inc
            exact hr
        exact (hreach_u x).trans (hreach_u y).symm
      exact ih (insert w U) hcard' ⟨w, Finset.mem_insert_self w U⟩ hUconn' ⟨φ'⟩
  let U₀ : Finset (Fin (k + 1)) := {0}
  have hU₀conn : (T.induce (U₀ : Set (Fin (k + 1)))).Connected := by
    have : Nonempty ↥(U₀ : Set (Fin (k + 1))) := ⟨⟨0, Finset.mem_coe.mpr (Finset.mem_singleton_self 0)⟩⟩
    refine Connected.mk fun x y => ?_
    have hxy : x = y := Subtype.ext (by
      have hx := Finset.mem_singleton.mp (Finset.mem_coe.mp x.2)
      have hy := Finset.mem_singleton.mp (Finset.mem_coe.mp y.2)
      exact hx.trans hy.symm)
    rw [hxy]
  let φ₀ : PartEmb T G U₀ :=
    { toFun := fun _ => ⟨0, hn⟩
      injOn := fun a ha b hb _ => by
        have ha' : a = 0 := Finset.mem_singleton.mp (Finset.mem_coe.mp ha)
        have hb' : b = 0 := Finset.mem_singleton.mp (Finset.mem_coe.mp hb)
        exact ha'.trans hb'.symm
      mapAdj := fun a ha b hb hab => by
        have ha' : a = 0 := Finset.mem_singleton.mp ha
        have hb' : b = 0 := Finset.mem_singleton.mp hb
        exact False.elim (T.ne_of_adj hab (ha'.trans hb'.symm)) }
  exact hstep (Finset.univ \ U₀).card U₀ rfl ⟨0, Finset.mem_singleton_self 0⟩ hU₀conn ⟨φ₀⟩

/-! ### Section 3: Piguet-Stein (2008) Theorem 2 — All trees of diameter at most 5 -/

lemma no_four_cycle {k : ℕ} {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree)
    {a b c d : Fin (k + 1)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : T.Adj a b) (e2 : T.Adj b c) (e3 : T.Adj c d) (e4 : T.Adj d a) : False := by
  let q : T.Walk b a := Walk.cons e2 (Walk.cons e3 (Walk.cons e4 Walk.nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, hbc, hbd, hcd, hab.symm, hac.symm, had.symm]
  have hnotmem : s(a, b) ∉ q.edges := by
    simp [q, hab, hac, had, hbc, hbd, hab.symm]
  exact hT.isAcyclic _ ((Walk.cons_isCycle_iff q e1).mpr ⟨hq_path, hnotmem⟩)

/-- Canonical 6-part decomposition of a tree `T` around a central edge `r₁ r₂` where every vertex
has distance at most `2` to `{r₁, r₂}`. -/
structure TreeDiam5Decomp {k : ℕ} (T : SimpleGraph (Fin (k + 1))) where
  r₁ : Fin (k + 1)
  r₂ : Fin (k + 1)
  V₁ : Finset (Fin (k + 1))
  V₂ : Finset (Fin (k + 1))
  W₁ : Finset (Fin (k + 1))
  W₂ : Finset (Fin (k + 1))
  V₁' : Finset (Fin (k + 1))
  V₂' : Finset (Fin (k + 1))
  hr12 : T.Adj r₁ r₂
  hV₁_sub : V₁' ⊆ V₁
  hV₂_sub : V₂' ⊆ V₂
  hdist_V₁ : ∀ x ∈ V₁, T.dist x r₁ = 1 ∧ T.dist x r₂ = 2
  hdist_V₂ : ∀ x ∈ V₂, T.dist x r₁ = 2 ∧ T.dist x r₂ = 1
  hdist_W₁ : ∀ x ∈ W₁, T.dist x r₁ = 2 ∧ T.dist x r₂ = 3
  hdist_W₂ : ∀ x ∈ W₂, T.dist x r₁ = 3 ∧ T.dist x r₂ = 2
  hcover : ∀ x : Fin (k + 1), x = r₁ ∨ x = r₂ ∨ x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ W₁ ∨ x ∈ W₂
  hV₁_adj : ∀ v ∈ V₁, T.Adj r₁ v
  hV₂_adj : ∀ v ∈ V₂, T.Adj r₂ v
  hno_V1V2 : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, ¬ T.Adj v₁ v₂
  hW₁_ex : ∀ w ∈ W₁, ∃ v ∈ V₁', T.Adj v w
  hW₂_ex : ∀ w ∈ W₂, ∃ v ∈ V₂', T.Adj v w
  hW₁_nb : ∀ w ∈ W₁, ∀ y, T.Adj w y → y ∈ V₁'
  hW₂_nb : ∀ w ∈ W₂, ∀ y, T.Adj w y → y ∈ V₂'
  hW₁_uniq : ∀ w ∈ W₁, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂
  hW₂_uniq : ∀ w ∈ W₂, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂
  hV₁'_ex : ∀ v ∈ V₁', ∃ w ∈ W₁, T.Adj v w
  hV₂'_ex : ∀ v ∈ V₂', ∃ w ∈ W₂, T.Adj v w
  hV₁_leaf : ∀ v ∈ V₁, v ∉ V₁' → ∀ y, T.Adj v y → y = r₁
  hV₂_leaf : ∀ v ∈ V₂, v ∉ V₂' → ∀ y, T.Adj v y → y = r₂
  hcard_sum : V₁.card + V₂.card + W₁.card + W₂.card = k - 1
  hV₁'_le : V₁'.card ≤ W₁.card
  hV₂'_le : V₂'.card ≤ W₂.card

def TreeDiam5Decomp.swap {k : ℕ} {T : SimpleGraph (Fin (k + 1))} (D : TreeDiam5Decomp T) :
    TreeDiam5Decomp T where
  r₁ := D.r₂
  r₂ := D.r₁
  V₁ := D.V₂
  V₂ := D.V₁
  W₁ := D.W₂
  W₂ := D.W₁
  V₁' := D.V₂'
  V₂' := D.V₁'
  hr12 := D.hr12.symm
  hV₁_sub := D.hV₂_sub
  hV₂_sub := D.hV₁_sub
  hdist_V₁ := fun x hx => ⟨(D.hdist_V₂ x hx).2, (D.hdist_V₂ x hx).1⟩
  hdist_V₂ := fun x hx => ⟨(D.hdist_V₁ x hx).2, (D.hdist_V₁ x hx).1⟩
  hdist_W₁ := fun x hx => ⟨(D.hdist_W₂ x hx).2, (D.hdist_W₂ x hx).1⟩
  hdist_W₂ := fun x hx => ⟨(D.hdist_W₁ x hx).2, (D.hdist_W₁ x hx).1⟩
  hcover := fun x => by
    rcases D.hcover x with rfl | rfl | h | h | h | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  hV₁_adj := D.hV₂_adj
  hV₂_adj := D.hV₁_adj
  hno_V1V2 := fun v₂ hv₂ v₁ hv₁ h => D.hno_V1V2 v₁ hv₁ v₂ hv₂ h.symm
  hW₁_ex := D.hW₂_ex
  hW₂_ex := D.hW₁_ex
  hW₁_nb := D.hW₂_nb
  hW₂_nb := D.hW₁_nb
  hW₁_uniq := D.hW₂_uniq
  hW₂_uniq := D.hW₁_uniq
  hV₁'_ex := D.hV₂'_ex
  hV₂'_ex := D.hV₁'_ex
  hV₁_leaf := D.hV₂_leaf
  hV₂_leaf := D.hV₁_leaf
  hcard_sum := by have := D.hcard_sum; omega
  hV₁'_le := D.hV₂'_le
  hV₂'_le := D.hV₁'_le

lemma card_subset_add_children_le {k : ℕ} {T : SimpleGraph (Fin (k + 1))} [DecidableRel T.Adj]
    {V' W S_L S_C : Finset (Fin (k + 1))}
    (hL : S_L ⊆ V') (hdisj : Disjoint S_L S_C)
    (hhas : ∀ v ∈ V', ∃ w ∈ W, T.Adj v w)
    (huniq : ∀ w ∈ W, ∀ v₁ v₂, T.Adj w v₁ → T.Adj w v₂ → v₁ = v₂) :
    S_L.card + (W.filter fun w => ∃ v ∈ S_C, T.Adj v w).card ≤ W.card := by
  classical
  let W_C : Finset (Fin (k + 1)) := W.filter fun w => ∃ v ∈ S_C, T.Adj v w
  have hhas' : ∀ v : Fin (k + 1), v ∈ S_L → ∃ w ∈ W, T.Adj v w := fun v hv => hhas v (hL hv)
  let f : Fin (k + 1) → Fin (k + 1) := fun v =>
    if hv : v ∈ S_L then (hhas' v hv).choose else v
  have hmaps : Set.MapsTo f (S_L : Set (Fin (k + 1))) ((W \ W_C : Finset (Fin (k + 1))) : Set (Fin (k + 1))) := by
    intro v hv
    have hv' : v ∈ S_L := hv
    have hspec := (hhas' v hv').choose_spec
    have hfv : f v = (hhas' v hv').choose := dif_pos hv'
    rw [Finset.mem_coe, Finset.mem_sdiff, hfv]
    refine ⟨hspec.1, fun hWC => ?_⟩
    rcases (Finset.mem_filter.mp hWC).2 with ⟨v', hv'C, hadj'⟩
    have heq : v = v' := huniq _ hspec.1 v v' hspec.2.symm hadj'.symm
    exact Finset.disjoint_left.mp hdisj hv' (heq ▸ hv'C)
  have hinj : Set.InjOn f (S_L : Set (Fin (k + 1))) := by
    intro v₁ hv₁ v₂ hv₂ hfeq
    have hv₁' : v₁ ∈ S_L := hv₁
    have hv₂' : v₂ ∈ S_L := hv₂
    have h1 := (hhas' v₁ hv₁').choose_spec
    have h2 := (hhas' v₂ hv₂').choose_spec
    dsimp only [f] at hfeq
    rw [dif_pos hv₁', dif_pos hv₂'] at hfeq
    exact huniq _ h1.1 v₁ v₂ h1.2.symm (hfeq ▸ h2.2.symm)
  have hle : S_L.card ≤ (W \ W_C).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hsub : W_C ⊆ W := Finset.filter_subset _ W
  have hs := Finset.card_sdiff_add_card_eq_card hsub
  change S_L.card + W_C.card ≤ W.card
  omega

/-- Build `TreeDiam5Decomp T` from any central edge `r₁ r₂` with `∀ x, T.dist x r₁ ≤ 2 ∨ T.dist x r₂ ≤ 2`. -/
noncomputable def mkTreeDiam5Decomp {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (r₁ r₂ : Fin (k + 1)) (hr12 : T.Adj r₁ r₂)
    (hdist : ∀ x : Fin (k + 1), T.dist x r₁ ≤ 2 ∨ T.dist x r₂ ≤ 2) :
    TreeDiam5Decomp T := by
  classical
  have hr12_ne : r₁ ≠ r₂ := T.ne_of_adj hr12
  have hdr1r2 : T.dist r₁ r₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr12
  have hdr2r1 : T.dist r₂ r₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr12.symm
  let V₁ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 1 ∧ T.dist x r₂ = 2
  let V₂ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 2 ∧ T.dist x r₂ = 1
  let W₁ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 2 ∧ T.dist x r₂ = 3
  let W₂ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 3 ∧ T.dist x r₂ = 2
  let V₁' : Finset (Fin (k + 1)) := V₁.filter fun v => ∃ w ∈ W₁, T.Adj v w
  let V₂' : Finset (Fin (k + 1)) := V₂.filter fun v => ∃ w ∈ W₂, T.Adj v w
  have hcover : ∀ x : Fin (k + 1), x = r₁ ∨ x = r₂ ∨ x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ W₁ ∨ x ∈ W₂ := by
    intro x
    have hdiff := hT.dist_eq_dist_add_one_of_adj x hr12
    have hle := hdist x
    rcases hdiff with h1 | h2
    · -- T.dist x r₁ = T.dist x r₂ + 1, so dist x r₂ ≤ 2
      have hd2 : T.dist x r₂ ≤ 2 := by omega
      have hcases : T.dist x r₂ = 0 ∨ T.dist x r₂ = 1 ∨ T.dist x r₂ = 2 := by omega
      rcases hcases with hd | hd | hd
      · exact Or.inr (Or.inl ((hT.connected.dist_eq_zero_iff).mp hd))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega, hd⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega, hd⟩)))))
    · -- T.dist x r₂ = T.dist x r₁ + 1, so dist x r₁ ≤ 2
      have hd1 : T.dist x r₁ ≤ 2 := by omega
      have hcases : T.dist x r₁ = 0 ∨ T.dist x r₁ = 1 ∨ T.dist x r₁ = 2 := by omega
      rcases hcases with hd | hd | hd
      · exact Or.inl ((hT.connected.dist_eq_zero_iff).mp hd)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd, by omega⟩)))))
  have hV₁_adj : ∀ v ∈ V₁, T.Adj r₁ v := by
    intro v hv
    have hd := (Finset.mem_filter.mp hv).2.1
    rw [SimpleGraph.dist_comm] at hd
    exact SimpleGraph.dist_eq_one_iff_adj.mp hd
  have hV₂_adj : ∀ v ∈ V₂, T.Adj r₂ v := by
    intro v hv
    have hd := (Finset.mem_filter.mp hv).2.2
    rw [SimpleGraph.dist_comm] at hd
    exact SimpleGraph.dist_eq_one_iff_adj.mp hd
  have hno_V1V2 : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, ¬ T.Adj v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂ hadj
    have hd1 := (Finset.mem_filter.mp hv₁).2
    have hd2 := (Finset.mem_filter.mp hv₂).2
    have hv1_r1 : v₁ ≠ r₁ := fun h => by rw [h, SimpleGraph.dist_self] at hd1; omega
    have hv1_r2 : v₁ ≠ r₂ := fun h => by rw [h, SimpleGraph.dist_self] at hd1; omega
    have hv2_r1 : v₂ ≠ r₁ := fun h => by rw [h, SimpleGraph.dist_self] at hd2; omega
    have hv2_r2 : v₂ ≠ r₂ := fun h => by rw [h, SimpleGraph.dist_self] at hd2; omega
    have hv12 : v₁ ≠ v₂ := T.ne_of_adj hadj
    exact no_four_cycle hT hr12_ne hv2_r1.symm hv1_r1.symm hv2_r2.symm hv1_r2.symm hv12.symm
      hr12 (hV₂_adj v₂ hv₂) hadj.symm (hV₁_adj v₁ hv₁).symm
  have hno_W1W2 : ∀ w ∈ W₁, ∀ y ∈ W₂, ¬ T.Adj w y := by
    intro w hw y hy hwy
    have hdw := (Finset.mem_filter.mp hw).2
    have hdy := (Finset.mem_filter.mp hy).2
    obtain ⟨p₁, _, hp₁_len⟩ := hT.connected.exists_path_of_dist r₁ w
    rw [SimpleGraph.dist_comm] at hp₁_len
    have hp₁2 : p₁.length = 2 := hp₁_len.trans hdw.1
    let v₁ := p₁.getVert 1
    have hr1v1 : T.Adj r₁ v₁ := by
      have h := p₁.adj_getVert_succ (i := 0) (by omega)
      rwa [p₁.getVert_zero] at h
    have hv1w : T.Adj v₁ w := by
      have h := p₁.adj_getVert_succ (i := 1) (by omega)
      have h2 : p₁.getVert 2 = w := by rw [← hp₁2]; exact p₁.getVert_length
      rwa [h2] at h
    have hdv1_r1 : T.dist v₁ r₁ = 1 := by
      rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hr1v1
    have hdv1_r2 : T.dist v₁ r₂ = 2 := by
      have hdiff := hT.dist_eq_dist_add_one_of_adj v₁ hr12
      have hne : v₁ ≠ r₂ := fun h => by
        have : T.dist r₂ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (h ▸ hv1w)
        rw [SimpleGraph.dist_comm] at this; omega
      have hpos : 0 < T.dist v₁ r₂ := Nat.pos_of_ne_zero (fun h0 => hne (hT.connected.dist_eq_zero_iff.mp h0))
      omega
    obtain ⟨p₂, _, hp₂_len⟩ := hT.connected.exists_path_of_dist r₂ y
    rw [SimpleGraph.dist_comm] at hp₂_len
    have hp₂2 : p₂.length = 2 := hp₂_len.trans hdy.2
    let v₂ := p₂.getVert 1
    have hr2v2 : T.Adj r₂ v₂ := by
      have h := p₂.adj_getVert_succ (i := 0) (by omega)
      rwa [p₂.getVert_zero] at h
    have hv2y : T.Adj v₂ y := by
      have h := p₂.adj_getVert_succ (i := 1) (by omega)
      have h2 : p₂.getVert 2 = y := by rw [← hp₂2]; exact p₂.getVert_length
      rwa [h2] at h
    have hdv2_r2 : T.dist v₂ r₂ = 1 := by
      rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hr2v2
    have hdv2_r1 : T.dist v₂ r₁ = 2 := by
      have hdiff := hT.dist_eq_dist_add_one_of_adj v₂ hr12
      have hne : v₂ ≠ r₁ := fun h => by
        have : T.dist r₁ y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (h ▸ hv2y)
        rw [SimpleGraph.dist_comm] at this; omega
      have hpos : 0 < T.dist v₂ r₁ := Nat.pos_of_ne_zero (fun h0 => hne (hT.connected.dist_eq_zero_iff.mp h0))
      omega
    have hdr1_r1 : T.dist r₁ r₁ = 0 := SimpleGraph.dist_self
    have hdr2_r2 : T.dist r₂ r₂ = 0 := SimpleGraph.dist_self
    have hne : ∀ a b : Fin (k + 1), T.dist a r₁ ≠ T.dist b r₁ ∨ T.dist a r₂ ≠ T.dist b r₂ → a ≠ b :=
      fun a b h hab => by subst hab; rcases h with h | h <;> exact h rfl
    let q : T.Walk r₂ r₁ :=
      Walk.cons hr2v2 (Walk.cons hv2y (Walk.cons hwy.symm (Walk.cons hv1w.symm (Walk.cons hr1v1.symm Walk.nil))))
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      simp [q, hne r₂ v₂ (by omega), hne r₂ y (by omega), hne r₂ w (by omega),
        hne r₂ v₁ (by omega), hne r₂ r₁ (by omega), hne v₂ y (by omega), hne v₂ w (by omega),
        hne v₂ v₁ (by omega), hne v₂ r₁ (by omega), hne y w (by omega), hne y v₁ (by omega),
        hne y r₁ (by omega), hne w v₁ (by omega), hne w r₁ (by omega), hne v₁ r₁ (by omega)]
    have hnotmem : s(r₁, r₂) ∉ q.edges := by
      simp [q, Sym2.eq_iff, hne r₁ r₂ (by omega), hne r₁ v₂ (by omega), hne r₁ y (by omega),
        hne r₁ w (by omega), hne r₁ v₁ (by omega), hne r₂ v₂ (by omega), hne r₂ v₁ (by omega)]
    exact hT.isAcyclic _ ((Walk.cons_isCycle_iff q hr12).mpr ⟨hq_path, hnotmem⟩)
  have hW₁_nb_V1 : ∀ w ∈ W₁, ∀ y, T.Adj w y → y ∈ V₁ := by
    intro w hw y hwy
    have hdw := (Finset.mem_filter.mp hw).2
    have h1 := hT.dist_eq_dist_add_one_of_adj r₁ hwy
    have h2 := hT.dist_eq_dist_add_one_of_adj r₂ hwy
    rw [SimpleGraph.dist_comm (u := r₁) (v := w), SimpleGraph.dist_comm (u := r₁) (v := y)] at h1
    rw [SimpleGraph.dist_comm (u := r₂) (v := w), SimpleGraph.dist_comm (u := r₂) (v := y)] at h2
    have hle := hdist y
    have hdiffy := hT.dist_eq_dist_add_one_of_adj y hr12
    by_cases hyW2 : T.dist y r₁ = 3 ∧ T.dist y r₂ = 2
    · exact False.elim (hno_W1W2 w hw y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyW2⟩) hwy)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, by omega⟩
  have hW₂_nb_V2 : ∀ w ∈ W₂, ∀ y, T.Adj w y → y ∈ V₂ := by
    intro w hw y hwy
    have hdw := (Finset.mem_filter.mp hw).2
    have h1 := hT.dist_eq_dist_add_one_of_adj r₁ hwy
    have h2 := hT.dist_eq_dist_add_one_of_adj r₂ hwy
    rw [SimpleGraph.dist_comm (u := r₁) (v := w), SimpleGraph.dist_comm (u := r₁) (v := y)] at h1
    rw [SimpleGraph.dist_comm (u := r₂) (v := w), SimpleGraph.dist_comm (u := r₂) (v := y)] at h2
    have hle := hdist y
    have hdiffy := hT.dist_eq_dist_add_one_of_adj y hr12
    by_cases hyW1 : T.dist y r₁ = 2 ∧ T.dist y r₂ = 3
    · exact False.elim (hno_W1W2 y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyW1⟩) w hw hwy.symm)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, by omega⟩
  have hW₁_uniq : ∀ w ∈ W₁, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂ := by
    intro w hw y₁ y₂ h1 h2
    by_contra hne
    have hy1 : y₁ ∈ V₁ := hW₁_nb_V1 w hw y₁ h1
    have hy2 : y₂ ∈ V₁ := hW₁_nb_V1 w hw y₂ h2
    have hdw := (Finset.mem_filter.mp hw).2
    have hdy1 := (Finset.mem_filter.mp hy1).2
    have hdy2 := (Finset.mem_filter.mp hy2).2
    have hr1y1 : r₁ ≠ y₁ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy1; omega
    have hr1y2 : r₁ ≠ y₂ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy2; omega
    have hr1w : r₁ ≠ w := fun h => by rw [← h, SimpleGraph.dist_self] at hdw; omega
    exact no_four_cycle hT hr1y1 hr1w hr1y2 (T.ne_of_adj h1).symm hne (T.ne_of_adj h2)
      (hV₁_adj y₁ hy1) h1.symm h2 (hV₁_adj y₂ hy2).symm
  have hW₂_uniq : ∀ w ∈ W₂, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂ := by
    intro w hw y₁ y₂ h1 h2
    by_contra hne
    have hy1 : y₁ ∈ V₂ := hW₂_nb_V2 w hw y₁ h1
    have hy2 : y₂ ∈ V₂ := hW₂_nb_V2 w hw y₂ h2
    have hdw := (Finset.mem_filter.mp hw).2
    have hdy1 := (Finset.mem_filter.mp hy1).2
    have hdy2 := (Finset.mem_filter.mp hy2).2
    have hr2y1 : r₂ ≠ y₁ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy1; omega
    have hr2y2 : r₂ ≠ y₂ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy2; omega
    have hr2w : r₂ ≠ w := fun h => by rw [← h, SimpleGraph.dist_self] at hdw; omega
    exact no_four_cycle hT hr2y1 hr2w hr2y2 (T.ne_of_adj h1).symm hne (T.ne_of_adj h2)
      (hV₂_adj y₁ hy1) h1.symm h2 (hV₂_adj y₂ hy2).symm
  have hW₁_ex : ∀ w ∈ W₁, ∃ v ∈ V₁', T.Adj v w := by
    intro w hw
    have hdw := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist r₁ w
    rw [SimpleGraph.dist_comm] at hp_len
    have hp2 : p.length = 2 := hp_len.trans hdw.1
    let v := p.getVert 1
    have hvw : T.Adj v w := by
      have h := p.adj_getVert_succ (i := 1) (by omega)
      have h2 : p.getVert 2 = w := by rw [← hp2]; exact p.getVert_length
      rwa [h2] at h
    have hvV1 : v ∈ V₁ := hW₁_nb_V1 w hw v hvw.symm
    exact ⟨v, Finset.mem_filter.mpr ⟨hvV1, w, hw, hvw⟩, hvw⟩
  have hW₂_ex : ∀ w ∈ W₂, ∃ v ∈ V₂', T.Adj v w := by
    intro w hw
    have hdw := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist r₂ w
    rw [SimpleGraph.dist_comm] at hp_len
    have hp2 : p.length = 2 := hp_len.trans hdw.2
    let v := p.getVert 1
    have hvw : T.Adj v w := by
      have h := p.adj_getVert_succ (i := 1) (by omega)
      have h2 : p.getVert 2 = w := by rw [← hp2]; exact p.getVert_length
      rwa [h2] at h
    have hvV2 : v ∈ V₂ := hW₂_nb_V2 w hw v hvw.symm
    exact ⟨v, Finset.mem_filter.mpr ⟨hvV2, w, hw, hvw⟩, hvw⟩
  have hW₁_nb : ∀ w ∈ W₁, ∀ y, T.Adj w y → y ∈ V₁' := fun w hw y hwy =>
    Finset.mem_filter.mpr ⟨hW₁_nb_V1 w hw y hwy, w, hw, hwy.symm⟩
  have hW₂_nb : ∀ w ∈ W₂, ∀ y, T.Adj w y → y ∈ V₂' := fun w hw y hwy =>
    Finset.mem_filter.mpr ⟨hW₂_nb_V2 w hw y hwy, w, hw, hwy.symm⟩
  have hV₁_leaf : ∀ v ∈ V₁, v ∉ V₁' → ∀ y, T.Adj v y → y = r₁ := by
    intro v hv hv' y hvy
    rcases hcover y with rfl | rfl | hyV1 | hyV2 | hyW1 | hyW2
    · rfl
    · have hdv := (Finset.mem_filter.mp hv).2
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hvy
      omega
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyV1).2
      have hne := hT.dist_ne_of_adj r₁ hvy
      rw [SimpleGraph.dist_comm (u := r₁) (v := v), SimpleGraph.dist_comm (u := r₁) (v := y)] at hne
      omega
    · exact False.elim (hno_V1V2 v hv y hyV2 hvy)
    · exact False.elim (hv' (Finset.mem_filter.mpr ⟨hv, y, hyW1, hvy⟩))
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyW2).2
      have h1 := hT.dist_eq_dist_add_one_of_adj r₁ hvy
      rw [SimpleGraph.dist_comm (u := r₁) (v := v), SimpleGraph.dist_comm (u := r₁) (v := y)] at h1
      omega
  have hV₂_leaf : ∀ v ∈ V₂, v ∉ V₂' → ∀ y, T.Adj v y → y = r₂ := by
    intro v hv hv' y hvy
    rcases hcover y with rfl | rfl | hyV1 | hyV2 | hyW1 | hyW2
    · have hdv := (Finset.mem_filter.mp hv).2
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hvy
      omega
    · rfl
    · exact False.elim (hno_V1V2 y hyV1 v hv hvy.symm)
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyV2).2
      have hne := hT.dist_ne_of_adj r₂ hvy
      rw [SimpleGraph.dist_comm (u := r₂) (v := v), SimpleGraph.dist_comm (u := r₂) (v := y)] at hne
      omega
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyW1).2
      have h2 := hT.dist_eq_dist_add_one_of_adj r₂ hvy
      rw [SimpleGraph.dist_comm (u := r₂) (v := v), SimpleGraph.dist_comm (u := r₂) (v := y)] at h2
      omega
    · exact False.elim (hv' (Finset.mem_filter.mpr ⟨hv, y, hyW2, hvy⟩))
  -- Cardinality sum via pairwise disjoint union = univ
  have hdisj_all :
      (({r₁, r₂} : Finset (Fin (k + 1))) ∪ (V₁ ∪ V₂ ∪ W₁ ∪ W₂)) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    rcases hcover x with h | h | h | h | h | h <;> tauto
  have hcard_sum : V₁.card + V₂.card + W₁.card + W₂.card = k - 1 := by
    have hd_rV : Disjoint ({r₁, r₂} : Finset (Fin (k + 1))) (V₁ ∪ V₂ ∪ W₁ ∪ W₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, V₁, V₂, W₁, W₂] at hx2
      rcases hx1 with rfl | rfl <;>
        rcases hx2 with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
        simp only [SimpleGraph.dist_self] at h1 h2 <;> omega
    have hd_12 : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hd_12W1 : Disjoint (V₁ ∪ V₂) W₁ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;>
        (have a := (Finset.mem_filter.mp h).2; omega)
    have hd_12W1W2 : Disjoint (V₁ ∪ V₂ ∪ W₁) W₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h12 | hW1
      · rcases Finset.mem_union.mp h12 with h | h <;>
          (have a := (Finset.mem_filter.mp h).2; omega)
      · have a := (Finset.mem_filter.mp hW1).2; omega
    have htot : (({r₁, r₂} : Finset (Fin (k + 1))) ∪ (V₁ ∪ V₂ ∪ W₁ ∪ W₂)).card = k + 1 := by
      rw [hdisj_all, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd_rV, Finset.card_pair hr12_ne,
      Finset.card_union_of_disjoint hd_12W1W2, Finset.card_union_of_disjoint hd_12W1,
      Finset.card_union_of_disjoint hd_12] at htot
    omega
  have hV₁'_le : V₁'.card ≤ W₁.card := by
    have h := card_subset_add_children_le (T := T) (V' := V₁') (W := W₁) (S_L := V₁') (S_C := ∅)
      Finset.Subset.rfl (Finset.disjoint_empty_right _)
      (fun v hv => (Finset.mem_filter.mp hv).2) hW₁_uniq
    omega
  have hV₂'_le : V₂'.card ≤ W₂.card := by
    have h := card_subset_add_children_le (T := T) (V' := V₂') (W := W₂) (S_L := V₂') (S_C := ∅)
      Finset.Subset.rfl (Finset.disjoint_empty_right _)
      (fun v hv => (Finset.mem_filter.mp hv).2) hW₂_uniq
    omega
  exact
    { r₁ := r₁, r₂ := r₂, V₁ := V₁, V₂ := V₂, W₁ := W₁, W₂ := W₂, V₁' := V₁', V₂' := V₂'
      hr12 := hr12
      hV₁_sub := Finset.filter_subset _ V₁
      hV₂_sub := Finset.filter_subset _ V₂
      hdist_V₁ := fun x hx => (Finset.mem_filter.mp hx).2
      hdist_V₂ := fun x hx => (Finset.mem_filter.mp hx).2
      hdist_W₁ := fun x hx => (Finset.mem_filter.mp hx).2
      hdist_W₂ := fun x hx => (Finset.mem_filter.mp hx).2
      hcover := hcover
      hV₁_adj := hV₁_adj
      hV₂_adj := hV₂_adj
      hno_V1V2 := hno_V1V2
      hW₁_ex := hW₁_ex
      hW₂_ex := hW₂_ex
      hW₁_nb := hW₁_nb
      hW₂_nb := hW₂_nb
      hW₁_uniq := hW₁_uniq
      hW₂_uniq := hW₂_uniq
      hV₁'_ex := fun v hv => (Finset.mem_filter.mp hv).2
      hV₂'_ex := fun v hv => (Finset.mem_filter.mp hv).2
      hV₁_leaf := hV₁_leaf
      hV₂_leaf := hV₂_leaf
      hcard_sum := hcard_sum
      hV₁'_le := hV₁'_le
      hV₂'_le := hV₂'_le }

/-- Helper for Piguet-Stein Step 2: if `B` is independent, `v ∈ L` has `4 * deg_B(v) ≥ k`,
`4 * |V₁'| < k`, and `2 * |V₂'| < k`, then `T` embeds in `G`. -/
lemma ps_step2_embed {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree) (D : TreeDiam5Decomp T)
    {L B : Finset (Fin n)}
    (hL_deg : ∀ x ∈ L, k ≤ G.degree x)
    (hB_sub : B ⊆ L) (hB_degL : ∀ b ∈ B, k ≤ 2 * degIn G L b)
    (hB_indep : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂)
    {v : Fin n} (hvL : v ∈ L) (hv_degB : k ≤ 4 * degIn G B v)
    (hV1'_lt : 4 * D.V₁'.card < k) (hV2'_lt : 2 * D.V₂'.card < k) :
    Nonempty (T.Copy G) := by
  classical
  let φ₀ : PartEmb T G {D.r₁} :=
    { toFun := fun _ => v
      injOn := fun a ha b hb _ =>
        (Finset.mem_singleton.mp (Finset.mem_coe.mp ha)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hb)).symm
      mapAdj := fun a ha b hb hab => False.elim
        (T.ne_of_adj hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)) }
  let W_a : Finset (Fin (k + 1)) := insert D.r₂ D.V₁'
  have hr2_notV1' : D.r₂ ∉ D.V₁' := fun h => by
    have hd := D.hdist_V₁ D.r₂ (D.hV₁_sub h)
    rw [SimpleGraph.dist_self] at hd; omega
  have hr1_notWa : D.r₁ ∉ W_a := by
    simp only [W_a, Finset.mem_insert, not_or]
    refine ⟨T.ne_of_adj D.hr12, fun h => ?_⟩
    have hd := D.hdist_V₁ D.r₁ (D.hV₁_sub h)
    rw [SimpleGraph.dist_self] at hd; omega
  have hdisj_a : Disjoint W_a {D.r₁} := Finset.disjoint_singleton_right.mpr hr1_notWa
  have hindep_a : ∀ x ∈ W_a, ∀ y ∈ W_a, ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx : T.dist x D.r₁ = 1 := by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact SimpleGraph.dist_eq_one_iff_adj.mpr D.hr12.symm
      · exact (D.hdist_V₁ x (D.hV₁_sub hx')).1
    have hdy : T.dist y D.r₁ = 1 := by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact SimpleGraph.dist_eq_one_iff_adj.mpr D.hr12.symm
      · exact (D.hdist_V₁ y (D.hV₁_sub hy')).1
    have hne := hT.dist_ne_of_adj D.r₁ hxy
    rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne
    omega
  have hcap_a : ∀ w ∈ W_a,
      W_a.card ≤ ((G.neighborFinset (φ₀.toFun D.r₁) ∩ B) \
        (({D.r₁} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
    intro w _
    have hWa_card : W_a.card = D.V₁'.card + 1 := Finset.card_insert_of_notMem hr2_notV1'
    have h1 : φ₀.toFun D.r₁ = v := rfl
    have hnot : v ∉ G.neighborFinset v ∩ B := fun hm =>
      G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp hm).1)
    have hsdiff : (G.neighborFinset v ∩ B) \ {v} = G.neighborFinset v ∩ B :=
      (Finset.sdiff_singleton_eq_erase v _).trans (Finset.erase_eq_of_notMem hnot)
    have himg : ({D.r₁} : Finset (Fin (k + 1))).image φ₀.toFun = {v} := by simp [φ₀]
    rw [h1, himg, hsdiff]
    change W_a.card ≤ degIn G B v
    omega
  obtain ⟨φ₁, hφ₁_r1, hφ₁_B⟩ := φ₀.extendIndep W_a (fun _ => D.r₁) B hdisj_a hindep_a
    (fun _ _ => Finset.mem_singleton_self D.r₁)
    (fun _ _ u hu _ => Finset.mem_singleton.mp hu) hcap_a
  let U₁ : Finset (Fin (k + 1)) := {D.r₁} ∪ W_a
  have hu_memB : φ₁.toFun D.r₂ ∈ B := hφ₁_B D.r₂ (Finset.mem_insert_self D.r₂ D.V₁')
  have hdisj_b : Disjoint D.V₂' U₁ := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    have hdx := D.hdist_V₂ x (D.hV₂_sub hx)
    simp only [U₁, W_a, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hxU
    rcases hxU with rfl | rfl | hxV1
    · rw [SimpleGraph.dist_self] at hdx; omega
    · rw [SimpleGraph.dist_self] at hdx; omega
    · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
  have hindep_b : ∀ x ∈ D.V₂', ∀ y ∈ D.V₂', ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx := (D.hdist_V₂ x (D.hV₂_sub hx)).2
    have hdy := (D.hdist_V₂ y (D.hV₂_sub hy)).2
    have hne := hT.dist_ne_of_adj D.r₂ hxy
    rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne
    omega
  have hp_uniq_b : ∀ w ∈ D.V₂', ∀ x ∈ U₁, T.Adj w x → x = D.r₂ := by
    intro w hw x hx hwx
    have hdw := D.hdist_V₂ w (D.hV₂_sub hw)
    simp only [U₁, W_a, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxV1
    · have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega
    · rfl
    · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hxV1) w (D.hV₂_sub hw) hwx.symm)
  have hcap_b : ∀ w ∈ D.V₂',
      D.V₂'.card ≤ ((G.neighborFinset (φ₁.toFun D.r₂) ∩ L) \ (U₁.image φ₁.toFun)).card := by
    intro w _
    have hinter_sub : (U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun D.r₂) ∩ L) ⊆ {v} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
      rcases Finset.mem_image.mp hzU with ⟨x, hxU, rfl⟩
      have hadj : G.Adj (φ₁.toFun D.r₂) (φ₁.toFun x) :=
        (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hzNL).1
      rcases Finset.mem_union.mp hxU with hxr1 | hxWa
      · have hx1 : x = D.r₁ := Finset.mem_singleton.mp hxr1
        rw [hx1, hφ₁_r1 D.r₁ (Finset.mem_singleton_self D.r₁)]
        exact Finset.mem_singleton_self v
      · exact False.elim (hB_indep (φ₁.toFun D.r₂) hu_memB (φ₁.toFun x) (hφ₁_B x hxWa) hadj)
    have hinter_le : ((U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun D.r₂) ∩ L)).card ≤ 1 :=
      (Finset.card_le_card hinter_sub).trans (by simp)
    have hdeg : k ≤ 2 * degIn G L (φ₁.toFun D.r₂) := hB_degL _ hu_memB
    rw [Finset.card_sdiff]
    change D.V₂'.card ≤ degIn G L (φ₁.toFun D.r₂) - _
    omega
  obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep D.V₂' (fun _ => D.r₂) L hdisj_b hindep_b
    (fun _ _ => Finset.mem_union_right _ (Finset.mem_insert_self D.r₂ D.V₁')) hp_uniq_b hcap_b
  let U₂ := U₁ ∪ D.V₂'
  have hU₂_L : ∀ x ∈ U₂, φ₂.toFun x ∈ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU1 | hxV2'
    · rw [hφ₂_U1 x hxU1]
      rcases Finset.mem_union.mp hxU1 with hxr1 | hxWa
      · rw [Finset.mem_singleton.mp hxr1, hφ₁_r1 D.r₁ (Finset.mem_singleton_self D.r₁)]
        exact hvL
      · exact hB_sub (hφ₁_B x hxWa)
    · exact hφ₂_L x hxV2'
  let parent : Fin (k + 1) → Fin (k + 1) := fun x =>
    if hx : x ∈ D.W₁ then (D.hW₁_ex x hx).choose
    else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
    else if x ∈ D.V₁ then D.r₁ else D.r₂
  refine φ₂.extendLeaves parent ?_ ?_ ?_
  · intro x hx
    by_cases hxW1 : x ∈ D.W₁
    · simp only [parent, dif_pos hxW1]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (D.hW₁_ex x hxW1).choose_spec.1))
    · by_cases hxW2 : x ∈ D.W₂
      · simp only [parent, dif_neg hxW1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hW₂_ex x hxW2).choose_spec.1
      · by_cases hxV1 : x ∈ D.V₁
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_pos hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self D.r₁))
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_neg hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self D.r₂ D.V₁'))
  · intro x hx y hxy
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
    · have hxnotV1' : x ∉ D.V₁' := fun h =>
        hx (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)))
      have hxnotW1 : x ∉ D.W₁ := fun h => by
        have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hxnotW2 : x ∉ D.W₂ := fun h => by
        have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [parent, dif_neg hxnotW1, dif_neg hxnotW2, if_pos hxV1]
      exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
    · have hxnotV2' : x ∉ D.V₂' := fun h => hx (Finset.mem_union_right _ h)
      have hxnotW1 : x ∉ D.W₁ := fun h => by
        have := D.hdist_V₂ x hxV2; have := D.hdist_W₁ x h; omega
      have hxnotW2 : x ∉ D.W₂ := fun h => by
        have := D.hdist_V₂ x hxV2; have := D.hdist_W₂ x h; omega
      have hxnotV1 : x ∉ D.V₁ := fun h => by
        have := D.hdist_V₂ x hxV2; have := D.hdist_V₁ x h; omega
      simp only [parent, dif_neg hxnotW1, dif_neg hxnotW2, if_neg hxnotV1]
      exact D.hV₂_leaf x hxV2 hxnotV2' y hxy
    · simp only [parent, dif_pos hxW1]
      exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
    · have hxnotW1 : x ∉ D.W₁ := fun h => by
        have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [parent, dif_neg hxnotW1, dif_pos hxW2]
      exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
  · intro x hx
    apply hL_deg
    apply hU₂_L
    by_cases hxW1 : x ∈ D.W₁
    · simp only [parent, dif_pos hxW1]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (D.hW₁_ex x hxW1).choose_spec.1))
    · by_cases hxW2 : x ∈ D.W₂
      · simp only [parent, dif_neg hxW1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hW₂_ex x hxW2).choose_spec.1
      · by_cases hxV1 : x ∈ D.V₁
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_pos hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self D.r₁))
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_neg hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self D.r₂ D.V₁'))

/-- Shared embedding routine for Piguet-Stein Steps 3 and 5:
given `r₁ ↦ u ∈ L`, `r₂ ↦ v ∈ B ∪ C` adjacent in `G` with `|V₁'| + 1 ≤ deg_{C ∪ L}(u)` and
(when `v ∈ B`) `e(B, C) = 0`, embeds `T` into `G`. -/
lemma ps_step35_embed {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree) (D : TreeDiam5Decomp T)
    {L C : Finset (Fin n)}
    (hLC_disj : Disjoint L C)
    (hL_deg : ∀ x ∈ L, k ≤ G.degree x)
    (hC_degL : ∀ c ∈ C, k ≤ 2 * degIn G L c)
    {u v : Fin n} (huL : u ∈ L) (huv : G.Adj u v)
    (hv_degL : k ≤ 2 * degIn G L v)
    (hv_not_adj_C : ∀ c ∈ C, ¬ G.Adj c v)
    (hu_cap : D.V₁'.card + 1 ≤ degIn G (C ∪ L) u)
    (hW1V2 : 2 * (D.W₁.card + D.V₂.card) < k) :
    Nonempty (T.Copy G) := by
  classical
  let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 huv
  have hφ₀_r1 : φ₀.toFun D.r₁ = u := by simp [φ₀, partEmbEdge]
  have hφ₀_r2 : φ₀.toFun D.r₂ = v := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
  have hdisj1 : Disjoint D.V₁' {D.r₁, D.r₂} := by
    rw [Finset.disjoint_left]
    intro x hx hxr
    have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
    rcases Finset.mem_insert.mp hxr with rfl | hxr2
    · rw [SimpleGraph.dist_self] at hdx; omega
    · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
  have hindep1 : ∀ x ∈ D.V₁', ∀ y ∈ D.V₁', ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx := (D.hdist_V₁ x (D.hV₁_sub hx)).1
    have hdy := (D.hdist_V₁ y (D.hV₁_sub hy)).1
    have hne := hT.dist_ne_of_adj D.r₁ hxy
    rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne
    omega
  have hp_uniq1 : ∀ w ∈ D.V₁', ∀ x ∈ ({D.r₁, D.r₂} : Finset (Fin (k + 1))), T.Adj w x → x = D.r₁ := by
    intro w hw x hx hwx
    rcases Finset.mem_insert.mp hx with rfl | hxr2
    · rfl
    · rw [Finset.mem_singleton.mp hxr2] at hwx
      have hdw := D.hdist_V₁ w (D.hV₁_sub hw)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
      omega
  have hcap1 : ∀ w ∈ D.V₁',
      D.V₁'.card ≤ ((G.neighborFinset (φ₀.toFun D.r₁) ∩ (C ∪ L)) \
        (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
    intro w _
    rw [hφ₀_r1]
    have himg : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u, v} := by
      ext z; simp [hφ₀_r1, hφ₀_r2]
    have hsub : {u, v} ∩ (G.neighborFinset u ∩ (C ∪ L)) ⊆ {v} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzuv, hzN⟩
      rcases Finset.mem_insert.mp hzuv with hzu | hzv
      · rw [hzu] at hzN
        exact False.elim (G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hzN).1))
      · exact hzv
    have hinter_le : (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun ∩
        (G.neighborFinset u ∩ (C ∪ L))).card ≤ 1 := by
      rw [himg]
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.card_sdiff]
    change D.V₁'.card ≤ degIn G (C ∪ L) u - _
    omega
  obtain ⟨φ₁, hφ₁_0, hφ₁_CL⟩ := φ₀.extendIndep D.V₁' (fun _ => D.r₁) (C ∪ L) hdisj1 hindep1
    (fun _ _ => Finset.mem_insert_self D.r₁ {D.r₂}) hp_uniq1 hcap1
  let U₁ : Finset (Fin (k + 1)) := {D.r₁, D.r₂} ∪ D.V₁'
  have hφ₁_r1 : φ₁.toFun D.r₁ = u := by
    rw [hφ₁_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
  have hφ₁_r2 : φ₁.toFun D.r₂ = v := by
    rw [hφ₁_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
  let V₁C : Finset (Fin (k + 1)) := D.V₁'.filter fun x => φ₁.toFun x ∈ C
  let V₁L : Finset (Fin (k + 1)) := D.V₁'.filter fun x => φ₁.toFun x ∈ L
  let W₁C : Finset (Fin (k + 1)) := D.W₁.filter fun w => ∃ x ∈ V₁C, T.Adj x w
  have hV1_disj : Disjoint V₁L V₁C := by
    rw [Finset.disjoint_left]
    intro x hxL hxC
    exact Finset.disjoint_left.mp hLC_disj (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxC).2
  have hV1L_W1C_le : V₁L.card + W₁C.card ≤ D.W₁.card :=
    card_subset_add_children_le (T := T) (V' := D.V₁') (W := D.W₁) (S_L := V₁L) (S_C := V₁C)
      (Finset.filter_subset _ _) hV1_disj D.hV₁'_ex D.hW₁_uniq
  let W₂_emb : Finset (Fin (k + 1)) := W₁C ∪ D.V₂
  have hW1C_V2_disj : Disjoint W₁C D.V₂ := by
    rw [Finset.disjoint_left]
    intro x hxW hxV2
    have := D.hdist_W₁ x (Finset.mem_filter.mp hxW).1
    have := D.hdist_V₂ x hxV2
    omega
  have hdisj2 : Disjoint W₂_emb U₁ := by
    rw [Finset.disjoint_left]
    intro x hxW hxU
    simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases Finset.mem_union.mp hxW with hx1 | hx2
    · have hdx := D.hdist_W₁ x (Finset.mem_filter.mp hx1).1
      rcases hxU with (rfl | rfl) | hxV1
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
    · have hdx := D.hdist_V₂ x hx2
      rcases hxU with (rfl | rfl) | hxV1
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
  have hindep2 : ∀ x ∈ W₂_emb, ∀ y ∈ W₂_emb, ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx : T.dist x D.r₁ = 2 := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (D.hdist_W₁ x (Finset.mem_filter.mp hx1).1).1
      · exact (D.hdist_V₂ x hx2).1
    have hdy : T.dist y D.r₁ = 2 := by
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact (D.hdist_W₁ y (Finset.mem_filter.mp hy1).1).1
      · exact (D.hdist_V₂ y hy2).1
    have hne := hT.dist_ne_of_adj D.r₁ hxy
    rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne
    omega
  let p2 : Fin (k + 1) → Fin (k + 1) := fun w =>
    if hw : w ∈ W₁C then (D.hW₁_ex w (Finset.mem_filter.mp hw).1).choose else D.r₂
  have hp2_mem : ∀ w ∈ W₂_emb, p2 w ∈ U₁ := by
    intro w hw
    by_cases hw1 : w ∈ W₁C
    · simp only [p2, dif_pos hw1]
      exact Finset.mem_union_right _ (D.hW₁_ex w (Finset.mem_filter.mp hw1).1).choose_spec.1
    · simp only [p2, dif_neg hw1]
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self D.r₂))
  have hp2_uniq : ∀ w ∈ W₂_emb, ∀ x ∈ U₁, T.Adj w x → x = p2 w := by
    intro w hw x hx hwx
    by_cases hw1 : w ∈ W₁C
    · simp only [p2, dif_pos hw1]
      have hwW1 : w ∈ D.W₁ := (Finset.mem_filter.mp hw1).1
      exact D.hW₁_uniq w hwW1 x _ hwx (D.hW₁_ex w hwW1).choose_spec.2.symm
    · simp only [p2, dif_neg hw1]
      have hwV2 : w ∈ D.V₂ := (Finset.mem_union.mp hw).resolve_left hw1
      have hdw := D.hdist_V₂ w hwV2
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hxV1
      · have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega
      · rfl
      · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hxV1) w hwV2 hwx.symm)
  have hcap2 : ∀ w ∈ W₂_emb,
      W₂_emb.card ≤ ((G.neighborFinset (φ₁.toFun (p2 w)) ∩ L) \ (U₁.image φ₁.toFun)).card := by
    intro w hw
    have hW2_card : W₂_emb.card = W₁C.card + D.V₂.card :=
      Finset.card_union_of_disjoint hW1C_V2_disj
    -- Both cases: v is NOT in G.neighborFinset (φ₁ (p2 w)) ∩ L, and V₁C maps into C (disjoint from L)!
    have hnotv : v ∉ G.neighborFinset (φ₁.toFun (p2 w)) ∩ L := by
      intro hmem
      have hadj : G.Adj (φ₁.toFun (p2 w)) v :=
        (G.mem_neighborFinset _ v).mp (Finset.mem_inter.mp hmem).1
      by_cases hw1 : w ∈ W₁C
      · simp only [p2, dif_pos hw1] at hadj
        have hwW1 : w ∈ D.W₁ := (Finset.mem_filter.mp hw1).1
        rcases (Finset.mem_filter.mp hw1).2 with ⟨x₀, hx₀C, hx₀w⟩
        have heq : (D.hW₁_ex w hwW1).choose = x₀ :=
          D.hW₁_uniq w hwW1 _ x₀ (D.hW₁_ex w hwW1).choose_spec.2.symm hx₀w.symm
        rw [heq] at hadj
        exact hv_not_adj_C (φ₁.toFun x₀) (Finset.mem_filter.mp hx₀C).2 hadj
      · simp only [p2, dif_neg hw1, hφ₁_r2] at hadj
        exact G.loopless.irrefl v hadj
    have hinter_sub :
        (U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun (p2 w)) ∩ L) ⊆
          insert u (V₁L.image φ₁.toFun) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
      have hzL : z ∈ L := (Finset.mem_inter.mp hzNL).2
      rcases Finset.mem_image.mp hzU with ⟨x, hxU, rfl⟩
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with (rfl | rfl) | hxV1'
      · rw [hφ₁_r1]; exact Finset.mem_insert_self u _
      · rw [hφ₁_r2] at hzNL; exact False.elim (hnotv hzNL)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem φ₁.toFun (Finset.mem_filter.mpr ⟨hxV1', hzL⟩))
    have hinter_le :
        ((U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun (p2 w)) ∩ L)).card ≤ 1 + V₁L.card := by
      have h1 := Finset.card_le_card hinter_sub
      have h2 : (insert u (V₁L.image φ₁.toFun)).card ≤ (V₁L.image φ₁.toFun).card + 1 :=
        Finset.card_insert_le _ _
      have h3 : (V₁L.image φ₁.toFun).card ≤ V₁L.card := Finset.card_image_le
      omega
    have hdeg_p2 : k ≤ 2 * degIn G L (φ₁.toFun (p2 w)) := by
      by_cases hw1 : w ∈ W₁C
      · simp only [p2, dif_pos hw1]
        have hwW1 : w ∈ D.W₁ := (Finset.mem_filter.mp hw1).1
        rcases (Finset.mem_filter.mp hw1).2 with ⟨x₀, hx₀C, hx₀w⟩
        have heq : (D.hW₁_ex w hwW1).choose = x₀ :=
          D.hW₁_uniq w hwW1 _ x₀ (D.hW₁_ex w hwW1).choose_spec.2.symm hx₀w.symm
        rw [heq]
        exact hC_degL _ (Finset.mem_filter.mp hx₀C).2
      · simp only [p2, dif_neg hw1, hφ₁_r2]
        exact hv_degL
    rw [Finset.card_sdiff]
    change W₂_emb.card ≤ degIn G L (φ₁.toFun (p2 w)) - _
    omega
  obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep W₂_emb p2 L hdisj2 hindep2 hp2_mem hp2_uniq hcap2
  let U₂ := U₁ ∪ W₂_emb
  let leafPar : Fin (k + 1) → Fin (k + 1) := fun x =>
    if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
    else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
    else D.r₁
  refine φ₂.extendLeaves leafPar ?_ ?_ ?_
  · intro x hx
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hnotW2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_neg hnotW2]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2)))
    · simp only [leafPar, dif_pos hxW1]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1)
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_pos hxW2]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1))
  · intro x hx y hxy
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    · have hxnotV1' : x ∉ D.V₁' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hnotW2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_neg hnotW2]
      exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
    · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2)))
    · simp only [leafPar, dif_pos hxW1]
      exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_pos hxW2]
      exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
  · intro x hx
    apply hL_deg
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hnotW2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_neg hnotW2]
      rw [hφ₂_U1 D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), hφ₁_r1]
      exact huL
    · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2)))
    · simp only [leafPar, dif_pos hxW1]
      let p := (D.hW₁_ex x hxW1).choose
      have hp_spec := (D.hW₁_ex x hxW1).choose_spec
      rw [hφ₂_U1 p (Finset.mem_union_right _ hp_spec.1)]
      have hCL := hφ₁_CL p hp_spec.1
      rcases Finset.mem_union.mp hCL with hpC | hpL
      · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hxW1, p, Finset.mem_filter.mpr ⟨hp_spec.1, hpC⟩, hp_spec.2⟩))))
      · exact hpL
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_pos hxW2]
      exact hφ₂_L _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1))

set_option maxHeartbeats 800000 in
/-- Core of Piguet-Stein (2008) Theorem 2 when `S` is nonempty and independent, and
`2 * (|V₂| + |W₁|) < k`. -/
lemma lks_diam5_core {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n))
    (hL_eq : L = Finset.univ.filter fun v : Fin n => k ≤ G.degree v)
    (hLS : (Finset.univ \ L).card ≤ L.card)
    (hS_ne : (Finset.univ \ L).Nonempty)
    (hS_indep : ∀ u v : Fin n, u ∉ L → v ∉ L → ¬ G.Adj u v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (D : TreeDiam5Decomp T)
    (hRQ : 2 * (D.V₂.card + D.W₁.card) < k) :
    Nonempty (T.Copy G) := by
  classical
  by_contra hno
  let S : Finset (Fin n) := Finset.univ \ L
  have hL_deg : ∀ v ∈ L, k ≤ G.degree v := fun v hv => by
    rw [hL_eq] at hv; exact (Finset.mem_filter.mp hv).2
  have hS_deg_lt : ∀ v ∈ S, G.degree v < k := fun v hv => by
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hv).2
    rw [hL_eq] at hvL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvL
    exact hvL
  have hS_degL_eq : ∀ v ∈ S, degIn G L v = G.degree v := by
    intro v hv
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hv).2
    have hdisj : Disjoint L S := Finset.disjoint_sdiff
    have hunion : L ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L)
    have h := degIn_union_of_disjoint G hdisj v
    rw [hunion, degIn_univ] at h
    have hz : degIn G S v = 0 := degIn_eq_zero G fun w hw => hS_indep v w hvL (Finset.mem_sdiff.mp hw).2
    omega
  have hP'Q : 2 * (D.V₁'.card + D.V₂.card) < k := by have := D.hV₁'_le; omega
  have hP'Q' : 2 * (D.V₁'.card + D.V₂'.card) < k := by
    have := Finset.card_le_card D.hV₂_sub; omega
  -- Partition of L into A, B and S into C, Dset
  let A : Finset (Fin n) := L.filter fun v => 2 * degIn G L v < k
  let B : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G L v
  let C : Finset (Fin n) := S.filter fun v => k ≤ 2 * degIn G L v
  let Dset : Finset (Fin n) := S.filter fun v => 2 * degIn G L v < k
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hAB_union : A ∪ B = L := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hlt : 2 * degIn G L v < k
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hAB_card : A.card + B.card = L.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hCD_disj : Disjoint C Dset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hCD_union : C ∪ Dset = S := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, C, Dset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hle : k ≤ 2 * degIn G L v
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
  have hCD_card : C.card + Dset.card = S.card := by
    rw [← Finset.card_union_of_disjoint hCD_disj, hCD_union]
  have hLC_disj : Disjoint L C :=
    Disjoint.mono_right (Finset.filter_subset _ S) Finset.disjoint_sdiff
  have hCL_D_disj : Disjoint (C ∪ L) Dset := by
    rw [Finset.disjoint_union_left]
    exact ⟨hCD_disj, Disjoint.mono_right (Finset.filter_subset _ S) Finset.disjoint_sdiff⟩
  have hCL_D_union : (C ∪ L) ∪ Dset = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hvL : v ∈ L
    · exact Or.inl (Or.inr hvL)
    · have hvS : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvL⟩
      rw [← hCD_union] at hvS
      rcases Finset.mem_union.mp hvS with hC | hD
      · exact Or.inl (Or.inl hC)
      · exact Or.inr hD
  have hB_sub : B ⊆ L := Finset.filter_subset _ L
  have hA_sub : A ⊆ L := Finset.filter_subset _ L
  have hC_sub : C ⊆ S := Finset.filter_subset _ S
  have hD_sub : Dset ⊆ S := Finset.filter_subset _ S

  -- Step 1 (eq:B): B is independent
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv huv
    apply hno
    let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 huv
    have hφ₀_r1 : φ₀.toFun D.r₁ = u := by simp [φ₀, partEmbEdge]
    have hφ₀_r2 : φ₀.toFun D.r₂ = v := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
    have hdisj1 : Disjoint D.V₁' {D.r₁, D.r₂} := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
      rcases Finset.mem_insert.mp hxr with rfl | hxr2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
    have hindep1 : ∀ x ∈ D.V₁', ∀ y ∈ D.V₁', ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₁ x (D.hV₁_sub hx)).1
      have hdy := (D.hdist_V₁ y (D.hV₁_sub hy)).1
      have hne := hT.dist_ne_of_adj D.r₁ hxy
      rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne; omega
    have hcap1 : ∀ w ∈ D.V₁',
        D.V₁'.card ≤ ((G.neighborFinset (φ₀.toFun D.r₁) ∩ L) \
          (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
      intro w _
      rw [hφ₀_r1]
      have himg : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u, v} := by
        ext z; simp [hφ₀_r1, hφ₀_r2]
      have hsub : {u, v} ∩ (G.neighborFinset u ∩ L) ⊆ {v} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzuv, hzN⟩
        rcases Finset.mem_insert.mp hzuv with hzu | hzv
        · rw [hzu] at hzN
          exact False.elim (G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hzN).1))
        · exact hzv
      have hinter_le : (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun ∩
          (G.neighborFinset u ∩ L)).card ≤ 1 := by
        rw [himg]; exact (Finset.card_le_card hsub).trans (by simp)
      have hdu := (Finset.mem_filter.mp hu).2
      rw [Finset.card_sdiff]
      change D.V₁'.card ≤ degIn G L u - _
      omega
    obtain ⟨φ₁, hφ₁_0, hφ₁_L⟩ := φ₀.extendIndep D.V₁' (fun _ => D.r₁) L hdisj1 hindep1
      (fun _ _ => Finset.mem_insert_self D.r₁ {D.r₂})
      (fun w hw x hx hwx => by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · rfl
        · rw [Finset.mem_singleton.mp hx2] at hwx
          have := D.hdist_V₁ w (D.hV₁_sub hw); have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega)
      hcap1
    let U₁ := ({D.r₁, D.r₂} : Finset (Fin (k + 1))) ∪ D.V₁'
    have hφ₁_r1 : φ₁.toFun D.r₁ = u := by rw [hφ₁_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
    have hφ₁_r2 : φ₁.toFun D.r₂ = v := by
      rw [hφ₁_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
    have hdisj2 : Disjoint D.V₂ U₁ := by
      rw [Finset.disjoint_left]; intro x hx hxU
      have hdx := D.hdist_V₂ x hx
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with (rfl | rfl) | hxV1
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
    have hindep2 : ∀ x ∈ D.V₂, ∀ y ∈ D.V₂, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₂ x hx).2; have hdy := (D.hdist_V₂ y hy).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    have hcap2 : ∀ w ∈ D.V₂,
        D.V₂.card ≤ ((G.neighborFinset (φ₁.toFun D.r₂) ∩ L) \ (U₁.image φ₁.toFun)).card := by
      intro w _
      rw [hφ₁_r2]
      have hv_img : v ∈ U₁.image φ₁.toFun := by
        rw [← hφ₁_r2]
        exact Finset.mem_image_of_mem φ₁.toFun
          (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsub : U₁.image φ₁.toFun ∩ (G.neighborFinset v ∩ L) ⊆ (U₁.image φ₁.toFun).erase v := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
        exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzNL).1)).symm, hzU⟩
      have hU1_card : U₁.card = 2 + D.V₁'.card := by
        dsimp only [U₁]
        rw [Finset.card_union_of_disjoint hdisj1.symm, Finset.card_pair (T.ne_of_adj D.hr12)]
      have hinter_le : (U₁.image φ₁.toFun ∩ (G.neighborFinset v ∩ L)).card ≤ 1 + D.V₁'.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv_img, Finset.card_image_of_injOn φ₁.injOn, hU1_card] at h1
        omega
      have hdv := (Finset.mem_filter.mp hv).2
      rw [Finset.card_sdiff]
      change D.V₂.card ≤ degIn G L v - _
      omega
    obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep D.V₂ (fun _ => D.r₂) L hdisj2 hindep2
      (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (fun w hw x hx hwx => by
        have hdw := D.hdist_V₂ w hw
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl) | hxV1
        · have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega
        · rfl
        · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hxV1) w hw hwx.symm))
      hcap2
    let leafPar : Fin (k + 1) → Fin (k + 1) := fun x =>
      if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
      else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
      else D.r₁
    have hU₂_L : ∀ x ∈ U₁ ∪ D.V₂, φ₂.toFun x ∈ L := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxU1 | hxV2
      · rw [hφ₂_U1 x hxU1]
        simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU1
        rcases hxU1 with (rfl | rfl) | hxV1'
        · rw [hφ₁_r1]; exact hB_sub hu
        · rw [hφ₁_r2]; exact hB_sub hv
        · exact hφ₁_L x hxV1'
      · exact hφ₂_L x hxV2
    refine φ₂.extendLeaves leafPar ?_ ?_ ?_
    · intro x hx
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact False.elim (hx (Finset.mem_union_right _ hxV2))
      · simp only [leafPar, dif_pos hxW1]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1)
    · intro x hx y hxy
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · have hxnotV1' : x ∉ D.V₁' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
      · exact False.elim (hx (Finset.mem_union_right _ hxV2))
      · simp only [leafPar, dif_pos hxW1]
        exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
    · intro x hx
      apply hL_deg; apply hU₂_L
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact False.elim (hx (Finset.mem_union_right _ hxV2))
      · simp only [leafPar, dif_pos hxW1]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1)

  -- Step 2 (eq:deg_B>k/4 and eq:N): N = N(B) ∩ L ⊆ A, deg_B(v) < k/4 for v ∈ N, and |N| ≥ 2|B|
  let N : Finset (Fin n) := L.filter fun v => ∃ b ∈ B, G.Adj v b
  have hN_sub_A : N ⊆ A := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL, b, hbB, hvb⟩
    have hvnotB : v ∉ B := fun hvB => hB_indep v hvB b hbB hvb
    rw [← hAB_union] at hvL
    exact (Finset.mem_union.mp hvL).resolve_right hvnotB
  have hN_degB : ∀ v ∈ N, 4 * degIn G B v < k := by
    intro v hv
    by_contra hge
    push Not at hge
    have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
    have hB_degL : ∀ b ∈ B, k ≤ 2 * degIn G L b := fun b hb => (Finset.mem_filter.mp hb).2
    by_cases h1 : 4 * D.V₁'.card < k
    · exact hno (ps_step2_embed hT D hL_deg hB_sub hB_degL hB_indep hvL hge h1 (by omega))
    · have h2 : 4 * D.V₂'.card < k := by omega
      have h1' : 2 * D.swap.V₂'.card < k := by change 2 * D.V₁'.card < k; omega
      exact hno (ps_step2_embed hT D.swap hL_deg hB_sub hB_degL hB_indep hvL hge h2 h1')
  have hN_card : 2 * B.card ≤ N.card := by
    have hlo : k * B.card ≤ 2 * ∑ b ∈ B, degIn G N b := by
      calc
        k * B.card = ∑ _b ∈ B, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ B, 2 * degIn G N b := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hdb : k ≤ 2 * degIn G L b := (Finset.mem_filter.mp hb).2
          have hsub : G.neighborFinset b ∩ L ⊆ G.neighborFinset b ∩ N := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwN, hwL⟩
            exact Finset.mem_inter.mpr ⟨hwN, Finset.mem_filter.mpr
              ⟨hwL, b, hb, ((G.mem_neighborFinset b w).mp hwN).symm⟩⟩
          have hle : degIn G L b ≤ degIn G N b := Finset.card_le_card hsub
          omega
        _ = 2 * ∑ b ∈ B, degIn G N b := (Finset.mul_sum _ _ _).symm
    have hhi : 4 * ∑ v ∈ N, degIn G B v ≤ k * N.card := by
      calc
        4 * ∑ v ∈ N, degIn G B v = ∑ v ∈ N, 4 * degIn G B v := Finset.mul_sum _ _ _
        _ ≤ ∑ _v ∈ N, k := Finset.sum_le_sum fun v hv => (hN_degB v hv).le
        _ = k * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [sum_degIn_comm G B N] at hlo
    have h2 : 2 * (k * B.card) = 2 * k * B.card := by ring
    have hmul : 2 * k * B.card ≤ k * N.card := by omega
    have hmul' : k * (2 * B.card) ≤ k * N.card := by
      calc
        k * (2 * B.card) = 2 * k * B.card := by ring
        _ ≤ k * N.card := hmul
    exact Nat.le_of_mul_le_mul_left hmul' (by omega)

  -- Step 3 (eq:X-C_edge, eq:X=B, eq:BC): e(X, C) = 0, X = B, e(B, C) = 0
  let X : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G (C ∪ L) v
  have hXC_empty : ∀ u ∈ X, ∀ v ∈ C, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huL : u ∈ L := (Finset.mem_filter.mp hu).1
    have hu_deg : k ≤ 2 * degIn G (C ∪ L) u := (Finset.mem_filter.mp hu).2
    have hv_deg : k ≤ 2 * degIn G L v := (Finset.mem_filter.mp hv).2
    have hC_deg : ∀ c ∈ C, k ≤ 2 * degIn G L c := fun c hc => (Finset.mem_filter.mp hc).2
    have hv_not_C : ∀ c ∈ C, ¬ G.Adj c v := fun c hc =>
      hS_indep c v (Finset.mem_sdiff.mp (hC_sub hc)).2 (Finset.mem_sdiff.mp (hC_sub hv)).2
    have hcap : D.V₁'.card + 1 ≤ degIn G (C ∪ L) u := by omega
    exact hno (ps_step35_embed hT D hLC_disj hL_deg hC_deg huL huv hv_deg hv_not_C hcap (by omega))
  have hBC_empty : ∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c := by
    intro b hb c hc
    have hbX : b ∈ X := by
      refine Finset.mem_filter.mpr ⟨hB_sub hb, ?_⟩
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := degIn_mono G (Finset.subset_union_right (s₁ := C) (s₂ := L)) b
      omega
    exact hXC_empty b hbX c hc
  have hA_degCL : ∀ a ∈ A, 2 * degIn G (C ∪ L) a < k := by
    intro a ha
    by_contra hge
    push Not at hge
    have haX : a ∈ X := Finset.mem_filter.mpr ⟨hA_sub ha, hge⟩
    have hdegC : degIn G C a = 0 := degIn_eq_zero G fun c hc => hXC_empty a haX c hc
    have hsplit := degIn_union_of_disjoint G hLC_disj.symm a
    have haL_lt : 2 * degIn G L a < k := (Finset.mem_filter.mp ha).2
    omega
  have hA_degD : ∀ a ∈ A, k < 2 * degIn G Dset a := by
    intro a ha
    have hsplit := degIn_union_of_disjoint G hCL_D_disj a
    rw [hCL_D_union, degIn_univ] at hsplit
    have hda : k ≤ G.degree a := hL_deg a (hA_sub ha)
    have hcl := hA_degCL a ha
    omega

  -- Step 4 (eq:D and eq:config-1): Dset ≠ ∅ and ∃ w ∈ N, 4 * deg_{C ∪ L}(w) ≥ k
  have hD_ne : Dset.Nonempty := by
    by_contra hDem
    rw [Finset.not_nonempty_iff_eq_empty] at hDem
    have hA_em : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have h := hA_degD a ha
      rw [hDem] at h
      have hz : degIn G ∅ a = 0 := degIn_eq_zero G fun _ hw => False.elim (Finset.notMem_empty _ hw)
      omega
    have hC_ne : C.Nonempty := by
      obtain ⟨s, hs⟩ := hS_ne
      change s ∈ S at hs
      rw [← hCD_union, hDem, Finset.union_empty] at hs
      exact ⟨s, hs⟩
    obtain ⟨c, hc⟩ := hC_ne
    have hdc : k ≤ 2 * degIn G L c := (Finset.mem_filter.mp hc).2
    have hLB : L = B := by rw [← hAB_union, hA_em, Finset.empty_union]
    have hz : degIn G L c = 0 := by
      rw [hLB]
      exact degIn_eq_zero G fun b hb => fun hcb => hBC_empty b hb c hc hcb.symm
    omega
  have hw_ex : ∃ w ∈ N, k ≤ 4 * degIn G (C ∪ L) w := by
    by_contra hnone
    push Not at hnone
    have hAN_lo : 2 * k * A.card + k * N.card ≤ 4 * ∑ a ∈ A, degIn G Dset a := by
      have hsplit_sum : ∑ a ∈ A, 4 * degIn G Dset a =
          ∑ a ∈ A \ N, 4 * degIn G Dset a + ∑ a ∈ N, 4 * degIn G Dset a := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hN_sub_A]
      have h1 : 2 * k * (A \ N).card ≤ ∑ a ∈ A \ N, 4 * degIn G Dset a := by
        calc
          2 * k * (A \ N).card = ∑ _a ∈ A \ N, 2 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ A \ N, 4 * degIn G Dset a := Finset.sum_le_sum fun a ha => by
            have := hA_degD a (Finset.mem_sdiff.mp ha).1; omega
      have h2 : 3 * k * N.card ≤ ∑ a ∈ N, 4 * degIn G Dset a := by
        calc
          3 * k * N.card = ∑ _a ∈ N, 3 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ N, 4 * degIn G Dset a := Finset.sum_le_sum fun w hw => by
            have hlt := hnone w hw
            have hsp := degIn_union_of_disjoint G hCL_D_disj w
            rw [hCL_D_union, degIn_univ] at hsp
            have hdw := hL_deg w (hA_sub (hN_sub_A hw))
            omega
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hN_sub_A
      have hmul_AN : 2 * k * (A \ N).card + 2 * k * N.card = 2 * k * A.card := by
        rw [← mul_add, hcard_sdiff]
      have h3k : 3 * k * N.card = 2 * k * N.card + k * N.card := by ring
      rw [Finset.mul_sum, hsplit_sum]
      omega
    have hD_hi : 4 * ∑ d ∈ Dset, degIn G A d < 2 * k * Dset.card := by
      calc
        4 * ∑ d ∈ Dset, degIn G A d = ∑ d ∈ Dset, 4 * degIn G A d := Finset.mul_sum _ _ _
        _ < ∑ _d ∈ Dset, 2 * k := Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => by
          have hlt := (Finset.mem_filter.mp hd).2
          have hmono := degIn_mono G hA_sub d
          omega
        _ = 2 * k * Dset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [sum_degIn_comm G A Dset] at hAN_lo
    have hlt_all : 2 * k * A.card + k * N.card < 2 * k * Dset.card := lt_of_le_of_lt hAN_lo hD_hi
    have hmul_AB : 2 * k * A.card + 2 * k * B.card = 2 * k * L.card := by
      rw [← mul_add, hAB_card]
    have hmul_BN : 2 * k * B.card ≤ k * N.card := by
      calc
        2 * k * B.card = k * (2 * B.card) := by ring
        _ ≤ k * N.card := Nat.mul_le_mul_left k hN_card
    have hmul_DS : 2 * k * Dset.card ≤ 2 * k * S.card :=
      Nat.mul_le_mul_left (2 * k) (Finset.card_le_card hD_sub)
    have hlt_L : (2 * k) * L.card < (2 * k) * S.card := by omega
    have hLS' : S.card ≤ L.card := hLS
    have : L.card < S.card := Nat.lt_of_mul_lt_mul_left hlt_L
    omega
  obtain ⟨w, hwN, hw_degCL⟩ := hw_ex
  obtain ⟨u, huB, hwu⟩ := (Finset.mem_filter.mp hwN).2
  have hwL : w ∈ L := (Finset.mem_filter.mp hwN).1
  have hu_degL : k ≤ 2 * degIn G L u := (Finset.mem_filter.mp huB).2

  -- Step 5 (eq:B-C and eq:V2): 4 * |V₁'| ≥ k and 4 * |V₂| < k
  have hV1'_ge : k ≤ 4 * D.V₁'.card := by
    by_contra hlt
    push Not at hlt
    have hcap : D.V₁'.card + 1 ≤ degIn G (C ∪ L) w := by omega
    have hC_deg : ∀ c ∈ C, k ≤ 2 * degIn G L c := fun c hc => (Finset.mem_filter.mp hc).2
    have hu_not_C : ∀ c ∈ C, ¬ G.Adj c u := fun c hc hcu => hBC_empty u huB c hc hcu.symm
    exact hno (ps_step35_embed hT D hLC_disj hL_deg hC_deg hwL hwu hu_degL hu_not_C hcap (by omega))
  have hV2_lt : 4 * D.V₂.card < k := by
    have := D.hV₁'_le
    omega

  -- Step 6 (eq:P'US): 2 * (|V₁'| + |W₂|) ≥ k
  have hV1'W2_ge : k ≤ 2 * (D.V₁'.card + D.W₂.card) := by
    by_contra hlt
    push Not at hlt
    apply hno
    let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 hwu.symm
    have hφ₀_r1 : φ₀.toFun D.r₁ = u := by simp [φ₀, partEmbEdge]
    have hφ₀_r2 : φ₀.toFun D.r₂ = w := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
    let M_L : Finset (Fin n) := (G.neighborFinset w ∩ L).erase u
    let M_C : Finset (Fin n) := G.neighborFinset w ∩ C
    have hML_MC_disj : Disjoint M_L M_C := by
      refine Disjoint.mono (Finset.erase_subset u _) Finset.Subset.rfl ?_
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hLC_disj
    have hML_MC_card : D.V₂.card ≤ M_L.card + M_C.card := by
      have h1 : (G.neighborFinset w ∩ L).card - 1 ≤ M_L.card := Finset.pred_card_le_card_erase
      have hsp := degIn_union_of_disjoint G hLC_disj.symm w
      change degIn G (C ∪ L) w = M_C.card + (G.neighborFinset w ∩ L).card at hsp
      omega
    have hV2_disj0 : Disjoint D.V₂ {D.r₁, D.r₂} := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hdx := D.hdist_V₂ x hx
      rcases Finset.mem_insert.mp hxr with rfl | hxr2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
    have hV2_indep : ∀ x ∈ D.V₂, ∀ y ∈ D.V₂, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₂ x hx).2; have hdy := (D.hdist_V₂ y hy).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    have hV2_uniq0 : ∀ x ∈ D.V₂, ∀ y ∈ ({D.r₁, D.r₂} : Finset (Fin (k + 1))), T.Adj x y → y = D.r₂ := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hy with rfl | hy2
      · have hdx := D.hdist_V₂ x hx; have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
      · exact Finset.mem_singleton.mp hy2
    -- Smart embedding of V₂ into M_L ∪ M_C maximizing V₂' in M_L
    have hex_φ1 : ∃ φ₁ : PartEmb T G ({D.r₁, D.r₂} ∪ D.V₂),
        φ₁.toFun D.r₁ = u ∧ φ₁.toFun D.r₂ = w ∧
        (∀ y ∈ D.V₂, φ₁.toFun y ∈ M_L ∪ M_C) ∧
        ((∀ y ∈ D.V₂', φ₁.toFun y ∈ L) ∨
          (∀ y ∈ D.V₂, φ₁.toFun y ∈ L → y ∈ D.V₂')) := by
      have himg0 : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u, w} := by
        ext z; simp [hφ₀_r1, hφ₀_r2]
      have hML_sub_N : M_L ⊆ G.neighborFinset w :=
        (Finset.erase_subset u _).trans Finset.inter_subset_left
      have hMC_sub_N : M_C ⊆ G.neighborFinset w := Finset.inter_subset_left
      have hML_disj_img : Disjoint M_L ({u, w} : Finset (Fin n)) := by
        rw [Finset.disjoint_right]; intro z hz
        rcases Finset.mem_insert.mp hz with hzu | hzw
        · rw [hzu]; exact Finset.notMem_erase u _
        · rw [Finset.mem_singleton.mp hzw]
          exact fun h => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (hML_sub_N h))
      have hMC_disj_img : Disjoint M_C ({u, w} : Finset (Fin n)) := by
        rw [Finset.disjoint_right]; intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzw
        · exact fun h => Finset.disjoint_left.mp hLC_disj (hB_sub huB) (Finset.mem_inter.mp h).2
        · rw [Finset.mem_singleton.mp hzw]
          exact fun h => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (hMC_sub_N h))
      by_cases hcase : D.V₂'.card ≤ M_L.card
      · -- Subcase A: embed all of V₂' into M_L, then V₂ \ V₂' into M_L ∪ M_C
        have hcapA1 : ∀ y ∈ D.V₂',
            D.V₂'.card ≤ ((G.neighborFinset (φ₀.toFun D.r₂) ∩ M_L) \
              (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
          intro y _
          rw [hφ₀_r2, himg0, Finset.inter_eq_right.mpr hML_sub_N,
            Finset.sdiff_eq_self_of_disjoint hML_disj_img]
          exact hcase
        obtain ⟨φa, hφa_0, hφa_ML⟩ := φ₀.extendIndep D.V₂' (fun _ => D.r₂) M_L
          (Disjoint.mono_left D.hV₂_sub hV2_disj0)
          (fun x hx y hy => hV2_indep x (D.hV₂_sub hx) y (D.hV₂_sub hy))
          (fun _ _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (fun x hx => hV2_uniq0 x (D.hV₂_sub hx)) hcapA1
        let R := D.V₂ \ D.V₂'
        have hR_disj : Disjoint R ({D.r₁, D.r₂} ∪ D.V₂') := by
          rw [Finset.disjoint_union_right]
          exact ⟨Disjoint.mono_left Finset.sdiff_subset hV2_disj0, Finset.sdiff_disjoint⟩
        have hφa_r2 : φa.toFun D.r₂ = w := by
          rw [hφa_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
        have hcapA2 : ∀ y ∈ R,
            R.card ≤ ((G.neighborFinset (φa.toFun D.r₂) ∩ (M_L ∪ M_C)) \
              (({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun)).card := by
          intro y _
          rw [hφa_r2, Finset.inter_eq_right.mpr (Finset.union_subset hML_sub_N hMC_sub_N)]
          have hinter_sub :
              (({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun) ∩ (M_L ∪ M_C) ⊆ D.V₂'.image φa.toFun := by
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hzimg, hzM⟩
            rcases Finset.mem_image.mp hzimg with ⟨x, hx, rfl⟩
            rcases Finset.mem_union.mp hx with hx0 | hxV2'
            · rw [hφa_0 x hx0] at hzM
              have hxuw : φ₀.toFun x ∈ ({u, w} : Finset (Fin n)) := by
                rw [← himg0]; exact Finset.mem_image_of_mem φ₀.toFun hx0
              rcases Finset.mem_union.mp hzM with hML | hMC
              · exact False.elim (Finset.disjoint_left.mp hML_disj_img hML hxuw)
              · exact False.elim (Finset.disjoint_left.mp hMC_disj_img hMC hxuw)
            · exact Finset.mem_image_of_mem φa.toFun hxV2'
          have hcard_R := Finset.card_sdiff_add_card_eq_card D.hV₂_sub
          have hinter_le : ((({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun) ∩ (M_L ∪ M_C)).card ≤ D.V₂'.card :=
            (Finset.card_le_card hinter_sub).trans Finset.card_image_le
          have hs := Finset.card_sdiff (s := ({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun) (t := M_L ∪ M_C)
          rw [Finset.card_union_of_disjoint hML_MC_disj] at hs
          dsimp only [R]
          omega
        obtain ⟨φb, hφb_a, hφb_M⟩ := φa.extendIndep R (fun _ => D.r₂) (M_L ∪ M_C) hR_disj
          (fun x hx y hy => hV2_indep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
          (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (fun x hx y hy hxy => by
            rcases Finset.mem_union.mp hy with hy0 | hyV2'
            · exact hV2_uniq0 x (Finset.mem_sdiff.mp hx).1 y hy0 hxy
            · exact False.elim (hV2_indep x (Finset.mem_sdiff.mp hx).1 y (D.hV₂_sub hyV2') hxy))
          hcapA2
        have hunion_eq : ({D.r₁, D.r₂} ∪ D.V₂') ∪ R = {D.r₁, D.r₂} ∪ D.V₂ := by
          dsimp only [R]; rw [Finset.union_assoc, Finset.union_sdiff_of_subset D.hV₂_sub]
        refine ⟨φb.cast hunion_eq, ?_, ?_, ?_, Or.inl ?_⟩
        · change φb.toFun D.r₁ = u
          rw [hφb_a D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
            hφa_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
        · change φb.toFun D.r₂ = w
          rw [hφb_a D.r₂ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hφa_r2]
        · intro y hy
          change φb.toFun y ∈ M_L ∪ M_C
          by_cases hy' : y ∈ D.V₂'
          · rw [hφb_a y (Finset.mem_union_right _ hy')]
            exact Finset.mem_union_left _ (hφa_ML y hy')
          · exact hφb_M y (Finset.mem_sdiff.mpr ⟨hy, hy'⟩)
        · intro y hy'
          change φb.toFun y ∈ L
          rw [hφb_a y (Finset.mem_union_right _ hy')]
          exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase (hφa_ML y hy'))).2
      · -- Subcase B: M_L.card < D.V₂'.card; embed a subset S_L ⊆ V₂' of size M_L.card into M_L, rest into M_C
        obtain ⟨S_L, hSL_sub, hSL_card⟩ := Finset.exists_subset_card_eq (by omega : M_L.card ≤ D.V₂'.card)
        have hSL_V2 : S_L ⊆ D.V₂ := hSL_sub.trans D.hV₂_sub
        have hcapB1 : ∀ y ∈ S_L,
            S_L.card ≤ ((G.neighborFinset (φ₀.toFun D.r₂) ∩ M_L) \
              (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
          intro y _
          rw [hφ₀_r2, himg0, Finset.inter_eq_right.mpr hML_sub_N,
            Finset.sdiff_eq_self_of_disjoint hML_disj_img, hSL_card]
        obtain ⟨φa, hφa_0, hφa_ML⟩ := φ₀.extendIndep S_L (fun _ => D.r₂) M_L
          (Disjoint.mono_left hSL_V2 hV2_disj0)
          (fun x hx y hy => hV2_indep x (hSL_V2 hx) y (hSL_V2 hy))
          (fun _ _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (fun x hx => hV2_uniq0 x (hSL_V2 hx)) hcapB1
        let R := D.V₂ \ S_L
        have hR_disj : Disjoint R ({D.r₁, D.r₂} ∪ S_L) := by
          rw [Finset.disjoint_union_right]
          exact ⟨Disjoint.mono_left Finset.sdiff_subset hV2_disj0, Finset.sdiff_disjoint⟩
        have hφa_r2 : φa.toFun D.r₂ = w := by
          rw [hφa_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
        have hcapB2 : ∀ y ∈ R,
            R.card ≤ ((G.neighborFinset (φa.toFun D.r₂) ∩ M_C) \
              (({D.r₁, D.r₂} ∪ S_L).image φa.toFun)).card := by
          intro y _
          rw [hφa_r2, Finset.inter_eq_right.mpr hMC_sub_N]
          have hdisj_MC : Disjoint M_C (({D.r₁, D.r₂} ∪ S_L).image φa.toFun) := by
            rw [Finset.disjoint_right]; intro z hzimg hzMC
            rcases Finset.mem_image.mp hzimg with ⟨x, hx, rfl⟩
            rcases Finset.mem_union.mp hx with hx0 | hxSL
            · rw [hφa_0 x hx0] at hzMC
              have hxuw : φ₀.toFun x ∈ ({u, w} : Finset (Fin n)) := by
                rw [← himg0]; exact Finset.mem_image_of_mem φ₀.toFun hx0
              exact Finset.disjoint_left.mp hMC_disj_img hzMC hxuw
            · exact Finset.disjoint_left.mp hML_MC_disj (hφa_ML x hxSL) hzMC
          rw [Finset.sdiff_eq_self_of_disjoint hdisj_MC]
          have hcard_R := Finset.card_sdiff_add_card_eq_card hSL_V2
          dsimp only [R]
          omega
        obtain ⟨φb, hφb_a, hφb_MC⟩ := φa.extendIndep R (fun _ => D.r₂) M_C hR_disj
          (fun x hx y hy => hV2_indep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
          (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (fun x hx y hy hxy => by
            rcases Finset.mem_union.mp hy with hy0 | hySL
            · exact hV2_uniq0 x (Finset.mem_sdiff.mp hx).1 y hy0 hxy
            · exact False.elim (hV2_indep x (Finset.mem_sdiff.mp hx).1 y (hSL_V2 hySL) hxy))
          hcapB2
        have hunion_eq : ({D.r₁, D.r₂} ∪ S_L) ∪ R = {D.r₁, D.r₂} ∪ D.V₂ := by
          dsimp only [R]; rw [Finset.union_assoc, Finset.union_sdiff_of_subset hSL_V2]
        refine ⟨φb.cast hunion_eq, ?_, ?_, ?_, Or.inr ?_⟩
        · change φb.toFun D.r₁ = u
          rw [hφb_a D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
            hφa_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
        · change φb.toFun D.r₂ = w
          rw [hφb_a D.r₂ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hφa_r2]
        · intro y hy
          change φb.toFun y ∈ M_L ∪ M_C
          by_cases hySL : y ∈ S_L
          · rw [hφb_a y (Finset.mem_union_right _ hySL)]
            exact Finset.mem_union_left _ (hφa_ML y hySL)
          · exact Finset.mem_union_right _ (hφb_MC y (Finset.mem_sdiff.mpr ⟨hy, hySL⟩))
        · intro y hy hyL
          change φb.toFun y ∈ L at hyL
          by_cases hySL : y ∈ S_L
          · exact hSL_sub hySL
          · have hMC := hφb_MC y (Finset.mem_sdiff.mpr ⟨hy, hySL⟩)
            exact False.elim (Finset.disjoint_left.mp hLC_disj hyL (Finset.mem_inter.mp hMC).2)
    obtain ⟨φ₁, hφ₁_r1, hφ₁_r2, hφ₁_M, hsmart⟩ := hex_φ1
    let U₁ := ({D.r₁, D.r₂} : Finset (Fin (k + 1))) ∪ D.V₂
    let V₂C : Finset (Fin (k + 1)) := D.V₂.filter fun y => φ₁.toFun y ∈ C
    let V₂L : Finset (Fin (k + 1)) := D.V₂.filter fun y => φ₁.toFun y ∈ L
    let W₂C : Finset (Fin (k + 1)) := D.W₂.filter fun z => ∃ y ∈ V₂C, T.Adj y z
    have hV2_disj_LC : Disjoint V₂L V₂C := by
      rw [Finset.disjoint_left]; intro y hyL hyC
      exact Finset.disjoint_left.mp hLC_disj (Finset.mem_filter.mp hyL).2 (Finset.mem_filter.mp hyC).2
    -- Key bound from smart choice: either W₂C = ∅ or |V₂L| + |W₂C| ≤ |W₂|
    have hbound_W2C : W₂C = ∅ ∨ V₂L.card + W₂C.card ≤ D.W₂.card := by
      rcases hsmart with hAllL | hLsub
      · left
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨y, hyC, hyz⟩
        have hyV2' : y ∈ D.V₂' := D.hW₂_nb z (Finset.mem_filter.mp hz).1 y hyz.symm
        exact Finset.disjoint_left.mp hLC_disj (hAllL y hyV2') (Finset.mem_filter.mp hyC).2
      · right
        have hV2L_sub : V₂L ⊆ D.V₂' := fun y hy =>
          hLsub y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        exact card_subset_add_children_le (T := T) (V' := D.V₂') (W := D.W₂) (S_L := V₂L) (S_C := V₂C)
          hV2L_sub hV2_disj_LC D.hV₂'_ex D.hW₂_uniq
    -- Embed W₂C into L
    have hW2C_disj : Disjoint W₂C U₁ := by
      rw [Finset.disjoint_left]; intro z hz hzU
      have hdz := D.hdist_W₂ z (Finset.mem_filter.mp hz).1
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzU
      rcases hzU with (rfl | rfl) | hzV2
      · rw [SimpleGraph.dist_self] at hdz; omega
      · rw [SimpleGraph.dist_self] at hdz; omega
      · have := D.hdist_V₂ z hzV2; omega
    have hW2C_indep : ∀ x ∈ W₂C, ∀ y ∈ W₂C, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_W₂ x (Finset.mem_filter.mp hx).1).2
      have hdy := (D.hdist_W₂ y (Finset.mem_filter.mp hy).1).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    let pW2 : Fin (k + 1) → Fin (k + 1) := fun z =>
      if hz : z ∈ D.W₂ then (D.hW₂_ex z hz).choose else D.r₂
    have hcapW2 : ∀ z ∈ W₂C,
        W₂C.card ≤ ((G.neighborFinset (φ₁.toFun (pW2 z)) ∩ L) \ (U₁.image φ₁.toFun)).card := by
      intro z hz
      have hzW2 : z ∈ D.W₂ := (Finset.mem_filter.mp hz).1
      rcases (Finset.mem_filter.mp hz).2 with ⟨y₀, hy₀C, hy₀z⟩
      have hpW2_eq : pW2 z = y₀ := by
        dsimp only [pW2]
        rw [dif_pos hzW2]
        exact D.hW₂_uniq z hzW2 _ y₀ (D.hW₂_ex z hzW2).choose_spec.2.symm hy₀z.symm
      have hGeq : G.neighborFinset (φ₁.toFun (pW2 z)) = G.neighborFinset (φ₁.toFun y₀) := by
        ext x; simp only [SimpleGraph.mem_neighborFinset]; rw [hpW2_eq]
      rw [hGeq]
      have hy₀_inC : φ₁.toFun y₀ ∈ C := (Finset.mem_filter.mp hy₀C).2
      have hnotu : u ∉ G.neighborFinset (φ₁.toFun y₀) ∩ L := fun hm =>
        hBC_empty u huB (φ₁.toFun y₀) hy₀_inC ((G.mem_neighborFinset _ u).mp (Finset.mem_inter.mp hm).1).symm
      have hinter_sub :
          (U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun y₀) ∩ L) ⊆
            insert w (V₂L.image φ₁.toFun) := by
        intro q hq
        rcases Finset.mem_inter.mp hq with ⟨hqimg, hqNL⟩
        have hqL : q ∈ L := (Finset.mem_inter.mp hqNL).2
        rcases Finset.mem_image.mp hqimg with ⟨x, hxU, rfl⟩
        simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
        rcases hxU with (rfl | rfl) | hxV2
        · rw [hφ₁_r1] at hqNL; exact False.elim (hnotu hqNL)
        · rw [hφ₁_r2]; exact Finset.mem_insert_self w _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem φ₁.toFun (Finset.mem_filter.mpr ⟨hxV2, hqL⟩))
      have hinter_le :
          ((U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun y₀) ∩ L)).card ≤ 1 + V₂L.card := by
        have h1 := Finset.card_le_card hinter_sub
        have h2 := Finset.card_insert_le w (V₂L.image φ₁.toFun)
        have h3 : (V₂L.image φ₁.toFun).card ≤ V₂L.card := Finset.card_image_le
        omega
      have hdeg_y0 : k ≤ 2 * degIn G L (φ₁.toFun y₀) := (Finset.mem_filter.mp hy₀_inC).2
      have hW2C_le : V₂L.card + W₂C.card ≤ D.W₂.card := by
        rcases hbound_W2C with hem | hle
        · rw [hem] at hz; exact False.elim (Finset.notMem_empty z hz)
        · exact hle
      rw [Finset.card_sdiff]
      change W₂C.card ≤ degIn G L (φ₁.toFun y₀) - _
      omega
    obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep W₂C pW2 L hW2C_disj hW2C_indep
      (fun z hz => by
        have hzW2 := (Finset.mem_filter.mp hz).1
        simp only [pW2, dif_pos hzW2]
        exact Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex z hzW2).choose_spec.1))
      (fun z hz x _ hzx => by
        have hzW2 := (Finset.mem_filter.mp hz).1
        simp only [pW2, dif_pos hzW2]
        exact D.hW₂_uniq z hzW2 x _ hzx (D.hW₂_ex z hzW2).choose_spec.2.symm)
      hcapW2
    let U₂ := U₁ ∪ W₂C
    -- Embed V₁' into N(u) ∩ L
    have hV1'_disj : Disjoint D.V₁' U₂ := by
      rw [Finset.disjoint_left]; intro x hx hxU
      have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
      simp only [U₂, U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with ((rfl | rfl) | hxV2) | hxW2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₂ x hxV2; omega
      · have := D.hdist_W₂ x (Finset.mem_filter.mp hxW2).1; omega
    have hV1'_indep : ∀ x ∈ D.V₁', ∀ y ∈ D.V₁', ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₁ x (D.hV₁_sub hx)).1; have hdy := (D.hdist_V₁ y (D.hV₁_sub hy)).1
      have hne := hT.dist_ne_of_adj D.r₁ hxy
      rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne; omega
    have hφ₂_r1 : φ₂.toFun D.r₁ = u := by
      rw [hφ₂_U1 D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), hφ₁_r1]
    have hcapV1' : ∀ x ∈ D.V₁',
        D.V₁'.card ≤ ((G.neighborFinset (φ₂.toFun D.r₁) ∩ L) \ (U₂.image φ₂.toFun)).card := by
      intro x _
      rw [hφ₂_r1]
      have hinter_sub :
          (U₂.image φ₂.toFun) ∩ (G.neighborFinset u ∩ L) ⊆
            insert w (V₂L.image φ₁.toFun ∪ W₂C.image φ₂.toFun) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzimg, hzNL⟩
        have hzL : z ∈ L := (Finset.mem_inter.mp hzNL).2
        rcases Finset.mem_image.mp hzimg with ⟨y, hyU2, rfl⟩
        rcases Finset.mem_union.mp hyU2 with hyU1 | hyW2C
        · rw [hφ₂_U1 y hyU1] at hzNL ⊢
          simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyU1
          rcases hyU1 with (rfl | rfl) | hyV2
          · rw [hφ₁_r1] at hzNL
            exact False.elim (G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hzNL).1))
          · rw [hφ₁_r2]; exact Finset.mem_insert_self w _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image_of_mem φ₁.toFun (Finset.mem_filter.mpr ⟨hyV2, (Finset.mem_inter.mp hzNL).2⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂.toFun hyW2C))
      have hinter_le :
          ((U₂.image φ₂.toFun) ∩ (G.neighborFinset u ∩ L)).card ≤ 1 + V₂L.card + W₂C.card := by
        have h1 := Finset.card_le_card hinter_sub
        have h2 := Finset.card_insert_le w (V₂L.image φ₁.toFun ∪ W₂C.image φ₂.toFun)
        have h3 := Finset.card_union_le (V₂L.image φ₁.toFun) (W₂C.image φ₂.toFun)
        have h4 : (V₂L.image φ₁.toFun).card ≤ V₂L.card := Finset.card_image_le
        have h5 : (W₂C.image φ₂.toFun).card ≤ W₂C.card := Finset.card_image_le
        omega
      have htot_lt : 2 * (D.V₁'.card + V₂L.card + W₂C.card) < k := by
        rcases hbound_W2C with hem | hle
        · have hV2L_le : V₂L.card ≤ D.V₂.card := Finset.card_le_card (Finset.filter_subset _ _)
          rw [hem, Finset.card_empty]
          omega
        · omega
      rw [Finset.card_sdiff]
      change D.V₁'.card ≤ degIn G L u - _
      omega
    obtain ⟨φ₃, hφ₃_U2, hφ₃_L⟩ := φ₂.extendIndep D.V₁' (fun _ => D.r₁) L hV1'_disj hV1'_indep
      (fun _ _ => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      (fun x hx y hy hxy => by
        have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with ((rfl | rfl) | hyV2) | hyW2
        · rfl
        · have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
        · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hx) y hyV2 hxy)
        · have hdy := D.hdist_W₂ y (Finset.mem_filter.mp hyW2).1
          have h1 := hT.dist_eq_dist_add_one_of_adj D.r₁ hxy
          rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at h1; omega)
      hcapV1'
    let leafPar : Fin (k + 1) → Fin (k + 1) := fun x =>
      if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
      else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
      else D.r₁
    refine φ₃.extendLeaves leafPar ?_ ?_ ?_
    · intro x hx
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2))))
      · simp only [leafPar, dif_pos hxW1]
        exact Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1)))
    · intro x hx y hxy
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
      · have hxnotV1' : x ∉ D.V₁' := fun h => hx (Finset.mem_union_right _ h)
        have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2))))
      · simp only [leafPar, dif_pos hxW1]
        exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
    · intro x hx
      apply hL_deg
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        rw [hφ₃_U2 D.r₁ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))), hφ₂_r1]
        exact hB_sub huB
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2))))
      · simp only [leafPar, dif_pos hxW1]
        exact hφ₃_L _ (D.hW₁_ex x hxW1).choose_spec.1
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        let p := (D.hW₂_ex x hxW2).choose
        have hp_spec := (D.hW₂_ex x hxW2).choose_spec
        have hpV2 : p ∈ D.V₂ := D.hV₂_sub hp_spec.1
        rw [hφ₃_U2 p (Finset.mem_union_left _ (Finset.mem_union_right _ hpV2)),
          hφ₂_U1 p (Finset.mem_union_right _ hpV2)]
        have hpM := hφ₁_M p hpV2
        rcases Finset.mem_union.mp hpM with hpML | hpMC
        · exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase hpML)).2
        · have hpC : φ₁.toFun p ∈ C := (Finset.mem_inter.mp hpMC).2
          exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hxW2, p, Finset.mem_filter.mpr ⟨hpV2, hpC⟩, hp_spec.2⟩))))

  -- Step 7 (eq:QP and eq:no-vertex): 2 * (|V₁| + |V₂|) < k and ∀ v ∈ Ntilde, 4 * deg_L(v) < k
  have hQP : 2 * (D.V₁.card + D.V₂.card) < k := by
    have h1 := D.hcard_sum
    have h2 := D.hV₁'_le
    omega
  let Ntilde : Finset (Fin n) := L.filter fun v => ∃ x ∈ B ∪ C, G.Adj v x
  have hNtilde_sub_A : Ntilde ⊆ A := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL, x, hxBC, hvx⟩
    have hvnotB : v ∉ B := fun hvB => by
      rcases Finset.mem_union.mp hxBC with hxB | hxC
      · exact hB_indep v hvB x hxB hvx
      · exact hBC_empty v hvB x hxC hvx
    rw [← hAB_union] at hvL
    exact (Finset.mem_union.mp hvL).resolve_right hvnotB
  have hNtilde_degL : ∀ v ∈ Ntilde, 4 * degIn G L v < k := by
    intro v hv
    by_contra hge
    push Not at hge
    apply hno
    rcases Finset.mem_filter.mp hv with ⟨hvL, u₀, hu₀BC, hvu₀⟩
    have hu₀_degL : k ≤ 2 * degIn G L u₀ := by
      rcases Finset.mem_union.mp hu₀BC with hu₀B | hu₀C
      · exact (Finset.mem_filter.mp hu₀B).2
      · exact (Finset.mem_filter.mp hu₀C).2
    let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 hvu₀.symm
    have hφ₀_r1 : φ₀.toFun D.r₁ = u₀ := by simp [φ₀, partEmbEdge]
    have hφ₀_r2 : φ₀.toFun D.r₂ = v := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
    have hdisj1 : Disjoint D.V₂ {D.r₁, D.r₂} := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hdx := D.hdist_V₂ x hx
      rcases Finset.mem_insert.mp hxr with rfl | hxr2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
    have hindep1 : ∀ x ∈ D.V₂, ∀ y ∈ D.V₂, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₂ x hx).2; have hdy := (D.hdist_V₂ y hy).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    have hcap1 : ∀ y ∈ D.V₂,
        D.V₂.card ≤ ((G.neighborFinset (φ₀.toFun D.r₂) ∩ L) \
          (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
      intro y _
      rw [hφ₀_r2]
      have himg : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u₀, v} := by
        ext z; simp [hφ₀_r1, hφ₀_r2]
      have hsub : {u₀, v} ∩ (G.neighborFinset v ∩ L) ⊆ {u₀} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzuv, hzN⟩
        rcases Finset.mem_insert.mp hzuv with rfl | hzv
        · exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton.mp hzv] at hzN
          exact False.elim (G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp hzN).1))
      have hinter_le : (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun ∩
          (G.neighborFinset v ∩ L)).card ≤ 1 := by
        rw [himg]; exact (Finset.card_le_card hsub).trans (by simp)
      rw [Finset.card_sdiff]
      change D.V₂.card ≤ degIn G L v - _
      omega
    obtain ⟨φ₁, hφ₁_0, hφ₁_L⟩ := φ₀.extendIndep D.V₂ (fun _ => D.r₂) L hdisj1 hindep1
      (fun _ _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (fun x hx y hy hxy => by
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · have := D.hdist_V₂ x hx; have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
        · exact Finset.mem_singleton.mp hy2)
      hcap1
    let U₁ := ({D.r₁, D.r₂} : Finset (Fin (k + 1))) ∪ D.V₂
    have hφ₁_r1 : φ₁.toFun D.r₁ = u₀ := by rw [hφ₁_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
    have hdisj2 : Disjoint D.V₁ U₁ := by
      rw [Finset.disjoint_left]; intro x hx hxU
      have hdx := D.hdist_V₁ x hx
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with (rfl | rfl) | hxV2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₂ x hxV2; omega
    have hindep2 : ∀ x ∈ D.V₁, ∀ y ∈ D.V₁, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₁ x hx).1; have hdy := (D.hdist_V₁ y hy).1
      have hne := hT.dist_ne_of_adj D.r₁ hxy
      rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne; omega
    have hcap2 : ∀ x ∈ D.V₁,
        D.V₁.card ≤ ((G.neighborFinset (φ₁.toFun D.r₁) ∩ L) \ (U₁.image φ₁.toFun)).card := by
      intro x _
      rw [hφ₁_r1]
      have hu0_img : u₀ ∈ U₁.image φ₁.toFun := by
        rw [← hφ₁_r1]
        exact Finset.mem_image_of_mem φ₁.toFun (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      have hsub : U₁.image φ₁.toFun ∩ (G.neighborFinset u₀ ∩ L) ⊆ (U₁.image φ₁.toFun).erase u₀ := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
        exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hzNL).1)).symm, hzU⟩
      have hU1_card : U₁.card = 2 + D.V₂.card := by
        dsimp only [U₁]
        rw [Finset.card_union_of_disjoint hdisj1.symm, Finset.card_pair (T.ne_of_adj D.hr12)]
      have hinter_le : (U₁.image φ₁.toFun ∩ (G.neighborFinset u₀ ∩ L)).card ≤ 1 + D.V₂.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu0_img, Finset.card_image_of_injOn φ₁.injOn, hU1_card] at h1
        omega
      rw [Finset.card_sdiff]
      change D.V₁.card ≤ degIn G L u₀ - _
      omega
    obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep D.V₁ (fun _ => D.r₁) L hdisj2 hindep2
      (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      (fun x hx y hy hxy => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with (rfl | rfl) | hyV2
        · rfl
        · have := D.hdist_V₁ x hx; have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
        · exact False.elim (D.hno_V1V2 x hx y hyV2 hxy))
      hcap2
    let leafPar' : Fin (k + 1) → Fin (k + 1) := fun x =>
      if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
      else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
      else D.r₂
    refine φ₂.extendLeaves leafPar' ?_ ?_ ?_
    · intro x hx
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact False.elim (hx (Finset.mem_union_right _ hxV1))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2)))
      · simp only [leafPar', dif_pos hxW1]
        exact Finset.mem_union_right _ (D.hV₁_sub (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar', dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1))
    · intro x hx y hxy
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact False.elim (hx (Finset.mem_union_right _ hxV1))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2)))
      · simp only [leafPar', dif_pos hxW1]
        exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar', dif_neg h1, dif_pos hxW2]
        exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
    · intro x hx
      apply hL_deg
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact False.elim (hx (Finset.mem_union_right _ hxV1))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2)))
      · simp only [leafPar', dif_pos hxW1]
        exact hφ₂_L _ (D.hV₁_sub (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar', dif_neg h1, dif_pos hxW2]
        have hpV2 := D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1
        rw [hφ₂_U1 _ (Finset.mem_union_right _ hpV2)]
        exact hφ₁_L _ hpV2

  -- Step 8: Final double-counting contradiction
  have hBC_disj : Disjoint B C := Disjoint.mono_left hB_sub hLC_disj
  have hSL : S.card ≤ L.card := hLS
  -- Chain 1: 2 * |B| + 2 * |C| ≤ |Ntilde|
  have hNtilde_ge : 2 * B.card + 2 * C.card ≤ Ntilde.card := by
    have hD_hi : 4 * ∑ d ∈ Dset, degIn G L d ≤ 2 * k * Dset.card := by
      calc
        4 * ∑ d ∈ Dset, degIn G L d = ∑ d ∈ Dset, 4 * degIn G L d := Finset.mul_sum _ _ _
        _ ≤ ∑ _d ∈ Dset, 2 * k := Finset.sum_le_sum fun d hd => by
          have := (Finset.mem_filter.mp hd).2; omega
        _ = 2 * k * Dset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Split ∑_{v ∈ L} degIn G Dset v = (A \ Ntilde) + Ntilde + B
    have hL_split : ∑ v ∈ L, degIn G Dset v =
        ∑ v ∈ A \ Ntilde, degIn G Dset v + ∑ v ∈ Ntilde, degIn G Dset v + ∑ b ∈ B, degIn G Dset b := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
      congr 1
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNtilde_sub_A]
    have h1 : 2 * k * (A \ Ntilde).card ≤ 4 * ∑ v ∈ A \ Ntilde, degIn G Dset v := by
      rw [Finset.mul_sum]
      calc
        2 * k * (A \ Ntilde).card = ∑ _v ∈ A \ Ntilde, 2 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ A \ Ntilde, 4 * degIn G Dset v := Finset.sum_le_sum fun v hv => by
          have := hA_degD v (Finset.mem_sdiff.mp hv).1; omega
    have h2 : 3 * k * Ntilde.card ≤ 4 * ∑ v ∈ Ntilde, degIn G Dset v + 4 * ∑ v ∈ Ntilde, degIn G C v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        3 * k * Ntilde.card = ∑ _v ∈ Ntilde, 3 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Ntilde, (4 * degIn G Dset v + 4 * degIn G C v) := Finset.sum_le_sum fun v hv => by
          have hsp1 := degIn_union_of_disjoint G hCL_D_disj v
          rw [hCL_D_union, degIn_univ] at hsp1
          have hsp2 := degIn_union_of_disjoint G hLC_disj.symm v
          have hdv := hL_deg v (hA_sub (hNtilde_sub_A hv))
          have hlt := hNtilde_degL v hv
          omega
    have h3 : 4 * k * B.card ≤ 4 * ∑ b ∈ B, degIn G Dset b + 4 * ∑ b ∈ B, degIn G Ntilde b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        4 * k * B.card = ∑ _b ∈ B, 4 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ B, (4 * degIn G Dset b + 4 * degIn G Ntilde b) := Finset.sum_le_sum fun b hb => by
          have hsp1 := degIn_union_of_disjoint G hCL_D_disj b
          rw [hCL_D_union, degIn_univ] at hsp1
          have hsp2 := degIn_union_of_disjoint G hLC_disj.symm b
          have hdegC : degIn G C b = 0 := degIn_eq_zero G fun c hc => hBC_empty b hb c hc
          have hsub : G.neighborFinset b ∩ L ⊆ G.neighborFinset b ∩ Ntilde := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwN, hwL⟩
            exact Finset.mem_inter.mpr ⟨hwN, Finset.mem_filter.mpr
              ⟨hwL, b, Finset.mem_union_left _ hb, ((G.mem_neighborFinset b w).mp hwN).symm⟩⟩
          have hle : degIn G L b ≤ degIn G Ntilde b := Finset.card_le_card hsub
          have hdb := hL_deg b (hB_sub hb)
          omega
    have hBC_Ntilde_hi : 4 * ∑ v ∈ Ntilde, degIn G C v + 4 * ∑ v ∈ Ntilde, degIn G B v ≤
        2 * k * Ntilde.card := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        ∑ v ∈ Ntilde, (4 * degIn G C v + 4 * degIn G B v) ≤ ∑ _v ∈ Ntilde, 2 * k := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hsp := degIn_union_of_disjoint G hLC_disj.symm v
          have hB_le : degIn G B v ≤ degIn G L v := degIn_mono G hB_sub v
          have hCL_lt := hA_degCL v (hNtilde_sub_A hv)
          omega
        _ = 2 * k * Ntilde.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [sum_degIn_comm G Dset L, hL_split] at hD_hi
    rw [sum_degIn_comm G B Ntilde] at h3
    have hcard_AN := Finset.card_sdiff_add_card_eq_card hNtilde_sub_A
    have hmul_AN : 2 * k * (A \ Ntilde).card + 2 * k * Ntilde.card = 2 * k * A.card := by
      rw [← mul_add, hcard_AN]
    have hmul_AB : 2 * k * A.card + 2 * k * B.card = 2 * k * L.card := by
      rw [← mul_add, hAB_card]
    have hmul_CD : 2 * k * C.card + 2 * k * Dset.card = 2 * k * S.card := by
      rw [← mul_add, hCD_card]
    have hmul_SL : 2 * k * S.card ≤ 2 * k * L.card := Nat.mul_le_mul_left (2 * k) hSL
    have h3kN : 3 * k * Ntilde.card = 2 * k * Ntilde.card + k * Ntilde.card := by ring
    have h2kN : 2 * k * Ntilde.card = 2 * (k * Ntilde.card) := by ring
    have h4kB : 4 * k * B.card = 2 * k * B.card + 2 * k * B.card := by ring
    have hD_hi' : 4 * ∑ v ∈ A \ Ntilde, degIn G Dset v + 4 * ∑ v ∈ Ntilde, degIn G Dset v +
        4 * ∑ b ∈ B, degIn G Dset b ≤ 2 * k * Dset.card := by omega
    have hbound : 2 * k * B.card + 2 * k * C.card ≤ k * Ntilde.card := by omega
    have hmul : k * (2 * B.card + 2 * C.card) ≤ k * Ntilde.card := by
      calc
        k * (2 * B.card + 2 * C.card) = 2 * k * B.card + 2 * k * C.card := by ring
        _ ≤ k * Ntilde.card := hbound
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Chain 2: 4 * e(A, S) gives L.card < S.card, contradiction
  have hAS_lo : 2 * k * L.card + 2 * k * C.card ≤ 4 * ∑ a ∈ A, degIn G S a := by
    have hsplit : ∑ a ∈ A, 4 * degIn G S a =
        ∑ a ∈ A \ Ntilde, 4 * degIn G S a + ∑ a ∈ Ntilde, 4 * degIn G S a := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNtilde_sub_A]
    have h1 : 2 * k * (A \ Ntilde).card ≤ ∑ a ∈ A \ Ntilde, 4 * degIn G S a := by
      calc
        2 * k * (A \ Ntilde).card = ∑ _a ∈ A \ Ntilde, 2 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ A \ Ntilde, 4 * degIn G S a := Finset.sum_le_sum fun a ha => by
          have hD := hA_degD a (Finset.mem_sdiff.mp ha).1
          have hm := degIn_mono G hD_sub a
          omega
    have h2 : 3 * k * Ntilde.card ≤ ∑ a ∈ Ntilde, 4 * degIn G S a := by
      calc
        3 * k * Ntilde.card = ∑ _a ∈ Ntilde, 3 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ Ntilde, 4 * degIn G S a := Finset.sum_le_sum fun v hv => by
          have hsp := degIn_union_of_disjoint G (Finset.disjoint_sdiff (s := L) (t := Finset.univ)) v
          rw [Finset.union_sdiff_of_subset (Finset.subset_univ L), degIn_univ] at hsp
          change G.degree v = degIn G L v + degIn G S v at hsp
          have hdv := hL_deg v (hA_sub (hNtilde_sub_A hv))
          have hlt := hNtilde_degL v hv
          omega
    have hcard_AN := Finset.card_sdiff_add_card_eq_card hNtilde_sub_A
    have hmul_AN : 2 * k * (A \ Ntilde).card + 2 * k * Ntilde.card = 2 * k * A.card := by
      rw [← mul_add, hcard_AN]
    have hmul_AB : 2 * k * A.card + 2 * k * B.card = 2 * k * L.card := by
      rw [← mul_add, hAB_card]
    have hmul_Nt : 2 * k * B.card + 2 * k * C.card ≤ k * Ntilde.card := by
      calc
        2 * k * B.card + 2 * k * C.card = k * (2 * B.card + 2 * C.card) := by ring
        _ ≤ k * Ntilde.card := Nat.mul_le_mul_left k hNtilde_ge
    have h3kN : 3 * k * Ntilde.card = 2 * k * Ntilde.card + k * Ntilde.card := by ring
    rw [Finset.mul_sum, hsplit]
    omega
  have hAS_hi : 4 * ∑ s ∈ S, degIn G A s < 2 * k * S.card + 2 * k * C.card := by
    have hsplit : ∑ s ∈ S, 4 * degIn G A s =
        ∑ c ∈ C, 4 * degIn G A c + ∑ d ∈ Dset, 4 * degIn G A d := by
      rw [← hCD_union, Finset.sum_union hCD_disj]
    have hC_le : ∑ c ∈ C, 4 * degIn G A c ≤ 4 * k * C.card := by
      calc
        ∑ c ∈ C, 4 * degIn G A c ≤ ∑ _c ∈ C, 4 * k := Finset.sum_le_sum fun c hc => by
          have hlt := hS_deg_lt c (hC_sub hc)
          have hle := degIn_le_degree G A c
          omega
        _ = 4 * k * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hD_lt : ∑ d ∈ Dset, 4 * degIn G A d < 2 * k * Dset.card := by
      calc
        ∑ d ∈ Dset, 4 * degIn G A d < ∑ _d ∈ Dset, 2 * k :=
          Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => by
            have hlt := (Finset.mem_filter.mp hd).2
            have hm := degIn_mono G hA_sub d
            omega
        _ = 2 * k * Dset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul_CD : 2 * k * C.card + 2 * k * Dset.card = 2 * k * S.card := by
      rw [← mul_add, hCD_card]
    have h4kC : 4 * k * C.card = 2 * k * C.card + 2 * k * C.card := by ring
    rw [Finset.mul_sum, hsplit]
    omega
  rw [sum_degIn_comm G A S] at hAS_lo
  have hlt_L : (2 * k) * L.card < (2 * k) * S.card := by omega
  have : L.card < S.card := Nat.lt_of_mul_lt_mul_left hlt_L
  omega

/-- Piguet-Stein (2008) Theorem 2: any nonempty graph with at least `n/2` vertices of degree
at least `k` contains every `k`-edge tree admitting a central edge within distance `2` of all vertices. -/
lemma lks_diam5_of_central_edge {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (r₁ r₂ : Fin (k + 1)) (hr12 : T.Adj r₁ r₂)
    (hdist : ∀ x : Fin (k + 1), T.dist x r₁ ≤ 2 ∨ T.dist x r₂ ≤ 2) :
    Nonempty (T.Copy G) := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hL_card : n ≤ 2 * L.card := by convert hS
  let G₀ : SimpleGraph (Fin n) := deleteSS G L
  suffices hsub : Nonempty (T.Copy G₀) by
    rcases hsub with ⟨c⟩
    exact ⟨(Copy.ofLE G₀ G (deleteSS_le G L)).comp c⟩
  have hL_eq : L = Finset.univ.filter fun v : Fin n => k ≤ G₀.degree v :=
    (deleteSS_high_deg_eq G L rfl).symm
  by_cases hSem : (Finset.univ \ L).Nonempty
  · have hLS : (Finset.univ \ L).card ≤ L.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      omega
    have hS_indep : ∀ u v : Fin n, u ∉ L → v ∉ L → ¬ G₀.Adj u v := fun u v => deleteSS_indep G L
    let D := mkTreeDiam5Decomp hk T hT r₁ r₂ hr12 hdist
    by_cases hRQ : 2 * (D.V₂.card + D.W₁.card) < k
    · exact lks_diam5_core hk G₀ L hL_eq hLS hSem hS_indep T hT D hRQ
    · have hRQ_swap : 2 * (D.swap.V₂.card + D.swap.W₁.card) < k := by
        change 2 * (D.V₁.card + D.W₂.card) < k
        have := D.hcard_sum
        omega
      exact lks_diam5_core hk G₀ L hL_eq hLS hSem hS_indep T hT D.swap hRQ_swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSem
    have hmin : ∀ v : Fin n, k ≤ G₀.degree v := by
      intro v
      have hvL : v ∈ L := by
        by_contra hnot
        have hm : v ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
        rw [hSem] at hm
        exact Finset.notMem_empty v hm
      rw [hL_eq] at hvL
      exact (Finset.mem_filter.mp hvL).2
    exact lks_of_min_deg hn G₀ hmin T hT

/-! ### Section 4: Path and cycle sequences, walk conversions, splices, and `pathTree` -/

/-- A simple path of length `m` (`m + 1` distinct vertices) in `G`. -/
def IsPathSeq {n m : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (m + 1) → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ (i : ℕ) (hi : i < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)

/-- A simple cycle of length `m ≥ 3` in `G`. -/
def IsCycleSeq {n m : ℕ} (G : SimpleGraph (Fin n)) (c : Fin m → Fin n) : Prop :=
  3 ≤ m ∧ Function.Injective c ∧
  ∀ (i : ℕ) (hi : i < m), G.Adj (c ⟨i, hi⟩) (c ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩)

lemma IsPathSeq.map_le {n m : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    {p : Fin (m + 1) → Fin n} (hp : IsPathSeq G₁ p) : IsPathSeq G₂ p :=
  ⟨hp.1, fun i hi => hle (hp.2 i hi)⟩

lemma IsPathSeq.map_copy {n₁ n₂ m : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (c : G₁.Copy G₂) {p : Fin (m + 1) → Fin n₁} (hp : IsPathSeq G₁ p) :
    IsPathSeq G₂ (fun i => c (p i)) :=
  ⟨c.injective.comp hp.1, fun i hi => c.toHom.map_rel' (hp.2 i hi)⟩

lemma IsPathSeq.reverse {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) :
    IsPathSeq G (fun i : Fin (m + 1) => p ⟨m - i.val, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    have h := congrArg Fin.val (hp.1 hab)
    dsimp only at h
    exact Fin.ext (by omega)
  · intro i hi
    have h := hp.2 (m - 1 - i) (by omega)
    have he1 : (⟨m - 1 - i, by omega⟩ : Fin (m + 1)) = ⟨m - (i + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
    have he2 : (⟨m - 1 - i + 1, by omega⟩ : Fin (m + 1)) = ⟨m - i, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [he1, he2] at h
    exact h.symm

lemma IsPathSeq.take {n m m' : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) (hle : m' ≤ m) :
    IsPathSeq G (fun i : Fin (m' + 1) => p ⟨i.val, by omega⟩) := by
  refine ⟨?_, fun i hi => hp.2 i (by omega)⟩
  intro a b hab
  have h := congrArg Fin.val (hp.1 hab)
  dsimp only at h
  exact Fin.ext h

lemma IsPathSeq.cons {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) {v : Fin n} (hv : ∀ i, p i ≠ v) (hadj : G.Adj v (p ⟨0, by omega⟩)) :
    IsPathSeq G (fun i : Fin (m + 2) => if h : i.val = 0 then v else p ⟨i.val - 1, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [dif_pos ha, dif_neg hb] at hab
      exact False.elim (hv _ hab.symm)
    · simp only [dif_neg ha, dif_pos hb] at hab
      exact False.elim (hv _ hab)
    · simp only [dif_neg ha, dif_neg hb] at hab
      have h := congrArg Fin.val (hp.1 hab)
      dsimp only at h
      exact Fin.ext (by omega)
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simpa using hadj
    · have hi1 : i + 1 ≠ 0 := by omega
      simp only [dif_neg hi0, dif_neg hi1]
      have h := hp.2 (i - 1) (by omega)
      have he : (⟨i - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [he] at h

lemma IsPathSeq.append_disjoint {n a b : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin (a + 1) → Fin n} {q : Fin (b + 1) → Fin n}
    (hp : IsPathSeq G p) (hq : IsPathSeq G q)
    (hjoin : p ⟨a, by omega⟩ = q ⟨0, by omega⟩)
    (hdisj : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)), p i = q j → i.val = a ∧ j.val = 0) :
    IsPathSeq G (fun t : Fin (a + b + 1) =>
      if h : t.val < a then p ⟨t.val, by omega⟩ else q ⟨t.val - a, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.val < a <;> by_cases hy : y.val < a
    · simp only [dif_pos hx, dif_pos hy] at hxy
      have h := congrArg Fin.val (hp.1 hxy)
      dsimp only at h
      exact Fin.ext h
    · simp only [dif_pos hx, dif_neg hy] at hxy
      have h := (hdisj ⟨x.val, by omega⟩ ⟨y.val - a, by omega⟩ hxy).1
      dsimp only at h
      omega
    · simp only [dif_neg hx, dif_pos hy] at hxy
      have h := (hdisj ⟨y.val, by omega⟩ ⟨x.val - a, by omega⟩ hxy.symm).1
      dsimp only at h
      omega
    · simp only [dif_neg hx, dif_neg hy] at hxy
      have h := congrArg Fin.val (hq.1 hxy)
      dsimp only at h
      exact Fin.ext (by omega)
  · intro i hi
    by_cases h1 : i + 1 < a
    · have h0 : i < a := by omega
      simp only [dif_pos h0, dif_pos h1]
      exact hp.2 i (by omega)
    · by_cases h0 : i < a
      · have hia : i + 1 = a := by omega
        simp only [dif_pos h0, dif_neg h1]
        have hpe := hp.2 i (by omega)
        have hq0 : (⟨i + 1 - a, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hpa : (⟨i + 1, by omega⟩ : Fin (a + 1)) = ⟨a, by omega⟩ := Fin.ext hia
        rw [hq0, ← hjoin, ← hpa]
        exact hpe
      · simp only [dif_neg h0, dif_neg h1]
        have hqe := hq.2 (i - a) (by omega)
        have he : (⟨i - a + 1, by omega⟩ : Fin (b + 1)) = ⟨i + 1 - a, by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [he] at hqe

lemma walk_to_pathSeq {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) (hw : w.IsPath) :
    IsPathSeq G (fun i : Fin (w.length + 1) => w.getVert i.val) := by
  refine ⟨?_, fun i hi => w.adj_getVert_succ hi⟩
  intro a b hab
  have hinj := (Walk.isPath_iff_injective_get_support w).mp hw
  have h1 : w.support.get ⟨a.val, by rw [w.length_support]; exact a.isLt⟩ = w.getVert a.val := by
    rw [← w.getVert_comp_val_eq_get_support]; rfl
  have h2 : w.support.get ⟨b.val, by rw [w.length_support]; exact b.isLt⟩ = w.getVert b.val := by
    rw [← w.getVert_comp_val_eq_get_support]; rfl
  have heq := hinj (h1.trans (hab.trans h2.symm))
  have hv := congrArg Fin.val heq
  dsimp only at hv
  exact Fin.ext hv

lemma pathSeq_to_walk {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) :
    ∃ w : G.Walk (p ⟨0, by omega⟩) (p ⟨m, by omega⟩),
      w.IsPath ∧ w.length = m ∧ ∀ x, x ∈ w.support ↔ ∃ i : Fin (m + 1), p i = x := by
  induction m with
  | zero =>
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, fun x => ?_⟩
    simp only [Walk.support_nil, List.mem_singleton]
    constructor
    · intro h; exact ⟨⟨0, by omega⟩, h.symm⟩
    · rintro ⟨i, rfl⟩; congr 1; exact Fin.ext (by omega)
  | succ m ih =>
    let p' : Fin (m + 1) → Fin n := fun i => p ⟨i.val + 1, by omega⟩
    have hp' : IsPathSeq G p' := by
      refine ⟨fun a b hab => Fin.ext (by have := congrArg Fin.val (hp.1 hab); dsimp only at this; omega),
        fun i hi => hp.2 (i + 1) (by omega)⟩
    obtain ⟨w', hw'_path, hw'_len, hw'_supp⟩ := ih hp'
    have hnot : p ⟨0, by omega⟩ ∉ w'.support := by
      intro hm
      rcases (hw'_supp _).mp hm with ⟨i, hi⟩
      have := congrArg Fin.val (hp.1 hi)
      dsimp only at this
      omega
    have hadj : G.Adj (p ⟨0, by omega⟩) (p' ⟨0, by omega⟩) := hp.2 0 (by omega)
    refine ⟨Walk.cons hadj w', (Walk.cons_isPath_iff hadj w').mpr ⟨hw'_path, hnot⟩,
      by rw [Walk.length_cons, hw'_len], fun x => ?_⟩
    rw [Walk.support_cons, List.mem_cons, hw'_supp]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hi0 : i.val = 0
      · left; congr 1; exact Fin.ext hi0
      · right; exact ⟨⟨i.val - 1, by omega⟩, by dsimp only [p']; congr 1; exact Fin.ext (by dsimp only; omega)⟩

lemma dist_le_of_pathSeq {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) : G.dist (p ⟨0, by omega⟩) (p ⟨m, by omega⟩) ≤ m := by
  obtain ⟨w, _, hlen, _⟩ := pathSeq_to_walk hp
  exact (SimpleGraph.dist_le w).trans hlen.le

/-- Shortest first-hit path from `v` to a nonempty vertex subset `S` in a connected graph `G`. -/
lemma exists_first_hit_path {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (S : Finset (Fin n)) (hS : S.Nonempty) (v : Fin n) :
    ∃ (r : ℕ) (q : Fin (r + 1) → Fin n),
      IsPathSeq G q ∧ q ⟨0, by omega⟩ = v ∧ q ⟨r, by omega⟩ ∈ S ∧
      ∀ (i : ℕ) (hi : i < r), q ⟨i, by omega⟩ ∉ S := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨w, hw⟩ := (hconn v s₀).exists_isPath
  let p : Fin (w.length + 1) → Fin n := fun i => w.getVert i.val
  have hp : IsPathSeq G p := walk_to_pathSeq w hw
  let hits : Finset (Fin (w.length + 1)) := Finset.univ.filter fun i => p i ∈ S
  have hne : hits.Nonempty := by
    refine ⟨⟨w.length, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only [p]
    rw [w.getVert_length]
    exact hs₀
  let i₀ : Fin (w.length + 1) := hits.min' hne
  have hi₀_mem : p i₀ ∈ S := (Finset.mem_filter.mp (Finset.min'_mem hits hne)).2
  let q : Fin (i₀.val + 1) → Fin n := fun j => p ⟨j.val, by omega⟩
  refine ⟨i₀.val, q, hp.take (Nat.le_of_lt_succ i₀.isLt),
    by dsimp only [q, p]; exact w.getVert_zero, by dsimp only [q]; exact hi₀_mem, ?_⟩
  intro j hj hm
  have hj_hit : (⟨j, by omega⟩ : Fin (w.length + 1)) ∈ hits :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hle : i₀ ≤ ⟨j, by omega⟩ := Finset.min'_le hits _ hj_hit
  have : i₀.val ≤ j := hle
  omega

lemma mod_add_cancel {m a b r : ℕ} (ha : a < m) (hb : b < m)
    (h : (a + r) % m = (b + r) % m) : a = b := by
  induction r with
  | zero =>
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h
  | succ r ih =>
    apply ih
    have hm : 0 < m := by omega
    let x := (a + r) % m
    let y := (b + r) % m
    have hx : x < m := Nat.mod_lt _ hm
    have hy : y < m := Nat.mod_lt _ hm
    have hxy : (x + 1) % m = (y + 1) % m := by
      have h1 : (a + (r + 1)) % m = (x + 1) % m := by
        dsimp only [x]
        rw [← add_assoc]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (b + (r + 1)) % m = (y + 1) % m := by
        dsimp only [y]
        rw [← add_assoc]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← h1, ← h2]
      exact h
    by_cases hx1 : x + 1 = m <;> by_cases hy1 : y + 1 = m
    · omega
    · rw [hx1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hxy; omega
    · rw [hy1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hxy; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega

lemma IsCycleSeq.rotate {n m : ℕ} {G : SimpleGraph (Fin n)} {c : Fin m → Fin n}
    (hc : IsCycleSeq G c) (r : ℕ) :
    IsCycleSeq G (fun i : Fin m => c ⟨(i.val + r) % m, Nat.mod_lt _ (by have := hc.1; omega)⟩) := by
  have hm : 0 < m := by have := hc.1; omega
  refine ⟨hc.1, ?_, ?_⟩
  · intro a b hab
    have h := congrArg Fin.val (hc.2.1 hab)
    dsimp only at h
    exact Fin.ext (mod_add_cancel a.isLt b.isLt h)
  · intro i hi
    have h := hc.2.2 ((i + r) % m) (Nat.mod_lt _ hm)
    have hmod : (((i + r) % m) + 1) % m = (((i + 1) % m) + r) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    have he : (⟨(((i + r) % m) + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨(((i + 1) % m) + r) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
    rwa [he] at h

lemma IsCycleSeq.reverse {n m : ℕ} {G : SimpleGraph (Fin n)} {c : Fin m → Fin n}
    (hc : IsCycleSeq G c) :
    IsCycleSeq G (fun i : Fin m => c ⟨m - 1 - i.val, by omega⟩) := by
  have hm : 3 ≤ m := hc.1
  refine ⟨hc.1, ?_, ?_⟩
  · intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    have h := congrArg Fin.val (hc.2.1 hab)
    dsimp only at h
    exact Fin.ext (by omega)
  · intro i hi
    by_cases him : i + 1 = m
    · have h := hc.2.2 (m - 1) (by omega)
      have he1 : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1 - i, by omega⟩ :=
        Fin.ext (by
          dsimp only
          have hm1 : m - 1 + 1 = m := by omega
          rw [hm1, Nat.mod_self]
          omega)
      have he2 : (⟨m - 1, by omega⟩ : Fin m) = ⟨m - 1 - (i + 1) % m, by omega⟩ :=
        Fin.ext (by dsimp only; rw [him, Nat.mod_self]; omega)
      rw [he1, he2] at h
      exact h.symm
    · have h := hc.2.2 (m - 2 - i) (by omega)
      have he1 : (⟨m - 2 - i, by omega⟩ : Fin m) = ⟨m - 1 - (i + 1) % m, by omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have he2 : (⟨(m - 2 - i + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1 - i, by omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [he1, he2] at h
      exact h.symm

lemma IsCycleSeq.toPath {n m : ℕ} {G : SimpleGraph (Fin n)} {c : Fin (m + 1) → Fin n}
    (hc : IsCycleSeq G c) : IsPathSeq G c :=
  ⟨hc.2.1, fun i hi => by
    have h := hc.2.2 i (by omega)
    have he : (⟨(i + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨i + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rwa [he] at h⟩

/-- Replace vertex `c 1` on a cycle `c` of length `m ≥ 4` by an external vertex `b` adjacent to
`c 0` and `c 2`. -/
lemma IsCycleSeq.replace_one {n m : ℕ} {G : SimpleGraph (Fin n)} {c : Fin m → Fin n}
    (hc : IsCycleSeq G c) (hm4 : 4 ≤ m) {b : Fin n} (hb : ∀ i, c i ≠ b)
    (h0 : G.Adj b (c ⟨0, by omega⟩)) (h2 : G.Adj b (c ⟨2, by omega⟩)) :
    IsCycleSeq G (fun i : Fin m => if i.val = 1 then b else c i) := by
  refine ⟨hc.1, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1
    · exact Fin.ext (by omega)
    · simp only [if_pos hx, if_neg hy] at hxy
      exact False.elim (hb y hxy.symm)
    · simp only [if_neg hx, if_pos hy] at hxy
      exact False.elim (hb x hxy)
    · simp only [if_neg hx, if_neg hy] at hxy
      exact hc.2.1 hxy
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_add, hm1]
      exact h0.symm
    · by_cases hi1 : i = 1
      · subst hi1
        have hm2 : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [↓reduceIte, hm2, show (2 : ℕ) ≠ 1 by omega]
        exact h2
      · have hnext : (i + 1) % m ≠ 1 := by
          by_cases him : i + 1 = m
          · rw [him, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [if_neg hi1, if_neg hnext]
        exact hc.2.2 i hi

/-- Bazgan-Li-Woźniak Figure 1: from a cycle `c` of length `m` and an external vertex `s`
adjacent to `c 0` and `c j` (`1 ≤ j < m`), construct a path of length `m` (`m + 1` vertices)
from `c 1` to `c ((j + 1) % m)`. -/
lemma fig1_path {n m : ℕ} {G : SimpleGraph (Fin n)} {c : Fin m → Fin n}
    (hc : IsCycleSeq G c) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m)
    {s : Fin n} (hs : ∀ i, c i ≠ s)
    (hs0 : G.Adj s (c ⟨0, by omega⟩)) (hsj : G.Adj s (c ⟨j, hjm⟩)) :
    ∃ p : Fin (m + 1) → Fin n, IsPathSeq G p ∧
      p ⟨0, by omega⟩ = c ⟨1, by omega⟩ ∧
      p ⟨m, by omega⟩ = c ⟨(j + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  have hm3 : 3 ≤ m := hc.1
  let p : Fin (m + 1) → Fin n := fun t =>
    if h1 : t.val < j then c ⟨t.val + 1, by omega⟩
    else if h2 : t.val = j then s
    else c ⟨(m - (t.val - j - 1)) % m, Nat.mod_lt _ (by omega)⟩
  refine ⟨p, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    by_cases ha1 : a.val < j <;> by_cases hb1 : b.val < j
    · simp only [p, dif_pos ha1, dif_pos hb1] at hab
      have h := congrArg Fin.val (hc.2.1 hab); dsimp only at h; exact Fin.ext (by omega)
    · by_cases hb2 : b.val = j
      · simp only [p, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab
        exact False.elim (hs _ hab)
      · simp only [p, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab
        have h := congrArg Fin.val (hc.2.1 hab); dsimp only at h
        by_cases hbj : b.val = j + 1
        · rw [hbj, show j + 1 - j - 1 = 0 by omega, Nat.sub_zero, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · by_cases ha2 : a.val = j
      · simp only [p, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab
        exact False.elim (hs _ hab.symm)
      · simp only [p, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab
        have h := congrArg Fin.val (hc.2.1 hab); dsimp only at h
        by_cases haj : a.val = j + 1
        · rw [haj, show j + 1 - j - 1 = 0 by omega, Nat.sub_zero, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · by_cases ha2 : a.val = j <;> by_cases hb2 : b.val = j
      · exact Fin.ext (by omega)
      · simp only [p, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at hab
        exact False.elim (hs _ hab.symm)
      · simp only [p, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at hab
        exact False.elim (hs _ hab)
      · simp only [p, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at hab
        have h := congrArg Fin.val (hc.2.1 hab); dsimp only at h
        by_cases haj : a.val = j + 1 <;> by_cases hbj : b.val = j + 1
        · exact Fin.ext (by omega)
        · rw [haj, show j + 1 - j - 1 = 0 by omega, Nat.sub_zero, Nat.mod_self,
            Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [hbj, show j + 1 - j - 1 = 0 by omega, Nat.sub_zero, Nat.mod_self,
            Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          exact Fin.ext (by omega)
  · intro i hi
    by_cases h1 : i + 1 < j
    · simp only [p, dif_pos (by omega : i < j), dif_pos h1]
      have h := hc.2.2 (i + 1) (by omega)
      have he : (⟨(i + 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i + 1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rwa [he] at h
    · by_cases h0 : i < j
      · have hij : i + 1 = j := by omega
        simp only [p, dif_pos h0, dif_neg h1, dif_pos hij]
        have he : (⟨i + 1, by omega⟩ : Fin m) = ⟨j, hjm⟩ := Fin.ext hij
        rw [he]; exact hsj.symm
      · by_cases hij : i = j
        · simp only [p, dif_neg h0, dif_pos hij, dif_neg (by omega : ¬ i + 1 < j),
            dif_neg (by omega : ¬ i + 1 = j)]
          have he : (⟨(m - (i + 1 - j - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ :=
            Fin.ext (by
              dsimp only
              have h0' : i + 1 - j - 1 = 0 := by omega
              rw [h0', Nat.sub_zero, Nat.mod_self])
          rw [he]; exact hs0
        · simp only [p, dif_neg h0, dif_neg hij, dif_neg (by omega : ¬ i + 1 < j),
            dif_neg (by omega : ¬ i + 1 = j)]
          by_cases hi1 : i = j + 1
          · have h := hc.2.2 (m - 1) (by omega)
            have he1 : (⟨m - 1, by omega⟩ : Fin m) =
                ⟨(m - (i + 1 - j - 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            have he2 : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨(m - (i - j - 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by
                dsimp only
                have a1 : m - 1 + 1 = m := by omega
                have a2 : i - j - 1 = 0 := by omega
                rw [a1, a2, Nat.sub_zero])
            rw [he1, he2] at h; exact h.symm
          · have h := hc.2.2 (m - (i + 1 - j - 1)) (by omega)
            have he1 : (⟨m - (i + 1 - j - 1), by omega⟩ : Fin m) =
                ⟨(m - (i + 1 - j - 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
            have he2 : (⟨(m - (i + 1 - j - 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨(m - (i - j - 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by
                dsimp only
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
            rw [he1, he2] at h; exact h.symm
  · simp only [p, dif_pos (by omega : 0 < j)]
  · simp only [p, dif_neg (by omega : ¬ m < j), dif_neg (by omega : ¬ m = j)]
    congr 1; exact Fin.ext (by
      have : m - (m - j - 1) = j + 1 := by omega
      rw [this])

/-- BLW Theorem 4 Splice 1 (`A₁⁻` path): given `p : Fin (m + 1) → Fin n`, `1 ≤ i < m`,
external `v` adjacent to `p 0` and `p i`, build a path of length `m + 1` from `p (i - 1)` to `p m`. -/
lemma splice1_path {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    {v : Fin n} (hv : ∀ t, p t ≠ v)
    (hv0 : G.Adj v (p ⟨0, by omega⟩)) (hvi : G.Adj v (p ⟨i, by omega⟩)) :
    ∃ q : Fin (m + 2) → Fin n, IsPathSeq G q ∧
      q ⟨0, by omega⟩ = p ⟨i - 1, by omega⟩ ∧
      q ⟨m + 1, by omega⟩ = p ⟨m, by omega⟩ := by
  let q : Fin (m + 2) → Fin n := fun t =>
    if h1 : t.val < i then p ⟨i - 1 - t.val, by omega⟩
    else if h2 : t.val = i then v
    else p ⟨t.val - 1, by omega⟩
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    by_cases ha1 : a.val < i <;> by_cases hb1 : b.val < i
    · simp only [q, dif_pos ha1, dif_pos hb1] at hab
      have h := congrArg Fin.val (hp.1 hab); dsimp only at h; exact Fin.ext (by omega)
    · by_cases hb2 : b.val = i
      · simp only [q, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab
        exact False.elim (hv _ hab)
      · simp only [q, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab
        have h := congrArg Fin.val (hp.1 hab); dsimp only at h; omega
    · by_cases ha2 : a.val = i
      · simp only [q, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab
        exact False.elim (hv _ hab.symm)
      · simp only [q, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab
        have h := congrArg Fin.val (hp.1 hab); dsimp only at h; omega
    · by_cases ha2 : a.val = i <;> by_cases hb2 : b.val = i
      · exact Fin.ext (by omega)
      · simp only [q, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at hab
        exact False.elim (hv _ hab.symm)
      · simp only [q, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at hab
        exact False.elim (hv _ hab)
      · simp only [q, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at hab
        have h := congrArg Fin.val (hp.1 hab); dsimp only at h; exact Fin.ext (by omega)
  · intro t ht
    by_cases h1 : t + 1 < i
    · simp only [q, dif_pos (by omega : t < i), dif_pos h1]
      have h := hp.2 (i - 2 - t) (by omega)
      have he1 : (⟨i - 2 - t, by omega⟩ : Fin (m + 1)) = ⟨i - 1 - (t + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      have he2 : (⟨i - 2 - t + 1, by omega⟩ : Fin (m + 1)) = ⟨i - 1 - t, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [he1, he2] at h; exact h.symm
    · by_cases h0 : t < i
      · have hti : t + 1 = i := by omega
        simp only [q, dif_pos h0, dif_neg h1, dif_pos hti]
        have he : (⟨i - 1 - t, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [he]; exact hv0.symm
      · by_cases hti : t = i
        · simp only [q, dif_neg h0, dif_pos hti, dif_neg (by omega : ¬ t + 1 < i),
            dif_neg (by omega : ¬ t + 1 = i)]
          have he : (⟨t + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [he]; exact hvi
        · simp only [q, dif_neg h0, dif_neg hti, dif_neg (by omega : ¬ t + 1 < i),
            dif_neg (by omega : ¬ t + 1 = i)]
          have h := hp.2 (t - 1) (by omega)
          have he : (⟨t - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨t + 1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rwa [he] at h
  · simp only [q, dif_pos (by omega : 0 < i), Nat.sub_zero]
  · simp only [q, dif_neg (by omega : ¬ m + 1 < i), dif_neg (by omega : ¬ m + 1 = i), Nat.add_sub_cancel]

/-- BLW Theorem 4 Splice 3 (`A₁⁻ ∩ A₂⁺` cycle of length `m + 2`):
given `p : Fin (m + 1) → Fin n`, `2 ≤ s`, `s + 2 ≤ m`, distinct external `v, w`,
`v ~ p 0`, `v ~ p (s + 1)`, `w ~ p m`, `w ~ p (s - 1)`. -/
lemma splice3_cycle {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) {s : ℕ} (hs2 : 2 ≤ s) (hsm : s + 2 ≤ m)
    {v w : Fin n} (hvw : v ≠ w) (hv : ∀ t, p t ≠ v) (hw : ∀ t, p t ≠ w)
    (hv0 : G.Adj v (p ⟨0, by omega⟩)) (hvs : G.Adj v (p ⟨s + 1, by omega⟩))
    (hwm : G.Adj w (p ⟨m, by omega⟩)) (hws : G.Adj w (p ⟨s - 1, by omega⟩)) :
    ∃ c : Fin (m + 2) → Fin n, IsCycleSeq G c := by
  let c : Fin (m + 2) → Fin n := fun t =>
    if h1 : t.val < m - s then p ⟨s + 1 + t.val, by omega⟩
    else if h2 : t.val = m - s then w
    else if h3 : t.val < m + 1 then p ⟨m - t.val, by omega⟩
    else v
  refine ⟨c, by omega, ?_, ?_⟩
  · intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    by_cases ha1 : a.val < m - s <;> by_cases hb1 : b.val < m - s
    · simp only [c, dif_pos ha1, dif_pos hb1] at hab
      have h := congrArg Fin.val (hp.1 hab); dsimp only at h; exact Fin.ext (by omega)
    · by_cases hb2 : b.val = m - s
      · simp only [c, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab
        exact False.elim (hw _ hab)
      · by_cases hb3 : b.val < m + 1
        · simp only [c, dif_pos ha1, dif_neg hb1, dif_neg hb2, dif_pos hb3] at hab
          have h := congrArg Fin.val (hp.1 hab); dsimp only at h; omega
        · simp only [c, dif_pos ha1, dif_neg hb1, dif_neg hb2, dif_neg hb3] at hab
          exact False.elim (hv _ hab)
    · by_cases ha2 : a.val = m - s
      · simp only [c, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab
        exact False.elim (hw _ hab.symm)
      · by_cases ha3 : a.val < m + 1
        · simp only [c, dif_neg ha1, dif_neg ha2, dif_pos ha3, dif_pos hb1] at hab
          have h := congrArg Fin.val (hp.1 hab); dsimp only at h; omega
        · simp only [c, dif_neg ha1, dif_neg ha2, dif_neg ha3, dif_pos hb1] at hab
          exact False.elim (hv _ hab.symm)
    · by_cases ha2 : a.val = m - s <;> by_cases hb2 : b.val = m - s
      · exact Fin.ext (by omega)
      · by_cases hb3 : b.val < m + 1
        · simp only [c, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2, dif_pos hb3] at hab
          exact False.elim (hw _ hab.symm)
        · simp only [c, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2, dif_neg hb3] at hab
          exact False.elim (hvw hab.symm)
      · by_cases ha3 : a.val < m + 1
        · simp only [c, dif_neg ha1, dif_neg ha2, dif_pos ha3, dif_neg hb1, dif_pos hb2] at hab
          exact False.elim (hw _ hab)
        · simp only [c, dif_neg ha1, dif_neg ha2, dif_neg ha3, dif_neg hb1, dif_pos hb2] at hab
          exact False.elim (hvw hab)
      · by_cases ha3 : a.val < m + 1 <;> by_cases hb3 : b.val < m + 1
        · simp only [c, dif_neg ha1, dif_neg ha2, dif_pos ha3, dif_neg hb1, dif_neg hb2, dif_pos hb3] at hab
          have h := congrArg Fin.val (hp.1 hab); dsimp only at h; exact Fin.ext (by omega)
        · simp only [c, dif_neg ha1, dif_neg ha2, dif_pos ha3, dif_neg hb1, dif_neg hb2, dif_neg hb3] at hab
          exact False.elim (hv _ hab)
        · simp only [c, dif_neg ha1, dif_neg ha2, dif_neg ha3, dif_neg hb1, dif_neg hb2, dif_pos hb3] at hab
          exact False.elim (hv _ hab.symm)
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  · intro i hi
    by_cases h1 : i + 1 < m - s
    · have hm : (i + 1) % (m + 2) = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [c, hm, dif_pos (by omega : i < m - s), dif_pos h1]
      have h := hp.2 (s + 1 + i) (by omega)
      have he : (⟨s + 1 + i + 1, by omega⟩ : Fin (m + 1)) = ⟨s + 1 + (i + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [he] at h
    · by_cases h0 : i < m - s
      · have heq : i + 1 = m - s := by omega
        have hm : (i + 1) % (m + 2) = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [c, hm, dif_pos h0, dif_neg h1, dif_pos heq]
        have he : (⟨s + 1 + i, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [he]; exact hwm.symm
      · by_cases h2 : i = m - s
        · have hm : (i + 1) % (m + 2) = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [c, hm, dif_neg h0, dif_pos h2, dif_neg (by omega : ¬ i + 1 < m - s),
            dif_neg (by omega : ¬ i + 1 = m - s), dif_pos (by omega : i + 1 < m + 1)]
          have he : (⟨m - (i + 1), by omega⟩ : Fin (m + 1)) = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [he]; exact hws
        · by_cases h3 : i + 1 < m + 1
          · have hm : (i + 1) % (m + 2) = i + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [c, hm, dif_neg h0, dif_neg h2, dif_pos (by omega : i < m + 1),
              dif_neg (by omega : ¬ i + 1 < m - s), dif_neg (by omega : ¬ i + 1 = m - s), dif_pos h3]
            have h := hp.2 (m - (i + 1)) (by omega)
            have he : (⟨m - (i + 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨m - i, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [he] at h; exact h.symm
          · by_cases h4 : i < m + 1
            · have hm : (i + 1) % (m + 2) = m + 1 := by
                have : i + 1 = m + 1 := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              simp only [c, hm, dif_neg h0, dif_neg h2, dif_pos h4,
                dif_neg (by omega : ¬ m + 1 < m - s), dif_neg (by omega : ¬ m + 1 = m - s),
                dif_neg (by omega : ¬ m + 1 < m + 1)]
              have he : (⟨m - i, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [he]; exact hv0.symm
            · have hi_eq : i = m + 1 := by omega
              have hm : (i + 1) % (m + 2) = 0 := by
                have : i + 1 = m + 2 := by omega
                rw [this, Nat.mod_self]
              simp only [c, hm, dif_neg h0, dif_neg h2, dif_neg h4, dif_pos (by omega : 0 < m - s),
                add_zero]
              exact hvs

/-- BLW Theorem 4 Splice 4: given `p : Fin (m + 1) → Fin n`, `2 ≤ i < m`,
`p 0 ~ p i` and `p m ~ p (i - 1)`, construct a cycle of length `m + 1`. -/
lemma splice4_cycle {n m : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (m + 1) → Fin n}
    (hp : IsPathSeq G p) {i : ℕ} (hi2 : 2 ≤ i) (him : i < m)
    (h0i : G.Adj (p ⟨0, by omega⟩) (p ⟨i, by omega⟩))
    (hmi : G.Adj (p ⟨m, by omega⟩) (p ⟨i - 1, by omega⟩)) :
    ∃ c : Fin (m + 1) → Fin n, IsCycleSeq G c := by
  let c : Fin (m + 1) → Fin n := fun t =>
    if h : t.val < m + 1 - i then p ⟨i + t.val, by omega⟩
    else p ⟨m - t.val, by omega⟩
  refine ⟨c, by omega, ?_, ?_⟩
  · intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    by_cases ha : a.val < m + 1 - i <;> by_cases hb : b.val < m + 1 - i
    · simp only [c, dif_pos ha, dif_pos hb] at hab
      have h := congrArg Fin.val (hp.1 hab); dsimp only at h; exact Fin.ext (by omega)
    · simp only [c, dif_pos ha, dif_neg hb] at hab
      have h := congrArg Fin.val (hp.1 hab); dsimp only at h; omega
    · simp only [c, dif_neg ha, dif_pos hb] at hab
      have h := congrArg Fin.val (hp.1 hab); dsimp only at h; omega
    · simp only [c, dif_neg ha, dif_neg hb] at hab
      have h := congrArg Fin.val (hp.1 hab); dsimp only at h; exact Fin.ext (by omega)
  · intro t ht
    by_cases h1 : t + 1 < m + 1 - i
    · have hm : (t + 1) % (m + 1) = t + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [c, hm, dif_pos (by omega : t < m + 1 - i), dif_pos h1]
      have h := hp.2 (i + t) (by omega)
      have he : (⟨i + t + 1, by omega⟩ : Fin (m + 1)) = ⟨i + (t + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [he] at h
    · by_cases h0 : t < m + 1 - i
      · have hm : (t + 1) % (m + 1) = t + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [c, hm, dif_pos h0, dif_neg h1]
        have he1 : (⟨i + t, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
        have he2 : (⟨m - (t + 1), by omega⟩ : Fin (m + 1)) = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [he1, he2]; exact hmi
      · by_cases htm : t < m
        · have hm : (t + 1) % (m + 1) = t + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [c, hm, dif_neg h0, dif_neg (by omega : ¬ t + 1 < m + 1 - i)]
          have h := hp.2 (m - (t + 1)) (by omega)
          have he : (⟨m - (t + 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨m - t, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [he] at h; exact h.symm
        · have hteq : t = m := by omega
          have hm : (t + 1) % (m + 1) = 0 := by
            have : t + 1 = m + 1 := by omega
            rw [this, Nat.mod_self]
          simp only [c, hm, dif_neg h0, dif_pos (by omega : 0 < m + 1 - i), add_zero]
          have he : (⟨m - t, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [he]; exact h0i

/-- Explicit path graph on `k + 1` vertices (length `k`). -/
def pathTree (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

lemma pathTree_isTree (k : ℕ) : (pathTree k).IsTree := by
  classical
  have hreach0 : ∀ i : Fin (k + 1), (pathTree k).Reachable ⟨0, by omega⟩ i := by
    intro i
    rcases i with ⟨v, hv⟩
    induction v with
    | zero => exact Reachable.refl _
    | succ v ih =>
      have hadj : (pathTree k).Adj ⟨v, by omega⟩ ⟨v + 1, hv⟩ := Or.inl rfl
      exact (ih (by omega)).trans hadj.reachable
  have hconn : (pathTree k).Connected := by
    have : Nonempty (Fin (k + 1)) := ⟨⟨0, by omega⟩⟩
    exact Connected.mk fun x y => (hreach0 x).symm.trans (hreach0 y)
  have hedge : (pathTree k).edgeFinset.card = k := by
    have hcard : (Finset.univ : Finset (Fin k)).card = (pathTree k).edgeFinset.card := by
      refine Finset.card_bij (s := (Finset.univ : Finset (Fin k))) (t := (pathTree k).edgeFinset)
        (fun (i : Fin k) _ => s((⟨i.val, by omega⟩ : Fin (k + 1)), (⟨i.val + 1, by omega⟩ : Fin (k + 1))))
        ?_ ?_ ?_
      · intro i _
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inl rfl
      · intro a _ b _ hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by simpa using congrArg Fin.val h1)
        · have ha := congrArg Fin.val h1; have hb := congrArg Fin.val h2
          dsimp only at ha hb; omega
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases he with hxy | hyx
          · refine ⟨⟨x.val, by have := y.isLt; omega⟩, Finset.mem_univ _, ?_⟩
            have hx : (⟨x.val, by have := y.isLt; omega⟩ : Fin (k + 1)) = x := Fin.ext rfl
            have hy : (⟨x.val + 1, by have := y.isLt; omega⟩ : Fin (k + 1)) = y := Fin.ext hxy
            rw [hx, hy]
          · refine ⟨⟨y.val, by have := x.isLt; omega⟩, Finset.mem_univ _, ?_⟩
            have hy : (⟨y.val, by have := x.isLt; omega⟩ : Fin (k + 1)) = y := Fin.ext rfl
            have hx : (⟨y.val + 1, by have := x.isLt; omega⟩ : Fin (k + 1)) = x := Fin.ext hyx
            rw [hy, hx, Sym2.eq_swap]
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card, hedge]

lemma pathTree_dist_le (k : ℕ) (a b : Fin (k + 1)) (hab : a.val ≤ b.val) :
    (pathTree k).dist a b ≤ b.val - a.val := by
  have hgo : ∀ (d : ℕ) (x y : Fin (k + 1)), x.val + d = y.val → (pathTree k).dist x y ≤ d := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      rw [this, SimpleGraph.dist_self]
    | succ d ih =>
      intro x y hxy
      let x' : Fin (k + 1) := ⟨x.val + 1, by have := y.isLt; omega⟩
      have hadj : (pathTree k).Adj x x' := Or.inl rfl
      have h1 : (pathTree k).dist x x' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h2 : (pathTree k).dist x' y ≤ d := ih x' y (by dsimp only [x']; omega)
      have htri := (pathTree_isTree k).connected.dist_triangle (u := x) (v := x') (w := y)
      omega
  exact hgo (b.val - a.val) a b (by omega)

/-- For `1 ≤ k ≤ 5`, every graph with at least `n / 2` vertices of degree at least `k`
contains a path of length `k` (immediate consequence of Piguet-Stein Theorem 2). -/
lemma path_of_le_five {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ p : Fin (k + 1) → Fin n, IsPathSeq G p := by
  let r₁ : Fin (k + 1) := ⟨k / 2, by omega⟩
  let r₂ : Fin (k + 1) := ⟨k / 2 + 1, by omega⟩
  have hr12 : (pathTree k).Adj r₁ r₂ := Or.inl rfl
  have hdist : ∀ x : Fin (k + 1), (pathTree k).dist x r₁ ≤ 2 ∨ (pathTree k).dist x r₂ ≤ 2 := by
    intro x
    by_cases hx : x.val ≤ k / 2
    · left
      have h := pathTree_dist_le k x r₁ hx
      dsimp only [r₁] at h ⊢; omega
    · right
      have h := pathTree_dist_le k r₂ x (by dsimp only [r₂]; omega)
      rw [SimpleGraph.dist_comm] at h
      have := x.isLt
      dsimp only [r₂] at h ⊢; omega
  obtain ⟨c⟩ := lks_diam5_of_central_edge hn hk1 G hS (pathTree k) (pathTree_isTree k) r₁ r₂ hr12 hdist
  refine ⟨fun i => c i, c.injective, fun i hi => c.toHom.map_rel' (Or.inl rfl)⟩

/-! ### Section 5: Bazgan-Li-Woźniak (2000) Theorem 4 — Path of length `k` -/

set_option maxHeartbeats 800000 in
/-- Inductive step of Bazgan-Li-Woźniak (2000) Theorem 4: assuming every nonempty graph with
at least half of its vertices of degree `≥ m + 5` contains a path of length `m + 5`,
every nonempty graph with at least half of its vertices of degree `≥ m + 6` contains a path of
length `m + 6`. -/
lemma blw_step (m : ℕ)
    (ih_k : ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => m + 5 ≤ G.degree v).card →
      ∃ p : Fin (m + 6) → Fin n, IsPathSeq G p) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => m + 6 ≤ G.degree v).card →
      ∃ p : Fin (m + 7) → Fin n, IsPathSeq G p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn G _ hS
    classical
    by_contra hno
    let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => m + 6 ≤ G.degree v
    have hL_card : n ≤ 2 * L.card := by convert hS
    let G₀ : SimpleGraph (Fin n) := deleteSS G L
    have hno₀ : ¬ ∃ p : Fin (m + 7) → Fin n, IsPathSeq G₀ p := fun ⟨p, hp⟩ =>
      hno ⟨p, hp.map_le (deleteSS_le G L)⟩
    have hL_eq : (Finset.univ.filter fun v : Fin n => m + 6 ≤ G₀.degree v) = L :=
      deleteSS_high_deg_eq G L rfl
    have hS₀ : n ≤ 2 * (Finset.univ.filter fun v : Fin n => m + 6 ≤ G₀.degree v).card := by
      rw [hL_eq]; exact hL_card
    have hL_deg : ∀ v ∈ L, m + 6 ≤ G₀.degree v := fun v hv => by
      rw [← hL_eq] at hv; exact (Finset.mem_filter.mp hv).2
    have hS_indep : ∀ u v : Fin n, u ∉ L → v ∉ L → ¬ G₀.Adj u v := fun u v => deleteSS_indep G L
    -- 1. G₀ must be connected (otherwise a strictly smaller component satisfies LKS)
    have hconn₀ : G₀.Connected := by
      obtain ⟨m', hm'1, G', inst', hconn', hS', ⟨hcopy⟩⟩ :=
        OMA.R_aist_loebl_komlos_sos_conjecture_R1.lks_reduce_connected hn G₀ hS₀
      have hm'_le : m' ≤ n := by
        have := Fintype.card_le_of_injective hcopy hcopy.injective
        simpa using this
      by_cases hlt : m' < n
      · obtain ⟨p', hp'⟩ := @ih_n m' hlt hm'1 G' inst' hS'
        exact False.elim (hno₀ ⟨fun i => hcopy (p' i), hp'.map_copy hcopy⟩)
      · have hm'_eq : m' = n := by omega
        have hbij : Function.Bijective hcopy :=
          (Fintype.bijective_iff_injective_and_card hcopy).mpr ⟨hcopy.injective, by simp [hm'_eq]⟩
        have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        refine Connected.mk fun x y => ?_
        obtain ⟨x', rfl⟩ := hbij.2 x
        obtain ⟨y', rfl⟩ := hbij.2 y
        exact (hconn' x' y').map hcopy.toHom
    -- 2. n ≥ m + 8 (since n = m + 7 is handled by lks_spanning on pathTree)
    have hn_ge : m + 8 ≤ n := by
      have hk_lt : m + 7 ≤ n := OMA.R_aist_loebl_komlos_sos_conjecture_R1.lks_k_lt_n hn G₀ hS₀
      by_contra hlt
      have heq : n = m + 7 := by omega
      obtain ⟨c⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R1.lks_spanning heq (by omega)
        G₀ hS₀ (pathTree (m + 6)) (pathTree_isTree (m + 6))
      exact hno₀ ⟨fun i => c i, c.injective, fun i hi => c.toHom.map_rel' (Or.inl rfl)⟩
    -- 3. Lemma 5: for every nonempty X ⊆ S, |X| < 2 * |N(X)|
    have hlem5 : ∀ X : Finset (Fin n), X.Nonempty → (∀ x ∈ X, x ∉ L) →
        X.card < 2 * (Finset.univ.filter fun b : Fin n => ∃ x ∈ X, G₀.Adj x b).card := by
      intro X hXne hXS
      let NX : Finset (Fin n) := Finset.univ.filter fun b : Fin n => ∃ x ∈ X, G₀.Adj x b
      by_contra hge
      push Not at hge
      have hNX_sub_L : NX ⊆ L := by
        intro b hb
        rcases (Finset.mem_filter.mp hb).2 with ⟨x, hxX, hxb⟩
        by_contra hbL
        exact hS_indep x b (hXS x hxX) hbL hxb
      let V' : Finset (Fin n) := Finset.univ \ X
      have hL_sub_V' : L ⊆ V' := fun b hb =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hbX => hXS b hbX hb⟩
      have hV'_card : V'.card + X.card = n := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
        simpa [V', Finset.card_univ, Fintype.card_fin] using this
      let m' : ℕ := Fintype.card ↥V'
      have hm'_eq : m' = V'.card := Fintype.card_coe V'
      have hm'_pos : 1 ≤ m' := by
        have hLpos : 1 ≤ L.card := by omega
        have hle : L.card ≤ V'.card := Finset.card_le_card hL_sub_V'
        omega
      have hm'_lt : m' < n := by
        have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
        omega
      let e : ↥V' ≃ Fin m' := Fintype.equivFin ↥V'
      let G₁ : SimpleGraph (Fin m') := (G₀.induce (V' : Set (Fin n))).comap e.symm
      have hdeg_keep : ∀ (b : Fin n) (hb : b ∈ L \ NX),
          m + 6 ≤ G₁.degree (e ⟨b, hL_sub_V' (Finset.mem_sdiff.mp hb).1⟩) := by
        intro b hb
        have hbL : b ∈ L := (Finset.mem_sdiff.mp hb).1
        have hbNX : b ∉ NX := (Finset.mem_sdiff.mp hb).2
        have hdb : m + 6 ≤ (G₀.neighborFinset b).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL_deg b hbL
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hcard_eq : (G₀.neighborFinset b).card ≤ (G₁.neighborFinset (e ⟨b, hL_sub_V' hbL⟩)).card := by
          have hsub_V' : ∀ w ∈ G₀.neighborFinset b, w ∈ V' := by
            intro w hw
            have hbw : G₀.Adj b w := (G₀.mem_neighborFinset b w).mp hw
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwX => hbNX ?_⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, w, hwX, hbw.symm⟩
          refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ V' then e ⟨w, hw⟩ else ⟨0, hm'_pos⟩)
            ?_ ?_
          · intro w hw
            have hw' : w ∈ G₀.neighborFinset b := Finset.mem_coe.mp hw
            have hwV' : w ∈ V' := hsub_V' w hw'
            rw [Finset.mem_coe]
            dsimp only
            rw [dif_pos hwV', SimpleGraph.mem_neighborFinset]
            change G₀.Adj (e.symm (e ⟨b, hL_sub_V' hbL⟩)).1 (e.symm (e ⟨w, hwV'⟩)).1
            rw [e.symm_apply_apply, e.symm_apply_apply]
            exact (G₀.mem_neighborFinset b w).mp hw'
          · intro w₁ hw₁ w₂ hw₂ heq
            have hw1' : w₁ ∈ V' := hsub_V' w₁ (Finset.mem_coe.mp hw₁)
            have hw2' : w₂ ∈ V' := hsub_V' w₂ (Finset.mem_coe.mp hw₂)
            dsimp only at heq
            rw [dif_pos hw1', dif_pos hw2'] at heq
            exact congrArg Subtype.val (e.injective heq)
        omega
      have hL1_ge : (L \ NX).card ≤ (Finset.univ.filter fun u : Fin m' => m + 6 ≤ G₁.degree u).card := by
        refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ V' then e ⟨b, hb⟩ else ⟨0, hm'_pos⟩)
          ?_ ?_
        · intro b hb
          have hb' : b ∈ L \ NX := Finset.mem_coe.mp hb
          have hbV' : b ∈ V' := hL_sub_V' (Finset.mem_sdiff.mp hb').1
          rw [Finset.mem_coe]
          dsimp only
          rw [dif_pos hbV', Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hdeg_keep b hb'⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have hb1' : b₁ ∈ V' := hL_sub_V' (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb₁)).1
          have hb2' : b₂ ∈ V' := hL_sub_V' (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb₂)).1
          dsimp only at heq
          rw [dif_pos hb1', dif_pos hb2'] at heq
          exact congrArg Subtype.val (e.injective heq)
      have hs_LNX := Finset.card_sdiff_add_card_eq_card hNX_sub_L
      have hS₁ : m' ≤ 2 * (Finset.univ.filter fun u : Fin m' => m + 6 ≤ G₁.degree u).card := by
        change 2 * NX.card ≤ X.card at hge
        omega
      obtain ⟨p₁, hp₁⟩ := ih_n m' hm'_lt hm'_pos G₁ hS₁
      refine hno₀ ⟨fun i => (e.symm (p₁ i)).1, ?_, ?_⟩
      · intro a b hab
        exact hp₁.1 (e.symm.injective (Subtype.ext hab))
      · intro i hi
        exact hp₁.2 i hi
    -- 4. Lemma 6a & 6b
    have hlem6a : ∀ p : Fin (m + 6) → Fin n, IsPathSeq G₀ p → p ⟨0, by omega⟩ ∉ L := by
      intro p hp hp0L
      have hdeg : m + 6 ≤ (G₀.neighborFinset (p ⟨0, by omega⟩)).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL_deg _ hp0L
      let img := Finset.univ.image p
      have himg_card : img.card = m + 6 := by
        rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin]
      have hp0_mem : p ⟨0, by omega⟩ ∈ img := Finset.mem_image_of_mem p (Finset.mem_univ _)
      have hsub : img ∩ G₀.neighborFinset (p ⟨0, by omega⟩) ⊆ img.erase (p ⟨0, by omega⟩) := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hzN⟩
        exact Finset.mem_erase.mpr
          ⟨(G₀.ne_of_adj ((G₀.mem_neighborFinset _ z).mp hzN)).symm, hzI⟩
      have hrem_pos : 0 < (G₀.neighborFinset (p ⟨0, by omega⟩) \ img).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hp0_mem, himg_card] at h1
        rw [Finset.card_sdiff]
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem_pos
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvNot⟩
      have hfresh : ∀ i, p i ≠ v := fun i hi => hvNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
      have hadj : G₀.Adj v (p ⟨0, by omega⟩) := ((G₀.mem_neighborFinset _ v).mp hvN).symm
      exact hno₀ ⟨_, hp.cons hfresh hadj⟩
    have hlem6a_end : ∀ p : Fin (m + 6) → Fin n, IsPathSeq G₀ p → p ⟨m + 5, by omega⟩ ∉ L := by
      intro p hp
      have h := hlem6a _ hp.reverse
      simpa using h
    have hlem6b : ∀ p : Fin (m + 5) → Fin n, IsPathSeq G₀ p →
        p ⟨0, by omega⟩ ∈ L → p ⟨m + 4, by omega⟩ ∉ L := by
      intro p hp hp0L hpmL
      have hdeg : m + 6 ≤ (G₀.neighborFinset (p ⟨0, by omega⟩)).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL_deg _ hp0L
      let img := Finset.univ.image p
      have himg_card : img.card = m + 5 := by
        rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin]
      have hrem_pos : 0 < (G₀.neighborFinset (p ⟨0, by omega⟩) \ img).card := by
        have h1 : (img ∩ G₀.neighborFinset (p ⟨0, by omega⟩)).card ≤ img.card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [Finset.card_sdiff]
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem_pos
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvNot⟩
      have hfresh : ∀ i, p i ≠ v := fun i hi => hvNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
      have hadj : G₀.Adj v (p ⟨0, by omega⟩) := ((G₀.mem_neighborFinset _ v).mp hvN).symm
      have hcons := hp.cons hfresh hadj
      have hend := hlem6a_end _ hcons
      refine hend ?_
      dsimp only
      rw [dif_neg (by omega)]
      have heq : (⟨m + 5 - 1, by omega⟩ : Fin (m + 5)) = ⟨m + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [heq]
    -- 5. Lemma 7: no cycle of length m + 6 or m + 5
    have hlem7_k : ∀ c : Fin (m + 6) → Fin n, ¬ IsCycleSeq G₀ c := by
      intro c hc
      let Vc := Finset.univ.image c
      have hVc_card : Vc.card = m + 6 := by
        rw [Finset.card_image_of_injective _ hc.2.1, Finset.card_univ, Fintype.card_fin]
      have hout_pos : 0 < (Finset.univ \ Vc).card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vc)
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hout_pos
      have hv₀_not : v₀ ∉ Vc := (Finset.mem_sdiff.mp hv₀).2
      obtain ⟨r, q, hq, hq0, hqr, hq_out⟩ :=
        exists_first_hit_path hconn₀ Vc ⟨c ⟨0, by omega⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩ v₀
      have hr_pos : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        subst hr0; rw [hq0] at hqr; exact hv₀_not hqr
      rcases Finset.mem_image.mp hqr with ⟨i₀, _, hi₀⟩
      let c' := fun t : Fin (m + 6) => c ⟨(t.val + i₀.val) % (m + 6), Nat.mod_lt _ (by omega)⟩
      have hc' : IsCycleSeq G₀ c' := hc.rotate i₀.val
      have hv_not : ∀ t : Fin (m + 6), c' t ≠ q ⟨r - 1, by omega⟩ := by
        intro t ht
        dsimp only [c'] at ht
        exact hq_out (r - 1) (by omega) (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
      have hadj : G₀.Adj (q ⟨r - 1, by omega⟩) (c' ⟨0, by omega⟩) := by
        have h := hq.2 (r - 1) (by omega)
        have he1 : (⟨r - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hc'0 : c' ⟨0, by omega⟩ = c i₀ := by
          dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
        rw [he1, ← hi₀, ← hc'0] at h
        exact h
      exact hno₀ ⟨_, hc'.toPath.cons hv_not hadj⟩
    have hlem7_km1 : ∀ c : Fin (m + 5) → Fin n, ¬ IsCycleSeq G₀ c := by
      intro c hc
      let Vc := Finset.univ.image c
      by_cases hex : ∃ b ∈ L, b ∉ Vc
      · rcases hex with ⟨b, hbL, hbNot⟩
        obtain ⟨r, q, hq, hq0, hqr, hq_out⟩ :=
          exists_first_hit_path hconn₀ Vc ⟨c ⟨0, by omega⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩ b
        have hr_pos : 1 ≤ r := by
          by_contra h0; have hr0 : r = 0 := by omega
          subst hr0; rw [hq0] at hqr; exact hbNot hqr
        rcases Finset.mem_image.mp hqr with ⟨i₀, _, hi₀⟩
        let c' := fun t : Fin (m + 5) => c ⟨(t.val + i₀.val) % (m + 5), Nat.mod_lt _ (by omega)⟩
        have hc' : IsCycleSeq G₀ c' := hc.rotate i₀.val
        have hc'0 : c' ⟨0, by omega⟩ = c i₀ := by
          dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
        have hdisj : ∀ (i : Fin (r + 1)) (j : Fin (m + 5)), q i = c' j → i.val = r ∧ j.val = 0 := by
          intro i j hij
          by_cases hir : i.val < r
          · exact False.elim (hq_out i.val hir (hij ▸ Finset.mem_image_of_mem c (Finset.mem_univ _)))
          · have hri : i.val = r := by have := i.isLt; omega
            have hqi : q i = c' ⟨0, by omega⟩ := by
              rw [show i = ⟨r, by omega⟩ from Fin.ext hri, ← hi₀, hc'0]
            have hj0 : j = ⟨0, by omega⟩ := hc'.2.1 (hij.symm.trans hqi)
            exact ⟨hri, congrArg Fin.val hj0⟩
        have hjoin : q ⟨r, by omega⟩ = c' ⟨0, by omega⟩ := hi₀.symm.trans hc'0.symm
        have happ := hq.append_disjoint hc'.toPath hjoin hdisj
        have htake := happ.take (m' := m + 5) (by omega)
        have hstart := hlem6a _ htake
        exact hstart (by dsimp only; rw [dif_pos (by omega), hq0]; exact hbL)
      · push Not at hex
        by_cases hconsec : ∃ i : Fin (m + 5), c i ∈ L ∧
            c ⟨(i.val + 1) % (m + 5), Nat.mod_lt _ (by omega)⟩ ∈ L
        · rcases hconsec with ⟨i, hiL, hi1L⟩
          let c' := fun t : Fin (m + 5) =>
            c ⟨(t.val + (i.val + 1)) % (m + 5), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hc.rotate (i.val + 1)
          have h0L : c' ⟨0, by omega⟩ ∈ L := by
            dsimp only [c']; simpa only [zero_add] using hi1L
          have hendL : c' ⟨m + 4, by omega⟩ ∈ L := by
            dsimp only [c']
            have hmod : (m + 4 + (i.val + 1)) % (m + 5) = i.val := by
              have : m + 4 + (i.val + 1) = i.val + (m + 5) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            have he : (⟨(m + 4 + (i.val + 1)) % (m + 5), Nat.mod_lt _ (by omega)⟩ : Fin (m + 5)) = i :=
              Fin.ext hmod
            rwa [he]
          exact hlem6b _ hc'.toPath h0L hendL
        · push Not at hconsec
          let IL := Finset.univ.filter fun i : Fin (m + 5) => c i ∈ L
          have hL_eq_IL : L.card = IL.card := by
            refine Finset.card_bij (fun b hb => (Finset.mem_image.mp (hex b hb)).choose) ?_ ?_ ?_
            · intro b hb
              have hspec := (Finset.mem_image.mp (hex b hb)).choose_spec
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hb⟩
            · intro b₁ hb₁ b₂ hb₂ heq
              have h1 := (Finset.mem_image.mp (hex b₁ hb₁)).choose_spec.2
              have h2 := (Finset.mem_image.mp (hex b₂ hb₂)).choose_spec.2
              rw [← h1, heq, h2]
            · intro i hi
              have hiL : c i ∈ L := (Finset.mem_filter.mp hi).2
              refine ⟨c i, hiL, ?_⟩
              have hspec := (Finset.mem_image.mp (hex (c i) hiL)).choose_spec.2
              exact hc.2.1 hspec
          have hle_compl : IL.card ≤ (Finset.univ \ IL).card := by
            refine Finset.card_le_card_of_injOn
              (fun i : Fin (m + 5) => (⟨(i.val + 1) % (m + 5), Nat.mod_lt _ (by omega)⟩ : Fin (m + 5)))
              ?_ ?_
            · intro i hi
              have hiL : c i ∈ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
              rw [Finset.mem_coe, Finset.mem_sdiff]
              refine ⟨Finset.mem_univ _, fun hm => hconsec i hiL (Finset.mem_filter.mp hm).2⟩
            · intro a _ b _ hab
              exact Fin.ext (mod_add_cancel a.isLt b.isLt (congrArg Fin.val hab))
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ IL)
          rw [Finset.card_univ, Fintype.card_fin] at hs
          omega
    -- 6. Lemma 8: no cycle of length m + 4
    have hlem8 : ∀ c : Fin (m + 4) → Fin n, ¬ IsCycleSeq G₀ c := by
      intro c_init hc_init
      let cnt : (Fin (m + 4) → Fin n) → ℕ := fun c => (Finset.univ.filter fun i : Fin (m + 4) => c i ∈ L).card
      let S_cnt : Finset ℕ := (Finset.range (m + 5)).filter fun r =>
        ∃ c : Fin (m + 4) → Fin n, IsCycleSeq G₀ c ∧ cnt c = r
      have hS_ne : S_cnt.Nonempty := by
        refine ⟨cnt c_init, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, c_init, hc_init, rfl⟩⟩
        have hle : cnt c_init ≤ (Finset.univ : Finset (Fin (m + 4))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      let r_max := S_cnt.max' hS_ne
      obtain ⟨c, hc, hcnt_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_cnt hS_ne)).2
      have hmax : ∀ c' : Fin (m + 4) → Fin n, IsCycleSeq G₀ c' → cnt c' ≤ cnt c := by
        intro c' hc'
        rw [hcnt_eq]
        refine Finset.le_max' S_cnt (cnt c') (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, c', hc', rfl⟩)
        have hle : cnt c' ≤ (Finset.univ : Finset (Fin (m + 4))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      let Vc := Finset.univ.image c
      have hVc_card : Vc.card = m + 4 := by
        rw [Finset.card_image_of_injective _ hc.2.1, Finset.card_univ, Fintype.card_fin]
      by_cases hex : ∃ b ∈ L, b ∉ Vc
      · -- Case 1: exists b ∈ L outside C
        rcases hex with ⟨b, hbL, hbNot⟩
        -- b must have a neighbor on C (shortest path to C has length 1)
        have hb_hit : ∃ i₀ : Fin (m + 4), G₀.Adj b (c i₀) := by
          obtain ⟨r, q, hq, hq0, hqr, hq_out⟩ :=
            exists_first_hit_path hconn₀ Vc ⟨c ⟨0, by omega⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩ b
          have hr_pos : 1 ≤ r := by
            by_contra h0; have hr0 : r = 0 := by omega
            subst hr0; rw [hq0] at hqr; exact hbNot hqr
          rcases Finset.mem_image.mp hqr with ⟨i₀, _, hi₀⟩
          by_cases hr1 : r = 1
          · refine ⟨i₀, ?_⟩
            have h := hq.2 0 (by omega)
            have h1 : (⟨0 + 1, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hq0, h1, ← hi₀] at h
            exact h
          · let c' := fun t : Fin (m + 4) => c ⟨(t.val + i₀.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
            have hc' : IsCycleSeq G₀ c' := hc.rotate i₀.val
            have hc'0 : c' ⟨0, by omega⟩ = c i₀ := by
              dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
            have hdisj : ∀ (i : Fin (r + 1)) (j : Fin (m + 4)), q i = c' j → i.val = r ∧ j.val = 0 := by
              intro i j hij
              by_cases hir : i.val < r
              · exact False.elim (hq_out i.val hir (hij ▸ Finset.mem_image_of_mem c (Finset.mem_univ _)))
              · have hri : i.val = r := by have := i.isLt; omega
                have hqi : q i = c' ⟨0, by omega⟩ := by
                  rw [show i = ⟨r, by omega⟩ from Fin.ext hri, ← hi₀, hc'0]
                exact ⟨hri, congrArg Fin.val (hc'.2.1 (hij.symm.trans hqi))⟩
            have happ := hq.append_disjoint hc'.toPath (hi₀.symm.trans hc'0.symm) hdisj
            have htake := happ.take (m' := m + 5) (by omega)
            have hstart := hlem6a _ htake
            exact False.elim (hstart (by dsimp only; rw [dif_pos (by omega), hq0]; exact hbL))
        obtain ⟨i₀, hi₀_adj⟩ := hb_hit
        -- Properties of every neighbor c i of b on C
        have hnb_prev_S : ∀ i : Fin (m + 4), G₀.Adj b (c i) →
            c ⟨(i.val + (m + 3)) % (m + 4), Nat.mod_lt _ (by omega)⟩ ∉ L := by
          intro i hbi hprevL
          let c' := fun t : Fin (m + 4) => c ⟨(t.val + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hc.rotate i.val
          have hb_not' : ∀ t, c' t ≠ b := fun t ht => hbNot (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          have hadj0 : G₀.Adj b (c' ⟨0, by omega⟩) := by
            have he : c' ⟨0, by omega⟩ = c i := by
              dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
            rwa [he]
          have hcons := hc'.toPath.cons hb_not' hadj0
          have hendL : (if h : m + 4 = 0 then b else c' ⟨m + 4 - 1, by omega⟩) ∈ L := by
            simp only [show m + 4 ≠ 0 by omega, ↓reduceDIte, c']
            have hmod : (m + 4 - 1 + i.val) % (m + 4) = (i.val + (m + 3)) % (m + 4) := by congr 1; omega
            have he : (⟨(m + 4 - 1 + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
                ⟨(i.val + (m + 3)) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
            rwa [he]
          exact hlem6b _ hcons (by simpa using hbL) hendL
        have hnb_next_S : ∀ i : Fin (m + 4), G₀.Adj b (c i) →
            c ⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ ∉ L := by
          intro i hbi hnextL
          let cr := fun t : Fin (m + 4) => c ⟨m + 3 - t.val, by omega⟩
          have hcr : IsCycleSeq G₀ cr := hc.reverse
          let j : Fin (m + 4) := ⟨m + 3 - i.val, by omega⟩
          let c' := fun t : Fin (m + 4) => cr ⟨(t.val + j.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hcr.rotate j.val
          have hb_not' : ∀ t, c' t ≠ b := fun t ht => hbNot (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          have hadj0 : G₀.Adj b (c' ⟨0, by omega⟩) := by
            have he : c' ⟨0, by omega⟩ = c i := by
              dsimp only [c', cr, j]
              congr 1; exact Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
            rwa [he]
          have hcons := hc'.toPath.cons hb_not' hadj0
          have hendL : (if h : m + 4 = 0 then b else c' ⟨m + 4 - 1, by omega⟩) ∈ L := by
            simp only [show m + 4 ≠ 0 by omega, ↓reduceDIte, c', cr, j]
            have hval : m + 3 - (m + 4 - 1 + (m + 3 - i.val)) % (m + 4) = (i.val + 1) % (m + 4) := by
              by_cases hi_last : i.val = m + 3
              · rw [hi_last]
                have a1 : m + 4 - 1 + (m + 3 - (m + 3)) = m + 3 := by omega
                have a2 : m + 3 + 1 = m + 4 := by omega
                rw [a1, a2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
              · have a1 : m + 4 - 1 + (m + 3 - i.val) = (m + 2 - i.val) + (m + 4) := by omega
                rw [a1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have he : (⟨m + 3 - (m + 4 - 1 + (m + 3 - i.val)) % (m + 4), by omega⟩ : Fin (m + 4)) =
                ⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext hval
            rwa [he]
          exact hlem6b _ hcons (by simpa using hbL) hendL
        have hnb_in_L : ∀ i : Fin (m + 4), G₀.Adj b (c i) → c i ∈ L := by
          intro i hbi
          by_contra hiS
          exact hS_indep _ _ hiS (hnb_next_S i hbi) (hc.2.2 i.val i.isLt)
        have hnb_not2 : ∀ i : Fin (m + 4), G₀.Adj b (c i) →
            ¬ G₀.Adj b (c ⟨(i.val + 2) % (m + 4), Nat.mod_lt _ (by omega)⟩) := by
          intro i hbi hbi2
          let c' := fun t : Fin (m + 4) => c ⟨(t.val + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hc.rotate i.val
          have hb_not' : ∀ t, c' t ≠ b := fun t ht => hbNot (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          have h0 : G₀.Adj b (c' ⟨0, by omega⟩) := by
            dsimp only [c']; have he : (⟨(0 + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) = i :=
              Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
            rwa [he]
          have h2 : G₀.Adj b (c' ⟨2, by omega⟩) := by
            dsimp only [c']; have he : (⟨(2 + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
                ⟨(i.val + 2) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; congr 1; omega)
            rwa [he]
          let c'' : Fin (m + 4) → Fin n := fun t => if t.val = 1 then b else c' t
          have hc'' : IsCycleSeq G₀ c'' := hc'.replace_one (by omega) hb_not' h0 h2
          -- Compare cnt c'' = cnt c' + 1 = cnt c + 1
          have hcnt_rot : cnt c' = cnt c := by
            refine Finset.card_bij
              (fun t _ => (⟨(t.val + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4))) ?_ ?_ ?_
            · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
            · intro a _ d _ had; exact Fin.ext (mod_add_cancel a.isLt d.isLt (congrArg Fin.val had))
            · intro j hj
              let t : Fin (m + 4) := ⟨(j.val + (m + 4 - i.val)) % (m + 4), Nat.mod_lt _ (by omega)⟩
              have hmod : (t.val + i.val) % (m + 4) = j.val := by
                dsimp only [t]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have heq : j.val + (m + 4 - i.val) + i.val = j.val + (m + 4) := by have := i.isLt; omega
                rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
              have he : (⟨(t.val + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) = j :=
                Fin.ext hmod
              refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
              dsimp only [c']; rw [he]; exact (Finset.mem_filter.mp hj).2
          have hc'1_notL : c' ⟨1, by omega⟩ ∉ L := by
            dsimp only [c']
            have he : (⟨(1 + i.val) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
                ⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; congr 1; omega)
            rw [he]; exact hnb_next_S i hbi
          have hcnt_inc : cnt c'' = cnt c' + 1 := by
            dsimp only [cnt]
            have hset : (Finset.univ.filter fun t : Fin (m + 4) => c'' t ∈ L) =
                insert ⟨1, by omega⟩ (Finset.univ.filter fun t : Fin (m + 4) => c' t ∈ L) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, c'']
              by_cases ht1 : t.val = 1
              · have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht1
                simp only [↓reduceIte, ht_eq, hbL, true_or]
              · have ht_ne : t ≠ ⟨1, by omega⟩ := fun h => ht1 (congrArg Fin.val h)
                simp only [if_neg ht1, ht_ne, false_or]
            rw [hset, Finset.card_insert_of_notMem]
            intro hm; exact hc'1_notL (Finset.mem_filter.mp hm).2
          have hle := hmax c'' hc''
          omega
        have hnb_not3 : ∀ i : Fin (m + 4), G₀.Adj b (c i) →
            ¬ G₀.Adj b (c ⟨(i.val + 3) % (m + 4), Nat.mod_lt _ (by omega)⟩) := by
          intro i hbi hbi3
          have h1S : c ⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ ∉ L := hnb_next_S i hbi
          have h2S : c ⟨(i.val + 2) % (m + 4), Nat.mod_lt _ (by omega)⟩ ∉ L := by
            have h := hnb_prev_S ⟨(i.val + 3) % (m + 4), Nat.mod_lt _ (by omega)⟩ hbi3
            have hmod : ((i.val + 3) % (m + 4) + (m + 3)) % (m + 4) = (i.val + 2) % (m + 4) := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : i.val + 3 + (m + 3) = (i.val + 2) + (m + 4) := by omega
              rw [this, Nat.add_mod_right]
            have he : (⟨((i.val + 3) % (m + 4) + (m + 3)) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
                ⟨(i.val + 2) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
            rwa [he] at h
          have hadj12 : G₀.Adj (c ⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩)
              (c ⟨(i.val + 2) % (m + 4), Nat.mod_lt _ (by omega)⟩) := by
            have h := hc.2.2 ((i.val + 1) % (m + 4)) (Nat.mod_lt _ (by omega))
            have hmod : ((i.val + 1) % (m + 4) + 1) % (m + 4) = (i.val + 2) % (m + 4) := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have he : (⟨((i.val + 1) % (m + 4) + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
                ⟨(i.val + 2) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
            rwa [he] at h
          exact hS_indep _ _ h1S h2S hadj12
        -- 4-spacing bound: 4 * |N(b) ∩ Vc| ≤ m + 4
        let Inb : Finset (Fin (m + 4)) := Finset.univ.filter fun i => G₀.Adj b (c i)
        have h4space : 4 * Inb.card ≤ m + 4 := by
          have hinj : Set.InjOn
              (fun p : Fin (m + 4) × ℕ => (⟨(p.1.val + p.2) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)))
              ((Inb ×ˢ Finset.range 4 : Finset (Fin (m + 4) × ℕ)) : Set (Fin (m + 4) × ℕ)) := by
            intro p hp q hq hpq
            rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hp1, hp2⟩
            rcases Finset.mem_product.mp (Finset.mem_coe.mp hq) with ⟨hq1, hq2⟩
            have hp_adj : G₀.Adj b (c p.1) := (Finset.mem_filter.mp hp1).2
            have hq_adj : G₀.Adj b (c q.1) := (Finset.mem_filter.mp hq1).2
            have hp2_lt : p.2 < 4 := Finset.mem_range.mp hp2
            have hq2_lt : q.2 < 4 := Finset.mem_range.mp hq2
            have hmod := congrArg Fin.val hpq
            dsimp only at hmod
            by_cases hle : p.2 ≤ q.2
            · by_cases heq : p.2 = q.2
              · rw [heq] at hmod
                exact Prod.ext (Fin.ext (mod_add_cancel p.1.isLt q.1.isLt hmod)) heq
              · let d := q.2 - p.2
                have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
                have hshift : p.1 = ⟨(q.1.val + d) % (m + 4), Nat.mod_lt _ (by omega)⟩ := by
                  refine Fin.ext (mod_add_cancel p.1.isLt (Nat.mod_lt _ (by omega)) (r := p.2) ?_)
                  dsimp only
                  rw [hmod]
                  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  congr 1; dsimp only [d]; omega
                rw [hshift] at hp_adj
                rcases hd with hd1 | hd2 | hd3
                · rw [hd1] at hp_adj; exact False.elim (hnb_next_S q.1 hq_adj (hnb_in_L _ hp_adj))
                · rw [hd2] at hp_adj; exact False.elim (hnb_not2 q.1 hq_adj hp_adj)
                · rw [hd3] at hp_adj; exact False.elim (hnb_not3 q.1 hq_adj hp_adj)
            · let d := p.2 - q.2
              have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
              have hshift : q.1 = ⟨(p.1.val + d) % (m + 4), Nat.mod_lt _ (by omega)⟩ := by
                refine Fin.ext (mod_add_cancel q.1.isLt (Nat.mod_lt _ (by omega)) (r := q.2) ?_)
                dsimp only
                rw [← hmod]
                conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1; dsimp only [d]; omega
              rw [hshift] at hq_adj
              rcases hd with hd1 | hd2 | hd3
              · rw [hd1] at hq_adj; exact False.elim (hnb_next_S p.1 hp_adj (hnb_in_L _ hq_adj))
              · rw [hd2] at hq_adj; exact False.elim (hnb_not2 p.1 hp_adj hq_adj)
              · rw [hd3] at hq_adj; exact False.elim (hnb_not3 p.1 hp_adj hq_adj)
          have hcard := Finset.card_le_card_of_injOn (s := Inb ×ˢ Finset.range 4) (t := Finset.univ)
            _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
          rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        -- External neighbors Y = N(b) \ Vc have |Y| ≥ 2 and Y ⊆ S
        let Y : Finset (Fin n) := G₀.neighborFinset b \ Vc
        have hInb_eq : (G₀.neighborFinset b ∩ Vc).card = Inb.card := by
          symm
          refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_inter.mpr ⟨(G₀.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hi).2,
              Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
          · intro a _ d _ had; exact hc.2.1 had
          · intro v hv
            rcases Finset.mem_inter.mp hv with ⟨hvN, hvVc⟩
            rcases Finset.mem_image.mp hvVc with ⟨i, _, rfl⟩
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (G₀.mem_neighborFinset b _).mp hvN⟩, rfl⟩
        have hY_ge2 : 2 ≤ Y.card := by
          have hdeg : m + 6 ≤ (G₀.neighborFinset b).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL_deg b hbL
          have hs := Finset.card_sdiff (s := Vc) (t := G₀.neighborFinset b)
          rw [Finset.inter_comm, hInb_eq] at hs
          dsimp only [Y]; omega
        -- Helper: rotate c by any j to get path of length m + 3 starting at c j
        have hY_S : ∀ y ∈ Y, y ∉ L := by
          intro y hy hyL
          rcases Finset.mem_sdiff.mp hy with ⟨hyN, hyNot⟩
          have hby : G₀.Adj b y := (G₀.mem_neighborFinset b y).mp hyN
          let c' := fun t : Fin (m + 4) => c ⟨(t.val + i₀.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hc.rotate i₀.val
          have hb_not' : ∀ t, c' t ≠ b := fun t ht => hbNot (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          have hc'0 : c' ⟨0, by omega⟩ = c i₀ := by
            dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
          let p1 := fun i : Fin (m + 5) => if h : i.val = 0 then b else c' ⟨i.val - 1, by omega⟩
          have hp1 : IsPathSeq G₀ p1 := hc'.toPath.cons hb_not' (hc'0.symm ▸ hi₀_adj)
          have hy_not1 : ∀ i, p1 i ≠ y := by
            intro i hi
            by_cases hi0 : i.val = 0
            · simp only [p1, dif_pos hi0] at hi; exact G₀.ne_of_adj hby hi
            · simp only [p1, dif_neg hi0] at hi
              exact hyNot (hi ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          have hp2 := hp1.cons hy_not1 (by simpa [p1] using hby.symm)
          exact hlem6a _ hp2 (by simpa using hyL)
        -- Apply Lemma 5 to Y: ∃ s ∈ Y with a neighbor v ≠ b
        have hNY_ge2 : 2 ≤ (Finset.univ.filter fun v : Fin n => ∃ s ∈ Y, G₀.Adj s v).card := by
          have h := hlem5 Y (Finset.card_pos.mp (by omega)) hY_S
          omega
        let NY := Finset.univ.filter fun v : Fin n => ∃ s ∈ Y, G₀.Adj s v
        have hNY_erase_pos : 0 < (NY.erase b).card := by
          have := Finset.pred_card_le_card_erase (a := b) (s := NY)
          change 2 ≤ NY.card at hNY_ge2
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hNY_erase_pos
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        rcases (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2 with ⟨s, hsY, hsv⟩
        rcases Finset.mem_sdiff.mp hsY with ⟨hsN, hsNot⟩
        have hbs : G₀.Adj b s := (G₀.mem_neighborFinset b s).mp hsN
        by_cases hvVc : v ∈ Vc
        · rcases Finset.mem_image.mp hvVc with ⟨j, _, rfl⟩
          let c' := fun t : Fin (m + 4) => c ⟨(t.val + j.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hc.rotate j.val
          have hc'0 : c' ⟨0, by omega⟩ = c j := by
            dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
          have hs_not' : ∀ t, c' t ≠ s := fun t ht => hsNot (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          let p1 := fun i : Fin (m + 5) => if h : i.val = 0 then s else c' ⟨i.val - 1, by omega⟩
          have hp1 : IsPathSeq G₀ p1 := hc'.toPath.cons hs_not' (hc'0.symm ▸ hsv)
          have hb_not1 : ∀ i, p1 i ≠ b := by
            intro i hi
            by_cases hi0 : i.val = 0
            · simp only [p1, dif_pos hi0] at hi; exact G₀.ne_of_adj hbs hi.symm
            · simp only [p1, dif_neg hi0] at hi
              exact hbNot (hi ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          exact hlem6a _ (hp1.cons hb_not1 (by simpa [p1] using hbs)) (by simpa using hbL)
        · -- v ∉ Vc: build path v - s - b - c i₀ - ... of length m + 6!
          let c' := fun t : Fin (m + 4) => c ⟨(t.val + i₀.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hc.rotate i₀.val
          have hc'0 : c' ⟨0, by omega⟩ = c i₀ := by
            dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
          have hb_not' : ∀ t, c' t ≠ b := fun t ht => hbNot (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          let p1 := fun i : Fin (m + 5) => if h : i.val = 0 then b else c' ⟨i.val - 1, by omega⟩
          have hp1 : IsPathSeq G₀ p1 := hc'.toPath.cons hb_not' (hc'0.symm ▸ hi₀_adj)
          have hs_not1 : ∀ i, p1 i ≠ s := by
            intro i hi
            by_cases hi0 : i.val = 0
            · simp only [p1, dif_pos hi0] at hi; exact G₀.ne_of_adj hbs hi
            · simp only [p1, dif_neg hi0] at hi
              exact hsNot (hi ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          let p2 := fun i : Fin (m + 6) => if h : i.val = 0 then s else p1 ⟨i.val - 1, by omega⟩
          have hp2 : IsPathSeq G₀ p2 := hp1.cons hs_not1 (by simpa [p1] using hbs.symm)
          have hv_not2 : ∀ i, p2 i ≠ v := by
            intro i hi
            by_cases hi0 : i.val = 0
            · simp only [p2, dif_pos hi0] at hi; exact G₀.ne_of_adj hsv hi
            · simp only [p2, dif_neg hi0] at hi
              by_cases hi1 : i.val - 1 = 0
              · simp only [p1, dif_pos hi1] at hi; exact hvb hi.symm
              · simp only [p1, dif_neg hi1] at hi
                exact hvVc (hi ▸ Finset.mem_image_of_mem c (Finset.mem_univ _))
          exact hno₀ ⟨_, hp2.cons hv_not2 (by simpa [p2] using hsv.symm)⟩
      · -- Case 2: L ⊆ Vc
        push Not at hex
        let IL := Finset.univ.filter fun i : Fin (m + 4) => c i ∈ L
        let IS := Finset.univ.filter fun i : Fin (m + 4) => c i ∉ L
        let IA := Finset.univ.filter fun i : Fin (m + 4) =>
          c i ∈ L ∧ c ⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ ∈ L
        have hL_eq_IL : L.card = IL.card := by
          refine Finset.card_bij (fun b hb => (Finset.mem_image.mp (hex b hb)).choose) ?_ ?_ ?_
          · intro b hb
            have hspec := (Finset.mem_image.mp (hex b hb)).choose_spec
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hb⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            have h1 := (Finset.mem_image.mp (hex b₁ hb₁)).choose_spec.2
            have h2 := (Finset.mem_image.mp (hex b₂ hb₂)).choose_spec.2
            rw [← h1, heq, h2]
          · intro i hi
            have hiL : c i ∈ L := (Finset.mem_filter.mp hi).2
            exact ⟨c i, hiL, hc.2.1 (Finset.mem_image.mp (hex (c i) hiL)).choose_spec.2⟩
        have hIL_IS : IL.card + IS.card = m + 4 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 4))))
            (p := fun i => c i ∈ L)
          simpa [IL, IS, Finset.card_univ, Fintype.card_fin] using this
        have hIA_sub : IA ⊆ IL := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
        have hIL_sdiff_IA : (IL \ IA).card = IS.card := by
          refine Finset.card_bij
            (fun i _ => (⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4))) ?_ ?_ ?_
          · intro i hi
            rcases Finset.mem_sdiff.mp hi with ⟨hiIL, hiNotIA⟩
            have hiL : c i ∈ L := (Finset.mem_filter.mp hiIL).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hnextL => hiNotIA ?_⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiL, hnextL⟩
          · intro a _ b _ hab; exact Fin.ext (mod_add_cancel a.isLt b.isLt (congrArg Fin.val hab))
          · intro j hj
            have hjS : c j ∉ L := (Finset.mem_filter.mp hj).2
            let i : Fin (m + 4) := ⟨(j.val + (m + 3)) % (m + 4), Nat.mod_lt _ (by omega)⟩
            have hmod : (i.val + 1) % (m + 4) = j.val := by
              dsimp only [i]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : j.val + (m + 3) + 1 = j.val + (m + 4) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            have he : (⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) = j := Fin.ext hmod
            have hiL : c i ∈ L := by
              by_contra hiS
              have hadj := hc.2.2 i.val i.isLt
              rw [he] at hadj
              exact hS_indep _ _ hiS hjS hadj
            refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiL⟩, fun hIA => ?_⟩, he⟩
            have hnextL := (Finset.mem_filter.mp hIA).2.2
            rw [he] at hnextL; exact hjS hnextL
        have hIA_eq : IA.card + IS.card = L.card := by
          have hs := Finset.card_sdiff_add_card_eq_card hIA_sub
          omega
        -- External neighborhoods Ntilde(i) for i ∈ IA are pairwise disjoint and each ≥ 3
        let Nout : Fin (m + 4) → Finset (Fin n) := fun i => G₀.neighborFinset (c i) \ Vc
        have hNout_ge3 : ∀ i ∈ IA, 3 ≤ (Nout i).card := by
          intro i hi
          have hiL : c i ∈ L := (Finset.mem_filter.mp hi).2.1
          have hdeg : m + 6 ≤ (G₀.neighborFinset (c i)).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL_deg _ hiL
          have hci_mem : c i ∈ Vc := Finset.mem_image_of_mem c (Finset.mem_univ i)
          have hsub : Vc ∩ G₀.neighborFinset (c i) ⊆ Vc.erase (c i) := by
            intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzVc, hzN⟩
            exact Finset.mem_erase.mpr
              ⟨(G₀.ne_of_adj ((G₀.mem_neighborFinset _ z).mp hzN)).symm, hzVc⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hci_mem, hVc_card] at h1
          dsimp only [Nout]; rw [Finset.card_sdiff]; omega
        have hNout_disj : (IA : Set (Fin (m + 4))).PairwiseDisjoint Nout := by
          intro i₁ hi₁ i₂ hi₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          rcases Finset.mem_sdiff.mp hs1 with ⟨hs1N, hsNot⟩
          rcases Finset.mem_sdiff.mp hs2 with ⟨hs2N, _⟩
          have hs_notc : ∀ t, c t ≠ s := fun t ht => hsNot (ht ▸ Finset.mem_image_of_mem c (Finset.mem_univ t))
          let c' := fun t : Fin (m + 4) => c ⟨(t.val + i₁.val) % (m + 4), Nat.mod_lt _ (by omega)⟩
          have hc' : IsCycleSeq G₀ c' := hc.rotate i₁.val
          let j : ℕ := (i₂.val + (m + 4 - i₁.val)) % (m + 4)
          have hj_lt : j < m + 4 := Nat.mod_lt _ (by omega)
          have hj_pos : 1 ≤ j := by
            by_contra h0
            have hj0 : j = 0 := by omega
            have hmod : (i₂.val + (m + 4 - i₁.val)) % (m + 4) = (i₁.val + (m + 4 - i₁.val)) % (m + 4) := by
              have : i₁.val + (m + 4 - i₁.val) = m + 4 := by have := i₁.isLt; omega
              dsimp only [j] at hj0
              rw [this, Nat.mod_self]; exact hj0
            exact hne (Fin.ext (mod_add_cancel i₂.isLt i₁.isLt hmod)).symm
          have hc'0 : c' ⟨0, by omega⟩ = c i₁ := by
            dsimp only [c']; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₁.isLt])
          have hc'j : c' ⟨j, hj_lt⟩ = c i₂ := by
            dsimp only [c', j]; congr 1; apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : i₂.val + (m + 4 - i₁.val) + i₁.val = i₂.val + (m + 4) := by have := i₁.isLt; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₂.isLt]
          have hs_not' : ∀ t, c' t ≠ s := fun t => hs_notc _
          obtain ⟨p, hp, hp0, hpm⟩ := fig1_path hc' hj_pos hj_lt hs_not'
            (hc'0.symm ▸ ((G₀.mem_neighborFinset _ s).mp hs1N).symm)
            (hc'j.symm ▸ ((G₀.mem_neighborFinset _ s).mp hs2N).symm)
          have hp0L : p ⟨0, by omega⟩ ∈ L := by
            rw [hp0]; dsimp only [c']
            have he : (⟨(1 + i₁.val) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
                ⟨(i₁.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; congr 1; omega)
            rw [he]; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2.2
          have hpmL : p ⟨m + 4, by omega⟩ ∈ L := by
            rw [hpm]; dsimp only [c', j]
            have hmod : ((i₂.val + (m + 4 - i₁.val)) % (m + 4) + 1) % (m + 4) =
                (i₂.val + 1 + (m + 4 - i₁.val)) % (m + 4) := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            have hmod2 : (((i₂.val + (m + 4 - i₁.val)) % (m + 4) + 1) % (m + 4) + i₁.val) % (m + 4) =
                (i₂.val + 1) % (m + 4) := by
              rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : i₂.val + 1 + (m + 4 - i₁.val) + i₁.val = (i₂.val + 1) + (m + 4) := by have := i₁.isLt; omega
              rw [this, Nat.add_mod_right]
            have he : (⟨(((i₂.val + (m + 4 - i₁.val)) % (m + 4) + 1) % (m + 4) + i₁.val) % (m + 4),
                Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
                ⟨(i₂.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod2
            rw [he]; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2.2
          exact hlem6b p hp hp0L hpmL
        have hbi_sub : IA.biUnion Nout ⊆ Finset.univ \ Vc := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hvi).2⟩
        have h3IA_le : 3 * IA.card ≤ (Finset.univ \ Vc).card := by
          calc
            3 * IA.card = ∑ _i ∈ IA, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ IA, (Nout i).card := Finset.sum_le_sum hNout_ge3
            _ = (IA.biUnion Nout).card := (Finset.card_biUnion hNout_disj).symm
            _ ≤ (Finset.univ \ Vc).card := Finset.card_le_card hbi_sub
        have hs_Vc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vc)
        rw [Finset.card_univ, Fintype.card_fin] at hs_Vc
        omega
    -- 7. Final step of Theorem 4: extract path P of length m + 3 with both endpoints in L
    have hS_prev : n ≤ 2 * (Finset.univ.filter fun v : Fin n => m + 5 ≤ G₀.degree v).card := by
      have hsub : L ⊆ Finset.univ.filter fun v : Fin n => m + 5 ≤ G₀.degree v := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by have := hL_deg v hv; omega⟩
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨y, hy⟩ := ih_k n hn G₀ hS_prev
    have hy0S : y ⟨0, by omega⟩ ∉ L := hlem6a y hy
    have hymS : y ⟨m + 5, by omega⟩ ∉ L := hlem6a_end y hy
    have hb1L : y ⟨1, by omega⟩ ∈ L := by
      by_contra h; exact hS_indep _ _ hy0S h (hy.2 0 (by omega))
    have hb2L : y ⟨m + 4, by omega⟩ ∈ L := by
      by_contra h; exact hS_indep _ _ h hymS (hy.2 (m + 4) (by omega))
    let p : Fin (m + 4) → Fin n := fun i => y ⟨i.val + 1, by omega⟩
    have hp : IsPathSeq G₀ p := by
      refine ⟨fun a b hab => Fin.ext (by have := congrArg Fin.val (hy.1 hab); dsimp only at this; omega),
        fun i hi => hy.2 (i + 1) (by omega)⟩
    let b₁ : Fin n := p ⟨0, by omega⟩
    let b₂ : Fin n := p ⟨m + 3, by omega⟩
    have hb1_inL : b₁ ∈ L := hb1L
    have hb2_inL : b₂ ∈ L := hb2L
    let VP : Finset (Fin n) := Finset.univ.image p
    have hVP_card : VP.card = m + 4 := by
      rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin]
    let W₁ : Finset (Fin n) := G₀.neighborFinset b₁ \ VP
    let W₂ : Finset (Fin n) := G₀.neighborFinset b₂ \ VP
    -- W₁, W₂ ⊆ S
    have hW1_S : ∀ v ∈ W₁, v ∉ L := by
      intro v hv hvL
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvNot⟩
      have hfresh : ∀ i, p i ≠ v := fun i hi => hvNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
      have hcons := hp.cons hfresh ((G₀.mem_neighborFinset b₁ v).mp hvN).symm
      exact hlem6b _ hcons (by simpa using hvL) (by simpa [b₂] using hb2_inL)
    have hW2_S : ∀ w ∈ W₂, w ∉ L := by
      intro w hw hwL
      rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNot⟩
      let pr := fun i : Fin (m + 4) => p ⟨m + 3 - i.val, by omega⟩
      have hpr : IsPathSeq G₀ pr := hp.reverse
      have hfresh : ∀ i, pr i ≠ w := fun i hi => hwNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
      have hcons := hpr.cons hfresh (by simpa [pr, b₂] using ((G₀.mem_neighborFinset b₂ w).mp hwN).symm)
      exact hlem6b _ hcons (by simpa using hwL) (by simpa [pr, b₁] using hb1_inL)
    -- W₁ ∩ W₂ = ∅ (else cycle of length m + 5 contradicting hlem7_km1)
    have hW12_disj : Disjoint W₁ W₂ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_sdiff.mp hw1 with ⟨hw1N, hwNot⟩
      rcases Finset.mem_sdiff.mp hw2 with ⟨hw2N, _⟩
      let cyc : Fin (m + 5) → Fin n := fun t => if h : t.val < m + 4 then p ⟨t.val, h⟩ else w
      have hcyc : IsCycleSeq G₀ cyc := by
        refine ⟨by omega, ?_, ?_⟩
        · intro a b hab
          have ha_lt := a.isLt; have hb_lt := b.isLt
          by_cases ha : a.val < m + 4 <;> by_cases hb : b.val < m + 4
          · simp only [cyc, dif_pos ha, dif_pos hb] at hab
            have h := congrArg Fin.val (hp.1 hab)
            dsimp only at h
            exact Fin.ext h
          · simp only [cyc, dif_pos ha, dif_neg hb] at hab
            exact False.elim (hwNot (hab ▸ Finset.mem_image_of_mem p (Finset.mem_univ _)))
          · simp only [cyc, dif_neg ha, dif_pos hb] at hab
            exact False.elim (hwNot (hab.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ _)))
          · exact Fin.ext (by omega)
        · intro t ht
          by_cases h1 : t + 1 < m + 4
          · have hm : (t + 1) % (m + 5) = t + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [cyc, hm, dif_pos (by omega : t < m + 4), dif_pos h1]
            exact hp.2 t (by omega)
          · by_cases h0 : t < m + 4
            · have hm : (t + 1) % (m + 5) = m + 4 := by
                have : t + 1 = m + 4 := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              simp only [cyc, hm, dif_pos h0, dif_neg (by omega : ¬ m + 4 < m + 4)]
              have he : (⟨t, h0⟩ : Fin (m + 4)) = ⟨m + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [he]; exact (G₀.mem_neighborFinset b₂ w).mp hw2N
            · have hteq : t = m + 4 := by omega
              have hm : (t + 1) % (m + 5) = 0 := by
                have : t + 1 = m + 5 := by omega
                rw [this, Nat.mod_self]
              simp only [cyc, hm, dif_neg h0, dif_pos (by omega : 0 < m + 4)]
              exact ((G₀.mem_neighborFinset b₁ w).mp hw1N).symm
      exact hlem7_km1 cyc hcyc
    -- Every neighbor of W₁ lies in L ∩ VP \ {b₂}; symmetrically for W₂
    have hW1_nb : ∀ v ∈ W₁, ∀ u : Fin n, G₀.Adj v u → u ∈ L ∧ u ∈ VP ∧ u ≠ b₂ := by
      intro v hv u hvu
      have hvS : v ∉ L := hW1_S v hv
      have huL : u ∈ L := by by_contra huS; exact hS_indep v u hvS huS hvu
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvNot⟩
      have hvb1 : G₀.Adj v b₁ := ((G₀.mem_neighborFinset b₁ v).mp hvN).symm
      have huVP : u ∈ VP := by
        by_contra huNot
        have hfresh1 : ∀ i, p i ≠ v := fun i hi => hvNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
        let p1 := fun i : Fin (m + 5) => if h : i.val = 0 then v else p ⟨i.val - 1, by omega⟩
        have hp1 : IsPathSeq G₀ p1 := hp.cons hfresh1 hvb1
        have hfresh2 : ∀ i, p1 i ≠ u := by
          intro i hi
          by_cases hi0 : i.val = 0
          · simp only [p1, dif_pos hi0] at hi; exact G₀.ne_of_adj hvu hi
          · simp only [p1, dif_neg hi0] at hi
            exact huNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
        exact hlem6a _ (hp1.cons hfresh2 (by simpa [p1] using hvu.symm)) (by simpa using huL)
      have hub2 : u ≠ b₂ := fun h => by
        rw [h] at hvu
        exact Finset.disjoint_left.mp hW12_disj hv
          (Finset.mem_sdiff.mpr ⟨(G₀.mem_neighborFinset b₂ v).mpr hvu.symm, hvNot⟩)
      exact ⟨huL, huVP, hub2⟩
    have hW2_nb : ∀ w ∈ W₂, ∀ u : Fin n, G₀.Adj w u → u ∈ L ∧ u ∈ VP ∧ u ≠ b₁ := by
      intro w hw u hwu
      have hwS : w ∉ L := hW2_S w hw
      have huL : u ∈ L := by by_contra huS; exact hS_indep w u hwS huS hwu
      rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNot⟩
      have hwb2 : G₀.Adj w b₂ := ((G₀.mem_neighborFinset b₂ w).mp hwN).symm
      have huVP : u ∈ VP := by
        by_contra huNot
        let pr := fun i : Fin (m + 4) => p ⟨m + 3 - i.val, by omega⟩
        have hpr : IsPathSeq G₀ pr := hp.reverse
        have hfresh1 : ∀ i, pr i ≠ w := fun i hi => hwNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
        let p1 := fun i : Fin (m + 5) => if h : i.val = 0 then w else pr ⟨i.val - 1, by omega⟩
        have hp1 : IsPathSeq G₀ p1 := hpr.cons hfresh1 (by simpa [pr, b₂] using hwb2)
        have hfresh2 : ∀ i, p1 i ≠ u := by
          intro i hi
          by_cases hi0 : i.val = 0
          · simp only [p1, dif_pos hi0] at hi; exact G₀.ne_of_adj hwu hi
          · simp only [p1, dif_neg hi0] at hi
            exact huNot (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
        exact hlem6a _ (hp1.cons hfresh2 (by simpa [p1] using hwu.symm)) (by simpa using huL)
      have hub1 : u ≠ b₁ := fun h => by
        rw [h] at hwu
        exact Finset.disjoint_right.mp hW12_disj hw
          (Finset.mem_sdiff.mpr ⟨(G₀.mem_neighborFinset b₁ w).mpr hwu.symm, hwNot⟩)
      exact ⟨huL, huVP, hub1⟩
    -- Define IA₁, IA₂, IB₁, IA₁⁻, IA₂⁺, IS₁ as index sets on Fin (m + 4)
    let IA₁ : Finset (Fin (m + 4)) := Finset.univ.filter fun i =>
      1 ≤ i.val ∧ i.val ≤ m + 2 ∧ ∃ v ∈ W₁, G₀.Adj v (p i)
    let IA₂ : Finset (Fin (m + 4)) := Finset.univ.filter fun i =>
      1 ≤ i.val ∧ i.val ≤ m + 2 ∧ ∃ w ∈ W₂, G₀.Adj w (p i)
    let IB₁ : Finset (Fin (m + 4)) := IA₁ ∪ IA₂
    have hIA1_prevS : ∀ i ∈ IA₁, p ⟨i.val - 1, by omega⟩ ∉ L := by
      intro i hi hprevL
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2, v, hvW1, hvi⟩
      rcases Finset.mem_sdiff.mp hvW1 with ⟨hvN, hvNot⟩
      have hfresh : ∀ t, p t ≠ v := fun t ht => hvNot (ht ▸ Finset.mem_image_of_mem p (Finset.mem_univ t))
      obtain ⟨q, hq, hq0, hqm⟩ := splice1_path hp hi1 (by omega) hfresh
        ((G₀.mem_neighborFinset b₁ v).mp hvN).symm hvi
      exact hlem6b q hq (hq0.symm ▸ hprevL) (hqm.symm ▸ hb2_inL)
    have hIA2_nextS : ∀ (j : Fin (m + 4)) (hj : j ∈ IA₂), p ⟨j.val + 1, by
        have := (Finset.mem_filter.mp hj).2.2.1; omega⟩ ∉ L := by
      intro j hj hnextL
      rcases (Finset.mem_filter.mp hj).2 with ⟨hj1, hj2, w, hwW2, hwj⟩
      rcases Finset.mem_sdiff.mp hwW2 with ⟨hwN, hwNot⟩
      let pr : Fin (m + 4) → Fin n := fun t => p ⟨m + 3 - t.val, by omega⟩
      have hpr : IsPathSeq G₀ pr := hp.reverse
      have hfresh : ∀ t, pr t ≠ w := fun t ht => hwNot (ht ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
      have hwj' : G₀.Adj w (pr ⟨m + 3 - j.val, by omega⟩) := by
        dsimp only [pr]; have he : (⟨m + 3 - (m + 3 - j.val), by omega⟩ : Fin (m + 4)) = j :=
          Fin.ext (by dsimp only; omega)
        rwa [he]
      obtain ⟨q, hq, hq0, hqm⟩ := splice1_path hpr (i := m + 3 - j.val) (by omega) (by omega) hfresh
        (by simpa [pr, b₂] using ((G₀.mem_neighborFinset b₂ w).mp hwN).symm) hwj'
      have hq0L : q ⟨0, by omega⟩ ∈ L := by
        rw [hq0]; dsimp only [pr]
        have he : (⟨m + 3 - (m + 3 - j.val - 1), by omega⟩ : Fin (m + 4)) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [he]
      have hqmL : q ⟨m + 4, by omega⟩ ∈ L := by
        rw [hqm]; simpa [pr, b₁] using hb1_inL
      exact hlem6b q hq hq0L hqmL
    have hIA1_ge2 : ∀ i ∈ IA₁, 2 ≤ i.val := by
      intro i hi
      have h1 := (Finset.mem_filter.mp hi).2.1
      by_contra hlt
      have hi1 : i.val = 1 := by omega
      have hS := hIA1_prevS i hi
      have he : (⟨i.val - 1, by omega⟩ : Fin (m + 4)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [he] at hS; exact hS hb1_inL
    have hIA2_le : ∀ j ∈ IA₂, j.val ≤ m + 1 := by
      intro j hj
      have h2 := (Finset.mem_filter.mp hj).2.2.1
      by_contra hgt
      have hj2 : j.val = m + 2 := by omega
      have hS := hIA2_nextS j hj
      have he : (⟨j.val + 1, by omega⟩ : Fin (m + 4)) = ⟨m + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [he] at hS; exact hS hb2_inL
    let prevIdx : Fin (m + 4) → Fin (m + 4) := fun i => ⟨i.val - 1, by omega⟩
    let nextIdx : Fin (m + 4) → Fin (m + 4) := fun j => if h : j.val + 1 < m + 4 then ⟨j.val + 1, h⟩ else j
    let IA₁m : Finset (Fin (m + 4)) := IA₁.image prevIdx
    let IA₂p : Finset (Fin (m + 4)) := IA₂.image nextIdx
    have hIA1m_card : IA₁m.card = IA₁.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have ha2 := hIA1_ge2 a (Finset.mem_coe.mp ha); have hb2 := hIA1_ge2 b (Finset.mem_coe.mp hb)
      have h := congrArg Fin.val hab; dsimp only [prevIdx] at h
      exact Fin.ext (by omega)
    have hIA2p_card : IA₂p.card = IA₂.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have ha_le := hIA2_le a (Finset.mem_coe.mp ha); have hb_le := hIA2_le b (Finset.mem_coe.mp hb)
      simp only [nextIdx, dif_pos (by omega : a.val + 1 < m + 4),
        dif_pos (by omega : b.val + 1 < m + 4)] at hab
      have h := congrArg Fin.val hab; dsimp only at h
      exact Fin.ext (by omega)
    -- IA₁⁻ and IA₂⁺ are disjoint (else Splice 3 gives a cycle of length m + 5)
    have hS1_disj : Disjoint IA₁m IA₂p := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs1 with ⟨i, hiIA1, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨j, hjIA2, hj_eq⟩
      have hi2 := hIA1_ge2 i hiIA1
      have hj_le := hIA2_le j hjIA2
      rcases (Finset.mem_filter.mp hiIA1).2 with ⟨_, hi_le, v, hvW1, hvi⟩
      rcases (Finset.mem_filter.mp hjIA2).2 with ⟨hj1, _, w, hwW2, hwj⟩
      simp only [nextIdx, dif_pos (by omega : j.val + 1 < m + 4)] at hj_eq
      have hvals := congrArg Fin.val hj_eq
      dsimp only [prevIdx] at hvals
      -- s.val = i.val - 1 = j.val + 1, so 2 ≤ s.val, s.val + 2 ≤ m + 3
      let sv : ℕ := i.val - 1
      have hsv2 : 2 ≤ sv := by omega
      have hsv_le : sv + 2 ≤ m + 3 := by omega
      have hvw : v ≠ w := fun h => Finset.disjoint_left.mp hW12_disj hvW1 (h ▸ hwW2)
      rcases Finset.mem_sdiff.mp hvW1 with ⟨hvN, hvNot⟩
      rcases Finset.mem_sdiff.mp hwW2 with ⟨hwN, hwNot⟩
      have hv_fresh : ∀ t, p t ≠ v := fun t ht => hvNot (ht ▸ Finset.mem_image_of_mem p (Finset.mem_univ t))
      have hw_fresh : ∀ t, p t ≠ w := fun t ht => hwNot (ht ▸ Finset.mem_image_of_mem p (Finset.mem_univ t))
      have hvs : G₀.Adj v (p ⟨sv + 1, by omega⟩) := by
        have he : (⟨sv + 1, by omega⟩ : Fin (m + 4)) = i := Fin.ext (by dsimp only [sv]; omega)
        rwa [he]
      have hws : G₀.Adj w (p ⟨sv - 1, by omega⟩) := by
        have he : (⟨sv - 1, by omega⟩ : Fin (m + 4)) = j := Fin.ext (by dsimp only [sv]; omega)
        rwa [he]
      obtain ⟨cyc, hcyc⟩ := splice3_cycle hp hsv2 hsv_le hvw hv_fresh hw_fresh
        ((G₀.mem_neighborFinset b₁ v).mp hvN).symm hvs
        ((G₀.mem_neighborFinset b₂ w).mp hwN).symm hws
      exact hlem7_km1 cyc hcyc
    let IS₁ : Finset (Fin (m + 4)) := IA₁m ∪ IA₂p
    have hIS1_ge : IB₁.card ≤ IS₁.card := by
      have h1 : IS₁.card = IA₁.card + IA₂.card := by
        dsimp only [IS₁]
        rw [Finset.card_union_of_disjoint hS1_disj, hIA1m_card, hIA2p_card]
      have h2 : IB₁.card ≤ IA₁.card + IA₂.card := Finset.card_union_le IA₁ IA₂
      omega
    -- IB₁, IS₁, {0, m + 3} are pairwise disjoint in Fin (m + 4)
    have hIB1_L : ∀ i ∈ IB₁, p i ∈ L ∧ 1 ≤ i.val ∧ i.val ≤ m + 2 := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · rcases (Finset.mem_filter.mp hi1).2 with ⟨h1, h2, v, hvW1, hvi⟩
        exact ⟨(hW1_nb v hvW1 (p i) hvi).1, h1, h2⟩
      · rcases (Finset.mem_filter.mp hi2).2 with ⟨h1, h2, w, hwW2, hwi⟩
        exact ⟨(hW2_nb w hwW2 (p i) hwi).1, h1, h2⟩
    have hIS1_S : ∀ s ∈ IS₁, p s ∉ L ∧ 1 ≤ s.val ∧ s.val ≤ m + 2 := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs1 | hs2
      · rcases Finset.mem_image.mp hs1 with ⟨i, hi, rfl⟩
        have hge2 := hIA1_ge2 i hi
        have hle := (Finset.mem_filter.mp hi).2.2.1
        exact ⟨hIA1_prevS i hi, by dsimp only [prevIdx]; omega, by dsimp only [prevIdx]; omega⟩
      · rcases Finset.mem_image.mp hs2 with ⟨j, hj, rfl⟩
        have h1 := (Finset.mem_filter.mp hj).2.1
        have hle := hIA2_le j hj
        have hS := hIA2_nextS j hj
        have hlt : j.val + 1 < m + 4 := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [nextIdx, dif_pos hlt]; exact hS
        · simp only [nextIdx, dif_pos hlt]; omega
        · simp only [nextIdx, dif_pos hlt]; omega
    have h2IB1_le : 2 * IB₁.card ≤ m + 2 := by
      have hd1 : Disjoint IB₁ IS₁ := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (hIS1_S x hx2).1 (hIB1_L x hx1).1
      let ends : Finset (Fin (m + 4)) := {⟨0, by omega⟩, ⟨m + 3, by omega⟩}
      have hd2 : Disjoint (IB₁ ∪ IS₁) ends := by
        rw [Finset.disjoint_right]; intro x hx hmem
        have hbounds : 1 ≤ x.val ∧ x.val ≤ m + 2 := by
          rcases Finset.mem_union.mp hmem with h | h
          · exact (hIB1_L x h).2
          · exact (hIS1_S x h).2
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · dsimp only at hbounds; omega
        · rw [Finset.mem_singleton.mp hx2] at hbounds; dsimp only at hbounds; omega
      have hcard_le : ((IB₁ ∪ IS₁) ∪ ends).card ≤ m + 4 := by
        have := Finset.card_le_card (Finset.subset_univ ((IB₁ ∪ IS₁) ∪ ends))
        simpa [Finset.card_univ, Fintype.card_fin] using this
      have hends_card : ends.card = 2 :=
        Finset.card_pair (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hends_card] at hcard_le
      omega
    -- Non-adjacency b₁ ~ b₂ and no crossing chords b₁ ~ p i, b₂ ~ p (i - 1)
    have hnot_b1b2 : ¬ G₀.Adj b₁ b₂ := by
      intro hadj
      have hcyc : IsCycleSeq G₀ p := by
        refine ⟨by omega, hp.1, fun i hi => ?_⟩
        by_cases hil : i < m + 3
        · have hm : (i + 1) % (m + 4) = i + 1 := Nat.mod_eq_of_lt (by omega)
          have he : (⟨(i + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) = ⟨i + 1, by omega⟩ :=
            Fin.ext hm
          rw [he]; exact hp.2 i hil
        · have hieq : i = m + 3 := by omega
          have hm : (i + 1) % (m + 4) = 0 := by
            have : i + 1 = m + 4 := by omega
            rw [this, Nat.mod_self]
          have he1 : (⟨i, hi⟩ : Fin (m + 4)) = ⟨m + 3, by omega⟩ := Fin.ext hieq
          have he2 : (⟨(i + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) = ⟨0, by omega⟩ :=
            Fin.ext hm
          rw [he1, he2]; exact hadj.symm
      exact hlem8 p hcyc
    have hno_cross : ∀ i : Fin (m + 4), 2 ≤ i.val → i.val ≤ m + 2 →
        ¬ (G₀.Adj b₁ (p i) ∧ G₀.Adj b₂ (p ⟨i.val - 1, by omega⟩)) := by
      intro i hi2 him ⟨h1, h2⟩
      obtain ⟨cyc, hcyc⟩ := splice4_cycle hp hi2 (by omega) h1 h2
      exact hlem8 cyc hcyc
    -- Count |N(b₁) ∩ VP| + |N(b₂) ∩ VP| ≤ m + 3
    let N₁ : Finset (Fin (m + 4)) := Finset.univ.filter fun i => G₀.Adj b₁ (p i)
    let N₂ : Finset (Fin (m + 4)) := Finset.univ.filter fun i => G₀.Adj b₂ (p i)
    have hN1_bounds : ∀ i ∈ N₁, 1 ≤ i.val ∧ i.val ≤ m + 2 := by
      intro i hi
      have hadj : G₀.Adj b₁ (p i) := (Finset.mem_filter.mp hi).2
      have h0 : i.val ≠ 0 := fun h0 => G₀.loopless.irrefl b₁ (by
        have he : i = ⟨0, by omega⟩ := Fin.ext h0; rwa [he] at hadj)
      have hm3 : i.val ≠ m + 3 := fun hm3 => hnot_b1b2 (by
        have he : i = ⟨m + 3, by omega⟩ := Fin.ext hm3; rwa [he] at hadj)
      have := i.isLt; omega
    have hN2_bounds : ∀ i ∈ N₂, 1 ≤ i.val ∧ i.val ≤ m + 2 := by
      intro i hi
      have hadj : G₀.Adj b₂ (p i) := (Finset.mem_filter.mp hi).2
      have h0 : i.val ≠ 0 := fun h0 => hnot_b1b2 (by
        have he : i = ⟨0, by omega⟩ := Fin.ext h0; rw [he] at hadj; exact hadj.symm)
      have hm3 : i.val ≠ m + 3 := fun hm3 => G₀.loopless.irrefl b₂ (by
        have he : i = ⟨m + 3, by omega⟩ := Fin.ext hm3; rwa [he] at hadj)
      have := i.isLt; omega
    let N₁m : Finset (Fin (m + 4)) := N₁.image prevIdx
    have hN1m_card : N₁m.card = N₁.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have ha1 := (hN1_bounds a (Finset.mem_coe.mp ha)).1
      have hb1 := (hN1_bounds b (Finset.mem_coe.mp hb)).1
      have h := congrArg Fin.val hab; dsimp only [prevIdx] at h
      exact Fin.ext (by omega)
    have hN1m_disj_N2 : Disjoint N₁m N₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, hiN1, rfl⟩
      have hib := hN1_bounds i hiN1
      have hxb := hN2_bounds (prevIdx i) hx2
      have hi2 : 2 ≤ i.val := by dsimp only [prevIdx] at hxb; omega
      exact hno_cross i hi2 hib.2 ⟨(Finset.mem_filter.mp hiN1).2, (Finset.mem_filter.mp hx2).2⟩
    have hN1_N2_le : N₁.card + N₂.card ≤ m + 3 := by
      let S_lt : Finset (Fin (m + 4)) := Finset.univ.erase ⟨m + 3, by omega⟩
      have hsub : N₁m ∪ N₂ ⊆ S_lt := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        intro heq
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_image.mp hx1 with ⟨i, hiN1, rfl⟩
          have hib := hN1_bounds i hiN1
          have := congrArg Fin.val heq; dsimp only [prevIdx] at this; omega
        · have hxb := hN2_bounds x hx2
          have := congrArg Fin.val heq; dsimp only at this; omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hN1m_disj_N2, hN1m_card,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      omega
    -- Translate to |W₁| + |W₂| ≥ m + 9
    have hN1_eq : (G₀.neighborFinset b₁ ∩ VP).card = N₁.card := by
      symm
      refine Finset.card_bij (fun i _ => p i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_inter.mpr ⟨(G₀.mem_neighborFinset b₁ _).mpr (Finset.mem_filter.mp hi).2,
          Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
      · intro a _ b _ hab; exact hp.1 hab
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvN, hvVP⟩
        rcases Finset.mem_image.mp hvVP with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (G₀.mem_neighborFinset b₁ _).mp hvN⟩, rfl⟩
    have hN2_eq : (G₀.neighborFinset b₂ ∩ VP).card = N₂.card := by
      symm
      refine Finset.card_bij (fun i _ => p i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_inter.mpr ⟨(G₀.mem_neighborFinset b₂ _).mpr (Finset.mem_filter.mp hi).2,
          Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
      · intro a _ b _ hab; exact hp.1 hab
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvN, hvVP⟩
        rcases Finset.mem_image.mp hvVP with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (G₀.mem_neighborFinset b₂ _).mp hvN⟩, rfl⟩
    have hW12_ge : m + 9 ≤ W₁.card + W₂.card := by
      have hd1 : m + 6 ≤ (G₀.neighborFinset b₁).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL_deg b₁ hb1_inL
      have hd2 : m + 6 ≤ (G₀.neighborFinset b₂).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL_deg b₂ hb2_inL
      have hs1 := Finset.card_sdiff (s := VP) (t := G₀.neighborFinset b₁)
      have hs2 := Finset.card_sdiff (s := VP) (t := G₀.neighborFinset b₂)
      rw [Finset.inter_comm, hN1_eq] at hs1
      rw [Finset.inter_comm, hN2_eq] at hs2
      dsimp only [W₁, W₂]; omega
    -- Apply Lemma 5 to X = W₁ ∪ W₂
    let X : Finset (Fin n) := W₁ ∪ W₂
    have hX_card : X.card = W₁.card + W₂.card := Finset.card_union_of_disjoint hW12_disj
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hX_S : ∀ x ∈ X, x ∉ L := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact hW1_S x h
      · exact hW2_S x h
    have hNX_sub : (Finset.univ.filter fun u : Fin n => ∃ x ∈ X, G₀.Adj x u) ⊆
        insert b₁ (insert b₂ (IB₁.image p)) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨x, hxX, hxu⟩
      by_cases hub1 : u = b₁
      · rw [hub1]; exact Finset.mem_insert_self _ _
      · by_cases hub2 : u = b₂
        · rw [hub2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          rcases Finset.mem_union.mp hxX with hx1 | hx2
          · have hnb := hW1_nb x hx1 u hxu
            rcases Finset.mem_image.mp hnb.2.1 with ⟨i, _, rfl⟩
            have hi0 : i.val ≠ 0 := fun h0 => hub1 (by dsimp only [b₁]; exact congrArg p (Fin.ext h0))
            have him3 : i.val ≠ m + 3 := fun hm3 => hub2 (by dsimp only [b₂]; exact congrArg p (Fin.ext hm3))
            refine Finset.mem_image_of_mem p (Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, by omega, by have := i.isLt; omega, x, hx1, hxu⟩))
          · have hnb := hW2_nb x hx2 u hxu
            rcases Finset.mem_image.mp hnb.2.1 with ⟨i, _, rfl⟩
            have hi0 : i.val ≠ 0 := fun h0 => hub1 (by dsimp only [b₁]; exact congrArg p (Fin.ext h0))
            have him3 : i.val ≠ m + 3 := fun hm3 => hub2 (by dsimp only [b₂]; exact congrArg p (Fin.ext hm3))
            refine Finset.mem_image_of_mem p (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, by omega, by have := i.isLt; omega, x, hx2, hxu⟩))
    have hNX_le : (Finset.univ.filter fun u : Fin n => ∃ x ∈ X, G₀.Adj x u).card ≤ 2 + IB₁.card := by
      have h1 := Finset.card_le_card hNX_sub
      have h2 := Finset.card_insert_le b₁ (insert b₂ (IB₁.image p))
      have h3 := Finset.card_insert_le b₂ (IB₁.image p)
      have h4 : (IB₁.image p).card ≤ IB₁.card := Finset.card_image_le
      omega
    have hlt := hlem5 X hX_ne hX_S
    omega

/-- Bazgan-Li-Woźniak (2000) Theorem 4 for all `k ≥ 1`: every nonempty graph with at least `n / 2`
vertices of degree at least `k` contains a path of length `k`. -/
lemma blw_path_exists :
    ∀ (k : ℕ), 1 ≤ k → ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
        ∃ p : Fin (k + 1) → Fin n, IsPathSeq G p := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ n hn G _ hS
    by_cases hk5 : k + 1 ≤ 5
    · exact path_of_le_five hn (by omega) hk5 G hS
    · obtain ⟨m, hm⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
      subst hm
      exact blw_step m (ih (by omega)) n hn G hS

/-! ### Section 6: Longest-path classification for `4 ≤ k ≤ 7` and final theorem -/

/-- Extract a longest path sequence in a nontrivial tree `T`. -/
lemma tree_longest_path {k : ℕ} (hk : 1 ≤ k) (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    ∃ (d : ℕ) (ps : Fin (d + 1) → Fin (k + 1)),
      1 ≤ d ∧ d ≤ k ∧ IsPathSeq T ps ∧
      ∀ (m : ℕ) (q : Fin (m + 1) → Fin (k + 1)), IsPathSeq T q → m ≤ d := by
  classical
  have : Nonempty (Fin (k + 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  refine ⟨p.length, fun i => p.getVert i.val, ?_, ?_, walk_to_pathSeq p hp, ?_⟩
  · obtain ⟨p', hp'⟩ := (hT.connected ⟨0, by omega⟩ ⟨1, by omega⟩).exists_isPath
    have hne : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hpos : 1 ≤ p'.length := by
      have hnn : ¬ p'.Nil := Walk.not_nil_of_ne hne
      have := Walk.not_nil_iff_lt_length.mp hnn
      omega
    have hle := hmax _ _ p' hp'
    omega
  · have hle := hp.isTrail.length_le_card_edgeFinset
    have hedge : T.edgeFinset.card + 1 = k + 1 := by
      simpa [Fintype.card_fin] using hT.card_edgeFinset
    omega
  · intro m q hq
    obtain ⟨w, hw, hlen, _⟩ := pathSeq_to_walk hq
    rw [← hlen]
    exact hmax _ _ w hw

/-- In a tree, any edge between two vertices of a simple path connects consecutive vertices on the path. -/
lemma tree_path_adj_consecutive {k d : ℕ} {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree)
    {ps : Fin (d + 1) → Fin (k + 1)} (hps : IsPathSeq T ps)
    {a b : Fin (d + 1)} (hadj : T.Adj (ps a) (ps b)) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  have hne : a ≠ b := fun h => T.ne_of_adj hadj (congrArg ps h)
  have haux : ∀ (x y : Fin (d + 1)), x.val < y.val → T.Adj (ps x) (ps y) → x.val + 1 = y.val := by
    intro x y hxy hxy_adj
    let sub : Fin (y.val - x.val + 1) → Fin (k + 1) := fun t => ps ⟨x.val + t.val, by have := y.isLt; omega⟩
    have hsub : IsPathSeq T sub := by
      refine ⟨fun i j hij => Fin.ext (by have := congrArg Fin.val (hps.1 hij); dsimp only at this; omega),
        fun i hi => ?_⟩
      have h := hps.2 (x.val + i) (by have := y.isLt; omega)
      have he : (⟨x.val + i + 1, by have := y.isLt; omega⟩ : Fin (d + 1)) =
          ⟨x.val + (i + 1), by have := y.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [he] at h
    obtain ⟨w, hw_path, hw_len, _⟩ := pathSeq_to_walk hsub
    have h0 : sub ⟨0, by omega⟩ = ps x := by dsimp only [sub]; congr 1
    have h1 : sub ⟨y.val - x.val, by omega⟩ = ps y := by
      dsimp only [sub]; congr 1; exact Fin.ext (by dsimp only; omega)
    let w' : T.Walk (ps x) (ps y) := w.copy h0 h1
    have hw'_path : w'.IsPath := (Walk.isPath_copy w h0 h1).mpr hw_path
    have heq := hT.isAcyclic.subsingleton_path (ps x) (ps y) |>.elim
      ⟨w', hw'_path⟩ ⟨hxy_adj.toWalk, hxy_adj.isPath_toWalk⟩
    have hlen_eq := congrArg (fun q : T.Path (ps x) (ps y) => q.1.length) heq
    simp only [w', Walk.length_copy, hw_len, Adj.toWalk, Walk.length_cons, Walk.length_nil] at hlen_eq
    omega
  by_cases hlt : a.val < b.val
  · exact Or.inl (haux a b hlt hadj)
  · have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    exact Or.inr (haux b a hgt hadj.symm)

/-- In a tree whose longest path has length `1 ≤ d ≤ 5`, the central edge `r₁ r₂` of the longest
path is within distance `2` of every vertex. -/
lemma tree_central_edge_of_diam_le_five {k d : ℕ} {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree)
    (hd1 : 1 ≤ d) (hd5 : d ≤ 5)
    {ps : Fin (d + 1) → Fin (k + 1)} (hps : IsPathSeq T ps)
    (hmax : ∀ (m : ℕ) (q : Fin (m + 1) → Fin (k + 1)), IsPathSeq T q → m ≤ d) :
    ∃ r₁ r₂ : Fin (k + 1), T.Adj r₁ r₂ ∧
      ∀ x : Fin (k + 1), T.dist x r₁ ≤ 2 ∨ T.dist x r₂ ≤ 2 := by
  classical
  let mid : ℕ := d / 2
  let r₁ : Fin (k + 1) := ps ⟨mid, by omega⟩
  let r₂ : Fin (k + 1) := ps ⟨mid + 1, by omega⟩
  refine ⟨r₁, r₂, hps.2 mid (by omega), fun x => ?_⟩
  let VP : Finset (Fin (k + 1)) := Finset.univ.image ps
  obtain ⟨r, q, hq, hq0, hqr, hq_out⟩ :=
    exists_first_hit_path hT.connected VP ⟨ps ⟨0, by omega⟩, Finset.mem_image_of_mem ps (Finset.mem_univ _)⟩ x
  rcases Finset.mem_image.mp hqr with ⟨i₀, _, hi₀⟩
  -- Bound 1: r + i₀.val ≤ d (splice q with reversed prefix ps[i₀ .. 0])
  have hbound1 : r + i₀.val ≤ d := by
    let pL : Fin (i₀.val + 1) → Fin (k + 1) := fun t => ps ⟨i₀.val - t.val, by have := i₀.isLt; omega⟩
    have hpL : IsPathSeq T pL := by
      have htk := hps.take (Nat.le_of_lt_succ i₀.isLt)
      exact htk.reverse
    have hjoin : q ⟨r, by omega⟩ = pL ⟨0, by omega⟩ := by
      dsimp only [pL]; rw [← hi₀]; congr 1
    have hdisj : ∀ (a : Fin (r + 1)) (b : Fin (i₀.val + 1)), q a = pL b → a.val = r ∧ b.val = 0 := by
      intro a b hab
      by_cases har : a.val < r
      · exact False.elim (hq_out a.val har (hab ▸ Finset.mem_image_of_mem ps (Finset.mem_univ _)))
      · have har_eq : a.val = r := by have := a.isLt; omega
        have hqa : q a = pL ⟨0, by omega⟩ := by
          rw [show a = ⟨r, by omega⟩ from Fin.ext har_eq]; exact hjoin
        exact ⟨har_eq, congrArg Fin.val (hpL.1 (hab.symm.trans hqa))⟩
    exact hmax (r + i₀.val) _ (hq.append_disjoint hpL hjoin hdisj)
  -- Bound 2: r + (d - i₀.val) ≤ d (splice q with suffix ps[i₀ .. d])
  have hbound2 : r + (d - i₀.val) ≤ d := by
    let pR : Fin (d - i₀.val + 1) → Fin (k + 1) := fun t => ps ⟨i₀.val + t.val, by have := t.isLt; have := i₀.isLt; omega⟩
    have hpR : IsPathSeq T pR := by
      refine ⟨fun a b hab => Fin.ext (by have := congrArg Fin.val (hps.1 hab); dsimp only at this; omega),
        fun i hi => ?_⟩
      have h := hps.2 (i₀.val + i) (by have := i₀.isLt; omega)
      have he : (⟨i₀.val + i + 1, by have := i₀.isLt; omega⟩ : Fin (d + 1)) =
          ⟨i₀.val + (i + 1), by have := i₀.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [he] at h
    have hjoin : q ⟨r, by omega⟩ = pR ⟨0, by omega⟩ := by
      dsimp only [pR]; rw [← hi₀]; congr 1
    have hdisj : ∀ (a : Fin (r + 1)) (b : Fin (d - i₀.val + 1)), q a = pR b → a.val = r ∧ b.val = 0 := by
      intro a b hab
      by_cases har : a.val < r
      · exact False.elim (hq_out a.val har (hab ▸ Finset.mem_image_of_mem ps (Finset.mem_univ _)))
      · have har_eq : a.val = r := by have := a.isLt; omega
        have hqa : q a = pR ⟨0, by omega⟩ := by
          rw [show a = ⟨r, by omega⟩ from Fin.ext har_eq]; exact hjoin
        exact ⟨har_eq, congrArg Fin.val (hpR.1 (hab.symm.trans hqa))⟩
    exact hmax (r + (d - i₀.val)) _ (hq.append_disjoint hpR hjoin hdisj)
  have hdist_x_i0 : T.dist x (ps i₀) ≤ r := by
    have h := dist_le_of_pathSeq hq
    rwa [hq0, ← hi₀] at h
  have hdist_ps : ∀ (a b : Fin (d + 1)), a.val ≤ b.val → T.dist (ps a) (ps b) ≤ b.val - a.val := by
    intro a b hab
    let sub : Fin (b.val - a.val + 1) → Fin (k + 1) := fun t => ps ⟨a.val + t.val, by have := b.isLt; have := t.isLt; omega⟩
    have hsub : IsPathSeq T sub := by
      refine ⟨fun i j hij => Fin.ext (by have := congrArg Fin.val (hps.1 hij); dsimp only at this; omega),
        fun i hi => ?_⟩
      have h := hps.2 (a.val + i) (by have := b.isLt; omega)
      have he : (⟨a.val + i + 1, by have := b.isLt; omega⟩ : Fin (d + 1)) =
          ⟨a.val + (i + 1), by have := b.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [he] at h
    have h := dist_le_of_pathSeq hsub
    have h0 : sub ⟨0, by omega⟩ = ps a := by dsimp only [sub]; congr 1
    have h1 : sub ⟨b.val - a.val, by omega⟩ = ps b := by dsimp only [sub]; congr 1; exact Fin.ext (by dsimp only; omega)
    rwa [h0, h1] at h
  by_cases hi_le : i₀.val ≤ mid
  · left
    have h1 := hdist_ps i₀ ⟨mid, by omega⟩ hi_le
    have htri := hT.connected.dist_triangle (u := x) (v := ps i₀) (w := r₁)
    change T.dist (ps i₀) r₁ ≤ mid - i₀.val at h1
    have := i₀.isLt
    dsimp only [mid] at h1 hi_le
    omega
  · right
    have h1 := hdist_ps ⟨mid + 1, by omega⟩ i₀ (by dsimp only; omega)
    rw [SimpleGraph.dist_comm] at h1
    have htri := hT.connected.dist_triangle (u := x) (v := ps i₀) (w := r₂)
    change T.dist (ps i₀) r₂ ≤ i₀.val - (mid + 1) at h1
    have := i₀.isLt
    dsimp only [mid] at h1 hi_le
    omega

/-- Embed a tree `T` that is a path of length `k` into `G` using Bazgan-Li-Woźniak Theorem 4. -/
lemma embed_tree_path {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (ps : Fin (k + 1) → Fin (k + 1)) (hps : IsPathSeq T ps) :
    Nonempty (T.Copy G) := by
  obtain ⟨g, hg⟩ := blw_path_exists k hk n hn G hS
  have hbij : Function.Bijective ps :=
    (Fintype.bijective_iff_injective_and_card ps).mpr ⟨hps.1, rfl⟩
  let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective ps hbij
  refine ⟨⟨⟨fun x => g (e.symm x), ?_⟩, hg.1.comp e.symm.injective⟩⟩
  intro x y hxy
  have hx : ps (e.symm x) = x := e.apply_symm_apply x
  have hy : ps (e.symm y) = y := e.apply_symm_apply y
  have hconsec := tree_path_adj_consecutive hT hps (hx.symm ▸ hy.symm ▸ hxy)
  rcases hconsec with h1 | h2
  · have h := hg.2 (e.symm x).val (by have := (e.symm y).isLt; omega)
    have he1 : (⟨(e.symm x).val, by have := (e.symm y).isLt; omega⟩ : Fin (k + 1)) = e.symm x := Fin.ext rfl
    have he2 : (⟨(e.symm x).val + 1, by have := (e.symm y).isLt; omega⟩ : Fin (k + 1)) = e.symm y := Fin.ext h1
    rwa [he1, he2] at h
  · have h := hg.2 (e.symm y).val (by have := (e.symm x).isLt; omega)
    have he1 : (⟨(e.symm y).val, by have := (e.symm x).isLt; omega⟩ : Fin (k + 1)) = e.symm y := Fin.ext rfl
    have he2 : (⟨(e.symm y).val + 1, by have := (e.symm x).isLt; omega⟩ : Fin (k + 1)) = e.symm x := Fin.ext h2
    rw [he1, he2] at h
    exact h.symm

/-- Embed a tree `T` with `k ≥ 2` edges whose longest path has length `k - 1` (i.e., a path of
length `k - 1` with one leaf attached) using Bazgan-Li-Woźniak Theorem 4 and the 1-step shift. -/
lemma embed_tree_path_plus_leaf {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (ps : Fin k → Fin (k + 1)) (hps : IsPathSeq T (m := k - 1) (fun i : Fin (k - 1 + 1) => ps ⟨i.val, by omega⟩)) :
    Nonempty (T.Copy G) := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hL_card : n ≤ 2 * L.card := by convert hS
  let G₀ : SimpleGraph (Fin n) := deleteSS G L
  suffices hsub : Nonempty (T.Copy G₀) by
    rcases hsub with ⟨c⟩
    exact ⟨(Copy.ofLE G₀ G (deleteSS_le G L)).comp c⟩
  have hL_eq : (Finset.univ.filter fun v : Fin n => k ≤ G₀.degree v) = L :=
    deleteSS_high_deg_eq G L rfl
  have hS₀ : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G₀.degree v).card := by
    rw [hL_eq]; exact hL_card
  have hL_deg : ∀ v ∈ L, k ≤ G₀.degree v := fun v hv => by
    rw [← hL_eq] at hv; exact (Finset.mem_filter.mp hv).2
  have hS_indep : ∀ u v : Fin n, u ∉ L → v ∉ L → ¬ G₀.Adj u v := fun u v => deleteSS_indep G L
  -- Extract injective ps' : Fin k → Fin (k + 1) and unique leaf w₀ outside U = image ps
  have hps_inj : Function.Injective ps := by
    intro a b hab
    have h := @hps.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
    have hv := congrArg Fin.val h
    dsimp only at hv
    exact Fin.ext hv
  let U : Finset (Fin (k + 1)) := Finset.univ.image ps
  have hU_card : U.card = k := by
    rw [Finset.card_image_of_injective _ hps_inj, Finset.card_univ, Fintype.card_fin]
  have hrem_card : (Finset.univ \ U).card = 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ, Fintype.card_fin, hU_card] at hs
    omega
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hw₀_notU : w₀ ∉ U := by
    have hm : w₀ ∈ Finset.univ \ U := by rw [hw₀_eq]; exact Finset.mem_singleton_self w₀
    exact (Finset.mem_sdiff.mp hm).2
  have hnotU_eq : ∀ x : Fin (k + 1), x ∉ U → x = w₀ := by
    intro x hx
    have hm : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hw₀_eq] at hm
    exact Finset.mem_singleton.mp hm
  -- w₀ has a unique neighbor ps j₀ in U
  obtain ⟨p0, hp0⟩ := (hT.connected w₀ (ps ⟨0, by omega⟩)).exists_isPath
  have hp0_nn : ¬ p0.Nil := Walk.not_nil_of_ne (fun h => hw₀_notU (h ▸ Finset.mem_image_of_mem ps (Finset.mem_univ _)))
  have hw₀_adj_snd : T.Adj w₀ p0.snd := p0.adj_snd hp0_nn
  have hsnd_U : p0.snd ∈ U := by
    by_contra hnot
    exact T.ne_of_adj hw₀_adj_snd (hnotU_eq p0.snd hnot).symm
  rcases Finset.mem_image.mp hsnd_U with ⟨j₀, _, hj₀_eq⟩
  have hw₀_adj_j0 : T.Adj w₀ (ps j₀) := hj₀_eq ▸ hw₀_adj_snd
  have hw₀_uniq : ∀ y : Fin (k + 1), T.Adj w₀ y → y = ps j₀ := by
    intro y hy
    by_contra hne
    have hyU : y ∈ U := by
      by_contra hnot; exact T.ne_of_adj hy (hnotU_eq y hnot).symm
    rcases Finset.mem_image.mp hyU with ⟨j₁, _, rfl⟩
    have hjne : j₁ ≠ j₀ := fun h => hne (congrArg ps h)
    have hcontra : ∀ (a b : Fin k), a.val < b.val → T.Adj w₀ (ps a) → T.Adj w₀ (ps b) → False := by
      intro a b hab ha hb
      let sub : Fin (b.val - a.val + 1) → Fin (k + 1) := fun t => ps ⟨a.val + t.val, by have := b.isLt; have := t.isLt; omega⟩
      have hsub : IsPathSeq T sub := by
        refine ⟨fun i j hij => Fin.ext (by have := congrArg Fin.val (hps_inj hij); dsimp only at this; omega),
          fun i hi => ?_⟩
        have h := hps.2 (a.val + i) (by have := b.isLt; omega)
        have he1 : (⟨a.val + i, by have := b.isLt; omega⟩ : Fin k) = ⟨a.val + i, by have := b.isLt; omega⟩ := rfl
        have he2 : (⟨a.val + i + 1, by have := b.isLt; omega⟩ : Fin k) = ⟨a.val + (i + 1), by have := b.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simpa [sub, he2] using h
      obtain ⟨w₁, hw₁_path, _, hw₁_supp⟩ := pathSeq_to_walk hsub
      have h0 : sub ⟨0, by omega⟩ = ps a := by dsimp only [sub]; congr 1
      have h1 : sub ⟨b.val - a.val, by omega⟩ = ps b := by dsimp only [sub]; congr 1; exact Fin.ext (by dsimp only; omega)
      let w₁' : T.Walk (ps a) (ps b) := w₁.copy h0 h1
      have hw₁'_path : w₁'.IsPath := (Walk.isPath_copy w₁ h0 h1).mpr hw₁_path
      let w₂ : T.Walk (ps a) (ps b) := Walk.cons ha.symm (Walk.cons hb Walk.nil)
      have hw₂_path : w₂.IsPath := by
        rw [Walk.isPath_def]
        have hab_ne : ps a ≠ ps b := fun h => by have := congrArg Fin.val (hps_inj h); omega
        simp [w₂, (T.ne_of_adj ha).symm, hab_ne, T.ne_of_adj hb]
      have heq := hT.isAcyclic.subsingleton_path (ps a) (ps b) |>.elim ⟨w₁', hw₁'_path⟩ ⟨w₂, hw₂_path⟩
      have hw₀_in_w2 : w₀ ∈ w₂.support := by simp [w₂]
      have hw₀_in_w1 : w₀ ∈ w₁.support := by
        have : w₁' = w₂ := Subtype.ext_iff.mp heq
        rw [← Walk.support_copy w₁ h0 h1]
        change w₀ ∈ w₁'.support
        rw [this]; exact hw₀_in_w2
      rcases (hw₁_supp w₀).mp hw₀_in_w1 with ⟨t, ht⟩
      exact hw₀_notU (ht ▸ Finset.mem_image_of_mem ps (Finset.mem_univ _))
    by_cases hlt : j₁.val < j₀.val
    · exact hcontra j₁ j₀ hlt hy hw₀_adj_j0
    · have hgt : j₀.val < j₁.val := by
        have : j₁.val ≠ j₀.val := fun h => hjne (Fin.ext h)
        omega
      exact hcontra j₀ j₁ hgt hw₀_adj_j0 hy
  -- Find a path g of length k in G₀
  obtain ⟨g, hg⟩ := blw_path_exists k (by omega) n hn G₀ hS₀
  -- Helper: embed U with shift δ ∈ {0, 1} when g (j₀ + δ) ∈ L, then extend to leaf w₀
  have hshift_embed : ∀ (δ : ℕ) (hδ : δ ≤ 1), g ⟨j₀.val + δ, by have := j₀.isLt; omega⟩ ∈ L →
      Nonempty (T.Copy G₀) := by
    intro δ hδ hjL
    let idxOf : Fin (k + 1) → Fin k := fun x =>
      if hx : x ∈ U then (Finset.mem_image.mp hx).choose else ⟨0, by omega⟩
    have hidx_ps : ∀ i : Fin k, idxOf (ps i) = i := by
      intro i
      have hm : ps i ∈ U := Finset.mem_image_of_mem ps (Finset.mem_univ i)
      simp only [idxOf, dif_pos hm]
      exact hps_inj (Finset.mem_image.mp hm).choose_spec.2
    have hps_idx : ∀ x ∈ U, ps (idxOf x) = x := by
      intro x hx
      simp only [idxOf, dif_pos hx]
      exact (Finset.mem_image.mp hx).choose_spec.2
    let φ : PartEmb T G₀ U :=
      { toFun := fun x => g ⟨(idxOf x).val + δ, by have := (idxOf x).isLt; omega⟩
        injOn := by
          intro a ha b hb hab
          have h := congrArg Fin.val (hg.1 hab)
          dsimp only at h
          have heq : idxOf a = idxOf b := Fin.ext (by omega)
          rw [← hps_idx a (Finset.mem_coe.mp ha), ← hps_idx b (Finset.mem_coe.mp hb), heq]
        mapAdj := by
          intro a ha b hb hab
          have ha' := hps_idx a ha
          have hb' := hps_idx b hb
          have hconsec := tree_path_adj_consecutive hT hps
            (a := ⟨(idxOf a).val, by have := (idxOf a).isLt; omega⟩)
            (b := ⟨(idxOf b).val, by have := (idxOf b).isLt; omega⟩)
            (by simpa [ha', hb'] using hab)
          dsimp only at hconsec
          rcases hconsec with h1 | h2
          · have h := hg.2 ((idxOf a).val + δ) (by have := (idxOf b).isLt; omega)
            have he1 : (⟨(idxOf a).val + δ, by have := (idxOf b).isLt; omega⟩ : Fin (k + 1)) =
                ⟨(idxOf a).val + δ, by have := (idxOf a).isLt; omega⟩ := Fin.ext rfl
            have he2 : (⟨(idxOf a).val + δ + 1, by have := (idxOf b).isLt; omega⟩ : Fin (k + 1)) =
                ⟨(idxOf b).val + δ, by have := (idxOf b).isLt; omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [he1, he2] at h
          · have h := hg.2 ((idxOf b).val + δ) (by have := (idxOf a).isLt; omega)
            have he1 : (⟨(idxOf b).val + δ, by have := (idxOf a).isLt; omega⟩ : Fin (k + 1)) =
                ⟨(idxOf b).val + δ, by have := (idxOf b).isLt; omega⟩ := Fin.ext rfl
            have he2 : (⟨(idxOf b).val + δ + 1, by have := (idxOf a).isLt; omega⟩ : Fin (k + 1)) =
                ⟨(idxOf a).val + δ, by have := (idxOf a).isLt; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [he1, he2] at h
            exact h.symm }
    refine φ.extendLeaves (fun _ => ps j₀)
      (fun _ _ => Finset.mem_image_of_mem ps (Finset.mem_univ j₀))
      (fun w hw y hwy => hw₀_uniq y (hnotU_eq w hw ▸ hwy))
      (fun _ _ => ?_)
    apply hL_deg
    change g ⟨(idxOf (ps j₀)).val + δ, _⟩ ∈ L
    have he : (⟨(idxOf (ps j₀)).val + δ, by have := (idxOf (ps j₀)).isLt; omega⟩ : Fin (k + 1)) =
        ⟨j₀.val + δ, by have := j₀.isLt; omega⟩ := Fin.ext (by dsimp only; rw [hidx_ps j₀])
    rwa [he]
  by_cases hj0L : g ⟨j₀.val, by have := j₀.isLt; omega⟩ ∈ L
  · exact hshift_embed 0 (by omega) (by simpa using hj0L)
  · have hj1L : g ⟨j₀.val + 1, by have := j₀.isLt; omega⟩ ∈ L := by
      by_contra hj1S
      exact hS_indep _ _ hj0L hj1S (hg.2 j₀.val j₀.isLt)
    exact hshift_embed 1 le_rfl hj1L

end LKS_H2

/-- Solution to `aist-loebl-komlos-sos-conjecture.R1.H2`:
the Loebl-Komlós-Sós conjecture for all `4 ≤ k ≤ 7`. -/
theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R1.H2 := by
  intro n k hk4 hk7 hn2k G _ _ hS T hT
  have hn : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨d, ps, hd1, hdk, hps, hmax⟩ := LKS_H2.tree_longest_path hk1 T hT
  by_cases hd5 : d ≤ 5
  · obtain ⟨r₁, r₂, hr12, hdist⟩ := LKS_H2.tree_central_edge_of_diam_le_five hT hd1 hd5 hps hmax
    exact LKS_H2.lks_diam5_of_central_edge hn hk1 G hS T hT r₁ r₂ hr12 hdist
  · have hd_cases : d = k ∨ d + 1 = k := by omega
    rcases hd_cases with rfl | hdm1
    · exact LKS_H2.embed_tree_path hn hk1 G hS T hT ps hps
    · let ps' : Fin k → Fin (k + 1) := fun i => ps ⟨i.val, by omega⟩
      have hps' : LKS_H2.IsPathSeq T (m := k - 1) (fun i : Fin (k - 1 + 1) => ps' ⟨i.val, by omega⟩) := by
        refine ⟨fun a b hab => Fin.ext (by have := congrArg Fin.val (hps.1 hab); dsimp only at this; omega),
          fun i hi => ?_⟩
        exact hps.2 i (by omega)
      exact LKS_H2.embed_tree_path_plus_leaf hn (by omega) G hS T hT ps' hps'
