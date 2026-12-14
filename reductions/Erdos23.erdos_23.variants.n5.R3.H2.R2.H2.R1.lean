import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R2.H2
-- Credit: @Jwolf52

/-! Split the low-degree step. Let A = 2m be the ordered edge count.
First pass to a maximal triangle-free supergraph H of G (exists_maxTF). A good
colouring of H is good for G, and H keeps the five-cycle condition. If H has a
vertex of degree at least 12, use H3 (this is the statement of the sibling
step H1 of the parent reduction, the degree-12 case). Else H is a leaf graph.
Closed here for the leaf graph:
* m at most 60 (edge_piece), and m = 61, 62, 63, 64 (edge61 to edge64).
* m equal to 123 or 124 (dense_edge), m at least 125 (dense).
* at most 596 closed five-walks, any m (few_c5).
* m at most 71 (dommax: the neighbourhood of a vertex of minimum degree
  dominates a maximal triangle-free graph), and m = 72 (max72: partition
  bound with the parity of the out-degree of each part).
Open: maximal triangle-free leaf graphs with at least 597 closed five-walks,
H1 (73 to 99 edges) and H2 (100 to 122 edges). -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1

open Finset
open scoped Classical

/-- Open, low range: maximal triangle-free leaf graphs with 73 to 99 edges. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    146 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/-- Open, high range: maximal triangle-free leaf graphs with 100 to 122 edges. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    200 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 245 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/-- Degree at least 12: the same statement as the sibling step H1 of the parent
reduction (proved separately, by a copy of its proof). -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) (x : Fin 25), G.CliqueFree 3 →
    12 ≤ G.degree x → (∀ v, G.degree v ≤ G.degree x) →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)




lemma same_add_other (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) (u : Fin 25) :
    (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      (∑ v, if G.Adj u v ∧ f u ≠ f v then 1 else 0 : ℕ) =
      ∑ v, if G.Adj u v then 1 else 0 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : G.Adj u v <;> by_cases e : f u = f v <;> simp [h, e]

lemma erase_key (u : Fin 25) (w : Fin 25 → Fin 25 → ℕ)
    (sym : ∀ i j, w i j = w j i) (diag : w u u = 0) :
    (∑ i, ∑ j, w i j) =
      (∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u, w i j) + 2 * (∑ j ∈ univ.erase u, w u j) := by
  have hu : u ∈ (univ : Finset (Fin 25)) := mem_univ u
  conv_lhs => rw [← insert_erase hu]
  simp only [sum_insert (notMem_erase u univ), diag, zero_add, sum_add_distrib]
  have swap : (∑ i ∈ univ.erase u, w i u) = ∑ i ∈ univ.erase u, w u i :=
    sum_congr rfl (fun i _ => sym i u)
  omega

/-- Split the ordered monochromatic sum at the vertex `u`. -/
lemma split_at (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) (u : Fin 25) :
    (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0 : ℕ) =
      (∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u,
        if G.Adj i j ∧ f i = f j then 1 else 0) +
      2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) := by
  rw [erase_key u (fun i j => if G.Adj i j ∧ f i = f j then 1 else 0)
    (fun i j => by simp only [G.adj_comm i j, @eq_comm _ (f i)])
    (if_neg (fun h => G.loopless.irrefl u h.1))]
  have row : (∑ j ∈ univ.erase u, if G.Adj u j ∧ f u = f j then 1 else 0 : ℕ) =
      ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 := by
    rw [← add_sum_erase univ _ (mem_univ u), if_neg (fun h => G.loopless.irrefl u h.1), zero_add]
  rw [row]

/-- A colouring with fewest monochromatic pairs keeps at most half of the edges
at each vertex inside its own class. -/
lemma local_opt (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) (u : Fin 25)
    (hmin : (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0 : ℕ) ≤
        ∑ i, ∑ j, if G.Adj i j ∧ (Function.update f u (!f u)) i =
          (Function.update f u (!f u)) j then 1 else 0) :
    2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
      ∑ v, if G.Adj u v then 1 else 0 := by
  set g := Function.update f u (!f u) with hg
  have hgu : g u = !f u := by simp [hg]
  have hgo : ∀ v, v ≠ u → g v = f v := fun v hv => by simp [hg, hv]
  have inner : (∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u,
        if G.Adj i j ∧ g i = g j then 1 else 0 : ℕ) =
      ∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u,
        if G.Adj i j ∧ f i = f j then 1 else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    rw [hgo i (ne_of_mem_erase hi), hgo j (ne_of_mem_erase hj)]
  have sg : (∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
      ∑ v, if G.Adj u v ∧ f u ≠ f v then 1 else 0 := by
    apply sum_congr rfl
    intro v _
    by_cases hv : v = u
    · subst hv; simp
    · rw [hgu, hgo v hv]
      by_cases e : f u = f v <;> cases hfu : f u <;> simp_all
  have h1 := split_at G f u
  have h2 := split_at G g u
  have h3 := hmin
  have h4 := same_add_other G f u
  rw [inner, sg] at h2
  omega

/-- Sparse range: at most 50 edges. -/
theorem sparse (G : SimpleGraph (Fin 25))
    (h : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 100) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨f, -, hf⟩ := exists_min_image (univ : Finset (Fin 25 → Bool))
    (fun g => (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ))
    ⟨fun _ => true, mem_univ _⟩
  refine ⟨f, ?_⟩
  have hmin := fun g => hf g (mem_univ g)
  have : 2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [mul_sum]
    exact sum_le_sum (fun u _ => local_opt G f u (hmin _))
  omega

/-- Neighbourhood colouring identity in a triangle-free graph. -/
lemma nbhd_identity (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x : Fin 25) :
    (∑ u, ∑ v, if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) +
      2 * (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ)
      = ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  have tri : ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → False := by
    intro a b ha hb hab
    exact ht {x, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  have pt : ∀ a b, (if G.Adj a b ∧ decide (G.Adj x a) = decide (G.Adj x b) then 1 else 0)
      + ((if G.Adj x a then (if G.Adj a b then 1 else 0) else 0)
        + (if G.Adj x b then (if G.Adj a b then 1 else 0) else 0))
      = (if G.Adj a b then 1 else 0 : ℕ) := by
    intro a b
    by_cases hab : G.Adj a b
    · by_cases ha : G.Adj x a <;> by_cases hb : G.Adj x b
      · exact (tri a b ha hb hab).elim
      all_goals simp [hab, ha, hb]
    · simp [hab]
  have s1 : (∑ a, ∑ b, if G.Adj x a then (if G.Adj a b then 1 else 0) else 0 : ℕ)
      = ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    apply sum_congr rfl; intro a _
    by_cases ha : G.Adj x a <;> simp [ha]
  have s2 : (∑ a, ∑ b, if G.Adj x b then (if G.Adj a b then 1 else 0) else 0 : ℕ)
      = ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    by_cases hb : G.Adj x b
    · simp only [hb, if_true]
      apply sum_congr rfl; intro a _
      simp [G.adj_comm]
    · simp [hb]
  have split : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) =
      (∑ u, ∑ v, if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0) +
      ((∑ a, ∑ b, if G.Adj x a then (if G.Adj a b then 1 else 0) else 0 : ℕ) +
        (∑ a, ∑ b, if G.Adj x b then (if G.Adj a b then 1 else 0) else 0 : ℕ)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro a _
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro b _
    exact (pt a b).symm
  rw [split, s1, s2]
  ring

lemma sum_nbhd (G : SimpleGraph (Fin 25)) :
    (∑ x, ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) =
      ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 := by
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sq, sum_mul]
  apply sum_congr rfl; intro x _
  by_cases h : G.Adj x a
  · simp [h, G.adj_comm a x]
  · simp [h, G.adj_comm a x]

/-- Dense range: at least 125 edges. -/
theorem dense (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h : 250 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  by_contra hno
  simp only [not_exists, not_le] at hno
  set A := (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) with hA
  set d := fun a => (∑ v, if G.Adj a v then 1 else 0 : ℕ) with hd
  have big : ∀ x, 51 ≤ (∑ u, ∑ v,
      if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) :=
    fun x => hno (fun v => decide (G.Adj x v))
  have tot : 25 * 51 ≤ ∑ x, (∑ u, ∑ v,
      if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) := by
    have := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 25))) => big x)
    simpa using this
  have id : (∑ x, (∑ u, ∑ v,
      if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ)) +
      2 * ∑ a, d a ^ 2 = 25 * A := by
    rw [hd, ← sum_nbhd, mul_sum, ← sum_add_distrib]
    rw [show 25 * A = ∑ _x : Fin 25, A by simp]
    exact sum_congr rfl (fun x _ => nbhd_identity G ht x)
  have cs : (∑ a, d a) ^ 2 ≤ 25 * ∑ a, d a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := d)
    simpa using this
  have sd : (∑ a, d a) = A := rfl
  rw [sd] at cs
  nlinarith

/-- Ordered edge counts by position relative to a vertex set `P`. -/
lemma adj_split (G : SimpleGraph (Fin 25)) (P : Finset (Fin 25)) :
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) =
      (∑ u, ∑ v, if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      2 * (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) := by
  have swap : (∑ u, ∑ v, if u ∈ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hu, hv, G.adj_comm]
  have expand : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) =
      (∑ u, ∑ v, if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∈ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro u _
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hu, hv]
  rw [expand, swap]
  ring

/-- Monochromatic ordered pairs of a colouring that is proper inside `P`. -/
lemma mono_split (G : SimpleGraph (Fin 25)) (P : Finset (Fin 25)) (f : Fin 25 → Bool)
    (hf : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → f u ≠ f v) :
    (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
      2 * (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) := by
  have swap : (∑ u, ∑ v, if u ∈ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hu, hv, G.adj_comm, eq_comm]
  rw [two_mul]
  nth_rewrite 2 [← swap]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro u _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro v _
  by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
  · have : ¬ (G.Adj u v ∧ f u = f v) := fun h => hf u hu v hv h.1 h.2
    simp [hu, hv, this]
  all_goals simp [hu, hv]

/-- Fix a colouring on `P` that is proper inside `P`. Some extension loses at most
half of the ordered edges that are not inside `P`. -/
theorem piece_bound (G : SimpleGraph (Fin 25)) (P : Finset (Fin 25)) (c : Fin 25 → Bool)
    (hc : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → c u ≠ c v) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  obtain ⟨f, hfC, hmin⟩ := exists_min_image
    (univ.filter (fun f : Fin 25 → Bool => ∀ u ∈ P, f u = c u))
    (fun g => (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ))
    ⟨c, by simp⟩
  have hfP : ∀ u ∈ P, f u = c u := (mem_filter.mp hfC).2
  have proper : ∀ g : Fin 25 → Bool, (∀ u ∈ P, g u = c u) →
      ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → g u ≠ g v := by
    intro g hg u hu v hv h
    rw [hg u hu, hg v hv]; exact hc u hu v hv h
  refine ⟨f, ?_⟩
  -- the flip of every vertex outside `P`
  set g := fun v => if v ∈ P then f v else !f v with hg
  have hgC : ∀ u ∈ P, g u = c u := fun u hu => by simp [hg, hu, hfP u hu]
  have hfg := hmin g (mem_filter.mpr ⟨mem_univ _, hgC⟩)
  have sf := mono_split G P f (proper f hfP)
  have sg := mono_split G P g (proper g hgC)
  have aflip : (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> by_cases h : G.Adj u v <;>
      simp [hg, hu, hv, h] <;> cases f u <;> cases f v <;> simp
  have bflip : (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 := by
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hg, hu, hv]
  -- single flips outside `P`
  have single : ∀ u, u ∉ P →
      2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
        ∑ v, if G.Adj u v then 1 else 0 := by
    intro u hu
    apply local_opt G f u
    apply hmin
    refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
    have : w ≠ u := fun e => hu (e ▸ hw)
    simp [this, hfP w hw]
  have sumS : (∑ u, if u ∉ P then 2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) else 0 : ℕ)
      ≤ ∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0) else 0 := by
    apply sum_le_sum; intro u _
    by_cases hu : u ∈ P
    · simp [hu]
    · simp only [hu, not_false_eq_true, if_true]; exact single u hu
  have lhs : (∑ u, if u ∉ P then 2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) else 0 : ℕ)
      = 2 * ((∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ)) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]
    by_cases hu : u ∈ P
    · simp [hu]
    · rw [if_pos hu]
      refine congrArg (fun t => 2 * t) (sum_congr rfl (fun v _ => ?_))
      by_cases hv : v ∈ P <;> simp [hu, hv]
  have rhs : (∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0) else 0 : ℕ)
      = (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]
    by_cases hu : u ∈ P
    · simp [hu]
    · rw [if_pos hu]
      apply sum_congr rfl; intro v _
      by_cases hv : v ∈ P <;> simp [hu, hv]
  have tot := adj_split G P
  rw [lhs, rhs] at sumS
  omega

/-- An ordered edge with large degree sum. -/
lemma heavy_edge (G : SimpleGraph (Fin 25)) (hpos : 1 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) :
    ∃ x y, G.Adj x y ∧ 2 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤
      25 * ((∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ)) := by
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  obtain ⟨d, hd⟩ : ∃ d : Fin 25 → ℕ, ∀ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) = d a :=
    ⟨_, fun _ => rfl⟩
  simp only [hd] at hno hpos
  obtain ⟨A, hA⟩ : ∃ A, (∑ a, d a) = A := ⟨_, rfl⟩
  rw [hA] at hno hpos
  have pt : ∀ x y, (if G.Adj x y then 25 * (d x + d y) else 0) ≤
      (if G.Adj x y then 2 * A - 1 else 0) := by
    intro x y
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h]; have := hno x y h; omega
    · rw [if_neg h, if_neg h]
  have up : (∑ x, ∑ y, if G.Adj x y then 25 * (d x + d y) else 0) ≤
      ∑ x, ∑ y, if G.Adj x y then 2 * A - 1 else 0 :=
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => pt x y))
  have r1 : (∑ x, ∑ y, if G.Adj x y then 2 * A - 1 else 0) = (2 * A - 1) * A := by
    rw [show (2 * A - 1) * A = (2 * A - 1) * ∑ a, d a from by rw [hA], mul_sum]
    apply sum_congr rfl; intro x _
    rw [← hd x, mul_sum]; apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  have e1 : (∑ x, ∑ y, if G.Adj x y then d x else 0) = ∑ a, d a ^ 2 := by
    apply sum_congr rfl; intro x _
    rw [sq]; nth_rewrite 2 [← hd x]
    rw [sum_mul]; apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  have e2 : (∑ x, ∑ y, if G.Adj x y then d y else 0) = ∑ a, d a ^ 2 := by
    rw [sum_comm, ← e1]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have r2 : (∑ x, ∑ y, if G.Adj x y then 25 * (d x + d y) else 0) =
      50 * ∑ a, d a ^ 2 := by
    have : ∀ x y, (if G.Adj x y then 25 * (d x + d y) else 0) =
        25 * (if G.Adj x y then d x else 0) + 25 * (if G.Adj x y then d y else 0) := by
      intro x y
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h, if_pos h, mul_add]
      · rw [if_neg h, if_neg h, if_neg h]
    simp_rw [this, sum_add_distrib, ← mul_sum, e1, e2]
    ring
  have cs : (∑ a, d a) ^ 2 ≤ 25 * ∑ a, d a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := d)
    simpa using this
  rw [hA] at cs
  rw [r1, r2] at up
  have h3 : 2 * A ^ 2 ≤ (2 * A - 1) * A := by nlinarith
  have h4 : (2 * A - 1) * A + A = 2 * A ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
    subst hk; rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  omega

/-- The ordered monochromatic count is even: it is twice an edge count. -/
lemma mono_even (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) :
    ∃ k, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) = 2 * k := by
  let M : SimpleGraph (Fin 25) := {
    Adj := fun u v => G.Adj u v ∧ f u = f v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  refine ⟨M.edgeFinset.card, ?_⟩
  rw [← OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum M]

/-- Up to 60 edges: colour the two neighbourhoods of a heavy edge apart. -/
theorem edge_piece (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h1 : 1 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ))
    (h2 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 120) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨x, y, hxy, heavy⟩ := heavy_edge G h1
  have tri : ∀ z a b, G.Adj z a → G.Adj z b → G.Adj a b → False := fun z a b ha hb hab =>
    ht {z, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  set P := univ.filter (fun v => G.Adj x v ∨ G.Adj y v) with hP
  have hc : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → decide (G.Adj x u) ≠ decide (G.Adj x v) := by
    intro u hu v hv h
    simp only [hP, mem_filter, mem_univ, true_and] at hu hv
    by_cases a : G.Adj x u <;> by_cases b : G.Adj x v
    · exact (tri x u v a b h).elim
    · simp [a, b]
    · simp [a, b]
    · exact (tri y u v (hu.resolve_left a) (hv.resolve_left b) h).elim
  obtain ⟨f, hf⟩ := piece_bound G P _ hc
  refine ⟨f, ?_⟩
  have pt : ∀ u v, (if G.Adj u v ∧ u = x then 1 else 0 : ℕ) + (if G.Adj u v ∧ u = y then 1 else 0)
      + (if G.Adj u v ∧ v = x then 1 else 0) + (if G.Adj u v ∧ v = y then 1 else 0) ≤
      (if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0) + (if u = x ∧ v = y then 1 else 0)
        + (if u = y ∧ v = x then 1 else 0) := by
    intro u v
    have hyx := hxy.symm
    have nxy : x ≠ y := hxy.ne
    by_cases h : G.Adj u v
    · have uP : u = x ∨ u = y → u ∈ P := by
        rintro (rfl | rfl) <;> simp [hP, hxy, hyx]
      by_cases ux : u = x
      · subst ux
        have vP : v ∈ P := by simp [hP, h]
        have vne : v ≠ u := (G.ne_of_adj h).symm
        by_cases vy : v = y
        · subst vy; simp [h, uP, vP, nxy, nxy.symm]
        · simp [h, uP, vP, nxy, vne, vy]
      by_cases uy : u = y
      · subst uy
        have vP : v ∈ P := by simp [hP, h]
        have vne : v ≠ u := (G.ne_of_adj h).symm
        by_cases vx : v = x
        · subst vx; simp [h, uP, vP, ux, vne, nxy, Ne.symm nxy]
        · simp [h, vP, ux, vne, vx, uP]
      · by_cases vx : v = x
        · subst vx
          have uP' : u ∈ P := by simp [hP, h.symm]
          have vP : v ∈ P := by simp [hP, hyx]
          simp [h, uP', vP, ux, uy, nxy, Ne.symm nxy]
        · by_cases vy : v = y
          · subst vy
            have uP' : u ∈ P := by simp [hP, h.symm]
            have vP : v ∈ P := by simp [hP, hxy]
            simp [h, uP', vP, ux, uy, vx, nxy, Ne.symm nxy]
          · simp [h, ux, uy, vx, vy]
    · simp [h]
  have sum_pt := sum_le_sum (fun u (_ : u ∈ univ) => sum_le_sum (fun v (_ : v ∈ univ) => pt u v))
  simp only [sum_add_distrib] at sum_pt
  have c1 : ∀ z, (∑ u, ∑ v, if G.Adj u v ∧ u = z then 1 else 0 : ℕ) =
      ∑ v, if G.Adj z v then 1 else 0 := by
    intro z
    rw [sum_eq_single z]
    · apply sum_congr rfl; intro v _; simp
    · intro u _ hu; apply sum_eq_zero; intro v _; simp [hu]
    · simp
  have c2 : ∀ z, (∑ u, ∑ v, if G.Adj u v ∧ v = z then 1 else 0 : ℕ) =
      ∑ v, if G.Adj z v then 1 else 0 := by
    intro z
    rw [← c1 z, sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    simp [G.adj_comm]
  have c3 : ∀ a b : Fin 25, (∑ u, ∑ v, if u = a ∧ v = b then 1 else 0 : ℕ) = 1 := by
    intro a b
    rw [sum_eq_single a]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  rw [c1, c1, c2, c2, c3, c3] at sum_pt
  obtain ⟨k, hk⟩ := mono_even G f
  omega

/-- Degree arithmetic for 123 and 124 edges. Here `d` are the degrees and
`s x` is the degree sum over the neighbourhood of `x`. -/
lemma degree_arith (d s : Fin 25 → ℕ) (A : ℕ) (hd : ∑ x, d x = A)
    (hs : ∑ x, s x = ∑ x, d x ^ 2)
    (hsd : ∀ M, (∀ a, d a ≤ M) → ∀ x, s x ≤ M * d x) (hA : A = 246 ∨ A = 248) :
    ∃ x, A ≤ 2 * s x + 50 := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hk : ∑ x, ((d x : ℤ) - 10) = (A : ℤ) - 250 := by
    rw [sum_sub_distrib]; simp; exact_mod_cast hd
  have hsq : (∑ x, ((d x : ℤ)) ^ 2) =
      (∑ x, ((d x : ℤ) - 10) ^ 2) + 20 * (∑ x, ((d x : ℤ) - 10)) + 2500 := by
    have : ∀ x, ((d x : ℤ)) ^ 2 = ((d x : ℤ) - 10) ^ 2 + 20 * ((d x : ℤ) - 10) + 100 :=
      fun x => by ring
    rw [sum_congr rfl (fun x _ => this x), sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp
  have hsZ : (∑ x, (s x : ℤ)) = ∑ x, ((d x : ℤ)) ^ 2 := by exact_mod_cast hs
  have low : (∑ x, -((d x : ℤ) - 10)) ≤ ∑ x, ((d x : ℤ) - 10) ^ 2 :=
    sum_le_sum (fun x _ => by nlinarith)
  rw [sum_neg_distrib] at low
  rcases hA with rfl | rfl
  · have s97 : ∀ x, s x ≤ 97 := fun x => by have := h x; omega
    have up : (∑ x, (s x : ℤ)) ≤ ∑ _x : Fin 25, (97 : ℤ) :=
      sum_le_sum (fun x _ => by exact_mod_cast s97 x)
    simp at up
    have d10 : ∀ a, d a ≤ 10 := by
      intro y
      by_contra hy
      have big : (∑ x, (-((d x : ℤ) - 10) + if x = y then 2 else 0)) ≤
          ∑ x, ((d x : ℤ) - 10) ^ 2 := by
        apply sum_le_sum
        intro x _
        by_cases e : x = y
        · subst e; simp only [if_true]; nlinarith
        · simp only [e, if_false, add_zero]; nlinarith
      rw [sum_add_distrib, sum_neg_distrib, sum_ite_eq' univ y] at big
      simp at big
      push_cast at hk
      linarith
    have per : ∀ x, (s x : ℤ) ≤ 97 + 7 * ((d x : ℤ) - 10) := by
      intro x
      have a1 := hsd 10 d10 x
      have a2 := s97 x
      have a3 := d10 x
      have : s x + 70 ≤ 97 + 7 * d x := by omega
      omega
    have up2 : (∑ x, (s x : ℤ)) ≤ ∑ x, (97 + 7 * ((d x : ℤ) - 10)) := sum_le_sum (fun x _ => per x)
    rw [sum_add_distrib, ← mul_sum] at up2
    simp at up2
    push_cast at hk
    have hdZ : (∑ x, (d x : ℤ)) = 246 := by exact_mod_cast hd
    linarith
  · have s98 : ∀ x, s x ≤ 98 := fun x => by have := h x; omega
    have up : (∑ x, (s x : ℤ)) ≤ ∑ _x : Fin 25, (98 : ℤ) :=
      sum_le_sum (fun x _ => by exact_mod_cast s98 x)
    simp at up
    push_cast at hk
    linarith

/-- 123 and 124 edges: some neighbourhood cut loses at most 25 edges. -/
theorem dense_edge (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 246 ∨
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 248) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨x, hx⟩ := degree_arith (fun a => (∑ v, if G.Adj a v then 1 else 0 : ℕ))
    (fun x => ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0 : ℕ) else 0)
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) rfl (sum_nbhd G)
    (fun M hM x => by
      calc (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0 : ℕ) else 0)
          ≤ ∑ a, (if G.Adj x a then M else 0) :=
            sum_le_sum (fun a _ => by
              by_cases e : G.Adj x a
              · rw [if_pos e, if_pos e]; exact hM a
              · simp [e])
        _ = M * (∑ v, if G.Adj x v then 1 else 0 : ℕ) := by rw [mul_sum]; exact sum_congr rfl (fun a _ => by
              by_cases e : G.Adj x a <;> simp [e]))
    hA
  refine ⟨fun v => decide (G.Adj x v), ?_⟩
  have := nbhd_identity G ht x
  beta_reduce at hx ⊢
  omega

-- The ball, partition and five-walk lemmas below were written by a helper agent
-- in this session and checked here.
/-- Flip the colours on part `j`. The change of the monochromatic count is twice
the change of the monochromatic count on the edges that leave part `j`. -/
lemma flip_part (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (j : Fin 25)
    (f g : Fin 25 → Bool) (hg : ∀ v, g v = if p v = j then !f v else f v) :
    (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      2 * (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
    (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) +
      2 * (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) := by
  have tr : ∀ h : Fin 25 → Bool,
      (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ h u = h v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if p v = j ∧ p u ≠ j ∧ G.Adj u v ∧ h u = h v then 1 else 0 := by
    intro h
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    simp only [G.adj_comm v u, @eq_comm _ (h v) (h u)]
  have key : ∀ u v, ((if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      ((if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0) +
      (if p v = j ∧ p u ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0))) =
      (if G.Adj u v ∧ g u = g v then 1 else 0) +
      ((if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0) +
      (if p v = j ∧ p u ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0)) := by
    intro u v
    rw [hg u, hg v]
    by_cases a : p u = j <;> by_cases b : p v = j <;> by_cases e : G.Adj u v <;>
      cases f u <;> cases f v <;> simp [a, b, e]
  have total := sum_congr rfl (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_congr rfl (fun v (_ : v ∈ (univ : Finset (Fin 25))) => key u v))
  simp only [sum_add_distrib] at total
  rw [two_mul, two_mul]
  nth_rewrite 2 [tr g]
  nth_rewrite 2 [tr f]
  omega

/-- The edges that leave part `j` are monochromatic for `f` or for the flip `g`. -/
lemma flip_sum (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (j : Fin 25)
    (f g : Fin 25 → Bool) (hg : ∀ v, g v = if p v = j then !f v else f v) :
    (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
    ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 := by
  rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
  rw [hg u, hg v]
  by_cases a : p u = j <;> by_cases b : p v = j <;> by_cases e : G.Adj u v <;>
    cases f u <;> cases f v <;> simp [a, b, e]

/-- Partition lemma for any colouring `c` of the parts. The edges inside parts
that `c` makes monochromatic count twice. -/
theorem part_bound_gen (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (c : Fin 25 → Bool) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
      (∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 : ℕ) +
        2 * (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) := by
  obtain ⟨s, -, hmin⟩ := exists_min_image (univ : Finset (Fin 25 → Bool))
    (fun s => (∑ u, ∑ v, if G.Adj u v ∧ xor (c u) (s (p u)) = xor (c v) (s (p v))
      then 1 else 0 : ℕ))
    ⟨fun _ => true, mem_univ _⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin 25 → Bool, f = fun v => xor (c v) (s (p v)) := ⟨_, rfl⟩
  refine ⟨f, ?_⟩
  have opt : ∀ (g t : Fin 25 → Bool), (∀ v, g v = xor (c v) (t (p v))) →
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
        ∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 := by
    intro g t ht
    have : g = fun v => xor (c v) (t (p v)) := funext ht
    subst this
    rw [hf]
    exact hmin t (mem_univ t)
  have same : ∀ u v, p u = p v → (f u = f v ↔ c u = c v) := by
    intro u v h
    rw [hf]
    simp only [h]
    cases c u <;> cases c v <;> cases s (p v) <;> simp
  have loc : ∀ j, 2 * (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v
        then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 := by
    intro j
    obtain ⟨g, hg⟩ : ∃ g : Fin 25 → Bool, ∀ v, g v = if p v = j then !f v else f v :=
      ⟨_, fun _ => rfl⟩
    have h1 := flip_part G p j f g hg
    have h2 := flip_sum G p j f g hg
    have h3 := opt g (Function.update s j (!s j)) (fun v => by
      rw [hg v]
      by_cases h : p v = j
      · rw [if_pos h]; simp only [hf]; rw [h, Function.update_self]
        cases c v <;> cases s j <;> rfl
      · rw [if_neg h]; simp only [hf]; rw [Function.update_of_ne h])
    omega
  have eqM : (∑ j, ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v
      then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 := by
    rw [sum_comm, ← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [sum_comm, ← sum_add_distrib]; apply sum_congr rfl; intro v _
    rw [sum_eq_single (p u)]
    · by_cases e : G.Adj u v
      · by_cases h : p u = p v
        · have := same u v h
          by_cases hc : c u = c v
          · have hf' : f u = f v := this.mpr hc
            simp [e, h, hc, hf']
          · have hf' : f u ≠ f v := fun k => hc (this.mp k)
            simp [e, h, hc, hf']
        · simp [e, h, Ne.symm h]
      · simp [e]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have eqC : (∑ j, ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _
    rw [sum_comm]; apply sum_congr rfl; intro v _
    rw [sum_eq_single (p u)]
    · by_cases e : G.Adj u v
      · by_cases h : p u = p v
        · simp [e, h]
        · simp [e, h, Ne.symm h]
      · simp [e]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have tot := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 25))) => loc j)
  rw [← mul_sum, eqC] at tot
  omega

/-- Radius-two ball cut with local optimisation. `x` and the vertices at distance
two get one colour, `N(x)` the other. Each lost edge inside the ball closes a
five-walk through `x`. -/
theorem ball_bound (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x : Fin 25) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        2 * (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) ≤
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
        ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 := by
  have tri : ∀ z a b, G.Adj z a → G.Adj z b → G.Adj a b → False := fun z a b ha hb hab =>
    ht {z, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  obtain ⟨p, hp⟩ : ∃ p : Fin 25 → Fin 25, ∀ v, p v =
      if (v = x ∨ G.Adj x v ∨ ∃ a, G.Adj x a ∧ G.Adj a v) then x else v := ⟨_, fun _ => rfl⟩
  have pin : ∀ u v, G.Adj u v → p u = p v →
      (u = x ∨ G.Adj x u ∨ ∃ a, G.Adj x a ∧ G.Adj a u) ∧
      (v = x ∨ G.Adj x v ∨ ∃ a, G.Adj x a ∧ G.Adj a v) := by
    intro u v e h
    rw [hp u, hp v] at h
    by_cases a : (u = x ∨ G.Adj x u ∨ ∃ a, G.Adj x a ∧ G.Adj a u) <;>
      by_cases b : (v = x ∨ G.Adj x v ∨ ∃ a, G.Adj x a ∧ G.Adj a v)
    · exact ⟨a, b⟩
    · rw [if_pos a, if_neg b] at h; exact (b (Or.inl h.symm)).elim
    · rw [if_neg a, if_pos b] at h; exact (a (Or.inl h)).elim
    · rw [if_neg a, if_neg b] at h; exact (G.ne_of_adj e h).elim
  obtain ⟨f, hf⟩ := part_bound_gen G p (fun v => decide (G.Adj x v))
  refine ⟨f, ?_⟩
  have split : (∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ p u = p v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases e : G.Adj u v <;> by_cases h : p u = p v <;> simp [e, h]
  have pt1 : ∀ u v, (if G.Adj x u ∧ G.Adj u v then 1 else 0 : ℕ) +
      (if G.Adj x v ∧ G.Adj u v then 1 else 0) +
      (if G.Adj u v ∧ p u = p v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0) ≤
      (if G.Adj u v ∧ p u = p v then 1 else 0) := by
    intro u v
    by_cases e : G.Adj u v
    · by_cases a : G.Adj x u
      · have b : ¬ G.Adj x v := fun b => tri x u v a b e
        have h : p u = p v := by
          rw [hp u, hp v, if_pos (Or.inr (Or.inl a)), if_pos (Or.inr (Or.inr ⟨u, a, e⟩))]
        simp [e, a, b, h]
      · by_cases b : G.Adj x v
        · have h : p u = p v := by
            rw [hp u, hp v, if_pos (Or.inr (Or.inl b)),
              if_pos (Or.inr (Or.inr ⟨v, b, e.symm⟩))]
          simp [e, a, b, h]
        · by_cases h : p u = p v <;> simp [e, a, b, h]
    · simp [e]
  have pt2 : ∀ u v,
      (if G.Adj u v ∧ p u = p v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) ≤
      ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 := by
    intro u v
    by_cases k : G.Adj u v ∧ p u = p v ∧ decide (G.Adj x u) = decide (G.Adj x v)
    · rw [if_pos k]
      obtain ⟨e, h, cc⟩ := k
      obtain ⟨hu, hv⟩ := pin u v e h
      have nu : ¬ G.Adj x u := fun a => by
        have : G.Adj x v := by simpa [a] using cc
        exact tri x u v a this e
      have nv : ¬ G.Adj x v := fun b => by
        have : G.Adj x u := by simpa [b] using cc
        exact tri x u v this b e
      have ux : u ≠ x := fun h' => nv (h' ▸ e)
      have vx : v ≠ x := fun h' => nu (h' ▸ e.symm)
      obtain ⟨w, hw1, hw2⟩ : ∃ a, G.Adj x a ∧ G.Adj a u := by
        rcases hu with h' | h' | h'
        · exact (ux h').elim
        · exact (nu h').elim
        · exact h'
      obtain ⟨z, hz1, hz2⟩ : ∃ a, G.Adj x a ∧ G.Adj a v := by
        rcases hv with h' | h' | h'
        · exact (vx h').elim
        · exact (nv h').elim
        · exact h'
      have k1 : (if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 : ℕ) = 1 := if_pos ⟨hw1, hw2, e, hz2.symm, hz1.symm⟩
      have s1 := single_le_sum (f := fun z => (if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧
          G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ z)
      have s2 := single_le_sum (f := fun w => (∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧
          G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ w)
      exact (k1.symm.trans_le s1).trans s2
    · rw [if_neg k]; exact Nat.zero_le _
  have S1 := sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin 25))) => pt1 u v))
  have S2 := sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin 25))) => pt2 u v))
  simp only [sum_add_distrib] at S1
  have e1 : (∑ u, ∑ v, if G.Adj x u ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    apply sum_congr rfl; intro u _
    by_cases a : G.Adj x u
    · rw [if_pos a]; apply sum_congr rfl; intro v _; simp [a]
    · rw [if_neg a]; apply sum_eq_zero; intro v _; simp [a]
  have e2 : (∑ u, ∑ v, if G.Adj x v ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    rw [← e1, sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    simp [G.adj_comm]
  rw [e1, e2] at S1
  omega

/-- Few closed five-walks. `W5` counts closed walks of length five; in a
triangle-free graph it is ten times the number of five-cycles. -/
theorem five_walk (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h : 25 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
      (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 : ℕ) <
      2 * (∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2) + 2550) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  by_contra hno
  simp only [not_exists, not_le] at hno
  obtain ⟨s, hs⟩ : ∃ s : Fin 25 → ℕ, ∀ x,
      (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) = s x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin 25 → ℕ, ∀ x,
      (∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 : ℕ) = W x := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = A := ⟨_, rfl⟩
  have each : ∀ x, 2 * s x + 102 ≤ A + W x := by
    intro x
    obtain ⟨f, hf⟩ := ball_bound G ht x
    have := hno f
    rw [hs x, hW x, hA] at hf
    omega
  have tot := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 25))) => each x)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at tot
  have hS : ∑ x, s x = ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 := by
    rw [← sum_nbhd G]; exact sum_congr rfl (fun x _ => (hs x).symm)
  have hW5 : (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧
      G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) = ∑ x, W x :=
    sum_congr rfl (fun x _ => hW x)
  rw [hW5, ← hS, hA] at h
  omega

/-- Few closed five-walks, degree-free form: `625 A + 25 W5 < 2 A^2 + 63750`. -/
theorem five_walk' (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h : 625 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
      25 * (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧
          G.Adj z x then 1 else 0 : ℕ) <
      2 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ^ 2 + 63750) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  apply five_walk G ht
  obtain ⟨d, hd⟩ : ∃ d : Fin 25 → ℕ, ∀ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) = d a :=
    ⟨_, fun _ => rfl⟩
  have hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = ∑ a, d a :=
    sum_congr rfl (fun a _ => hd a)
  have hS : (∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2) = ∑ a, d a ^ 2 :=
    sum_congr rfl (fun a _ => by rw [hd a])
  have cs : (∑ a, d a) ^ 2 ≤ 25 * ∑ a, d a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := d)
    simpa using this
  rw [hA] at h ⊢
  rw [hS]
  obtain ⟨Q, hQ⟩ : ∃ Q, (∑ a, d a) ^ 2 = Q := ⟨_, rfl⟩
  rw [hQ] at h cs
  omega
/-- At most 596 closed five-walks (at most 59 five-cycles): some colouring loses at
most 25 edges, for every edge count. -/
theorem few_c5 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hw : (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) ≤ 596) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  apply five_walk' G ht
  generalize (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = A
  generalize (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) = W at hw ⊢
  have k : (0 : ℤ) ≤ (4 * (A : ℤ) - 625) ^ 2 := sq_nonneg _
  have : 625 * (A : ℤ) + 25 * (W : ℤ) < 2 * (A : ℤ) ^ 2 + 63750 := by
    have : (W : ℤ) ≤ 596 := by exact_mod_cast hw
    nlinarith
  exact_mod_cast this



/- ## Edge count 61 (ordered count 122)
Edge piece plus odd vertices. A vertex `u` outside the piece with odd degree
keeps at most `(d u - 1)/2` own-class edges at a local optimum. -/

/-- `piece_bound` with one extra unit for each odd-degree vertex outside `P`. -/
theorem piece_bound_odd (G : SimpleGraph (Fin 25)) (P : Finset (Fin 25)) (c : Fin 25 → Bool)
    (hc : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → c u ≠ c v) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
        (∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  obtain ⟨f, hfC, hmin⟩ := exists_min_image
    (univ.filter (fun f : Fin 25 → Bool => ∀ u ∈ P, f u = c u))
    (fun g => (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ))
    ⟨c, by simp⟩
  have hfP : ∀ u ∈ P, f u = c u := (mem_filter.mp hfC).2
  have proper : ∀ g : Fin 25 → Bool, (∀ u ∈ P, g u = c u) →
      ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → g u ≠ g v := by
    intro g hg u hu v hv h
    rw [hg u hu, hg v hv]; exact hc u hu v hv h
  refine ⟨f, ?_⟩
  set g := fun v => if v ∈ P then f v else !f v with hg
  have hgC : ∀ u ∈ P, g u = c u := fun u hu => by simp [hg, hu, hfP u hu]
  have hfg := hmin g (mem_filter.mpr ⟨mem_univ _, hgC⟩)
  have sf := mono_split G P f (proper f hfP)
  have sg := mono_split G P g (proper g hgC)
  have aflip : (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> by_cases h : G.Adj u v <;>
      simp [hg, hu, hv, h] <;> cases f u <;> cases f v <;> simp
  have bflip : (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 := by
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hg, hu, hv]
  have single : ∀ u, u ∉ P →
      2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 ≤
        ∑ v, if G.Adj u v then 1 else 0 := by
    intro u hu
    have := local_opt G f u (by
      apply hmin
      refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
      have : w ≠ u := fun e => hu (e ▸ hw)
      simp [this, hfP w hw])
    omega
  have sumS : (∑ u, if u ∉ P then 2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) else 0 : ℕ)
      + (∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0)
      ≤ ∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0) else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum; intro u _
    by_cases hu : u ∈ P
    · simp [hu]
    · simp only [hu, not_false_eq_true, if_true]; exact single u hu
  have lhs : (∑ u, if u ∉ P then 2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) else 0 : ℕ)
      = 2 * ((∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ)) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]
    by_cases hu : u ∈ P
    · simp [hu]
    · rw [if_pos hu]
      refine congrArg (fun t => 2 * t) (sum_congr rfl (fun v _ => ?_))
      by_cases hv : v ∈ P <;> simp [hu, hv]
  have rhs : (∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0) else 0 : ℕ)
      = (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]
    by_cases hu : u ∈ P
    · simp [hu]
    · rw [if_pos hu]
      apply sum_congr rfl; intro v _
      by_cases hv : v ∈ P <;> simp [hu, hv]
  have tot := adj_split G P
  rw [lhs, rhs] at sumS
  omega

/-- Edge piece at the edge `xy` with odd vertices outside `N(x) ∪ N(y)`. -/
theorem edge_odd (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x y : Fin 25)
    (hxy : G.Adj x y) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        2 * ((∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ)) +
        (∑ u, if u ∉ univ.filter (fun v => G.Adj x v ∨ G.Adj y v) then
          (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0) ≤
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) + 2 := by
  have tri : ∀ z a b, G.Adj z a → G.Adj z b → G.Adj a b → False := fun z a b ha hb hab =>
    ht {z, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  set P := univ.filter (fun v => G.Adj x v ∨ G.Adj y v) with hP
  have hc : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → decide (G.Adj x u) ≠ decide (G.Adj x v) := by
    intro u hu v hv h
    simp only [hP, mem_filter, mem_univ, true_and] at hu hv
    by_cases a : G.Adj x u <;> by_cases b : G.Adj x v
    · exact (tri x u v a b h).elim
    · simp [a, b]
    · simp [a, b]
    · exact (tri y u v (hu.resolve_left a) (hv.resolve_left b) h).elim
  obtain ⟨f, hf⟩ := piece_bound_odd G P _ hc
  refine ⟨f, ?_⟩
  have pt : ∀ u v, (if G.Adj u v ∧ u = x then 1 else 0 : ℕ) + (if G.Adj u v ∧ u = y then 1 else 0)
      + (if G.Adj u v ∧ v = x then 1 else 0) + (if G.Adj u v ∧ v = y then 1 else 0) ≤
      (if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0) + (if u = x ∧ v = y then 1 else 0)
        + (if u = y ∧ v = x then 1 else 0) := by
    intro u v
    have hyx := hxy.symm
    have nxy : x ≠ y := hxy.ne
    by_cases h : G.Adj u v
    · have uP : u = x ∨ u = y → u ∈ P := by
        rintro (rfl | rfl) <;> simp [hP, hxy, hyx]
      by_cases ux : u = x
      · subst ux
        have vP : v ∈ P := by simp [hP, h]
        have vne : v ≠ u := (G.ne_of_adj h).symm
        by_cases vy : v = y
        · subst vy; simp [h, uP, vP, nxy, nxy.symm]
        · simp [h, uP, vP, nxy, vne, vy]
      by_cases uy : u = y
      · subst uy
        have vP : v ∈ P := by simp [hP, h]
        have vne : v ≠ u := (G.ne_of_adj h).symm
        by_cases vx : v = x
        · subst vx; simp [h, uP, vP, ux, vne, nxy, Ne.symm nxy]
        · simp [h, vP, ux, vne, vx, uP]
      · by_cases vx : v = x
        · subst vx
          have uP' : u ∈ P := by simp [hP, h.symm]
          have vP : v ∈ P := by simp [hP, hyx]
          simp [h, uP', vP, ux, uy, nxy, Ne.symm nxy]
        · by_cases vy : v = y
          · subst vy
            have uP' : u ∈ P := by simp [hP, h.symm]
            have vP : v ∈ P := by simp [hP, hxy]
            simp [h, uP', vP, ux, uy, vx, nxy, Ne.symm nxy]
          · simp [h, ux, uy, vx, vy]
    · simp [h]
  have sum_pt := sum_le_sum (fun u (_ : u ∈ univ) => sum_le_sum (fun v (_ : v ∈ univ) => pt u v))
  simp only [sum_add_distrib] at sum_pt
  have c1 : ∀ z, (∑ u, ∑ v, if G.Adj u v ∧ u = z then 1 else 0 : ℕ) =
      ∑ v, if G.Adj z v then 1 else 0 := by
    intro z
    rw [sum_eq_single z]
    · apply sum_congr rfl; intro v _; simp
    · intro u _ hu; apply sum_eq_zero; intro v _; simp [hu]
    · simp
  have c2 : ∀ z, (∑ u, ∑ v, if G.Adj u v ∧ v = z then 1 else 0 : ℕ) =
      ∑ v, if G.Adj z v then 1 else 0 := by
    intro z
    rw [← c1 z, sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    simp [G.adj_comm]
  have c3 : ∀ a b : Fin 25, (∑ u, ∑ v, if u = a ∧ v = b then 1 else 0 : ℕ) = 1 := by
    intro a b
    rw [sum_eq_single a]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  rw [c1, c1, c2, c2, c3, c3] at sum_pt
  omega

lemma ten_le (n : ℕ) (h : n ≠ 5) : 10 * n ≤ n ^ 2 + 24 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · interval_cases n <;> norm_num
  · nlinarith

/-- With 61 edges some edge has degree sum at least 11, or degree sum 10 and an
odd-degree vertex outside the union of the two neighbourhoods. -/
lemma heavy122 (G : SimpleGraph (Fin 25))
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 122) :
    ∃ x y, G.Adj x y ∧
      (11 ≤ (∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ) ∨
       (10 ≤ (∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ) ∧
        ∃ w, (∑ v, if G.Adj w v then 1 else 0 : ℕ) % 2 = 1 ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w)) := by
  by_contra hno
  have hs := sum_nbhd G
  set d := fun a => (∑ v, if G.Adj a v then 1 else 0 : ℕ) with hd
  have H1 : ∀ x y, G.Adj x y → d x + d y ≤ 10 := fun x y h => by
    by_contra c; exact hno ⟨x, y, h, Or.inl (by simp only [hd] at c ⊢; omega)⟩
  have H2 : ∀ x y w, G.Adj x y → 10 ≤ d x + d y → d w % 2 = 1 → G.Adj x w ∨ G.Adj y w := by
    intro x y w h h10 hw
    by_contra c
    push Not at c
    exact hno ⟨x, y, h, Or.inr ⟨h10, w, hw, c.1, c.2⟩⟩
  have hsA : (∑ a, d a) = 122 := by rw [← hA]
  -- sum over ordered edges of the degree sum
  have e1 : (∑ x, ∑ y, if G.Adj x y then d x else 0 : ℕ) = ∑ a, d a ^ 2 := by
    apply sum_congr rfl; intro x _
    rw [sq, hd]; simp only
    rw [mul_sum]
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  have e2 : (∑ x, ∑ y, if G.Adj x y then d y else 0 : ℕ) = ∑ a, d a ^ 2 := hs
  have esum : (∑ x, ∑ y, if G.Adj x y then d x + d y else 0 : ℕ) = 2 * ∑ a, d a ^ 2 := by
    have : (∑ x, ∑ y, if G.Adj x y then d x + d y else 0 : ℕ) =
        (∑ x, ∑ y, if G.Adj x y then d x else 0 : ℕ) +
          (∑ x, ∑ y, if G.Adj x y then d y else 0 : ℕ) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro x _
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro y _
      by_cases h : G.Adj x y <;> simp [h]
    rw [this, e1, e2, two_mul]
  have cs : (∑ a, d a) ^ 2 ≤ 25 * ∑ a, d a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := d)
    simpa using this
  rw [hsA] at cs
  by_cases odd : ∃ w, d w % 2 = 1
  · obtain ⟨w, hw⟩ := odd
    have pt : ∀ x y, (if G.Adj x y then d x + d y else 0 : ℕ) ≤
        9 * (if G.Adj x y then 1 else 0) + (if G.Adj x y ∧ G.Adj x w then 1 else 0) +
          (if G.Adj x y ∧ G.Adj y w then 1 else 0) := by
      intro x y
      by_cases h : G.Adj x y
      · have a := H1 x y h
        by_cases b : 10 ≤ d x + d y
        · rcases H2 x y w h b hw with c | c
          · simp only [h, c, if_true, true_and]; split_ifs <;> omega
          · simp only [h, c, if_true, true_and]; split_ifs <;> omega
        · simp only [h, if_true, true_and]; split_ifs <;> omega
      · simp [h]
    have tot := sum_le_sum (fun x (_ : x ∈ univ) => sum_le_sum (fun y (_ : y ∈ univ) => pt x y))
    simp only [sum_add_distrib, ← mul_sum] at tot
    rw [esum] at tot
    have hA' : (∑ x, ∑ y, if G.Adj x y then 1 else 0 : ℕ) = 122 := hA
    have q1 : (∑ x, ∑ y, if G.Adj x y ∧ G.Adj x w then 1 else 0 : ℕ) =
        ∑ x, if G.Adj w x then d x else 0 := by
      apply sum_congr rfl; intro x _
      by_cases h : G.Adj x w
      · simp [h, G.adj_comm w x, hd]
      · simp [h, G.adj_comm w x]
    have q2 : (∑ x, ∑ y, if G.Adj x y ∧ G.Adj y w then 1 else 0 : ℕ) =
        ∑ x, if G.Adj w x then d x else 0 := by
      rw [← q1, sum_comm]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      simp [G.adj_comm]
    rw [hA', q1, q2] at tot
    have cnt : ∀ c : ℕ, (∑ x, if G.Adj w x then c else 0 : ℕ) = c * d w := by
      intro c
      have : d w = ∑ v, if G.Adj w v then 1 else 0 := rfl
      rw [this, mul_sum]; apply sum_congr rfl; intro x _
      by_cases h : G.Adj w x <;> simp [h]
    have nb : (∑ x, if G.Adj w x then d x else 0 : ℕ) + d w * d w ≤ 10 * d w := by
      have : (∑ x, if G.Adj w x then d x + d w else 0 : ℕ) ≤
          ∑ x, if G.Adj w x then 10 else 0 :=
        sum_le_sum (fun x _ => by
          by_cases h : G.Adj w x
          · simp only [h, if_true]; have := H1 w x h; omega
          · simp [h])
      have l : (∑ x, if G.Adj w x then d x + d w else 0 : ℕ) =
          (∑ x, if G.Adj w x then d x else 0 : ℕ) + d w * d w := by
        rw [show d w * d w = ∑ x, if G.Adj w x then d w else 0 by
          rw [cnt (d w)]]
        rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
        by_cases h : G.Adj w x <;> simp [h]
      have r : (∑ x, if G.Adj w x then 10 else 0 : ℕ) = 10 * d w := cnt 10
      omega
    generalize (∑ x, if G.Adj w x then d x else 0 : ℕ) = X at tot nb
    generalize (∑ a, d a ^ 2) = S at tot cs
    generalize d w = D at nb
    have hX : (X : ℤ) ≤ 25 := by
      have : (X : ℤ) + D * D ≤ 10 * D := by exact_mod_cast nb
      nlinarith [sq_nonneg ((D : ℤ) - 5)]
    omega
  · push Not at odd
    have low : ∀ a, 10 * d a ≤ d a ^ 2 + 24 := fun a =>
      ten_le _ (fun e => by have := odd a; omega)
    have tl := sum_le_sum (fun a (_ : a ∈ univ) => low a)
    rw [← mul_sum, sum_add_distrib, hsA] at tl
    simp at tl
    have pt : ∀ x y, (if G.Adj x y then d x + d y else 0 : ℕ) ≤
        10 * (if G.Adj x y then 1 else 0) := by
      intro x y
      by_cases h : G.Adj x y
      · simp only [h, if_true]; have := H1 x y h; omega
      · simp [h]
    have tot := sum_le_sum (fun x (_ : x ∈ univ) => sum_le_sum (fun y (_ : y ∈ univ) => pt x y))
    simp only [← mul_sum] at tot
    rw [esum, hA] at tot
    omega

/-- 61 edges: some colouring loses at most 25 edges. -/
theorem edge61 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 122) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨x, y, hxy, hcase⟩ := heavy122 G hA
  obtain ⟨f, hf⟩ := edge_odd G ht x y hxy
  refine ⟨f, ?_⟩
  obtain ⟨k, hk⟩ := mono_even G f
  rcases hcase with h11 | ⟨h10, w, hw, hxw, hyw⟩
  · omega
  · have one : 1 ≤ (∑ u, if u ∉ univ.filter (fun v => G.Adj x v ∨ G.Adj y v) then
        (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0) := by
      calc 1 = (if w ∉ univ.filter (fun v => G.Adj x v ∨ G.Adj y v) then
            (∑ v, if G.Adj w v then 1 else 0 : ℕ) % 2 else 0) := by
              rw [if_pos (by simp [hxw, hyw])]; exact hw.symm
        _ ≤ _ := single_le_sum (f := fun u => if u ∉ univ.filter (fun v => G.Adj x v ∨ G.Adj y v) then
            (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0) (fun _ _ => Nat.zero_le _) (mem_univ w)
    omega


/- ## Edge count 62 (ordered count 124)
Same edge piece. Now count all odd vertices outside the piece. -/

lemma deg_pair_sum (G : SimpleGraph (Fin 25)) :
    (∑ x, ∑ y, if G.Adj x y then (∑ v, if G.Adj x v then 1 else 0 : ℕ) +
      (∑ v, if G.Adj y v then 1 else 0 : ℕ) else 0) =
      2 * ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 := by
  have hs := sum_nbhd G
  set d := fun a => (∑ v, if G.Adj a v then 1 else 0 : ℕ) with hd
  have e1 : (∑ x, ∑ y, if G.Adj x y then d x else 0 : ℕ) = ∑ a, d a ^ 2 := by
    apply sum_congr rfl; intro x _
    rw [sq, hd]; simp only
    rw [mul_sum]
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  have e2 : (∑ x, ∑ y, if G.Adj x y then d y else 0 : ℕ) = ∑ a, d a ^ 2 := hs
  have : (∑ x, ∑ y, if G.Adj x y then d x + d y else 0 : ℕ) =
      (∑ x, ∑ y, if G.Adj x y then d x else 0 : ℕ) +
        (∑ x, ∑ y, if G.Adj x y then d y else 0 : ℕ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  rw [this, e1, e2, two_mul]

lemma weighted_pair (G : SimpleGraph (Fin 25)) (q : Fin 25 → ℕ) :
    (∑ x, ∑ y, if G.Adj x y then q x else 0 : ℕ) =
      ∑ x, q x * (∑ v, if G.Adj x v then 1 else 0 : ℕ) := by
  apply sum_congr rfl; intro x _
  rw [mul_sum]; apply sum_congr rfl; intro y _
  by_cases h : G.Adj x y <;> simp [h]

lemma weighted_pair' (G : SimpleGraph (Fin 25)) (q : Fin 25 → ℕ) :
    (∑ x, ∑ y, if G.Adj x y then q y else 0 : ℕ) =
      ∑ x, q x * (∑ v, if G.Adj x v then 1 else 0 : ℕ) := by
  rw [← weighted_pair G q, sum_comm]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  simp [G.adj_comm]

lemma swap_weight (G : SimpleGraph (Fin 25)) (r d : Fin 25 → ℕ) :
    (∑ x, (∑ u, r u * (if G.Adj x u then 1 else 0)) * d x : ℕ) =
      ∑ u, r u * (∑ x, if G.Adj u x then d x else 0) := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro x _
  by_cases h : G.Adj x u
  · simp [h, G.adj_comm u x]
  · simp [h, G.adj_comm u x]

/-- With 62 edges some edge `xy` has `2 (d x + d y)` plus the number of odd-degree
vertices outside `N(x) ∪ N(y)` at least 23. -/
lemma heavy124 (G : SimpleGraph (Fin 25))
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 124) :
    ∃ x y, G.Adj x y ∧
      23 ≤ 2 * ((∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ)) +
        (∑ u, if u ∉ univ.filter (fun v => G.Adj x v ∨ G.Adj y v) then
          (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0) := by
  by_contra hno
  have esum := deg_pair_sum G
  have wp := weighted_pair G
  have wp' := weighted_pair' G
  set d := fun a => (∑ v, if G.Adj a v then 1 else 0 : ℕ) with hd
  set P := fun x y => univ.filter (fun v => G.Adj x v ∨ G.Adj y v) with hP
  set od := fun x y => (∑ u, if u ∉ P x y then d u % 2 else 0 : ℕ) with hod
  have H : ∀ x y, G.Adj x y → 2 * (d x + d y) + od x y ≤ 22 := fun x y h => by
    by_contra c; exact hno ⟨x, y, h, by simp only [hod, hP, hd] at c ⊢; omega⟩
  have H11 : ∀ x y, G.Adj x y → d x + d y ≤ 11 := fun x y h => by
    have := H x y h; omega
  have hsA : (∑ a, d a) = 124 := by rw [← hA]
  set r := fun a => d a % 2 with hr
  have r01 : ∀ a, r a ≤ 1 := fun a => by simp only [hr]; omega
  set R := ∑ a, r a with hR
  set S := ∑ a, d a ^ 2 with hS
  -- neighbourhood degree sums
  have cnt : ∀ w (c : ℕ), (∑ x, if G.Adj w x then c else 0 : ℕ) = c * d w := by
    intro w c
    have : d w = ∑ v, if G.Adj w v then 1 else 0 := rfl
    rw [this, mul_sum]; apply sum_congr rfl; intro x _
    by_cases h : G.Adj w x <;> simp [h]
  have X30 : ∀ w, (∑ x, if G.Adj w x then d x else 0 : ℕ) ≤ 30 := by
    intro w
    have nb : (∑ x, if G.Adj w x then d x else 0 : ℕ) + d w * d w ≤ 11 * d w := by
      have : (∑ x, if G.Adj w x then d x + d w else 0 : ℕ) ≤
          ∑ x, if G.Adj w x then 11 else 0 :=
        sum_le_sum (fun x _ => by
          by_cases h : G.Adj w x
          · simp only [h, if_true]; have := H11 w x h; omega
          · simp [h])
      have l : (∑ x, if G.Adj w x then d x + d w else 0 : ℕ) =
          (∑ x, if G.Adj w x then d x else 0 : ℕ) + d w * d w := by
        rw [show d w * d w = ∑ x, if G.Adj w x then d w else 0 by rw [cnt w (d w)]]
        rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
        by_cases h : G.Adj w x <;> simp [h]
      rw [cnt w 11] at this
      omega
    generalize (∑ x, if G.Adj w x then d x else 0 : ℕ) = X at nb ⊢
    generalize d w = D at nb
    have : (X : ℤ) + D * D ≤ 11 * D := by exact_mod_cast nb
    have : (X : ℤ) ≤ 30 := by nlinarith [sq_nonneg (2 * (D : ℤ) - 11)]
    omega
  -- Step C: sum of the assumed bound over ordered edges
  have sumH := sum_le_sum (fun x (_ : x ∈ univ) => sum_le_sum (fun y (_ : y ∈ univ) =>
    (show (if G.Adj x y then 2 * (d x + d y) + od x y else 0 : ℕ) ≤
      22 * (if G.Adj x y then 1 else 0) by
        by_cases h : G.Adj x y
        · simp only [h, if_true]; have := H x y h; omega
        · simp [h])))
  simp only [← mul_sum] at sumH
  rw [hA] at sumH
  have splitH : (∑ x, ∑ y, if G.Adj x y then 2 * (d x + d y) + od x y else 0 : ℕ) =
      2 * (∑ x, ∑ y, if G.Adj x y then d x + d y else 0 : ℕ) +
        (∑ x, ∑ y, if G.Adj x y then od x y else 0 : ℕ) := by
    rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro x _
    rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  rw [splitH, esum] at sumH
  -- lower bound for the odd counts
  set Q := fun x => (∑ u, r u * (if G.Adj x u then 1 else 0) : ℕ) with hQ
  have pc : ∀ x y, R ≤ od x y + Q x + Q y := by
    intro x y
    simp only [hod, hQ, hR, ← sum_add_distrib]
    apply sum_le_sum; intro u _
    by_cases a : G.Adj x u <;> by_cases b : G.Adj y u <;>
      simp [hP, a, b, G.adj_comm, hr]
  have lowC := sum_le_sum (fun x (_ : x ∈ univ) => sum_le_sum (fun y (_ : y ∈ univ) =>
    (show (if G.Adj x y then R else 0 : ℕ) ≤
      (if G.Adj x y then od x y else 0) + (if G.Adj x y then Q x else 0) +
        (if G.Adj x y then Q y else 0) by
        by_cases h : G.Adj x y
        · simp only [h, if_true]; exact pc x y
        · simp [h])))
  simp only [sum_add_distrib] at lowC
  rw [wp Q, wp' Q, swap_weight G r d] at lowC
  have lhsC : (∑ x, ∑ y, if G.Adj x y then R else 0 : ℕ) = R * 124 := by
    rw [← hA, mul_sum]; apply sum_congr rfl; intro x _
    rw [mul_sum]; apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  rw [lhsC] at lowC
  have T30 : (∑ u, r u * (∑ x, if G.Adj u x then d x else 0) : ℕ) ≤ 30 * R := by
    rw [hR, mul_sum]; apply sum_le_sum; intro u _
    have := X30 u; have := r01 u
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (r01 u) with e | e <;> rw [e] <;> omega
  -- Step D: squares against even degrees
  have stepD : ∀ a, 10 * d a ≤ d a ^ 2 + 24 + r a := by
    intro a
    by_cases e : d a = 5
    · simp only [hr, e]; norm_num
    · have := ten_le (d a) e; omega
  have sD := sum_le_sum (fun a (_ : a ∈ univ) => stepD a)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, hsA] at sD
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at sD
  -- Step E: edges between even vertices have even degree sum
  have stepE : ∀ x y, (if G.Adj x y then d x + d y else 0 : ℕ) ≤
      10 * (if G.Adj x y then 1 else 0) + (if G.Adj x y then r x else 0) +
        (if G.Adj x y then r y else 0) := by
    intro x y
    by_cases h : G.Adj x y
    · simp only [h, if_true, hr]; have := H11 x y h; omega
    · simp [h]
  have sE := sum_le_sum (fun x (_ : x ∈ univ) => sum_le_sum (fun y (_ : y ∈ univ) => stepE x y))
  simp only [sum_add_distrib, ← mul_sum] at sE
  rw [esum, hA, wp r, wp' r] at sE
  -- Step F
  have stepF : ∀ a, 10 * d a + r a * d a ≤ d a ^ 2 + 24 + 6 * r a := by
    intro a
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (r01 a) with e | e
    · rw [e]
      have : d a ≠ 5 := fun h => by simp only [hr] at e; omega
      have := ten_le (d a) this; omega
    · rw [e]
      have : (d a : ℤ) * 11 ≤ (d a : ℤ) ^ 2 + 30 := by nlinarith [sq_nonneg (2 * (d a : ℤ) - 11)]
      have : d a * 11 ≤ d a ^ 2 + 30 := by exact_mod_cast this
      omega
  have sF := sum_le_sum (fun a (_ : a ∈ univ) => stepF a)
  rw [sum_add_distrib, ← mul_sum, hsA, sum_add_distrib, sum_add_distrib, ← mul_sum] at sF
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at sF
  have comm : (∑ a, r a * d a) = ∑ a, r a * (∑ v, if G.Adj a v then 1 else 0 : ℕ) := rfl
  omega

/-- 62 edges: some colouring loses at most 25 edges. -/
theorem edge62 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 124) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨x, y, hxy, h23⟩ := heavy124 G hA
  obtain ⟨f, hf⟩ := edge_odd G ht x y hxy
  refine ⟨f, ?_⟩
  obtain ⟨k, hk⟩ := mono_even G f
  omega






/- ## Round 2 tools: three-walks, 4-cycles, pair cut, flips, domination. -/




/-- Exact inner count. In a triangle-free graph, for any `x`, `z`, the ordered
edges inside `N(x) ∪ N(z)` are twice the three-walks from `x` to `z`. -/
lemma inner_pair (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x z : Fin 25) :
    (∑ u, ∑ v, if u ∈ univ.filter (fun w => G.Adj x w ∨ G.Adj z w) ∧
        v ∈ univ.filter (fun w => G.Adj x w ∨ G.Adj z w) ∧ G.Adj u v then 1 else 0 : ℕ) =
      2 * (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj z q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) := by
  have tri : ∀ w a b, G.Adj w a → G.Adj w b → G.Adj a b → False := fun w a b ha hb hab =>
    ht {w, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  have pt : ∀ u v, (if u ∈ univ.filter (fun w => G.Adj x w ∨ G.Adj z w) ∧
        v ∈ univ.filter (fun w => G.Adj x w ∨ G.Adj z w) ∧ G.Adj u v then 1 else 0 : ℕ) =
      (if G.Adj x u ∧ G.Adj z v ∧ G.Adj u v then 1 else 0) +
        (if G.Adj x v ∧ G.Adj z u ∧ G.Adj u v then 1 else 0) := by
    intro u v
    simp only [mem_filter, mem_univ, true_and]
    by_cases e : G.Adj u v
    · have h1 : ¬ (G.Adj x u ∧ G.Adj x v) := fun h => tri x u v h.1 h.2 e
      have h2 : ¬ (G.Adj z u ∧ G.Adj z v) := fun h => tri z u v h.1 h.2 e
      by_cases a : G.Adj x u <;> by_cases b : G.Adj z u <;> by_cases c : G.Adj x v <;>
        by_cases d : G.Adj z v <;> simp_all
    · simp [e]
  rw [sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => pt u v))]
  simp only [sum_add_distrib]
  have sw : (∑ u, ∑ v, if G.Adj x v ∧ G.Adj z u ∧ G.Adj u v then 1 else 0 : ℕ) = (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj z q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) := by
    rw [sum_comm]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    simp [G.adj_comm b a]
  rw [sw]; ring

/-- For an edge `xy`: `W3 x y + 1 = d x + d y + C4e x y`. -/
lemma W3_edge (G : SimpleGraph (Fin 25)) (x y : Fin 25) (hxy : G.Adj x y) :
    (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) + 1 = (∑ v, if G.Adj x v then 1 else 0 : ℕ) +
      (∑ v, if G.Adj y v then 1 else 0 : ℕ) + (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ ∧ p₁ ≠ y ∧ q₁ ≠ x then 1 else 0 : ℕ) := by
  have pt : ∀ a b, (if G.Adj x a ∧ G.Adj y b ∧ G.Adj a b then 1 else 0 : ℕ) +
      (if a = y ∧ b = x then 1 else 0) =
      (if b = x ∧ G.Adj x a then 1 else 0) + (if a = y ∧ G.Adj y b then 1 else 0) +
        (if G.Adj x a ∧ G.Adj y b ∧ G.Adj a b ∧ a ≠ y ∧ b ≠ x then 1 else 0) := by
    intro a b
    have hyx := hxy.symm
    by_cases ay : a = y
    · subst ay
      by_cases bx : b = x
      · subst bx; simp [hxy, hyx]
      · simp [hxy, bx]
    · by_cases bx : b = x
      · subst bx
        by_cases h : G.Adj b a <;> simp [ay, hyx, h, G.adj_comm a b]
      · simp [ay, bx]
  have s := sum_congr rfl (fun a (_ : a ∈ (univ : Finset (Fin 25))) =>
    sum_congr rfl (fun b (_ : b ∈ (univ : Finset (Fin 25))) => pt a b))
  simp only [sum_add_distrib] at s
  have c3 : (∑ a, ∑ b, if a = y ∧ b = x then 1 else 0 : ℕ) = 1 := by
    rw [sum_eq_single y]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  have c1 : (∑ a, ∑ b, if b = x ∧ G.Adj x a then 1 else 0 : ℕ) =
      ∑ v, if G.Adj x v then 1 else 0 := by
    apply sum_congr rfl; intro a _
    rw [sum_eq_single x]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  have c2 : (∑ a, ∑ b, if a = y ∧ G.Adj y b then 1 else 0 : ℕ) =
      ∑ v, if G.Adj y v then 1 else 0 := by
    rw [sum_eq_single y]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  rw [c3, c1, c2] at s
  omega

/-- Piece `N(x) ∪ N(y)` with the exact inner count, for any `x`, `y` (adjacent or
not): `2 mono + 2 W3(x,y) + #(odd vertices outside N(x) ∪ N(y)) ≤ A`.
Colour `N(x)` true and `N(y) - N(x)` false; this is proper inside the piece. -/
theorem edge_W3 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x y : Fin 25) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) + 2 * (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) +
        (∑ u, if u ∉ univ.filter (fun v => G.Adj x v ∨ G.Adj y v) then
          (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  have tri : ∀ z a b, G.Adj z a → G.Adj z b → G.Adj a b → False := fun z a b ha hb hab =>
    ht {z, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  set P := univ.filter (fun v => G.Adj x v ∨ G.Adj y v) with hP
  have hc : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → decide (G.Adj x u) ≠ decide (G.Adj x v) := by
    intro u hu v hv h
    simp only [hP, mem_filter, mem_univ, true_and] at hu hv
    by_cases a : G.Adj x u <;> by_cases b : G.Adj x v
    · exact (tri x u v a b h).elim
    · simp [a, b]
    · simp [a, b]
    · exact (tri y u v (hu.resolve_left a) (hv.resolve_left b) h).elim
  obtain ⟨f, hf⟩ := piece_bound_odd G P _ hc
  refine ⟨f, ?_⟩
  have e := inner_pair G ht x y
  rw [← hP] at e
  omega

/-- Edge piece with the 4-cycle term: for an edge `xy`,
`2 mono + 2 (d x + d y) + 2 C4e(x,y) + #(odd vertices outside N(x) ∪ N(y)) ≤ A + 2`. -/
theorem edge_C4 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x y : Fin 25)
    (hxy : G.Adj x y) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        2 * ((∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ)) +
        2 * (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ ∧ p₁ ≠ y ∧ q₁ ≠ x then 1 else 0 : ℕ) +
        (∑ u, if u ∉ univ.filter (fun v => G.Adj x v ∨ G.Adj y v) then
          (∑ v, if G.Adj u v then 1 else 0 : ℕ) % 2 else 0) ≤
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) + 2 := by
  obtain ⟨f, hf⟩ := edge_W3 G ht x y
  have := W3_edge G x y hxy
  exact ⟨f, by omega⟩





/- ### Counting identities. -/

lemma codeg_sum (G : SimpleGraph (Fin 25)) :
    (∑ x, ∑ z, (∑ p₁, if G.Adj x p₁ ∧ G.Adj z p₁ then 1 else 0 : ℕ)) = ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 := by
  have : ∀ x, (∑ z, ∑ a, if G.Adj x a ∧ G.Adj z a then 1 else 0 : ℕ) =
      ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    intro x
    rw [sum_comm]; apply sum_congr rfl; intro a _
    by_cases h : G.Adj x a
    · simp only [h, true_and, if_true]
      apply sum_congr rfl; intro z _; simp [G.adj_comm z a]
    · simp [h]
  rw [sum_congr rfl (fun x _ => this x)]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sq, sum_mul]
  apply sum_congr rfl; intro x _
  by_cases h : G.Adj x a
  · simp [h, G.adj_comm a x]
  · simp [h, G.adj_comm a x]

/-- Closed four-walks: `Σ_{xy edge} W3(x,y) = Σ_{x,b} codeg(x,b)^2`. -/
lemma W3_edge_sum (G : SimpleGraph (Fin 25)) :
    (∑ x, ∑ y, if G.Adj x y then (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) else 0 : ℕ) = ∑ x, ∑ b, (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2 := by
  apply sum_congr rfl; intro x _
  have l : (∑ y, if G.Adj x y then
        (∑ a, ∑ b, if G.Adj x a ∧ G.Adj y b ∧ G.Adj a b then 1 else 0 : ℕ) else 0) =
      ∑ y, ∑ a, ∑ b, if G.Adj x y ∧ G.Adj x a ∧ G.Adj y b ∧ G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  rw [l]
  have r : (∑ b, (∑ a, if G.Adj x a ∧ G.Adj b a then 1 else 0 : ℕ) ^ 2) =
      ∑ b, ∑ a, ∑ y, if G.Adj x y ∧ G.Adj x a ∧ G.Adj y b ∧ G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro b _
    rw [sq, sum_mul_sum]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro y _
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x a <;> by_cases h3 : G.Adj y b <;>
      by_cases h4 : G.Adj a b <;> simp [h1, h2, h3, h4, G.adj_comm b a, G.adj_comm b y]
  rw [r, sum_comm, sum_congr rfl (fun a _ => sum_comm), sum_comm]

/-- Four-cycle sum over ordered edges:
`Σ_{xy edge} C4e(x,y) + 2 Σ d^2 = Σ_{x,b} codeg(x,b)^2 + A`.
The left sum is 8 times the number of 4-cycles. -/
lemma C4e_sum (G : SimpleGraph (Fin 25)) :
    (∑ x, ∑ y, if G.Adj x y then (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ ∧ p₁ ≠ y ∧ q₁ ≠ x then 1 else 0 : ℕ) else 0 : ℕ) +
      2 * ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 =
    (∑ x, ∑ b, (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2) + ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  rw [← W3_edge_sum, ← deg_pair_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro x _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro y _
  by_cases h : G.Adj x y
  · have := W3_edge G x y h
    simp only [h, if_true]; omega
  · simp [h]

/- ### Domination (ported from the prior session, dom.lean). -/

/-- Partition lemma, inside form, from `part_bound_gen`. -/
theorem part_bound2 (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (c : Fin 25 → Bool)
    (hc : ∀ u v, G.Adj u v → p u = p v → c u ≠ c v) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if G.Adj u v ∧ p u = p v then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  obtain ⟨f, hf⟩ := part_bound_gen G p c
  refine ⟨f, ?_⟩
  have z : (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) = 0 := by
    apply sum_eq_zero; intro u _; apply sum_eq_zero; intro v _
    rw [if_neg]; rintro ⟨e, h, h'⟩; exact hc u v e h h'
  have split : (∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ p u = p v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases e : G.Adj u v <;> by_cases h : p u = p v <;> simp [e, h]
  omega
/-- Star forest lemma: `D` dominates a triangle-free graph. Hang each vertex
outside `D` on a neighbour in `D`. Some colouring has twice its monochromatic
count plus twice the number of vertices outside `D` at most the ordered edge
count. -/
theorem dom_bound (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (D : Finset (Fin 25))
    (hD : ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        2 * (∑ v, if v ∈ D then 0 else 1 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  obtain ⟨p, hpD, hpN⟩ : ∃ p : Fin 25 → Fin 25, (∀ v, v ∈ D → p v = v) ∧
      (∀ v, v ∉ D → p v ∈ D ∧ G.Adj v (p v)) := by
    refine ⟨fun v => if h : v ∈ D then v else Classical.choose (hD v h), ?_, ?_⟩
    · intro v h; simp [h]
    · intro v h
      simp only [h, dite_false]
      obtain ⟨m, a⟩ := Classical.choose_spec (hD v h)
      exact ⟨m, a⟩
  have hc : ∀ u v, G.Adj u v → p u = p v → decide (u ∈ D) ≠ decide (v ∈ D) := by
    intro u v e h
    by_cases a : u ∈ D <;> by_cases b : v ∈ D
    · rw [hpD u a, hpD v b] at h; exact (G.ne_of_adj e h).elim
    · simp [a, b]
    · simp [a, b]
    · have hu := (hpN u a).2
      have hv := (hpN v b).2
      rw [← h] at hv
      exact (ht {u, v, p u} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e, hu, hv⟩)).elim
  obtain ⟨f, hf⟩ := part_bound2 G p _ hc
  refine ⟨f, ?_⟩
  have pt : ∀ u v, (if u ∉ D ∧ v = p u then 1 else 0 : ℕ) + (if v ∉ D ∧ u = p v then 1 else 0)
      ≤ if G.Adj u v ∧ p u = p v then 1 else 0 := by
    intro u v
    by_cases a : u ∈ D <;> by_cases b : v ∈ D
    · simp [a, b]
    · by_cases h : u = p v
      · have e : G.Adj u v := by rw [h]; exact (hpN v b).2.symm
        have : p u = p v := by rw [hpD u a, h]
        rw [if_neg (fun h' => h'.1 a), if_pos ⟨b, h⟩, if_pos ⟨e, this⟩]
      · rw [if_neg (fun h' => h'.1 a), if_neg (fun h' => h h'.2)]
        exact Nat.zero_le _
    · by_cases h : v = p u
      · have e : G.Adj u v := by rw [h]; exact (hpN u a).2
        have : p u = p v := by rw [hpD v b, h]
        rw [if_pos ⟨a, h⟩, if_neg (fun h' => h'.1 b), if_pos ⟨e, this⟩]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h'.1 b)]
        exact Nat.zero_le _
    · have h1 : v ≠ p u := fun h => b (h ▸ (hpN u a).1)
      have h2 : u ≠ p v := fun h => a (h ▸ (hpN v b).1)
      simp [a, b, h1, h2]
  have s := sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin 25))) => pt u v))
  simp only [sum_add_distrib] at s
  have c1 : (∑ u, ∑ v, if u ∉ D ∧ v = p u then 1 else 0 : ℕ) =
      ∑ v, if v ∈ D then 0 else 1 := by
    apply sum_congr rfl; intro u _
    by_cases a : u ∈ D
    · simp [a]
    · rw [sum_eq_single (p u)] <;> simp [a]
  have c2 : (∑ u, ∑ v, if v ∉ D ∧ u = p v then 1 else 0 : ℕ) =
      ∑ v, if v ∈ D then 0 else 1 := by
    rw [sum_comm, ← c1]
  rw [c1, c2] at s
  omega




/-- Ore's domination bound with isolated vertices: some dominating set `D` has
`2 |D| ≤ 25 + #(isolated vertices)`. -/
theorem ore_dom (G : SimpleGraph (Fin 25)) :
    ∃ D : Finset (Fin 25), (∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w) ∧
      2 * D.card ≤ 25 + (univ.filter (fun v => ∀ w, ¬ G.Adj v w)).card := by
  set I := univ.filter (fun v : Fin 25 => ∀ w, ¬ G.Adj v w) with hI
  obtain ⟨D, hD, hmin⟩ := exists_min_image
    (univ.filter (fun D : Finset (Fin 25) => ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w))
    Finset.card ⟨univ, by simp⟩
  have hdom : ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w := (mem_filter.mp hD).2
  refine ⟨D, hdom, ?_⟩
  -- each non-isolated vertex of `D` has a neighbour outside `D`
  have out : ∀ v ∈ D, v ∉ I → ∃ w, w ∉ D ∧ G.Adj v w := by
    intro v hv hvI
    by_contra hno
    push Not at hno
    have nbr : ∃ w, G.Adj v w := by
      by_contra h; push Not at h
      exact hvI (by simp [hI, h])
    obtain ⟨w0, hw0⟩ := nbr
    have dom' : ∀ u, u ∉ D.erase v → ∃ w ∈ D.erase v, G.Adj u w := by
      intro u hu
      by_cases huv : u = v
      · subst huv
        refine ⟨w0, mem_erase.mpr ⟨(G.ne_of_adj hw0).symm, ?_⟩, hw0⟩
        by_contra h; exact absurd hw0 (hno w0 h)
      · have huD : u ∉ D := fun h => hu (mem_erase.mpr ⟨huv, h⟩)
        obtain ⟨w, hw, hwu⟩ := hdom u huD
        refine ⟨w, mem_erase.mpr ⟨?_, hw⟩, hwu⟩
        rintro rfl
        exact huD (by by_contra h; exact hno u h hwu.symm)
    have := hmin (D.erase v) (mem_filter.mpr ⟨mem_univ _, dom'⟩)
    have := card_erase_lt_of_mem hv
    omega
  -- the complement of `D` together with `I` dominates
  set D' := univ.filter (fun v => v ∉ D ∨ v ∈ I) with hD'
  have dom2 : ∀ v, v ∉ D' → ∃ w ∈ D', G.Adj v w := by
    intro v hv
    simp only [hD', mem_filter, mem_univ, true_and, not_or, not_not] at hv
    obtain ⟨w, hw, hvw⟩ := out v hv.1 hv.2
    exact ⟨w, by simp [hD', hw], hvw⟩
  have le1 := hmin D' (mem_filter.mpr ⟨mem_univ _, dom2⟩)
  have le2 : D'.card ≤ (univ.filter (fun v => v ∉ D)).card + I.card := by
    have : D' = univ.filter (fun v => v ∉ D) ∪ I := by
      ext v; simp [hD', hI]
    rw [this]; exact card_union_le _ _
  have le3 : (univ.filter (fun v => v ∉ D)).card + D.card = 25 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 25))) (fun v => v ∉ D)
    simp only [not_not, card_univ, Fintype.card_fin] at this
    have e : univ.filter (fun v => v ∈ D) = D := by ext; simp
    rw [e] at this; omega
  omega

/-- Domination close: `2 mono + 25 ≤ A + #(isolated vertices)` for some `f`. -/
theorem ore_bound (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) + 25 ≤
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
        (univ.filter (fun v => ∀ w, ¬ G.Adj v w)).card := by
  obtain ⟨D, hD, hc⟩ := ore_dom G
  obtain ⟨f, hf⟩ := dom_bound G ht D hD
  refine ⟨f, ?_⟩
  have e : (∑ v, if v ∈ D then 0 else 1 : ℕ) + D.card = 25 := by
    have h1 : (∑ v, if v ∈ D then 0 else 1 : ℕ) = (univ.filter (fun v => v ∉ D)).card := by
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl; intro v _; by_cases h : v ∈ D <;> simp [h]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 25))) (fun v => v ∉ D)
    simp only [not_not, card_univ, Fintype.card_fin] at this
    have e2 : univ.filter (fun v => v ∈ D) = D := by ext; simp
    rw [e2] at this; omega
  omega


/- ## Edge count 63 (ordered count 126)
Few isolated vertices: Ore's domination bound. Many isolated vertices: the
4-cycle term of the edge piece, summed over all edges. -/

/-- Number of isolated vertices plus number of non-isolated vertices is 25. -/
lemma iso_card (G : SimpleGraph (Fin 25)) :
    (univ.filter (fun v => ∀ w, ¬ G.Adj v w)).card +
      (∑ x, if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) = 25 := by
  rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  have : ∀ x : Fin 25, ((if ∀ w, ¬ G.Adj x w then 1 else 0 : ℕ) +
      if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) = 1 := by
    intro x
    have iff : (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 ↔ ∀ w, ¬ G.Adj x w := by
      rw [sum_eq_zero_iff]
      constructor
      · intro h w hw; have := h w (mem_univ _); simp [hw] at this
      · intro h w _; simp [h w]
    by_cases h : ∀ w, ¬ G.Adj x w
    · simp [h, iff.mpr h]
    · have : (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≠ 0 := fun e => h (iff.mp e)
      simp [h, this]
  rw [sum_congr rfl (fun x _ => this x)]
  simp

lemma codeg_self (G : SimpleGraph (Fin 25)) (x : Fin 25) :
    (∑ p₁, if G.Adj x p₁ ∧ G.Adj x p₁ then 1 else 0 : ℕ) = ∑ v, if G.Adj x v then 1 else 0 := by
  simp

lemma codeg_le (G : SimpleGraph (Fin 25)) (x b : Fin 25) :
    (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ≤ ∑ v, if G.Adj x v then 1 else 0 := by
  apply sum_le_sum; intro a _
  by_cases h : G.Adj x a <;> by_cases h' : G.Adj b a <;> simp [h, h']

lemma codeg_comm (G : SimpleGraph (Fin 25)) (x b : Fin 25) : (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) = (∑ p₁, if G.Adj b p₁ ∧ G.Adj x p₁ then 1 else 0 : ℕ) := by
  apply sum_congr rfl; intro a _; simp [and_comm]

lemma pair_count_gen (d : Fin 25 → ℕ) :
    (∑ x, ∑ b, if x ≠ b ∧ d x ≠ 0 ∧ d b ≠ 0 then 1 else 0 : ℕ) +
      (∑ x, if d x = 0 then 0 else 1) =
    (∑ x, if d x = 0 then 0 else 1) * (∑ x, if d x = 0 then 0 else 1) := by
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl; intro x _
  by_cases hx : d x = 0
  · simp [hx]
  · rw [if_neg hx, one_mul, ← add_sum_erase univ _ (mem_univ x),
      ← add_sum_erase univ (fun b => if d b = 0 then 0 else 1) (mem_univ x)]
    simp only [ne_eq, not_true_eq_false, false_and, if_false, zero_add, hx]
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro b hb
    have hb' : x ≠ b := (ne_of_mem_erase hb).symm
    by_cases h : d b = 0 <;> simp [hb', hx, h]

/-- Ordered pairs of distinct non-isolated vertices: `N * N - N`. -/
lemma pair_count (G : SimpleGraph (Fin 25)) :
    (∑ x, ∑ b, if x ≠ b ∧ (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≠ 0 ∧
        (∑ v, if G.Adj b v then 1 else 0 : ℕ) ≠ 0 then 1 else 0 : ℕ) +
      (∑ x, if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) =
    (∑ x, if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) *
      (∑ x, if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) :=
  pair_count_gen (fun x => ∑ v, if G.Adj x v then 1 else 0)

/-- `Σ_{x,b} codeg^2 + 2 (N^2 - N) + 3 A ≥ 4 Σ d^2` (from `c^2 + 2 ≥ 3 c`). -/
lemma codeg_sq_lower (G : SimpleGraph (Fin 25)) :
    4 * ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 ≤
      (∑ x, ∑ b, (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2) +
      2 * (∑ x, ∑ b, if x ≠ b ∧ (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≠ 0 ∧
        (∑ v, if G.Adj b v then 1 else 0 : ℕ) ≠ 0 then 1 else 0 : ℕ) +
      3 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) := by
  have pt : ∀ x b, 3 * (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) + (if x = b then (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2 else 0) ≤
      (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2 + 2 * (if x ≠ b ∧ (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≠ 0 ∧
        (∑ v, if G.Adj b v then 1 else 0 : ℕ) ≠ 0 then 1 else 0 : ℕ) +
        3 * (if x = b then (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) else 0) := by
    intro x b
    by_cases e : x = b
    · simp [e]; ring_nf; omega
    · simp only [e, if_false, ne_eq, not_false_eq_true, true_and]
      by_cases c0 : (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) = 0
      · simp [c0]
      · have h1 := codeg_le G x b
        have h2 := codeg_le G b x
        rw [← codeg_comm] at h2
        have dx : (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≠ 0 := by omega
        have db : (∑ v, if G.Adj b v then 1 else 0 : ℕ) ≠ 0 := by omega
        simp only [dx, db, not_false_eq_true, and_self, if_true]
        set c := (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ)
        rcases Nat.lt_or_ge c 2 with h | h
        · interval_cases c <;> simp_all
        · nlinarith
  have s := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 25))) =>
    sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin 25))) => pt x b))
  simp only [sum_add_distrib, ← mul_sum] at s
  have d1 : (∑ x, ∑ b, if x = b then (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2 else 0 : ℕ) =
      ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 := by
    apply sum_congr rfl; intro x _; rw [sum_ite_eq]; simp [codeg_self]
  have d2 : (∑ x, ∑ b, if x = b then (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    apply sum_congr rfl; intro x _; rw [sum_ite_eq]; simp [codeg_self]
  rw [d1, d2, codeg_sum] at s
  omega

lemma sq_lower36 (G : SimpleGraph (Fin 25)) :
    12 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤
      (∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2) +
      36 * (∑ x, if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro x _
  set d := (∑ v, if G.Adj x v then 1 else 0 : ℕ)
  by_cases h : d = 0
  · simp [h]
  · simp only [h, if_false, mul_one]
    nlinarith [sq_nonneg ((d : ℤ) - 6)]

/-- 63 edges: some colouring loses at most 25 edges. Only triangle-free is used. -/
theorem edge63 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 126) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  have ic := iso_card G
  set N := (∑ x, if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) with hN
  by_cases big : 23 ≤ N
  · obtain ⟨f, hf⟩ := ore_bound G ht
    refine ⟨f, ?_⟩
    obtain ⟨k, hk⟩ := mono_even G f
    omega
  by_contra hno
  push Not at hno
  -- every edge has `s + C4e ≤ 12`
  have edge : ∀ x y, G.Adj x y →
      (∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ) +
        (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ ∧ p₁ ≠ y ∧ q₁ ≠ x then 1 else 0 : ℕ) ≤ 12 := by
    intro x y hxy
    obtain ⟨f, hf⟩ := edge_C4 G ht x y hxy
    obtain ⟨k, hk⟩ := mono_even G f
    have := hno f
    omega
  have esum : (∑ x, ∑ y, if G.Adj x y then
      ((∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ)) +
        (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ ∧ p₁ ≠ y ∧ q₁ ≠ x then 1 else 0 : ℕ) else 0 : ℕ) ≤ 12 * ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [mul_sum]; apply sum_le_sum; intro x _
    rw [mul_sum]; apply sum_le_sum; intro y _
    by_cases h : G.Adj x y
    · simp only [h, if_true, mul_one]; exact edge x y h
    · simp [h]
  have split : (∑ x, ∑ y, if G.Adj x y then
      ((∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ)) +
        (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ ∧ p₁ ≠ y ∧ q₁ ≠ x then 1 else 0 : ℕ) else 0 : ℕ) =
      (∑ x, ∑ y, if G.Adj x y then (∑ v, if G.Adj x v then 1 else 0 : ℕ) +
        (∑ v, if G.Adj y v then 1 else 0 : ℕ) else 0) +
      (∑ x, ∑ y, if G.Adj x y then (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ ∧ p₁ ≠ y ∧ q₁ ≠ x then 1 else 0 : ℕ) else 0 : ℕ) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  have dps := deg_pair_sum G
  have c4s := C4e_sum G
  have csl := codeg_sq_lower G
  have pc := pair_count G
  have s36 := sq_lower36 G
  rw [← hN] at pc s36
  have hNN : N * N ≤ 22 * N := Nat.mul_le_mul_right N (by omega)
  omega





/- ## Edge count 64 (ordered count 128), lemma EDGE64 of solver 2.
No isolated vertex: Ore. Some isolated vertex `z`: per-vertex sum of squared
codegrees against the edge piece bound `W3 ≤ 12`. Uses degrees at most 11. -/

lemma W3_vertex_sum (G : SimpleGraph (Fin 25)) (x : Fin 25) :
    (∑ y, if G.Adj x y then (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) else 0 : ℕ) = ∑ b, (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2 := by
  have := W3_edge_sum G
  have l : (∑ y, if G.Adj x y then
        (∑ a, ∑ b, if G.Adj x a ∧ G.Adj y b ∧ G.Adj a b then 1 else 0 : ℕ) else 0) =
      ∑ y, ∑ a, ∑ b, if G.Adj x y ∧ G.Adj x a ∧ G.Adj y b ∧ G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y <;> simp [h]
  rw [l]
  have r : (∑ b, (∑ a, if G.Adj x a ∧ G.Adj b a then 1 else 0 : ℕ) ^ 2) =
      ∑ b, ∑ a, ∑ y, if G.Adj x y ∧ G.Adj x a ∧ G.Adj y b ∧ G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro b _
    rw [sq, sum_mul_sum]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro y _
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x a <;> by_cases h3 : G.Adj y b <;>
      by_cases h4 : G.Adj a b <;> simp [h1, h2, h3, h4, G.adj_comm b a, G.adj_comm b y]
  rw [r, sum_comm, sum_congr rfl (fun a _ => sum_comm), sum_comm]

lemma codeg_row (G : SimpleGraph (Fin 25)) (x : Fin 25) :
    (∑ b, (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ)) = ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
  rw [sum_comm]; apply sum_congr rfl; intro a _
  by_cases h : G.Adj x a
  · simp only [h, true_and, if_true]
    apply sum_congr rfl; intro z _; simp [G.adj_comm z a]
  · simp [h]

lemma s_le (G : SimpleGraph (Fin 25)) (x : Fin 25) :
    (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) ≤
      25 * ∑ v, if G.Adj x v then 1 else 0 := by
  rw [mul_sum]; apply sum_le_sum; intro a _
  by_cases h : G.Adj x a
  · simp only [h, if_true, mul_one]
    calc (∑ v, if G.Adj a v then 1 else 0 : ℕ) ≤ ∑ _v : Fin 25, 1 :=
          sum_le_sum (fun v _ => by split_ifs <;> simp)
      _ = 25 := by simp
  · simp [h]

/-- Per vertex: with an isolated vertex `z` and `W3 ≤ W` on all edges,
`3 s x + d x ^ 2 ≤ (W + 1) d x + 46` for each non-isolated `x`. -/
lemma vertex_W (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (W : ℕ) (z : Fin 25)
    (hz : ∀ w, ¬ G.Adj z w) (hW : ∀ x y, G.Adj x y → (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) ≤ W) (x : Fin 25)
    (hx : (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≠ 0) :
    3 * (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) +
      (∑ v, if G.Adj x v then 1 else 0 : ℕ) ^ 2 ≤
    (W + 1) * (∑ v, if G.Adj x v then 1 else 0 : ℕ) + 46 := by
  have tri : ∀ w a b, G.Adj w a → G.Adj w b → G.Adj a b → False := fun w a b ha hb hab =>
    ht {w, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  set d := (∑ v, if G.Adj x v then 1 else 0 : ℕ) with hd
  have xz : x ≠ z := by
    rintro rfl
    apply hx; rw [hd]; apply sum_eq_zero; intro v _; simp [hz v]
  have zx : ¬ G.Adj x z := fun h => hz x h.symm
  -- upper bound from the edge piece
  have up : (∑ b, (∑ p₁, if G.Adj x p₁ ∧ G.Adj b p₁ then 1 else 0 : ℕ) ^ 2) ≤ W * d := by
    rw [← W3_vertex_sum, hd, mul_sum]
    apply sum_le_sum; intro y _
    by_cases h : G.Adj x y
    · simp only [h, if_true, mul_one]; exact hW x y h
    · simp [h]
  -- pointwise lower bound
  have pt : ∀ w, 3 * (∑ p₁, if G.Adj x p₁ ∧ G.Adj w p₁ then 1 else 0 : ℕ) + (if w = x then (∑ p₁, if G.Adj x p₁ ∧ G.Adj w p₁ then 1 else 0 : ℕ) ^ 2 else 0) ≤
      (∑ p₁, if G.Adj x p₁ ∧ G.Adj w p₁ then 1 else 0 : ℕ) ^ 2 + 2 * (if w ≠ x ∧ ¬ G.Adj x w ∧ w ≠ z then 1 else 0 : ℕ) +
        3 * (if w = x then (∑ p₁, if G.Adj x p₁ ∧ G.Adj w p₁ then 1 else 0 : ℕ) else 0) := by
    intro w
    by_cases e : w = x
    · simp [e]; ring_nf; omega
    · by_cases c0 : (∑ p₁, if G.Adj x p₁ ∧ G.Adj w p₁ then 1 else 0 : ℕ) = 0
      · simp [c0]
      · have nadj : ¬ G.Adj x w := by
          intro h; apply c0; apply sum_eq_zero; intro a _
          rw [if_neg]; rintro ⟨h1, h2⟩; exact (tri x w a h h1 h2).elim
        have nz : w ≠ z := by
          rintro rfl; apply c0; apply sum_eq_zero; intro a _
          rw [if_neg]; rintro ⟨_, h2⟩; exact hz a h2
        simp only [e, nadj, nz, if_false, ne_eq, not_false_eq_true, and_self, if_true]
        set c := (∑ p₁, if G.Adj x p₁ ∧ G.Adj w p₁ then 1 else 0 : ℕ)
        rcases Nat.lt_or_ge c 2 with h | h
        · interval_cases c <;> simp_all
        · nlinarith
  have s := sum_le_sum (fun w (_ : w ∈ (univ : Finset (Fin 25))) => pt w)
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true] at s
  rw [codeg_row, codeg_self] at s
  -- count of the other vertices
  have cnt : (∑ w, if w ≠ x ∧ ¬ G.Adj x w ∧ w ≠ z then 1 else 0 : ℕ) + d + 2 = 25 := by
    have p : ∀ w, ((if w ≠ x ∧ ¬ G.Adj x w ∧ w ≠ z then 1 else 0 : ℕ) +
        (if G.Adj x w then 1 else 0) + (if w = x then 1 else 0) + (if w = z then 1 else 0)) = 1 := by
      intro w
      by_cases e1 : w = x
      · subst e1; simp [xz]
      · by_cases e2 : w = z
        · subst e2; simp [e1, zx]
        · by_cases h : G.Adj x w <;> simp [e1, e2, h]
    have := sum_congr rfl (fun w (_ : w ∈ (univ : Finset (Fin 25))) => p w)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at this
    rw [hd]; omega
  rw [← hd] at s
  have : (W + 1) * d = W * d + d := by ring
  omega

lemma per_arith (s d : ℕ) (hd : d ≤ 11) (vb : 3 * s + d ^ 2 ≤ (12 + 1) * d + 46) :
    s + 10 * d ≤ d ^ 2 + 53 * 1 := by
  interval_cases d <;> omega

/-- 64 edges: some colouring loses at most 25 edges. Uses triangle-free and
degrees at most 11. -/
theorem edge64 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 11)
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 128) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  have ic := iso_card G
  set N := (∑ x, if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) with hN
  by_cases big : 25 ≤ N
  · obtain ⟨f, hf⟩ := ore_bound G ht
    refine ⟨f, ?_⟩
    obtain ⟨k, hk⟩ := mono_even G f
    omega
  by_contra hno
  push Not at hno
  have hW : ∀ x y, G.Adj x y → (∑ p₁, ∑ q₁, if G.Adj x p₁ ∧ G.Adj y q₁ ∧ G.Adj p₁ q₁ then 1 else 0 : ℕ) ≤ 12 := by
    intro x y _
    by_contra h
    obtain ⟨f, hf⟩ := edge_W3 G ht x y
    obtain ⟨k, hk⟩ := mono_even G f
    have := hno f
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ∈ univ.filter (fun v => ∀ w, ¬ G.Adj v w) := by
    apply Finset.card_pos.mp; omega
  have hz' : ∀ w, ¬ G.Adj z w := (mem_filter.mp hz).2
  have dg : ∀ x, (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≤ 11 := by
    intro x
    have h := hdeg x
    have e : G.degree x = ∑ v, if G.Adj x v then 1 else 0 := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    omega
  have per : ∀ x, (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) +
      10 * (∑ v, if G.Adj x v then 1 else 0 : ℕ) ≤
      (∑ v, if G.Adj x v then 1 else 0 : ℕ) ^ 2 +
        53 * (if (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0 then 0 else 1) := by
    intro x
    have sl := s_le G x
    by_cases h0 : (∑ v, if G.Adj x v then 1 else 0 : ℕ) = 0
    · rw [h0] at sl ⊢; simp at sl ⊢; omega
    · have vb := vertex_W G ht 12 z hz' hW x h0
      have d11 := dg x
      rw [if_neg h0]
      exact per_arith _ _ d11 vb
  have tot := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 25))) => per x)
  simp only [sum_add_distrib, ← mul_sum] at tot
  rw [sum_nbhd] at tot
  rw [← hN] at tot
  omega
/- ## Maximal triangle-free supergraph (SAT). -/

/-- Adding an edge between two vertices with no common neighbour keeps the
graph triangle-free. -/
lemma sup_edge_tf (H : SimpleGraph (Fin 25)) (ht : H.CliqueFree 3) (u v : Fin 25)
    (hnc : ∀ w, H.Adj u w → H.Adj v w → False) : (H ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
  intro t htc
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp htc
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab hac hbc
  have nc : ∀ w, H.Adj w u → H.Adj w v → False := fun w h1 h2 => hnc w h1.symm h2.symm
  rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, nab⟩ <;>
  rcases hac with hac | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, nac⟩ <;>
  rcases hbc with hbc | ⟨⟨h3, h4⟩ | ⟨h3, h4⟩, nbc⟩ <;>
  subst_vars <;>
  first
  | exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  | contradiction
  | exact hnc _ ‹_› ‹_›
  | exact nc _ ‹_› ‹_›
  | exact hnc _ ‹_› (H.symm ‹_›)
  | exact nc _ ‹_› (H.symm ‹_›)
  | exact hnc _ (H.symm ‹_›) ‹_›
  | exact H.loopless.irrefl _ ‹_›
  | (apply hnc a <;> first | assumption | exact SimpleGraph.Adj.symm (by assumption))
  | (apply hnc b <;> first | assumption | exact SimpleGraph.Adj.symm (by assumption))
  | (apply hnc c <;> first | assumption | exact SimpleGraph.Adj.symm (by assumption))

/-- A supergraph with one more edge `uv` has fewer ordered non-adjacent pairs. -/
lemma nonEdges_lt (H K : SimpleGraph (Fin 25)) (hle : H ≤ K) (u v : Fin 25) (huv : u ≠ v)
    (hn : ¬ H.Adj u v) (hK : K.Adj u v) :
    (∑ a, ∑ b, if a ≠ b ∧ ¬ K.Adj a b then 1 else 0 : ℕ) <
      ∑ a, ∑ b, if a ≠ b ∧ ¬ H.Adj a b then 1 else 0 := by
  apply sum_lt_sum
  · intro a _
    apply sum_le_sum
    intro b _
    by_cases h : a ≠ b ∧ ¬ K.Adj a b
    · have : a ≠ b ∧ ¬ H.Adj a b := ⟨h.1, fun h' => h.2 (hle h')⟩
      simp only [if_pos h, if_pos this, le_refl]
    · simp only [if_neg h]; exact Nat.zero_le _
  · refine ⟨u, mem_univ _, ?_⟩
    apply sum_lt_sum
    · intro b _
      by_cases h : u ≠ b ∧ ¬ K.Adj u b
      · have : u ≠ b ∧ ¬ H.Adj u b := ⟨h.1, fun h' => h.2 (hle h')⟩
        simp only [if_pos h, if_pos this, le_refl]
      · simp only [if_neg h]; exact Nat.zero_le _
    · refine ⟨v, mem_univ _, ?_⟩
      have h1 : ¬ (u ≠ v ∧ ¬ K.Adj u v) := fun h => h.2 hK
      have h2 : u ≠ v ∧ ¬ H.Adj u v := ⟨huv, hn⟩
      simp only [if_neg h1, if_pos h2]
      exact Nat.zero_lt_one

/-- Every triangle-free graph lies below a maximal triangle-free graph
(lemma SAT). Induction on the number of non-adjacent pairs. -/
theorem exists_maxTF (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) :
    ∃ H : SimpleGraph (Fin 25), G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ u v, u ≠ v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj w v) := by
  suffices key : ∀ n, ∀ H : SimpleGraph (Fin 25),
      (∑ a, ∑ b, if a ≠ b ∧ ¬ H.Adj a b then 1 else 0 : ℕ) = n → G ≤ H → H.CliqueFree 3 →
      ∃ H' : SimpleGraph (Fin 25), G ≤ H' ∧ H'.CliqueFree 3 ∧
        (∀ u v, u ≠ v → ¬ H'.Adj u v → ∃ w, H'.Adj u w ∧ H'.Adj w v) from
    key _ G rfl le_rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hn hGH htH
    by_cases hm : ∀ u v, u ≠ v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj w v
    · exact ⟨H, hGH, htH, hm⟩
    · simp only [not_forall] at hm
      obtain ⟨u, v, huv, hadj, hno⟩ := hm
      have hnc : ∀ w, H.Adj u w → H.Adj v w → False :=
        fun w h1 h2 => hno ⟨w, h1, h2.symm⟩
      have le : H ≤ H ⊔ SimpleGraph.edge u v := le_sup_left
      have hK : (H ⊔ SimpleGraph.edge u v).Adj u v :=
        Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
      have hlt := nonEdges_lt H (H ⊔ SimpleGraph.edge u v) le u v huv hadj hK
      rw [hn] at hlt
      exact ih _ hlt (H ⊔ SimpleGraph.edge u v) rfl (hGH.trans le)
        (sup_edge_tf H htH u v hnc)

/-- A colouring loses at most as much in a subgraph. -/
lemma mono_le_of_le (G H : SimpleGraph (Fin 25)) (hle : G ≤ H) (f : Fin 25 → Bool) :
    (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if H.Adj u v ∧ f u = f v then 1 else 0 := by
  apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
  by_cases h : G.Adj u v ∧ f u = f v
  · have : H.Adj u v ∧ f u = f v := ⟨hle h.1, h.2⟩
    simp [h, this]
  · simp [h]

/-- No vertex-deleted subgraph maps to the five-cycle: inherited by supergraphs. -/
lemma noC5_of_le (G H : SimpleGraph (Fin 25)) (hle : G ≤ H)
    (hf : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) :
    ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u :=
  fun x ⟨g, hg⟩ => hf x ⟨g, fun u v hu hv h => hg u v hu hv (hle h)⟩

/-- DOMMAX. In a maximal triangle-free graph the neighbourhood of a vertex of
minimum degree `δ` dominates. So `2 mono + 2 (25 - δ) ≤ A`, and `25 δ ≤ A`.
For `A ≤ 142` this gives `mono ≤ 50`. -/
theorem dommax (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (hm : (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v))
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 142) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨v, -, hv⟩ := exists_min_image (univ : Finset (Fin 25))
    (fun x => (∑ y, if G.Adj x y then 1 else 0 : ℕ)) ⟨0, mem_univ _⟩
  set D := univ.filter (fun y => G.Adj v y) with hDdef
  have hD : ∀ u, u ∉ D → ∃ w ∈ D, G.Adj u w := by
    intro u hu
    have hu' : ¬ G.Adj v u := by simpa [hDdef] using hu
    by_cases e : u = v
    · subst e
      obtain ⟨z, hz⟩ : ∃ z : Fin 25, u ≠ z := by
        by_cases h0 : u = 0
        · exact ⟨1, by subst h0; decide⟩
        · exact ⟨0, h0⟩
      by_cases a : G.Adj u z
      · exact ⟨z, by simp [hDdef, a], a⟩
      · obtain ⟨w, h1, _⟩ := hm u z hz a
        exact ⟨w, by simp [hDdef, h1], h1⟩
    · obtain ⟨w, h1, h2⟩ := hm u v e (fun h => hu' h.symm)
      exact ⟨w, by simp [hDdef, h2.symm], h1⟩
  obtain ⟨f, hf⟩ := dom_bound G ht D hD
  have cnt : (∑ y, if y ∈ D then 0 else 1 : ℕ) + (∑ y, if G.Adj v y then 1 else 0 : ℕ) = 25 := by
    rw [← sum_add_distrib]
    have : ∀ y, ((if y ∈ D then 0 else 1 : ℕ) + if G.Adj v y then 1 else 0) = 1 := by
      intro y; by_cases h : G.Adj v y <;> simp [hDdef, h]
    rw [sum_congr rfl (fun y _ => this y)]
    simp
  have low : ∑ x : Fin 25, (∑ y, if G.Adj v y then 1 else 0 : ℕ) ≤
      ∑ x : Fin 25, (∑ y, if G.Adj x y then 1 else 0 : ℕ) :=
    sum_le_sum (fun x _ => hv x (mem_univ x))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at low
  obtain ⟨k, hk⟩ := mono_even G f
  exact ⟨f, by omega⟩



/-- The case split of `main` (with all closed ranges) for one fixed graph. -/
theorem leaf_at (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hdeg : ∀ v, G.degree v ≤ 11)
    (h1 : 597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
      129 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
      ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ))
    (h2 : 597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
      200 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 245 →
      ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) := by
  by_cases c5 : 597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ)
  swap
  · exact few_c5 G ht (by omega)
  have even := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
  by_cases a : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 100
  · exact sparse G a
  by_cases a' : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 120
  · exact edge_piece G ht (by omega) a'
  by_cases e1 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 122
  · exact edge61 G ht e1
  by_cases e2 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 124
  · exact edge62 G ht e2
  by_cases e3 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 126
  · exact edge63 G ht e3
  by_cases e4 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 128
  · exact edge64 G ht hdeg e4
  by_cases b : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199
  · exact h1 c5 (by omega) b
  by_cases c : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 245
  · exact h2 c5 (by omega) c
  by_cases e : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 249
  · exact dense_edge G ht (by omega)
  · exact dense G ht (by omega)

/- ## Edge count 72 for maximal graphs (lemma MAX72 of solver 3).
Tools: the partition lemma with the parity of the out-degree of each part. -/

theorem part_bound_par (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (c : Fin 25 → Bool) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ j, (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) % 2) ≤
      (∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 : ℕ) +
        2 * (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) := by
  obtain ⟨s, -, hmin⟩ := exists_min_image (univ : Finset (Fin 25 → Bool))
    (fun s => (∑ u, ∑ v, if G.Adj u v ∧ xor (c u) (s (p u)) = xor (c v) (s (p v))
      then 1 else 0 : ℕ))
    ⟨fun _ => true, mem_univ _⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin 25 → Bool, f = fun v => xor (c v) (s (p v)) := ⟨_, rfl⟩
  refine ⟨f, ?_⟩
  have opt : ∀ (g t : Fin 25 → Bool), (∀ v, g v = xor (c v) (t (p v))) →
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
        ∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 := by
    intro g t ht
    have : g = fun v => xor (c v) (t (p v)) := funext ht
    subst this
    rw [hf]
    exact hmin t (mem_univ t)
  have same : ∀ u v, p u = p v → (f u = f v ↔ c u = c v) := by
    intro u v h
    rw [hf]
    simp only [h]
    cases c u <;> cases c v <;> cases s (p v) <;> simp
  have loc : ∀ j, 2 * (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v
        then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) % 2 ≤
      ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 := by
    intro j
    obtain ⟨g, hg⟩ : ∃ g : Fin 25 → Bool, ∀ v, g v = if p v = j then !f v else f v :=
      ⟨_, fun _ => rfl⟩
    have h1 := flip_part G p j f g hg
    have h2 := flip_sum G p j f g hg
    have h3 := opt g (Function.update s j (!s j)) (fun v => by
      rw [hg v]
      by_cases h : p v = j
      · rw [if_pos h]; simp only [hf]; rw [h, Function.update_self]
        cases c v <;> cases s j <;> rfl
      · rw [if_neg h]; simp only [hf]; rw [Function.update_of_ne h])
    omega
  have eqM : (∑ j, ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v
      then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 := by
    rw [sum_comm, ← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [sum_comm, ← sum_add_distrib]; apply sum_congr rfl; intro v _
    rw [sum_eq_single (p u)]
    · by_cases e : G.Adj u v
      · by_cases h : p u = p v
        · have := same u v h
          by_cases hc : c u = c v
          · have hf' : f u = f v := this.mpr hc
            simp [e, h, hc, hf']
          · have hf' : f u ≠ f v := fun k => hc (this.mp k)
            simp [e, h, hc, hf']
        · simp [e, h, Ne.symm h]
      · simp [e]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have eqC : (∑ j, ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _
    rw [sum_comm]; apply sum_congr rfl; intro v _
    rw [sum_eq_single (p u)]
    · by_cases e : G.Adj u v
      · by_cases h : p u = p v
        · simp [e, h]
        · simp [e, h, Ne.symm h]
      · simp [e]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have tot := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 25))) => loc j)
  rw [sum_add_distrib, ← mul_sum, eqC] at tot
  omega

/-- `part_bound2` with the parity term. -/
theorem part_bound2_par (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (c : Fin 25 → Bool)
    (hc : ∀ u v, G.Adj u v → p u = p v → c u ≠ c v) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ j, (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) % 2) +
        (∑ u, ∑ v, if G.Adj u v ∧ p u = p v then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  obtain ⟨f, hf⟩ := part_bound_par G p c
  refine ⟨f, ?_⟩
  have z : (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) = 0 := by
    apply sum_eq_zero; intro u _; apply sum_eq_zero; intro v _
    rw [if_neg]; rintro ⟨e, h, h'⟩; exact hc u v e h h'
  have split : (∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ p u = p v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases e : G.Adj u v <;> by_cases h : p u = p v <;> simp [e, h]
  omega

/-- `dom_bound` for a given hanging map `p`, with the parity term of
`part_bound_par`. -/
theorem dom_par (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (D : Finset (Fin 25))
    (p : Fin 25 → Fin 25) (hpD : ∀ v, v ∈ D → p v = v)
    (hpN : ∀ v, v ∉ D → p v ∈ D ∧ G.Adj v (p v)) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ j, (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) % 2) +
        2 * (∑ v, if v ∈ D then 0 else 1 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  have hc : ∀ u v, G.Adj u v → p u = p v → decide (u ∈ D) ≠ decide (v ∈ D) := by
    intro u v e h
    by_cases a : u ∈ D <;> by_cases b : v ∈ D
    · rw [hpD u a, hpD v b] at h; exact (G.ne_of_adj e h).elim
    · simp [a, b]
    · simp [a, b]
    · have hu := (hpN u a).2
      have hv := (hpN v b).2
      rw [← h] at hv
      exact (ht {u, v, p u} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e, hu, hv⟩)).elim
  obtain ⟨f, hf⟩ := part_bound2_par G p _ hc
  refine ⟨f, ?_⟩
  have pt : ∀ u v, (if u ∉ D ∧ v = p u then 1 else 0 : ℕ) + (if v ∉ D ∧ u = p v then 1 else 0)
      ≤ if G.Adj u v ∧ p u = p v then 1 else 0 := by
    intro u v
    by_cases a : u ∈ D <;> by_cases b : v ∈ D
    · simp [a, b]
    · by_cases h : u = p v
      · have e : G.Adj u v := by rw [h]; exact (hpN v b).2.symm
        have : p u = p v := by rw [hpD u a, h]
        rw [if_neg (fun h' => h'.1 a), if_pos ⟨b, h⟩, if_pos ⟨e, this⟩]
      · rw [if_neg (fun h' => h'.1 a), if_neg (fun h' => h h'.2)]
        exact Nat.zero_le _
    · by_cases h : v = p u
      · have e : G.Adj u v := by rw [h]; exact (hpN u a).2
        have : p u = p v := by rw [hpD v b, h]
        rw [if_pos ⟨a, h⟩, if_neg (fun h' => h'.1 b), if_pos ⟨e, this⟩]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h'.1 b)]
        exact Nat.zero_le _
    · have h1 : v ≠ p u := fun h => b (h ▸ (hpN u a).1)
      have h2 : u ≠ p v := fun h => a (h ▸ (hpN v b).1)
      simp [a, b, h1, h2]
  have s := sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin 25))) => pt u v))
  simp only [sum_add_distrib] at s
  have c1 : (∑ u, ∑ v, if u ∉ D ∧ v = p u then 1 else 0 : ℕ) =
      ∑ v, if v ∈ D then 0 else 1 := by
    apply sum_congr rfl; intro u _
    by_cases a : u ∈ D
    · simp [a]
    · rw [sum_eq_single (p u)] <;> simp [a]
  have c2 : (∑ u, ∑ v, if v ∉ D ∧ u = p v then 1 else 0 : ℕ) =
      ∑ v, if v ∈ D then 0 else 1 := by
    rw [sum_comm, ← c1]
  rw [c1, c2] at s
  omega


/-- Parity of the out-degree of a part: it is the parity of the degree sum of
the part (edges inside the part count twice). -/
lemma out_parity (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (j : Fin 25) :
    (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) % 2 =
      (∑ u, if p u = j then (∑ v, if G.Adj u v then 1 else 0 : ℕ) else 0) % 2 := by
  let M : SimpleGraph (Fin 25) := {
    Adj := fun u v => G.Adj u v ∧ p u = j ∧ p v = j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have ev := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum M
  have eM : (∑ u, ∑ v, if M.Adj u v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v ∧ p u = j ∧ p v = j then 1 else 0 := rfl
  have split : (∑ u, if p u = j then (∑ v, if G.Adj u v then 1 else 0 : ℕ) else 0) =
      (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) +
      ∑ u, ∑ v, if G.Adj u v ∧ p u = j ∧ p v = j then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    by_cases h : p u = j
    · rw [if_pos h, ← sum_add_distrib]; apply sum_congr rfl; intro v _
      by_cases e : G.Adj u v <;> by_cases b : p v = j <;> simp [e, b, h]
    · simp [h]
  rw [split]
  omega

/-- Lemma MAX72 (solver 3). A maximal triangle-free graph with 72 edges has a
cut with loss at most 25. Minimum degree at most 4: the DOMMAX inequality.
Minimum degree 5 at `v`: hang the vertices outside `D = N(v)` on `D`, with `v`
hung on `u1` or on `u2`. The degree sums of the part of `u1` differ by
`d v = 5`, so one of the two partitions has a part with odd out-degree. -/
theorem max72 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (hm : (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v))
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 144) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨v, -, hv⟩ := exists_min_image (univ : Finset (Fin 25))
    (fun x => (∑ y, if G.Adj x y then 1 else 0 : ℕ)) ⟨0, mem_univ _⟩
  set D := univ.filter (fun y => G.Adj v y) with hDdef
  have low : ∑ x : Fin 25, (∑ y, if G.Adj v y then 1 else 0 : ℕ) ≤
      ∑ x : Fin 25, (∑ y, if G.Adj x y then 1 else 0 : ℕ) :=
    sum_le_sum (fun x _ => hv x (mem_univ x))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at low
  have cnt : (∑ y, if y ∈ D then 0 else 1 : ℕ) + (∑ y, if G.Adj v y then 1 else 0 : ℕ) = 25 := by
    rw [← sum_add_distrib]
    have : ∀ y, ((if y ∈ D then 0 else 1 : ℕ) + if G.Adj v y then 1 else 0) = 1 := by
      intro y; by_cases h : G.Adj v y <;> simp [hDdef, h]
    rw [sum_congr rfl (fun y _ => this y)]
    simp
  have hcardD : D.card = (∑ y, if G.Adj v y then 1 else 0 : ℕ) := by
    rw [hDdef, card_filter]
  -- every vertex other than v outside D has a neighbour in D
  have hDom : ∀ w, w ∉ D → w ≠ v → ∃ x ∈ D, G.Adj w x := by
    intro w hw e
    have hw' : ¬ G.Adj v w := by simpa [hDdef] using hw
    obtain ⟨x, h1, h2⟩ := hm w v e (fun h => hw' h.symm)
    exact ⟨x, by simp [hDdef, h2.symm], h1⟩
  by_cases d4 : (∑ y, if G.Adj v y then 1 else 0 : ℕ) ≤ 4
  · -- DOMMAX inequality
    have hD : ∀ u, u ∉ D → ∃ w ∈ D, G.Adj u w := by
      intro u hu
      by_cases e : u = v
      · subst e
        obtain ⟨z, hz⟩ : ∃ z : Fin 25, u ≠ z := by
          by_cases h0 : u = 0
          · exact ⟨1, by subst h0; decide⟩
          · exact ⟨0, h0⟩
        by_cases a : G.Adj u z
        · exact ⟨z, by simp [hDdef, a], a⟩
        · obtain ⟨w, h1, _⟩ := hm u z hz a
          exact ⟨w, by simp [hDdef, h1], h1⟩
      · exact hDom u hu e
    obtain ⟨f, hf⟩ := dom_bound G ht D hD
    obtain ⟨k, hk⟩ := mono_even G f
    exact ⟨f, by omega⟩
  have d5 : (∑ y, if G.Adj v y then 1 else 0 : ℕ) = 5 := by omega
  obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
  have a1 : G.Adj v u1 := (mem_filter.mp hu1).2
  have a2 : G.Adj v u2 := (mem_filter.mp hu2).2
  have vD : v ∉ D := by simp [hDdef]
  obtain ⟨p1, p1D, p1N, hv1⟩ : ∃ p1 : Fin 25 → Fin 25, (∀ w, w ∈ D → p1 w = w) ∧
      (∀ w, w ∉ D → p1 w ∈ D ∧ G.Adj w (p1 w)) ∧ p1 v = u1 := by
    refine ⟨fun w => if hw : w ∈ D then w else if e : w = v then u1
      else Classical.choose (hDom w hw e), ?_, ?_, ?_⟩
    · intro w hw; simp [hw]
    · intro w hw
      by_cases e : w = v
      · subst e; simp only [dif_neg hw]; simp only [dite_true]; exact ⟨hu1, a1⟩
      · simp only [dif_neg hw, dif_neg e]
        exact Classical.choose_spec (hDom w hw e)
    · simp only [dif_neg vD]; simp
  obtain ⟨p2, p2v, p2o⟩ : ∃ p2 : Fin 25 → Fin 25, p2 v = u2 ∧ ∀ w, w ≠ v → p2 w = p1 w :=
    ⟨Function.update p1 v u2, Function.update_self _ _ _,
      fun w e => Function.update_of_ne e _ _⟩
  have p2D : ∀ w, w ∈ D → p2 w = w := by
    intro w hw
    have : w ≠ v := fun h => vD (h ▸ hw)
    rw [p2o w this]; exact p1D w hw
  have p2N : ∀ w, w ∉ D → p2 w ∈ D ∧ G.Adj w (p2 w) := by
    intro w hw
    by_cases e : w = v
    · subst e; rw [p2v]; exact ⟨hu2, a2⟩
    · rw [p2o w e]; exact p1N w hw
  -- degree sums of the part of u1
  have dsum : (∑ u, if p1 u = u1 then (∑ y, if G.Adj u y then 1 else 0 : ℕ) else 0) =
      (∑ u, if p2 u = u1 then (∑ y, if G.Adj u y then 1 else 0 : ℕ) else 0) +
        (∑ y, if G.Adj v y then 1 else 0 : ℕ) := by
    have n2 : ¬ p2 v = u1 := by rw [p2v]; exact Ne.symm hne
    have rest : (∑ u ∈ univ.erase v, if p1 u = u1 then (∑ y, if G.Adj u y then 1 else 0 : ℕ) else 0) =
        ∑ u ∈ univ.erase v, if p2 u = u1 then (∑ y, if G.Adj u y then 1 else 0 : ℕ) else 0 := by
      apply sum_congr rfl; intro u hu
      have : u ≠ v := (mem_erase.mp hu).1
      rw [p2o u this]
    have e1 := add_sum_erase univ
      (fun u => if p1 u = u1 then (∑ y, if G.Adj u y then 1 else 0 : ℕ) else 0) (mem_univ v)
    have e2 := add_sum_erase univ
      (fun u => if p2 u = u1 then (∑ y, if G.Adj u y then 1 else 0 : ℕ) else 0) (mem_univ v)
    simp only [if_pos hv1, if_neg n2] at e1 e2
    omega
  have par1 := out_parity G p1 u1
  have par2 := out_parity G p2 u1
  have odd_or : (∑ u, ∑ w, if p1 u = u1 ∧ p1 w ≠ u1 ∧ G.Adj u w then 1 else 0 : ℕ) % 2 = 1 ∨
      (∑ u, ∑ w, if p2 u = u1 ∧ p2 w ≠ u1 ∧ G.Adj u w then 1 else 0 : ℕ) % 2 = 1 := by
    omega
  have one_le : ∀ q : Fin 25 → Fin 25,
      (∑ u, ∑ w, if q u = u1 ∧ q w ≠ u1 ∧ G.Adj u w then 1 else 0 : ℕ) % 2 = 1 →
      1 ≤ ∑ j, (∑ u, ∑ w, if q u = j ∧ q w ≠ j ∧ G.Adj u w then 1 else 0 : ℕ) % 2 := by
    intro q hq
    have h := single_le_sum (f := fun j => (∑ u, ∑ w, if q u = j ∧ q w ≠ j ∧ G.Adj u w
      then 1 else 0 : ℕ) % 2) (fun j _ => Nat.zero_le _) (mem_univ u1)
    exact le_trans (le_of_eq hq.symm) h
  rcases odd_or with h | h
  · obtain ⟨f, hf⟩ := dom_par G ht D p1 p1D p1N
    have := one_le p1 h
    obtain ⟨k, hk⟩ := mono_even G f
    exact ⟨f, by omega⟩
  · obtain ⟨f, hf⟩ := dom_par G ht D p2 p2D p2N
    have := one_le p2 h
    obtain ⟨k, hk⟩ := mono_even G f
    exact ⟨f, by omega⟩





/-- The reduction. Pass to a maximal triangle-free supergraph `H`. If `H` has a
vertex of degree at least 12, use H3 on `H`. Else `H` is a leaf graph: the closed
ranges, DOMMAX (up to 71 edges), MAX72 (72 edges) and H1, H2 give a colouring for
`H`, and it is also good for `G ≤ H`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H2 := by
  intro h1 h2 split G ht _ hfive
  obtain ⟨H, hle, htH, hmH⟩ := exists_maxTF G ht
  have hfH := noC5_of_le G H hle hfive
  suffices hH : ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if H.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) by
    obtain ⟨f, hf⟩ := hH
    exact ⟨f, (mono_le_of_le G H hle f).trans hf⟩
  obtain ⟨x, -, hx⟩ := exists_max_image (univ : Finset (Fin 25)) (fun v => H.degree v)
    ⟨0, mem_univ 0⟩
  by_cases big : 12 ≤ H.degree x
  · exact split H x htH big (fun v => hx v (mem_univ v))
  have hdegH : ∀ v, H.degree v ≤ 11 := fun v => by have := hx v (mem_univ v); omega
  apply leaf_at H htH hdegH
  · intro c5 a b
    have even := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum H
    by_cases s : (∑ u, ∑ v, if H.Adj u v then 1 else 0 : ℕ) ≤ 142
    · exact dommax H htH hmH s
    by_cases s' : (∑ u, ∑ v, if H.Adj u v then 1 else 0 : ℕ) ≤ 144
    · exact max72 H htH hmH (by omega)
    · exact h1 H htH hmH hdegH hfH c5 (by omega) b
  · intro c5 a b
    exact h2 H htH hmH hdegH hfH c5 a b

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1
