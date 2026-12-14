import OMAStatements.S_mo_215750
import Mathlib

/-!
Switching on a pair of marked isolates controls their second moment in the
uniform labelled subgraph of an infinite host. The operation only requires
an edge outside every finite set. Degrees above one then account for the
entire correction to the limiting edge density of an infinite matching.
-/
-- Credit: @Deldor14
namespace OMA.R_mo_215750_R1
open OMA.S_mo_215750 Finset SimpleGraph Filter
open scoped Classical Topology BigOperators
universe u

private def Fresh {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, ∃ a ∉ s, ∃ b ∉ s, G.Adj a b

private noncomputable def isoVerts {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter (fun i => ∀ j, ¬ H.Adj i j)

private lemma isolated {n} {H : SimpleGraph (Fin n)} {i} :
    i ∈ isoVerts H ↔ ∀ j, ¬ H.Adj i j := by simp [isoVerts]

private lemma switch_mem {V : Type u} {G : SimpleGraph V} (fr : Fresh G)
    {n} {H : SimpleGraph (Fin n)} (mem : H ∈ labeledSubgraphs G n)
    {i j} (hi : i ∈ isoVerts H) (hj : j ∈ isoVerts H) :
    H ⊔ edge i j ∈ labeledSubgraphs G n := by
  classical
  simp only [labeledSubgraphs, mem_filter, mem_univ, true_and] at mem ⊢
  obtain ⟨e, he⟩ := mem
  by_cases eq : i = j
  · subst j
    exact ⟨e,fun x y h => he x y (by simpa [sup_adj,edge_adj] using h)⟩
  obtain ⟨a,ha,b,hb,ab⟩ := fr (univ.map e)
  have ae (v) : a ≠ e v := fun h => ha (h ▸ mem_map_of_mem e (mem_univ v))
  have be (v) : b ≠ e v := fun h => hb (h ▸ mem_map_of_mem e (mem_univ v))
  let p (v : Fin n) := if v = i then a else if v = j then b else e v
  have pi : Function.Injective p := by
    intro x y h
    simp only [p] at h
    split_ifs at h <;> first | assumption | exact e.injective h | grind [ab.ne]
  refine ⟨⟨p,pi⟩,?_⟩
  intro x y h
  change G.Adj (p x) (p y)
  rcases h with old | new
  · have xi : x ≠ i := fun t => isolated.mp hi y (t ▸ old)
    have xj : x ≠ j := fun t => isolated.mp hj y (t ▸ old)
    have yi : y ≠ i := fun t => isolated.mp hi x (t ▸ old.symm)
    have yj : y ≠ j := fun t => isolated.mp hj x (t ▸ old.symm)
    simpa [p,xi,xj,yi,yj] using he x y old
  · rcases ((edge_adj ..).mp new).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [p,eq,Ne.symm eq] using ab
    · simpa [p,eq,Ne.symm eq] using ab.symm

private lemma recover {n} {H K : SimpleGraph (Fin n)} {i j k : Fin n}
    (hi : i ∈ isoVerts H) (hj : j ∈ isoVerts H)
    (ki : i ∈ isoVerts K) (kk : k ∈ isoVerts K)
    (same : H ⊔ edge i j = K ⊔ edge i k) : H = K ∧ j = k := by
  have force {A B : SimpleGraph (Fin n)} {v w : Fin n}
      (bi : i ∈ isoVerts B) (neq : i ≠ v)
      (e : A ⊔ edge i v = B ⊔ edge i w) : v = w := by
    have link : (A ⊔ edge i v).Adj i v := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,neq⟩)
    rw [e] at link
    rcases link with bad | good
    · exact (isolated.mp bi v bad).elim
    · rcases ((edge_adj ..).mp good).1 with h | h <;> grind
  have jk : j = k := by
    by_cases h : i = j
    · by_cases g : i = k
      · exact h.symm.trans g
      · exact (force hi g same.symm).symm
    · exact force ki h same
  subst k
  have back {A B : SimpleGraph (Fin n)} (ai : i ∈ isoVerts A) (aj : j ∈ isoVerts A)
      (e : A ⊔ edge i j = B ⊔ edge i j) : A ≤ B := by
    intro x y h
    have link : (A ⊔ edge i j).Adj x y := Or.inl h
    rw [e] at link
    rcases link with ok | no
    · exact ok
    · rcases ((edge_adj ..).mp no).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (isolated.mp ai _ h).elim
      · exact (isolated.mp aj _ h).elim
  exact ⟨le_antisymm (back hi hj same) (back ki kk same.symm),rfl⟩

/-- In a uniform labelled subgraph the mean square number of isolated vertices
is at most the order. Repeated marks represent a single marked isolate. -/
theorem isolate_second_moment {V : Type u} {G : SimpleGraph V} (fr : Fresh G) (n) :
    ∑ H ∈ labeledSubgraphs G n, (isoVerts H).card ^ 2 ≤ (labeledSubgraphs G n).card * n := by
  classical
  let S := labeledSubgraphs G n
  let D := S.sigma (fun H => isoVerts H ×ˢ isoVerts H)
  let R := S ×ˢ (univ : Finset (Fin n))
  let f (z : (H : SimpleGraph (Fin n)) × (Fin n × Fin n)) :=
    (z.1 ⊔ edge z.2.1 z.2.2, z.2.1)
  have count : D.card ≤ R.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨H,i,j⟩ h
      obtain ⟨m,hi,hj⟩ := by simpa [D] using h
      exact mem_product.mpr ⟨switch_mem fr m hi hj,mem_univ _⟩
    · rintro ⟨H,i,j⟩ h ⟨K,k,l⟩ q e
      have ik : i = k := congrArg Prod.snd e
      subst k
      have ha := mem_sigma.mp h
      have ka := mem_sigma.mp q
      obtain ⟨rfl,rfl⟩ := recover (mem_product.mp ha.2).1 (mem_product.mp ha.2).2
        (mem_product.mp ka.2).1 (mem_product.mp ka.2).2 (congrArg Prod.fst e)
      rfl
  simpa [D,R,S,card_sigma,pow_two] using count

private noncomputable def avg {V : Type u} (G : SimpleGraph V) (n : ℕ)
    (f : SimpleGraph (Fin n) → ℕ) : ℝ :=
  (∑ H ∈ labeledSubgraphs G n, (f H : ℝ)) /
    ((n : ℝ) * ((labeledSubgraphs G n).card : ℝ))

private noncomputable def excess {n} (H : SimpleGraph (Fin n)) : ℕ :=
  ∑ v, (H.degree v - 1)

private lemma nonempty_graphs {V : Type u} [Infinite V] (G : SimpleGraph V) (n : ℕ) :
    (labeledSubgraphs G n).Nonempty := by
  classical
  refine ⟨⊥, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding V),fun _ _ h => False.elim h⟩

private lemma bound_avg {V : Type u} [Infinite V] {G : SimpleGraph V} (n B : ℕ)
    (f : SimpleGraph (Fin n) → ℕ) (bound : ∀ H ∈ labeledSubgraphs G n, f H ≤ B) :
    avg G n f ≤ (B : ℝ) / n := by
  classical
  let S := labeledSubgraphs G n
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast (nonempty_graphs G n).card_pos
  have est : (∑ H ∈ S, (f H : ℝ)) ≤ S.card * (B : ℝ) := by
    simpa using sum_le_sum (s := S) (f := fun H => (f H : ℝ)) (g := fun _ => (B : ℝ))
      (fun H h => by exact_mod_cast bound H h)
  change _ / ((n : ℝ) * S.card) ≤ _
  rw [div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ pos).mpr (by linarith)) (by positivity)

private lemma bounded_limit {V : Type u} [Infinite V] {G : SimpleGraph V}
    (f : ∀ {n}, SimpleGraph (Fin n) → ℕ) {B : ℕ}
    (h : ∀ n H, EmbedsAsSubgraph H G → @f n H ≤ B) :
    Tendsto (fun n => avg G n f) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by unfold avg; positivity) (fun n => bound_avg n B _
    (fun H mem => h n H (mem_filter.mp mem).2))
  exact tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)

/-- The expected fraction of isolated vertices tends to zero, uniformly bounded
by the inverse square root of the order for every host admitting fresh edges. -/
theorem isolate_limit {V : Type u} [Infinite V] {G : SimpleGraph V} (fr : Fresh G) :
    Tendsto (fun n => avg G n (fun H => (isoVerts H).card)) atTop (𝓝 0) := by
  classical
  have est (n : ℕ) : avg G n (fun H => (isoVerts H).card) ≤ Real.sqrt (1 / (n:ℝ)) := by
    let S := labeledSubgraphs G n
    let z (H : SimpleGraph (Fin n)) : ℝ := (isoVerts H).card
    have cs : (∑ H ∈ S, z H)^2 ≤ S.card * ∑ H ∈ S, z H ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) z
    have mom : (∑ H ∈ S, z H ^ 2) ≤ (S.card:ℝ) * n := by
      dsimp [S,z]
      exact_mod_cast isolate_second_moment fr n
    have e := cs.trans (mul_le_mul_of_nonneg_left mom (by positivity))
    have pos : 0 < (S.card : ℝ) := by exact_mod_cast (nonempty_graphs G n).card_pos
    by_cases zero : n = 0
    · simp [avg,zero]
    have np : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    apply Real.le_sqrt_of_sq_le
    change ((∑ H ∈ S, z H) / ((n:ℝ) * S.card))^2 ≤ 1 / n
    rw [div_pow, div_le_div_iff₀ (by positivity) np]
    nlinarith [mul_le_mul_of_nonneg_right e np.le]
  apply squeeze_zero (fun n => by unfold avg; positivity) est
  simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))

private theorem degrees {n : ℕ} (H : SimpleGraph (Fin n)) :
    2 * H.edgeSet.ncard + (isoVerts H).card = n + excess H := by
  classical
  have indeg (v : Fin n) : (∀ w, ¬ H.Adj v w) ↔ H.degree v = 0 := by
    simp only [← not_exists, ← degree_pos_iff_exists_adj, not_lt, Nat.le_zero]
  have cnt : (isoVerts H).card = ∑ v, if H.degree v = 0 then 1 else 0 := by
    simp [isoVerts,indeg,Finset.sum_boole]
  have e : H.edgeSet.ncard = H.edgeFinset.card := by
    change Nat.card H.edgeSet = _
    rw [Nat.card_eq_fintype_card,edgeFinset_card]
  rw [e, ← H.sum_degrees_eq_twice_card_edges,cnt,← sum_add_distrib]
  calc
    _ = ∑ v : Fin n, (1 + (H.degree v - 1)) := by
      apply sum_congr rfl
      intro v _
      split_ifs <;> omega
    _ = _ := by simp [sum_add_distrib,excess]

private theorem density_eq {V : Type u} [Infinite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) :
    density G n = (1 + avg G n excess - avg G n (fun H => (isoVerts H).card)) / 2 := by
  classical
  let S := labeledSubgraphs G n
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast (nonempty_graphs G n).card_pos
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have eq := Finset.sum_congr (s₁:=S) (s₂:=S) rfl (fun H _ =>
    (show (2:ℝ)*H.edgeSet.ncard + (isoVerts H).card = n + (excess H:ℝ) by exact_mod_cast degrees H))
  simp only [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul] at eq
  unfold density avg
  change _ / ((n:ℝ)*S.card) = (1 + _ / ((n:ℝ)*S.card) - _ / ((n:ℝ)*S.card)) / 2
  field_simp [np.ne',pos.ne']
  linarith

private theorem from_excess {V : Type u} [Infinite V] {G : SimpleGraph V} (fr : Fresh G)
    {L : ℝ} (h : Tendsto (fun n => avg G n excess) atTop (𝓝 L)) :
    Tendsto (density G) atTop (𝓝 ((1+L)/2)) := by
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).add h).sub (isolate_limit fr)
  have goal := lim.div_const 2
  simp only [sub_zero] at goal
  apply goal.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (density_eq G hn).symm

/-- Bounded total excess degree in every finite subgraph suffices. -/
theorem bounded_excess_density {V : Type u} [Infinite V] {G : SimpleGraph V} (fr : Fresh G)
    {B : ℕ} (h : ∀ n (H : SimpleGraph (Fin n)), EmbedsAsSubgraph H G → excess H ≤ B) :
    Tendsto (density G) atTop (𝓝 (1/2)) := by
  simpa using from_excess fr (bounded_limit (@excess) h)

/-- Every infinite matching host with inexhaustibly many edges has density 1/2. -/
theorem matching_density {V : Type u} [Infinite V] {G : SimpleGraph V} (fr : Fresh G)
    (matching : ∀ x y z, G.Adj x y → G.Adj x z → y = z) :
    Tendsto (density G) atTop (𝓝 (1/2)) := by
  classical
  apply bounded_excess_density fr (B:=0)
  rintro n H ⟨f,h⟩
  have bd (v : Fin n) : H.degree v ≤ 1 := by
    change (H.neighborFinset v).card ≤ 1
    apply card_le_one.mpr
    intro x hx y hy
    exact f.injective (matching _ _ _ (h _ _ ((H.mem_neighborFinset v x).mp hx))
      (h _ _ ((H.mem_neighborFinset v y).mp hy)))
  simp [excess,fun v => Nat.sub_eq_zero_of_le (bd v)]

/-- Edge-finite hosts have zero limiting density regardless of planar drawing. -/
theorem finite_edges_density {V : Type u} [Infinite V] {G : SimpleGraph V} (fin : G.edgeSet.Finite) :
    Tendsto (density G) atTop (𝓝 0) := by
  classical
  apply bounded_limit (fun H => H.edgeSet.ncard) (B:=G.edgeSet.ncard)
  rintro n H ⟨f,h⟩
  let m : H →g G := ⟨f,fun hv => h _ _ hv⟩
  let _ : Finite G.edgeSet := fin.to_subtype
  exact Nat.card_le_card_of_injective m.mapEdgeSet (SimpleGraph.Hom.mapEdgeSet.injective m f.injective)

/-- A planar drawing provides a small vertex type even for a host originally
given in a higher universe. Relabelling preserves the entire labelled age. -/
private theorem plane_copy {V : Type u} [Infinite V] {G : SimpleGraph V} (plane : HasPlanarDrawing G) :
    ∃ (P : Set (ℝ × ℝ)) (_ : Infinite P) (K : SimpleGraph P), HasPlanarDrawing K ∧
      ∀ n, density G n = density K n := by
  classical
  obtain ⟨p,arc,edges,apart⟩ := plane
  let P := Set.range p
  let e : V ≃ P := Equiv.ofInjective p p.injective
  let K := G.comap e.symm
  let _ : Infinite P := Infinite.of_injective e e.injective
  refine ⟨P,inferInstance,K,?_,?_⟩
  · refine ⟨e.symm.toEmbedding.trans p,fun a b => arc (e.symm a) (e.symm b),?_,?_⟩
    · intro a b h
      obtain ⟨c,i,z,o,rev,avoids⟩ := edges _ _ h
      exact ⟨c,i,z,o,rev,fun t ht v => avoids t ht (e.symm v)⟩
    · intro a b c d h j h1 h2
      apply apart _ _ _ _ h j
      · exact h1.imp e.symm.injective.ne e.symm.injective.ne
      · exact h2.imp e.symm.injective.ne e.symm.injective.ne
  · intro n
    have same : labeledSubgraphs G n = labeledSubgraphs K n := by
      ext H
      simp only [labeledSubgraphs,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨f,h⟩
        refine ⟨f.trans e.toEmbedding,fun a b hab => ?_⟩
        change G.Adj (e.symm (e (f a))) (e.symm (e (f b)))
        simpa using h _ _ hab
      · rintro ⟨f,h⟩
        exact ⟨f.trans e.symm.toEmbedding,h⟩
    simp only [density,same]

def H1 : Prop := ∀ (V : Set (ℝ × ℝ)) [Infinite V] (G : SimpleGraph V),
  HasPlanarDrawing G → G.edgeSet.Infinite →
  (∃ s : Finset V, ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s) →
  ∃ L : ℝ, Tendsto (density G) atTop (𝓝 L)

def H2 : Prop := ∀ (V : Set (ℝ × ℝ)) [Infinite V] (G : SimpleGraph V),
  HasPlanarDrawing G →
  (∀ s : Finset V, ∃ a ∉ s, ∃ b ∉ s, G.Adj a b) →
  (∀ B : ℕ, ∃ (n : ℕ) (H : SimpleGraph (Fin n)), EmbedsAsSubgraph H G ∧
    B < ∑ v, (H.degree v - 1)) →
  ∃ L : ℝ, Tendsto (fun n =>
    (∑ H ∈ labeledSubgraphs G n, ((∑ v, (H.degree v - 1) : ℕ) : ℝ)) /
    ((n:ℝ) * ((labeledSubgraphs G n).card:ℝ))) atTop (𝓝 L)

theorem main : H1 → H2 → type_of% @OMA.S_mo_215750.main := by
  classical
  intro finiteCover branching X _ J planar
  obtain ⟨V,inf,G,plane,eq⟩ := plane_copy planar
  let _ : Infinite V := inf
  rw [show density J = density G from funext eq]

  by_cases fin : G.edgeSet.Finite
  · exact ⟨0,finite_edges_density fin⟩
  by_cases fr : Fresh G
  · by_cases bd : ∃ B, ∀ n (H : SimpleGraph (Fin n)), EmbedsAsSubgraph H G → excess H ≤ B
    · obtain ⟨B,h⟩ := bd
      exact ⟨1/2,bounded_excess_density fr h⟩
    · push Not at bd
      obtain ⟨L,h⟩ := branching V G plane fr bd
      exact ⟨_,from_excess fr h⟩
  · unfold Fresh at fr
    push Not at fr
    obtain ⟨s,h⟩ := fr
    exact finiteCover V G plane fin ⟨s,fun a b e => by by_contra! no; exact h a no.1 b no.2 e⟩

end OMA.R_mo_215750_R1
