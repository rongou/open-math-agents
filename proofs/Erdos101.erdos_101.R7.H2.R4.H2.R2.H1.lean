import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-! Triangle removal for the pair projections of rainbow blocks. -/
open EuclideanGeometry SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

private lemma representative {S F : Finset ℝ²} (h : (F ∩ S).card = 1) :
    ∃ x : S, x.val ∈ F := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (F ∩ S).card)
  exact ⟨⟨x, (Finset.mem_inter.mp hx).2⟩, (Finset.mem_inter.mp hx).1⟩

private lemma label {S : Finset ℝ²} {n : ℕ} (h : S.card ≤ n) : Nonempty (S ↪ Fin n) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2.H1 := by
  classical
  intro ρ hρ
  let ε := ρ / 9
  have he : 0 < ε := by dsimp [ε]; positivity
  refine ⟨triangleRemovalBound ε, triangleRemovalBound_pos he, ?_⟩
  intro n A B D Q hA hB hD hAB hAD hBD rainbow linear dense
  choose a ha using fun F : Q => representative (rainbow F F.property).1
  choose b hb using fun F : Q => representative (rainbow F F.property).2.1
  choose d hd using fun F : Q => representative (rainbow F F.property).2.2
  let i := (label hA).some
  let j := (label hB).some
  let k := (label hD).some
  let idx (F : Q) := (i (a F), j (b F), k (d F))
  let T := Finset.univ.image idx
  have shared {S U : Finset ℝ²} (dis : Disjoint S U) (x : Q → S) (y : Q → U)
      (hx : ∀ F, (x F).val ∈ F.val) (hy : ∀ F, (y F).val ∈ F.val)
      {F G : Q} (ex : x F = x G) (ey : y F = y G) : F = G := by
    apply Subtype.ext
    exact linear F F.property G G.property _ (hx F) _ (hy F)
      (fun e => Finset.disjoint_left.mp dis (x F).property (e ▸ (y F).property))
      (ex ▸ hx G) (ey ▸ hy G)
  have inj : Function.Injective idx := by
    intro F G eq
    exact shared hAB a b ha hb (i.injective (congrArg Prod.fst eq))
      (j.injective (congrArg (fun t => t.2.1) eq))
  have memT {u v w : Fin n} : (u,v,w) ∈ T ↔
      ∃ F : Q, i (a F) = u ∧ j (b F) = v ∧ k (d F) = w := by
    simp [T, idx]
  let _ : ExplicitDisjoint T := by
    constructor
    · intro u v w u' h h'
      obtain ⟨F,rfl,rfl,rfl⟩ := memT.mp h
      obtain ⟨G,rfl,e,f⟩ := memT.mp h'
      rw [shared hBD b d hb hd (j.injective e) (k.injective f)]
    · intro u v w v' h h'
      obtain ⟨F,rfl,rfl,rfl⟩ := memT.mp h
      obtain ⟨G,e,rfl,f⟩ := memT.mp h'
      rw [shared hAD a d ha hd (i.injective e) (k.injective f)]
    · intro u v w w' h h'
      obtain ⟨F,rfl,rfl,rfl⟩ := memT.mp h
      obtain ⟨G,e,f,rfl⟩ := memT.mp h'
      rw [shared hAB a b ha hb (i.injective e) (j.injective f)]
  have size : T.card = Q.card := by simp [T, Finset.card_image_of_injective _ inj]
  have far : (graph T).FarFromTriangleFree ε := by
    apply farFromTriangleFree
    rw [size]
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_add]
    dsimp [ε]
    linarith only [dense, (by ring : ρ / 9 * ((n : ℝ) + n + n)^2 = ρ * n^2)]
  have lower := far.le_card_cliqueFinset
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at lower
  let good := (A ×ˢ (B ×ˢ D)).filter (fun t =>
    (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧ (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
    (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))
  let encode (t : ℝ² × ℝ² × ℝ²) : Finset (Fin n ⊕ Fin n ⊕ Fin n) :=
    if h : t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ D then
      toTriangle (i ⟨_,h.1⟩,j ⟨_,h.2.1⟩,k ⟨_,h.2.2⟩) else ∅
  have sub : (graph T).cliqueFinset 3 ⊆ good.image encode := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp
      (SimpleGraph.mem_cliqueFinset_iff.mp hs)
    obtain ⟨u,v,w,eq,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    obtain ⟨_,hf⟩ := Graph.in₀₁_iff.mp hab
    obtain ⟨_,hg⟩ := Graph.in₀₂_iff.mp hac
    obtain ⟨_,hh⟩ := Graph.in₁₂_iff.mp hbc
    obtain ⟨F,rfl,rfl,_⟩ := memT.mp hf
    obtain ⟨G,eg,_,rfl⟩ := memT.mp hg
    obtain ⟨H,_,eh,ed⟩ := memT.mp hh
    refine Finset.mem_image.mpr ⟨((a F).val,(b F).val,(d G).val), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨by simp, ⟨F,F.property,ha F,hb F⟩, ⟨H,H.property,?_,?_⟩,
        ⟨G,G.property,hd G,?_⟩⟩
      · rw [← j.injective eh]; exact hb H
      · rw [← k.injective ed]; exact hd H
      · rw [← i.injective eg]; exact ha G
    · simpa [encode, toTriangle_apply] using eq
  have upper := (Finset.card_le_card sub).trans Finset.card_image_le
  change triangleRemovalBound ε * (n : ℝ)^3 ≤ (good.card : ℝ)
  apply le_trans _ (Nat.cast_le.mpr upper)
  apply le_trans _ lower
  gcongr <;> first | positivity | linarith
