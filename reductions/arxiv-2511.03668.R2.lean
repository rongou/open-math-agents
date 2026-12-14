import OMAStatements.S_arxiv_2511_03668

/-!
# A finite graph test for the two-distance Borsuk problem

Credit: @Deldor14. Statement by @petepp2, arXiv:2511.03668.
H1 is the absolute bound of A. Blokhuis for Euclidean two-distance sets.
H2 uses the anchored Gram matrix criterion for Euclidean distance matrices.
The normalized short squared distance is unique because the matrix at 1
is positive definite and the pencil is affine. H3 is the remaining coloring
problem on graphs with at most 2080 vertices. A graph specifies every
off-diagonal entry as either the variable or the constant 1.
-/
namespace OMA.R_arxiv_2511_03668_R2

private theorem normalize {E : Type} [MetricSpace E] (X : Finset E) (hn : 2 ≤ X.card)
    (pairs : ∃ a b : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b = Metric.diam (X : Set E) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp hn
  let b := Metric.diam (X : Set E)
  have bd := X.finite_toSet.isBounded
  have hb : 0 < b := Metric.diam_pos ⟨x,hx,y,hy,ne⟩ bd
  by_cases small : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ dist u v < b
  · obtain ⟨u,hu,v,hv,n,lt⟩ := small
    refine ⟨dist u v,b,dist_pos.mpr n,lt,rfl,?_⟩
    obtain ⟨r,s,h⟩ := pairs
    intro i hi j hj nij
    by_cases e : dist i j = dist u v
    · exact Or.inl e
    right
    apply le_antisymm (Metric.dist_le_diam_of_mem bd hi hj)
    by_contra! hlt
    have ub : b ≤ max (dist u v) (dist i j) := by
      apply Metric.diam_le_of_forall_dist_le (le_max_of_le_left dist_nonneg)
      intro k hk l hl
      by_cases eq : k = l
      · subst l
        simp
      have either : dist k l = dist u v ∨ dist k l = dist i j := by
        have h₁ := h u hu v hv n
        have h₂ := h i hi j hj nij
        have h₃ := h k hk l hl eq
        grind
      rcases either with he | he
      · rw [he]; exact le_max_left _ _
      · rw [he]; exact le_max_right _ _
    exact (max_lt lt hlt).not_ge ub
  · refine ⟨b/2,b,half_pos hb,half_lt_self hb,rfl,?_⟩
    intro i hi j hj nij
    exact Or.inr (le_antisymm (Metric.dist_le_diam_of_mem bd hi hj)
      (le_of_not_gt fun h => small ⟨i,hi,j,hj,nij,h⟩))

/-- The non-spherical absolute bound. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) (a b : ℝ), 0 < a → 0 < b →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
    X.card ≤ (d + 2).choose 2

/-- Above the simplex size a realization determines a unique feasible ratio. -/
def H2 : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (p : V) (D : ℝ → V → V → ℝ),
    d + 2 ≤ Fintype.card V →
    (∀ t i, D t i i = 0) →
    (∀ i j, i ≠ j → (∀ t, D t i j = t) ∨ ∀ t, D t i j = 1) →
    (∃ (x : V → EuclideanSpace ℝ (Fin d)) (b t : ℝ), 0 < b ∧ 0 < t ∧ t < 1 ∧
      ∀ i j, D t i j = (dist (x i) (x j) / b)^2) →
    let M := fun t => Matrix.of (fun i j : {i : V // i ≠ p} =>
      (D t i.val p + D t j.val p - D t i.val j.val) / 2)
    ∃! t, 0 < t ∧ t < 1 ∧ (M t).PosSemidef ∧ (M t).rank ≤ d

/-- Color the unit edges in the surviving finite family of graphs. -/
def H3 : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (p : V) (D : ℝ → V → V → ℝ),
    d ≤ 63 → d + 2 ≤ Fintype.card V → Fintype.card V ≤ (d + 2).choose 2 →
    (∀ t i, D t i i = 0) → (∀ t i j, D t i j = D t j i) →
    (∀ i j, i ≠ j → (∀ t, D t i j = t) ∨ ∀ t, D t i j = 1) →
    let M := fun t => Matrix.of (fun i j : {i : V // i ≠ p} =>
      (D t i.val p + D t j.val p - D t i.val j.val) / 2)
    (∃! t, 0 < t ∧ t < 1 ∧ (M t).PosSemidef ∧ (M t).rank ≤ d) →
    ∃ c : V → Fin (d + 1), ∀ i j, D 0 i j = 1 → c i ≠ c j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2511_03668.main := by
  classical
  intro bound unique color d hd X hn pairs
  obtain ⟨a,b,ha,hab,hbdiam,h⟩ := normalize X hn pairs
  have hb := ha.trans hab
  let D := fun (t : ℝ) (i j : X) =>
    if i = j then (0 : ℝ) else if dist i.val j.val = b then 1 else t
  have diag : ∀ t i, D t i i = 0 := by simp [D]
  have get : ∃ c : X → Fin (d + 1), ∀ i j, D 0 i j = 1 → c i ≠ c j := by
    by_cases big : d + 2 ≤ Fintype.card X
    · obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      let p : X := ⟨u,hu⟩
      have off : ∀ i j, i ≠ j → (∀ t, D t i j = t) ∨ ∀ t, D t i j = 1 := by
        intro i j ne
        by_cases e : dist i.val j.val = b <;> simp [D,ne,e]
      refine color d X p D hd big (by simpa using bound d X a b ha hb h) diag ?_ off
        (unique d X p D big diag off ?_)
      · intro t i j
        simp only [D,dist_comm i.val j.val,eq_comm (a := i) (b := j)]
      · have ht : a / b < 1 := (div_lt_one hb).mpr hab
        have hp := div_pos ha hb
        refine ⟨Subtype.val,b,(a / b)^2,hb,by positivity,by nlinarith,?_⟩
        intro i j
        by_cases e : i = j
        · subst j; simp [D]
        rcases h i.val i.property j.val j.property (fun he => e (Subtype.ext he)) with he | he
        · simp [D,e,he,hab.ne]
        · simp [D,e,he,hb.ne']
    · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card X ≤ Fintype.card (Fin (d + 1)) by rw [Fintype.card_fin]; omega)
      refine ⟨f,fun i j h₁ he => ?_⟩
      exact zero_ne_one ((diag 0 j).symm.trans (f.injective he ▸ h₁))
  obtain ⟨c,hc⟩ := get
  let f := fun x => if hx : x ∈ X then c ⟨x,hx⟩ else 0
  refine ⟨f,fun k => ?_⟩
  rw [← hbdiam]
  apply lt_of_le_of_lt _ hab
  apply Metric.diam_le_of_forall_dist_le ha.le
  rintro x ⟨hx,hfx⟩ y ⟨hy,hfy⟩
  by_cases e : x = y
  · subst y; simpa using ha.le
  rcases h x hx y hy e with he | he
  · exact he.le
  · have ne : (⟨x,hx⟩ : X) ≠ ⟨y,hy⟩ := fun eq => e (congrArg Subtype.val eq)
    exact (hc ⟨x,hx⟩ ⟨y,hy⟩ (by simp [D,ne,he])
      (by simpa [f,hx,hy] using hfx.trans hfy.symm)).elim

end OMA.R_arxiv_2511_03668_R2
