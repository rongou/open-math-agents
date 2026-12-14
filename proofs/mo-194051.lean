import OMAStatements.S_mo_194051

open OMA.S_mo_194051

private noncomputable def treePot {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) (g : E → A) (v : V) : A :=
  open Classical in
  if h : v = G.root then 1
  else
    (if G.tgt (G.treeEdge ⟨v, h⟩) = v then g (G.treeEdge ⟨v, h⟩) else (g (G.treeEdge ⟨v, h⟩))⁻¹) *
      treePot G g (G.parent v)
termination_by G.depth v
decreasing_by exact G.depth_parent_lt v h

private lemma treePot_root {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) (g : E → A) :
    treePot G g G.root = 1 := by
  rw [treePot]
  simp

private lemma treePot_ne_root {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) (g : E → A) {v : V} (h : v ≠ G.root) :
    treePot G g v =
      (open Classical in
        if G.tgt (G.treeEdge ⟨v, h⟩) = v then g (G.treeEdge ⟨v, h⟩)
        else (g (G.treeEdge ⟨v, h⟩))⁻¹) *
        treePot G g (G.parent v) := by
  conv_lhs => rw [treePot]
  simp [h]

private lemma treePot_eq_one_of_treeEdge_eq_one {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) (g : E → A)
    (hg : ∀ v : {v : V // v ≠ G.root}, g (G.treeEdge v) = 1) :
    ∀ v : V, treePot G g v = 1 := by
  intro v
  suffices ∀ n : ℕ, ∀ u : V, G.depth u = n → treePot G g u = 1 from this (G.depth v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_cases h1 : u = G.root
    · rw [h1, treePot_root]
    · rw [treePot_ne_root G g h1, hg ⟨u, h1⟩,
        ih (G.depth (G.parent u)) (hu ▸ G.depth_parent_lt u h1) (G.parent u) rfl]
      simp

private lemma treePot_mul {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) (g₁ g₂ : E → A) :
    ∀ v : V, treePot G (g₁ * g₂) v = treePot G g₁ v * treePot G g₂ v := by
  intro v
  suffices ∀ n : ℕ, ∀ u : V, G.depth u = n →
      treePot G (g₁ * g₂) u = treePot G g₁ u * treePot G g₂ u from this (G.depth v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_cases h1 : u = G.root
    · rw [h1, treePot_root, treePot_root, treePot_root, one_mul]
    · rw [treePot_ne_root G (g₁ * g₂) h1, treePot_ne_root G g₁ h1, treePot_ne_root G g₂ h1,
        ih (G.depth (G.parent u)) (hu ▸ G.depth_parent_lt u h1) (G.parent u) rfl]
      by_cases h2 : G.tgt (G.treeEdge ⟨u, h1⟩) = u
      · simp only [h2, ↓reduceIte, Pi.mul_apply]
        ac_rfl
      · simp only [h2, ↓reduceIte, Pi.mul_apply, mul_inv_rev]
        ac_rfl

private lemma coboundary_treePot_treeEdge {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) (g : E → A) (v : {v : V // v ≠ G.root}) :
    coboundary G (treePot G g) (G.treeEdge v) = g (G.treeEdge v) := by
  change treePot G g (G.tgt (G.treeEdge v)) * (treePot G g (G.src (G.treeEdge v)))⁻¹ =
    g (G.treeEdge v)
  rcases G.treeEdge_endpoints v with ⟨hsrc, htgt⟩ | ⟨htgt, hsrc⟩
  · have hne : G.tgt (G.treeEdge v) ≠ v.1 := by
      intro heq
      have hlt := G.depth_parent_lt v.1 v.2
      rw [htgt] at heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    rw [hsrc, htgt, treePot_ne_root G g v.2]
    simp only [hne, ↓reduceIte]
    group
  · rw [hsrc, htgt, treePot_ne_root G g v.2]
    simp only [htgt, ↓reduceIte]
    group

private lemma treePot_coboundary {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) (f : V → A) :
    ∀ v : V, treePot G (coboundary G f) v = f v * (f G.root)⁻¹ := by
  intro v
  suffices ∀ n : ℕ, ∀ u : V, G.depth u = n →
      treePot G (coboundary G f) u = f u * (f G.root)⁻¹ from this (G.depth v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_cases h1 : u = G.root
    · rw [h1, treePot_root, mul_inv_cancel]
    · rw [treePot_ne_root G (coboundary G f) h1,
        ih (G.depth (G.parent u)) (hu ▸ G.depth_parent_lt u h1) (G.parent u) rfl]
      rcases G.treeEdge_endpoints ⟨u, h1⟩ with ⟨hsrc, htgt⟩ | ⟨htgt, hsrc⟩
      · have hne : G.tgt (G.treeEdge ⟨u, h1⟩) ≠ u := by
          intro heq
          have hlt := G.depth_parent_lt u h1
          rw [htgt] at heq
          rw [heq] at hlt
          exact lt_irrefl _ hlt
        simp only [hne, ↓reduceIte]
        change (f (G.tgt (G.treeEdge ⟨u, h1⟩)) * (f (G.src (G.treeEdge ⟨u, h1⟩)))⁻¹)⁻¹ *
          (f (G.parent u) * (f G.root)⁻¹) = f u * (f G.root)⁻¹
        rw [htgt, hsrc]
        group
      · simp only [htgt, ↓reduceIte]
        change f (G.tgt (G.treeEdge ⟨u, h1⟩)) * (f (G.src (G.treeEdge ⟨u, h1⟩)))⁻¹ *
          (f (G.parent u) * (f G.root)⁻¹) = f u * (f G.root)⁻¹
        rw [htgt, hsrc]
        group

private noncomputable def treePotHom {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) : (E → A) →* (V → A) where
  toFun := treePot G
  map_one' := by
    ext v
    exact treePot_eq_one_of_treeEdge_eq_one G 1 (fun _ => Pi.one_apply _) v
  map_mul' g₁ g₂ := by
    ext v
    exact treePot_mul G g₁ g₂ v

theorem OMA.solution : type_of% @OMA.S_mo_194051.main := by
  intro V E A _ G
  constructor
  · intro f
    constructor
    · intro hf v
      have h1 := treePot_coboundary G f v
      rw [hf] at h1
      have h2 := treePot_eq_one_of_treeEdge_eq_one G (1 : E → A) (fun _ => rfl) v
      rw [h2] at h1
      exact mul_inv_eq_one.mp h1.symm
    · intro hf
      ext e
      change f (G.tgt e) * (f (G.src e))⁻¹ = 1
      rw [hf (G.tgt e), hf (G.src e), mul_inv_cancel]
  · let φ : (E → A) →* ({e : E // e ∉ Set.range G.treeEdge} → A) :=
      { toFun := fun g e => g e.1 * (coboundary G (treePotHom G g) e.1)⁻¹
        map_one' := by
          ext e
          simp
        map_mul' := fun g₁ g₂ => by
          ext e
          simp only [Pi.mul_apply, map_mul, mul_inv_rev]
          ac_rfl }
    have hsurj : Function.Surjective φ := by
      classical
      intro h
      let g : E → A := fun e => if he : e ∉ Set.range G.treeEdge then h ⟨e, he⟩ else 1
      refine ⟨g, ?_⟩
      ext e
      have hnorm : treePotHom G g = 1 := by
        ext v
        apply treePot_eq_one_of_treeEdge_eq_one G g
        intro u
        change (if he : G.treeEdge u ∉ Set.range G.treeEdge then h ⟨G.treeEdge u, he⟩ else 1) = 1
        have hmem : G.treeEdge u ∈ Set.range G.treeEdge := ⟨u, rfl⟩
        simp [hmem]
      change g e.1 * (coboundary G (treePotHom G g) e.1)⁻¹ = h e
      rw [hnorm, map_one, Pi.one_apply, inv_one, mul_one]
      change (if he : e.1 ∉ Set.range G.treeEdge then h ⟨e.1, he⟩ else 1) = h e
      simp [e.2]
    have hker : φ.ker = (coboundary (A := A) G).range := by
      ext g
      constructor
      · intro hg
        refine ⟨treePotHom G g, ?_⟩
        ext e
        by_cases he : e ∈ Set.range G.treeEdge
        · rcases he with ⟨v, rfl⟩
          exact coboundary_treePot_treeEdge G g v
        · have hge : φ g ⟨e, he⟩ = 1 := congr_fun hg ⟨e, he⟩
          change g e * (coboundary G (treePotHom G g) e)⁻¹ = 1 at hge
          exact (mul_inv_eq_one.mp hge).symm
      · rintro ⟨f, rfl⟩
        ext e
        change coboundary G f e.1 * (coboundary G (treePotHom G (coboundary G f)) e.1)⁻¹ = 1
        have hcb : coboundary G (treePotHom G (coboundary G f)) e.1 = coboundary G f e.1 := by
          change treePot G (coboundary G f) (G.tgt e.1) *
            (treePot G (coboundary G f) (G.src e.1))⁻¹ = f (G.tgt e.1) * (f (G.src e.1))⁻¹
          rw [treePot_coboundary G f (G.tgt e.1), treePot_coboundary G f (G.src e.1)]
          group
        rw [hcb, mul_inv_cancel]
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩
