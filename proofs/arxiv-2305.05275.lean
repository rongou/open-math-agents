import OMAStatements.S_arxiv_2305_05275

open OMA.S_arxiv_2305_05275

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private theorem q1 {P : Set E} {Q : Set F} {x y : E × F}
    (h : IsEdge (P ×ˢ Q) x y ∨ HasWitnesses (P ×ˢ Q) x y) :
    IsEdge (Q ×ˢ P) x.swap y.swap ∨ HasWitnesses (Q ×ˢ P) x.swap y.swap := by
  rcases h with ⟨f, z2, z0⟩ | ⟨a, ha, b, hb, z5, z6, z7, z8, z1⟩
  · left
    let swap := (LinearEquiv.prodComm ℝ F E).toLinearMap
    refine ⟨f.comp swap, ?_, ?_⟩
    · simpa [swap] using z2
    · intro z hz z17 z18
      have z13 : z.swap ≠ x := fun he => z17 (by simpa using congrArg Prod.swap he)
      have z14 : z.swap ≠ y := fun he => z18 (by simpa using congrArg Prod.swap he)
      have h := z0 z.swap ⟨hz.2, hz.1⟩ z13 z14
      simpa [swap] using h
  · right
    refine ⟨a.swap, ⟨ha.2, ha.1⟩, b.swap, ⟨hb.2, hb.1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => z5 (by simpa using congrArg Prod.swap h)
    · exact fun h => z6 (by simpa using congrArg Prod.swap h)
    · exact fun h => z7 (by simpa using congrArg Prod.swap h)
    · exact fun h => z8 (by simpa using congrArg Prod.swap h)
    · exact congrArg Prod.swap z1

private theorem q2 {P : Set E} {Q : Set F}
    (h : RhombusCriterion (P ×ˢ Q)) : RhombusCriterion (Q ×ˢ P) := by
  intro x hx y hy z9
  have z12 : x.swap ≠ y.swap := fun he => z9 (by simpa using congrArg Prod.swap he)
  simpa using q1 (h x.swap ⟨hx.2, hx.1⟩ y.swap ⟨hy.2, hy.1⟩ z12)

private theorem q3 {P : Set E} {Q : Set F} {x y : E} {z : F}
    (g : F →ₗ[ℝ] ℝ) (hz : z ∈ Q) (hG : ExposesVertex Q z g) :
    IsEdge (P ×ˢ Q) (x, z) (y, z) ↔ IsEdge P x y := by
  constructor
  · rintro ⟨l, z2, z0⟩
    let f := l.comp (LinearMap.inl ℝ E F)
    have split (u : E) : l (u, z) = f u + l (0, z) := by
      change l (u, z) = l (u, 0) + l (0, z)
      rw [← map_add]
      simp
    refine ⟨f, ?_, ?_⟩
    · rw [split x, split y] at z2
      linarith
    · intro u hu z10 z11
      have h := z0 (u, z) ⟨hu, hz⟩ (by simpa) (by simpa)
      rw [split u, split x] at h
      linarith
  · rintro ⟨f, z2, z0⟩
    refine ⟨f.coprod g, by simpa [LinearMap.coprod_apply] using z2, ?_⟩
    rintro ⟨u, v⟩ z16 z10 z11
    rcases z16 with ⟨hu, hv⟩
    simp only [LinearMap.coprod_apply]
    by_cases hvz : v = z
    · subst v
      have h := z0 u hu (by simpa using z10) (by simpa using z11)
      linarith
    · have z15 : f u ≤ f x := by
        by_cases hux' : u = x
        · simp [hux']
        by_cases huy' : u = y
        · simp [huy', z2]
        exact (z0 u hu hux' huy').le
      exact add_lt_add_of_le_of_lt z15 (hG v hv hvz)

private theorem q4 {Q : Set F} {z a b : F}
    (ha : a ∈ Q) (hb : b ∈ Q) (z1 : z + z = a + b)
    {g : F →ₗ[ℝ] ℝ} (hG : ExposesVertex Q z g) : a = z ∧ b = z := by
  have z4 (u : F) (hu : u ∈ Q) : g u ≤ g z := by
    by_cases h : u = z
    · simp [h]
    · exact (hG u hu h).le
  have hg := congrArg g z1
  simp only [map_add] at hg
  constructor
  · by_contra hn
    linarith [hG a ha hn, z4 b hb]
  · by_contra hn
    linarith [hG b hb hn, z4 a ha]

private theorem q5 {P : Set E} {Q : Set F}
    (h : RhombusCriterion (P ×ˢ Q)) (hz : z ∈ Q) (g : F →ₗ[ℝ] ℝ)
    (hG : ExposesVertex Q z g) : RhombusCriterion P := by
  intro x hx y hy z9
  rcases h (x, z) ⟨hx, hz⟩ (y, z) ⟨hy, hz⟩ (by simpa) with
    z3 | ⟨⟨a, a'⟩, ha, ⟨b, b'⟩, hb, z5, z6, z7, z8, z1⟩
  · exact Or.inl ((q3 g hz hG).mp z3)
  · have hs := q4 ha.2 hb.2 (congrArg Prod.snd z1) hG
    obtain ⟨rfl, rfl⟩ := hs
    exact Or.inr ⟨a, ha.1, b, hb.1, by simpa using z5, by simpa using z6,
      by simpa using z7, by simpa using z8, congrArg Prod.fst z1⟩

private theorem q6 {P : Set E} {Q : Set F} {x y : E} {z : F}
    (h : RhombusCriterion P) (hx : x ∈ P) (hy : y ∈ P) (z9 : x ≠ y)
    (hz : z ∈ Q) (g : F →ₗ[ℝ] ℝ) (hG : ExposesVertex Q z g) :
    IsEdge (P ×ˢ Q) (x, z) (y, z) ∨ HasWitnesses (P ×ˢ Q) (x, z) (y, z) := by
  rcases h x hx y hy z9 with z3 | ⟨a, ha, b, hb, z5, z6, z7, z8, z1⟩
  · exact Or.inl ((q3 g hz hG).mpr z3)
  · right
    exact ⟨(a, z), ⟨ha, hz⟩, (b, z), ⟨hb, hz⟩, by simpa, by simpa, by simpa, by simpa,
      Prod.ext z1 rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_05275.main := by
  intro m n P Q _ _ hP hQ z0 z1
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb⟩ := hQ
    obtain ⟨f, hf⟩ := z0 a ha
    obtain ⟨g, hg⟩ := z1 b hb
    exact ⟨q5 h hb g hg, q5 (q2 h) ha f hf⟩
  · rintro ⟨z3, z4⟩ ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ z5
    by_cases hac : a = c
    · subst c
      obtain ⟨f, hf⟩ := z0 a ha
      have z2 : b ≠ d := by simpa using z5
      simpa using q1 (q6 z4 hb hd z2 ha f hf)
    · by_cases z2 : b = d
      · subst d
        obtain ⟨g, hg⟩ := z1 b hb
        exact q6 z3 ha hc hac hb g hg
      · right
        refine ⟨(a, d), ⟨ha, hd⟩, (c, b), ⟨hc, hb⟩, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun h => z2 (congrArg Prod.snd h).symm
        · exact fun h => hac (congrArg Prod.fst h)
        · exact fun h => hac (congrArg Prod.fst h).symm
        · exact fun h => z2 (congrArg Prod.snd h)
        · exact Prod.ext rfl (add_comm b d)
