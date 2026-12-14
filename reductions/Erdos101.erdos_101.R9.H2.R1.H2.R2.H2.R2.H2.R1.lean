import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2

/-! Normalize three anchors and express their pencils in coordinates. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2_H2_R1

open scoped Classical

-- A noncollinear triple of the five anchors gives a basis. The dual
-- change of basis transports line normals and preserves incidence.
def H1 : Prop :=
  ∀ S : Finset (Fin 3 → ℝ), S.card = 5 →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (S.filter fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0).card ≤ 4) →
    ∃ T D : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      (∀ w v, (D w) 0 * (T v) 0 + (D w) 1 * (T v) 1 + (D w) 2 * (T v) 2 =
        w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ∧
      ∀ i : Fin 3, Pi.single i (1 : ℝ) ∈ S.image T

-- In this frame the three coordinate pencils impose simultaneous
-- richness conditions on the three projections to coordinate pairs.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V A L : Finset (Fin 3 → ℝ),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    let four := fun w => w ≠ 0 ∧ (V.filter (inc w)).card = 4
    N ≤ V.card → A ⊆ V → A.card = 2 →
    (∀ i : Fin 3, Pi.single i (1 : ℝ) ∈ V) →
    (∀ i : Fin 3, Pi.single i (1 : ℝ) ∉ A) →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    (∀ w ∈ L, ∀ z ∈ L, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    (∀ w ∈ L, four w ∧ ∃ b ∈ V, ∃ c ∈ V, b ≠ c ∧ inc w b ∧ inc w c ∧
      ∀ v ∈ ({b,c} : Finset (Fin 3 → ℝ)),
        (∀ i : Fin 3, v i ≠ 0 ∧ ∃ l, four l ∧ l i = 0 ∧ inc l v) ∧
        ∀ a ∈ A, a ≠ v ∧ ∃ l, four l ∧ inc l a ∧ inc l v) →
    (L.card : ℝ) < η * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  intro frame bound η hη
  obtain ⟨N,hN⟩ := bound η hη
  refine ⟨N, ?_⟩
  intro V inc four hn hv hp hc S hs h5 L hl hw bad hb
  obtain ⟨T,D,hd,he⟩ := frame S h5 (fun w h => (Finset.card_le_card
    (Finset.filter_subset_filter _ hs)).trans (hc w h))
  let e : Fin 3 → Fin 3 → ℝ := fun i : Fin 3 => Pi.single i (1 : ℝ)
  let E := Finset.univ.image e
  have ei : Function.Injective e := by
    intro i j hij
    by_contra h
    have := congrFun hij i
    simp [e,h] at this
  have hE : E ⊆ S.image T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact he i
  let A := S.image T \ E
  have tr (w v) : inc (D w) (T v) ↔ inc w v := by dsimp [inc]; rw [hd]
  have count (w) : ((V.image T).filter (inc (D w))).card = (V.filter (inc w)).card := by
    rw [Finset.filter_image]
    simp only [tr, Finset.card_image_of_injective _ T.injective]
  have rich (w) (h : four w) : D w ≠ 0 ∧ ((V.image T).filter (inc (D w))).card = 4 :=
    ⟨by simpa using h.1, (count w).trans h.2⟩
  have axis (l) (i : Fin 3) : inc l (e i) ↔ l i = 0 := by
    fin_cases i <;> simp [inc,e]
  have transport (F : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X : Finset (Fin 3 → ℝ))
      (hx : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ∀ t : ℝ, u ≠ t • v) :
      ∀ u ∈ X.image F, ∀ v ∈ X.image F, u ≠ v → ∀ t : ℝ, u ≠ t • v := by
    intro _ hu _ hh
    obtain ⟨u,huX,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v,hvX,rfl⟩ := Finset.mem_image.mp hh
    intro h t ht
    apply hx u huX v hvX (fun k => h (congrArg F k)) t
    apply F.injective
    simpa using ht
  have res := hN (V.image T) A (L.image D)
  have cardT := Finset.card_image_of_injective V T.injective
  have cardD := Finset.card_image_of_injective L D.injective
  rw [← cardT, ← cardD]
  apply res
  · simpa [Finset.card_image_of_injective _ T.injective] using hn
  · exact Finset.Subset.trans Finset.sdiff_subset (Finset.image_subset_image hs)
  · simp [A,Finset.card_sdiff_of_subset hE, E, Finset.card_image_of_injective _ ei,
      Finset.card_image_of_injective _ T.injective,h5]
  · exact fun i => Finset.image_subset_image hs (he i)
  · intro i hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · intro v hh
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hh
    simpa using hv u hu
  · exact transport T V hp
  · intro w hh
    obtain ⟨u,rfl⟩ := D.surjective w
    rw [count]
    exact hc u (by simpa using hh)
  · exact transport D L hl
  · intro w hh
    obtain ⟨w,hwL,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hw4,b,hbV,c,hcV,hbc,hwb,hwc,hjoin⟩ := hw w hwL
    refine ⟨rich _ hw4,T b,Finset.mem_image_of_mem _ hbV,T c,Finset.mem_image_of_mem _ hcV,
      T.injective.ne hbc,(tr _ _).2 hwb,(tr _ _).2 hwc,?_⟩
    intro v hv'
    have pre : ∃ u ∈ ({b,c} : Finset (Fin 3 → ℝ)), T u = v := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv' ⊢
      rcases hv' with rfl | rfl
      · exact ⟨b,Or.inl rfl,rfl⟩
      · exact ⟨c,Or.inr rfl,rfl⟩
    obtain ⟨u,hu,rfl⟩ := pre
    have uv : u ∈ V ∧ inc w u := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨hbV,hwb⟩
      · exact ⟨hcV,hwc⟩
    constructor
    · intro i
      obtain ⟨a,ha,hTa⟩ := Finset.mem_image.mp (he i)
      obtain ⟨_,l,hl4,hla,hlu⟩ := hjoin a ha u hu
      refine ⟨?_,D l,rich _ hl4,(axis _ _).1 (by change inc (D l) (Pi.single i 1); rw [← hTa]; exact (tr _ _).2 hla),(tr _ _).2 hlu⟩
      intro hz
      let j : Fin 3 := i + 1
      let k : Fin 3 := i + 2
      have hij : i ≠ j := by fin_cases i <;> decide
      have hik : i ≠ k := by fin_cases i <;> decide
      have hjk : j ≠ k := by fin_cases i <;> decide
      obtain ⟨p,hpS,hTp⟩ := Finset.mem_image.mp (he j)
      obtain ⟨q,hqS,hTq⟩ := Finset.mem_image.mp (he k)
      obtain ⟨m,hm⟩ := D.surjective (e i)
      have eval (v) : inc (e i) v ↔ v i = 0 := by
        fin_cases i <;> simp [inc,e]
      apply hb w hwL
      refine ⟨p,hpS,q,hqS,?_,m,?_,(tr _ _).1 ?_,(tr _ _).1 ?_,u,uv.1,(tr _ _).1 ?_,uv.2⟩
      · intro eq
        exact hjk (ei (hTp.symm.trans ((congrArg T eq).trans hTq)))
      · intro eq
        have hh : e i = 0 := by simpa [eq] using hm.symm
        simpa [e,Pi.single_apply] using congrFun hh i
      · rw [hm,hTp]; apply (eval _).2; simp [hij]
      · rw [hm,hTq]; apply (eval _).2; simp [hik]
      · rw [hm]; exact (eval _).2 hz
    · intro a ha
      obtain ⟨p,hpS,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ha).1
      obtain ⟨hne,l,hl4,hlp,hlu⟩ := hjoin p hpS u hu
      exact ⟨T.injective.ne hne,D l,rich _ hl4,(tr _ _).2 hlp,(tr _ _).2 hlu⟩

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2_H2_R1
