import OMAStatements.S_mo_512056

open OMA.S_mo_512056

private def e (K : Type*) [Field K] {a b : ℕ} :
    (Fin a → K) →ₗ[K] (Fin b → K) where
  toFun x j := if h : j.val < a then x ⟨j.val,h⟩ else 0
  map_add' x y := by ext j; by_cases h : j.val < a <;> simp [h]
  map_smul' c x := by ext j; by_cases h : j.val < a <;> simp [h]

private lemma f (K : Type*) [Field K] {a b : ℕ} (h : a ≤ b) :
    Function.Injective (e K (a := a) (b := b)) := by
  intro x y he
  funext i
  simpa [e,i.isLt] using congrFun he (Fin.castLE h i)

theorem OMA.solution : type_of% @OMA.S_mo_512056.main := by
  classical
  intro K I inst
  letI := inst
  have c (a b : I →₀ ℕ) : minor K I a b ↔ ∀ i, a i ≤ b i := by
    constructor
    · rintro ⟨c,⟨q,p⟩,⟨e,s⟩⟩ i
      have t := (q i).finrank_le_finrank_of_surjective (p i)
      have u := LinearMap.finrank_le_finrank_of_injective (s i)
      simpa using t.trans u
    · intro h
      exact ⟨a,⟨fun _ => LinearMap.id, fun _ => Function.surjective_id⟩,
        ⟨fun _ => e K, fun i => f K (h i)⟩⟩
  refine ⟨c, ?_⟩
  constructor
  · intro w
    by_contra x
    haveI : Infinite I := not_finite_iff_infinite.mp x
    let e := Infinite.natEmbedding I
    obtain ⟨u,v,y,h⟩ := w (fun j => Finsupp.single (e j) 1)
    have bounds := (c _ _).mp h (e u)
    have hne : e v ≠ e u := fun h => y.ne (e.injective h).symm
    simpa [Finsupp.single_apply,hne] using bounds
  · intro z
    haveI : Finite I := z
    intro f
    obtain ⟨i,j,hij,h⟩ := wellQuasiOrdered_le (fun n t => f n t)
    exact ⟨i,j,hij,(c _ _).mpr h⟩
