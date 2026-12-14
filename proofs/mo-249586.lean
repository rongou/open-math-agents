import OMAStatements.S_mo_249586

namespace OMA.S_mo_249586

lemma rel_one {g : ℕ} {G : Type*} [CommGroup G] (h : Generator g → G) :
    FreeGroup.lift h (surfaceRelator g) = 1 := by
  unfold surfaceRelator
  rw [map_list_prod]
  apply List.prod_eq_one
  intro x hx
  simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hx
  obtain ⟨i, rfl⟩ := hx
  simp [mul_comm]

def toAb {g : ℕ} {G : Type*} [CommGroup G] (h : Generator g → G) : SurfaceGroup g →* G :=
  PresentedGroup.toGroup (rels := {surfaceRelator g}) (f := h) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact rel_one h)

lemma toAb_of {g : ℕ} {G : Type*} [CommGroup G] (h : Generator g → G) (x : Generator g) :
    toAb h (PresentedGroup.of x) = h x := PresentedGroup.toGroup.of _

lemma lower (g n : ℕ) (f : Fin n → SurfaceGroup g)
    (hf : Subgroup.closure (Set.range f) = ⊤) : 2 * g ≤ n := by
  let φ := toAb (g := g) (fun x => Multiplicative.ofAdd (Pi.single x (1 : ZMod 2)))
  let v : Fin n → (Generator g → ZMod 2) := fun i => Multiplicative.toAdd (φ (f i))
  have key : ∀ z ∈ Subgroup.closure (Set.range f),
      Multiplicative.toAdd (φ z) ∈ Submodule.span (ZMod 2) (Set.range v) := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | one => simp
    | mul x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
    | inv x _ hx => simpa using Submodule.neg_mem _ hx
  have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) (Generator g)).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have := key (PresentedGroup.of x) (by rw [hf]; trivial)
    simpa [φ, toAb_of] using this
  have := finrank_le_of_span_eq_top hspan
  simpa [Module.finrank_fintype_fun_eq_card] using this

lemma prim (g : ℕ) (hg : 1 ≤ g) : Set.Infinite {x : SurfaceGroup g | Primitive x} := by
  let i0 : Fin g := ⟨0, by omega⟩
  let h : Generator g → Multiplicative (ℤ × ℤ) := fun x =>
    Multiplicative.ofAdd (if x = (0, i0) then (1, 0) else if x = (1, i0) then (0, 1) else 0)
  let φ := toAb h
  let F : ℕ → SurfaceGroup g := fun k =>
    PresentedGroup.of (0, i0) * PresentedGroup.of (1, i0) ^ k
  have hF : ∀ k, Multiplicative.toAdd (φ (F k)) = ((1 : ℤ), (k : ℤ)) := by
    intro k
    simp [φ, F, toAb_of, h, toAdd_pow]
  apply Set.infinite_of_injective_forall_mem (f := F)
  · intro k l hkl
    have := congrArg (fun z => (Multiplicative.toAdd (φ z)).2) hkl
    simp only [hF] at this
    exact_mod_cast this
  · intro k y n hn hy
    have := congrArg (fun z => (Multiplicative.toAdd (φ z)).1) hy
    simp only [hF, map_pow, toAdd_pow, nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast] at this
    rcases le_or_gt (Multiplicative.toAdd (φ y)).1 0 with h1 | h1 <;> nlinarith

end OMA.S_mo_249586

theorem OMA.solution : type_of% @OMA.S_mo_249586.main := by
  intro g hg
  refine ⟨OMA.S_mo_249586.prim g (by omega), ?_, fun n ⟨f, hf⟩ => OMA.S_mo_249586.lower g n f hf⟩
  refine ⟨fun i => PresentedGroup.of (finProdFinEquiv.symm i), ?_⟩
  have : Set.range (fun i : Fin (2 * g) => (PresentedGroup.of (finProdFinEquiv.symm i) :
      OMA.S_mo_249586.SurfaceGroup g)) = Set.range PresentedGroup.of := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨finProdFinEquiv y, by simp⟩
  rw [this, PresentedGroup.closure_range_of]
