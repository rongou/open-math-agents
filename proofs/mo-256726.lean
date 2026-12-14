import OMAStatements.S_mo_256726

open OMA.S_mo_256726 LinearMap
noncomputable section
variable {A M Y Z : Type} [Ring A] [AddCommGroup M] [Module A M]
  [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

private def probe (M : Type) [AddCommGroup M] [Module A M] (y : Y) : A × M →ₗ[A] Y :=
  (toSpanSingleton A Y y).comp (fst A A M)

private def post (X : Type) [AddCommGroup X] [Module A X] (f : Y →ₗ[A] Z) :
    (X →ₗ[A] Y) →+ (X →ₗ[A] Z) where
  toFun p := f.comp p
  map_zero' := by ext; simp
  map_add' p q := by ext; simp

private theorem realize (F : (A × M →ₗ[A] Y) →+ (A × M →ₗ[A] Z))
    (h : Equivariant F) : ∃ f : Y →ₗ[A] Z, ∀ p x, F p x = f (p x) := by
  have ev (p : A × M →ₗ[A] Y) (x : A × M) :
      F (probe M (p x)) (1, 0) = F p x := by
    have hp : probe M (p x) = p.comp (probe M x) := by
      apply LinearMap.ext; intro u
      simp [probe]
    rw [hp, h]
    simp [probe]
  let f : Y →ₗ[A] Z :=
    { toFun := fun y => F (probe M y) (1, 0)
      map_add' := by
        intro y z
        have e : probe (A := A) M (y + z) = probe M y + probe M z := by
          apply LinearMap.ext; intro u
          simp [probe, smul_add]
        rw [e, map_add, LinearMap.add_apply]
      map_smul' := by
        intro a y
        simpa [probe] using (ev (probe M y) (a, 0)).trans
          (show F (probe M y) (a, 0) = a • F (probe M y) (1, 0) by
            rw [← map_smul]; simp) }
  exact ⟨f, fun p x => (ev p x).symm⟩

private theorem criterion : Ordered A (A × M) Y Z ↔ Covers A Y Z := by
  classical
  constructor
  · rintro ⟨ι, hi, F, hF, inj, tr⟩
    obtain ⟨f, hf⟩ := realize F hF
    refine ⟨ι, hi, f, ?_, ?_⟩
    · intro u v e
      have hp : probe M u = probe (A := A) M v := by
        apply inj
        apply LinearMap.ext; intro x
        simp [hf, probe, e]
      simpa [probe] using DFunLike.congr_fun hp (1, 0)
    · intro g z hz
      obtain ⟨y, rfl⟩ := hz
      let p : A × M →ₗ[A] Y := probe M y
      obtain ⟨q, hq⟩ := (tr (g.comp p)).mp
        (AddSubgroup.subset_closure ⟨post (A × M) g, fun _ _ => rfl, p, rfl⟩)
      refine ⟨q (1, 0), ?_⟩
      rw [← hf, hq]
      simp [p, probe]
  · rintro ⟨ι, hi, f, inj, cover⟩
    refine ⟨ι, hi, post (A × M) f, fun _ _ => rfl, ?_, fun q => ⟨?_, ?_⟩⟩
    · intro p q e
      exact LinearMap.ext fun x => inj (DFunLike.congr_fun e x)
    · intro hq
      have incl : AddSubgroup.closure {r | ∃ G : (A × M →ₗ[A] Y) →+ (A × M →ₗ[A] Z),
          Equivariant G ∧ ∃ p, G p = r} ≤ (post (A × M) f).range := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨G, hG, p, rfl⟩
        obtain ⟨g, hg⟩ := realize G hG
        have sub (x : A × M) : G p x ∈ LinearMap.range f := by
          rw [hg]
          exact cover g ⟨p x, rfl⟩
        let e := LinearEquiv.ofInjective f inj
        refine ⟨e.symm.toLinearMap.comp ((G p).codRestrict _ sub), ?_⟩
        apply LinearMap.ext
        intro x
        exact congrArg Subtype.val (e.apply_symm_apply ((G p).codRestrict _ sub x))
      exact incl hq
    · rintro ⟨p, rfl⟩
      let := Fintype.ofFinite ι
      let c (i : ι) := single A (fun _ : ι => Y) i
      let v (i : ι) : A × M →ₗ[A] Y := (proj i).comp p
      have dec : p = ∑ i : ι, (c i).comp (v i) := by
        apply LinearMap.ext
        intro x
        funext j
        simp [LinearMap.sum_apply, Finset.sum_apply, c, v, Pi.single_apply]
      unfold InTrace
      rw [dec, map_sum]
      apply AddSubgroup.sum_mem
      intro i _
      exact AddSubgroup.subset_closure
        ⟨post (A × M) (f.comp (c i)), fun _ _ => rfl, v i, rfl⟩

private theorem free_test : Covers A A M ↔
    ∃ (ι : Type) (_ : Finite ι), Nonempty ((ι → A) ≃ₗ[A] M) := by
  constructor
  · rintro ⟨ι, hi, f, inj, cover⟩
    refine ⟨ι, hi, ⟨LinearEquiv.ofBijective f ⟨inj, ?_⟩⟩⟩
    intro m
    exact cover (toSpanSingleton A M m) ⟨1, by simp⟩
  · rintro ⟨ι, hi, ⟨e⟩⟩
    refine ⟨ι, hi, e.toLinearMap, e.injective, fun g => ?_⟩
    rw [LinearMap.range_eq_top.mpr e.surjective]
    exact le_top

/-- Enlarge an independent sum of simple images until it contains every image. -/
private theorem simple_cover (hn : IsNoetherian A A) (hs : IsSimpleModule A M) :
    Covers A M A := by
  classical
  let s : Set (Submodule A A) := {N | ∃ (ι : Type) (_ : Finite ι)
    (f : (ι → M) →ₗ[A] A), Function.Injective f ∧ LinearMap.range f = N}
  have ns : s.Nonempty := by
    let f : (Empty → M) →ₗ[A] A := 0
    exact ⟨LinearMap.range f, Empty, inferInstance, f,
      fun _ _ _ => Subsingleton.elim _ _, rfl⟩
  obtain ⟨N, ⟨ι, hi, f, inj, rfl⟩, maximal⟩ := hn.wf.has_min s ns
  refine ⟨ι, hi, f, inj, fun g => ?_⟩
  rcases eq_bot_or_eq_top ((LinearMap.range f).comap g) with bot | top
  · let d := g.coprod f
    have dinj : Function.Injective d := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      rintro ⟨m, v⟩ h
      change g m + f v = 0 at h
      have hm : m ∈ (LinearMap.range f).comap g :=
        ⟨-v, by rw [map_neg, ← eq_neg_of_add_eq_zero_left h]⟩
      rw [bot, Submodule.mem_bot] at hm
      subst m
      rw [map_zero, zero_add] at h
      have hv := inj (h.trans (map_zero f).symm)
      subst v
      exact Submodule.zero_mem _
    let e := LinearEquiv.piOptionEquivProd A (M := fun _ : Option ι => M)
    have mem : LinearMap.range d ∈ s := by
      refine ⟨Option ι, inferInstance, d.comp e.toLinearMap, dinj.comp e.injective, ?_⟩
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective,
        Submodule.map_top]
    have sub : LinearMap.range f ≤ LinearMap.range d := by
      rintro _ ⟨v, rfl⟩
      exact ⟨(0, v), by simp [d]⟩
    have rev : LinearMap.range d ≤ LinearMap.range f := by
      by_contra h
      exact maximal _ mem (lt_of_le_not_ge sub h)
    apply le_trans _ rev
    rintro _ ⟨m, rfl⟩
    exact ⟨(m, 0), by simp [d]⟩
  · rintro _ ⟨m, rfl⟩
    change m ∈ (LinearMap.range f).comap g
    rw [top]
    trivial

theorem OMA.solution : type_of% @OMA.S_mo_256726.main := by
  intro A M _ _ _
  unfold Stratified
  rw [criterion, criterion, free_test]
  exact ⟨Iff.rfl, fun hn hs => Or.inl (simple_cover hn hs)⟩

end
