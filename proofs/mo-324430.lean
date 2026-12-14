import OMAStatements.S_mo_324430

open OMA.S_mo_324430

namespace OMA.Mo324430Aux

variable {k p : ℕ}

private theorem lift_comp {G H : Type} [Group G] [Group H]
    (f : G →* H) (a : Fin k → G) :
    f.comp (FreeGroup.lift a) = FreeGroup.lift (fun i => f (a i)) := by
  ext u
  exact FreeGroup.lift_unique _ (fun i => by simp [FreeGroup.lift_apply_of])

private theorem lift_coord (v : Fin k → AllValues k) (u : Word k) (j : Test k) :
    FreeGroup.lift v u j = FreeGroup.lift (fun i => v i j) u :=
  DFunLike.congr_fun (lift_comp (Pi.evalMonoidHom PermAt j) v) u

private theorem p_range {G H : Type} [Group G] [Group H] (h : IsPGroup p G) (f : G →* H) :
    IsPGroup p f.range :=
  h.of_surjective f.rangeRestrict f.rangeRestrict_surjective

private theorem finite_pi_p {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)]
    (h : ∀ i, IsPGroup p (G i)) : IsPGroup p (∀ i, G i) := by
  classical
  intro x
  choose e he using fun i => (h i).exists_orderOf_dvd_pow (x i)
  refine ⟨Finset.univ.sup e, ?_⟩
  funext i
  exact orderOf_dvd_iff_pow_eq_one.mp ((he i).trans
    (Nat.pow_dvd_pow p (Finset.le_sup (Finset.mem_univ i))))

private theorem finite_words [Fact p.Prime] (s : Finset (Test k)) :
    ∃ a : Fin k → Word k, ∀ j ∈ s,
      IsPGroup p (FreeGroup.lift (fun i => eval j (a i))).range ∧
      (IsPGroup p (eval j).range → ∀ i, eval j (a i) = eval j (FreeGroup.of i)) := by
  classical
  let f : Word k →* (∀ j : s, PermAt j.val) := MonoidHom.pi fun j => eval j.val
  let I := {j : s // IsPGroup p (eval j.val).range}
  let g : f.range →* (∀ j : I, (eval j.val.val).range) :=
    MonoidHom.pi fun j =>
      ((Pi.evalMonoidHom (fun t : s => PermAt t.val) j.val).comp f.range.subtype).codRestrict
        (eval j.val.val).range (by
          rintro ⟨_, u, rfl⟩
          exact ⟨u, rfl⟩)
  have hg : IsPGroup p g.range :=
    (finite_pi_p (fun j : I => j.property)).to_subgroup g.range
  let P : Sylow p f.range := Classical.choice inferInstance
  have htop : (Sylow.mapSurjective g.rangeRestrict_surjective P : Subgroup g.range) = ⊤ := by
    exact ((Sylow.mapSurjective g.rangeRestrict_surjective P).is_maximal'
      (hg.to_subgroup ⊤) le_top).symm
  rw [Sylow.coe_mapSurjective] at htop
  have hex (i : Fin k) : ∃ u : Word k, f.rangeRestrict u ∈ (P : Subgroup f.range) ∧
      g (f.rangeRestrict u) = g (f.rangeRestrict (FreeGroup.of i)) := by
    have hm : g.rangeRestrict (f.rangeRestrict (FreeGroup.of i)) ∈
        (P : Subgroup f.range).map g.rangeRestrict := by rw [htop]; trivial
    obtain ⟨t, ht, he⟩ := hm
    obtain ⟨u, rfl⟩ := f.rangeRestrict_surjective t
    exact ⟨u, ht, congrArg Subtype.val he⟩
  choose a ha he using hex
  refine ⟨a, fun j hj => ⟨?_, ?_⟩⟩
  · let h : (P : Subgroup f.range) →* PermAt j :=
      (Pi.evalMonoidHom (fun t : s => PermAt t.val) ⟨j, hj⟩).comp
        (f.range.subtype.comp (P : Subgroup f.range).subtype)
    have hh := p_range P.isPGroup' h
    apply hh.to_le
    rintro _ ⟨u, rfl⟩
    let b : Fin k → (P : Subgroup f.range) := fun i => ⟨f.rangeRestrict (a i), ha i⟩
    exact ⟨FreeGroup.lift b u, DFunLike.congr_fun (lift_comp h b) u⟩
  · intro hp i
    exact congrArg (fun z : ∀ t : I, (eval t.val.val).range =>
      (z ⟨⟨j, hj⟩, hp⟩).val) (he i)

private theorem limit_words [Fact p.Prime] :
    ∃ (words : ℕ → Fin k → Word k) (v : Fin k → AllValues k),
      (∀ j : Test k, ∃ N, ∀ n ≥ N, ∀ i, eval j (words n i) = v i j) ∧
      (∀ j : Test k, IsPGroup p (FreeGroup.lift (fun i => v i j)).range) ∧
      (∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) := by
  classical
  let : Nonempty (Test k) := ⟨⟨0, fun _ => 1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Test k)
  let s (n : ℕ) := (Finset.range (n + 1)).image e
  choose a ha using fun n => finite_words (p := p) (s n)
  let : ∀ j : Test k, TopologicalSpace (PermAt j) := fun _ => ⊥
  let : ∀ j : Test k, DiscreteTopology (PermAt j) := fun _ => ⟨rfl⟩
  let z (n : ℕ) (j : Test k) (i : Fin k) := eval j (a n i)
  obtain ⟨l, φ, hφ, hl⟩ := CompactSpace.tendsto_subseq z
  have hc (j : Test k) : ∃ N, ∀ n ≥ N, ∀ i : Fin k,
      eval j (a (φ n) i) = l j i := by
    apply Filter.eventually_atTop.mp
    apply Filter.eventually_all.mpr
    intro i
    have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl j) i
    rw [nhds_discrete] at h
    exact Filter.tendsto_pure.mp h
  have hs (j : Test k) : ∃ n, j ∈ s (φ n) ∧ ∀ i, eval j (a (φ n) i) = l j i := by
    obtain ⟨m, hm⟩ := he j
    obtain ⟨N, hN⟩ := hc j
    refine ⟨max m N, ?_, hN _ (le_max_right _ _)⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((le_max_left m N).trans (hφ.id_le _))), hm⟩
  refine ⟨fun n => a (φ n), fun i j => l j i, hc, ?_, ?_⟩
  · intro j
    obtain ⟨n, hn, h⟩ := hs j
    change IsPGroup p (FreeGroup.lift (l j)).range
    rw [← funext h]
    exact (ha _ j hn).1
  · intro i
    funext j
    obtain ⟨n, hn, h⟩ := hs j.val
    exact (h i).symm.trans ((ha _ j.val hn).2 j.property i)

private theorem generated_le (words : ℕ → Fin k → Word k) (v : Fin k → AllValues k)
    (h : ∀ j : Test k, ∃ N, ∀ n ≥ N, ∀ i, eval j (words n i) = v i j) :
    Generated v ≤ Completion k := by
  classical
  choose N hN using h
  intro x hx s
  obtain ⟨u, hu⟩ := hx s
  let n := s.sup N
  refine ⟨FreeGroup.lift (words n) u, fun j hj => ?_⟩
  change eval j (FreeGroup.lift (words n) u) = x j
  rw [← hu j hj, lift_coord]
  exact DFunLike.congr_fun (lift_comp (eval j) (words n)) u |>.trans
    (congrArg (fun t : Fin k → PermAt j => FreeGroup.lift t u)
      (funext (hN j n (Finset.le_sup hj))))

private theorem coordinate_test (v : Fin k → AllValues k) (j : Test k)
    (hp : IsPGroup p (FreeGroup.lift (fun i => v i j)).range) :
    ∃ q : PTest k p, ∀ u w : Word k, pEval k p u q = pEval k p w q →
      FreeGroup.lift v u j = FreeGroup.lift v w j := by
  let g := FreeGroup.lift (fun i => v i j)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin g.range
  let f : g.range →* Equiv.Perm (Fin m) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom g.range g.range)
  have hf : Function.Injective f :=
    e.permCongrHom.injective.comp MulAction.toPerm_injective
  let t : Test k := ⟨m, fun i => f (g.rangeRestrict (FreeGroup.of i))⟩
  have ht : eval t = f.comp g.rangeRestrict := by
    apply MonoidHom.ext
    intro u
    exact (FreeGroup.lift_unique (f.comp g.rangeRestrict) (fun _ => rfl)).symm
  have he : (f.comp g.rangeRestrict).range = f.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr g.rangeRestrict_surjective,
      ← MonoidHom.range_eq_map]
  have hpt : IsPGroup p (eval t).range := by
    rw [ht, he]
    exact p_range hp f
  refine ⟨⟨t, hpt⟩, fun u w h => ?_⟩
  change eval t u = eval t w at h
  rw [ht] at h
  rw [lift_coord, lift_coord]
  exact congrArg Subtype.val (hf h)

private theorem section_exists (v : Fin k → AllValues k)
    (hp : ∀ j : Test k, IsPGroup p (FreeGroup.lift (fun i => v i j)).range)
    (hr : ∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) :
    ∃ s : PCompletion k p →* Generated v,
      (∀ x (j : PTest k p), (s x).val j.val = x.val j) ∧
      Function.Surjective s ∧
      (∀ j : Test k, ∃ q : PTest k p, ∀ x y : PCompletion k p,
        x.val q = y.val q → (s x).val j = (s y).val j) := by
  classical
  let g := FreeGroup.lift v
  have hg (u : Word k) (j : PTest k p) : g u j.val = pEval k p u j := by
    have h := FreeGroup.lift_unique ((pEval k p : Word k →* PValues k p))
      (fun i => (hr i).symm) (x := u)
    exact (congrFun (h.trans (DFunLike.congr_fun (lift_comp (restrictP k p) v) u).symm) j).symm
  choose q hq using fun j => coordinate_test v j (hp j)
  have hex (x : PCompletion k p) (j : Test k) :
      ∃ u : Word k, pEval k p u (q j) = x.val (q j) := by
    obtain ⟨u, hu⟩ := x.property {q j}
    exact ⟨u, hu _ (Finset.mem_singleton_self _)⟩
  choose a ha using hex
  let b (x : PCompletion k p) : AllValues k := fun j => g (a x j) j
  have hb (x : PCompletion k p) (j : Test k) (u : Word k)
      (hu : pEval k p u (q j) = x.val (q j)) : g u j = b x j :=
    hq j u (a x j) (hu.trans (ha x j).symm)
  have hm (x : PCompletion k p) : b x ∈ Generated v := by
    intro t
    obtain ⟨u, hu⟩ := x.property (t.image q)
    exact ⟨u, fun j hj => hb x j u (hu _ (Finset.mem_image_of_mem q hj))⟩
  let s : PCompletion k p →* Generated v :=
    { toFun := fun x => ⟨b x, hm x⟩
      map_one' := by
        apply Subtype.ext
        funext j
        have h := hb 1 j 1 (by simp)
        simpa [g] using h.symm
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext j
        have h := hb (x * y) j (a x j * a y j) (by
          rw [map_mul]
          exact congrArg₂ (· * ·) (ha x j) (ha y j))
        rw [map_mul] at h
        exact h.symm }
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x j
    obtain ⟨u, hu⟩ := x.property {q j.val, j}
    exact (hb x j.val u (hu _ (by simp))).symm.trans
      ((hg u j).trans (hu _ (by simp)))
  · intro y
    have hy : restrictP k p y.val ∈ PCompletion k p := by
      intro t
      obtain ⟨u, hu⟩ := y.property (t.image Subtype.val)
      exact ⟨u, fun j hj => (hg u j).symm.trans (hu _ (Finset.mem_image_of_mem _ hj))⟩
    let x : PCompletion k p := ⟨restrictP k p y.val, hy⟩
    refine ⟨x, Subtype.ext (funext fun j => ?_)⟩
    obtain ⟨u, hu⟩ := y.property {j, (q j).val}
    exact (hb x j u ((hg u (q j)).symm.trans (hu _ (by simp)))).symm.trans
      (hu _ (by simp))
  · intro j
    exact ⟨q j, fun x y h => (hb y j (a x j) ((ha x j).trans h))⟩

end OMA.Mo324430Aux

open OMA.Mo324430Aux

theorem OMA.solution : type_of% @OMA.S_mo_324430.main := by
  intro k p hp
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨words, v, hc, hv, hr⟩ := limit_words (k := k) (p := p)
  exact ⟨words, v, hc, hv, hr, generated_le words v hc, section_exists v hv hr⟩
