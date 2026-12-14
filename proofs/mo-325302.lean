import OMAStatements.S_mo_325302

open OMA.S_mo_325302

namespace OMA.P_mo_325302

theorem telescope : ∀ (n : ℕ) (f : Fin (n + 1) → ℕ) (g : Fin n → ℕ),
    (∀ i : Fin n, f i.succ = f i.castSucc + g i) → f (Fin.last n) = f 0 + ∑ i, g i := by
  intro n
  induction n with
  | zero => intro f g _; simp
  | succ n ih =>
    intro f g h
    have h1 := ih (fun j => f j.castSucc) (fun j => g j.castSucc) (fun i => by
      have := h i.castSucc
      have e1 : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [e1] at this
      exact this)
    have h2 := h (Fin.last n)
    have e3 : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    have e4 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
    rw [e3] at h2
    rw [Fin.sum_univ_castSucc, h2, h1, e4]
    ring

theorem step {k A : Type} [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
    (N M : Submodule A A) (hNM : N ≤ M) (I : Ideal A)
    (e : (M ⧸ N.comap M.subtype) ≃ₗ[A] A ⧸ I) :
    Module.finrank k M = Module.finrank k N + Module.finrank k (A ⧸ I) := by
  have hfin : Module.Finite k M :=
    Module.Finite.of_injective (M.subtype.restrictScalars k) Subtype.val_injective
  set P := N.comap M.subtype
  have h1 := Submodule.finrank_quotient_add_finrank (P.restrictScalars k)
  have h2 : Module.finrank k (M ⧸ P.restrictScalars k) = Module.finrank k (A ⧸ I) :=
    ((Submodule.Quotient.restrictScalarsEquiv k P).trans (e.restrictScalars k)).finrank_eq
  have h3 : Module.finrank k (P.restrictScalars k) = Module.finrank k N :=
    (((Submodule.restrictScalarsEquiv k A M P).restrictScalars k).trans
      ((Submodule.comapSubtypeEquivOfLe hNM).restrictScalars k)).finrank_eq
  omega

end OMA.P_mo_325302

open OMA.P_mo_325302 in
theorem OMA.solution : type_of% @OMA.S_mo_325302.main := by
  intro k A _ _ _ _
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsNoetherian k A := inferInstance
  have : IsNoetherianRing A := isNoetherian_of_tower k inferInstance
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨s, hhead, hlast⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A A
  have hsimple : ∀ i : Fin s.length, ∃ I : Ideal A, I.IsMaximal ∧
      Nonempty ((s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[A] A ⧸ I) := by
    intro i
    have hcov : s i.castSucc ⋖ s i.succ := s.step i
    have := (covBy_iff_quot_is_simple hcov.le).1 hcov
    exact isSimpleModule_iff_quot_maximal.1 this
  choose I hI he using hsimple
  let x : Fin s.length → MaximalSpectrum A := fun i => ⟨I i, hI i⟩
  refine ⟨Finset.univ, s, x, fun p => Finset.mem_univ p, hhead, hlast, fun i => he i, ?_⟩
  have htel := telescope s.length (fun j => Module.finrank k (s j))
    (fun i => Module.finrank k (A ⧸ (x i).asIdeal))
    (fun i => step _ _ (s.step i).le _ (he i).some)
  have h0 : Module.finrank k (s 0) = 0 := by
    have : s 0 = ⊥ := hhead
    rw [this]; exact Module.finrank_zero_of_subsingleton
  have hl : Module.finrank k (s (Fin.last s.length)) = Module.finrank k A := by
    have : s (Fin.last s.length) = ⊤ := hlast
    rw [this]
    exact (Submodule.topEquiv.restrictScalars k).finrank_eq
  simp only at htel
  rw [hl, h0, zero_add] at htel
  rw [htel]
  unfold residueMultiplicity
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := x)
    (fun i _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Module.finrank k (A ⧸ p.asIdeal)), Finset.sum_const,
    smul_eq_mul]
  intro i hi
  rw [(Finset.mem_filter.1 hi).2]
