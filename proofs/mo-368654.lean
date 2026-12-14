import OMAStatements.S_mo_368654
import Mathlib

open OMA.S_mo_368654

namespace OMA.P_mo_368654
open Set OMA.S_mo_368654

section
variable {G H I : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space H]

lemma uniq {s : I → G} (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ τ : G →* H) (hρ : Continuous ρ) (hτ : Continuous τ) (h : ∀ i, ρ (s i) = τ (s i)) :
    ρ = τ := by
  have hE : (Subgroup.closure (range s)).topologicalClosure ≤ MonoidHom.eqLocus ρ τ := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    · exact isClosed_eq hρ hτ
  ext g
  exact hE (hs ▸ Subgroup.mem_top g)

lemma graph_mem {s : I → G} (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ : G →* H) (hρ : Continuous ρ) (g : G) :
    (g, ρ g) ∈ closedGraph s (fun i => ρ (s i)) := by
  let φ : G →* G × H := (MonoidHom.id G).prod ρ
  have hφ : Continuous φ := continuous_id.prodMk hρ
  have hE : (Subgroup.closure (range s)).topologicalClosure ≤
      (closedGraph s (fun i => ρ (s i))).comap φ := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
    · exact (Subgroup.isClosed_topologicalClosure _).preimage hφ
  exact hE (hs ▸ Subgroup.mem_top g)

lemma graph_sub {s : I → G} (ρ : G →* H) (hρ : Continuous ρ) (x : G × H)
    (hx : x ∈ closedGraph s (fun i => ρ (s i))) : x.2 = ρ x.1 := by
  have hE : closedGraph s (fun i => ρ (s i)) ≤
      MonoidHom.eqLocus (MonoidHom.snd G H) (ρ.comp (MonoidHom.fst G H)) := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (rfl : ρ (s i) = ρ (s i))
    · exact isClosed_eq continuous_snd (hρ.comp continuous_fst)
  exact hE hx

lemma graph_homeo {s : I → G} (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ : G →* H) (hρ : Continuous ρ) :
    IsHomeomorph (first s (fun i => ρ (s i))) := by
  let e : closedGraph s (fun i => ρ (s i)) ≃ₜ G :=
    { toFun := fun x => x.1.1
      invFun := fun g => ⟨(g, ρ g), graph_mem hs ρ hρ g⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, hx⟩ := x
        have := graph_sub ρ hρ (a, b) hx
        simp only at this
        subst this
        rfl
      right_inv := fun g => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk hρ).subtype_mk _ }
  have : ⇑(first s (fun i => ρ (s i))) = ⇑e := rfl
  rw [this]
  exact e.isHomeomorph

noncomputable def toRep {s : I → G} {A : I → H} (h : IsHomeomorph (first s A)) : G →* H :=
  (second s A).comp (MulEquiv.ofBijective (first s A) h.bijective).symm.toMonoidHom

lemma toRep_cont {s : I → G} {A : I → H} (h : IsHomeomorph (first s A)) :
    Continuous (toRep h) := by
  have : ⇑(toRep h) = (fun x : closedGraph s A => x.1.2) ∘ (h.homeomorph _).symm := by
    funext g
    rfl
  rw [this]
  exact (continuous_snd.comp continuous_subtype_val).comp (h.homeomorph _).symm.continuous

lemma toRep_s {s : I → G} {A : I → H} (h : IsHomeomorph (first s A)) (i : I) :
    toRep h (s i) = A i := by
  have hx : ((s i, A i) : G × H) ∈ closedGraph s A :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have : (MulEquiv.ofBijective (first s A) h.bijective).symm (s i) = ⟨_, hx⟩ := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  show second s A ((MulEquiv.ofBijective (first s A) h.bijective).symm (s i)) = A i
  rw [this]
  rfl

end

def Am : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def Bm (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t, 1 - t ^ 2; 1, -t]

lemma Am_sq : Am * Am = 1 := by
  rw [Am, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr 1 <;> simp

lemma Bm_sq (t : ℂ) : Bm t * Bm t = 1 := by
  rw [Bm, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

noncomputable def invol (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M * M = 1) : MatrixUnits 2 ℂ := ⟨M, M, h, h⟩

noncomputable def gens (t : ℂ) (b : Bool) : MatrixUnits 2 ℂ :=
  if b then invol (Bm t) (Bm_sq t) else invol Am Am_sq

noncomputable def fam (t : ℂ) : FreeGroup Bool →* MatrixUnits 2 ℂ := FreeGroup.lift (gens t)

end OMA.P_mo_368654

open OMA.P_mo_368654 in
theorem OMA.solution : type_of% @OMA.S_mo_368654.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G I k _ _ _ _ _ _ _ n s p hs
    let toT : Reps n s p → Tuples n s p := fun ρ =>
      ⟨fun i => ρ.val (s i), fun i => ρ.2.2 i, graph_homeo hs ρ.1 ρ.2.1⟩
    let toR : Tuples n s p → Reps n s p := fun A =>
      ⟨toRep A.2.2, toRep_cont A.2.2, fun i => by rw [toRep_s]; exact A.2.1 i⟩
    refine ⟨⟨{ toFun := toT
               invFun := toR
               left_inv := fun ρ => Subtype.ext
                  (uniq hs (toRep (toT ρ).2.2) ρ.1 (toRep_cont (toT ρ).2.2) ρ.2.1
                    (fun i => toRep_s (toT ρ).2.2 i))
               right_inv := fun A => Subtype.ext (funext fun i => toRep_s A.2.2 i) },
             fun ρ i => rfl⟩, ?_⟩
    intro ρ τ U
    constructor
    · intro h i
      exact h _
    · intro h g
      have hc : Continuous ((MulAut.conj U).toMonoidHom.comp ρ.1) := by
        show Continuous fun g => U * ρ.1 g * U⁻¹
        exact (continuous_const.mul ρ.2.1).mul continuous_const
      have := uniq hs ((MulAut.conj U).toMonoidHom.comp ρ.1) τ.1 hc τ.2.1 (fun i => h i)
      exact DFunLike.congr_fun this g
  · intro k _ d r n R p
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨fun i => ρ (generator R i), hρ, fun j => ?_⟩
      have hcomp : FreeGroup.lift (fun i => ρ (generator R i)) =
          ρ.comp (QuotientGroup.mk' (Subgroup.normalClosure (Set.range R))) := by
        ext i
        simp [generator]
      rw [hcomp, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_range_self j)), map_one]
    · rintro ⟨A, hA, hR⟩
      refine ⟨QuotientGroup.lift _ (FreeGroup.lift A) ?_, fun i => ?_⟩
      · apply Subgroup.normalClosure_le_normal
        rintro _ ⟨j, rfl⟩
        exact hR j
      · simp [generator, QuotientGroup.lift_mk, hA]
  · refine ⟨fam, fun t i => ?_, fun s t U h => ?_⟩
    · cases i <;>
        simp [fam, gens, invol, Am, Bm, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
          Matrix.det_fin_two_of] <;> ring
    · have key : U * (fam s (FreeGroup.of false) * fam s (FreeGroup.of true)) * U⁻¹ =
          fam t (FreeGroup.of false) * fam t (FreeGroup.of true) := by
        rw [← h false, ← h true]
        group
      have := congrArg (fun V : MatrixUnits 2 ℂ => Matrix.trace V.val) key
      simp only [Units.val_mul] at this
      rw [Matrix.trace_units_conj] at this
      simp [fam, gens, invol, Am, Bm, Matrix.trace_fin_two] at this
      linear_combination this / 2
