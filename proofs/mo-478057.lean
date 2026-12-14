import OMAStatements.S_mo_478057

open OMA.S_mo_478057

namespace OMA.P_mo_478057

open MulAction

lemma stab_mk {G : Type} [Group G] (K : Subgroup G) (g : G) :
    stabilizer G ((g : G ⧸ K)) = K.map (MulAut.conj g).toMonoidHom := by
  have h : ((g : G ⧸ K)) = g • ((1 : G) : G ⧸ K) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  rw [h, stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]

end OMA.P_mo_478057

theorem OMA.solution : type_of% @OMA.S_mo_478057.main := by
  intro G _ _ H K
  classical
  letI := Fintype.ofFinite (G ⧸ K)
  letI := Fintype.ofFinite (Subgroup G)
  letI : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  have key : ∀ L : Subgroup G, mark L K = ∑ M ∈ Finset.Ici L, exactMark M K := by
    intro L
    unfold mark exactMark
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : G ⧸ K => MulAction.stabilizer G x)
      (t := Finset.Ici L) (fun x hx => by simpa using hx)]
    push_cast
    refine Finset.sum_congr rfl fun M hM => ?_
    congr 1
    rw [Finset.filter_filter]
    have hM' : L ≤ M := by simpa using hM
    congr 1
    exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ hM', h⟩⟩
  have h1 : dualMark H K = exactMark H K := by
    unfold dualMark
    exact (IncidenceAlgebra.moebius_inversion_top (fun M => exactMark M K)
      (fun L => mark L K) key H).symm
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold exactMark
  simp only [Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, by rw [← OMA.P_mo_478057.stab_mk]; exact hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨(g : G ⧸ K), by rw [OMA.P_mo_478057.stab_mk]; exact hg⟩
