import OMAStatements.S_mo_72124

namespace OMA.S_mo_72124

def walkA : List Lattice :=
  [(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(1,2),(2,2),(3,2),(3,3),(2,3),(1,3),(0,3),(0,2),(0,1),(0,0)]

def walkB : List Lattice :=
  [(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(2,3),(1,3),(0,3),(0,4)]

theorem hamA : Hamiltonian 4 walkA := by decide
theorem hamB : Hamiltonian 4 walkB := by decide

theorem plane_paths {x x' y y' : Plane} (γ : Path x y) (δ : Path x' y') (hx : x = x') (hy : y = y') :
    γ.toContinuousMap.HomotopicRel δ.toContinuousMap {0,1} := by
  subst hx; subst hy
  exact SimplyConnectedSpace.paths_homotopic γ δ

theorem homA : (realize 4 walkA).HomotopicRel (ContinuousMap.const _ 0) {0,1} := by
  have h := (plane_paths (trace 0 walkA) (Path.refl (0:Plane)) (by simp [point]) (by
    simp [point, walkA, endpoint])).comp_continuousMap (project 4)
  have e : (ContinuousMap.const unitInterval (0 : Torus 4)) =
      (project 4).comp (Path.refl (0:Plane)).toContinuousMap := by
    ext t <;> rfl
  rw [e]; exact h

theorem homB : (realize 4 walkB).HomotopicRel (meridian 4) {0,1} :=
  (plane_paths (trace 0 walkB) (Path.segment (0:Plane) (0,((4:ℕ):ℝ))) (by simp [point]) (by
    simp [point, walkB, endpoint])).comp_continuousMap (project 4)

theorem nontriv : ¬(meridian 4).HomotopicRel (ContinuousMap.const _ 0) {0,1} := by
  intro h
  have cov := AddCircle.isCoveringMap_coe (p := ((4:ℕ):ℝ))
  let g : C(Torus 4, AddCircle ((4:ℕ):ℝ)) := ⟨Prod.snd, continuous_snd⟩
  have h2 := h.comp_continuousMap g
  let f₀ : C(unitInterval, ℝ) :=
    ⟨fun t => (Path.segment (0:Plane) (0,((4:ℕ):ℝ)) t).2, continuous_snd.comp (Path.continuous _)⟩
  have e1 : g.comp (meridian 4) = ContinuousMap.comp ⟨_, cov.continuous⟩ f₀ := by
    ext t; rfl
  have e2 : g.comp (ContinuousMap.const _ 0) =
      ContinuousMap.comp ⟨_, cov.continuous⟩ (ContinuousMap.const unitInterval (0:ℝ)) := by
    ext t; simp [g]
  rw [e1, e2] at h2
  have h3 := (cov.homotopicRel_iff_comp ⟨0, by simp, by simp [f₀]⟩).mpr h2
  have := h3.fst_eq_snd (x := 1) (by simp)
  simp [f₀] at this

theorem witness : HasWitness :=
  ⟨4, by norm_num, walkA, walkB, hamA, hamB, homA, homB, nontriv⟩

end OMA.S_mo_72124

theorem OMA.solution : type_of% @OMA.S_mo_72124.main := OMA.S_mo_72124.witness
