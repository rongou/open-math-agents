import OMAStatements.S_wpc_syz_conjecture

open OMA.S_wpc_syz_conjecture

open Manifold
open scoped Manifold ContDiff

namespace OMA.P_wpc_syz_conjecture

open Manifold
open scoped Manifold ContDiff

abbrev M2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 1))) 1

def Jl : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-(v.ofLp 1), v.ofLp 0]
  map_add' v w := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    ext i; fin_cases i <;> simp

def om (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0

lemma Jl_apply0 (v : EuclideanSpace ℝ (Fin 2)) : (Jl v).ofLp 0 = -(v.ofLp 1) := rfl
lemma Jl_apply1 (v : EuclideanSpace ℝ (Fin 2)) : (Jl v).ofLp 1 = v.ofLp 0 := rfl

lemma pos (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) : 0 < om v (Jl v) := by
  simp only [om, Jl_apply0, Jl_apply1]
  by_contra hc
  apply hv
  have h0 : v.ofLp 0 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have h1 : v.ofLp 1 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

lemma kahler : IsKahlerCompatible om Jl := by
  refine ⟨?_, ?_, pos⟩
  · intro v; ext i; fin_cases i <;> simp [Jl_apply0, Jl_apply1]
  · intro v w; simp only [om, Jl_apply0, Jl_apply1]; ring

lemma sympl : IsSymplecticForm om := by
  refine ⟨?_, ?_⟩
  · intro v w; simp only [om]; ring
  · intro v hv; exact ⟨Jl v, (pos v hv).ne'⟩

noncomputable def CY : CalabiYau 1 M2 := by
  classical
  exact
  { omega := fun _ => om
    J := fun _ => Jl
    vol := fun _ vs => if vs = 0 then 1 else -1
    symplectic := fun _ => sympl
    kahler := fun _ => kahler
    volume_ne_zero := fun _ => ⟨0, by simp⟩ }

lemma vol_ne (x : M2) (vs : Fin 1 → TangentSpace (𝓡 (2 * 1)) x) (h : vs ≠ 0) :
    CY.vol x vs = -1 := by
  unfold CY
  dsimp only
  split_ifs with hc
  · exact absurd hc h
  · rfl

lemma vol_zero (x : M2) : CY.vol x 0 = 1 := by
  unfold CY
  dsimp only
  split_ifs with hc
  · rfl
  · exact absurd rfl hc

end OMA.P_wpc_syz_conjecture

open OMA.P_wpc_syz_conjecture in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_syz_conjecture.main) := by
  classical
  intro h
  obtain ⟨F, _⟩ := h 1 M2 CY
  let _ := F.topB
  let _ := F.chartB
  have _ := F.manB
  let x0 : M2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let f := mfderiv (𝓡 (2 * 1)) (𝓡 1) F.π x0
  let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun v => f v
      map_add' := fun a b => f.map_add a b
      map_smul' := fun c a => f.map_smul c a }
  have hk : LinearMap.ker g ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h0 : (fun _ : Fin 1 => v) ≠ 0 := fun hc => hv0 (congrFun hc 0)
  have e0 := F.special (F.π x0) x0 rfl 0 (fun i => by simp [IsVertical])
    (by rw [vol_zero]; exact one_ne_zero)
  have e1 := F.special (F.π x0) x0 rfl (fun _ => v) (fun _ => LinearMap.mem_ker.mp hv)
    (by rw [vol_ne x0 _ h0]; norm_num)
  rw [vol_zero] at e0
  rw [vol_ne x0 _ h0] at e1
  simp at e0 e1
  rw [← e0] at e1
  exact Real.pi_ne_zero e1
