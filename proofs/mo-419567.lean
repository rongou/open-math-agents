import OMAStatements.S_mo_419567

namespace OMA.X_mo_419567

open OMA.S_mo_419567
open scoped Kronecker Matrix commutatorElement

variable {G : Type*} [Group G] [Fintype G] {n : ℕ}
variable (ρ : G →* Matrix (Fin n) (Fin n) ℂ)

noncomputable def tensorRep : G →* Matrix (Four n) (Four n) ℂ where
  toFun := mixed ρ
  map_one' := by simp only [mixed, inv_one, map_one, Matrix.transpose_one, Matrix.one_kronecker_one]
  map_mul' x y := by simp only [mixed, mul_inv_rev, map_mul, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : G →* Matrix ι ι ℂ)

noncomputable def average : Matrix ι ι ℂ := (Fintype.card G : ℂ)⁻¹ • ∑ g, T g

lemma avg_right (g : G) : average T * T g = average T := by
  unfold average
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [← map_mul]
  rw [(Group.mulRight_bijective g).sum_comp (T : G → Matrix ι ι ℂ)]

lemma avg_left (g : G) : T g * average T = average T := by
  unfold average
  rw [Matrix.mul_smul, Matrix.mul_sum]
  simp_rw [← map_mul]
  rw [(Group.mulLeft_bijective g).sum_comp (T : G → Matrix ι ι ℂ)]

lemma left_ext {S : Set G} (hS : Subgroup.closure S = ⊤) (C : Matrix ι ι ℂ)
    (hc : ∀ s ∈ S, T s * C = C) (g : G) : T g * C = C := by
  have hg : g ∈ Subgroup.closure S := by simp [hS]
  apply Subgroup.closure_induction (p := fun g _ => T g * C = C) hc (by simp) _ _ hg
  · intro x y _ _ hx hy
    rw [map_mul,mul_assoc,hy,hx]
  · intro x _ hx
    calc
      T x⁻¹ * C = T x⁻¹ * (T x * C) := congrArg _ hx.symm
      _ = C := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma right_ext {S : Set G} (hS : Subgroup.closure S = ⊤) (C : Matrix ι ι ℂ)
    (hc : ∀ s ∈ S, C * T s = C) (g : G) : C * T g = C := by
  have hg : g ∈ Subgroup.closure S := by simp [hS]
  apply Subgroup.closure_induction (p := fun g _ => C * T g = C) hc (by simp) _ _ hg
  · intro x y _ _ hx hy
    rw [map_mul,← mul_assoc,hx,hy]
  · intro x _ hx
    calc
      C * T x⁻¹ = (C * T x) * T x⁻¹ := congrArg (· * T x⁻¹) hx.symm
      _ = C := by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

lemma count_scale (C : Matrix ι ι ℂ) : (Fintype.card G : ℂ)⁻¹ • (∑ _ : G, C) = C := by
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

lemma average_sol {S : Set G} (hS : Subgroup.closure S = ⊤) :
    projectorEquations ρ S (average (tensorRep ρ)) := by
  let T := tensorRep ρ
  refine ⟨fun g _ => avg_right T g, ?_⟩
  intro C hc
  change average T * C = C
  unfold average
  rw [Matrix.smul_mul,Matrix.sum_mul]
  simp_rw [left_ext T hS C hc]
  exact count_scale C

lemma unique_sol {S : Set G} (hS : Subgroup.closure S = ⊤) {P}
    (hp : projectorEquations ρ S P) : P = average (tensorRep ρ) := by
  let T := tensorRep ρ
  have h : P * average T = P := by
    unfold average
    rw [Matrix.mul_smul,Matrix.mul_sum]
    simp_rw [right_ext T hS P hp.1]
    exact count_scale P
  exact h.symm.trans (hp.2 _ (fun g _ => avg_left T g))

def reorder (n : ℕ) : (Four n × Four n) ≃ (Four n × Four n) where
  toFun t := (((t.1.1.2,t.1.2.2),(t.2.2.1,t.1.1.1)),((t.1.2.1,t.2.1.1),(t.2.1.2,t.2.2.2)))
  invFun t := (((t.1.2.2,t.1.1.1),(t.2.1.1,t.1.1.2)),((t.2.1.2,t.2.2.1),(t.1.2.1,t.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma word (x z : G) : ⁅⁅x,z⁆,z⁆ = x*(z*(x⁻¹*(z*(x*(z⁻¹*(x⁻¹*z⁻¹)))))) := by
  simp [commutatorElement_def,mul_assoc]

set_option maxHeartbeats 1600000 in
lemma word_trace (x z : G) :
    (ρ ⁅⁅x,z⁆,z⁆).trace = ∑ t : Four n × Four n,
      weight (ρ x) (ρ x⁻¹) t.1 t.2 * mixed ρ z t.1 t.2 := by
  let f := fun t : Four n × Four n => weight (ρ x) (ρ x⁻¹) t.1 t.2 * mixed ρ z t.1 t.2
  change _ = ∑ t, f t
  rw [← (reorder n).sum_comp f,word]
  simp only [map_mul, Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum,
    Four,Fintype.sum_prod_type,f,weight,reorder,Equiv.coe_fn_mk,mixed,Matrix.kronecker_apply,Matrix.transpose_apply]
  iterate 8 apply Finset.sum_congr rfl; intro _ _
  ring

lemma formula (x : G) :
    (Fintype.card G : ℂ)⁻¹ * (∑ z : G, (ρ ⁅⁅x,z⁆,z⁆).trace) =
    ∑ t : Four n × Four n, weight (ρ x) (ρ x⁻¹) t.1 t.2 * average (tensorRep ρ) t.1 t.2 := by
  simp_rw [word_trace ρ]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have ht (g : G) : tensorRep ρ g = mixed ρ g := rfl
  simp only [← Finset.mul_sum,average,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,ht]
  ring

end OMA.X_mo_419567

open OMA.X_mo_419567

theorem OMA.solution : type_of% @OMA.S_mo_419567.main := by
  intro G _ _ n _ ρ _ S hS
  exact ⟨⟨average (tensorRep ρ), average_sol ρ hS, fun _ h => unique_sol ρ hS h⟩,
    fun _ h x => (unique_sol ρ hS h) ▸ formula ρ x⟩
