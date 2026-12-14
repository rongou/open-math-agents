import OMAStatements.S_mo_236521
import Mathlib
-- Credit: @pankajarm

namespace X186w3A

/-- linear evaluation map v ↦ (t, ω) ↦ ∑ j, v j * B t ω j -/
def phiMap {T Ω : Type} {m : ℕ} (B : T → Ω → Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (T → Ω → ℝ) where
  toFun v := fun t ω => ∑ j, v j * B t ω j
  map_add' := by
    intro v w; funext t ω; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v; funext t ω; simp [Finset.mul_sum, mul_assoc]

lemma phiMap_apply {T Ω : Type} {m : ℕ} (B : T → Ω → Fin m → ℝ) (v : Fin m → ℝ) (t : T) (ω : Ω) :
    phiMap B v t ω = ∑ j, v j * B t ω j := rfl

lemma memY {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
    (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
    (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) (θ : Θ) :
    phiMap B (γ θ) ∈ S := by
  have h := S.sub_mem (hlog θ) (hφ θ)
  convert h using 1
  funext t ω
  simp [phiMap_apply, hL, Real.log_exp]

lemma span_le {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
    (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
    (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) :
    Submodule.span ℝ (Set.range γ) ≤ S.comap (phiMap B) := by
  rw [Submodule.span_le]
  rintro _ ⟨θ, rfl⟩
  exact memY S γ B φ L hL hlog hφ θ

lemma span_equiv_top {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (s : Set V) :
    Submodule.span ℝ (e '' s) = ⊤ ↔ Submodule.span ℝ s = ⊤ := by
  have h := Submodule.map_span (e : V →ₗ[ℝ] W) s
  rw [LinearEquiv.coe_coe] at h
  rw [← h]
  constructor
  · intro h1
    rw [← Submodule.comap_map_eq_of_injective (f := (e : V →ₗ[ℝ] W)) e.injective (Submodule.span ℝ s),
      h1, Submodule.comap_top]
  · intro h1
    rw [h1, Submodule.map_top]
    exact LinearEquiv.range e

theorem part1 : ∀ {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      ∃ (k : ℕ) (_ : k ≤ m) (γ' : Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
        (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' θ i * B' t ω i) + φ t θ)) ∧
        (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S) ∧
        Submodule.span ℝ (Set.range γ') = ⊤ := by
  intro T Ω Θ m S γ B φ L hL hlog hφ
  have hV := span_le S γ B φ L hL hlog hφ
  set V := Submodule.span ℝ (Set.range γ) with hVdef
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  let ι : Θ → V := fun θ => ⟨γ θ, Submodule.subset_span ⟨θ, rfl⟩⟩
  refine ⟨Module.finrank ℝ V, (Submodule.finrank_le V).trans (by simp),
    fun θ => b.equivFun (ι θ), fun t ω i => phiMap B (b i : Fin m → ℝ) t ω, ?_, ?_, ?_⟩
  · intro t θ ω
    rw [hL]
    congr 2
    have h := congrArg (fun v : V => phiMap B (v : Fin m → ℝ) t ω) (b.sum_equivFun (ι θ))
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
    rw [← phiMap_apply, ← h]
    simp [Finset.sum_apply, smul_eq_mul, ι]
  · intro i
    exact hV (b i).2
  · have hr : Set.range (fun θ => b.equivFun (ι θ)) = b.equivFun '' Set.range ι := by
      rw [← Set.range_comp]; rfl
    rw [hr]
    rw [span_equiv_top]
    have : Submodule.span ℝ (Set.range ι) = ⊤ := by
      have h2 := Submodule.span_span_coe_preimage (R := ℝ) (s := Set.range γ)
      convert h2 using 2
      ext ⟨v, hv⟩
      simp [ι]
    exact this

theorem part2 : ∀ {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      Submodule.span ℝ (Set.range γ) = ⊤ →
      ∀ j : Fin m, (fun t ω => B t ω j) ∈ S := by
  intro T Ω Θ m S γ B φ L hL hlog hφ htop j
  have hV := span_le S γ B φ L hL hlog hφ
  rw [htop] at hV
  have h := hV (Submodule.mem_top (x := Pi.single j 1))
  simp only [Submodule.mem_comap] at h
  convert h using 1
  funext t ω
  simp [phiMap_apply, Pi.single_apply]

theorem part3 : ∀ {T Ω Θ : Type} {m k : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : T → Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ) (θ₀ : Fin k → Θ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ t θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      (∀ t θ, γ t θ ∈ Submodule.span ℝ (Set.range (fun i : Fin k => γ t (θ₀ i)))) →
      ∃ (γ' : T → Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
        (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' t θ i * B' t ω i) + φ t θ)) ∧
        (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S) := by
  intro T Ω Θ m k S γ B φ L θ₀ hL hlog hφ hspan
  have hc : ∀ t θ, ∃ c : Fin k → ℝ, ∑ i, c i • γ t (θ₀ i) = γ t θ := fun t θ =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan t θ)
  choose c hc using hc
  refine ⟨c, fun t ω i => ∑ j, γ t (θ₀ i) j * B t ω j, ?_, ?_⟩
  · intro t θ ω
    rw [hL]
    congr 2
    conv_lhs => rw [← hc t θ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro i
    have h := S.sub_mem (hlog (θ₀ i)) (hφ (θ₀ i))
    convert h using 1
    funext t ω
    simp [hL, Real.log_exp]

end X186w3A

theorem OMA.solution : type_of% @OMA.S_mo_236521.main :=
  ⟨X186w3A.part1, X186w3A.part2, X186w3A.part3⟩
