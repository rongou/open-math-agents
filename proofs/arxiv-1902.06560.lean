import OMAStatements.S_arxiv_1902_06560
import Mathlib

namespace OMA.Helpers

open Classical in
/-- `ρ` extended by `1` off `H`. -/
noncomputable def a1902Ext {G K : Type*} [Group G] [Group K] (H : Subgroup G) (ρ : H →* K)
    (g : G) : K :=
  if h : g ∈ H then ρ ⟨g, h⟩ else 1

theorem a1902Ext_mem {G K : Type*} [Group G] [Group K] {H : Subgroup G} (ρ : H →* K)
    {g : G} (h : g ∈ H) : a1902Ext H ρ g = ρ ⟨g, h⟩ := by
  simp [a1902Ext, h]

theorem a1902Ext_mul {G K : Type*} [Group G] [Group K] {H : Subgroup G} (ρ : H →* K)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    a1902Ext H ρ (x * y) = a1902Ext H ρ x * a1902Ext H ρ y := by
  rw [a1902Ext_mem ρ (H.mul_mem hx hy), a1902Ext_mem ρ hx, a1902Ext_mem ρ hy, ← map_mul]
  rfl

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_06560.main := by
  classical
  intro G K _ _ H hN μ hμH hcos hμ ρ hρ
  set r := a1902Ext H ρ with hr
  have rmem : ∀ {g} (h : g ∈ H), r g = ρ ⟨g, h⟩ := fun h => a1902Ext_mem ρ h
  have rmul : ∀ {x y}, x ∈ H → y ∈ H → r (x * y) = r x * r y := fun hx hy => a1902Ext_mul ρ hx hy
  have hμμ : r (μ ^ 2) = 1 := by rw [rmem hμ]; exact hρ
  constructor
  · rintro ⟨F, hF⟩
    have hFH : ∀ b : H, F b = ρ b := fun b => DFunLike.congr_fun hF b
    refine ⟨F μ, ?_, fun b => ?_⟩
    · rw [← map_pow, show μ ^ 2 = ((⟨μ ^ 2, hμ⟩ : H) : G) from rfl, hFH]
      exact hρ
    · rw [← hFH b, ← map_inv, ← map_mul, ← map_mul, ← hFH]
  · rintro ⟨A, hA2, hA⟩
    have hconj : ∀ {b}, b ∈ H → A * r b = r (μ * b * μ⁻¹) * A := by
      intro b hb
      have := hA ⟨b, hb⟩
      rw [rmem hb, rmem (hN.conj_mem b hb μ), ← this]
      group
    have hAA : A * A = 1 := by rw [← sq]; exact hA2
    let F : G → K := fun g => if g ∈ H then r g else r (g * μ⁻¹) * A
    have Fin : ∀ {g}, g ∈ H → F g = r g := fun h => if_pos h
    have Fout : ∀ {g}, g ∉ H → F g = r (g * μ⁻¹) * A := fun h => if_neg h
    have offH : ∀ {g}, g ∉ H → g * μ⁻¹ ∈ H := fun h => (hcos _).resolve_left h
    have Fmul : ∀ g k, F (g * k) = F g * F k := by
      intro g k
      by_cases hg : g ∈ H <;> by_cases hk : k ∈ H
      · rw [Fin (H.mul_mem hg hk), Fin hg, Fin hk, rmul hg hk]
      · have hgk : g * k ∉ H := fun h => hk (by simpa using H.mul_mem (H.inv_mem hg) h)
        rw [Fout hgk, Fin hg, Fout hk, mul_assoc g k, rmul hg (offH hk), mul_assoc]
      · have hgk : g * k ∉ H := fun h => hg (by simpa using H.mul_mem h (H.inv_mem hk))
        have e1 : g * k * μ⁻¹ = (g * μ⁻¹) * (μ * k * μ⁻¹) := by group
        rw [Fout hgk, Fout hg, Fin hk, mul_assoc (r (g * μ⁻¹)) A (r k), hconj hk, ← mul_assoc,
          ← rmul (offH hg) (hN.conj_mem k hk μ), e1]
      · have h1 := offH hg
        have h2 := offH hk
        have h3 : μ * (k * μ⁻¹) * μ⁻¹ ∈ H := hN.conj_mem _ h2 μ
        have hgk : g * k ∈ H := by
          have : g * k = (g * μ⁻¹) * (μ * (k * μ⁻¹) * μ⁻¹) * μ ^ 2 := by group
          rw [this]
          exact H.mul_mem (H.mul_mem h1 h3) hμ
        rw [Fin hgk, Fout hg, Fout hk]
        have step : r (g * μ⁻¹) * A * (r (k * μ⁻¹) * A) =
            r (g * μ⁻¹) * r (μ * (k * μ⁻¹) * μ⁻¹) := by
          calc r (g * μ⁻¹) * A * (r (k * μ⁻¹) * A)
              = r (g * μ⁻¹) * (A * r (k * μ⁻¹)) * A := by group
            _ = r (g * μ⁻¹) * (r (μ * (k * μ⁻¹) * μ⁻¹) * A) * A := by rw [hconj h2]
            _ = r (g * μ⁻¹) * r (μ * (k * μ⁻¹) * μ⁻¹) * (A * A) := by group
            _ = r (g * μ⁻¹) * r (μ * (k * μ⁻¹) * μ⁻¹) := by rw [hAA, mul_one]
        have e2 : g * k = (g * μ⁻¹) * (μ * (k * μ⁻¹) * μ⁻¹) * μ ^ 2 := by group
        rw [step, ← rmul h1 h3, e2, rmul (H.mul_mem h1 h3) hμ, hμμ, mul_one]
    refine ⟨{ toFun := F, map_one' := ?_, map_mul' := Fmul }, ?_⟩
    · rw [Fin H.one_mem, rmem H.one_mem]
      exact map_one ρ
    · ext b
      show F b = ρ b
      rw [Fin b.2, rmem b.2]
