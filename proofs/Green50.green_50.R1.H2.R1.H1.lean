import OMAReductions.R_Green50_green_50_R1_H2_R1
import Mathlib

/-! Proof of `OMA.R_Green50_green_50_R1_H2_R1.H1`: reducing Green's problem 50 integer core to
sets containing zero and spanning the ambient `𝔽₂ⁿ` space by translation and restriction to the
linear span. -/

open scoped Pointwise
open Finset

namespace OMA.P_Green50_green_50_R1_H2_R1_H1

private lemma ten_nsmul_eq_zero {n : ℕ} (a : 𝔽₂ n) : (10 : ℕ) • a = 0 := by
  have h2 : (2 : ℕ) • a = 0 := by
    rw [two_nsmul]
    exact OMA.R_Green50_green_50_R1_H2_R1.cube_add_self n a
  calc (10 : ℕ) • a = (5 * 2) • a := rfl
    _ = 5 • ((2 : ℕ) • a) := mul_nsmul' a 5 2
    _ = 5 • (0 : 𝔽₂ n) := by rw [h2]
    _ = 0 := nsmul_zero 5

private lemma nsmul_translate_mem {n : ℕ} (a₀ : 𝔽₂ n) (A : Finset (𝔽₂ n)) :
    ∀ (k : ℕ) {x : 𝔽₂ n}, x ∈ k • A.image (· + a₀) → ∃ y ∈ k • A, x = y + k • a₀
  | 0, x, hx => by
    simp only [zero_nsmul, Finset.mem_zero] at hx ⊢
    exact ⟨0, rfl, by simp [hx]⟩
  | k + 1, x, hx => by
    rw [succ_nsmul] at hx ⊢
    obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨y, hy, rfl⟩ := nsmul_translate_mem a₀ A k hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨y + a, Finset.mem_add.mpr ⟨y, hy, a, ha, rfl⟩, ?_⟩
    rw [succ_nsmul]
    abel

private lemma ten_nsmul_translate_subset {n : ℕ} (a₀ : 𝔽₂ n) (A : Finset (𝔽₂ n)) :
    (10 : ℕ) • A.image (· + a₀) ⊆ (10 : ℕ) • A := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := nsmul_translate_mem a₀ A 10 hx
  rw [ten_nsmul_eq_zero, add_zero]
  exact hy

private lemma nsmul_image_linear {m n : ℕ} (ι : 𝔽₂ m →ₗ[ZMod 2] 𝔽₂ n) (B : Finset (𝔽₂ m)) :
    ∀ (k : ℕ) {x : 𝔽₂ m}, x ∈ k • B → ι x ∈ k • B.image ι
  | 0, x, hx => by
    simp only [zero_nsmul, Finset.mem_zero] at hx ⊢
    rw [hx, map_zero]
  | k + 1, x, hx => by
    rw [succ_nsmul] at hx ⊢
    obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hx
    rw [map_add]
    exact Finset.mem_add.mpr ⟨ι u, nsmul_image_linear ι B k hu, ι w, Finset.mem_image_of_mem ι hw, rfl⟩

end OMA.P_Green50_green_50_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green50_green_50_R1_H2_R1.H1 := by
  classical
  intro C hC hBase n A hAne
  obtain ⟨a₀, ha₀⟩ := hAne
  let A' : Finset (𝔽₂ n) := A.image (· + a₀)
  have h0A' : (0 : 𝔽₂ n) ∈ A' := by
    refine Finset.mem_image.mpr ⟨a₀, ha₀, ?_⟩
    exact OMA.R_Green50_green_50_R1_H2_R1.cube_add_self n a₀
  have hA'_card : A'.card = A.card :=
    Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)
  let U : Submodule (ZMod 2) (𝔽₂ n) := Submodule.span (ZMod 2) (A' : Set (𝔽₂ n))
  let m : ℕ := Module.finrank (ZMod 2) U
  have hm : m ≤ n := by
    calc m = Module.finrank (ZMod 2) U := rfl
      _ ≤ Module.finrank (ZMod 2) (𝔽₂ n) := Submodule.finrank_le U
      _ = n := Module.finrank_fin_fun (ZMod 2)
  let e : U ≃ₗ[ZMod 2] 𝔽₂ m :=
    LinearEquiv.ofFinrankEq U (𝔽₂ m) (by rw [Module.finrank_fin_fun])
  let ι : 𝔽₂ m →ₗ[ZMod 2] 𝔽₂ n := U.subtype.comp e.symm.toLinearMap
  have hι : Function.Injective ι := Subtype.val_injective.comp e.symm.injective
  let B : Finset (𝔽₂ m) := A'.attach.image (fun x => e ⟨x.1, Submodule.subset_span x.2⟩)
  have hB_img : B.image ι = A' := by
    ext y
    simp only [Finset.mem_image, B, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa [ι] using hx
    · intro hy
      exact ⟨e ⟨y, Submodule.subset_span hy⟩, ⟨y, hy, rfl⟩, by simp [ι]⟩
  have hB_card : B.card = A.card := by
    calc B.card = (B.image ι).card := (Finset.card_image_of_injective B hι).symm
      _ = A'.card := by rw [hB_img]
      _ = A.card := hA'_card
  have h0B : (0 : 𝔽₂ m) ∈ B := by
    simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨0, h0A', map_zero e⟩
  have hspanB : Submodule.span (ZMod 2) (B : Set (𝔽₂ m)) = ⊤ := by
    have hU_le : U ≤ (Submodule.span (ZMod 2) (B : Set (𝔽₂ m))).map ι := by
      refine Submodule.span_le.mpr ?_
      intro x hx
      have hx' : x ∈ B.image ι := by rwa [hB_img]
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
      exact ⟨b, Submodule.subset_span hb, rfl⟩
    rw [eq_top_iff]
    intro u _
    have huU : ι u ∈ U := (e.symm u).2
    obtain ⟨w, hw, hw_eq⟩ := hU_le huU
    rwa [← hι hw_eq]
  obtain ⟨W₀, v₀, hcoset, hbound⟩ := hBase m B h0B hspanB
  let W : Submodule (ZMod 2) (𝔽₂ n) := W₀.map ι
  let v : 𝔽₂ n := ι v₀
  have hW_finrank : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W₀ :=
    (Submodule.equivMapOfInjective ι hι W₀).symm.finrank_eq
  refine ⟨W, v, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hwW, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨w₀, hw₀, rfl⟩ := hwW
    have hmem : v₀ + w₀ ∈ (10 : ℕ) • B := by
      have : v₀ + w₀ ∈ v₀ +ᵥ (W₀ : Set (𝔽₂ m)) := Set.mem_vadd_set.mpr ⟨w₀, hw₀, rfl⟩
      exact hcoset this
    have hmem' : ι (v₀ + w₀) ∈ (10 : ℕ) • B.image ι :=
      OMA.P_Green50_green_50_R1_H2_R1_H1.nsmul_image_linear ι B 10 hmem
    rw [map_add, hB_img] at hmem'
    exact OMA.P_Green50_green_50_R1_H2_R1_H1.ten_nsmul_translate_subset a₀ A hmem'
  · rw [hB_card] at hbound
    rw [hW_finrank]
    have hmul : 2 ^ (n - m) * (2 ^ m * A.card ^ C) ≤
        2 ^ (n - m) * 2 ^ (Module.finrank (ZMod 2) W₀ + C * m) :=
      Nat.mul_le_mul_left (2 ^ (n - m)) hbound
    have hlhs : 2 ^ (n - m) * (2 ^ m * A.card ^ C) = 2 ^ n * A.card ^ C := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    have hexp : (n - m) + (Module.finrank (ZMod 2) W₀ + C * m) ≤
        Module.finrank (ZMod 2) W₀ + C * n := by
      have hCm : n - m ≤ C * (n - m) := Nat.le_mul_of_pos_left (n - m) hC
      have hCn : C * m + C * (n - m) = C * n := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hm]
      omega
    have hrhs : 2 ^ (n - m) * 2 ^ (Module.finrank (ZMod 2) W₀ + C * m) ≤
        2 ^ (Module.finrank (ZMod 2) W₀ + C * n) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hexp
    exact (hlhs ▸ hmul).trans hrhs
