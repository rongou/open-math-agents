import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2
import Mathlib

/-! Reduction of the group-based near-transversal packing problem to odd and
even order existence of a single near-transversal via isotopy-group
translations. -/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ) (T : LatinSquare n), Odd n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      ∀ i j, h (T.mat i j) = f i * g j) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

def H2 : Prop :=
  ∀ (n : ℕ) (T : LatinSquare n), Even n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      ∀ i j, h (T.mat i j) = f i * g j) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R2.H1 := by
  classical
  intro hH1 hH2 n T hn hgrp
  have hsingle :
      ∃ S : Finset (Fin n × Fin n),
        S.card = n - 1 ∧
        Function.Injective (fun x : S => x.val.1) ∧
        Function.Injective (fun x : S => x.val.2) ∧
        Function.Injective (fun x : S => T.mat x.val.1 x.val.2) := by
    rcases Nat.even_or_odd n with he | ho
    · exact hH2 n T he hn hgrp
    · exact hH1 n T ho hn hgrp
  rcases hsingle with ⟨S, hScard, hS1, hS2, hS3⟩
  rcases hgrp with ⟨G, instG, f, g, h, hmat⟩
  let _instG' : Group G := instG
  let _instFG : Fintype G := Fintype.ofEquiv (Fin n) f
  let φ₁ : G → Fin n ≃ Fin n := fun a => (f.trans (Equiv.mulLeft a)).trans f.symm
  let φ₂ : G → Fin n ≃ Fin n := fun b => (g.trans (Equiv.mulRight b)).trans g.symm
  let φ : G → G → (Fin n × Fin n) ≃ (Fin n × Fin n) :=
    fun a b => Equiv.prodCongr (φ₁ a) (φ₂ b)
  let e : Fin (n * n) ≃ G × G := finProdFinEquiv.symm.trans (Equiv.prodCongr f f)
  let s : Fin (n * n) → Finset (Fin n × Fin n) :=
    fun k => S.map (φ (e k).1 (e k).2).toEmbedding
  refine ⟨s, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [s, hScard]
    · intro x₁ x₂ hx
      rcases Finset.mem_map.mp x₁.property with ⟨y₁, hy₁, hy₁eq⟩
      rcases Finset.mem_map.mp x₂.property with ⟨y₂, hy₂, hy₂eq⟩
      have hx' : (φ (e k).1 (e k).2 y₁).1 = (φ (e k).1 (e k).2 y₂).1 := by
        simpa [← hy₁eq, ← hy₂eq] using hx
      have h1 : y₁.1 = y₂.1 := (φ₁ (e k).1).injective hx'
      have h2 : (⟨y₁, hy₁⟩ : S) = ⟨y₂, hy₂⟩ := hS1 h1
      have h3 : y₁ = y₂ := congrArg Subtype.val h2
      exact Subtype.ext (hy₁eq.symm.trans ((congrArg (φ (e k).1 (e k).2) h3).trans hy₂eq))
    · intro x₁ x₂ hx
      rcases Finset.mem_map.mp x₁.property with ⟨y₁, hy₁, hy₁eq⟩
      rcases Finset.mem_map.mp x₂.property with ⟨y₂, hy₂, hy₂eq⟩
      have hx' : (φ (e k).1 (e k).2 y₁).2 = (φ (e k).1 (e k).2 y₂).2 := by
        simpa [← hy₁eq, ← hy₂eq] using hx
      have h1 : y₁.2 = y₂.2 := (φ₂ (e k).2).injective hx'
      have h2 : (⟨y₁, hy₁⟩ : S) = ⟨y₂, hy₂⟩ := hS2 h1
      have h3 : y₁ = y₂ := congrArg Subtype.val h2
      exact Subtype.ext (hy₁eq.symm.trans ((congrArg (φ (e k).1 (e k).2) h3).trans hy₂eq))
    · intro x₁ x₂ hx
      rcases Finset.mem_map.mp x₁.property with ⟨y₁, hy₁, hy₁eq⟩
      rcases Finset.mem_map.mp x₂.property with ⟨y₂, hy₂, hy₂eq⟩
      have hx' : T.mat (φ₁ (e k).1 y₁.1) (φ₂ (e k).2 y₁.2) =
          T.mat (φ₁ (e k).1 y₂.1) (φ₂ (e k).2 y₂.2) := by
        simpa [← hy₁eq, ← hy₂eq, φ] using hx
      have hm : h (T.mat (φ₁ (e k).1 y₁.1) (φ₂ (e k).2 y₁.2)) =
          h (T.mat (φ₁ (e k).1 y₂.1) (φ₂ (e k).2 y₂.2)) := congrArg h hx'
      simp only [hmat, φ₁, φ₂, Equiv.trans_apply, Equiv.coe_mulLeft,
        Equiv.coe_mulRight, Equiv.apply_symm_apply] at hm
      have hm' : (e k).1 * (f y₁.1 * g y₁.2) * (e k).2 =
          (e k).1 * (f y₂.1 * g y₂.2) * (e k).2 := by
        simpa [mul_assoc] using hm
      have hm'' : f y₁.1 * g y₁.2 = f y₂.1 * g y₂.2 :=
        mul_left_cancel (mul_right_cancel hm')
      have hT : T.mat y₁.1 y₁.2 = T.mat y₂.1 y₂.2 := by
        apply h.injective
        simpa [hmat] using hm''
      have h2 : (⟨y₁, hy₁⟩ : S) = ⟨y₂, hy₂⟩ := hS3 hT
      have h3 : y₁ = y₂ := congrArg Subtype.val h2
      exact Subtype.ext (hy₁eq.symm.trans ((congrArg (φ (e k).1 (e k).2) h3).trans hy₂eq))
  · intro x
    have hre : (∑ k : Fin (n * n), if x ∈ s k then 1 else 0) =
        ∑ p : G × G, if x ∈ S.map (φ p.1 p.2).toEmbedding then 1 else 0 :=
      Fintype.sum_equiv e _ (fun p => if x ∈ S.map (φ p.1 p.2).toEmbedding then 1 else 0)
        (fun k => rfl)
    rw [hre]
    have hmem (p : G × G) :
        (if x ∈ S.map (φ p.1 p.2).toEmbedding then 1 else 0) =
        ∑ y ∈ S, if φ p.1 p.2 y = x then 1 else 0 := by
      by_cases hx : x ∈ S.map (φ p.1 p.2).toEmbedding
      · rw [if_pos hx]
        rcases Finset.mem_map.mp hx with ⟨y₀, hy₀, hy₀eq⟩
        symm
        rw [Finset.sum_eq_single y₀]
        · exact if_pos hy₀eq
        · intro y _ hyne
          rw [if_neg]
          intro heq
          exact hyne ((φ p.1 p.2).injective (heq.trans hy₀eq.symm))
        · intro hnot
          exact (hnot hy₀).elim
      · rw [if_neg hx]
        symm
        apply Finset.sum_eq_zero
        intro y hy
        rw [if_neg]
        intro heq
        exact hx (Finset.mem_map.mpr ⟨y, hy, heq⟩)
    simp_rw [hmem]
    rw [Finset.sum_comm]
    have hinner (y : Fin n × Fin n) :
        (∑ p : G × G, if φ p.1 p.2 y = x then 1 else 0) = 1 := by
      let p₀ : G × G := (f x.1 * (f y.1)⁻¹, (g y.2)⁻¹ * g x.2)
      rw [Fintype.sum_eq_single p₀]
      · simp only [p₀]
        rw [if_pos]
        ext
        · simp [φ, φ₁]
        · simp [φ, φ₂]
      · intro p hpne
        rw [if_neg]
        intro heq
        apply hpne
        have h1 : φ₁ p.1 y.1 = x.1 := congrArg Prod.fst heq
        have h2 : φ₂ p.2 y.2 = x.2 := congrArg Prod.snd heq
        have h1' : p.1 * f y.1 = f x.1 := by
          have := congrArg f h1
          simpa [φ₁] using this
        have h2' : g y.2 * p.2 = g x.2 := by
          have := congrArg g h2
          simpa [φ₂] using this
        ext
        · exact eq_mul_inv_of_mul_eq h1'
        · exact eq_inv_mul_of_mul_eq h2'
    simp_rw [hinner]
    simp [hScard]

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1
