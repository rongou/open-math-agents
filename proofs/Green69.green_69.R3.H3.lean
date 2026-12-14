import OMAReductions.R_Green69_green_69_R3
import Mathlib

/-!
A horizontal shear (x, y) ↦ (x + s y, y) is a linear bijection of the plane. Choosing s
outside the finitely many values (q.1 - p.1) / (p.2 - q.2) makes the x-coordinates of B
distinct. The shear maps lines to lines, so it preserves collinear subsets, triple pairs
and pair degrees, and a cubic through a subset of the image pulls back to a cubic through
the preimage by the substitution x ↦ x + s y, which does not raise the total degree and is
invertible.
-/

namespace OMA.P_Green69_green_69_R3_H3
open MvPolynomial
open scoped Classical

noncomputable def shL (s : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

lemma shL_apply (s : ℝ) (p : ℝ × ℝ) : shL s p = (p.1 + s * p.2, p.2) := by
  simp [shL]

lemma shL_inv (s : ℝ) (p : ℝ × ℝ) : shL (-s) (shL s p) = p := by
  rw [shL_apply, shL_apply]
  ext <;> simp

lemma shL_inj (s : ℝ) : Function.Injective (shL s) := fun a b h => by
  have := congrArg (shL (-s)) h
  rwa [shL_inv, shL_inv] at this

lemma mem_line_map (s : ℝ) {p q z : ℝ × ℝ} (h : z ∈ line[ℝ, p, q]) :
    shL s z ∈ line[ℝ, shL s p, shL s q] := by
  have hm : (shL s).toAffineMap z ∈ (line[ℝ, p, q]).map (shL s).toAffineMap :=
    AffineSubspace.mem_map.mpr ⟨z, h, rfl⟩
  rw [AffineSubspace.map_span, Set.image_pair] at hm
  simpa using hm

lemma collinear_map (s : ℝ) {S : Set (ℝ × ℝ)} (h : Collinear ℝ S) :
    Collinear ℝ (shL s '' S) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p₀, v, hv⟩ := h
  refine ⟨shL s p₀, shL s v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by simp only [vadd_eq_add, map_add, map_smul]⟩

lemma deg_bind (σ : Fin 2 → MvPolynomial (Fin 2) ℝ) (hσ : ∀ i, (σ i).totalDegree ≤ 1)
    (F : MvPolynomial (Fin 2) ℝ) : (bind₁ σ F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  calc m i * (σ i).totalDegree ≤ m i * 1 := Nat.mul_le_mul_left _ (hσ i)
    _ = m i := mul_one _

theorem shear : OMA.R_Green69_green_69_R3.H3 := by
  intro B
  let bad := (B ×ˢ B).image fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2)
  obtain ⟨s, hs⟩ := bad.exists_notMem
  refine ⟨s, ?_⟩
  intro f
  have hf : f = ⇑(shL s) := funext fun p => (shL_apply s p).symm
  rw [hf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq h
    simp only [shL_apply] at h
    by_cases h2 : p.2 = q.2
    · rw [h2] at h
      exact Prod.ext (by linarith) h2
    · exfalso
      apply hs
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      have : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr h2
      simp only
      field_simp
      linarith
  · intro k hk S hS hcol
    have hS'B : S.image (shL (-s)) ⊆ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hS hy)
      rwa [shL_inv]
    have hcol' : Collinear ℝ ((S.image (shL (-s)) : Finset _) : Set (ℝ × ℝ)) := by
      rw [Finset.coe_image]
      exact collinear_map (-s) hcol
    have := hk _ hS'B hcol'
    rwa [Finset.card_image_of_injective _ (shL_inj (-s))] at this
  · unfold Green69.numPairsWithThird
    apply Finset.card_le_card_of_injOn (fun pq => (shL s pq.1, shL s pq.2))
    · intro pq hpq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hpq ⊢
      obtain ⟨⟨h1, h2⟩, hne, z, hz, hz1, hz2, hzl⟩ := hpq
      exact ⟨⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩,
        (shL_inj s).ne hne, shL s z, Finset.mem_image_of_mem _ hz,
        (shL_inj s).ne hz1, (shL_inj s).ne hz2, mem_line_map s hzl⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (shL_inj s h.1) (shL_inj s h.2)
  · intro p hp
    apply Finset.card_le_card_of_injOn (shL s)
    · intro q hq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq ⊢
      obtain ⟨hqB, hpq, z, hz, hzp, hzq, hzl⟩ := hq
      exact ⟨Finset.mem_image_of_mem _ hqB, (shL_inj s).ne hpq, shL s z,
        Finset.mem_image_of_mem _ hz, (shL_inj s).ne hzp, (shL_inj s).ne hzq, mem_line_map s hzl⟩
    · intro a _ b _ h
      exact shL_inj s h
  · rintro T hT ⟨F, hF0, hFdeg, hFz⟩
    let σ : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 + C s * X 1, X 1]
    let τ : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 - C s * X 1, X 1]
    have hσ : ∀ i, (σ i).totalDegree ≤ 1 := by
      intro i
      fin_cases i
      · show (X 0 + C s * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
        refine (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) ?_)
        refine (totalDegree_mul _ _).trans ?_
        simp [totalDegree_X]
      · show (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
        simp [totalDegree_X]
    refine ⟨T.image (shL (-s)), ?_, ?_, bind₁ σ F, ?_, (deg_bind σ hσ F).trans hFdeg, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hT hy)
      rwa [shL_inv]
    · rw [Finset.card_image_of_injective _ (shL_inj (-s))]
    · intro hG
      apply hF0
      have h := congrArg (bind₁ τ) hG
      rw [bind₁_bind₁, map_zero] at h
      have hστ : (fun i => bind₁ τ (σ i)) = X := by
        funext i
        fin_cases i
        · show bind₁ τ (X 0 + C s * X 1) = X 0
          simp [τ]
        · show bind₁ τ (X 1) = X 1
          simp [τ]
      rw [hστ, bind₁_X_left] at h
      exact h
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      change eval₂Hom (RingHom.id ℝ) ![(shL (-s) t).1, (shL (-s) t).2] (bind₁ σ F) = 0
      rw [eval₂Hom_bind₁]
      change eval (fun i => eval ![(shL (-s) t).1, (shL (-s) t).2] (σ i)) F = 0
      have hval : (fun i => eval ![(shL (-s) t).1, (shL (-s) t).2] (σ i)) = ![t.1, t.2] := by
        funext i
        fin_cases i
        · show eval ![(shL (-s) t).1, (shL (-s) t).2] (X 0 + C s * X 1) = t.1
          simp [shL_apply]
        · show eval ![(shL (-s) t).1, (shL (-s) t).2] (X 1) = t.2
          simp [shL_apply]
      rw [hval]
      exact hFz t ht
end OMA.P_Green69_green_69_R3_H3

theorem OMA.solution : OMA.R_Green69_green_69_R3.H3 :=
  OMA.P_Green69_green_69_R3_H3.shear
