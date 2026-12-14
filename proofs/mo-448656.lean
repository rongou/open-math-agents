import OMAStatements.S_mo_448656
import Mathlib
open OMA.S_mo_448656 MvPolynomial TensorProduct
universe u
variable {K ι : Type u} [Field K]
private lemma slice_t (a : ι →₀ ℕ) (x y : P ι K) : slice (K := K) a (x ⊗ₜ[K] y) = coeff a x • y := by simp [slice]
private lemma slice_mem (S : Submodule K (P ι K)) (a : ι →₀ ℕ) (z : S ⊗[K] S) : slice (K := K) a (TensorProduct.map S.subtype S.subtype z) ∈ S := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simpa [slice_t] using S.smul_mem (coeff a (x : P ι K)) y.property
  | add x y hx hy => simpa using S.add_mem hx hy
private lemma expandT (z : P ι K ⊗[K] P ι K) : ∃ s : Finset (ι →₀ ℕ), ∀ t ⊇ s,
    ∑ a ∈ t, (monomial a (1 : K)) ⊗ₜ[K] (slice (K := K) a z) = z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp⟩
  | tmul x y =>
    refine ⟨x.support, fun t ht => ?_⟩
    simp only [slice_t, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    congr 1
    ext b
    by_cases hb : b ∈ t
    · simp [coeff_sum, coeff_smul, coeff_monomial, hb]
    · have h0 : coeff b x = 0 := by simpa using (show b ∉ x.support from fun h => hb (ht h))
      simp [coeff_sum, coeff_smul, coeff_monomial, hb, h0]
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨r,hr⟩ := hy
    refine ⟨s ∪ r, fun t ht => ?_⟩
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [hs t (Finset.Subset.trans Finset.subset_union_left ht), hr t (Finset.Subset.trans Finset.subset_union_right ht)]
private lemma symmDelta (f : P ι K) : (TensorProduct.comm K _ _) ((delta (K := K) (ι := ι)) f) = (delta (K := K) (ι := ι)) f := by
  let d := delta (K := K) (ι := ι)
  let c := Algebra.TensorProduct.comm K (P ι K) (P ι K)
  have H : c.toAlgHom.comp d = d := by
    ext i : 1
    simp [c,d,delta,add_comm]
  exact DFunLike.congr_fun H f
private lemma stable (S : Submodule K (P ι K)) :
    (∀ f ∈ S, (delta (K := K) (ι := ι)) f ∈ LinearMap.range (TensorProduct.map S.subtype S.subtype)) ↔
    (∀ f ∈ S, ∀ a, slice (K := K) (ι := ι) a ((delta (K := K) (ι := ι)) f) ∈ S) := by
  constructor
  · intro h f hf a
    obtain ⟨z,hz⟩ := h f hf
    rw [← hz]
    exact slice_mem S a z
  · intro h f hf
    classical
    obtain ⟨Q,hQ⟩ := S.exists_isCompl
    let p := S.projectionOnto Q hQ
    let q := S.subtype.comp p
    let z := delta (K := K) (ι := ι) f
    have hs (a : ι →₀ ℕ) : q (slice (K := K) a z) = slice (K := K) a z := by
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hQ (⟨_, h f hf a⟩ : S))
    obtain ⟨s,H⟩ := expandT z
    have E := H s (by rfl)
    have R : TensorProduct.map (LinearMap.id (R := K) (M := P ι K)) q z = z := by
      conv_lhs => rw [← E]
      simpa [hs] using E
    have Es : ∑ a ∈ s, (slice (K := K) a z) ⊗ₜ[K] (monomial a (1 : K)) = z := by
      have Hs := congrArg (TensorProduct.comm K (P ι K) (P ι K)) E
      simpa [z,symmDelta] using Hs
    have L : TensorProduct.map q (LinearMap.id (R := K) (M := P ι K)) z = z := by
      conv_lhs => rw [← Es]
      simpa [hs] using Es
    refine ⟨TensorProduct.map p p z, ?_⟩
    change ((TensorProduct.map S.subtype S.subtype).comp (TensorProduct.map p p)) z = z
    rw [← TensorProduct.map_comp]
    change TensorProduct.map q q z = z
    calc
      _ = TensorProduct.map q LinearMap.id (TensorProduct.map LinearMap.id q z) := by
        change _ = ((TensorProduct.map q (LinearMap.id (R := K) (M := P ι K))).comp (TensorProduct.map LinearMap.id q)) z
        rw [← TensorProduct.map_comp]; simp
      _ = z := by rw [R,L]

theorem OMA.solution : type_of% @OMA.S_mo_448656.main := by
  intro K ι inst S
  rw [stable]
  constructor
  · intro h
    refine ⟨S, le_antisymm ?_ ?_⟩
    · intro f hf
      have hb : block f ≤ ⨆ g, ⨆ _ : g ∈ S, block g := le_iSup_of_le f (le_iSup_of_le hf (le_refl _))
      apply hb
      exact Submodule.subset_span ⟨[], rfl⟩
    · refine iSup_le fun f => iSup_le fun hf => Submodule.span_le.mpr ?_
      rintro _ ⟨l,rfl⟩
      induction l with
      | nil => exact hf
      | cons a l ih => exact h _ ih a
  · rintro ⟨F,rfl⟩ x hx a
    let D := (slice (K := K) (ι := ι) a).comp (delta (K := K) (ι := ι)).toLinearMap
    let S := ⨆ f ∈ F, block f
    suffices hh : S ≤ S.comap D from hh hx
    refine iSup_le fun f => iSup_le fun hf => Submodule.span_le.mpr ?_
    rintro _ ⟨l,rfl⟩
    change descend f (a :: l) ∈ S
    have hb : block f ≤ S := by
      show block f ≤ ⨆ g, ⨆ _ : g ∈ F, block g
      exact le_iSup_of_le f (le_iSup_of_le hf (le_refl _))
    apply hb
    exact Submodule.subset_span ⟨_, rfl⟩
