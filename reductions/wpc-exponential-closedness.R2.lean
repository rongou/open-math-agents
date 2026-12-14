import OMAStatements.S_wpc_exponential_closedness

-- Credit: @bigdegenenergy
namespace OMA.R_wpc_exponential_closedness_R2

open OMA.S_wpc_exponential_closedness MvPolynomial

/-- Equations in a coordinate projection choosing one of each pair: use `yᵢ`
for `i ∈ s` and `xᵢ` otherwise. The radical condition says the base variety
meets the open set on which all selected multiplicative coordinates are nonzero. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (J : Ideal (MvPolynomial (Fin n) ℂ)),
    (∏ i ∈ s, X i) ∉ J.radical →
    ∃ z : Fin n → ℂ, ∀ q ∈ J,
      eval (fun i => if i ∈ s then Complex.exp (z i) else z i) q = 0

/-- Open remainder: for every choice of one coordinate per pair, extending
all equations in those coordinates back to the ambient ring misses part of `I`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Ideal (PolyRing n)), I.IsPrime →
    (∏ i : Fin n, X (Sum.inr i)) ∉ I →
    IsAdditivelyFree I → IsMultiplicativelyFree I → IsRotund I →
    (∀ s : Finset (Fin n),
      let f : Fin n → Fin n ⊕ Fin n := fun i => if i ∈ s then Sum.inr i else Sum.inl i
      (I.comap (rename f)).map (rename f) ≠ I) →
    ∃ z : Fin n → ℂ, ∀ p ∈ I,
      eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

/-- Lift a point of the principal open set by taking logarithms only on `s`.
No freeness, rotundity or primality of the base ideal is needed. -/
theorem projected_system : H1 := by
  classical
  intro n s J hopen
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J, mem_vanishingIdeal_iff] at hopen
  push_neg at hopen
  obtain ⟨a, ha, hprod⟩ := hopen
  have hn : ∀ i ∈ s, a i ≠ 0 := by
    simpa [map_prod, Finset.prod_ne_zero_iff] using hprod
  let z : Fin n → ℂ := fun i => if i ∈ s then Complex.log (a i) else a i
  have hlift : (fun i => if i ∈ s then Complex.exp (z i) else z i) = a := by
    funext i
    by_cases hi : i ∈ s
    · simp [z, hi, Complex.exp_log (hn i hi)]
    · simp [z, hi]
  refine ⟨z, ?_⟩
  intro q hq
  rw [hlift]
  exact (mem_zeroLocus_iff.mp ha) q hq

theorem main : H1 → H2 → type_of% @OMA.S_wpc_exponential_closedness.main := by
  classical
  intro hproj hrem n I hp hy ha hm hr
  by_cases hex : ∃ s : Finset (Fin n),
      let f : Fin n → Fin n ⊕ Fin n := fun i => if i ∈ s then Sum.inr i else Sum.inl i
      (I.comap (rename f)).map (rename f) = I
  · obtain ⟨s, hs⟩ := hex
    let f : Fin n → Fin n ⊕ Fin n := fun i => if i ∈ s then Sum.inr i else Sum.inl i
    let J := I.comap (rename f)
    change J.map (rename f) = I at hs
    have hJ : J.IsPrime := hp.comap _
    have hopen : (∏ i ∈ s, X i) ∉ J.radical := by
      rw [hJ.radical]
      intro hmem
      obtain ⟨i, hi, hXi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
      apply hy
      apply Ideal.IsPrime.prod_mem_iff.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      change rename f (X i) ∈ I at hXi
      simpa [f, hi] using hXi
    obtain ⟨z, hz⟩ := hproj n s J hopen
    let a := Sum.elim z (fun i => Complex.exp (z i))
    have he : a ∘ f = fun i => if i ∈ s then Complex.exp (z i) else z i := by
      funext i
      by_cases hi : i ∈ s <;> simp [a, f, hi]
    have hker : I ≤ RingHom.ker (eval a) := by
      rw [← hs, Ideal.map_le_iff_le_comap]
      intro q hq
      change eval a (rename f q) = 0
      rw [eval_rename, he]
      exact hz q hq
    exact ⟨z, fun _ hp' => hker hp'⟩
  · exact hrem n I hp hy ha hm hr (fun s hs => hex ⟨s, hs⟩)

end OMA.R_wpc_exponential_closedness_R2
