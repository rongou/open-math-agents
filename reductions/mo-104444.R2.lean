import OMAStatements.S_mo_104444

/-! Peter Montgomery's problem, formalized by mradon1337. The first case
uses jh005479-sudo's cubic construction (PR 150602), with the refined
cube-class bound, and an independent Eisenstein norm construction.
See desk note 779964. -/
namespace OMA.R_mo_104444_R2
open OMA.S_mo_104444

def H1 : Prop := ∀ k : ℕ, ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 1<N → ¬ N.Prime →
  ((N.primeFactors.filter (fun p => p=3 ∨ 3 ∣ p-1)).card ≤ k ∨ (∃ u v : ℕ, N=u*v ∧ 0<u ∧ 0<v ∧ u.Coprime v ∧ u^2≤4*v ∧ v≤4*u^2 ∧
    ∀ p ∈ v.primeFactors, p ≡ 1 [MOD 3])) → (∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i:ℕ)) ∧
    (∀ i : Fin 5, (|a i|:ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0)

def H2 : Prop := ∃ k : ℕ, ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 1<N → ¬ N.Prime →
  k < (N.primeFactors.filter (fun p => p=3 ∨ 3 ∣ p-1)).card → ¬ (∃ u v : ℕ, N=u*v ∧ 0<u ∧ 0<v ∧ u.Coprime v ∧ u^2≤4*v ∧ v≤4*u^2 ∧
    ∀ p ∈ v.primeFactors, p ≡ 1 [MOD 3]) → (∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i:ℕ)) ∧
    (∀ i : Fin 5, (|a i|:ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0)

theorem enlarge {C D : ℝ} {N : ℕ} (le : C ≤ D) (h : (∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i:ℕ)) ∧
    (∀ i : Fin 5, (|a i|:ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0)) : (∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i:ℕ)) ∧
    (∀ i : Fin 5, (|a i|:ℝ) ≤ D*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0) := by
  obtain ⟨a,gp,hb,hn⟩ := h
  exact ⟨a,gp,fun i => (hb i).trans (mul_le_mul_of_nonneg_right le (by positivity)),hn⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_104444.main := by
  intro easy remaining
  obtain ⟨k,D,hD,hard⟩ := remaining
  obtain ⟨C,hC,known⟩ := easy k
  refine ⟨max C D,hC.trans_le (le_max_left ..),fun N hN hP => ?_⟩
  by_cases h : (N.primeFactors.filter (fun p => p=3 ∨ 3 ∣ p-1)).card≤k ∨ (∃ u v : ℕ, N=u*v ∧ 0<u ∧ 0<v ∧ u.Coprime v ∧ u^2≤4*v ∧ v≤4*u^2 ∧
    ∀ p ∈ v.primeFactors, p ≡ 1 [MOD 3])
  · exact enlarge (le_max_left ..) (known N hN hP h)
  · exact enlarge (le_max_right ..) (hard N hN hP (lt_of_not_ge fun q => h (Or.inl q)) (fun q => h (Or.inr q)))

end OMA.R_mo_104444_R2
