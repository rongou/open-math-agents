import OMAStatements.S_oeis_a030127

/-! Paul D. Hanna posed the conjecture and Robertboy18 contributed the statement.
Ordinarybob identified the two simultaneous denominator tests in #134303.
This reduction isolates two independently proved infinite families and leaves
only the simultaneous integrality obstruction for the complementary orders. -/
namespace HannaSomos.Common


theorem positive {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (init : ∀ i, i < n → S i = 1)
    (rec : ∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (m : ℕ) : 0 < S m :=  by
  induction m using Nat.strong_induction_on with
  | h m ih  =>
    by_cases hm : m < n
    · rw [init m hm]; norm_num
    · rw [rec m (by omega)]
      apply div_pos _ (ih _ (by omega))
      apply Finset.sum_pos
      · intro j hj
        obtain ⟨hj₁,hj₂⟩ :=  Finset.mem_Icc.mp hj
        exact mul_pos (ih _ (by omega)) (ih _ (by omega))
      · exact ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

theorem integral_before {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (init : ∀ i, i < n → S i = 1)
    (rec : ∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (m : ℕ) (hm : m < 2*n) : ∃ z : ℤ, S m = z :=  by
  let A :=  (Int.castRingHom ℚ).range
  have mem (i : ℕ) (hi : i < 2*n) : S i∈A :=  by
    induction i using Nat.strong_induction_on with
    | h i ih  =>
      by_cases hlt : i < n
      · rw [init i hlt]; exact A.one_mem
      · rw [rec i (by omega), init (i-n) (by omega),div_one]
        apply A.sum_mem
        intro j hj
        obtain ⟨lo,up⟩ :=  Finset.mem_Icc.mp hj
        exact A.mul_mem (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
  obtain ⟨z,hz⟩ :=  mem m hm
  exact ⟨z,hz.symm⟩
end HannaSomos.Common

namespace OMA.R_oeis_a030127_R2
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → 12 ∣ n → ∀ S : ℕ → ℚ,
  (∀ i, i<n → S i=1) → (∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) → ¬(∃ z : ℤ, S (2*n)=z)
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n%6=5 → ∀ S : ℕ → ℚ,
  (∀ i, i<n → S i=1) → (∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) → ¬((∃ z : ℤ, S (2*n)=z) ∧ (∃ z : ℤ, S (2*n+1)=z))
def H3 : Prop := ∀ n : ℕ, 8 ≤ n → ¬12 ∣ n → n%6≠5 → ∀ S : ℕ → ℚ,
  (∀ i, i<n → S i=1) → (∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) → ¬((∃ z : ℤ, S (2*n)=z) ∧ (∃ z : ℤ, S (2*n+1)=z))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a030127.main := by
  intro a b c n hn S init rec
  have before := HannaSomos.Common.integral_before hn init rec
  by_cases at0 : (∃ z : ℤ, S (2*n)=z)
  · have non : ¬(∃ z : ℤ, S (2*n+1)=z) := by
      intro at1
      by_cases h : 12 ∣ n
      · exact a n hn h S init rec at0
      by_cases h' : n%6=5
      · exact b n hn h' S init rec ⟨at0,at1⟩
      exact c n hn h h' S init rec ⟨at0,at1⟩
    refine ⟨2*n+1,non,?_,?_,fun _ => rfl⟩
    · intro i hi
      by_cases e : i=2*n
      · exact e ▸ at0
      · exact before i (by omega)
    · rintro ⟨v,hv⟩; omega
  · refine ⟨2*n,at0,before,fun _ => rfl,?_⟩
    rintro ⟨v,hv⟩; omega

end OMA.R_oeis_a030127_R2
