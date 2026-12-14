import OMAStatements.S_arxiv_2103_05618
import Mathlib

-- Credit: @Blueteeth0711

namespace OMA2103
open MvPolynomial OMA.S_arxiv_2103_05618

theorem sol : ∀ (K : Type) [Field K], ∀ (n r d : ℕ) (V : Set (Fin n → K)),
    V.Finite → ∀ (f : MvPolynomial (Fin (r + 1) × Fin n) K),
    f.totalDegree ≤ d → ∀ i : Fin (r + 1),
      Module.finrank K (Submodule.span K
        (Set.range (flatteningColumn (V := V) f i))) ≤ (n + d).choose d := by
  intro K _ n r d V hV f hf i
  classical
  have : Finite V := hV.to_subtype
  let α : ((Fin (r + 1) × Fin n) →₀ ℕ) → (Fin n → ℕ) := fun s j => s (i, j)
  let mono : (Fin n → ℕ) → (V → K) := fun a x => ∏ j, (x.val j) ^ (a j)
  let A : Finset (Fin n → ℕ) := f.support.image α
  have hspan : Submodule.span K (Set.range (flatteningColumn (V := V) f i)) ≤
      Submodule.span K ((A.image mono : Finset (V → K)) : Set (V → K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    have hcol : flatteningColumn (V := V) f i y = ∑ s ∈ f.support,
        (coeff s f * ∏ b : Fin r, ∏ j, ((y b).val j) ^ (s (i.succAbove b, j))) • mono (α s) := by
      funext x
      simp only [flatteningColumn, MvPolynomial.eval_eq', Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mono, α]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.prod_prod_type, Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    rw [hcol]
    refine Submodule.sum_mem _ (fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨α s, Finset.mem_image_of_mem α hs, rfl⟩
  have h1 := Submodule.finrank_mono hspan
  have h2 : Module.finrank K (Submodule.span K ((A.image mono : Finset (V → K)) : Set (V → K)))
      ≤ (A.image mono).card := finrank_span_finset_le_card (R := K) (A.image mono)
  have h3 : (A.image mono).card ≤ A.card := Finset.card_image_le
  have hdeg : ∀ a ∈ A, ∑ j, a j ≤ d := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
    have hle := le_totalDegree hs
    have e1 : (s.sum fun _ e => e) = ∑ p, s p := Finsupp.sum_fintype _ _ (fun _ => rfl)
    have e2 : ∑ p, s p = ∑ a : Fin (r + 1), ∑ j, s (a, j) := Fintype.sum_prod_type _
    have e3 : ∑ j, s (i, j) ≤ ∑ a : Fin (r + 1), ∑ j, s (a, j) :=
      Finset.single_le_sum (f := fun a => ∑ j, s (a, j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [α]
    omega
  let g : (Fin n → ℕ) → (Fin (n + 1) →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm (Fin.cons (d - ∑ j, a j) a)
  have h4 : A.card ≤ ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d).card := by
    apply Finset.card_le_card_of_injOn g
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_finsuppAntidiag, g]
      refine ⟨?_, Finset.subset_univ _⟩
      have := hdeg a ha
      simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      omega
    · intro a _ b _ hab
      have := congrArg (fun F : Fin (n + 1) →₀ ℕ => Fin.tail (⇑F)) hab
      simpa [g] using this
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show n + 1 + d - 1 = n + d by omega] at h4
  omega

end OMA2103

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main := OMA2103.sol
