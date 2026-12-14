import OMAStatements.S_mo_475478

-- Credit: @bigdegenenergy
open MvPolynomial

namespace OMA.R_mo_475478_R1

/-- The one-alphabet identity for the hook with one part 2 and all other
positive parts 1. The diagonal terms of `e₁ e_{d-1}` contribute `d e_d`. -/
def H1 : Prop := by
  classical
  exact ∀ (d : ℕ) (parts : Fin d → ℕ), 2 ≤ d →
    (∃ i j : Fin d, i ≠ j ∧ ∀ k, parts k = if k = i then 2 else if k = j then 0 else 1) →
    esymm (Fin d) ℤ 1 * esymm (Fin d) ℤ (d - 1) =
      (∑ a ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ),
        monomial (Finsupp.equivFunOnFinite.symm a) 1) + C (d : ℤ) * esymm (Fin d) ℤ d

/-- The complementary open remainder, with the same total degree and
number of variables, but excluding exactly the hook orbit above. -/
def H2 : Prop := by
  classical
  exact ∀ (d : ℕ) (parts : Fin d → ℕ), (∑ i, parts i) = d →
    (¬ ∃ i j : Fin d, i ≠ j ∧ ∀ k, parts k = if k = i then 2 else if k = j then 0 else 1) →
    ∃ P : MvPolynomial (Fin d) ℤ,
      aeval (fun i : Fin d => esymm (Fin d) ℤ (i.val + 1)) P =
        (∑ a ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ),
          monomial (Finsupp.equivFunOnFinite.symm a) 1) ∧
      ∀ a : (Bool × Fin d) →₀ ℕ, 0 ≤ coeff a (aeval (fun i : Fin d =>
        rename (fun j => (false, j)) (esymm (Fin d) ℤ (i.val + 1)) *
        rename (fun j => (true, j)) (esymm (Fin d) ℤ (i.val + 1))) P)

/-- The hook identity follows by indexing `e_{d-1}` by its missing variable,
then separating the diagonal from the ordered pairs of distinct indices. -/
theorem hook_identity : H1 := by
  classical
  intro d parts hd hs
  obtain ⟨i, j, hij, hparts⟩ := hs
  let S : Finset (Fin d) := Finset.univ
  have hS : S.card = d := by simp [S]
  let u (b : Fin d) : Fin d →₀ ℕ := ∑ k ∈ S.erase b, Finsupp.single k 1
  let v : Fin d →₀ ℕ := ∑ k ∈ S, Finsupp.single k 1
  let T (p : Fin d × Fin d) : MvPolynomial (Fin d) ℤ :=
    monomial (Finsupp.single p.1 1 + u p.2) 1
  have htop : esymm (Fin d) ℤ d = monomial v 1 := by
    rw [esymm_eq_sum_monomial]
    change (∑ s ∈ S.powersetCard d, monomial (∑ k ∈ s, Finsupp.single k 1) 1) = _
    have hs : S.powersetCard d = {S} := by simpa only [hS] using Finset.powersetCard_self S
    rw [hs, Finset.sum_singleton]
  have hnext : esymm (Fin d) ℤ (d - 1) = ∑ b ∈ S, monomial (u b) 1 := by
    rw [esymm_eq_sum_monomial]
    symm
    refine Finset.sum_bij (fun b _ => S.erase b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset _ _, (Finset.card_erase_of_mem hb).trans (congrArg (· - 1) hS)⟩
    · intro a ha b _ hab
      exact (Finset.erase_inj S ha).mp hab
    · intro s hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      have hc : (S \ s).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hS, hcard]
        omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
      have hbs : b ∈ S \ s := by rw [hb]; simp
      refine ⟨b, (Finset.mem_sdiff.mp hbs).1, ?_⟩
      rw [← Finset.sdiff_singleton_eq_erase, ← hb, Finset.sdiff_sdiff_eq_self hsub]
  have hprod : esymm (Fin d) ℤ 1 * esymm (Fin d) ℤ (d - 1) = ∑ p ∈ S ×ˢ S, T p := by
    rw [esymm_one, hnext, Finset.sum_product]
    change (∑ a ∈ S, X a) * (∑ b ∈ S, monomial (u b) 1) = _
    simp only [Finset.sum_mul, Finset.mul_sum, T, X, monomial_mul, mul_one]
    exact Finset.sum_comm
  have hdiag (b : Fin d) : T (b, b) = monomial v 1 := by
    have hh : Finsupp.single b 1 + u b = v := by
      exact Finset.add_sum_erase S (fun k => Finsupp.single k 1) (Finset.mem_univ b)
    change monomial (Finsupp.single b 1 + u b) 1 = _
    rw [hh]
  have hdiagSum : (∑ p ∈ S.diag, T p) = C (d : ℤ) * esymm (Fin d) ℤ d := by
    rw [Finset.sum_diag, htop]
    simp only [hdiag, Finset.sum_const, hS, map_natCast, nsmul_eq_mul]
  let F (p : Fin d × Fin d) (k : Fin d) : ℕ :=
    if k = p.1 then 2 else if k = p.2 then 0 else 1
  have hF (p : Fin d × Fin d) (hp : p ∈ S.offDiag) :
      T p = monomial (Finsupp.equivFunOnFinite.symm (F p)) 1 := by
    have hn := (Finset.mem_offDiag.mp hp).2.2
    have hexp : Finsupp.single p.1 1 + u p.2 = Finsupp.equivFunOnFinite.symm (F p) := by
      ext k
      have hu : u p.2 k = if k = p.2 then 0 else 1 := by
        by_cases hk : k = p.2 <;>
          simp [u, S, Finsupp.finsetSum_apply, Finsupp.single_apply, hk]
      rw [Finsupp.add_apply, hu]
      by_cases ha : k = p.1
      · simp [F, ha, hn]
      · simp [F, ha]
    exact congrArg (fun a => monomial a 1) hexp
  have hinj : Set.InjOn F (↑S.offDiag : Set (Fin d × Fin d)) := by
    intro a ha b hb hab
    have had : a.1 ≠ a.2 := (Finset.mem_offDiag.mp ha).2.2
    have hfirst : a.1 = b.1 := by
      by_contra hne
      have hh := congrFun hab a.1
      simp only [F, if_pos rfl, if_neg hne] at hh
      split at hh <;> omega
    have hsecond : a.2 = b.2 := by
      by_contra hne
      have hh := congrFun hab a.2
      have hne' : a.2 ≠ b.1 := hfirst ▸ had.symm
      simp [F, had.symm, hne', hne] at hh
    exact Prod.ext hfirst hsecond
  have himage : S.offDiag.image F =
      Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      have hab' : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      let ρ : Equiv.Perm (Fin d) := Equiv.swap a i
      have hρ : ρ a = i := Equiv.swap_apply_left _ _
      have hρb : ρ b ≠ i := hρ ▸ ρ.injective.ne hab'.symm
      let σ : Equiv.Perm (Fin d) := ρ.trans (Equiv.swap (ρ b) j)
      have hσa : σ a = i := by
        change Equiv.swap (ρ b) j (ρ a) = i
        rw [hρ, Equiv.swap_apply_of_ne_of_ne hρb.symm hij]
      have hσb : σ b = j := Equiv.swap_apply_left _ _
      refine ⟨σ, funext fun k => ?_⟩
      have ha : σ k = i ↔ k = a := hσa ▸ σ.injective.eq_iff
      have hb : σ k = j ↔ k = b := hσb ▸ σ.injective.eq_iff
      simp only [Function.comp_apply, hparts, F, ha, hb]
    · rintro ⟨σ, rfl⟩
      have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
      refine ⟨(σ.symm i, σ.symm j), Finset.mem_offDiag.mpr ⟨by simp [S], by simp [S], hne⟩,
        funext fun k => ?_⟩
      simp only [F, Function.comp_apply, hparts, Equiv.eq_symm_apply]
  rw [hprod, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag S),
    hdiagSum, add_comm]
  congr 1
  rw [← himage, Finset.sum_image hinj]
  exact Finset.sum_congr rfl hF

private theorem nonneg_mul {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : ∀ a, 0 ≤ coeff a p) (hq : ∀ a, 0 ≤ coeff a q) :
    ∀ a, 0 ≤ coeff a (p * q) := by
  classical
  intro a
  rw [coeff_mul]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b.1) (hq b.2)

private theorem nonneg_add {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : ∀ a, 0 ≤ coeff a p) (hq : ∀ a, 0 ≤ coeff a q) :
    ∀ a, 0 ≤ coeff a (p + q) := by
  intro a
  rw [coeff_add]
  exact add_nonneg (hp a) (hq a)

private theorem nonneg_C_mul {σ : Type*} {p : MvPolynomial σ ℤ} {c : ℤ}
    (hc : 0 ≤ c) (hp : ∀ a, 0 ≤ coeff a p) : ∀ a, 0 ≤ coeff a (C c * p) := by
  intro a
  rw [coeff_C_mul]
  exact mul_nonneg hc (hp a)

private theorem renamed_monomial_sum_nonneg {ι σ τ : Type*} (s : Finset ι)
    (f : σ → τ) (a : ι → σ →₀ ℕ) :
    ∀ b, 0 ≤ coeff b (rename f (∑ i ∈ s, (monomial (a i) 1 : MvPolynomial σ ℤ))) := by
  classical
  intro b
  simp only [map_sum, rename_monomial, coeff_sum, coeff_monomial]
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

private theorem renamed_esymm_nonneg {σ τ : Type*} [Fintype σ] (f : σ → τ) (n : ℕ) :
    ∀ b, 0 ≤ coeff b (rename f (esymm σ ℤ n)) := by
  rw [esymm_eq_sum_monomial]
  exact renamed_monomial_sum_nonneg _ _ _

theorem main : H1 → H2 → type_of% @OMA.S_mo_475478.main := by
  classical
  intro h1 h2 d parts hsum
  by_cases h : ∃ i j : Fin d, i ≠ j ∧
      ∀ k, parts k = if k = i then 2 else if k = j then 0 else 1
  · have hd : 2 ≤ d := by
      obtain ⟨i, j, hij, _⟩ := h
      have hc : 1 < Fintype.card (Fin d) := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
      rw [Fintype.card_fin] at hc
      omega
    let lo : Fin d := ⟨0, by omega⟩
    let mid : Fin d := ⟨d - 2, by omega⟩
    let hi : Fin d := ⟨d - 1, by omega⟩
    have hm : mid.val + 1 = d - 1 := by dsimp [mid]; omega
    have ht : hi.val + 1 = d := by dsimp [hi]; omega
    let Q : MvPolynomial (Fin d) ℤ :=
      ∑ a ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ),
        monomial (Finsupp.equivFunOnFinite.symm a) 1
    have hh : esymm (Fin d) ℤ 1 * esymm (Fin d) ℤ (d - 1) =
        Q + C (d : ℤ) * esymm (Fin d) ℤ d := h1 d parts hd h
    let P : MvPolynomial (Fin d) ℤ := X lo * X mid - C (d : ℤ) * X hi
    refine ⟨P, ?_, ?_⟩
    · change aeval (fun i : Fin d => esymm (Fin d) ℤ (i.val + 1)) P = Q
      rw [show aeval (fun i : Fin d => esymm (Fin d) ℤ (i.val + 1)) P =
          esymm (Fin d) ℤ 1 * esymm (Fin d) ℤ (d - 1) - C (d : ℤ) * esymm (Fin d) ℤ d by
        simp [P, lo, hm, ht]]
      rw [hh, add_sub_cancel_right]
    · let x : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Bool × Fin d) ℤ :=
        rename (fun j => (false, j))
      let y : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Bool × Fin d) ℤ :=
        rename (fun j => (true, j))
      let E := esymm (Fin d) ℤ d
      let A := esymm (Fin d) ℤ 1
      let B := esymm (Fin d) ℤ (d - 1)
      change ∀ a, 0 ≤ coeff a (aeval (fun i : Fin d =>
        x (esymm (Fin d) ℤ (i.val + 1)) * y (esymm (Fin d) ℤ (i.val + 1))) P)
      have hev : aeval (fun i : Fin d =>
          x (esymm (Fin d) ℤ (i.val + 1)) * y (esymm (Fin d) ℤ (i.val + 1))) P =
          x (A * B) * y (A * B) - C (d : ℤ) * (x E * y E) := by
        simp [P, lo, hm, ht, A, B, E]
        ring
      rw [hev, show A * B = Q + C (d : ℤ) * E from hh]
      simp only [map_add, map_mul, AlgHom.commutes x, AlgHom.commutes y, ← algebraMap_eq]
      change ∀ a, 0 ≤ coeff a
        ((x Q + C (d : ℤ) * x E) * (y Q + C (d : ℤ) * y E) - C (d : ℤ) * (x E * y E))
      -- In the two alphabets the only subtraction affects the product of the
      -- top elementary monomials; its multiplicity is d² - d.
      have hexp : (x Q + C (d : ℤ) * x E) * (y Q + C (d : ℤ) * y E) -
          C (d : ℤ) * (x E * y E) =
          x Q * y Q + C (d : ℤ) * (x Q * y E + x E * y Q) +
            C ((d : ℤ) * ((d : ℤ) - 1)) * (x E * y E) := by
        rw [map_mul, map_sub, map_one]
        ring
      rw [hexp]
      have hxQ : ∀ a, 0 ≤ coeff a (x Q) := renamed_monomial_sum_nonneg _ _ _
      have hyQ : ∀ a, 0 ≤ coeff a (y Q) := renamed_monomial_sum_nonneg _ _ _
      have hxE : ∀ a, 0 ≤ coeff a (x E) := renamed_esymm_nonneg _ _
      have hyE : ∀ a, 0 ≤ coeff a (y E) := renamed_esymm_nonneg _ _
      have hcast : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have hc : 0 ≤ (d : ℤ) := by omega
      exact nonneg_add (nonneg_add (nonneg_mul hxQ hyQ)
          (nonneg_C_mul hc (nonneg_add (nonneg_mul hxQ hyE) (nonneg_mul hxE hyQ))))
        (nonneg_C_mul (mul_nonneg hc (by omega)) (nonneg_mul hxE hyE))
  · exact h2 d parts hsum h

end OMA.R_mo_475478_R1
