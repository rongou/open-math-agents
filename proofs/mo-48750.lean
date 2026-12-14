import OMAStatements.S_mo_48750

noncomputable section

open OMA.S_mo_48750
open scoped BigOperators

universe u v

private def Base : Type u := ULift.{u} (ZMod 2)
deriving Field, Finite, Fintype, CharP _ 2

private def DegreeSix : Type v := ULift.{v} (FiniteField.Extension Base.{u} 2 6)
deriving Field, Finite

local instance : Algebra Base.{u} DegreeSix.{u, v} :=
  inferInstanceAs (Algebra Base.{u} (ULift.{v} (FiniteField.Extension Base.{u} 2 6)))

local instance : FiniteDimensional Base.{u} DegreeSix.{u, v} :=
  Module.Finite.of_finite

private abbrev Emb := DegreeSix.{u, v} →ₐ[Base.{u}] DegreeSix.{u, v}

private theorem ext_degree : Module.finrank Base.{u} DegreeSix.{u, v} = 6 := by
  have hcard : Nat.card DegreeSix.{u, v} = Nat.card Base.{u} ^ 6 :=
    (Nat.card_congr Equiv.ulift).trans (FiniteField.natCard_extension Base.{u} 2 6)
  apply Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card Base.{u})
  change Nat.card Base.{u} ^ Module.finrank Base.{u} DegreeSix.{u, v} = Nat.card Base.{u} ^ 6
  have hpow : Nat.card DegreeSix.{u, v} = Nat.card Base.{u} ^ Module.finrank Base.{u} DegreeSix.{u, v} :=
    Module.natCard_eq_pow_finrank
  exact hpow.symm.trans hcard

private noncomputable def frob : DegreeSix.{u, v} ≃ₐ[Base.{u}] DegreeSix.{u, v} :=
  FiniteField.frobeniusAlgEquivOfAlgebraic _ _

private theorem frob_order : orderOf frob.{u, v} = 6 :=
  (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic Base.{u} DegreeSix.{u, v}).trans ext_degree

private theorem powers_bijective : Function.Bijective (fun i : Fin 6 => frob.{u, v} ^ (i : ℕ)) := by
  have h (n : ℕ) (hn : Module.finrank Base.{u} DegreeSix.{u, v} = n) :
      Function.Bijective (fun i : Fin n => frob.{u, v} ^ (i : ℕ)) := by
    subst n
    exact FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow Base.{u} DegreeSix.{u, v}
  exact h 6 ext_degree

/-- Label the six split coordinates by consecutive Frobenius powers. -/
private noncomputable def label : Fin 6 ≃ Emb.{u, v} :=
  (Equiv.ofBijective _ powers_bijective).trans
    (Algebra.IsAlgebraic.algEquivEquivAlgHom Base.{u} DegreeSix.{u, v}).toEquiv

private theorem label_apply (i : Fin 6) : label.{u, v} i = (frob.{u, v} ^ (i : ℕ)).toAlgHom :=
  rfl

private theorem label_shift (i j : Fin 6) :
    (frob.{u, v} ^ (j : ℕ)).toAlgHom.comp (label.{u, v} i) = label.{u, v} (i + j) := by
  have hpow : frob.{u, v} ^ ((i + j : Fin 6) : ℕ) = frob.{u, v} ^ ((j : ℕ) + (i : ℕ)) := by
    change frob.{u, v} ^ (((i : ℕ) + (j : ℕ)) % 6) = _
    calc
      frob.{u, v} ^ (((i : ℕ) + (j : ℕ)) % 6) =
          frob.{u, v} ^ (((i : ℕ) + (j : ℕ)) % orderOf frob.{u, v}) :=
        congrArg (fun m : ℕ => frob.{u, v} ^ (((i : ℕ) + (j : ℕ)) % m)) frob_order.symm
      _ = frob.{u, v} ^ ((i : ℕ) + (j : ℕ)) := pow_mod_orderOf _ _
      _ = frob.{u, v} ^ ((j : ℕ) + (i : ℕ)) := congrArg (fun m : ℕ => frob.{u, v} ^ m) (Nat.add_comm _ _)
  rw [label_apply, label_apply, hpow, pow_add]
  rfl

/-- The primitive sixth cyclotomic component of the rational permutation module. -/
private noncomputable def plane : Submodule ℚ (Emb.{u, v} → ℚ) where
  carrier := {x | ∀ i : Fin 6, x (label.{u, v} (i + 2)) = x (label.{u, v} (i + 1)) - x (label.{u, v} i)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    change x (label.{u, v} (i + 2)) + y (label.{u, v} (i + 2)) =
      x (label.{u, v} (i + 1)) + y (label.{u, v} (i + 1)) - (x (label.{u, v} i) + y (label.{u, v} i))
    rw [hx i, hy i]
    ring
  smul_mem' := by
    intro a x hx i
    change a * x (label.{u, v} (i + 2)) = a * x (label.{u, v} (i + 1)) - a * x (label.{u, v} i)
    rw [hx i, mul_sub]

private theorem plane_stable : GaloisStable plane.{u, v} := by
  intro g x hx
  obtain ⟨j, rfl⟩ := powers_bijective.surjective g
  change ∀ i : Fin 6, _ = _
  intro i
  simp only [label_shift]
  simpa only [add_right_comm] using hx (i + j)

private theorem plane_anisotropic : IsAnisotropic plane.{u, v} := by
  intro x hx hfixed
  have hconst (i : Fin 6) : x (label.{u, v} i) = x (label.{u, v} 0) := by
    simpa only [label_shift, zero_add] using hfixed (frob.{u, v} ^ (i : ℕ)) (label.{u, v} 0)
  have hz : x (label.{u, v} 0) = 0 := by
    have h := hx 0
    rw [hconst (0 + 2), hconst (0 + 1), sub_self] at h
    exact h
  funext σ
  obtain ⟨i, rfl⟩ := label.{u, v}.surjective σ
  exact (hconst i).trans hz

private def weights : Fin 6 → ℤ := ![1, 3, 2, -1, -3, -2]

private theorem weights_recurrence :
    ∀ i : Fin 6, weights (i + 2) = weights (i + 1) - weights i := by decide

private theorem weights_injective : Function.Injective weights := by
  have h : ∀ i j : Fin 6, weights i = weights j → i = j := by decide
  intro i j hij
  exact h i j hij

private theorem plane_elliptic : IsElliptic plane.{u, v} := by
  intro σ τ h
  let x : Emb.{u, v} → ℚ := fun ρ => weights (label.{u, v}.symm ρ)
  have hx : x ∈ plane.{u, v} := by
    intro i
    have hi := congrArg (fun a : ℤ => (a : ℚ)) (weights_recurrence i)
    simpa only [x, Equiv.symm_apply_apply, Int.cast_sub] using hi
  apply label.{u, v}.symm.injective
  apply weights_injective
  exact Int.cast_injective (α := ℚ) (h x hx)

private theorem exists_same_restriction (L : IntermediateField Base.{u} DegreeSix.{u, v}) (hL : L ≠ ⊤) :
    ∃ τ : Emb.{u, v}, τ ≠ label.{u, v} 0 ∧ τ.comp L.val = (label.{u, v} 0).comp L.val := by
  have hcard : Nat.card (DegreeSix.{u, v} ≃ₐ[L] DegreeSix.{u, v}) = Module.finrank L DegreeSix.{u, v} :=
    IsGalois.card_aut_eq_finrank L DegreeSix.{u, v}
  have hnt : Nontrivial (DegreeSix.{u, v} ≃ₐ[L] DegreeSix.{u, v}) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hcard]
    have hpos : 0 < Module.finrank L DegreeSix.{u, v} := Module.finrank_pos
    have hne : Module.finrank L DegreeSix.{u, v} ≠ 1 :=
      fun h => hL (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨g, hg⟩ := exists_ne (1 : DegreeSix.{u, v} ≃ₐ[L] DegreeSix.{u, v})
  refine ⟨(g.restrictScalars Base.{u}).toAlgHom, ?_, ?_⟩
  · intro h
    apply hg
    ext x
    simpa [label_apply] using DFunLike.congr_fun h x
  · ext x
    simpa [label_apply] using g.commutes x

private def difference (j : Fin 6) (i : Fin 6) : ℤ :=
  (if i = 0 then 1 else 0) - (if i = j then 1 else 0)

private theorem difference_fails (j : Fin 6) (hj : j ≠ 0) :
    ¬ ∀ i : Fin 6, difference j (i + 2) = difference j (i + 1) - difference j i := by
  have h : ∀ k : Fin 6, k ≠ 0 →
      ¬ ((difference k (0 + 2) = difference k (0 + 1) - difference k 0) ∧
         (difference k (1 + 2) = difference k (1 + 1) - difference k 1)) := by decide
  intro hr
  exact h j hj ⟨hr 0, hr 1⟩

private theorem plane_not_norm (L : IntermediateField Base.{u} DegreeSix.{u, v}) (hL : L ≠ ⊤) :
    ¬ ∀ x, x ∈ plane.{u, v} ↔ NormZero L x := by
  classical
  obtain ⟨τ, hne, hres⟩ := exists_same_restriction L hL
  obtain ⟨j, rfl⟩ := label.{u, v}.surjective τ
  let x : Emb.{u, v} → ℚ := fun ρ =>
    (if ρ = label.{u, v} 0 then 1 else 0) - (if ρ = label.{u, v} j then 1 else 0)
  have hxnorm : NormZero L x := by
    unfold NormZero
    intro r
    change (∑ ρ : Emb.{u, v}, if ρ.comp L.val = r then x ρ else 0) = 0
    have hpick (a : Emb.{u, v}) :
        (∑ ρ : Emb.{u, v}, if ρ.comp L.val = r then (if ρ = a then (1 : ℚ) else 0) else 0) =
          if a.comp L.val = r then 1 else 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b hb hba
        simp [hba]
      · simp
    calc
      _ = (∑ ρ : Emb.{u, v}, if ρ.comp L.val = r then (if ρ = label.{u, v} 0 then (1 : ℚ) else 0) else 0)
          - (∑ ρ : Emb.{u, v}, if ρ.comp L.val = r then (if ρ = label.{u, v} j then (1 : ℚ) else 0) else 0) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro ρ _
            by_cases hr : ρ.comp L.val = r <;> simp [hr, x]
      _ = 0 := by rw [hpick, hpick, hres, sub_self]
  intro h
  have hx := (h x).2 hxnorm
  have hj : j ≠ 0 := fun he => hne (congrArg label.{u, v} he)
  apply difference_fails j hj
  have hcast (i : Fin 6) : x (label.{u, v} i) = (difference j i : ℚ) := by
    simp only [x, label.{u, v}.injective.eq_iff, difference, Int.cast_sub]
    by_cases h0 : i = 0 <;> by_cases hj' : i = j <;> simp [h0, hj']
  intro i
  have hi := hx i
  rw [hcast (i + 2), hcast (i + 1), hcast i, ← Int.cast_sub] at hi
  exact Int.cast_injective (α := ℚ) hi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48750.main) := by
  intro h
  obtain ⟨L, hL, heq⟩ :=
    h Base DegreeSix 6 (by decide) ext_degree DegreeSix ⟨label 0⟩ plane plane_stable
      plane_elliptic plane_anisotropic
  exact plane_not_norm L hL heq

end
