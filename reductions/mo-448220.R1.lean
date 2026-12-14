import OMAStatements.S_mo_448220

-- Credit: @bigdegenenergy

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace OMA.R_mo_448220_R1

/-- On the already constructed periodic resolution of the two-element group,
the Alexander–Whitney formula extends to a strictly coassociative chain map.
Here `single 1 1` is the free generator in each degree. -/
def H1 : Prop :=
  ∀ (G k : Type) [CommGroup G] [Fintype G] [Field k] [CharP k 2],
    Fintype.card G = 2 → ∀ (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g),
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ∃ Δ : P.complex ⟶ P.complex ⊗ P.complex,
      (∀ n : ℕ, Δ.f n = Rep.leftRegularHom _
        (∑ i : Fin (n + 1),
          (ιTensorObj P.complex P.complex i (n - i) n
            (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))))) ∧
      Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
        Δ ≫ P.complex ◁ Δ

/-- The remaining group/characteristic pairs. Specify a degree-zero diagonal
before including it into the total tensor complex. -/
def H2 : Prop :=
  ∀ (G k : Type) [Group G] [Finite G] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
    (p ≠ 2 ∨ Nat.card G ≠ 2) →
    ∃ (P : ProjectiveResolution (𝟙_ (Rep k G)))
      (Δ : P.complex ⟶ P.complex ⊗ P.complex)
      (d₀ : P.complex.X 0 ⟶ P.complex.X 0 ⊗ P.complex.X 0),
      (∀ n : ℕ, FiniteDimensional k (P.complex.X n)) ∧
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        (Module.finrank k (P.complex.X n) : ℝ) ≤ C * (n : ℝ) ^ ((pRank p G : ℝ) - 1)) ∧
      Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
        Δ ≫ P.complex ◁ Δ ∧
      Δ.f 0 = d₀ ≫ ιTensorObj P.complex P.complex 0 0 0 rfl ∧
      d₀ ≫ MonoidalCategory.tensorHom (augMap P) (augMap P) =
        augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv

section

private lemma regular_ext {G k : Type} [Group G] [Field k]
    {A : Rep k G} {f f' : Rep.leftRegular k G ⟶ A}
    (h : f.hom (MonoidAlgebra.single 1 1) = f'.hom (MonoidAlgebra.single 1 1)) : f = f' := by
  apply (Rep.leftRegularHomEquiv A).injective
  exact h

private lemma regular_generator {G k : Type} [Group G] [Field k] {A : Rep k G} (v : A) :
    (Rep.leftRegularHom A v).hom (MonoidAlgebra.single 1 1) = v := by
  simp

private lemma regular_postcomp {G k : Type} [Group G] [Field k] {A B : Rep k G}
    (v : A) (f : A ⟶ B) :
    Rep.leftRegularHom A v ≫ f = Rep.leftRegularHom B (f.hom v) := by
  apply regular_ext
  change f.hom ((Rep.leftRegularHom A v).hom (MonoidAlgebra.single 1 1)) = _
  rw [regular_generator, regular_generator]

private lemma rank_ge_one (G : Type) [CommGroup G] [Fintype G] (hG : Nat.card G = 2) :
    1 ≤ pRank 2 G := by
  unfold pRank
  apply le_csSup
  · refine ⟨Nat.card G, ?_⟩
    rintro n ⟨H, _, _, _, hn⟩
    exact hn.trans ((Nat.log_le_self _ _).trans (Nat.card_le_card_of_injective _ Subtype.val_injective))
  · have ht : Nat.card (⊤ : Subgroup G) = 2 := by simpa using hG
    refine ⟨⊤, IsPGroup.of_card (n := 1) (by simpa using ht), inferInstance, ?_, ?_⟩
    · intro x
      rw [← ht]
      exact pow_card_eq_one'
    · rw [ht]
      decide

private lemma cancel_inclusion {G k : Type} [Group G] [Field k]
    (P : ProjectiveResolution (𝟙_ (Rep k G)))
    (Δ : P.complex ⟶ P.complex ⊗ P.complex)
    (d₀ : P.complex.X 0 ⟶ P.complex.X 0 ⊗ P.complex.X 0)
    (hf : Δ.f 0 = d₀ ≫ ιTensorObj P.complex P.complex 0 0 0 rfl)
    (he : d₀ ≫ MonoidalCategory.tensorHom (augMap P) (augMap P) =
      augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv)
    [IsIso (ιTensorObj P.complex P.complex 0 0 0 rfl)] :
    (Δ.f 0 ≫ inv (ιTensorObj P.complex P.complex 0 0 0 rfl)) ≫
      MonoidalCategory.tensorHom (augMap P) (augMap P) =
      augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv := by
  rw [hf]
  simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using he

end

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_448220.main := by
  intro h₁ h₂ G k _ _ _ p _ _
  classical
  by_cases hp : p = 2
  · subst p
    by_cases hG : Nat.card G = 2
    · let : Fintype G := Fintype.ofFinite G
      let : IsCyclic G := isCyclic_of_prime_card hG
      let : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
      have hg' : ∀ x, x ∈ Subgroup.zpowers g := fun x => hg.ge (Subgroup.mem_top x)
      let P := Rep.FiniteCyclicGroup.resolution k g hg'
      obtain ⟨Δ, hΔ, hco⟩ := h₁ G k (by simpa [Nat.card_eq_fintype_card] using hG) g hg'
      let e : MonoidAlgebra k G := MonoidAlgebra.single 1 1
      let d₀ : P.complex.X 0 ⟶ P.complex.X 0 ⊗ P.complex.X 0 :=
        Rep.leftRegularHom _ (e ⊗ₜ[k] e)
      have hf : Δ.f 0 = d₀ ≫ ιTensorObj P.complex P.complex 0 0 0 rfl := by
        rw [hΔ 0]
        simp
        let I : P.complex.X 0 ⊗ P.complex.X 0 ⟶ (P.complex ⊗ P.complex).X 0 :=
          ιTensorObj P.complex P.complex 0 0 0 rfl
        change Rep.leftRegularHom ((P.complex ⊗ P.complex).X 0) (I.hom (e ⊗ₜ[k] e)) = d₀ ≫ I
        exact (regular_postcomp (G := G) (k := k) (A := P.complex.X 0 ⊗ P.complex.X 0)
          (B := (P.complex ⊗ P.complex).X 0) (e ⊗ₜ[k] e) I).symm
      have haug : augMap P = Rep.leftRegularHom (𝟙_ (Rep k G)) (1 : k) := by
        change (𝟙 _ ≫ Rep.leftRegularHom (𝟙_ (Rep k G)) (1 : k) ≫
          (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ (Rep k G))).inv) ≫
            eqToHom (ChainComplex.single₀_obj_zero _) = _
        rw [ChainComplex.single₀ObjXSelf]
        simp
      have he : d₀ ≫ MonoidalCategory.tensorHom (augMap P) (augMap P) =
          augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv := by
        rw [haug]
        apply regular_ext
        let ε := Rep.leftRegularHom (𝟙_ (Rep k G)) (1 : k)
        change (ε ⊗ₘ ε).hom (d₀.hom e) = (λ_ (𝟙_ (Rep k G))).inv.hom (ε.hom e)
        have hd₀ : d₀.hom e = e ⊗ₜ[k] e := regular_generator _
        have hε : ε.hom e = (1 : k) := regular_generator _
        rw [hd₀, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply, hε]
        rfl
      refine ⟨P, Δ, ?_, ⟨2, ?_⟩, hco, fun _ => cancel_inclusion P Δ d₀ hf he⟩
      · intro n
        change FiniteDimensional k (MonoidAlgebra k G)
        exact FiniteDimensional.of_injective (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
          (MonoidAlgebra.coeffLinearEquiv k).injective
      · intro n hn
        have hd : Module.finrank k (P.complex.X n) = 2 := by
          change Module.finrank k (MonoidAlgebra k G) = 2
          rw [(MonoidAlgebra.coeffLinearEquiv k).finrank_eq, Module.finrank_finsupp_self,
            ← Nat.card_eq_fintype_card, hG]
        have hr : (1 : ℝ) ≤ (pRank 2 G : ℝ) := by exact_mod_cast rank_ge_one G hG
        have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [hd, Nat.cast_ofNat]
        exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hn' (sub_nonneg.mpr hr))
    · obtain ⟨P, Δ, d₀, hfin, hgrowth, hco, hf, he⟩ := h₂ G k 2 (Or.inr hG)
      exact ⟨P, Δ, hfin, hgrowth, hco, fun _ => cancel_inclusion P Δ d₀ hf he⟩
  · obtain ⟨P, Δ, d₀, hfin, hgrowth, hco, hf, he⟩ := h₂ G k p (Or.inl hp)
    exact ⟨P, Δ, hfin, hgrowth, hco, fun _ => cancel_inclusion P Δ d₀ hf he⟩

end OMA.R_mo_448220_R1
