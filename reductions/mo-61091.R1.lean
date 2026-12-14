import OMAStatements.S_mo_61091

-- Credit: @bigdegenenergy

-- The checker keys the public reduction declarations to this namespace.
namespace OMA.R_mo_61091_R1

open scoped BigOperators

/-- On a locally finite group, the full ℓ¹ sum is bounded by the T₁ norm. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ A : Finset G, Finite (Subgroup.closure (A : Set G))) →
    ∀ f : G → ℂ, (∑' g : G, (‖f g‖₊ : ENNReal)) ≤ OMA.S_mo_61091.t1Norm G f

/-- The remaining case: the group contains an infinite finitely generated subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G],
    (∃ A : Finset G, Infinite (Subgroup.closure (A : Set G))) →
    ∀ f : G → ℂ, OMA.S_mo_61091.t1Norm G f < ⊤ →
      (∑' g : G, (‖f g‖₊ : ENNReal) ^ 2) = ⊤ →
      ∃ S : Set G, S.Infinite ∧
        OMA.S_mo_61091.t1Norm G (S.indicator (fun _ => (1 : ℂ))) < ⊤

end OMA.R_mo_61091_R1

namespace OMA.R_mo_61091.R1

private theorem finiteSubgroup_bound {G : Type} [Group G] (K : Subgroup G) [Fintype K]
    (f : G → ℂ) (a b : G → G → ℂ)
    (hab : ∀ s t : G, f (s⁻¹ * t) = a s t + b s t) :
    (∑ u : K, (‖f (u : G)‖₊ : ENNReal)) ≤
      (⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)) +
      (⨆ t : G, ∑' s : G, (‖b s t‖₊ : ENNReal)) := by
  classical
  let v : K → ENNReal := fun u => ‖f (u : G)‖₊
  let R : ENNReal := ⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)
  let C : ENNReal := ⨆ t : G, ∑' s : G, (‖b s t‖₊ : ENNReal)
  have hrow (s : K) : (∑ t : K, (‖a (s : G) (t : G)‖₊ : ENNReal)) ≤ R := by
    calc
      _ = ∑' t : K, (‖a (s : G) (t : G)‖₊ : ENNReal) := (tsum_fintype _).symm
      _ ≤ ∑' t : G, (‖a (s : G) t‖₊ : ENNReal) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ ≤ R := le_iSup (fun s : G => ∑' t : G, (‖a s t‖₊ : ENNReal)) (s : G)
  have hcol (t : K) : (∑ s : K, (‖b (s : G) (t : G)‖₊ : ENNReal)) ≤ C := by
    calc
      _ = ∑' s : K, (‖b (s : G) (t : G)‖₊ : ENNReal) := (tsum_fintype _).symm
      _ ≤ ∑' s : G, (‖b s (t : G)‖₊ : ENNReal) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ ≤ C := le_iSup (fun t : G => ∑' s : G, (‖b s t‖₊ : ENNReal)) (t : G)
  have hshift (s : K) : (∑ t : K, v (s⁻¹ * t)) = ∑ t : K, v t :=
    Equiv.sum_comp (Equiv.mulLeft s⁻¹) v
  have hpoint (s t : K) : v (s⁻¹ * t) ≤
      (‖a (s : G) (t : G)‖₊ : ENNReal) + (‖b (s : G) (t : G)‖₊ : ENNReal) := by
    change (‖f ((s : G)⁻¹ * (t : G))‖₊ : ENNReal) ≤ _
    rw [hab, ← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  have hsum : (∑ _s : K, ∑ t : K, v t) ≤ (∑ _s : K, R) + (∑ _t : K, C) := by
    calc
      (∑ _s : K, ∑ t : K, v t) = ∑ s : K, ∑ t : K, v (s⁻¹ * t) := by
        exact Finset.sum_congr rfl (fun s _ => (hshift s).symm)
      _ ≤ ∑ s : K, ∑ t : K,
          ((‖a (s : G) (t : G)‖₊ : ENNReal) + (‖b (s : G) (t : G)‖₊ : ENNReal)) :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => hpoint s t))
      _ = (∑ s : K, ∑ t : K, (‖a (s : G) (t : G)‖₊ : ENNReal)) +
          (∑ t : K, ∑ s : K, (‖b (s : G) (t : G)‖₊ : ENNReal)) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
      _ ≤ _ := add_le_add (Finset.sum_le_sum (fun s _ => hrow s))
        (Finset.sum_le_sum (fun t _ => hcol t))
  have hn : (Fintype.card K : ENNReal) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := K)))
  apply (ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _)).mp
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add] using hsum

/-- Average each decomposition over finite subgroups, then exhaust the finite subsums. -/
theorem locallyFinite_bound : OMA.R_mo_61091_R1.H1 := by
  classical
  intro G _ hlocal f
  unfold OMA.S_mo_61091.t1Norm
  apply le_sInf
  rintro r ⟨a, b, hab, rfl⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro A
  let K := Subgroup.closure (A : Set G)
  let : Finite K := hlocal A
  let : Fintype K := Fintype.ofFinite K
  let e : K ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : A ⊆ Finset.univ.map e := by
    intro g hg
    exact Finset.mem_map.mpr ⟨⟨g, Subgroup.subset_closure hg⟩, Finset.mem_univ _, rfl⟩
  calc
    (∑ g ∈ A, (‖f g‖₊ : ENNReal)) ≤ ∑ g ∈ Finset.univ.map e, (‖f g‖₊ : ENNReal) :=
      Finset.sum_le_sum_of_subset hsub
    _ = ∑ u : K, (‖f (u : G)‖₊ : ENNReal) := Finset.sum_map _ _ _
    _ ≤ _ := finiteSubgroup_bound K f a b hab

private theorem squareSum_finite {G : Type} (f : G → ℂ)
    (h : (∑' g : G, (‖f g‖₊ : ENNReal)) < ⊤) :
    (∑' g : G, (‖f g‖₊ : ENNReal) ^ 2) < ⊤ := by
  let v : G → ENNReal := fun g => ‖f g‖₊
  let L : ENNReal := ∑' g : G, v g
  change (∑' g : G, v g ^ 2) < ⊤
  calc
    (∑' g : G, v g ^ 2) ≤ ∑' g : G, L * v g := by
      apply ENNReal.tsum_le_tsum
      intro g
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (ENNReal.le_tsum (f := v) g) bot_le
    _ = L * L := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top h h

end OMA.R_mo_61091.R1

namespace OMA.R_mo_61091_R1

theorem main : H1 → H2 → type_of% @OMA.S_mo_61091.main := by
  classical
  intro h₁ h₂ G _ hex
  obtain ⟨f, hT, hdiv⟩ := hex
  by_cases hlocal : ∀ A : Finset G, Finite (Subgroup.closure (A : Set G))
  · have hsum := (h₁ G hlocal f).trans_lt hT
    exact ((OMA.R_mo_61091.R1.squareSum_finite f hsum).ne hdiv).elim
  · obtain ⟨A, hA⟩ := not_forall.mp hlocal
    exact h₂ G ⟨A, not_finite_iff_infinite.mp hA⟩ f hT hdiv

end OMA.R_mo_61091_R1
