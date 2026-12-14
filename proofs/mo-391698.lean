import OMAStatements.S_mo_391698
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct

namespace OMA.S_mo_391698

section Part1

private lemma canonicalEnvelopingHom_ι {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    (x : Primitives H) :
    canonicalEnvelopingHom H (UniversalEnvelopingAlgebra.ι ℤ x) = x.1 := by
  unfold canonicalEnvelopingHom
  let _ : Ring H := { (inferInstance : Semiring H), Module.addCommMonoidToAddCommGroup ℤ with }
  let _ : LieRing H := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ H := LieAlgebra.ofAssociativeAlgebra
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℤ _ x

private lemma deg_disjoint {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    {A : ℕ → Submodule ℤ H} (hInt : DirectSum.IsInternal A)
    {i j : ℕ} (hij : i ≠ j) {x : H} (hi : x ∈ A i) (hj : x ∈ A j) : x = 0 := by
  have heq : DirectSum.of (fun n => A n) i ⟨x, hi⟩ = DirectSum.of (fun n => A n) j ⟨x, hj⟩ := by
    apply hInt.1
    simp [DirectSum.coeAddMonoidHom_of]
  have h0 := congrArg (fun f : DirectSum ℕ (fun n => A n) => (f i : H)) heq
  simpa [DirectSum.of_eq_same, DirectSum.of_eq_of_ne j i _ hij] using h0

lemma deg_one_isPrimitive {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    {A : ℕ → Submodule ℤ H} (hgrad : IsGradedConnectedGenDegOne H A)
    {x : H} (hx : x ∈ A 1) : IsPrimitive H x := by
  let S : Submodule ℤ (H ⊗[ℤ] H) :=
    { carrier := {w | ∃ u ∈ A 1, ∃ v ∈ A 1, w = u ⊗ₜ[ℤ] (1 : H) + (1 : H) ⊗ₜ[ℤ] v}
      zero_mem' := ⟨0, (A 1).zero_mem, 0, (A 1).zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ + u₂, (A 1).add_mem hu₁ hu₂, v₁ + v₂, (A 1).add_mem hv₁ hv₂, ?_⟩
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, add_add_add_comm]
      smul_mem' := by
        rintro c _ ⟨u, hu, v, hv, rfl⟩
        refine ⟨c • u, (A 1).smul_mem c hu, c • v, (A 1).smul_mem c hv, ?_⟩
        rw [smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
  have hmem : Coalgebra.comul (R := ℤ) x ∈ S := by
    have hspan := hgrad.comul_graded 1 x hx
    refine Submodule.span_le.mpr ?_ hspan
    rintro z ⟨i, j, hij, a, ha, b, hb, rfl⟩
    change ∃ u ∈ A 1, ∃ v ∈ A 1, a ⊗ₜ[ℤ] b = u ⊗ₜ[ℤ] (1 : H) + (1 : H) ⊗ₜ[ℤ] v
    rcases i with _ | i
    · have hj : j = 1 := by omega
      subst hj
      rcases hgrad.connected a ha with ⟨c, rfl⟩
      refine ⟨0, (A 1).zero_mem, c • b, (A 1).smul_mem c hb, ?_⟩
      rw [TensorProduct.smul_tmul, TensorProduct.zero_tmul, zero_add]
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj
      rcases hgrad.connected b hb with ⟨c, rfl⟩
      refine ⟨c • a, (A 1).smul_mem c ha, 0, (A 1).zero_mem, ?_⟩
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_zero, add_zero]
  rcases hmem with ⟨u, hu, v, hv, hcomul⟩
  have hleft : x = Coalgebra.counit (R := ℤ) u • (1 : H) + v := by
    have h1 := Coalgebra.rTensor_counit_comp_comul (R := ℤ) (A := H)
    have h2 := LinearMap.congr_fun h1 x
    rw [LinearMap.comp_apply, hcomul, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul] at h2
    have h3 := congrArg (TensorProduct.lid ℤ H) h2
    change (TensorProduct.lid ℤ H) (Coalgebra.counit (R := ℤ) u ⊗ₜ[ℤ] (1 : H) +
        Coalgebra.counit (R := ℤ) (1 : H) ⊗ₜ[ℤ] v) =
      (TensorProduct.lid ℤ H) ((1 : ℤ) ⊗ₜ[ℤ] x) at h3
    rw [map_add, TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      Bialgebra.counit_one, one_smul, one_smul] at h3
    exact h3.symm
  have hright : x = u + Coalgebra.counit (R := ℤ) v • (1 : H) := by
    have h1 := Coalgebra.lTensor_counit_comp_comul (R := ℤ) (A := H)
    have h2 := LinearMap.congr_fun h1 x
    rw [LinearMap.comp_apply, hcomul, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul] at h2
    have h3 := congrArg (TensorProduct.rid ℤ H) h2
    change (TensorProduct.rid ℤ H) (u ⊗ₜ[ℤ] Coalgebra.counit (R := ℤ) (1 : H) +
        (1 : H) ⊗ₜ[ℤ] Coalgebra.counit (R := ℤ) v) =
      (TensorProduct.rid ℤ H) (x ⊗ₜ[ℤ] (1 : ℤ)) at h3
    rw [map_add, TensorProduct.rid_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
      Bialgebra.counit_one, one_smul, one_smul] at h3
    exact h3.symm
  have hv_eq : v = x := by
    have hcu_mem0 : Coalgebra.counit (R := ℤ) u • (1 : H) ∈ A 0 :=
      (A 0).smul_mem _ hgrad.one_mem
    have hcu_mem1 : Coalgebra.counit (R := ℤ) u • (1 : H) ∈ A 1 := by
      have heq : Coalgebra.counit (R := ℤ) u • (1 : H) = x + (-1 : ℤ) • v := by
        rw [hleft, add_assoc]
        have hz : v + (-1 : ℤ) • v = 0 := by
          calc v + (-1 : ℤ) • v = (1 : ℤ) • v + (-1 : ℤ) • v := by rw [one_smul]
            _ = ((1 : ℤ) + (-1 : ℤ)) • v := (add_smul (1 : ℤ) (-1 : ℤ) v).symm
            _ = 0 := by simp
        rw [hz, add_zero]
      rw [heq]
      exact (A 1).add_mem hx ((A 1).smul_mem (-1 : ℤ) hv)
    have hcu0 : Coalgebra.counit (R := ℤ) u • (1 : H) = 0 :=
      deg_disjoint hgrad.isInternal (by decide) hcu_mem0 hcu_mem1
    rw [hleft, hcu0, zero_add]
  have hu_eq : u = x := by
    have hcv_mem0 : Coalgebra.counit (R := ℤ) v • (1 : H) ∈ A 0 :=
      (A 0).smul_mem _ hgrad.one_mem
    have hcv_mem1 : Coalgebra.counit (R := ℤ) v • (1 : H) ∈ A 1 := by
      have heq : Coalgebra.counit (R := ℤ) v • (1 : H) = (-1 : ℤ) • u + x := by
        rw [hright, ← add_assoc]
        have hz : (-1 : ℤ) • u + u = 0 := by
          calc (-1 : ℤ) • u + u = (-1 : ℤ) • u + (1 : ℤ) • u := by rw [one_smul]
            _ = ((-1 : ℤ) + (1 : ℤ)) • u := (add_smul (-1 : ℤ) (1 : ℤ) u).symm
            _ = 0 := by simp
        rw [hz, zero_add]
      rw [heq]
      exact (A 1).add_mem ((A 1).smul_mem (-1 : ℤ) hu) hx
    have hcv0 : Coalgebra.counit (R := ℤ) v • (1 : H) = 0 :=
      deg_disjoint hgrad.isInternal (by decide) hcv_mem0 hcv_mem1
    rw [hright, hcv0, add_zero]
  rw [IsPrimitive, hcomul, hu_eq, hv_eq]

lemma canonicalEnvelopingHom_surjective {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    {A : ℕ → Submodule ℤ H} (hgrad : IsGradedConnectedGenDegOne H A) :
    Function.Surjective (canonicalEnvelopingHom H) := by
  rw [← AlgHom.range_eq_top]
  rw [eq_top_iff, ← hgrad.gen_deg_one]
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact ⟨UniversalEnvelopingAlgebra.ι ℤ ⟨x, deg_one_isPrimitive hgrad hx⟩,
    canonicalEnvelopingHom_ι ⟨x, deg_one_isPrimitive hgrad hx⟩⟩

private lemma counit_eq_zero_of_isPrimitive {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    {x : H} (hx : IsPrimitive H x) : Coalgebra.counit (R := ℤ) x = 0 := by
  have h1 := Coalgebra.rTensor_counit_comp_comul (R := ℤ) (A := H)
  have h2 := LinearMap.congr_fun h1 x
  have hx' : CoalgebraStruct.comul x = x ⊗ₜ[ℤ] (1 : H) + (1 : H) ⊗ₜ[ℤ] x := hx
  rw [LinearMap.comp_apply, hx', map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul] at h2
  have h3 := congrArg (TensorProduct.lid ℤ H) h2
  change (TensorProduct.lid ℤ H) (Coalgebra.counit (R := ℤ) x ⊗ₜ[ℤ] (1 : H) +
      Coalgebra.counit (R := ℤ) (1 : H) ⊗ₜ[ℤ] x) =
    (TensorProduct.lid ℤ H) ((1 : ℤ) ⊗ₜ[ℤ] x) at h3
  rw [map_add, TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
    Bialgebra.counit_one, one_smul] at h3
  have h4 := congrArg (Coalgebra.counit (R := ℤ)) h3
  rw [map_add, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one] at h4
  omega

end Part1

section RationalLocalization

private def ratLocSetoid (M : Type*) [AddCommMonoid M] [Module ℤ M] [Module.IsTorsionFree ℤ M] :
    Setoid (M × {d : ℤ // d ≠ 0}) where
  r p q := q.2.1 • p.1 = p.2.1 • q.1
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {p q r} hpq hqr => by
        have h1 : q.2.1 • (r.2.1 • p.1) = q.2.1 • (p.2.1 • r.1) := by
          calc q.2.1 • (r.2.1 • p.1) = r.2.1 • (q.2.1 • p.1) := smul_comm _ _ _
            _ = r.2.1 • (p.2.1 • q.1) := by rw [hpq]
            _ = p.2.1 • (r.2.1 • q.1) := smul_comm _ _ _
            _ = p.2.1 • (q.2.1 • r.1) := by rw [hqr]
            _ = q.2.1 • (p.2.1 • r.1) := smul_comm _ _ _
        exact smul_right_injective M q.2.2 h1 }

private def RatLoc (M : Type*) [AddCommMonoid M] [Module ℤ M] [Module.IsTorsionFree ℤ M] : Type _ :=
  Quotient (ratLocSetoid M)

namespace RatLoc

universe u
variable {M : Type u} [AddCommMonoid M] [Module ℤ M] [Module.IsTorsionFree ℤ M]

private def mk (x : M) (d : {d : ℤ // d ≠ 0}) : RatLoc M :=
  Quotient.mk (ratLocSetoid M) (x, d)

private lemma mk_eq_mk {x y : M} {d e : {d : ℤ // d ≠ 0}} :
    mk x d = mk y e ↔ e.1 • x = d.1 • y :=
  Quotient.eq (r := ratLocSetoid M)

private instance : Zero (RatLoc M) where
  zero := mk 0 ⟨1, one_ne_zero⟩

private instance : Add (RatLoc M) where
  add := Quotient.lift₂
    (fun p q => mk (q.2.1 • p.1 + p.2.1 • q.1) ⟨p.2.1 * q.2.1, mul_ne_zero p.2.2 q.2.2⟩)
    (fun p₁ q₁ p₂ q₂ hp hq => by
      apply Quotient.sound
      change (p₂.2.1 * q₂.2.1) • (q₁.2.1 • p₁.1 + p₁.2.1 • q₁.1) =
        (p₁.2.1 * q₁.2.1) • (q₂.2.1 • p₂.1 + p₂.2.1 • q₂.1)
      have hp' : p₂.2.1 • p₁.1 = p₁.2.1 • p₂.1 := hp
      have hq' : q₂.2.1 • q₁.1 = q₁.2.1 • q₂.1 := hq
      simp only [smul_add, smul_smul]
      have hA : (p₂.2.1 * q₂.2.1 * q₁.2.1) • p₁.1 = (p₁.2.1 * q₁.2.1 * q₂.2.1) • p₂.1 := by
        calc (p₂.2.1 * q₂.2.1 * q₁.2.1) • p₁.1
            = (q₂.2.1 * q₁.2.1) • (p₂.2.1 • p₁.1) := by rw [smul_smul]; congr 1; ring
          _ = (q₂.2.1 * q₁.2.1) • (p₁.2.1 • p₂.1) := by rw [hp']
          _ = (p₁.2.1 * q₁.2.1 * q₂.2.1) • p₂.1 := by rw [smul_smul]; congr 1; ring
      have hB : (p₂.2.1 * q₂.2.1 * p₁.2.1) • q₁.1 = (p₁.2.1 * q₁.2.1 * p₂.2.1) • q₂.1 := by
        calc (p₂.2.1 * q₂.2.1 * p₁.2.1) • q₁.1
            = (p₂.2.1 * p₁.2.1) • (q₂.2.1 • q₁.1) := by rw [smul_smul]; congr 1; ring
          _ = (p₂.2.1 * p₁.2.1) • (q₁.2.1 • q₂.1) := by rw [hq']
          _ = (p₁.2.1 * q₁.2.1 * p₂.2.1) • q₂.1 := by rw [smul_smul]; congr 1; ring
      rw [hA, hB])

private instance : Neg (RatLoc M) where
  neg := Quotient.lift (fun p => mk ((-1 : ℤ) • p.1) p.2) (fun p q h => by
    apply Quotient.sound
    change q.2.1 • ((-1 : ℤ) • p.1) = p.2.1 • ((-1 : ℤ) • q.1)
    rw [smul_comm, smul_comm p.2.1]
    exact congrArg ((-1 : ℤ) • ·) h)

private instance : SMul ℚ (RatLoc M) where
  smul r := Quotient.lift
    (fun p => mk (r.num • p.1) ⟨(r.den : ℤ) * p.2.1,
      mul_ne_zero (Int.natCast_ne_zero.mpr r.den_nz) p.2.2⟩)
    (fun p q h => by
      apply Quotient.sound
      change ((r.den : ℤ) * q.2.1) • (r.num • p.1) = ((r.den : ℤ) * p.2.1) • (r.num • q.1)
      have h' : q.2.1 • p.1 = p.2.1 • q.1 := h
      calc ((r.den : ℤ) * q.2.1) • (r.num • p.1)
          = ((r.den : ℤ) * r.num) • (q.2.1 • p.1) := by simp only [smul_smul]; congr 1; ring
        _ = ((r.den : ℤ) * r.num) • (p.2.1 • q.1) := by rw [h']
        _ = ((r.den : ℤ) * p.2.1) • (r.num • q.1) := by simp only [smul_smul]; congr 1; ring)

private instance : AddCommGroup (RatLoc M) where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
    apply Quotient.sound
    change (p.2.1 * (q.2.1 * r.2.1)) • (r.2.1 • (q.2.1 • p.1 + p.2.1 • q.1) + (p.2.1 * q.2.1) • r.1) =
      (p.2.1 * q.2.1 * r.2.1) • ((q.2.1 * r.2.1) • p.1 + p.2.1 • (r.2.1 • q.1 + q.2.1 • r.1))
    simp only [smul_add, smul_smul]
    rw [add_assoc]
    congr 1
    · congr 1; ring
    · congr 1
      · congr 1; ring
      · congr 1; ring
  zero_add a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change p.2.1 • (p.2.1 • (0 : M) + (1 : ℤ) • p.1) = ((1 : ℤ) * p.2.1) • p.1
    simp
  add_zero a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change p.2.1 • ((1 : ℤ) • p.1 + p.2.1 • (0 : M)) = (p.2.1 * (1 : ℤ)) • p.1
    simp
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    apply Quotient.sound
    change (q.2.1 * p.2.1) • (q.2.1 • p.1 + p.2.1 • q.1) =
      (p.2.1 * q.2.1) • (p.2.1 • q.1 + q.2.1 • p.1)
    rw [mul_comm q.2.1 p.2.1, add_comm]
  neg_add_cancel a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change (1 : ℤ) • (p.2.1 • ((-1 : ℤ) • p.1) + p.2.1 • p.1) = (p.2.1 * p.2.1) • (0 : M)
    simp only [smul_zero, smul_smul, ← add_smul]
    have h0 : p.2.1 * (-1 : ℤ) + p.2.1 = 0 := by ring
    rw [h0, mul_zero, zero_smul]
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma smul_mk (r : ℚ) (x : M) (d : {d : ℤ // d ≠ 0}) :
    r • mk x d = mk (r.num • x) ⟨(r.den : ℤ) * d.1,
      mul_ne_zero (Int.natCast_ne_zero.mpr r.den_nz) d.2⟩ := rfl

private lemma rat_mul_eq (r s : ℚ) :
    (r * s).num * ((r.den : ℤ) * (s.den : ℤ)) = r.num * s.num * ((r * s).den : ℤ) := by
  have h : (((r * s).num : ℚ) / ((r * s).den : ℚ)) =
      ((r.num : ℚ) / (r.den : ℚ)) * ((s.num : ℚ) / (s.den : ℚ)) := by
    simp [Rat.num_div_den]
  have hd1 : ((r * s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r * s).den_nz
  have hd2 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hd3 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hq : ((r * s).num : ℚ) * ((r.den : ℚ) * (s.den : ℚ)) =
      (r.num : ℚ) * (s.num : ℚ) * ((r * s).den : ℚ) := by
    field_simp at h
    linarith
  exact_mod_cast hq

private lemma rat_add_eq (r s : ℚ) :
    (r + s).num * ((r.den : ℤ) * (s.den : ℤ)) =
      (r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) * ((r + s).den : ℤ) := by
  have h : (((r + s).num : ℚ) / ((r + s).den : ℚ)) =
      ((r.num : ℚ) / (r.den : ℚ)) + ((s.num : ℚ) / (s.den : ℚ)) := by
    simp [Rat.num_div_den]
  have hd1 : ((r + s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r + s).den_nz
  have hd2 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hd3 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hq : ((r + s).num : ℚ) * ((r.den : ℚ) * (s.den : ℚ)) =
      ((r.num : ℚ) * (s.den : ℚ) + (s.num : ℚ) * (r.den : ℚ)) * ((r + s).den : ℚ) := by
    field_simp at h
    linarith
  exact_mod_cast hq

private instance : Module ℚ (RatLoc M) where
  one_smul a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change p.2.1 • ((1 : ℚ).num • p.1) = (((1 : ℚ).den : ℤ) * p.2.1) • p.1
    simp
  mul_smul r s a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change ((r.den : ℤ) * ((s.den : ℤ) * p.2.1)) • ((r * s).num • p.1) =
      (((r * s).den : ℤ) * p.2.1) • (r.num • (s.num • p.1))
    simp only [smul_smul]
    congr 1
    have h := rat_mul_eq r s
    calc ((r.den : ℤ) * ((s.den : ℤ) * p.2.1)) * (r * s).num
        = ((r * s).num * ((r.den : ℤ) * (s.den : ℤ))) * p.2.1 := by ring
      _ = (r.num * s.num * ((r * s).den : ℤ)) * p.2.1 := by rw [h]
      _ = ((r * s).den : ℤ) * p.2.1 * (r.num * s.num) := by ring
  smul_zero r := by
    apply Quotient.sound
    change (1 : ℤ) • (r.num • (0 : M)) = ((r.den : ℤ) * 1) • (0 : M)
    simp
  smul_add r a b := by
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    apply Quotient.sound
    change (((r.den : ℤ) * p.2.1) * ((r.den : ℤ) * q.2.1)) •
        (r.num • (q.2.1 • p.1 + p.2.1 • q.1)) =
      ((r.den : ℤ) * (p.2.1 * q.2.1)) •
        (((r.den : ℤ) * q.2.1) • (r.num • p.1) + ((r.den : ℤ) * p.2.1) • (r.num • q.1))
    simp only [smul_add, smul_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  add_smul r s a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change (((r.den : ℤ) * p.2.1) * ((s.den : ℤ) * p.2.1)) • ((r + s).num • p.1) =
      (((r + s).den : ℤ) * p.2.1) •
        (((s.den : ℤ) * p.2.1) • (r.num • p.1) + ((r.den : ℤ) * p.2.1) • (s.num • p.1))
    simp only [smul_smul, ← add_smul]
    congr 1
    have h := rat_add_eq r s
    calc ((r.den : ℤ) * p.2.1 * ((s.den : ℤ) * p.2.1)) * (r + s).num
        = ((r + s).num * ((r.den : ℤ) * (s.den : ℤ))) * (p.2.1 * p.2.1) := by ring
      _ = ((r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) * ((r + s).den : ℤ)) * (p.2.1 * p.2.1) := by rw [h]
      _ = ((r + s).den : ℤ) * p.2.1 * ((s.den : ℤ) * p.2.1 * r.num + (r.den : ℤ) * p.2.1 * s.num) := by ring
  zero_smul a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change (1 : ℤ) • ((0 : ℚ).num • p.1) = (((0 : ℚ).den : ℤ) * p.2.1) • (0 : M)
    simp

private def embed (M : Type*) [AddCommMonoid M] [Module ℤ M] [Module.IsTorsionFree ℤ M] :
    M →ₗ[ℤ] RatLoc M where
  toFun x := mk x ⟨1, one_ne_zero⟩
  map_add' x y := by
    apply Quotient.sound
    change ((1 : ℤ) * 1) • (x + y) = (1 : ℤ) • ((1 : ℤ) • x + (1 : ℤ) • y)
    simp
  map_smul' c x := by
    change mk (c • x) ⟨1, one_ne_zero⟩ = c • mk x ⟨1, one_ne_zero⟩
    have hzc : c • mk x ⟨1, one_ne_zero⟩ = (c : ℚ) • mk x ⟨1, one_ne_zero⟩ := by
      have h1 : (c : ℚ) • mk x ⟨1, one_ne_zero⟩ = ((c : ℤ) : ℚ) • mk x ⟨1, one_ne_zero⟩ := rfl
      rw [h1, Int.cast_smul_eq_zsmul]
    rw [hzc, smul_mk]
    apply Quotient.sound
    change (((c : ℚ).den : ℤ) * 1) • (c • x) = (1 : ℤ) • ((c : ℚ).num • x)
    simp

private lemma embed_injective : Function.Injective (embed M) := by
  intro x y h
  have h' : (1 : ℤ) • x = (1 : ℤ) • y := (mk_eq_mk).mp h
  simpa using h'

private lemma smul_int_eq (c : ℤ) (a : RatLoc M) : c • a = (c : ℚ) • a := by
  rw [Int.cast_smul_eq_zsmul]

private lemma exists_int_smul_embed (a : RatLoc M) :
    ∃ (d : ℤ), d ≠ 0 ∧ ∃ x : M, (d : ℚ) • a = embed M x := by
  refine Quotient.inductionOn a (fun p => ?_)
  refine ⟨p.2.1, p.2.2, p.1, ?_⟩
  change (p.2.1 : ℚ) • mk p.1 p.2 = embed M p.1
  rw [smul_mk]
  apply Quotient.sound
  change (1 : ℤ) • ((p.2.1 : ℚ).num • p.1) = (((p.2.1 : ℚ).den : ℤ) * p.2.1) • p.1
  simp

private lemma linearIndependent_embed {ι : Type*} {e : ι → M} (he : LinearIndependent ℤ e) :
    LinearIndependent ℚ (fun i => embed M (e i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  let D : ℤ := ∏ j ∈ s, (g j).den
  have hD_smul : (D : ℚ) • (∑ j ∈ s, g j • embed M (e j)) = 0 := by
    rw [hg, smul_zero]
  rw [Finset.smul_sum] at hD_smul
  have hterm : ∀ j ∈ s, (D : ℚ) • (g j • embed M (e j)) =
      embed M (((g j).num * ∏ k ∈ s.erase j, ((g k).den : ℤ)) • e j) := by
    intro j hj
    rw [smul_smul]
    have hDsplit : D = ((g j).den : ℤ) * ∏ k ∈ s.erase j, ((g k).den : ℤ) :=
      (Finset.mul_prod_erase s (fun k => ((g k).den : ℤ)) hj).symm
    have hq : (D : ℚ) * g j = (((g j).num * ∏ k ∈ s.erase j, ((g k).den : ℤ)) : ℤ) := by
      have hdz : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g j).den_nz
      have hmul : ((g j).den : ℚ) * g j = (g j).num := by
        conv_lhs => arg 2; rw [← Rat.num_div_den (g j)]
        exact mul_div_cancel₀ _ hdz
      rw [hDsplit]
      push_cast
      calc (((g j).den : ℚ) * ∏ k ∈ s.erase j, ((g k).den : ℚ)) * g j
          = (((g j).den : ℚ) * g j) * ∏ k ∈ s.erase j, ((g k).den : ℚ) := by ring
        _ = ((g j).num : ℚ) * ∏ k ∈ s.erase j, ((g k).den : ℚ) := by rw [hmul]
    rw [hq, Int.cast_smul_eq_zsmul, map_smul]
  rw [Finset.sum_congr rfl hterm, ← map_sum] at hD_smul
  have hsum0 : ∑ j ∈ s, ((g j).num * ∏ k ∈ s.erase j, ((g k).den : ℤ)) • e j = 0 :=
    embed_injective (by simpa using hD_smul)
  let cf : ι →₀ ℤ :=
    Finsupp.onFinset s
      (fun j => if j ∈ s then (g j).num * ∏ k ∈ s.erase j, ((g k).den : ℤ) else 0)
      (fun j hj => by by_contra hns; simp [hns] at hj)
  have hsupp : Finsupp.linearCombination ℤ e cf = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_subset Finsupp.support_onFinset_subset (fun j _ hj => by
      rw [Finsupp.notMem_support_iff] at hj
      change cf j = 0 at hj
      rw [hj, zero_smul])]
    have hcongr : ∑ j ∈ s, cf j • e j =
        ∑ j ∈ s, ((g j).num * ∏ k ∈ s.erase j, ((g k).den : ℤ)) • e j :=
      Finset.sum_congr rfl (fun j hj => by simp [cf, hj])
    rw [hcongr, hsum0]
  have hcoeff0 : cf = 0 := he (by rw [hsupp, map_zero])
  have hcoeff : (g i).num * ∏ k ∈ s.erase i, ((g k).den : ℤ) = 0 := by
    have := Finsupp.ext_iff.mp hcoeff0 i
    simpa [cf, hi] using this
  have hprod_ne : (∏ k ∈ s.erase i, ((g k).den : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => Int.natCast_ne_zero.mpr (g k).den_nz)
  have hnum0 : (g i).num = 0 := by
    rcases mul_eq_zero.mp hcoeff with h | h
    · exact h
    · exact absurd h hprod_ne
  exact Rat.num_eq_zero.mp hnum0

private lemma exists_dual_rat_functionals {r : ℕ} {e : Fin r → M} (he : LinearIndependent ℤ e) :
    ∃ α : Fin r → (M →ₗ[ℤ] ℚ), ∀ i j : Fin r, α i (e j) = if i = j then 1 else 0 := by
  have hli : LinearIndependent ℚ (fun i => embed M (e i)) := linearIndependent_embed he
  let f : (Fin r → ℚ) →ₗ[ℚ] RatLoc M :=
    Fintype.linearCombination ℚ (fun i => embed M (e i))
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact (Fintype.linearIndependent_iff.mp hli |> fun h => by
      rw [Submodule.eq_bot_iff]
      intro v hv
      ext i
      exact h v (by simpa [f, Fintype.linearCombination_apply] using hv) i)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfinj)
  refine ⟨fun i => (LinearMap.proj i ∘ₗ g).restrictScalars ℤ ∘ₗ embed M, ?_⟩
  intro i j
  change (g (embed M (e j))) i = if i = j then 1 else 0
  have hfe : f (Pi.single j (1 : ℚ)) = embed M (e j) := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  have hge : g (embed M (e j)) = Pi.single j (1 : ℚ) := by
    rw [← hfe]
    exact LinearMap.congr_fun hg (Pi.single j (1 : ℚ))
  rw [hge, Pi.single_apply]

private lemma exists_rat_spanning_family :
    ∃ (ι : Type u) (e : ι → M),
      LinearIndependent ℤ e ∧
      ∀ x : M, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ Submodule.span ℤ (Set.range e) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ (RatLoc M)
  let ι := Module.Basis.ofVectorSpaceIndex ℚ (RatLoc M)
  have hex : ∀ i : ι, ∃ d : ℤ, d ≠ 0 ∧ ∃ x : M, (d : ℚ) • b i = embed M x :=
    fun i => exists_int_smul_embed (b i)
  choose d hd e he using hex
  refine ⟨ι, e, ?_, ?_⟩
  · intro c₁ c₂ hc
    ext i
    have h1 : embed M (Finsupp.linearCombination ℤ e c₁) =
        embed M (Finsupp.linearCombination ℤ e c₂) := congrArg (embed M) hc
    have hsum1 : embed M (Finsupp.linearCombination ℤ e c₁) =
        ∑ j ∈ c₁.support ∪ c₂.support, ((c₁ j : ℚ) * (d j : ℚ)) • b j := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      have hterm : ∀ j, embed M (c₁ j • e j) = ((c₁ j : ℚ) * (d j : ℚ)) • b j := fun j => by
        rw [map_smul, ← he j, smul_int_eq, smul_smul]
      simp_rw [hterm]
      exact Finset.sum_subset Finset.subset_union_left (fun j _ hj => by
        rw [Finsupp.notMem_support_iff] at hj; simp [hj])
    have hsum2 : embed M (Finsupp.linearCombination ℤ e c₂) =
        ∑ j ∈ c₁.support ∪ c₂.support, ((c₂ j : ℚ) * (d j : ℚ)) • b j := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      have hterm : ∀ j, embed M (c₂ j • e j) = ((c₂ j : ℚ) * (d j : ℚ)) • b j := fun j => by
        rw [map_smul, ← he j, smul_int_eq, smul_smul]
      simp_rw [hterm]
      exact Finset.sum_subset Finset.subset_union_right (fun j _ hj => by
        rw [Finsupp.notMem_support_iff] at hj; simp [hj])
    rw [hsum1, hsum2] at h1
    have hsub0 : ∑ j ∈ c₁.support ∪ c₂.support,
        (((c₁ j : ℚ) - (c₂ j : ℚ)) * (d j : ℚ)) • b j = 0 := by
      have : ∑ j ∈ c₁.support ∪ c₂.support,
          (((c₁ j : ℚ) - (c₂ j : ℚ)) * (d j : ℚ)) • b j =
          (∑ j ∈ c₁.support ∪ c₂.support, ((c₁ j : ℚ) * (d j : ℚ)) • b j) -
          (∑ j ∈ c₁.support ∪ c₂.support, ((c₂ j : ℚ) * (d j : ℚ)) • b j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [sub_mul, sub_smul]
      rw [this, h1, sub_self]
    by_cases hi : i ∈ c₁.support ∪ c₂.support
    · have hcoeff := (linearIndependent_iff'.mp b.linearIndependent) (c₁.support ∪ c₂.support) _ hsub0 i hi
      have hdi : (d i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hd i)
      have hci : (c₁ i : ℚ) - (c₂ i : ℚ) = 0 := (mul_eq_zero.mp hcoeff).resolve_right hdi
      exact Int.cast_injective (sub_eq_zero.mp hci)
    · have hi1 : i ∉ c₁.support := fun h => hi (Finset.mem_union_left _ h)
      have hi2 : i ∉ c₂.support := fun h => hi (Finset.mem_union_right _ h)
      rw [Finsupp.notMem_support_iff.mp hi1, Finsupp.notMem_support_iff.mp hi2]
  · intro x
    let r := b.repr (embed M x)
    let s := r.support
    let D : ℤ := ∏ j ∈ s, ((r j).den : ℤ) * d j
    have hD_ne : D ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun j _ =>
        mul_ne_zero (Int.natCast_ne_zero.mpr (r j).den_nz) (hd j))
    refine ⟨D, hD_ne, ?_⟩
    have hrepr : embed M x = ∑ j ∈ s, r j • b j := by
      simpa [r, s, Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr (embed M x)).symm
    have hDx : embed M (D • x) =
        embed M (∑ j ∈ s, ((r j).num * ∏ k ∈ s.erase j, (((r k).den : ℤ) * d k)) • e j) := by
      rw [map_smul, smul_int_eq, hrepr, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [map_smul, smul_int_eq, ← he j, smul_smul, smul_smul]
      congr 1
      have hDsplit : D = (((r j).den : ℤ) * d j) * ∏ k ∈ s.erase j, (((r k).den : ℤ) * d k) :=
        (Finset.mul_prod_erase s (fun k => ((r k).den : ℤ) * d k) hj).symm
      have hdz : ((r j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r j).den_nz
      have hmul : ((r j).den : ℚ) * r j = (r j).num := by
        conv_lhs => arg 2; rw [← Rat.num_div_den (r j)]
        exact mul_div_cancel₀ _ hdz
      rw [hDsplit]
      push_cast
      calc ((((r j).den : ℚ) * (d j : ℚ)) * ∏ k ∈ s.erase j, (((r k).den : ℚ) * (d k : ℚ))) * r j
          = (((r j).den : ℚ) * r j) * ((d j : ℚ) * ∏ k ∈ s.erase j, (((r k).den : ℚ) * (d k : ℚ))) := by ring
        _ = ((r j).num : ℚ) * ((d j : ℚ) * ∏ k ∈ s.erase j, (((r k).den : ℚ) * (d k : ℚ))) := by rw [hmul]
        _ = (((r j).num : ℚ) * ∏ k ∈ s.erase j, (((r k).den : ℚ) * (d k : ℚ))) * (d j : ℚ) := by ring
    have hDx' : D • x = ∑ j ∈ s, ((r j).num * ∏ k ∈ s.erase j, (((r k).den : ℤ) * d k)) • e j :=
      embed_injective hDx
    rw [hDx']
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

end RatLoc

end RationalLocalization

section ConvolutionEngine

variable {H : Type*} [Semiring H] [HopfAlgebra ℤ H]

private noncomputable def conv (f g : H →ₗ[ℤ] ℚ) : H →ₗ[ℤ] ℚ :=
  ((LinearMap.mul' ℤ ℚ).comp (TensorProduct.map f g)).comp (Coalgebra.comul (R := ℤ))

private lemma conv_apply_of_comul (f g : H →ₗ[ℤ] ℚ) {x : H} {l : List (H × H)}
    (hl : Coalgebra.comul (R := ℤ) x = (l.map (fun p => p.1 ⊗ₜ[ℤ] p.2)).sum) :
    conv f g x = (l.map (fun p => f p.1 * g p.2)).sum := by
  simp only [conv, LinearMap.comp_apply, hl, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => by simp [LinearMap.mul'_apply])

private noncomputable def counitRat (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : H →ₗ[ℤ] ℚ :=
  (Algebra.linearMap ℤ ℚ).comp (Coalgebra.counit (R := ℤ))

private noncomputable def convList : List (H →ₗ[ℤ] ℚ) → (H →ₗ[ℤ] ℚ)
  | [] => counitRat H
  | f :: fs => conv f (convList fs)

private def splitLists {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: as =>
      (splitLists as).map (fun p => (a :: p.1, p.2)) ++
      (splitLists as).map (fun p => (p.1, a :: p.2))

private def pickOne {α : Type*} : List α → List (α × List α)
  | [] => []
  | a :: as => (a, as) :: (pickOne as).map (fun p => (p.1, a :: p.2))

private lemma splitLists_length {α : Type*} :
    ∀ (xs : List α) (p : List α × List α), p ∈ splitLists xs →
      p.1.length + p.2.length = xs.length
  | [], p, hp => by
      simp only [splitLists, List.mem_singleton] at hp
      subst hp; rfl
  | a :: as, p, hp => by
      simp only [splitLists, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have ih := splitLists_length as q hq
        simp; omega
      · have ih := splitLists_length as q hq
        simp; omega

private lemma splitLists_filter_len_one {α : Type*} :
    ∀ (xs : List α),
      (splitLists xs).filter (fun p => decide (p.1.length = 1)) =
        (pickOne xs).map (fun p => ([p.1], p.2))
  | [] => rfl
  | a :: as => by
      simp only [splitLists, pickOne, List.filter_append, List.map_cons, List.map_map]
      have h1 : List.filter (fun p : List α × List α => decide (p.1.length = 1))
          (List.map (fun p => (a :: p.1, p.2)) (splitLists as)) = [([a], as)] := by
        have hnil : ∀ (ys : List α),
            (splitLists ys).filter (fun p => decide (p.1.length = 0)) = [([], ys)] := by
          intro ys
          induction ys with
          | nil => rfl
          | cons b bs ih =>
            simp only [splitLists, List.filter_append]
            have hleft : List.filter (fun p : List α × List α => decide (p.1.length = 0))
                (List.map (fun p => (b :: p.1, p.2)) (splitLists bs)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp
              rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
              simp
            have hright : List.filter (fun p : List α × List α => decide (p.1.length = 0))
                (List.map (fun p => (p.1, b :: p.2)) (splitLists bs)) =
                List.map (fun p => (p.1, b :: p.2))
                  ((splitLists bs).filter (fun p => decide (p.1.length = 0))) := by
              rw [List.filter_map]; rfl
            rw [hleft, List.nil_append, hright, ih]
            rfl
        have hstep : List.filter (fun p : List α × List α => decide (p.1.length = 1))
            (List.map (fun p => (a :: p.1, p.2)) (splitLists as)) =
            List.map (fun p => (a :: p.1, p.2))
              ((splitLists as).filter (fun p => decide (p.1.length = 0))) := by
          rw [List.filter_map]
          congr 1
          apply List.filter_congr
          intro p _
          simp
        rw [hstep, hnil as]
        rfl
      have h2 : List.filter (fun p : List α × List α => decide (p.1.length = 1))
          (List.map (fun p => (p.1, a :: p.2)) (splitLists as)) =
          List.map (fun p => (p.1, a :: p.2))
            ((splitLists as).filter (fun p => decide (p.1.length = 1))) := by
        rw [List.filter_map]; rfl
      rw [h1, h2, splitLists_filter_len_one as, List.singleton_append, List.map_map]
      rfl

private lemma pickOne_perm {α : Type*} :
    ∀ {xs : List α} {a : α} {rest : List α}, (a, rest) ∈ pickOne xs → (a :: rest).Perm xs
  | [], _, _, h => by simp [pickOne] at h
  | b :: bs, a, rest, h => by
      simp only [pickOne, List.mem_cons, List.mem_map] at h
      rcases h with h | ⟨⟨a', r'⟩, hm, heq⟩
      · cases h; exact List.Perm.refl _
      · cases heq
        have ih := pickOne_perm hm
        exact (List.Perm.swap b a' r').trans (ih.cons b)

private lemma mem_pickOne_of_perm {α : Type*} :
    ∀ {xs ys : List α} {a : α}, (a :: xs).Perm ys →
      ∃ rest : List α, (a, rest) ∈ pickOne ys ∧ xs.Perm rest
  | xs, [], a, h => by
      have := h.length_eq
      simp at this
  | xs, b :: bs, a, h => by
      by_cases hab : a = b
      · subst hab
        refine ⟨bs, List.mem_cons_self .., (List.perm_cons a).mp h⟩
      · have ha_mem : a ∈ b :: bs := h.subset (List.mem_cons_self ..)
        have ha_bs : a ∈ bs := (List.mem_cons.mp ha_mem).resolve_left hab
        classical
        have h1 : (a :: (bs.erase a)).Perm bs := (List.perm_cons_erase ha_bs).symm
        obtain ⟨rest, hrest_mem, hrest_perm⟩ := mem_pickOne_of_perm h1
        refine ⟨b :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hrest_mem, rfl⟩), ?_⟩
        have h2 : (a :: xs).Perm (a :: b :: rest) :=
          h.trans (((h1.symm.trans (hrest_perm.cons a)).cons b).trans (List.Perm.swap a b rest))
        exact (List.perm_cons a).mp h2

private lemma comul_prod_primitives {α : Type*} (e : α → H) :
    ∀ (xs : List α), (∀ a ∈ xs, IsPrimitive H (e a)) →
      Coalgebra.comul (R := ℤ) (xs.map e).prod =
        ((splitLists xs).map (fun p => (p.1.map e).prod ⊗ₜ[ℤ] (p.2.map e).prod)).sum
  | [], _ => by
      simp [splitLists, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  | a :: as, hprim => by
      have ha : IsPrimitive H (e a) := hprim a (List.mem_cons_self ..)
      have has : ∀ b ∈ as, IsPrimitive H (e b) := fun b hb => hprim b (List.mem_cons_of_mem _ hb)
      have ih := comul_prod_primitives e as has
      simp only [List.map_cons, List.prod_cons, Bialgebra.comul_mul, ih]
      have ha' : CoalgebraStruct.comul (e a) = e a ⊗ₜ[ℤ] (1 : H) + (1 : H) ⊗ₜ[ℤ] e a := ha
      rw [ha', add_mul]
      have hmul_sum : ∀ (z : H ⊗[ℤ] H) (ls : List (H ⊗[ℤ] H)),
          z * ls.sum = (ls.map (fun w => z * w)).sum := by
        intro z ls
        induction ls with
        | nil => simp
        | cons w ws ihw => rw [List.sum_cons, mul_add, ihw, List.map_cons, List.sum_cons]
      rw [hmul_sum, hmul_sum, List.map_map, List.map_map]
      simp only [splitLists, List.map_append, List.sum_append, List.map_map]
      congr 1
      · exact congrArg List.sum (List.map_congr_left fun p _ => by
          simp [Algebra.TensorProduct.tmul_mul_tmul])
      · exact congrArg List.sum (List.map_congr_left fun p _ => by
          simp [Algebra.TensorProduct.tmul_mul_tmul])

private lemma convList_lt {α : Type*} (e : α → H) (αf : α → (H →ₗ[ℤ] ℚ))
    (he : ∀ a, IsPrimitive H (e a)) (h1 : ∀ a, αf a 1 = 0) :
    ∀ (xs ys : List α), ys.length < xs.length →
      convList (xs.map αf) (ys.map e).prod = 0
  | [], ys, hlt => by simp at hlt
  | a :: xs, ys, hlt => by
      simp only [List.map_cons, convList]
      have hcomul := comul_prod_primitives e ys (fun b _ => he b)
      have hcomul' : Coalgebra.comul (R := ℤ) (ys.map e).prod =
          (((splitLists ys).map (fun p => ((p.1.map e).prod, (p.2.map e).prod))).map
            (fun p : H × H => p.1 ⊗ₜ[ℤ] p.2)).sum := by
        rw [List.map_map]; exact hcomul
      rw [conv_apply_of_comul (αf a) (convList (xs.map αf)) hcomul']
      apply List.sum_eq_zero
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
      have hlen := splitLists_length ys r hr
      by_cases hr1 : r.1.length = 0
      · have hr1_nil : r.1 = [] := List.eq_nil_of_length_eq_zero hr1
        simp [hr1_nil, h1 a]
      · have hr2_lt : r.2.length < xs.length := by
          simp only [List.length_cons] at hlt; omega
        have hih := convList_lt e αf he h1 xs r.2 hr2_lt
        simp [hih]

private lemma list_sum_filter_eq {α : Type*} (l : List α) (P : α → Bool) (f : α → ℚ)
    (hzero : ∀ x ∈ l, P x = false → f x = 0) :
    (l.map f).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ih' := ih (fun x hx => hzero x (List.mem_cons_of_mem _ hx))
    cases hPa : P a
    · simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, hzero a (List.mem_cons_self ..) hPa, zero_add, ih']
    · simp only [List.filter_cons, hPa, ↓reduceIte, List.map_cons, List.sum_cons, ih']

private lemma convList_cons_eq_pickOne {α : Type*} (e : α → H) (αf : α → (H →ₗ[ℤ] ℚ))
    (he : ∀ a, IsPrimitive H (e a)) (h1 : ∀ a, αf a 1 = 0)
    (a : α) (xs ys : List α) (hlen : ys.length = xs.length + 1) :
    convList ((a :: xs).map αf) (ys.map e).prod =
      ((pickOne ys).map (fun p => αf a (e p.1) * convList (xs.map αf) (p.2.map e).prod)).sum := by
  simp only [List.map_cons, convList]
  have hcomul := comul_prod_primitives e ys (fun b _ => he b)
  have hcomul' : Coalgebra.comul (R := ℤ) (ys.map e).prod =
      (((splitLists ys).map (fun p => ((p.1.map e).prod, (p.2.map e).prod))).map
        (fun p : H × H => p.1 ⊗ₜ[ℤ] p.2)).sum := by
    rw [List.map_map]; exact hcomul
  rw [conv_apply_of_comul (αf a) (convList (xs.map αf)) hcomul', List.map_map]
  have hfilt := list_sum_filter_eq (splitLists ys) (fun p => decide (p.1.length = 1))
    (fun p => αf a (p.1.map e).prod * convList (xs.map αf) (p.2.map e).prod)
    (fun p hp hne => by
      have hp_len := splitLists_length ys p hp
      have hne1 : p.1.length ≠ 1 := by simpa using hne
      by_cases h0 : p.1.length = 0
      · have hnil : p.1 = [] := List.eq_nil_of_length_eq_zero h0
        simp [hnil, h1 a]
      · have hlt : p.2.length < xs.length := by omega
        rw [convList_lt e αf he h1 xs p.2 hlt, mul_zero])
  change ((splitLists ys).map
      (fun p => αf a (p.1.map e).prod * convList (xs.map αf) (p.2.map e).prod)).sum = _
  rw [hfilt, splitLists_filter_len_one ys, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => by simp)

private lemma list_sum_nonneg (l : List ℚ) (h : ∀ q ∈ l, 0 ≤ q) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma list_sum_pos_of_mem (l : List ℚ) (hnonneg : ∀ q ∈ l, 0 ≤ q)
    {q₀ : ℚ} (hq₀ : q₀ ∈ l) (hpos : 0 < q₀) : 0 < l.sum := by
  induction l with
  | nil => simp at hq₀
  | cons a as ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hq₀ with rfl | hmem
    · have hrest : 0 ≤ as.sum := list_sum_nonneg as (fun q hq => hnonneg q (List.mem_cons_of_mem _ hq))
      linarith
    · have ha : 0 ≤ a := hnonneg a (List.mem_cons_self ..)
      have hrest : 0 < as.sum := ih (fun q hq => hnonneg q (List.mem_cons_of_mem _ hq)) hmem
      linarith

private lemma convList_perm_dichotomy {α : Type*} [DecidableEq α]
    (e : α → H) (αf : α → (H →ₗ[ℤ] ℚ))
    (he : ∀ a, IsPrimitive H (e a)) (h1 : ∀ a, αf a 1 = 0)
    (hdual : ∀ i j, αf i (e j) = if i = j then 1 else 0) :
    ∀ (xs ys : List α), ys.length = xs.length →
      0 ≤ convList (xs.map αf) (ys.map e).prod ∧
      (¬ xs.Perm ys → convList (xs.map αf) (ys.map e).prod = 0) ∧
      (xs.Perm ys → 0 < convList (xs.map αf) (ys.map e).prod)
  | [], ys, hlen => by
      have hnil : ys = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      have hval : convList ([] : List (H →ₗ[ℤ] ℚ)) (1 : H) = 1 := by
        simp [convList, counitRat, Bialgebra.counit_one]
      simp [hval]
  | a :: xs, ys, hlen => by
      rw [convList_cons_eq_pickOne e αf he h1 a xs ys hlen]
      have hterm_nonneg : ∀ p ∈ pickOne ys,
          0 ≤ αf a (e p.1) * convList (xs.map αf) (p.2.map e).prod := by
        intro p hp
        have hperm := pickOne_perm hp
        have hplen : p.2.length = xs.length := by
          have := hperm.length_eq; simp at this hlen; omega
        have hih := (convList_perm_dichotomy e αf he h1 hdual xs p.2 hplen).1
        rw [hdual a p.1]
        by_cases h : a = p.1
        · simp [h, hih]
        · simp [h]
      refine ⟨list_sum_nonneg _ (by
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        exact hterm_nonneg p hp), ?_, ?_⟩
      · intro hnotperm
        apply List.sum_eq_zero
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        rw [hdual a p.1]
        by_cases h : a = p.1
        · subst h
          have hperm := pickOne_perm hp
          have hplen : p.2.length = xs.length := by
            have := hperm.length_eq; simp at this hlen; omega
          have hnp : ¬ xs.Perm p.2 := fun hxp => hnotperm ((hxp.cons p.1).trans hperm)
          rw [if_pos rfl, one_mul, (convList_perm_dichotomy e αf he h1 hdual xs p.2 hplen).2.1 hnp]
        · simp [h]
      · intro hperm
        obtain ⟨rest, hrest_mem, hrest_perm⟩ := mem_pickOne_of_perm hperm
        have hplen : rest.length = xs.length := hrest_perm.length_eq.symm
        have hpos : 0 < αf a (e a) * convList (xs.map αf) (rest.map e).prod := by
          rw [hdual a a, if_pos rfl, one_mul]
          exact (convList_perm_dichotomy e αf he h1 hdual xs rest hplen).2.2 hrest_perm
        exact list_sum_pos_of_mem _
          (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hterm_nonneg p hp)
          (List.mem_map.mpr ⟨(a, rest), hrest_mem, rfl⟩)
          hpos

private lemma ordered_monomials_linearIndependent [Module.IsTorsionFree ℤ H]
    {ι : Type*} [LinearOrder ι] (e : ι → H)
    (he_prim : ∀ i, IsPrimitive H (e i)) (he_li : LinearIndependent ℤ e)
    (s : Finset (List ι)) (hs : ∀ l ∈ s, l.Pairwise (· ≤ ·))
    (c : List ι → ℤ)
    (hsum : ∑ l ∈ s, c l • (l.map e).prod = 0) :
    ∀ l ∈ s, c l = 0 := by
  by_contra hne
  push Not at hne
  let t : Finset (List ι) := s.filter (fun l => c l ≠ 0)
  have ht_ne : t.Nonempty := by
    rcases hne with ⟨l, hl, hcl⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨hl, hcl⟩⟩
  obtain ⟨lmax, hlmax_mem, hlmax_le⟩ := t.exists_max_image List.length ht_ne
  have hlmax_s : lmax ∈ s := (Finset.mem_filter.mp hlmax_mem).1
  have hlmax_c : c lmax ≠ 0 := (Finset.mem_filter.mp hlmax_mem).2
  let idxSet : Finset ι := s.biUnion List.toFinset
  let equiv : Fin idxSet.card ≃ idxSet := idxSet.equivFin.symm
  let eFin : Fin idxSet.card → H := fun k => e (equiv k).1
  have heFin_li : LinearIndependent ℤ eFin := by
    have hinj : Function.Injective (fun k : Fin idxSet.card => (equiv k).1) :=
      Subtype.val_injective.comp equiv.injective
    exact he_li.comp (fun k => (equiv k).1) hinj
  obtain ⟨α₀, hα₀⟩ := RatLoc.exists_dual_rat_functionals heFin_li
  let α : Fin idxSet.card → (H →ₗ[ℤ] ℚ) :=
    fun k => α₀ k - (α₀ k 1) • counitRat H
  have hα1 : ∀ k, α k 1 = 0 := by
    intro k
    simp [α, counitRat, Bialgebra.counit_one]
  have hαdual : ∀ i j, α i (eFin j) = if i = j then 1 else 0 := by
    intro i j
    have hc0 : counitRat H (eFin j) = 0 := by
      change (Coalgebra.counit (R := ℤ) (eFin j) : ℚ) = 0
      rw [counit_eq_zero_of_isPrimitive (he_prim (equiv j).1)]
      rfl
    simp [α, hc0, hα₀ i j]
  have hlift : ∀ l ∈ s, ∃ l' : List (Fin idxSet.card),
      l'.map (fun k => (equiv k).1) = l := by
    intro l hl
    have hsub : ∀ x ∈ l, x ∈ idxSet := fun x hx =>
      Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hx⟩
    clear hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a as ih =>
      obtain ⟨as', has'⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      refine ⟨equiv.symm ⟨a, hsub a (List.mem_cons_self ..)⟩ :: as', ?_⟩
      simp [has']
  obtain ⟨lmax', hlmax'⟩ := hlift lmax hlmax_s
  let F : H →ₗ[ℤ] ℚ := convList (lmax'.map α)
  have hF0 : F (∑ l ∈ s, c l • (l.map e).prod) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at hF0
  have hterm_zero : ∀ l ∈ s, l ≠ lmax → F (c l • (l.map e).prod) = 0 := by
    intro l hl hne_l
    by_cases hcl : c l = 0
    · simp [hcl]
    · have hl_t : l ∈ t := Finset.mem_filter.mpr ⟨hl, hcl⟩
      have hlen_le : l.length ≤ lmax.length := hlmax_le l hl_t
      obtain ⟨l', hl'⟩ := hlift l hl
      have hprod_eq : (l.map e).prod = (l'.map eFin).prod := by
        rw [← hl', List.map_map]; rfl
      have hl'_len : l'.length = l.length := by rw [← hl', List.length_map]
      have hlmax'_len : lmax'.length = lmax.length := by rw [← hlmax', List.length_map]
      rw [map_smul, hprod_eq]
      by_cases hlt : l.length < lmax.length
      · rw [convList_lt eFin α (fun k => he_prim (equiv k).1) hα1 lmax' l' (by omega), smul_zero]
      · have heq_len : l'.length = lmax'.length := by omega
        have hnotperm : ¬ lmax'.Perm l' := by
          intro hperm
          have hperm_orig : lmax.Perm l := by
            rw [← hlmax', ← hl']
            exact hperm.map _
          exact hne_l (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
            (hs lmax hlmax_s) (hs l hl) hperm_orig).symm
        rw [(convList_perm_dichotomy eFin α (fun k => he_prim (equiv k).1) hα1 hαdual
          lmax' l' heq_len).2.1 hnotperm, smul_zero]
  rw [Finset.sum_eq_single lmax hterm_zero (fun h => absurd hlmax_s h)] at hF0
  have hprod_max : (lmax.map e).prod = (lmax'.map eFin).prod := by
    rw [← hlmax', List.map_map]; rfl
  rw [map_smul, hprod_max] at hF0
  have hpos : 0 < F (lmax'.map eFin).prod :=
    (convList_perm_dichotomy eFin α (fun k => he_prim (equiv k).1) hα1 hαdual
      lmax' lmax' rfl).2.2 (List.Perm.refl _)
  have hc_rat : (c lmax : ℚ) * F (lmax'.map eFin).prod = 0 := by
    simpa [zsmul_eq_mul] using hF0
  have hc_zero : (c lmax : ℚ) = 0 := (mul_eq_zero.mp hc_rat).resolve_right (ne_of_gt hpos)
  exact hlmax_c (Int.cast_eq_zero.mp hc_zero)

end ConvolutionEngine

section PBWSpanning

private lemma ι_map_smul {L : Type*} [LieRing L] [LieAlgebra ℤ L]
    {instM : Module ℤ L} {instU : Module ℤ (UniversalEnvelopingAlgebra ℤ L)}
    (c : ℤ) (x : L) :
    UniversalEnvelopingAlgebra.ι ℤ (@HSMul.hSMul ℤ L L (@instHSMul ℤ L instM.toSMul) c x) =
      @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ instU.toSMul) c (UniversalEnvelopingAlgebra.ι ℤ x) := by
  have hnegM : @HSMul.hSMul ℤ L L (@instHSMul ℤ L instM.toSMul) (-1 : ℤ) x = -x := by
    apply eq_neg_of_add_eq_zero_left
    have h := instM.add_smul (-1 : ℤ) 1 x
    rw [neg_add_cancel, instM.zero_smul, instM.one_smul] at h
    exact h.symm
  have hnegU : @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ instU.toSMul) (-1 : ℤ)
      (UniversalEnvelopingAlgebra.ι ℤ x) = -(UniversalEnvelopingAlgebra.ι ℤ x) := by
    apply eq_neg_of_add_eq_zero_left
    have h := instU.add_smul (-1 : ℤ) 1 (UniversalEnvelopingAlgebra.ι ℤ x)
    rw [neg_add_cancel, instU.zero_smul, instU.one_smul] at h
    exact h.symm
  induction c using Int.induction_on with
  | zero =>
    rw [instM.zero_smul, map_zero, instU.zero_smul]
  | succ n ih =>
    rw [instM.add_smul, instM.one_smul, map_add, ih, instU.add_smul, instU.one_smul]
  | pred n ih =>
    rw [sub_eq_add_neg, instM.add_smul, hnegM, map_add, map_neg, ih,
      instU.add_smul, hnegU]

variable {L : Type*} [LieRing L] [LieAlgebra ℤ L]

private noncomputable def ordMon {ι : Type*} (e : ι → L) (l : List ι) :
    UniversalEnvelopingAlgebra ℤ L :=
  (l.map (fun i => UniversalEnvelopingAlgebra.ι ℤ (e i))).prod

private def insertSorted {ι : Type*} [LinearOrder ι] (a : ι) : List ι → List ι
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSorted a bs

private lemma insertSorted_length {ι : Type*} [LinearOrder ι] (a : ι) :
    ∀ l : List ι, (insertSorted a l).length = l.length + 1
  | [] => rfl
  | b :: bs => by
      simp only [insertSorted]
      split_ifs
      · rfl
      · simp [insertSorted_length a bs]

private lemma insertSorted_pairwise {ι : Type*} [LinearOrder ι] (a : ι) :
    ∀ {l : List ι}, l.Pairwise (· ≤ ·) → (insertSorted a l).Pairwise (· ≤ ·)
  | [], _ => by simp [insertSorted]
  | b :: bs, h => by
      simp only [insertSorted]
      split_ifs with hab
      · rw [List.pairwise_cons] at h ⊢
        refine ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hab
        · exact le_trans hab (h.1 x hx')
      · rw [List.pairwise_cons] at h ⊢
        refine ⟨fun x hx => ?_, insertSorted_pairwise a h.2⟩
        have hmem : ∀ {y : ι} {m : List ι}, y ∈ insertSorted a m → y = a ∨ y ∈ m := by
          intro y m hy
          induction m with
          | nil => simp [insertSorted] at hy; left; exact hy
          | cons c cs ihc =>
            simp only [insertSorted] at hy
            split_ifs at hy
            · rcases List.mem_cons.mp hy with rfl | hy'
              · left; rfl
              · right; exact hy'
            · rcases List.mem_cons.mp hy with rfl | hy'
              · right; exact List.mem_cons_self ..
              · rcases ihc hy' with rfl | hy''
                · left; rfl
                · right; exact List.mem_cons_of_mem _ hy''
        rcases hmem hx with rfl | hx'
        · exact le_of_not_ge hab
        · exact h.1 x hx'

private lemma ι_mul_commutator (x y : L) :
    UniversalEnvelopingAlgebra.ι ℤ x * UniversalEnvelopingAlgebra.ι ℤ y =
      UniversalEnvelopingAlgebra.ι ℤ y * UniversalEnvelopingAlgebra.ι ℤ x +
        UniversalEnvelopingAlgebra.ι ℤ ⁅x, y⁆ := by
  let _ : LieRing (UniversalEnvelopingAlgebra ℤ L) := LieRing.ofAssociativeRing
  have h := (UniversalEnvelopingAlgebra.ι ℤ (L := L)).map_lie x y
  change UniversalEnvelopingAlgebra.ι ℤ ⁅x, y⁆ =
    UniversalEnvelopingAlgebra.ι ℤ x * UniversalEnvelopingAlgebra.ι ℤ y -
      UniversalEnvelopingAlgebra.ι ℤ y * UniversalEnvelopingAlgebra.ι ℤ x at h
  rw [h, add_sub_cancel]

private noncomputable def filtSpan {ι : Type*} [LinearOrder ι] (e : ι → L) (k : ℕ) :
    Submodule ℤ (UniversalEnvelopingAlgebra ℤ L) :=
  Submodule.span ℤ {u | ∃ l : List ι, l.Pairwise (· ≤ ·) ∧ l.length ≤ k ∧ u = ordMon e l}

private lemma filtSpan_mono {ι : Type*} [LinearOrder ι] (e : ι → L) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    filtSpan e k₁ ≤ filtSpan e k₂ := by
  refine Submodule.span_mono ?_
  rintro u ⟨l, hp, hl, rfl⟩
  exact ⟨l, hp, le_trans hl h, rfl⟩

private lemma exists_smul_mul_filtSpan_free {ι : Type*} [LinearOrder ι] (e : ι → L)
    (hspan : ∀ x : L, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ Submodule.span ℤ (Set.range e)) :
    ∀ k : ℕ,
      (∀ (j : ι) (l : List ι), l.Pairwise (· ≤ ·) → l.length ≤ k →
        ∃ m : ℤ, m ≠ 0 ∧
          m • (UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e l -
            ordMon e (insertSorted j l)) ∈ filtSpan e k) ∧
      (∀ (j : ι) (u : UniversalEnvelopingAlgebra ℤ L), u ∈ filtSpan e k →
        ∃ m : ℤ, m ≠ 0 ∧
          m • (UniversalEnvelopingAlgebra.ι ℤ (e j) * u) ∈ filtSpan e (k + 1)) := by
  intro k
  induction k with
  | zero =>
    have hstep1 : ∀ (j : ι) (l : List ι), l.Pairwise (· ≤ ·) → l.length ≤ 0 →
        ∃ m : ℤ, m ≠ 0 ∧
          m • (UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e l -
            ordMon e (insertSorted j l)) ∈ filtSpan e 0 := by
      intro j l _ hlen
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      refine ⟨1, one_ne_zero, ?_⟩
      simp [ordMon, insertSorted]
    refine ⟨hstep1, ?_⟩
    intro j u hu
    refine Submodule.span_induction
      (p := fun u _ => ∃ m : ℤ, m ≠ 0 ∧
        m • (UniversalEnvelopingAlgebra.ι ℤ (e j) * u) ∈ filtSpan e 1)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨l, hp, hlen, rfl⟩
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]
      have : UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e [] = ordMon e [j] := by
        simp [ordMon]
      rw [this]
      exact Submodule.subset_span ⟨[j], by simp, by simp, rfl⟩
    · exact ⟨1, one_ne_zero, by simp⟩
    · rintro x y _ _ ⟨m₁, hm₁, h₁⟩ ⟨m₂, hm₂, h₂⟩
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ?_⟩
      rw [mul_add, smul_add]
      refine (filtSpan e 1).add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact (filtSpan e 1).smul_mem m₂ h₁
      · rw [mul_smul]; exact (filtSpan e 1).smul_mem m₁ h₂
    · rintro c x _ ⟨m, hm, hx⟩
      refine ⟨m, hm, ?_⟩
      rw [mul_smul_comm, smul_comm]
      exact (filtSpan e 1).smul_mem c hx
  | succ k ih =>
    have hstep1 : ∀ (j : ι) (l : List ι), l.Pairwise (· ≤ ·) → l.length ≤ k + 1 →
        ∃ m : ℤ, m ≠ 0 ∧
          m • (UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e l -
            ordMon e (insertSorted j l)) ∈ filtSpan e (k + 1) := by
      intro j l hp hlen
      cases l with
      | nil =>
        refine ⟨1, one_ne_zero, ?_⟩
        simp [ordMon, insertSorted]
      | cons i l' =>
        by_cases hji : j ≤ i
        · refine ⟨1, one_ne_zero, ?_⟩
          have heq : insertSorted j (i :: l') = j :: i :: l' := by simp [insertSorted, hji]
          rw [heq]
          have : UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e (i :: l') =
              ordMon e (j :: i :: l') := by simp [ordMon]
          rw [this, sub_self, smul_zero]
          exact (filtSpan e (k + 1)).zero_mem
        · have heq : insertSorted j (i :: l') = i :: insertSorted j l' := by
            simp [insertSorted, hji]
          rw [heq]
          have hpl' : l'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
          have hl'_len : l'.length ≤ k := by simp at hlen; omega
          obtain ⟨m₁, hm₁, h1⟩ := ih.1 j l' hpl' hl'_len
          obtain ⟨m₂, hm₂, h2⟩ := ih.2 i _ h1
          obtain ⟨d, hd, hbr⟩ := hspan ⁅e j, e i⁆
          have hbr_mul : ∃ m₃ : ℤ, m₃ ≠ 0 ∧
              m₃ • (UniversalEnvelopingAlgebra.ι ℤ (d • ⁅e j, e i⁆) * ordMon e l') ∈
                filtSpan e (k + 1) := by
            refine Submodule.span_induction
              (p := fun w _ => ∃ m₃ : ℤ, m₃ ≠ 0 ∧
                m₃ • (UniversalEnvelopingAlgebra.ι ℤ w * ordMon e l') ∈ filtSpan e (k + 1))
              ?_ ?_ ?_ ?_ hbr
            · rintro _ ⟨a, rfl⟩
              exact ih.2 a (ordMon e l') (Submodule.subset_span ⟨l', hpl', hl'_len, rfl⟩)
            · exact ⟨1, one_ne_zero, by simp⟩
            · rintro x y _ _ ⟨a₁, ha₁, hx⟩ ⟨a₂, ha₂, hy⟩
              refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, ?_⟩
              rw [map_add, add_mul, smul_add]
              refine (filtSpan e (k + 1)).add_mem ?_ ?_
              · rw [mul_comm, mul_smul]; exact (filtSpan e (k + 1)).smul_mem a₂ hx
              · rw [mul_smul]; exact (filtSpan e (k + 1)).smul_mem a₁ hy
            · rintro c x _ ⟨a, ha, hx⟩
              refine ⟨a, ha, ?_⟩
              rw [ι_map_smul, smul_mul_assoc, smul_comm]
              exact (filtSpan e (k + 1)).smul_mem c hx
          obtain ⟨m₃, hm₃, h3⟩ := hbr_mul
          refine ⟨(m₂ * m₁) * (m₃ * d), mul_ne_zero (mul_ne_zero hm₂ hm₁) (mul_ne_zero hm₃ hd), ?_⟩
          have hident : UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e (i :: l') -
              ordMon e (i :: insertSorted j l') =
              UniversalEnvelopingAlgebra.ι ℤ (e i) *
                (UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e l' -
                  ordMon e (insertSorted j l')) +
              UniversalEnvelopingAlgebra.ι ℤ ⁅e j, e i⁆ * ordMon e l' := by
            have h1' : ordMon e (i :: l') =
                UniversalEnvelopingAlgebra.ι ℤ (e i) * ordMon e l' := by simp [ordMon]
            have h2' : ordMon e (i :: insertSorted j l') =
                UniversalEnvelopingAlgebra.ι ℤ (e i) * ordMon e (insertSorted j l') := by
              simp [ordMon]
            rw [h1', h2', ← mul_assoc, ι_mul_commutator (e j) (e i), add_mul, mul_assoc,
              mul_sub]
            abel
          rw [hident, smul_add]
          refine (filtSpan e (k + 1)).add_mem ?_ ?_
          · have hA : ((m₂ * m₁) * (m₃ * d)) • (UniversalEnvelopingAlgebra.ι ℤ (e i) *
                (UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e l' -
                  ordMon e (insertSorted j l'))) =
                (m₃ * d) • (m₂ • (UniversalEnvelopingAlgebra.ι ℤ (e i) *
                  (m₁ • (UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e l' -
                    ordMon e (insertSorted j l'))))) := by
              rw [mul_smul_comm, ← mul_smul, ← mul_smul]; congr 1; ring
            rw [hA]
            exact (filtSpan e (k + 1)).smul_mem (m₃ * d) h2
          · have hB : ((m₂ * m₁) * (m₃ * d)) • (UniversalEnvelopingAlgebra.ι ℤ ⁅e j, e i⁆ *
                ordMon e l') =
                (m₂ * m₁) • (m₃ • (UniversalEnvelopingAlgebra.ι ℤ (d • ⁅e j, e i⁆) *
                  ordMon e l')) := by
              rw [ι_map_smul, smul_mul_assoc, ← mul_smul, ← mul_smul]
              congr 1; ring
            rw [hB]
            exact (filtSpan e (k + 1)).smul_mem (m₂ * m₁) h3
    refine ⟨hstep1, ?_⟩
    intro j u hu
    refine Submodule.span_induction
      (p := fun u _ => ∃ m : ℤ, m ≠ 0 ∧
        m • (UniversalEnvelopingAlgebra.ι ℤ (e j) * u) ∈ filtSpan e (k + 2))
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨l, hp, hlen, rfl⟩
      obtain ⟨m, hm, hdiff⟩ := hstep1 j l hp hlen
      refine ⟨m, hm, ?_⟩
      have hins : ordMon e (insertSorted j l) ∈ filtSpan e (k + 2) :=
        Submodule.subset_span ⟨insertSorted j l, insertSorted_pairwise j hp, by
          rw [insertSorted_length]; omega, rfl⟩
      have hdiff' : m • (UniversalEnvelopingAlgebra.ι ℤ (e j) * ordMon e l -
          ordMon e (insertSorted j l)) ∈ filtSpan e (k + 2) :=
        filtSpan_mono e (Nat.le_succ _) hdiff
      have hadd := (filtSpan e (k + 2)).add_mem hdiff' ((filtSpan e (k + 2)).smul_mem m hins)
      simpa [smul_sub] using hadd
    · exact ⟨1, one_ne_zero, by simp⟩
    · rintro x y _ _ ⟨m₁, hm₁, h₁⟩ ⟨m₂, hm₂, h₂⟩
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ?_⟩
      rw [mul_add, smul_add]
      refine (filtSpan e (k + 2)).add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact (filtSpan e (k + 2)).smul_mem m₂ h₁
      · rw [mul_smul]; exact (filtSpan e (k + 2)).smul_mem m₁ h₂
    · rintro c x _ ⟨m, hm, hx⟩
      refine ⟨m, hm, ?_⟩
      rw [mul_smul_comm, smul_comm]
      exact (filtSpan e (k + 2)).smul_mem c hx

private noncomputable def spanOrdered {ι : Type*} [LinearOrder ι] (e : ι → L) :
    Submodule ℤ (UniversalEnvelopingAlgebra ℤ L) :=
  Submodule.span ℤ {u | ∃ l : List ι, l.Pairwise (· ≤ ·) ∧ u = ordMon e l}

private lemma filtSpan_le_spanOrdered {ι : Type*} [LinearOrder ι] (e : ι → L) (k : ℕ) :
    filtSpan e k ≤ spanOrdered e := by
  refine Submodule.span_mono ?_
  rintro u ⟨l, hp, _, rfl⟩
  exact ⟨l, hp, rfl⟩

private lemma exists_smul_in_spanOrdered {ι : Type*} [LinearOrder ι] (e : ι → L)
    (hspan : ∀ x : L, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ Submodule.span ℤ (Set.range e)) :
    ∀ u : UniversalEnvelopingAlgebra ℤ L,
      ∃ n : ℤ, n ≠ 0 ∧ n • u ∈ spanOrdered e := by
  have hmul_ord : ∀ (l₁ : List ι) (v : UniversalEnvelopingAlgebra ℤ L),
      v ∈ spanOrdered e →
      ∃ n : ℤ, n ≠ 0 ∧ n • (ordMon e l₁ * v) ∈ spanOrdered e := by
    intro l₁
    induction l₁ with
    | nil =>
      intro v hv
      exact ⟨1, one_ne_zero, by simpa [ordMon] using hv⟩
    | cons a as ih =>
      intro v hv
      obtain ⟨n₁, hn₁, h1⟩ := ih v hv
      have hexk : ∀ w ∈ spanOrdered e, ∃ k : ℕ, w ∈ filtSpan e k := by
        intro w hw
        refine Submodule.span_induction (p := fun w _ => ∃ k : ℕ, w ∈ filtSpan e k)
          ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨l, hp, rfl⟩
          exact ⟨l.length, Submodule.subset_span ⟨l, hp, le_rfl, rfl⟩⟩
        · exact ⟨0, (filtSpan e 0).zero_mem⟩
        · rintro x y _ _ ⟨k₁, hx⟩ ⟨k₂, hy⟩
          exact ⟨max k₁ k₂, (filtSpan e (max k₁ k₂)).add_mem
            (filtSpan_mono e (le_max_left _ _) hx) (filtSpan_mono e (le_max_right _ _) hy)⟩
        · rintro c x _ ⟨k, hx⟩
          exact ⟨k, (filtSpan e k).smul_mem c hx⟩
      obtain ⟨k, hk⟩ := hexk _ h1
      obtain ⟨n₂, hn₂, h2⟩ := (exists_smul_mul_filtSpan_free e hspan k).2 a _ hk
      refine ⟨n₂ * n₁, mul_ne_zero hn₂ hn₁, ?_⟩
      have heq : (n₂ * n₁) • (ordMon e (a :: as) * v) =
          n₂ • (UniversalEnvelopingAlgebra.ι ℤ (e a) * (n₁ • (ordMon e as * v))) := by
        simp only [ordMon, List.map_cons, List.prod_cons, mul_assoc]
        rw [mul_smul_comm, ← mul_smul]
      rw [heq]
      exact filtSpan_le_spanOrdered e (k + 1) h2
  have hmul_span : ∀ u v : UniversalEnvelopingAlgebra ℤ L,
      u ∈ spanOrdered e → v ∈ spanOrdered e →
      ∃ n : ℤ, n ≠ 0 ∧ n • (u * v) ∈ spanOrdered e := by
    intro u v hu hv
    refine Submodule.span_induction
      (p := fun u _ => ∃ n : ℤ, n ≠ 0 ∧ n • (u * v) ∈ spanOrdered e)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨l, _, rfl⟩
      exact hmul_ord l v hv
    · exact ⟨1, one_ne_zero, by simp⟩
    · rintro x y _ _ ⟨n₁, hn₁, hx⟩ ⟨n₂, hn₂, hy⟩
      refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, ?_⟩
      rw [add_mul, smul_add]
      refine (spanOrdered e).add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact (spanOrdered e).smul_mem n₂ hx
      · rw [mul_smul]; exact (spanOrdered e).smul_mem n₁ hy
    · rintro c x _ ⟨n, hn, hx⟩
      refine ⟨n, hn, ?_⟩
      rw [smul_mul_assoc, smul_comm]
      exact (spanOrdered e).smul_mem c hx
  have hone : (1 : UniversalEnvelopingAlgebra ℤ L) ∈ spanOrdered e :=
    Submodule.subset_span ⟨[], by simp, by simp [ordMon]⟩
  let S : Subalgebra ℤ (UniversalEnvelopingAlgebra ℤ L) :=
    { carrier := {u | ∃ n : ℤ, n ≠ 0 ∧ n • u ∈ spanOrdered e}
      mul_mem' := by
        rintro a b ⟨n₁, hn₁, ha⟩ ⟨n₂, hn₂, hb⟩
        obtain ⟨n₃, hn₃, hab⟩ := hmul_span _ _ ha hb
        refine ⟨n₃ * (n₁ * n₂), mul_ne_zero hn₃ (mul_ne_zero hn₁ hn₂), ?_⟩
        have heq : (n₃ * (n₁ * n₂)) • (a * b) = n₃ • ((n₁ • a) * (n₂ • b)) := by
          rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← mul_smul]; congr 1; ring
        rw [heq]
        exact hab
      one_mem' := ⟨1, one_ne_zero, by simpa using hone⟩
      add_mem' := by
        rintro a b ⟨n₁, hn₁, ha⟩ ⟨n₂, hn₂, hb⟩
        refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, ?_⟩
        rw [smul_add]
        refine (spanOrdered e).add_mem ?_ ?_
        · rw [mul_comm, mul_smul]; exact (spanOrdered e).smul_mem n₂ ha
        · rw [mul_smul]; exact (spanOrdered e).smul_mem n₁ hb
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨1, one_ne_zero, by
        rw [one_smul, Algebra.algebraMap_eq_smul_one]
        exact (spanOrdered e).smul_mem c hone⟩ }
  have hι_mem : ∀ x : L, UniversalEnvelopingAlgebra.ι ℤ x ∈ S := by
    intro x
    obtain ⟨d, hd, hx⟩ := hspan x
    refine ⟨d, hd, ?_⟩
    rw [← ι_map_smul]
    refine Submodule.span_induction
      (p := fun w _ => UniversalEnvelopingAlgebra.ι ℤ w ∈ spanOrdered e)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨[i], by simp, by simp [ordMon]⟩
    · simp
    · intro x y _ _ hx' hy'
      rw [map_add]; exact (spanOrdered e).add_mem hx' hy'
    · intro c x _ hx'
      rw [ι_map_smul]; exact (spanOrdered e).smul_mem c hx'
  let _ : LieRing S := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ S := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing (UniversalEnvelopingAlgebra ℤ L) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ (UniversalEnvelopingAlgebra ℤ L) := LieAlgebra.ofAssociativeAlgebra
  let φS : L →ₗ⁅ℤ⁆ S :=
    { toFun := fun v => ⟨UniversalEnvelopingAlgebra.ι ℤ v, hι_mem v⟩
      map_add' := fun u v => Subtype.ext (map_add _ u v)
      map_smul' := fun c v => Subtype.ext (ι_map_smul c v)
      map_lie' := fun {u v} => Subtype.ext ((UniversalEnvelopingAlgebra.ι ℤ).map_lie u v) }
  let ΦS : UniversalEnvelopingAlgebra ℤ L →ₐ[ℤ] S := UniversalEnvelopingAlgebra.lift ℤ φS
  have hid : S.val.comp ΦS = AlgHom.id ℤ (UniversalEnvelopingAlgebra ℤ L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro v
    change (ΦS (UniversalEnvelopingAlgebra.ι ℤ v) : UniversalEnvelopingAlgebra ℤ L) =
      UniversalEnvelopingAlgebra.ι ℤ v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  intro u
  have hu : u = (ΦS u : UniversalEnvelopingAlgebra ℤ L) := by
    have := congrArg (fun f : UniversalEnvelopingAlgebra ℤ L →ₐ[ℤ] UniversalEnvelopingAlgebra ℤ L => f u) hid
    exact this.symm
  rw [hu]
  exact (ΦS u).2

private lemma spanOrdered_eq_top_of_basis {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℤ L) :
    spanOrdered b = ⊤ := by
  have hmul : ∀ k : ℕ,
      (∀ (j : ι) (l : List ι), l.Pairwise (· ≤ ·) → l.length ≤ k →
        UniversalEnvelopingAlgebra.ι ℤ (b j) * ordMon b l -
          ordMon b (insertSorted j l) ∈ filtSpan b k) ∧
      (∀ (j : ι) (u : UniversalEnvelopingAlgebra ℤ L), u ∈ filtSpan b k →
        UniversalEnvelopingAlgebra.ι ℤ (b j) * u ∈ filtSpan b (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j l _ hlen => ?_, fun j u hu => ?_⟩
      · have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil; simp [ordMon, insertSorted]
      · refine Submodule.span_induction
          (p := fun u _ => UniversalEnvelopingAlgebra.ι ℤ (b j) * u ∈ filtSpan b 1)
          ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨l, _, hlen, rfl⟩
          have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
          subst hnil
          have : UniversalEnvelopingAlgebra.ι ℤ (b j) * ordMon b [] = ordMon b [j] := by
            simp [ordMon]
          rw [this]
          exact Submodule.subset_span ⟨[j], by simp, by simp, rfl⟩
        · simp
        · intro x y _ _ hx hy; rw [mul_add]; exact (filtSpan b 1).add_mem hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact (filtSpan b 1).smul_mem c hx
    | succ k ih =>
      have hstep1 : ∀ (j : ι) (l : List ι), l.Pairwise (· ≤ ·) → l.length ≤ k + 1 →
          UniversalEnvelopingAlgebra.ι ℤ (b j) * ordMon b l -
            ordMon b (insertSorted j l) ∈ filtSpan b (k + 1) := by
        intro j l hp hlen
        cases l with
        | nil => simp [ordMon, insertSorted]
        | cons i l' =>
          by_cases hji : j ≤ i
          · have heq : insertSorted j (i :: l') = j :: i :: l' := by simp [insertSorted, hji]
            rw [heq]
            have : UniversalEnvelopingAlgebra.ι ℤ (b j) * ordMon b (i :: l') =
                ordMon b (j :: i :: l') := by simp [ordMon]
            rw [this, sub_self]
            exact (filtSpan b (k + 1)).zero_mem
          · have heq : insertSorted j (i :: l') = i :: insertSorted j l' := by
              simp [insertSorted, hji]
            rw [heq]
            have hpl' : l'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
            have hl'_len : l'.length ≤ k := by simp at hlen; omega
            have h1 := ih.1 j l' hpl' hl'_len
            have h2 := ih.2 i _ h1
            have hbr : UniversalEnvelopingAlgebra.ι ℤ ⁅b j, b i⁆ * ordMon b l' ∈
                filtSpan b (k + 1) := by
              have hmem : ⁅b j, b i⁆ ∈ Submodule.span ℤ (Set.range b) := by
                rw [b.span_eq]; trivial
              refine Submodule.span_induction
                (p := fun w _ => UniversalEnvelopingAlgebra.ι ℤ w * ordMon b l' ∈
                  filtSpan b (k + 1)) ?_ ?_ ?_ ?_ hmem
              · rintro _ ⟨a, rfl⟩
                exact ih.2 a _ (Submodule.subset_span ⟨l', hpl', hl'_len, rfl⟩)
              · simp
              · intro x y _ _ hx hy; rw [map_add, add_mul]; exact (filtSpan b (k + 1)).add_mem hx hy
              · intro c x _ hx
                rw [ι_map_smul, smul_mul_assoc]
                exact (filtSpan b (k + 1)).smul_mem c hx
            have hident : UniversalEnvelopingAlgebra.ι ℤ (b j) * ordMon b (i :: l') -
                ordMon b (i :: insertSorted j l') =
                UniversalEnvelopingAlgebra.ι ℤ (b i) *
                  (UniversalEnvelopingAlgebra.ι ℤ (b j) * ordMon b l' -
                    ordMon b (insertSorted j l')) +
                UniversalEnvelopingAlgebra.ι ℤ ⁅b j, b i⁆ * ordMon b l' := by
              have h1' : ordMon b (i :: l') =
                  UniversalEnvelopingAlgebra.ι ℤ (b i) * ordMon b l' := by simp [ordMon]
              have h2' : ordMon b (i :: insertSorted j l') =
                  UniversalEnvelopingAlgebra.ι ℤ (b i) * ordMon b (insertSorted j l') := by
                simp [ordMon]
              rw [h1', h2', ← mul_assoc, ι_mul_commutator (b j) (b i), add_mul, mul_assoc,
                mul_sub]
              abel
            rw [hident]
            exact (filtSpan b (k + 1)).add_mem h2 hbr
      refine ⟨hstep1, ?_⟩
      intro j u hu
      refine Submodule.span_induction
        (p := fun u _ => UniversalEnvelopingAlgebra.ι ℤ (b j) * u ∈ filtSpan b (k + 2))
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨l, hp, hlen, rfl⟩
        have hdiff := filtSpan_mono b (Nat.le_succ _) (hstep1 j l hp hlen)
        have hins : ordMon b (insertSorted j l) ∈ filtSpan b (k + 2) :=
          Submodule.subset_span ⟨insertSorted j l, insertSorted_pairwise j hp, by
            rw [insertSorted_length]; omega, rfl⟩
        simpa using (filtSpan b (k + 2)).add_mem hdiff hins
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact (filtSpan b (k + 2)).add_mem hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact (filtSpan b (k + 2)).smul_mem c hx
  have hmul_ord : ∀ (l₁ : List ι) (v : UniversalEnvelopingAlgebra ℤ L),
      v ∈ spanOrdered b → ordMon b l₁ * v ∈ spanOrdered b := by
    intro l₁
    induction l₁ with
    | nil => intro v hv; simpa [ordMon] using hv
    | cons a as ih =>
      intro v hv
      have h1 := ih v hv
      have hexk : ∀ w ∈ spanOrdered b, ∃ k : ℕ, w ∈ filtSpan b k := by
        intro w hw
        refine Submodule.span_induction (p := fun w _ => ∃ k : ℕ, w ∈ filtSpan b k)
          ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨l, hp, rfl⟩; exact ⟨l.length, Submodule.subset_span ⟨l, hp, le_rfl, rfl⟩⟩
        · exact ⟨0, (filtSpan b 0).zero_mem⟩
        · rintro x y _ _ ⟨k₁, hx⟩ ⟨k₂, hy⟩
          exact ⟨max k₁ k₂, (filtSpan b (max k₁ k₂)).add_mem
            (filtSpan_mono b (le_max_left _ _) hx) (filtSpan_mono b (le_max_right _ _) hy)⟩
        · rintro c x _ ⟨k, hx⟩; exact ⟨k, (filtSpan b k).smul_mem c hx⟩
      obtain ⟨k, hk⟩ := hexk _ h1
      have h2 := (hmul k).2 a _ hk
      have heq : ordMon b (a :: as) * v = UniversalEnvelopingAlgebra.ι ℤ (b a) * (ordMon b as * v) := by
        simp [ordMon, mul_assoc]
      rw [heq]
      exact filtSpan_le_spanOrdered b (k + 1) h2
  have hmul_span : ∀ u v : UniversalEnvelopingAlgebra ℤ L,
      u ∈ spanOrdered b → v ∈ spanOrdered b → u * v ∈ spanOrdered b := by
    intro u v hu hv
    refine Submodule.span_induction (p := fun u _ => u * v ∈ spanOrdered b) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨l, _, rfl⟩; exact hmul_ord l v hv
    · simp
    · intro x y _ _ hx hy; rw [add_mul]; exact (spanOrdered b).add_mem hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact (spanOrdered b).smul_mem c hx
  have hone : (1 : UniversalEnvelopingAlgebra ℤ L) ∈ spanOrdered b :=
    Submodule.subset_span ⟨[], by simp, by simp [ordMon]⟩
  have hι_mem : ∀ x : L, UniversalEnvelopingAlgebra.ι ℤ x ∈ spanOrdered b := by
    intro x
    have hmem : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
    refine Submodule.span_induction
      (p := fun w _ => UniversalEnvelopingAlgebra.ι ℤ w ∈ spanOrdered b) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨[i], by simp, by simp [ordMon]⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact (spanOrdered b).add_mem hx hy
    · intro c x _ hx
      rw [ι_map_smul]
      exact (spanOrdered b).smul_mem c hx
  let S : Subalgebra ℤ (UniversalEnvelopingAlgebra ℤ L) :=
    { carrier := spanOrdered b
      mul_mem' := fun ha hb => hmul_span _ _ ha hb
      one_mem' := hone
      add_mem' := fun ha hb => (spanOrdered b).add_mem ha hb
      zero_mem' := (spanOrdered b).zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (spanOrdered b).smul_mem c hone }
  let _ : LieRing S := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ S := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing (UniversalEnvelopingAlgebra ℤ L) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ (UniversalEnvelopingAlgebra ℤ L) := LieAlgebra.ofAssociativeAlgebra
  let φS : L →ₗ⁅ℤ⁆ S :=
    { toFun := fun v => ⟨UniversalEnvelopingAlgebra.ι ℤ v, hι_mem v⟩
      map_add' := fun u v => Subtype.ext (map_add _ u v)
      map_smul' := fun c v => Subtype.ext (ι_map_smul c v)
      map_lie' := fun {u v} => Subtype.ext ((UniversalEnvelopingAlgebra.ι ℤ).map_lie u v) }
  let ΦS : UniversalEnvelopingAlgebra ℤ L →ₐ[ℤ] S := UniversalEnvelopingAlgebra.lift ℤ φS
  have hid : S.val.comp ΦS = AlgHom.id ℤ (UniversalEnvelopingAlgebra ℤ L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro v
    change (ΦS (UniversalEnvelopingAlgebra.ι ℤ v) : UniversalEnvelopingAlgebra ℤ L) =
      UniversalEnvelopingAlgebra.ι ℤ v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [eq_top_iff]
  intro u _
  have hu : u = (ΦS u : UniversalEnvelopingAlgebra ℤ L) := by
    have := congrArg (fun f : UniversalEnvelopingAlgebra ℤ L →ₐ[ℤ] UniversalEnvelopingAlgebra ℤ L => f u) hid
    exact this.symm
  rw [hu]
  exact (ΦS u).2

private lemma mem_spanOrdered_iff_finset_sum {ι : Type*} [LinearOrder ι] (e : ι → L)
    {u : UniversalEnvelopingAlgebra ℤ L} (hu : u ∈ spanOrdered e) :
    ∃ (s : Finset (List ι)) (c : List ι → ℤ),
      (∀ l ∈ s, l.Pairwise (· ≤ ·)) ∧ u = ∑ l ∈ s, c l • ordMon e l := by
  classical
  refine Submodule.span_induction
    (p := fun u _ => ∃ (s : Finset (List ι)) (c : List ι → ℤ),
      (∀ l ∈ s, l.Pairwise (· ≤ ·)) ∧ u = ∑ l ∈ s, c l • ordMon e l)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨l, hp, rfl⟩
    exact ⟨{l}, fun _ => 1, fun m hm => by simp at hm; subst hm; exact hp, by simp⟩
  · exact ⟨∅, fun _ => 0, by simp, by simp⟩
  · rintro x y _ _ ⟨s₁, c₁, hs₁, rfl⟩ ⟨s₂, c₂, hs₂, rfl⟩
    refine ⟨s₁ ∪ s₂, fun l => (if l ∈ s₁ then c₁ l else 0) + (if l ∈ s₂ then c₂ l else 0),
      fun l hl => (Finset.mem_union.mp hl).elim (hs₁ l) (hs₂ l), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
    simp only [ite_smul, zero_smul]
    congr 1
    · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
    · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
  · rintro a x _ ⟨s, c, hs, rfl⟩
    exact ⟨s, fun l => a * c l, hs, by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun l _ => by rw [mul_smul])⟩

end PBWSpanning

section Parts2And3

private lemma canonicalEnvelopingHom_smul {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    (c : ℤ) (u : UniversalEnvelopingAlgebra ℤ (Primitives H)) :
    canonicalEnvelopingHom H (c • u) = c • canonicalEnvelopingHom H u := by
  have h1 : c • u = algebraMap ℤ (UniversalEnvelopingAlgebra ℤ (Primitives H)) c * u := by
    rw [zsmul_eq_mul]; rfl
  rw [h1, map_mul, AlgHom.commutes, Algebra.smul_def]

private lemma canonicalEnvelopingHom_ordMon {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    {ι : Type*} (e : ι → Primitives H) (l : List ι) :
    canonicalEnvelopingHom H (ordMon e l) = (l.map (fun i => (e i).1)).prod := by
  simp only [ordMon, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => canonicalEnvelopingHom_ι (e i))

lemma part2_ker_iff {H : Type} [Semiring H] [HopfAlgebra ℤ H]
    [Module.IsTorsionFree ℤ H]
    (u : UniversalEnvelopingAlgebra ℤ (Primitives H)) :
    canonicalEnvelopingHom H u = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • u = 0 := by
  constructor
  · intro hu0
    have : Module.IsTorsionFree ℤ (Primitives H) := by
      constructor
      intro n hn x y hxy
      apply Subtype.ext
      exact smul_right_injective H hn.ne_zero (congrArg Subtype.val hxy)
    obtain ⟨ι, e, he_li, he_span⟩ := RatLoc.exists_rat_spanning_family (M := Primitives H)
    classical
    let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    obtain ⟨n, hn, hnu⟩ := exists_smul_in_spanOrdered e he_span u
    obtain ⟨s, c, hs, hsum⟩ := mem_spanOrdered_iff_finset_sum e hnu
    have hmap0 : ∑ l ∈ s, c l • (l.map (fun i => (e i).1)).prod = 0 := by
      have h1 : canonicalEnvelopingHom H (n • u) = 0 := by
        rw [canonicalEnvelopingHom_smul, hu0, smul_zero]
      rw [hsum, map_sum] at h1
      simpa only [canonicalEnvelopingHom_smul, canonicalEnvelopingHom_ordMon] using h1
    have he_val_li : LinearIndependent ℤ (fun i => (e i).1) := by
      intro l₁ l₂ h
      apply he_li
      apply Subtype.ext
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        Submodule.coe_smul_of_tower] using h
    have hc0 := ordered_monomials_linearIndependent (fun i => (e i).1)
      (fun i => (e i).2) he_val_li s hs c hmap0
    refine ⟨n, hn, ?_⟩
    rw [hsum]
    exact Finset.sum_eq_zero (fun l hl => by rw [hc0 l hl, zero_smul])
  · rintro ⟨n, hn, hnu⟩
    have h1 : n • canonicalEnvelopingHom H u = 0 := by
      rw [← canonicalEnvelopingHom_smul, hnu, map_zero]
    have h2 : n • canonicalEnvelopingHom H u = n • (0 : H) := by
      rw [h1, smul_zero]
    exact smul_right_injective H hn h2

private lemma canonicalEnvelopingHom_sub_eq_zero {H : Type*} [Semiring H] [HopfAlgebra ℤ H]
    {x y : UniversalEnvelopingAlgebra ℤ (Primitives H)}
    (hxy : canonicalEnvelopingHom H x = canonicalEnvelopingHom H y) :
    canonicalEnvelopingHom H (x - y) = 0 := by
  have h1 : canonicalEnvelopingHom H (x - y) + canonicalEnvelopingHom H y =
      canonicalEnvelopingHom H y := by
    rw [← map_add, sub_add_cancel, hxy]
  have h2 := congrArg (fun z : H => z + (-1 : ℤ) • canonicalEnvelopingHom H y) h1
  have hzero : ∀ z : H, z + (-1 : ℤ) • z = 0 := fun z => by
    calc z + (-1 : ℤ) • z = (1 : ℤ) • z + (-1 : ℤ) • z := by rw [one_smul]
      _ = ((1 : ℤ) + (-1 : ℤ)) • z := (add_smul (1 : ℤ) (-1 : ℤ) z).symm
      _ = 0 := by simp
  simpa [add_assoc, hzero] using h2

lemma part2_bijective_iff {H : Type} [Semiring H] [HopfAlgebra ℤ H]
    {A : ℕ → Submodule ℤ H} (hgrad : IsGradedConnectedGenDegOne H A)
    [Module.IsTorsionFree ℤ H] :
    Function.Bijective (canonicalEnvelopingHom H) ↔
      Module.IsTorsionFree ℤ (UniversalEnvelopingAlgebra ℤ (Primitives H)) := by
  have hsurj := canonicalEnvelopingHom_surjective hgrad
  constructor
  · intro hbij
    constructor
    intro n hn x y hxy
    dsimp only at hxy
    apply hbij.1
    have h1 : n • canonicalEnvelopingHom H x = n • canonicalEnvelopingHom H y := by
      rw [← canonicalEnvelopingHom_smul, ← canonicalEnvelopingHom_smul, hxy]
    exact smul_right_injective H hn.ne_zero h1
  · intro htf
    refine ⟨?_, hsurj⟩
    intro x y hxy
    have hsub : canonicalEnvelopingHom H (x - y) = 0 :=
      canonicalEnvelopingHom_sub_eq_zero hxy
    obtain ⟨n, hn, hnxy⟩ := (part2_ker_iff (x - y)).mp hsub
    have hxy0 : x - y = 0 := smul_right_injective _ hn (by dsimp only; rw [hnxy, smul_zero])
    exact sub_eq_zero.mp hxy0

lemma part3_free_bijective {H : Type} [Semiring H] [HopfAlgebra ℤ H]
    {A : ℕ → Submodule ℤ H} (hgrad : IsGradedConnectedGenDegOne H A)
    [Module.IsTorsionFree ℤ H] [Module.Free ℤ (Primitives H)] :
    Function.Bijective (canonicalEnvelopingHom H) := by
  refine ⟨?_, canonicalEnvelopingHom_surjective hgrad⟩
  let b := Module.Free.chooseBasis ℤ (Primitives H)
  let ι := Module.Free.ChooseBasisIndex ℤ (Primitives H)
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  intro x y hxy
  have hsub : canonicalEnvelopingHom H (x - y) = 0 :=
    canonicalEnvelopingHom_sub_eq_zero hxy
  have hmem : x - y ∈ spanOrdered b := by
    rw [spanOrdered_eq_top_of_basis b]; trivial
  obtain ⟨s, c, hs, hsum⟩ := mem_spanOrdered_iff_finset_sum b hmem
  have hmap0 : ∑ l ∈ s, c l • (l.map (fun i => (b i).1)).prod = 0 := by
    rw [hsum, map_sum] at hsub
    simpa only [canonicalEnvelopingHom_smul, canonicalEnvelopingHom_ordMon] using hsub
  have hb_val_li : LinearIndependent ℤ (fun i => (b i).1) := by
    intro l₁ l₂ h
    apply b.linearIndependent
    apply Subtype.ext
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul_of_tower] using h
  have hc0 := ordered_monomials_linearIndependent (fun i => (b i).1)
    (fun i => (b i).2) hb_val_li s hs c hmap0
  have hxy0 : x - y = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero (fun l hl => by rw [hc0 l hl, zero_smul])
  exact sub_eq_zero.mp hxy0

end Parts2And3

section Part4Counterexample

/-- The counterexample Hopf algebra `H = ℤ[x]/(2x, x²)`, modeled as `ℤ × Bool`. -/
structure DualZ2 where
  fst : ℤ
  snd : Bool
deriving DecidableEq

namespace DualZ2

private def parity (n : ℤ) : Bool := decide (n % 2 ≠ 0)

private lemma parity_zero : parity 0 = false := rfl
private lemma parity_one : parity 1 = true := rfl

private lemma parity_add (a b : ℤ) : parity (a + b) = xor (parity a) (parity b) := by
  unfold parity
  have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h, ha, hb]

private lemma parity_mul (a b : ℤ) : parity (a * b) = (parity a && parity b) := by
  unfold parity
  have h : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h, ha, hb]

private lemma parity_neg (a : ℤ) : parity (-a) = parity a := by
  unfold parity
  have h : (-a) % 2 = a % 2 := by omega
  rw [h]

private lemma ext_iff (x y : DualZ2) : x = y ↔ x.fst = y.fst ∧ x.snd = y.snd := by
  cases x; cases y; simp

private instance : Zero DualZ2 := ⟨⟨0, false⟩⟩
private instance : One DualZ2 := ⟨⟨1, false⟩⟩
private instance : Add DualZ2 := ⟨fun x y => ⟨x.fst + y.fst, xor x.snd y.snd⟩⟩
private instance : Neg DualZ2 := ⟨fun x => ⟨-x.fst, x.snd⟩⟩
private instance : Mul DualZ2 :=
  ⟨fun x y => ⟨x.fst * y.fst, xor (parity x.fst && y.snd) (parity y.fst && x.snd)⟩⟩

instance : CommRing DualZ2 where
  add_assoc a b c := by
    rw [ext_iff]; refine ⟨add_assoc _ _ _, ?_⟩
    change xor (xor a.snd b.snd) c.snd = xor a.snd (xor b.snd c.snd)
    cases a.snd <;> cases b.snd <;> cases c.snd <;> rfl
  zero_add a := by
    rw [ext_iff]; refine ⟨zero_add _, ?_⟩
    change xor false a.snd = a.snd; cases a.snd <;> rfl
  add_zero a := by
    rw [ext_iff]; refine ⟨add_zero _, ?_⟩
    change xor a.snd false = a.snd; cases a.snd <;> rfl
  add_comm a b := by
    rw [ext_iff]; refine ⟨add_comm _ _, ?_⟩
    change xor a.snd b.snd = xor b.snd a.snd
    cases a.snd <;> cases b.snd <;> rfl
  neg_add_cancel a := by
    rw [ext_iff]; refine ⟨neg_add_cancel _, ?_⟩
    change xor a.snd a.snd = false; cases a.snd <;> rfl
  mul_assoc a b c := by
    rw [ext_iff]; refine ⟨mul_assoc _ _ _, ?_⟩
    change xor (parity (a.fst * b.fst) && c.snd)
        (parity c.fst && xor (parity a.fst && b.snd) (parity b.fst && a.snd)) =
      xor (parity a.fst && xor (parity b.fst && c.snd) (parity c.fst && b.snd))
        (parity (b.fst * c.fst) && a.snd)
    rw [parity_mul, parity_mul]
    cases parity a.fst <;> cases parity b.fst <;> cases parity c.fst <;>
      cases a.snd <;> cases b.snd <;> cases c.snd <;> rfl
  one_mul a := by
    rw [ext_iff]; refine ⟨one_mul _, ?_⟩
    change xor (parity 1 && a.snd) (parity a.fst && false) = a.snd
    rw [parity_one]; cases a.snd <;> simp
  mul_one a := by
    rw [ext_iff]; refine ⟨mul_one _, ?_⟩
    change xor (parity a.fst && false) (parity 1 && a.snd) = a.snd
    rw [parity_one]; cases a.snd <;> simp
  mul_comm a b := by
    rw [ext_iff]; refine ⟨mul_comm _ _, ?_⟩
    change xor (parity a.fst && b.snd) (parity b.fst && a.snd) =
      xor (parity b.fst && a.snd) (parity a.fst && b.snd)
    cases (parity a.fst && b.snd) <;> cases (parity b.fst && a.snd) <;> rfl
  left_distrib a b c := by
    rw [ext_iff]; refine ⟨left_distrib _ _ _, ?_⟩
    change xor (parity a.fst && xor b.snd c.snd) (parity (b.fst + c.fst) && a.snd) =
      xor (xor (parity a.fst && b.snd) (parity b.fst && a.snd))
        (xor (parity a.fst && c.snd) (parity c.fst && a.snd))
    rw [parity_add]
    cases parity a.fst <;> cases parity b.fst <;> cases parity c.fst <;>
      cases a.snd <;> cases b.snd <;> cases c.snd <;> rfl
  right_distrib a b c := by
    rw [ext_iff]; refine ⟨right_distrib _ _ _, ?_⟩
    change xor (parity (a.fst + b.fst) && c.snd) (parity c.fst && xor a.snd b.snd) =
      xor (xor (parity a.fst && c.snd) (parity c.fst && a.snd))
        (xor (parity b.fst && c.snd) (parity c.fst && b.snd))
    rw [parity_add]
    cases parity a.fst <;> cases parity b.fst <;> cases parity c.fst <;>
      cases a.snd <;> cases b.snd <;> cases c.snd <;> rfl
  zero_mul a := by
    rw [ext_iff]; refine ⟨zero_mul _, ?_⟩
    change xor (parity 0 && a.snd) (parity a.fst && false) = false
    rw [parity_zero]; simp
  mul_zero a := by
    rw [ext_iff]; refine ⟨mul_zero _, ?_⟩
    change xor (parity a.fst && false) (parity 0 && a.snd) = false
    rw [parity_zero]; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

private def eps : DualZ2 := ⟨0, true⟩

private lemma zero_fst : (0 : DualZ2).fst = 0 := rfl
private lemma zero_snd : (0 : DualZ2).snd = false := rfl
private lemma one_fst : (1 : DualZ2).fst = 1 := rfl
private lemma one_snd : (1 : DualZ2).snd = false := rfl
private lemma eps_fst : eps.fst = 0 := rfl
private lemma eps_snd : eps.snd = true := rfl

private lemma int_cast_eq (c : ℤ) : (c : DualZ2) = ⟨c, false⟩ := by
  induction c using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ih, ext_iff]; exact ⟨rfl, rfl⟩
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, ih, ext_iff]
    exact ⟨by change -(n : ℤ) + (-1) = -(n : ℤ) - 1; omega, rfl⟩

private lemma smul_eq (c : ℤ) (x : DualZ2) :
    c • x = ⟨c * x.fst, parity c && x.snd⟩ := by
  rw [zsmul_eq_mul, int_cast_eq, ext_iff]
  refine ⟨rfl, ?_⟩
  change (xor (parity c && x.snd) (parity x.fst && false)) = (parity c && x.snd)
  simp

private lemma decomp (x : DualZ2) :
    x = x.fst • (1 : DualZ2) + if x.snd then eps else 0 := by
  rw [smul_eq, ext_iff, one_fst, one_snd, mul_one, Bool.and_false]
  cases x.snd
  · rw [if_neg Bool.false_ne_true, add_zero]; exact ⟨rfl, rfl⟩
  · rw [if_pos rfl]; exact ⟨(add_zero _).symm, rfl⟩

private lemma eps_mul_eps : eps * eps = 0 := by
  rw [ext_iff]; exact ⟨rfl, rfl⟩

private def counitHom : DualZ2 →ₐ[ℤ] ℤ where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    change ((c : DualZ2)).fst = c
    rw [int_cast_eq]

private noncomputable def comulHom : DualZ2 →ₐ[ℤ] DualZ2 ⊗[ℤ] DualZ2 where
  toFun x :=
    x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
      if x.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0
  map_one' := by
    rw [one_fst, one_snd, one_smul, if_neg Bool.false_ne_true, add_zero,
      ← Algebra.TensorProduct.one_def]
  map_zero' := by
    rw [zero_fst, zero_snd, zero_smul, if_neg Bool.false_ne_true, add_zero]
  map_add' x y := by
    have hadd : (x + y).fst = x.fst + y.fst ∧ (x + y).snd = xor x.snd y.snd := ⟨rfl, rfl⟩
    rw [hadd.1, hadd.2, add_smul]
    set u : DualZ2 ⊗[ℤ] DualZ2 := (1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)
    set e : DualZ2 ⊗[ℤ] DualZ2 := eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps
    have h2 : e + e = 0 := by
      have h2e : eps + eps = 0 := by rw [ext_iff]; exact ⟨rfl, rfl⟩
      calc e + e = (eps + eps) ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] (eps + eps) := by
            simp only [e, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
        _ = 0 := by rw [h2e]; simp
    cases x.snd <;> cases y.snd
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [Bool.false_xor, ↓reduceIte]; abel
    · simp only [Bool.xor_false, ↓reduceIte]; abel
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, add_zero]
      calc x.fst • u + y.fst • u
          = x.fst • u + y.fst • u + 0 := (add_zero _).symm
        _ = x.fst • u + y.fst • u + (e + e) := by rw [h2]
        _ = x.fst • u + e + (y.fst • u + e) := by abel
  map_mul' x y := by
    have hmul : (x * y).fst = x.fst * y.fst ∧
        (x * y).snd = xor (parity x.fst && y.snd) (parity y.fst && x.snd) := ⟨rfl, rfl⟩
    rw [hmul.1, hmul.2]
    set u : DualZ2 ⊗[ℤ] DualZ2 := (1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)
    set e : DualZ2 ⊗[ℤ] DualZ2 := eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps
    have hu1 : u = 1 := (Algebra.TensorProduct.one_def (R := ℤ) (A := DualZ2) (B := DualZ2)).symm
    have hsmul_e : ∀ (n : ℤ), n • e = if parity n then e else 0 := by
      intro n
      rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, smul_eq,
        eps_fst, eps_snd, mul_zero, Bool.and_true]
      cases parity n
      · change (0 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] (0 : DualZ2) =
          if false then e else 0
        simp
      · rfl
    have hsq : e * e = 0 := by
      simp only [e, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, eps_mul_eps,
        mul_one, one_mul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
      rw [← TensorProduct.add_tmul]
      have h2e : eps + eps = 0 := by rw [ext_iff]; exact ⟨rfl, rfl⟩
      rw [h2e, TensorProduct.zero_tmul]
    have h2e_t : e + e = 0 := by
      have h2e : eps + eps = 0 := by rw [ext_iff]; exact ⟨rfl, rfl⟩
      calc e + e = (eps + eps) ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] (eps + eps) := by
            simp only [e, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
        _ = 0 := by rw [h2e]; simp
    have hmul_u : ∀ a b : ℤ, (a • u) * (b • u) = (a * b) • u := fun a b => by
      rw [hu1, smul_mul_smul_comm, mul_one]
    have hmul_ue : ∀ a : ℤ, (a • u) * e = a • e := fun a => by
      rw [hu1, smul_mul_assoc, one_mul]
    have hmul_eu : ∀ a : ℤ, e * (a • u) = a • e := fun a => by
      rw [hu1, mul_smul_comm, mul_one]
    cases hx : x.snd <;> cases hy : y.snd
    · simp only [Bool.and_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, add_zero, hmul_u]
    · simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte,
        add_zero, mul_add, hmul_u, hmul_ue, hsmul_e]
    · simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.false_eq_true, ↓reduceIte,
        add_zero, add_mul, hmul_u, hmul_eu, hsmul_e]
    · simp only [Bool.and_true, ↓reduceIte, mul_add, add_mul, hmul_u, hmul_ue, hmul_eu, hsq,
        add_zero, hsmul_e]
      rw [add_assoc]
      congr 1
      cases parity x.fst <;> cases parity y.fst <;> simp [h2e_t]
  commutes' c := by
    have hcast : (c : DualZ2) = ⟨c, false⟩ := by
      induction c using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [Int.cast_add, Int.cast_one, ih, ext_iff]; exact ⟨rfl, rfl⟩
      | pred n ih => rw [Int.cast_sub, Int.cast_one, ih, ext_iff]; exact ⟨rfl, rfl⟩
    change ((c : DualZ2)).fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
      (if ((c : DualZ2)).snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0) =
      algebraMap ℤ (DualZ2 ⊗[ℤ] DualZ2) c
    rw [hcast]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero,
      ← Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]

noncomputable instance : Bialgebra ℤ DualZ2 :=
  Bialgebra.ofAlgHom comulHom counitHom
    (by
      ext x
      change (TensorProduct.assoc ℤ DualZ2 DualZ2 DualZ2)
          ((Algebra.TensorProduct.map comulHom (AlgHom.id ℤ DualZ2)) (comulHom x)) =
        (Algebra.TensorProduct.map (AlgHom.id ℤ DualZ2) comulHom) (comulHom x)
      have hcomul : ∀ y : DualZ2, comulHom y =
          y.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
            if y.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0 := fun _ => rfl
      rw [hcomul x]
      cases x.snd
      · rw [if_neg Bool.false_ne_true, add_zero, map_smul, map_smul, map_smul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, hcomul 1, one_fst, one_snd, one_smul,
          if_neg Bool.false_ne_true, add_zero, TensorProduct.assoc_tmul]
      · rw [if_pos rfl, map_add, map_add, map_add, map_add, map_add, map_add,
          map_smul, map_smul, map_smul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, AlgHom.id_apply,
          hcomul 1, hcomul eps, one_fst, one_snd, eps_fst, eps_snd,
          one_smul, zero_smul, zero_add, if_neg Bool.false_ne_true, if_pos rfl, add_zero,
          TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
          TensorProduct.assoc_tmul]
        abel)
    (by
      ext x
      change (Algebra.TensorProduct.map counitHom (AlgHom.id ℤ DualZ2)) (comulHom x) =
        (1 : ℤ) ⊗ₜ[ℤ] x
      have hcomul : comulHom x =
          x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
            if x.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0 := rfl
      rw [hcomul]
      conv_rhs => rw [decomp x]
      cases x.snd
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, add_zero, add_zero, map_smul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.tmul_smul]
        rfl
      · rw [if_pos rfl, if_pos rfl, map_add, map_add, map_smul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply]
        change x.fst • ((1 : ℤ) ⊗ₜ[ℤ] (1 : DualZ2)) +
            ((0 : ℤ) ⊗ₜ[ℤ] (1 : DualZ2) + (1 : ℤ) ⊗ₜ[ℤ] eps) =
          (1 : ℤ) ⊗ₜ[ℤ] (x.fst • (1 : DualZ2) + eps)
        rw [TensorProduct.zero_tmul, zero_add, TensorProduct.tmul_add, TensorProduct.tmul_smul])
    (by
      ext x
      change (Algebra.TensorProduct.map (AlgHom.id ℤ DualZ2) counitHom) (comulHom x) =
        x ⊗ₜ[ℤ] (1 : ℤ)
      have hcomul : comulHom x =
          x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
            if x.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0 := rfl
      rw [hcomul]
      conv_rhs => rw [decomp x]
      cases x.snd
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, add_zero, add_zero, map_smul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.smul_tmul']
        rfl
      · rw [if_pos rfl, if_pos rfl, map_add, map_add, map_smul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply]
        change x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : ℤ)) +
            (eps ⊗ₜ[ℤ] (1 : ℤ) + (1 : DualZ2) ⊗ₜ[ℤ] (0 : ℤ)) =
          (x.fst • (1 : DualZ2) + eps) ⊗ₜ[ℤ] (1 : ℤ)
        rw [TensorProduct.tmul_zero, add_zero, TensorProduct.add_tmul, TensorProduct.smul_tmul'])

noncomputable instance : HopfAlgebra ℤ DualZ2 where
  antipode := LinearMap.id
  mul_antipode_rTensor_comul := by
    ext x
    change LinearMap.mul' ℤ DualZ2 ((LinearMap.rTensor DualZ2 LinearMap.id) (comulHom x)) =
      algebraMap ℤ DualZ2 (counitHom x)
    rw [LinearMap.rTensor_id, LinearMap.id_apply, Algebra.algebraMap_eq_smul_one]
    change LinearMap.mul' ℤ DualZ2 (x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
      if x.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0) =
      x.fst • (1 : DualZ2)
    cases x.snd
    · rw [if_neg Bool.false_ne_true, add_zero, LinearMap.map_smul, LinearMap.mul'_apply, mul_one]
    · rw [if_pos rfl, map_add, map_add, LinearMap.map_smul, LinearMap.mul'_apply,
        LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, mul_one, one_mul]
      have h2e : eps + eps = 0 := by rw [ext_iff]; exact ⟨rfl, rfl⟩
      rw [h2e, add_zero]
  mul_antipode_lTensor_comul := by
    ext x
    change LinearMap.mul' ℤ DualZ2 ((LinearMap.lTensor DualZ2 LinearMap.id) (comulHom x)) =
      algebraMap ℤ DualZ2 (counitHom x)
    rw [LinearMap.lTensor_id, LinearMap.id_apply, Algebra.algebraMap_eq_smul_one]
    change LinearMap.mul' ℤ DualZ2 (x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
      if x.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0) =
      x.fst • (1 : DualZ2)
    cases x.snd
    · rw [if_neg Bool.false_ne_true, add_zero, LinearMap.map_smul, LinearMap.mul'_apply, mul_one]
    · rw [if_pos rfl, map_add, map_add, LinearMap.map_smul, LinearMap.mul'_apply,
        LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, mul_one, one_mul]
      have h2e : eps + eps = 0 := by rw [ext_iff]; exact ⟨rfl, rfl⟩
      rw [h2e, add_zero]

lemma isCocommutative : IsCocommutative DualZ2 := by
  intro x
  change TensorProduct.comm ℤ DualZ2 DualZ2
      (x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
        if x.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0) =
    x.fst • ((1 : DualZ2) ⊗ₜ[ℤ] (1 : DualZ2)) +
      if x.snd then eps ⊗ₜ[ℤ] (1 : DualZ2) + (1 : DualZ2) ⊗ₜ[ℤ] eps else 0
  cases x.snd
  · rw [if_neg Bool.false_ne_true, add_zero, map_smul, TensorProduct.comm_tmul]
  · rw [if_pos rfl, map_add, map_add, map_smul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm (eps ⊗ₜ[ℤ] (1 : DualZ2))]

def grading : ℕ → Submodule ℤ DualZ2
  | 0 => Submodule.span ℤ {(1 : DualZ2)}
  | 1 => Submodule.span ℤ {eps}
  | _ + 2 => ⊥

private lemma mem_grading_zero (x : DualZ2) : x ∈ grading 0 ↔ x.snd = false := by
  simp only [grading, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [smul_eq, one_snd, Bool.and_false]
  · intro h
    refine ⟨x.fst, ?_⟩
    rw [smul_eq, ext_iff, one_fst, one_snd, mul_one, Bool.and_false]
    exact ⟨rfl, h.symm⟩

private lemma mem_grading_one (x : DualZ2) : x ∈ grading 1 ↔ x.fst = 0 := by
  simp only [grading, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [smul_eq]; simp [eps]
  · intro h
    cases hx : x.snd
    · refine ⟨0, ?_⟩
      rw [zero_smul, ext_iff]; exact ⟨h.symm, hx.symm⟩
    · refine ⟨1, ?_⟩
      rw [one_smul, ext_iff]; exact ⟨h.symm, hx.symm⟩

lemma isGradedConnectedGenDegOne : IsGradedConnectedGenDegOne DualZ2 grading where
  isInternal := by
    constructor
    · intro f g hfg
      have h01 : ∀ h : DirectSum ℕ (fun n => grading n),
          DirectSum.coeAddMonoidHom grading h = (h 0 : DualZ2) + (h 1 : DualZ2) := by
        intro h
        have hsub : h.support ⊆ ({0, 1} : Finset ℕ) := by
          intro i hi
          rw [DFinsupp.mem_support_toFun] at hi
          rcases i with _ | _ | k
          · simp
          · simp
          · have h0 : (h (k + 2) : DualZ2) = 0 := (h (k + 2)).2
            exact absurd (Subtype.ext h0) hi
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
        rw [Finset.sum_subset hsub (fun i _ hi => by
          rw [DFinsupp.mem_support_toFun] at hi
          have h0 : h i = 0 := not_ne_iff.mp hi
          simp [h0])]
        simp
      have heq := hfg
      rw [h01 f, h01 g] at heq
      have hf0 : (f 0 : DualZ2).snd = false := (mem_grading_zero _).mp (f 0).2
      have hg0 : (g 0 : DualZ2).snd = false := (mem_grading_zero _).mp (g 0).2
      have hf1 : (f 1 : DualZ2).fst = 0 := (mem_grading_one _).mp (f 1).2
      have hg1 : (g 1 : DualZ2).fst = 0 := (mem_grading_one _).mp (g 1).2
      ext i
      rcases i with _ | _ | k
      · rw [ext_iff]
        have hfst := congrArg DualZ2.fst heq
        change (f 0 : DualZ2).fst + (f 1 : DualZ2).fst = (g 0 : DualZ2).fst + (g 1 : DualZ2).fst at hfst
        rw [hf1, hg1, add_zero, add_zero] at hfst
        exact ⟨hfst, by rw [hf0, hg0]⟩
      · rw [ext_iff]
        have hsnd := congrArg DualZ2.snd heq
        change xor (f 0 : DualZ2).snd (f 1 : DualZ2).snd =
          xor (g 0 : DualZ2).snd (g 1 : DualZ2).snd at hsnd
        rw [hf0, hg0] at hsnd
        simp only [Bool.false_xor] at hsnd
        exact ⟨by rw [hf1, hg1], hsnd⟩
      · have hf2 : (f (k + 2) : DualZ2) = 0 := (f (k + 2)).2
        have hg2 : (g (k + 2) : DualZ2) = 0 := (g (k + 2)).2
        rw [hf2, hg2]
    · intro x
      let a : grading 0 := ⟨⟨x.fst, false⟩, (mem_grading_zero _).mpr rfl⟩
      let b : grading 1 := ⟨⟨0, x.snd⟩, (mem_grading_one _).mpr rfl⟩
      refine ⟨DirectSum.of (fun n => grading n) 0 a + DirectSum.of (fun n => grading n) 1 b, ?_⟩
      simp only [map_add, DirectSum.coeAddMonoidHom_of]
      rw [ext_iff]
      exact ⟨add_zero _, Bool.false_xor _⟩
  mul_mem {m n x y} hx hy := by
    rcases m with _ | _ | m <;> rcases n with _ | _ | n
    · rw [mem_grading_zero] at hx hy ⊢
      change xor (parity x.fst && y.snd) (parity y.fst && x.snd) = false
      simp [hx, hy]
    · rw [mem_grading_zero] at hx; rw [mem_grading_one] at hy ⊢
      change x.fst * y.fst = 0; simp [hy]
    · have hy0 : y = 0 := hy
      subst hy0; rw [mul_zero]; exact (grading _).zero_mem
    · rw [mem_grading_one] at hx; rw [mem_grading_zero] at hy
      rw [mem_grading_one]
      change x.fst * y.fst = 0; simp [hx]
    · rw [mem_grading_one] at hx hy
      change x * y = 0
      rw [ext_iff]
      refine ⟨by change x.fst * y.fst = 0; simp [hx], ?_⟩
      change xor (parity x.fst && y.snd) (parity y.fst && x.snd) = false
      simp [hx, hy, parity_zero]
    · have hy0 : y = 0 := hy
      subst hy0; rw [mul_zero]; exact (grading _).zero_mem
    · have hx0 : x = 0 := hx
      subst hx0; rw [zero_mul]; exact (grading _).zero_mem
    · have hx0 : x = 0 := hx
      subst hx0; rw [zero_mul]; exact (grading _).zero_mem
    · have hx0 : x = 0 := hx
      subst hx0; rw [zero_mul]; exact (grading _).zero_mem
  one_mem := (mem_grading_zero 1).mpr rfl
  connected x hx := by
    rw [grading, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  comul_graded n x hx := by
    rcases n with _ | _ | n
    · rw [mem_grading_zero] at hx
      change comulHom x ∈ _
      simp only [comulHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hx,
        Bool.false_eq_true, ↓reduceIte, add_zero]
      exact Submodule.smul_mem _ x.fst
        (Submodule.subset_span ⟨0, 0, rfl, 1, (mem_grading_zero 1).mpr rfl,
          1, (mem_grading_zero 1).mpr rfl, rfl⟩)
    · rw [mem_grading_one] at hx
      change comulHom x ∈ _
      simp only [comulHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hx,
        zero_smul, zero_add]
      cases x.snd
      · simp
      · simp only [↓reduceIte]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.subset_span ⟨1, 0, rfl, eps, (mem_grading_one eps).mpr rfl,
            1, (mem_grading_zero 1).mpr rfl, rfl⟩
        · exact Submodule.subset_span ⟨0, 1, rfl, 1, (mem_grading_zero 1).mpr rfl,
            eps, (mem_grading_one eps).mpr rfl, rfl⟩
    · have hx0 : x = 0 := hx
      subst hx0
      simp
  gen_deg_one := by
    rw [eq_top_iff]
    intro x _
    rw [decomp x]
    refine Subalgebra.add_mem _ ?_ ?_
    · rw [← Algebra.algebraMap_eq_smul_one]
      exact Subalgebra.algebraMap_mem _ x.fst
    · cases x.snd
      · simp
      · simp only [↓reduceIte]
        exact Algebra.subset_adjoin ((mem_grading_one eps).mpr rfl)

/-- Test ring `𝔽₂[X]/(X³)` modeled as `Bool × Bool × Bool`. -/
private structure F2Trunc3 where
  c0 : Bool
  c1 : Bool
  c2 : Bool
deriving DecidableEq

namespace F2Trunc3

private instance : Zero F2Trunc3 := ⟨⟨false, false, false⟩⟩
private instance : One F2Trunc3 := ⟨⟨true, false, false⟩⟩
private instance : Add F2Trunc3 :=
  ⟨fun x y => ⟨xor x.c0 y.c0, xor x.c1 y.c1, xor x.c2 y.c2⟩⟩
private instance : Neg F2Trunc3 := ⟨id⟩
private instance : Mul F2Trunc3 :=
  ⟨fun x y =>
    ⟨x.c0 && y.c0,
     xor (x.c0 && y.c1) (x.c1 && y.c0),
     xor (xor (x.c0 && y.c2) (x.c1 && y.c1)) (x.c2 && y.c0)⟩⟩

private lemma ext_iff (x y : F2Trunc3) :
    x = y ↔ x.c0 = y.c0 ∧ x.c1 = y.c1 ∧ x.c2 = y.c2 := by
  cases x; cases y; simp

private lemma b_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma b_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private lemma b_and_xor_left (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma b_and_xor_right (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma b_xor_4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma b_xor_3_rev (a b c : Bool) : xor (xor a b) c = xor (xor c b) a := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma b_xor_6 (a b c d e f : Bool) :
    xor (xor (xor a b) (xor c d)) (xor e f) =
      xor (xor (xor a c) e) (xor (xor b d) f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private instance : CommRing F2Trunc3 where
  add_assoc a b c := by
    rw [ext_iff]; exact ⟨b_xor_assoc _ _ _, b_xor_assoc _ _ _, b_xor_assoc _ _ _⟩
  zero_add a := by
    rw [ext_iff]; exact ⟨Bool.false_xor _, Bool.false_xor _, Bool.false_xor _⟩
  add_zero a := by
    rw [ext_iff]; exact ⟨Bool.xor_false _, Bool.xor_false _, Bool.xor_false _⟩
  add_comm a b := by
    rw [ext_iff]; exact ⟨b_xor_comm _ _, b_xor_comm _ _, b_xor_comm _ _⟩
  neg_add_cancel a := by
    rw [ext_iff]; exact ⟨Bool.xor_self _, Bool.xor_self _, Bool.xor_self _⟩
  mul_assoc a b c := by
    rw [ext_iff]; refine ⟨Bool.and_assoc _ _ _, ?_, ?_⟩
    · change xor ((a.c0 && b.c0) && c.c1) (xor (a.c0 && b.c1) (a.c1 && b.c0) && c.c0) =
        xor (a.c0 && xor (b.c0 && c.c1) (b.c1 && c.c0)) (a.c1 && (b.c0 && c.c0))
      rw [b_and_xor_right, b_and_xor_left, Bool.and_assoc, Bool.and_assoc, Bool.and_assoc,
        b_xor_assoc]
    · change xor (xor ((a.c0 && b.c0) && c.c2) (xor (a.c0 && b.c1) (a.c1 && b.c0) && c.c1))
          (xor (xor (a.c0 && b.c2) (a.c1 && b.c1)) (a.c2 && b.c0) && c.c0) =
        xor (xor (a.c0 && xor (xor (b.c0 && c.c2) (b.c1 && c.c1)) (b.c2 && c.c0))
          (a.c1 && xor (b.c0 && c.c1) (b.c1 && c.c0))) (a.c2 && (b.c0 && c.c0))
      simp only [b_and_xor_left, b_and_xor_right, Bool.and_assoc, b_xor_assoc]
      congr 2
      rw [← b_xor_assoc (a.c1 && (b.c0 && c.c1)),
        b_xor_comm (a.c1 && (b.c0 && c.c1)) (a.c0 && (b.c2 && c.c0)), b_xor_assoc]
  one_mul a := by
    rw [ext_iff]
    refine ⟨by change (true && a.c0) = a.c0; simp,
      by change xor (true && a.c1) (false && a.c0) = a.c1; simp,
      by change xor (xor (true && a.c2) (false && a.c1)) (false && a.c0) = a.c2; simp⟩
  mul_one a := by
    rw [ext_iff]
    refine ⟨by change (a.c0 && true) = a.c0; simp,
      by change xor (a.c0 && false) (a.c1 && true) = a.c1; simp,
      by change xor (xor (a.c0 && false) (a.c1 && false)) (a.c2 && true) = a.c2; simp⟩
  mul_comm a b := by
    rw [ext_iff]; refine ⟨Bool.and_comm _ _, ?_, ?_⟩
    · change xor (a.c0 && b.c1) (a.c1 && b.c0) = xor (b.c0 && a.c1) (b.c1 && a.c0)
      rw [Bool.and_comm a.c0, Bool.and_comm a.c1, b_xor_comm]
    · change xor (xor (a.c0 && b.c2) (a.c1 && b.c1)) (a.c2 && b.c0) =
        xor (xor (b.c0 && a.c2) (b.c1 && a.c1)) (b.c2 && a.c0)
      rw [Bool.and_comm a.c0, Bool.and_comm a.c1, Bool.and_comm a.c2]
      exact b_xor_3_rev _ _ _
  left_distrib a b c := by
    rw [ext_iff]; refine ⟨b_and_xor_left _ _ _, ?_, ?_⟩
    · change xor (a.c0 && xor b.c1 c.c1) (a.c1 && xor b.c0 c.c0) =
        xor (xor (a.c0 && b.c1) (a.c1 && b.c0)) (xor (a.c0 && c.c1) (a.c1 && c.c0))
      rw [b_and_xor_left, b_and_xor_left, b_xor_4]
    · change xor (xor (a.c0 && xor b.c2 c.c2) (a.c1 && xor b.c1 c.c1)) (a.c2 && xor b.c0 c.c0) =
        xor (xor (xor (a.c0 && b.c2) (a.c1 && b.c1)) (a.c2 && b.c0))
          (xor (xor (a.c0 && c.c2) (a.c1 && c.c1)) (a.c2 && c.c0))
      simp only [b_and_xor_left]
      exact b_xor_6 _ _ _ _ _ _
  right_distrib a b c := by
    rw [ext_iff]; refine ⟨b_and_xor_right _ _ _, ?_, ?_⟩
    · change xor (xor a.c0 b.c0 && c.c1) (xor a.c1 b.c1 && c.c0) =
        xor (xor (a.c0 && c.c1) (a.c1 && c.c0)) (xor (b.c0 && c.c1) (b.c1 && c.c0))
      rw [b_and_xor_right, b_and_xor_right, b_xor_4]
    · change xor (xor (xor a.c0 b.c0 && c.c2) (xor a.c1 b.c1 && c.c1)) (xor a.c2 b.c2 && c.c0) =
        xor (xor (xor (a.c0 && c.c2) (a.c1 && c.c1)) (a.c2 && c.c0))
          (xor (xor (b.c0 && c.c2) (b.c1 && c.c1)) (b.c2 && c.c0))
      simp only [b_and_xor_right]
      exact b_xor_6 _ _ _ _ _ _
  zero_mul a := by
    rw [ext_iff]
    refine ⟨by change (false && a.c0) = false; simp,
      by change xor (false && a.c1) (false && a.c0) = false; simp,
      by change xor (xor (false && a.c2) (false && a.c1)) (false && a.c0) = false; simp⟩
  mul_zero a := by
    rw [ext_iff]
    refine ⟨by change (a.c0 && false) = false; simp,
      by change xor (a.c0 && false) (a.c1 && false) = false; simp,
      by change xor (xor (a.c0 && false) (a.c1 && false)) (a.c2 && false) = false; simp⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma int_cast_eq (c : ℤ) : (c : F2Trunc3) = ⟨parity c, false, false⟩ := by
  induction c using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ih, parity_add, parity_one]
    cases parity n <;> rfl
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, ih]
    have hp : parity (-(n : ℤ) - 1) = xor (parity (-(n : ℤ))) true := by
      have := parity_add (-(n : ℤ)) (-1)
      rw [parity_neg 1, parity_one] at this
      simpa [sub_eq_add_neg] using this
    rw [hp]
    cases parity (-(n : ℤ)) <;> rfl

end F2Trunc3

lemma not_iso_enveloping (L : Type) [LieRing L] [LieAlgebra ℤ L] :
    IsEmpty (UniversalEnvelopingAlgebra ℤ L ≃ₐ[ℤ] DualZ2) := by
  refine ⟨fun e => ?_⟩
  let _ : LieRing F2Trunc3 := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ F2Trunc3 := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing (UniversalEnvelopingAlgebra ℤ L) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ (UniversalEnvelopingAlgebra ℤ L) := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing DualZ2 := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℤ DualZ2 := LieAlgebra.ofAssociativeAlgebra
  let φ : L →ₗ⁅ℤ⁆ F2Trunc3 :=
    { toFun := fun v => ⟨false, (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd, false⟩
      map_add' := fun u v => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun c v => by
        have hι := ι_map_smul (instM := LieAlgebra.toModule) (instU := Algebra.toModule) c v
        have he : e (@HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ Algebra.toModule.toSMul) c
              (UniversalEnvelopingAlgebra.ι ℤ v)) =
            c • e (UniversalEnvelopingAlgebra.ι ℤ v) :=
          e.toLinearMap.map_smul c (UniversalEnvelopingAlgebra.ι ℤ v)
        rw [hι, he, RingHom.id_apply]
        have h1 : (c • e (UniversalEnvelopingAlgebra.ι ℤ v)).snd =
            (parity c && (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd) := by
          rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_eq, one_fst, one_snd,
            mul_one, Bool.and_false]
          change xor (parity c && (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd)
            (parity (e (UniversalEnvelopingAlgebra.ι ℤ v)).fst && false) = _
          simp
        have h2 : c • (⟨false, (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd, false⟩ : F2Trunc3) =
            ⟨false, parity c && (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd, false⟩ := by
          rw [Algebra.smul_def]
          change (c : F2Trunc3) * _ = _
          rw [F2Trunc3.int_cast_eq]
          cases parity c <;> cases (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd <;> rfl
        rw [h1, h2]
      map_lie' := fun {u v} => by
        have hlie : UniversalEnvelopingAlgebra.ι ℤ ⁅u, v⁆ =
            UniversalEnvelopingAlgebra.ι ℤ u * UniversalEnvelopingAlgebra.ι ℤ v -
            UniversalEnvelopingAlgebra.ι ℤ v * UniversalEnvelopingAlgebra.ι ℤ u :=
          (UniversalEnvelopingAlgebra.ι ℤ).map_lie u v
        rw [hlie, map_sub, map_mul, map_mul, mul_comm (e (UniversalEnvelopingAlgebra.ι ℤ u)),
          sub_self]
        change (⟨false, false, false⟩ : F2Trunc3) =
          (⟨false, (e (UniversalEnvelopingAlgebra.ι ℤ u)).snd, false⟩ : F2Trunc3) *
            ⟨false, (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd, false⟩ -
          (⟨false, (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd, false⟩ : F2Trunc3) *
            ⟨false, (e (UniversalEnvelopingAlgebra.ι ℤ u)).snd, false⟩
        rw [mul_comm, sub_self]
        rfl }
  let Φ : UniversalEnvelopingAlgebra ℤ L →ₐ[ℤ] F2Trunc3 := UniversalEnvelopingAlgebra.lift ℤ φ
  let Ψ : DualZ2 →ₐ[ℤ] F2Trunc3 := Φ.comp e.symm.toAlgHom
  have hex : ∃ v₀ : L, (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).snd = true := by
    by_contra hall
    push Not at hall
    have heq : e.toAlgHom = (Algebra.ofId ℤ DualZ2).comp (counitHom.comp e.toAlgHom) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro v
      have hv : (e (UniversalEnvelopingAlgebra.ι ℤ v)).snd = false :=
        Bool.eq_false_iff.mpr (hall v)
      change e (UniversalEnvelopingAlgebra.ι ℤ v) =
        algebraMap ℤ DualZ2 (e (UniversalEnvelopingAlgebra.ι ℤ v)).fst
      rw [Algebra.algebraMap_eq_smul_one, smul_eq, ext_iff, one_fst, one_snd, mul_one,
        Bool.and_false]
      exact ⟨rfl, hv⟩
    have hcontra := congrArg
      (fun f : UniversalEnvelopingAlgebra ℤ L →ₐ[ℤ] DualZ2 => (f (e.symm eps)).snd) heq
    change (e (e.symm eps)).snd = (algebraMap ℤ DualZ2 (counitHom (e (e.symm eps)))).snd at hcontra
    rw [e.apply_symm_apply, Algebra.algebraMap_eq_smul_one, smul_eq, eps_snd, one_snd,
      Bool.and_false] at hcontra
    exact Bool.noConfusion hcontra
  obtain ⟨v₀, hv₀⟩ := hex
  have hΨ_img : Ψ (e (UniversalEnvelopingAlgebra.ι ℤ v₀)) = ⟨false, true, false⟩ := by
    change Φ (e.symm (e (UniversalEnvelopingAlgebra.ι ℤ v₀))) = ⟨false, true, false⟩
    rw [e.symm_apply_apply]
    change UniversalEnvelopingAlgebra.lift ℤ φ (UniversalEnvelopingAlgebra.ι ℤ v₀) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change (⟨false, (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).snd, false⟩ : F2Trunc3) = _
    rw [hv₀]
  have hdecomp := decomp (e (UniversalEnvelopingAlgebra.ι ℤ v₀))
  rw [hv₀, if_pos rfl] at hdecomp
  have hΨ_decomp : Ψ (e (UniversalEnvelopingAlgebra.ι ℤ v₀)) =
      (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst • (1 : F2Trunc3) + Ψ eps := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_one]
  have hΨ_eps : Ψ eps = ⟨parity (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst, true, false⟩ := by
    have h1 : (⟨false, true, false⟩ : F2Trunc3) =
        (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst • (1 : F2Trunc3) + Ψ eps := by
      rw [← hΨ_img, hΨ_decomp]
    have hcast : (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst • (1 : F2Trunc3) =
        ⟨parity (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst, false, false⟩ := by
      rw [zsmul_eq_mul, mul_one, F2Trunc3.int_cast_eq]
    rw [hcast] at h1
    cases hq : Ψ eps with
    | mk a0 a1 a2 =>
      rw [hq] at h1
      change (⟨false, true, false⟩ : F2Trunc3) =
        ⟨xor (parity (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst) a0,
         xor false a1, xor false a2⟩ at h1
      rcases (F2Trunc3.ext_iff _ _).mp h1 with ⟨hc0, hc1, hc2⟩
      rw [F2Trunc3.ext_iff]
      have ha1 : a1 = true := by simpa using hc1.symm
      have ha2 : a2 = false := by simpa using hc2.symm
      have ha0 : a0 = parity (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst := by
        cases hpar : parity (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst <;>
          cases a0 <;> rw [hpar] at hc0 <;> first | rfl | exact Bool.noConfusion hc0
      exact ⟨ha0, ha1, ha2⟩
  have hsq0 : Ψ eps * Ψ eps = 0 := by
    rw [← map_mul, eps_mul_eps, map_zero]
  rw [hΨ_eps] at hsq0
  have h2 := congrArg F2Trunc3.c2 hsq0
  cases hpar : parity (e (UniversalEnvelopingAlgebra.ι ℤ v₀)).fst <;>
    rw [hpar] at h2 <;> exact Bool.noConfusion h2

end DualZ2

end Part4Counterexample

end OMA.S_mo_391698

theorem OMA.solution : type_of% @OMA.S_mo_391698.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ A _ hgrad
    exact ⟨fun _ hx => OMA.S_mo_391698.deg_one_isPrimitive hgrad hx,
      OMA.S_mo_391698.canonicalEnvelopingHom_surjective hgrad⟩
  · intro H _ _ A _ hgrad htf
    exact ⟨OMA.S_mo_391698.part2_ker_iff, OMA.S_mo_391698.part2_bijective_iff hgrad⟩
  · intro H _ _ A _ hgrad htf hfree
    exact OMA.S_mo_391698.part3_free_bijective hgrad
  · exact ⟨OMA.S_mo_391698.DualZ2, inferInstance, inferInstance, OMA.S_mo_391698.DualZ2.grading,
      OMA.S_mo_391698.DualZ2.isCocommutative, OMA.S_mo_391698.DualZ2.isGradedConnectedGenDegOne,
      OMA.S_mo_391698.DualZ2.not_iso_enveloping⟩
