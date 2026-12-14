import OMAStatements.S_mo_363490
import Mathlib.Tactic.Ring

namespace OMA_Helpers

open OMA.S_mo_363490

lemma alt_skew {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (f : altBilin R M) (x y : M) : f.1 y x = -(f.1 x y) := by
  have h := f.2 (x + y)
  simp only [map_add, LinearMap.add_apply, f.2 x, f.2 y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

def toFunMap (R : Type) [CommRing R]
    (V : Type) [AddCommGroup V] [Module R V]
    (U : Type) [AddCommGroup U] [Module R U]
    (ω : altBilin R (V × U)) :
    altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U :=
  (⟨{ toFun := fun v₁ =>
        { toFun := fun v₂ => ω.1 (v₁, 0) (v₂, 0)
          map_add' := fun a b => by
            have h : (a + b, (0 : U)) = (a, 0) + (b, 0) := by simp
            rw [h, map_add]
          map_smul' := fun r a => by
            have h : (r • a, (0 : U)) = r • (a, 0) := by simp
            rw [h, map_smul]; rfl }
      map_add' := fun a b => LinearMap.ext fun v₂ => by
        have h : (a + b, (0 : U)) = (a, 0) + (b, 0) := by simp
        change ω.1 (a + b, 0) (v₂, 0) = ω.1 (a, 0) (v₂, 0) + ω.1 (b, 0) (v₂, 0)
        rw [h, map_add, LinearMap.add_apply]
      map_smul' := fun r a => LinearMap.ext fun v₂ => by
        have h : (r • a, (0 : U)) = r • (a, 0) := by simp
        change ω.1 (r • a, 0) (v₂, 0) = r • ω.1 (a, 0) (v₂, 0)
        rw [h, map_smul, LinearMap.smul_apply] },
    fun v => ω.2 (v, 0)⟩,
   { toFun := fun v =>
       { toFun := fun u => ω.1 (v, 0) (0, u)
         map_add' := fun a b => by
           have h : ((0 : V), a + b) = (0, a) + (0, b) := by simp
           rw [h, map_add]
         map_smul' := fun r a => by
           have h : ((0 : V), r • a) = r • (0, a) := by simp
           rw [h, map_smul]; rfl }
     map_add' := fun a b => LinearMap.ext fun u => by
       have h : (a + b, (0 : U)) = (a, 0) + (b, 0) := by simp
       change ω.1 (a + b, 0) (0, u) = ω.1 (a, 0) (0, u) + ω.1 (b, 0) (0, u)
       rw [h, map_add, LinearMap.add_apply]
     map_smul' := fun r a => LinearMap.ext fun u => by
       have h : (r • a, (0 : U)) = r • (a, 0) := by simp
       change ω.1 (r • a, 0) (0, u) = r • ω.1 (a, 0) (0, u)
       rw [h, map_smul, LinearMap.smul_apply] },
   ⟨{ toFun := fun u₁ =>
        { toFun := fun u₂ => ω.1 (0, u₁) (0, u₂)
          map_add' := fun a b => by
            have h : ((0 : V), a + b) = (0, a) + (0, b) := by simp
            rw [h, map_add]
          map_smul' := fun r a => by
            have h : ((0 : V), r • a) = r • (0, a) := by simp
            rw [h, map_smul]; rfl }
      map_add' := fun a b => LinearMap.ext fun u₂ => by
        have h : ((0 : V), a + b) = (0, a) + (0, b) := by simp
        change ω.1 (0, a + b) (0, u₂) = ω.1 (0, a) (0, u₂) + ω.1 (0, b) (0, u₂)
        rw [h, map_add, LinearMap.add_apply]
      map_smul' := fun r a => LinearMap.ext fun u₂ => by
        have h : ((0 : V), r • a) = r • (0, a) := by simp
        change ω.1 (0, r • a) (0, u₂) = r • ω.1 (0, a) (0, u₂)
        rw [h, map_smul, LinearMap.smul_apply] },
    fun u => ω.2 (0, u)⟩)

def invFunMap (R : Type) [CommRing R]
    (V : Type) [AddCommGroup V] [Module R V]
    (U : Type) [AddCommGroup U] [Module R U]
    (p : altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U) :
    altBilin R (V × U) :=
  ⟨{ toFun := fun x =>
       { toFun := fun y =>
           p.1.1 x.1 y.1 + p.2.1 x.1 y.2 - p.2.1 y.1 x.2 + p.2.2.1 x.2 y.2
         map_add' := fun y₁ y₂ => by
           simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
           ring
         map_smul' := fun r y => by
           simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
             smul_eq_mul, RingHom.id_apply]
           ring }
     map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
       change p.1.1 (x₁ + x₂).1 y.1 + p.2.1 (x₁ + x₂).1 y.2 -
         p.2.1 y.1 (x₁ + x₂).2 + p.2.2.1 (x₁ + x₂).2 y.2 =
         (p.1.1 x₁.1 y.1 + p.2.1 x₁.1 y.2 - p.2.1 y.1 x₁.2 + p.2.2.1 x₁.2 y.2) +
         (p.1.1 x₂.1 y.1 + p.2.1 x₂.1 y.2 - p.2.1 y.1 x₂.2 + p.2.2.1 x₂.2 y.2)
       simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
       ring
     map_smul' := fun r x => LinearMap.ext fun y => by
       change p.1.1 (r • x).1 y.1 + p.2.1 (r • x).1 y.2 -
         p.2.1 y.1 (r • x).2 + p.2.2.1 (r • x).2 y.2 =
         r • (p.1.1 x.1 y.1 + p.2.1 x.1 y.2 - p.2.1 y.1 x.2 + p.2.2.1 x.2 y.2)
       simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
         smul_eq_mul]
       ring },
   fun x => by
     simp only [LinearMap.coe_mk, AddHom.coe_mk, p.1.2 x.1, p.2.2.2 x.2]
     ring⟩

def altProdEquiv (R : Type) [CommRing R]
    (V : Type) [AddCommGroup V] [Module R V]
    (U : Type) [AddCommGroup U] [Module R U] :
    altBilin R (V × U) ≃ₗ[R]
      altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U where
  toFun := toFunMap R V U
  invFun := invFunMap R V U
  map_add' ω₁ ω₂ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext; exact LinearMap.ext fun v₁ => LinearMap.ext fun v₂ => rfl
    · exact LinearMap.ext fun v => LinearMap.ext fun u => rfl
    · apply Subtype.ext; exact LinearMap.ext fun u₁ => LinearMap.ext fun u₂ => rfl
  map_smul' r ω := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext; exact LinearMap.ext fun v₁ => LinearMap.ext fun v₂ => rfl
    · exact LinearMap.ext fun v => LinearMap.ext fun u => rfl
    · apply Subtype.ext; exact LinearMap.ext fun u₁ => LinearMap.ext fun u₂ => rfl
  left_inv ω := by
    apply Subtype.ext
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change ω.1 (x.1, 0) (y.1, 0) + ω.1 (x.1, 0) (0, y.2) -
      ω.1 (y.1, 0) (0, x.2) + ω.1 (0, x.2) (0, y.2) = ω.1 x y
    have hx : x = (x.1, 0) + (0, x.2) := by
      ext <;> simp
    have hy : y = (y.1, 0) + (0, y.2) := by
      ext <;> simp
    conv_rhs => rw [hx, hy]
    simp only [map_add, LinearMap.add_apply]
    have hskew : ω.1 (0, x.2) (y.1, 0) = -ω.1 (y.1, 0) (0, x.2) :=
      alt_skew ω (y.1, 0) (0, x.2)
    rw [hskew]
    ring
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext; refine LinearMap.ext fun v₁ => LinearMap.ext fun v₂ => ?_
      change p.1.1 v₁ v₂ + p.2.1 v₁ 0 - p.2.1 v₂ 0 + p.2.2.1 0 0 = p.1.1 v₁ v₂
      simp
    · refine LinearMap.ext fun v => LinearMap.ext fun u => ?_
      change p.1.1 v 0 + p.2.1 v u - p.2.1 0 0 + p.2.2.1 0 u = p.2.1 v u
      simp
    · apply Subtype.ext; refine LinearMap.ext fun u₁ => LinearMap.ext fun u₂ => ?_
      change p.1.1 0 0 + p.2.1 0 u₂ - p.2.1 0 u₁ + p.2.2.1 u₁ u₂ = p.2.2.1 u₁ u₂
      simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_363490 in
theorem OMA.solution : type_of% @OMA.S_mo_363490.main := by
  intro R _ V _ _ U _ _ H ρV ρU
  refine ⟨altProdEquiv R V U, ?_, ?_, ?_, ?_⟩
  · intro ω v₁ v₂; rfl
  · intro ω v u; rfl
  · intro ω u₁ u₂; rfl
  · intro h ω
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext; refine LinearMap.ext fun v₁ => LinearMap.ext fun v₂ => ?_
      change ω.1 ((ρV h) v₁, (ρU h) 0) ((ρV h) v₂, (ρU h) 0) = ω.1 ((ρV h) v₁, 0) ((ρV h) v₂, 0)
      simp
    · refine LinearMap.ext fun v => LinearMap.ext fun u => ?_
      change ω.1 ((ρV h) v, (ρU h) 0) ((ρV h) 0, (ρU h) u) = ω.1 ((ρV h) v, 0) (0, (ρU h) u)
      simp
    · apply Subtype.ext; refine LinearMap.ext fun u₁ => LinearMap.ext fun u₂ => ?_
      change ω.1 ((ρV h) 0, (ρU h) u₁) ((ρV h) 0, (ρU h) u₂) = ω.1 (0, (ρU h) u₁) (0, (ρU h) u₂)
      simp
