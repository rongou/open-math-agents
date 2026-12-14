import OMAStatements.S_mo_144802
import Mathlib

namespace OMA.W2656

open scoped TensorProduct

/-! general HH_0 lemmas -/

lemma hh0_map {k T A : Type} [Field k] [Ring T] [Algebra k T] [Ring A] [Algebra k A]
    (q : T →ₐ[k] A) (hq : Function.Surjective q)
    (bT : T ⊗[k] T →ₗ[k] T) (bA : A ⊗[k] A →ₗ[k] A)
    (hT : ∀ a c, bT (a ⊗ₜ[k] c) = a * c - c * a)
    (hA : ∀ a c, bA (a ⊗ₜ[k] c) = a * c - c * a) :
    ∃ f : (T ⧸ LinearMap.range bT) →ₗ[k] (A ⧸ LinearMap.range bA),
      Function.Surjective f ∧
      ∀ x : T, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (q x) := by
  have h : LinearMap.range bT ≤ (LinearMap.range bA).comap q.toLinearMap := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [hT]
      refine ⟨q a ⊗ₜ[k] q c, ?_⟩
      rw [hA]
      simp
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  refine ⟨Submodule.mapQ _ _ q.toLinearMap h, ?_, fun x => rfl⟩
  intro y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := hq a
  exact ⟨Submodule.Quotient.mk x, rfl⟩

lemma hh0_comm {k A : Type} [Field k] [Ring A] [Algebra k A]
    (bA : A ⊗[k] A →ₗ[k] A)
    (hA : ∀ a c, bA (a ⊗ₜ[k] c) = a * c - c * a)
    (hc : ∀ a c : A, a * c = c * a) :
    (∀ z, bA z = 0) ∧ Nonempty ((A ⧸ LinearMap.range bA) ≃ₗ[k] A) := by
  have h0 : ∀ z, bA z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => rw [hA, hc a c, sub_self]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  refine ⟨h0, ⟨Submodule.quotEquivOfEqBot _ ?_⟩⟩
  rw [LinearMap.range_eq_bot]
  exact LinearMap.ext h0

lemma quot_comm {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (r : TensorAlgebra k V → TensorAlgebra k V → Prop)
    (hr : ∀ u v : V, r (TensorAlgebra.ι k u * TensorAlgebra.ι k v -
            TensorAlgebra.ι k v * TensorAlgebra.ι k u) 0) :
    ∀ a b : RingQuot r, a * b = b * a := by
  have h1 : ∀ u v : V, Commute (RingQuot.mkAlgHom k r (TensorAlgebra.ι k u))
      (RingQuot.mkAlgHom k r (TensorAlgebra.ι k v)) := by
    intro u v
    have := RingQuot.mkAlgHom_rel k (hr u v)
    rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at this
    exact this
  have h2 : ∀ (x : TensorAlgebra k V) (u : V), Commute (RingQuot.mkAlgHom k r (TensorAlgebra.ι k u))
      (RingQuot.mkAlgHom k r x) := by
    intro x
    induction x using TensorAlgebra.induction with
    | algebraMap c =>
      intro u
      rw [AlgHom.commutes]
      exact Algebra.commute_algebraMap_right _ _
    | ι v => exact fun u => h1 u v
    | mul a b ha hb =>
      intro u
      rw [map_mul]
      exact (ha u).mul_right (hb u)
    | add a b ha hb =>
      intro u
      rw [map_add]
      exact (ha u).add_right (hb u)
  have h3 : ∀ (y x : TensorAlgebra k V), Commute (RingQuot.mkAlgHom k r y)
      (RingQuot.mkAlgHom k r x) := by
    intro y
    induction y using TensorAlgebra.induction with
    | algebraMap c =>
      intro x
      rw [AlgHom.commutes]
      exact Algebra.commute_algebraMap_left _ _
    | ι v => exact fun x => h2 x v
    | mul a b ha hb =>
      intro x
      rw [map_mul]
      exact (ha x).mul_left (hb x)
    | add a b ha hb =>
      intro x
      rw [map_add]
      exact (ha x).add_left (hb x)
  intro a b
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k r a
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k r b
  exact (h3 x y).eq

/-! part 3 -/

def r3 (k : Type) [Field k] : TensorAlgebra k (Fin 3 → k) → TensorAlgebra k (Fin 3 → k) → Prop :=
  fun x y =>
    x = TensorAlgebra.ι k (Pi.single (0 : Fin 3) (1 : k)) *
          TensorAlgebra.ι k (Pi.single (1 : Fin 3) (1 : k)) -
        TensorAlgebra.ι k (Pi.single (1 : Fin 3) (1 : k)) *
          TensorAlgebra.ι k (Pi.single (0 : Fin 3) (1 : k)) ∧ y = 0

def g3 (k : Type) [Field k] : (Fin 3 → k) →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
  (LinearMap.proj (0 : Fin 3)).smulRight (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) +
  (LinearMap.proj (2 : Fin 3)).smulRight (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k)

lemma r3_ne (k : Type) [Field k] :
    RingQuot.mkAlgHom k (r3 k) (TensorAlgebra.ι k (Pi.single (0 : Fin 3) (1 : k))) *
      RingQuot.mkAlgHom k (r3 k) (TensorAlgebra.ι k (Pi.single (2 : Fin 3) (1 : k))) ≠
    RingQuot.mkAlgHom k (r3 k) (TensorAlgebra.ι k (Pi.single (2 : Fin 3) (1 : k))) *
      RingQuot.mkAlgHom k (r3 k) (TensorAlgebra.ι k (Pi.single (0 : Fin 3) (1 : k))) := by
  intro h
  have w : ∀ ⦃x y : TensorAlgebra k (Fin 3 → k)⦄, r3 k x y →
      TensorAlgebra.lift k (g3 k) x = TensorAlgebra.lift k (g3 k) y := by
    rintro x y ⟨rfl, rfl⟩
    simp [TensorAlgebra.lift_ι_apply, g3]
  have h2 := congrArg (RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (g3 k), w⟩) h
  rw [map_mul, map_mul] at h2
  simp only [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [g3, Matrix.mul_apply] at h3

/-! part 2 -/

open AddMonoidAlgebra

def r2 (k : Type) [Field k] : TensorAlgebra k (Fin 2 → k) → TensorAlgebra k (Fin 2 → k) → Prop :=
  fun x y =>
    x = TensorAlgebra.ι k (Pi.single (0 : Fin 2) (1 : k)) *
          TensorAlgebra.ι k (Pi.single (1 : Fin 2) (1 : k)) -
        TensorAlgebra.ι k (Pi.single (1 : Fin 2) (1 : k)) *
          TensorAlgebra.ι k (Pi.single (0 : Fin 2) (1 : k)) ∧ y = 0

noncomputable def g2 (k : Type) [Field k] : (Fin 2 → k) →ₗ[k] AddMonoidAlgebra k (ℕ × ℕ) :=
  (LinearMap.proj (0 : Fin 2)).smulRight (single ((1, 0) : ℕ × ℕ) (1 : k)) +
  (LinearMap.proj (1 : Fin 2)).smulRight (single ((0, 1) : ℕ × ℕ) (1 : k))

lemma r2_w (k : Type) [Field k] : ∀ ⦃x y : TensorAlgebra k (Fin 2 → k)⦄, r2 k x y →
    TensorAlgebra.lift k (g2 k) x = TensorAlgebra.lift k (g2 k) y := by
  rintro x y ⟨rfl, rfl⟩
  rw [map_sub, map_mul, map_mul, map_zero, mul_comm, sub_self]

noncomputable def F2 (k : Type) [Field k] : RingQuot (r2 k) →ₐ[k] AddMonoidAlgebra k (ℕ × ℕ) :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (g2 k), r2_w k⟩

lemma r2_comm (k : Type) [Field k] :
    Commute (RingQuot.mkAlgHom k (r2 k) (TensorAlgebra.ι k (Pi.single (0 : Fin 2) (1 : k))))
      (RingQuot.mkAlgHom k (r2 k) (TensorAlgebra.ι k (Pi.single (1 : Fin 2) (1 : k)))) := by
  have := RingQuot.mkAlgHom_rel k (show r2 k _ 0 from ⟨rfl, rfl⟩)
  rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at this
  exact this

noncomputable def mh2 (k : Type) [Field k] : Multiplicative (ℕ × ℕ) →* RingQuot (r2 k) where
  toFun m :=
    RingQuot.mkAlgHom k (r2 k) (TensorAlgebra.ι k (Pi.single (0 : Fin 2) (1 : k))) ^ m.toAdd.1 *
    RingQuot.mkAlgHom k (r2 k) (TensorAlgebra.ι k (Pi.single (1 : Fin 2) (1 : k))) ^ m.toAdd.2
  map_one' := by simp
  map_mul' := by
    intro m n
    have h := ((r2_comm k).pow_pow n.toAdd.1 m.toAdd.2).eq
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, mul_assoc]
    rw [← mul_assoc (_ ^ m.toAdd.2), ← h, mul_assoc]

noncomputable def G2 (k : Type) [Field k] : AddMonoidAlgebra k (ℕ × ℕ) →ₐ[k] RingQuot (r2 k) :=
  AddMonoidAlgebra.lift k (RingQuot (r2 k)) (ℕ × ℕ) (mh2 k)

lemma F2_x (k : Type) [Field k] (i : Fin 2) :
    F2 k (RingQuot.mkAlgHom k (r2 k) (TensorAlgebra.ι k (Pi.single i (1 : k)))) =
      g2 k (Pi.single i 1) := by
  rw [F2, RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

noncomputable def iso2 (k : Type) [Field k] :
    RingQuot (r2 k) ≃ₐ[k] AddMonoidAlgebra k (ℕ × ℕ) := by
  refine AlgEquiv.ofAlgHom (F2 k) (G2 k) ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    · rintro ⟨a, b⟩
      simp only [AlgHom.comp_apply, G2, AddMonoidAlgebra.lift_single, one_smul, AlgHom.id_apply]
      simp only [mh2, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_mul, map_pow, F2_x]
      simp [g2, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    · ext
  · apply RingQuot.ringQuot_ext'
    apply TensorAlgebra.hom_ext
    ext i
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      LinearMap.coe_single, AlgHom.id_apply, F2_x]
    fin_cases i
    · simp [g2, G2, AddMonoidAlgebra.lift_single, mh2]
    · simp [g2, G2, AddMonoidAlgebra.lift_single, mh2]

/-! Koszul exactness -/

lemma ker_le {k M N : Type} [Field k] [AddMonoid M] [AddMonoid N] (g : M → N) (s : N → M)
    (I : Ideal (AddMonoidAlgebra k M))
    (h : ∀ m, single m (1 : k) - single (s (g m)) 1 ∈ I)
    (f : AddMonoidAlgebra k M) (hf : mapDomain g f = 0) : f ∈ I := by
  have key : ∀ f : AddMonoidAlgebra k M, f - mapDomain s (mapDomain g f) ∈ I := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [mapDomain_add, mapDomain_add]
      have e : x + y - (mapDomain s (mapDomain g x) + mapDomain s (mapDomain g y)) =
          (x - mapDomain s (mapDomain g x)) + (y - mapDomain s (mapDomain g y)) := by abel
      rw [e]
      exact I.add_mem hx hy
    | single m r =>
      rw [mapDomain_single, mapDomain_single]
      have e : single m r - single (s (g m)) r =
          r • (single m (1 : k) - single (s (g m)) 1) := by
        rw [smul_sub, smul_single, smul_single]
        simp
      rw [e]
      exact Submodule.smul_of_tower_mem I r (h m)
  have := key f
  rw [hf] at this
  simpa using this

abbrev Pe (k : Type) [Field k] := AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)

noncomputable def sxD (k : Type) [Field k] : Pe k :=
  single (1, 0, 0, 0) (1 : k) - single (0, 0, 1, 0) (1 : k)

noncomputable def syD (k : Type) [Field k] : Pe k :=
  single (0, 1, 0, 0) (1 : k) - single (0, 0, 0, 1) (1 : k)

def gmu : ℕ × ℕ × ℕ × ℕ →+ ℕ × ℕ where
  toFun := fun t : ℕ × ℕ × ℕ × ℕ => (t.1 + t.2.2.1, t.2.1 + t.2.2.2)
  map_zero' := rfl
  map_add' := fun x y => by ext <;> dsimp <;> omega

def gphi : ℕ × ℕ × ℕ × ℕ →+ ℕ × ℕ × ℕ where
  toFun := fun t : ℕ × ℕ × ℕ × ℕ => (t.1 + t.2.2.1, t.2.1, t.2.2.2)
  map_zero' := rfl
  map_add' := fun x y => by ext <;> dsimp <;> omega

lemma mono_eq (k : Type) [Field k] (a b c d : ℕ) :
    (single (a, b, c, d) (1 : k) : Pe k) =
      single (1, 0, 0, 0) (1 : k) ^ a * single (0, 1, 0, 0) (1 : k) ^ b *
        single (0, 0, 1, 0) (1 : k) ^ c * single (0, 0, 0, 1) (1 : k) ^ d := by
  simp [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]

lemma mono2 (k : Type) [Field k] (m : ℕ × ℕ × ℕ × ℕ) :
    (single m (1 : k) : Pe k) -
      single ((fun t : ℕ × ℕ => (t.1, t.2, 0, 0)) (gmu m)) 1 ∈
      Ideal.span {sxD k, syD k} := by
  obtain ⟨a, b, c, d⟩ := m
  rw [← Ideal.Quotient.eq]
  have hx : Ideal.Quotient.mk (Ideal.span {sxD k, syD k}) (single (1, 0, 0, 0) (1 : k)) =
      Ideal.Quotient.mk (Ideal.span {sxD k, syD k}) (single (0, 0, 1, 0) (1 : k)) := by
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (by simp [sxD])
  have hy : Ideal.Quotient.mk (Ideal.span {sxD k, syD k}) (single (0, 1, 0, 0) (1 : k)) =
      Ideal.Quotient.mk (Ideal.span {sxD k, syD k}) (single (0, 0, 0, 1) (1 : k)) := by
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (by simp [syD])
  show Ideal.Quotient.mk _ (single (a, b, c, d) (1 : k)) =
    Ideal.Quotient.mk _ (single (a + c, b + d, 0, 0) (1 : k))
  rw [mono_eq k a b c d, mono_eq k (a + c) (b + d) 0 0]
  simp only [map_mul, map_pow, hx, hy, pow_add, pow_zero, mul_one]
  ring

lemma mono1 (k : Type) [Field k] (m : ℕ × ℕ × ℕ × ℕ) :
    (single m (1 : k) : Pe k) -
      single ((fun t : ℕ × ℕ × ℕ => (t.1, t.2.1, 0, t.2.2)) (gphi m)) 1 ∈
      Ideal.span {sxD k} := by
  obtain ⟨a, b, c, d⟩ := m
  rw [← Ideal.Quotient.eq]
  have hx : Ideal.Quotient.mk (Ideal.span {sxD k}) (single (1, 0, 0, 0) (1 : k)) =
      Ideal.Quotient.mk (Ideal.span {sxD k}) (single (0, 0, 1, 0) (1 : k)) := by
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (by simp [sxD])
  show Ideal.Quotient.mk _ (single (a, b, c, d) (1 : k)) =
    Ideal.Quotient.mk _ (single (a + c, b, 0, d) (1 : k))
  rw [mono_eq k a b c d, mono_eq k (a + c) b 0 d]
  simp only [map_mul, map_pow, hx, pow_add, pow_zero, mul_one]
  ring

lemma mu_sx (k : Type) [Field k] : mapDomainAlgHom k k gmu (sxD k) = 0 := by
  rw [sxD, map_sub]
  simp [gmu, mapDomain_single]

lemma mu_sy (k : Type) [Field k] : mapDomainAlgHom k k gmu (syD k) = 0 := by
  rw [syD, map_sub]
  simp [gmu, mapDomain_single]

lemma single_ne {k M : Type} [Field k] [DecidableEq M] (a b : M) (h : a ≠ b) :
    (single a (1 : k) : AddMonoidAlgebra k M) - single b 1 ≠ 0 := by
  intro e
  rw [sub_eq_zero] at e
  have := congrArg (fun f => f.coeff a) e
  simp [Finsupp.single_apply, h, Ne.symm h] at this

lemma sx_ne (k : Type) [Field k] : sxD k ≠ 0 := single_ne _ _ (by decide)

lemma K1 (k : Type) [Field k] (f : Pe k) (hf : mapDomainAlgHom k k gmu f = 0) :
    ∃ u v, f = sxD k * u + syD k * v := by
  have h := ker_le (k := k) gmu (fun t : ℕ × ℕ => (t.1, t.2, 0, 0))
    (Ideal.span {sxD k, syD k}) (mono2 k) f hf
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp h
  exact ⟨u, v, by rw [← e]; ring⟩

lemma K1' (k : Type) [Field k] (u v : Pe k) :
    mapDomainAlgHom k k gmu (sxD k * u + syD k * v) = 0 := by
  rw [map_add, map_mul, map_mul, mu_sx, mu_sy]
  simp

lemma K2 (k : Type) [Field k] (u v : Pe k) (h : sxD k * u + syD k * v = 0) :
    ∃ w, u = -syD k * w ∧ v = sxD k * w := by
  have h1 := congrArg (mapDomainAlgHom k k gphi) h
  have hsx : mapDomainAlgHom k k gphi (sxD k) = 0 := by
    rw [sxD, map_sub]
    simp [gphi, mapDomain_single]
  have hsy : mapDomainAlgHom k k gphi (syD k) ≠ 0 := by
    have e : mapDomainAlgHom k k gphi (syD k) =
        single ((0, 1, 0) : ℕ × ℕ × ℕ) (1 : k) - single (0, 0, 1) 1 := by
      rw [syD, map_sub]
      simp [gphi, mapDomain_single]
    rw [e]
    exact single_ne _ _ (by decide)
  rw [map_add, map_mul, map_mul, hsx, zero_mul, zero_add, map_zero] at h1
  have hv : mapDomainAlgHom k k gphi v = 0 := (mul_eq_zero.mp h1).resolve_left hsy
  have hv' := ker_le (k := k) gphi (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1, 0, t.2.2))
    (Ideal.span {sxD k}) (mono1 k) v hv
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hv'
  refine ⟨w, ?_, mul_comm _ _⟩
  have h2 : sxD k * (u + syD k * w) = 0 := by rw [← h]; ring
  have h3 := (mul_eq_zero.mp h2).resolve_left (sx_ne k)
  linear_combination h3

end OMA.W2656

open scoped TensorProduct in
open OMA.W2656 in
theorem OMA.solution : type_of% @OMA.S_mo_144802.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ V _ _ S
    intro rS AS b1T b1S
    refine ⟨hh0_map (RingQuot.mkAlgHom k rS) (RingQuot.mkAlgHom_surjective k rS) b1T b1S
      (fun a c => rfl) (fun a c => rfl), ?_⟩
    intro hS
    have hc : ∀ a b : AS, a * b = b * a :=
      quot_comm rS (fun u v => ⟨(u, v), by rw [hS]; trivial, rfl, rfl⟩)
    exact ⟨hc, hh0_comm b1S (fun a c => rfl) hc⟩
  · intro k _
    intro V2 e0 e1 r2 P Pe μAlg μ sx sy d1 d2 d1bar d2bar
    have hsx : μ sx = 0 := mu_sx k
    have hsy : μ sy = 0 := mu_sy k
    have hd1 : ∀ uv, d1bar uv = 0 := by
      intro uv
      show μ sx * uv.1 + μ sy * uv.2 = 0
      rw [hsx, hsy]
      simp
    have hd2 : ∀ w, d2bar w = 0 := by
      intro w
      show ((-μ sy * w, μ sx * w) : P × P) = 0
      rw [hsx, hsy]
      simp
    have hk1 : LinearMap.ker d1bar = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.ext hd1)
    have hk2 : LinearMap.ker d2bar = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.ext hd2)
    have hr1 : LinearMap.range d1bar = ⊥ := LinearMap.range_eq_bot.mpr (LinearMap.ext hd1)
    have hr2 : LinearMap.range d2bar = ⊥ := LinearMap.range_eq_bot.mpr (LinearMap.ext hd2)
    refine ⟨⟨iso2 k⟩, ?_, ?_, ?_, ?_, hd1, hd2, ⟨Submodule.quotEquivOfEqBot _ hr1⟩, ?_,
      ⟨(LinearEquiv.ofEq _ _ hk2).trans Submodule.topEquiv⟩⟩
    · intro p
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, map_zero _⟩
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add _ _ _⟩
      | single m r =>
        exact ⟨AddMonoidAlgebra.single (m.1, m.2, 0, 0) r,
          (AddMonoidAlgebra.mapDomain_single).trans (by simp)⟩
    · apply le_antisymm
      · intro f hf
        obtain ⟨u, v, h⟩ := K1 k f hf
        exact ⟨(u, v), h.symm⟩
      · rintro _ ⟨uv, rfl⟩
        exact K1' k uv.1 uv.2
    · apply le_antisymm
      · intro uv h
        obtain ⟨w, h1, h2⟩ := K2 k uv.1 uv.2 h
        exact ⟨w, Prod.ext h1.symm h2.symm⟩
      · rintro _ ⟨w, rfl⟩
        show sx * (-sy * w) + sy * (sx * w) = 0
        ring
    · intro a b h
      have h' : sx * a = sx * b := congrArg Prod.snd h
      exact mul_left_cancel₀ (sx_ne k) h'
    · have hb : (LinearMap.range d2bar).comap (LinearMap.ker d1bar).subtype = ⊥ := by
        rw [hr2, Submodule.comap_bot, Submodule.ker_subtype]
      exact ⟨(Submodule.quotEquivOfEqBot _ hb).trans
        ((LinearEquiv.ofEq _ _ hk1).trans Submodule.topEquiv)⟩
  · intro k _
    intro V3 e0 e1 e2 r3 A3 q3 b1A3
    have hne := r3_ne k
    refine ⟨?_, hne, ?_⟩
    · have := RingQuot.mkAlgHom_rel k (show r3 _ 0 from ⟨rfl, rfl⟩)
      rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at this
      exact this
    · intro hinj
      have h0 : Submodule.mkQ (LinearMap.range b1A3)
          (q3 (TensorAlgebra.ι k e0) * q3 (TensorAlgebra.ι k e2) -
            q3 (TensorAlgebra.ι k e2) * q3 (TensorAlgebra.ι k e0)) =
          Submodule.mkQ (LinearMap.range b1A3) 0 := by
        rw [map_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          ⟨q3 (TensorAlgebra.ι k e0) ⊗ₜ[k] q3 (TensorAlgebra.ι k e2), rfl⟩
      exact hne (sub_eq_zero.mp (hinj h0))
