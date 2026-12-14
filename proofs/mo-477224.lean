import OMAStatements.S_mo_477224

open OMA.S_mo_477224

namespace OMA.P_mo_477224

open WittVector

variable {p : ℕ} [Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [CharP K p] [CharP L p]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

set_option maxHeartbeats 2000000 in
lemma truncMap_exists (f : K →+* L) (n : ℕ) :
    ∃ t : TruncatedWittVector p n K →+* TruncatedWittVector p n L,
      ∀ x : WittVector p K, t (truncate n x) = truncate n (WittVector.map f x) := by
  let g : WittVector p K →+* TruncatedWittVector p n L :=
    (truncate n).comp (WittVector.map f)
  have h : RingHom.ker (truncate (p := p) (R := K) n) ≤ RingHom.ker g := by
    intro x hx
    change truncate n (WittVector.map f x) = 0
    apply (mem_ker_truncate n _).mpr
    intro j hj
    rw [map_coeff, (mem_ker_truncate n x).mp hx j hj, map_zero]
  let t : TruncatedWittVector p n K →+* TruncatedWittVector p n L :=
    RingHom.liftOfRightInverse (truncate n) TruncatedWittVector.out
      TruncatedWittVector.truncateFun_out ⟨g, h⟩
  refine ⟨t, ?_⟩
  intro x
  exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ x

set_option maxHeartbeats 2000000 in
lemma cohen_map_mem {B : Set K} {C : Set L} (f : K →+* L)
    (hf : Set.MapsTo f B C) {x : WittVector p K} (hx : x ∈ cohenWitt p B) :
    WittVector.map f x ∈ cohenWitt p C := by
  rw [cohenWitt, Subring.mem_iInf] at hx ⊢
  intro n
  obtain ⟨t, ht⟩ := truncMap_exists (p := p) f (n+1)
  rw [Subring.mem_comap]
  rw [← ht]
  have h := hx n
  rw [Subring.mem_comap] at h
  rw [← Subring.mem_comap]
  apply (Subring.closure_le (s := _) (t := _)).mpr ?_ h
  intro z hz
  change t z ∈ Subring.closure _
  apply Subring.subset_closure
  rcases hz with ⟨y, rfl⟩ | ⟨b, hb, rfl⟩
  · left
    refine ⟨WittVector.map f y, ?_⟩
    change truncate (n+1) (WittVector.map (iterateFrobenius L p n) (WittVector.map f y)) =
      t (truncate (n+1) (WittVector.map (iterateFrobenius K p n) y))
    rw [ht]
    congr 1
    ext j
    simp [iterateFrobenius_def]
  · right
    refine ⟨f b, hf hb, ?_⟩
    rw [ht, map_teichmuller]

lemma fixed_coeff (z : WittVector p L)
    (hz : ∀ σ : L ≃ₐ[K] L, WittVector.map σ.toRingHom z = z) :
    ∃ y : WittVector p K, WittVector.map (algebraMap K L) y = z := by
  classical
  have h (j : ℕ) : ∃ a : K, algebraMap K L a = z.coeff j :=
    Algebra.IsInvariant.isInvariant (G := L ≃ₐ[K] L) _ fun σ => by
      simpa using congrArg (fun w : WittVector p L => w.coeff j) (hz σ)
  choose a ha using h
  refine ⟨WittVector.mk p a, ?_⟩
  ext j
  exact ha j

set_option maxHeartbeats 2000000 in
lemma finish {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (r : R →+* WittVector p K) (s : S →+* WittVector p L)
    (hs : Function.Injective s) (i : R →+* S) (hi : Function.Injective i)
    (hic : ∀ x, s (i x) = WittVector.map (algebraMap K L) (r x))
    (a : (L ≃ₐ[K] L) → S →+* S)
    (ha : ∀ σ x, s (a σ x) = WittVector.map σ.toRingHom (s x))
    (hres : Function.Surjective fun x : S => (s x).coeff 0)
    (hfix : ∀ x : S, (∀ σ, a σ x = x) → ∃ y : R, i y = x) :
    LiftsGaloisGroup p r s := by
  let act : MulSemiringAction (L ≃ₐ[K] L) S :=
    { smul := fun σ x => a σ x
      one_smul := fun x => hs (by change s (a 1 x) = s x; rw [ha]; ext j; rfl)
      mul_smul := fun σ τ x => hs (by
        change s (a (σ * τ) x) = s (a σ (a τ x))
        rw [ha, ha, ha]; ext j; rfl)
      smul_zero := fun σ => map_zero (a σ)
      smul_add := fun σ => map_add (a σ)
      smul_one := fun σ => map_one (a σ)
      smul_mul := fun σ => map_mul (a σ) }
  refine ⟨i, hi, hic, act, ha, ?_⟩
  letI : MulSemiringAction (L ≃ₐ[K] L) S := act
  letI : Algebra R S := i.toAlgebra
  letI : Algebra (FractionRing R) (FractionRing S) :=
    (IsFractionRing.map (K := FractionRing R) (L := FractionRing S) hi).toAlgebra
  letI : Algebra R (FractionRing S) := inferInstance
  letI : IsScalarTower R S (FractionRing S) := inferInstance
  letI : IsScalarTower R (FractionRing R) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply R S (FractionRing S)]
      symm
      exact IsLocalization.map_eq (M := nonZeroDivisors R) (T := nonZeroDivisors S)
        (g := i) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective i hi) x
  letI : IsGaloisGroup (L ≃ₐ[K] L) R S :=
    ⟨⟨by
      intro σ τ he
      ext l
      obtain ⟨x, hx⟩ := hres l
      have hh := congrArg (fun z : S => (s z).coeff 0) (he x)
      change (s (a σ x)).coeff 0 = (s (a τ x)).coeff 0 at hh
      simpa [ha, hx] using hh⟩,
      ⟨by
        intro σ x y
        change a σ (i x * y) = i x * a σ y
        rw [map_mul]
        congr 1
        apply hs
        rw [ha, hic]
        ext j
        simp⟩,
      ⟨hfix⟩⟩
  exact IsGaloisGroup.toFractionRing _ _ _

set_option maxHeartbeats 2000000 in
lemma cohen_fix (B : Set K) (hR : HasStrictReduction p B)
    (hS : HasStrictReduction p ((algebraMap K L) '' B))
    (x : cohenWitt p ((algebraMap K L) '' B))
    (hx : ∀ σ : L ≃ₐ[K] L, WittVector.map σ.toRingHom x.val = x.val) :
    ∃ y : cohenWitt p B, WittVector.map (algebraMap K L) y.val = x.val := by
  classical
  let C := (algebraMap K L) '' B
  obtain ⟨y, hy⟩ := fixed_coeff x.val hx
  let i : cohenWitt p B →+* cohenWitt p C :=
    ((WittVector.map (algebraMap K L)).comp (cohenWitt p B).subtype).codRestrict _
      fun z => cohen_map_mem (B := B) (C := C) (algebraMap K L) (fun b hb => ⟨b, hb, rfl⟩) z.property
  have hi (z : cohenWitt p B) : (i z).val = WittVector.map (algebraMap K L) z.val := rfl
  have happ (n : ℕ) : ∃ z : cohenWitt p B, ∃ w : cohenWitt p C,
      x = i z + w * (p : cohenWitt p C)^n ∧
      ∀ σ : L ≃ₐ[K] L, WittVector.map σ.toRingHom w.val = w.val := by
    induction n with
    | zero => exact ⟨0, x, by simp, hx⟩
    | succ n ih =>
      obtain ⟨z, w, hw, hwfix⟩ := ih
      obtain ⟨v, hv⟩ := fixed_coeff w.val hwfix
      obtain ⟨b, hb⟩ := hR.1 (v.coeff 0)
      have hk : w - i b ∈ RingHom.ker (cohenResidue p C) := by
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        change w.val.coeff 0 = (i b).val.coeff 0
        rw [hi, ← hv, map_coeff, map_coeff]
        exact congrArg (algebraMap K L) hb.symm
      rw [hS.2.1, Ideal.mem_span_singleton'] at hk
      obtain ⟨u, hu⟩ := hk
      have hp : (p : WittVector p L) ≠ 0 := by
        intro hp0
        have := congrArg (fun v : WittVector p L => v.coeff 1) hp0
        simp [coeff_p_one] at this
      refine ⟨z + b * (p : cohenWitt p B)^n, u, ?_, ?_⟩
      · have hww := sub_eq_iff_eq_add.mp hu.symm
        rw [hw, map_add, map_mul, map_pow, map_natCast, pow_succ, hww]
        ring
      · intro σ
        apply mul_right_cancel₀ hp
        have huu : u.val * (p : WittVector p L) = w.val - (i b).val :=
          congrArg Subtype.val hu
        have hib : WittVector.map σ.toRingHom (i b).val = (i b).val := by
          rw [hi]
          ext j
          simp
        calc
          _ = WittVector.map σ.toRingHom (u.val * (p : WittVector p L)) := by rw [map_mul, map_natCast]
          _ = _ := by rw [huu, map_sub, hwfix, hib, ← huu]
  refine ⟨⟨y, ?_⟩, hy⟩
  rw [cohenWitt, Subring.mem_iInf]
  intro n
  obtain ⟨z, w, hw, _⟩ := happ (n+1)
  have hz : truncate (n+1) (w.val * (p : WittVector p L)^(n+1)) = 0 :=
    (mem_ker_truncate (n+1) _).mpr fun j hj => mul_pow_charP_coeff_zero _ hj
  have he : truncate (n+1) (WittVector.map (algebraMap K L) y) =
      truncate (n+1) (WittVector.map (algebraMap K L) z.val) := by
    rw [hy, ← hi]
    have hh : x.val = (i z).val + w.val * (p : WittVector p L)^(n+1) :=
      congrArg Subtype.val hw
    rw [hh, map_add, hz, add_zero]
  have he' : truncate (n+1) y = truncate (n+1) z.val := by
    ext j
    apply (algebraMap K L).injective
    simpa using congrArg (fun t : TruncatedWittVector p (n+1) L => t.coeff j) he
  rw [Subring.mem_comap, he']
  exact (Subring.mem_iInf.mp z.property) n

end OMA.P_mo_477224

open OMA.P_mo_477224

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_477224.main := by
  intro p _ K L _ _ _ _ _ _ _
  constructor
  · apply finish (K := K) (L := L) (RingHom.id _) (RingHom.id _) (fun _ _ h => h) (WittVector.map (algebraMap K L))
      (WittVector.map_injective _ (algebraMap K L).injective) (fun _ => rfl)
      (fun σ => WittVector.map σ.toRingHom) (fun _ _ => rfl)
    · exact WittVector.coeff_surjective 0
    · exact fixed_coeff
  · intro B _ hR hS
    let C := (algebraMap K L) '' B
    let i : cohenWitt p B →+* cohenWitt p C :=
      ((WittVector.map (algebraMap K L)).comp (cohenWitt p B).subtype).codRestrict _
        fun z => cohen_map_mem (B := B) (C := C) (algebraMap K L) (fun b hb => ⟨b, hb, rfl⟩) z.property
    let a (σ : L ≃ₐ[K] L) : cohenWitt p C →+* cohenWitt p C :=
      ((WittVector.map σ.toRingHom).comp (cohenWitt p C).subtype).codRestrict _
        fun z => cohen_map_mem (B := C) (C := C) σ.toRingHom (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨b, hb, (σ.commutes b).symm⟩) z.property
    apply finish (K := K) (L := L) (cohenWitt p B).subtype (cohenWitt p C).subtype Subtype.val_injective i
      (fun x y h => Subtype.ext (WittVector.map_injective _ (algebraMap K L).injective
        (congrArg Subtype.val h))) (fun x => rfl) a (fun _ _ => rfl) hS.1
    intro x hx
    obtain ⟨y, hy⟩ := cohen_fix B hR hS x (fun σ => congrArg Subtype.val (hx σ))
    exact ⟨y, Subtype.ext hy⟩
