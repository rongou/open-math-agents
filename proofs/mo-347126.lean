import OMAStatements.S_mo_347126
import Mathlib

-- Problem: mo-347126
-- Upstream: https://mathoverflow.net/questions/347126
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_347126
open OMA.S_mo_347126

section General
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem cd_ext {f g : ContDual R}
    (h : ∀ x, f.toAddMonoidHom x = g.toAddMonoidHom x) : f = g := by
  cases f; cases g
  congr 1
  exact AddMonoidHom.ext h

theorem cd_zero (f : ContDual R) :
    f = 0 ↔ ∀ x, f.toAddMonoidHom x = 0 := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    exact cd_ext h

theorem cd_smul (r : R) (f : ContDual R) (x : R) :
    (r • f).toAddMonoidHom x = f.toAddMonoidHom (r * x) := rfl

theorem cd_add (f g : ContDual R) (x : R) :
    (f + g).toAddMonoidHom x = f.toAddMonoidHom x + g.toAddMonoidHom x := rfl

theorem cd_ann (f : ContDual R) (J : Ideal R) :
    (∀ r ∈ J, r • f = 0) ↔ ∀ x ∈ J, f.toAddMonoidHom x = 0 := by
  constructor
  · intro h x hx
    simpa [cd_smul] using (cd_zero _).mp (h x hx) 1
  · intro h r hr
    exact (cd_zero _).mpr fun x => h (r * x) (J.mul_mem_right x hr)

theorem essential (f : ContDual R) (hf : f ≠ 0) :
    ∃ r : R, r • f ≠ 0 ∧ ∀ m ∈ IsLocalRing.maximalIdeal R, m • (r • f) = 0 := by
  classical
  let M := IsLocalRing.maximalIdeal R
  let P (n : ℕ) := ∀ r ∈ M ^ n, r • f = 0
  have hP : ∃ n, P n := by
    obtain ⟨n, hn⟩ := f.continuous
    exact ⟨n, (cd_ann f _).mpr hn⟩
  have hmin := Nat.find_spec hP
  have hn : Nat.find hP ≠ 0 := by
    intro h
    have h' : P 0 := h ▸ hmin
    exact hf (by simpa using h' 1 (by simp [M]))
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 := ⟨Nat.find hP - 1, by omega⟩
  have hfail : ¬ P k := fun h => by have := Nat.find_min' hP h; omega
  dsimp [P] at hfail
  push Not at hfail
  obtain ⟨r, hr, hne⟩ := hfail
  refine ⟨r, hne, fun m hm => ?_⟩
  rw [smul_smul]
  apply hmin
  rw [hk, pow_succ']
  exact Ideal.mul_mem_mul hm hr

theorem character_baer : Module.Baer ℤ QModZ :=
  Module.Baer.of_divisible QModZ

theorem extend_from_ker {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : A →+ QModZ) (h : f.ker ≤ g.ker) :
    ∃ b : B →+ QModZ, b.comp f = g := by
  let e := QuotientAddGroup.quotientKerEquivRange f
  let g' := (QuotientAddGroup.lift f.ker g h).comp e.symm.toAddMonoidHom
  obtain ⟨b, hb⟩ := character_baer.extension_property_addMonoidHom
    f.range.subtype Subtype.val_injective g'
  refine ⟨b, AddMonoidHom.ext fun a => ?_⟩
  have hh := DFunLike.congr_fun hb (f.rangeRestrict a)
  change b (f a) = g' (f.rangeRestrict a) at hh
  change b (f a) = g a
  rw [hh]
  change (QuotientAddGroup.lift f.ker g h) (e.symm (f.rangeRestrict a)) = g a
  have he : e (QuotientAddGroup.mk' f.ker a) = f.rangeRestrict a := rfl
  rw [← he, e.symm_apply_apply]
  rfl

theorem uniform_cont [IsNoetherianRing R] (I : Ideal R) (g : I →ₗ[R] ContDual R) :
    ∃ n : ℕ, ∀ x : I, ∀ r ∈ (IsLocalRing.maximalIdeal R)^n, r • g x = 0 := by
  classical
  let M := IsLocalRing.maximalIdeal R
  have hfg : (⊤ : Submodule R I).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hfg
  choose n hn using fun x : I => (g x).continuous
  let N := s.sup n
  refine ⟨N, fun x r hr => ?_⟩
  have hspan : x ∈ Submodule.span R (↑s : Set I) := by rw [hs]; trivial
  induction hspan using Submodule.span_induction with
  | mem a ha =>
    have ha' : n a ≤ N := Finset.le_sup (f := n) ha
    exact (cd_ann (g a) _).mpr (hn a) r (Ideal.pow_le_pow_right ha' hr)
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, smul_add, ha, hb]
  | smul a b _ hb => rw [map_smul, smul_comm, hb, smul_zero]

theorem dual_injective [IsNoetherianRing R] : Module.Injective R (ContDual R) := by
  classical
  apply Module.Baer.injective
  intro I g
  let M := IsLocalRing.maximalIdeal R
  obtain ⟨n, hn⟩ := uniform_cont I g
  obtain ⟨k, hk⟩ := M.exists_pow_inf_eq_pow_smul (M := R) I
  let J := M ^ (k+n)
  have hAR : J ⊓ I ≤ M ^ n • I := by
    have hh := hk (k+n) (by omega)
    rw [show k+n-k = n by omega] at hh
    have htop (l : ℕ) : M^l • (⊤ : Ideal R) = M^l := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [htop (k+n), htop k] at hh
    rw [show J ⊓ I = M^n • (M^k ⊓ I) from hh]
    exact Submodule.smul_le.mpr fun r hr z hz => Submodule.smul_mem_smul hr hz.2
  let v : I →+ QModZ :=
    { toFun := fun x => (g x).toAddMonoidHom 1
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro a b; rw [map_add]; rfl }
  let j : I →+ R ⧸ J := (Ideal.Quotient.mk J).toAddMonoidHom.comp I.subtype.toAddMonoidHom
  have hker : j.ker ≤ v.ker := by
    intro x hx
    have hxJ : (x : R) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hx' : (x : R) ∈ M^n • I := hAR ⟨hxJ, x.property⟩
    change v x = 0
    have H : M^n • I ≤ Submodule.map I.subtype (LinearMap.ker g) := by
      rw [Submodule.smul_le]
      intro r hr z hz
      refine Submodule.mem_map.mpr ⟨r • (⟨z,hz⟩ : I), ?_, rfl⟩
      rw [LinearMap.mem_ker, map_smul, hn _ _ hr]
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (H hx')
    have hxy : y = x := Subtype.ext he
    subst y
    change (g x).toAddMonoidHom 1 = 0
    rw [LinearMap.mem_ker.mp hy]
    rfl
  obtain ⟨b, hb⟩ := extend_from_ker j v hker
  let f : ContDual R :=
    ⟨b.comp (Ideal.Quotient.mk J).toAddMonoidHom, ⟨k+n, fun x hx => by
      change b (Ideal.Quotient.mk J x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]⟩⟩
  refine ⟨LinearMap.toSpanSingleton R _ f, fun x hx => ?_⟩
  apply cd_ext
  intro y
  change f.toAddMonoidHom (x*y) = (g ⟨x,hx⟩).toAddMonoidHom y
  have hxy := DFunLike.congr_fun hb (y • (⟨x,hx⟩ : I))
  change f.toAddMonoidHom (y*x) = (g (y • (⟨x,hx⟩ : I))).toAddMonoidHom 1 at hxy
  rw [map_smul, cd_smul, mul_one, mul_comm y x] at hxy
  exact hxy

end General
end OMA.Aux_mo_347126

namespace OMA.Aux_mo_347126
open OMA.S_mo_347126

theorem finite_characters (K : Type) [Field K] [Finite K] :
    ∃ c : K →+ QModZ, c 1 ≠ 0 ∧
      Function.Bijective (fun a : K => c.comp (AddMonoidHom.mulLeft a)) := by
  classical
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let b := Module.finBasis (ZMod p) K
  obtain ⟨cc, hcc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (one_ne_zero : (1 : K) ≠ 0)
  let c : K →+ QModZ := cc
  have hc : c 1 ≠ 0 := hcc
  let f : K → (K →+ QModZ) := fun a => c.comp (AddMonoidHom.mulLeft a)
  have hf : Function.Injective f := by
    intro a a' h
    by_contra hne
    have ht := DFunLike.congr_fun h (a-a')⁻¹
    change c (a * (a-a')⁻¹) = c (a' * (a-a')⁻¹) at ht
    apply hc
    rw [← mul_inv_cancel₀ (sub_ne_zero.mpr hne), sub_mul, map_sub, ht, sub_self]
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  let d := Module.finrank (ZMod p) K
  have he : ∀ (χ : K →+ QModZ) (i : Fin d),
      ∃ j : Fin p, ((((j.val : ℚ) / (p : ℚ) * 1 : ℚ)) : AddCircle (1 : ℚ)) = χ (b i) := by
    intro χ i
    have hz : p • χ (b i) = 0 := by
      rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, map_zero]
    obtain ⟨j, hj, h⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hp).mp hz
    exact ⟨⟨j,hj⟩, h⟩
  choose F hF using he
  have hF_inj : Function.Injective F := by
    intro χ ψ h
    ext x
    have hb (i : Fin d) : χ (b i) = ψ (b i) := by
      rw [← hF χ i, ← hF ψ i, h]
    rw [← b.sum_repr x, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (b.repr x i)
    rw [← hz, Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul, hb]
  let : Finite (K →+ QModZ) := Finite.of_injective F hF_inj
  have hcard : Nat.card K = Nat.card (Fin d → Fin p) := by
    calc
      Nat.card K = Nat.card (Fin d → ZMod p) := Nat.card_congr b.equivFun.toEquiv
      _ = Nat.card (Fin d → Fin p) := by simp
  have hle := Nat.card_le_card_of_injective F hF_inj
  have hge := Nat.card_le_card_of_injective f hf
  exact ⟨c, hc, (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by omega⟩⟩

section General
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem finite_socle [Finite (IsLocalRing.ResidueField R)] :
    ∃ ι : IsLocalRing.ResidueField R →ₗ[R] ContDual R,
      Function.Injective ι ∧
      ∀ f : ContDual R, (∀ m ∈ IsLocalRing.maximalIdeal R, m • f = 0) →
        f ∈ LinearMap.range ι := by
  let K := IsLocalRing.ResidueField R
  let q := IsLocalRing.residue R
  obtain ⟨c, hc, hb⟩ := finite_characters K
  let ι : K →ₗ[R] ContDual R :=
    { toFun := fun a => ⟨(c.comp (AddMonoidHom.mulLeft a)).comp q.toAddMonoidHom,
          ⟨1, fun x hx => by
            rw [pow_one] at hx
            change c (a * q x) = 0
            rw [(IsLocalRing.residue_eq_zero_iff x).mpr hx, mul_zero, map_zero]⟩⟩
      map_add' := by
        intro a b
        apply cd_ext
        intro x
        change c ((a+b) * q x) = c (a * q x) + c (b * q x)
        rw [add_mul, map_add]
      map_smul' := by
        intro r a
        apply cd_ext
        intro x
        change c ((r • a) * q x) = c (a * q (r*x))
        rw [Algebra.smul_def, map_mul q]
        change c ((q r * a) * q x) = c (a * (q r * q x))
        rw [mul_comm (q r) a, mul_assoc] }
  refine ⟨ι, ?_, ?_⟩
  · intro a b h
    apply hb.1
    ext x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    exact congrArg (fun f : ContDual R => f.toAddMonoidHom r) h
  · intro f hf
    have hker : q.toAddMonoidHom.ker ≤ f.toAddMonoidHom.ker := by
      intro x hx
      exact (cd_ann f _).mp hf x ((IsLocalRing.residue_eq_zero_iff x).mp hx)
    let χ : K →+ QModZ := QuotientAddGroup.lift (IsLocalRing.maximalIdeal R).toAddSubgroup
      f.toAddMonoidHom (fun x hx => hker ((IsLocalRing.residue_eq_zero_iff x).mpr hx))
    obtain ⟨a, ha⟩ := hb.2 χ
    refine ⟨a, cd_ext fun x => ?_⟩
    change c (a * q x) = f.toAddMonoidHom x
    exact DFunLike.congr_fun ha (q x)

theorem finite_hull [Finite (IsLocalRing.ResidueField R)] :
      ∃ ι : IsLocalRing.ResidueField R →ₗ[R] ContDual R,
        Function.Injective ι ∧
        ∀ N : Submodule R (ContDual R), N ≠ ⊥ → (N ⊓ LinearMap.range ι) ≠ ⊥ := by
  obtain ⟨ι, hi, hs⟩ := finite_socle (R := R)
  refine ⟨ι, hi, fun N hN => ?_⟩
  obtain ⟨f, hf, hne⟩ := (Submodule.ne_bot_iff N).mp hN
  obtain ⟨r, hr, h⟩ := essential f hne
  exact (Submodule.ne_bot_iff _).mpr ⟨r • f, ⟨N.smul_mem r hf, hs _ h⟩, hr⟩

theorem aut_refl (φ : ContDual R) : ContDual.autAction (RingEquiv.refl R) φ = φ := by
  apply cd_ext
  intro x
  rfl

theorem aut_comp (σ τ : R ≃+* R) (φ : ContDual R) :
    ContDual.autAction (τ.trans σ) φ = ContDual.autAction σ (ContDual.autAction τ φ) := by
  apply cd_ext
  intro x
  rfl

theorem aut_add (σ : R ≃+* R) (φ ψ : ContDual R) :
    ContDual.autAction σ (φ + ψ) = ContDual.autAction σ φ + ContDual.autAction σ ψ := by
  apply cd_ext
  intro x
  rfl

theorem aut_smul (σ : R ≃+* R) (r : R) (φ : ContDual R) :
    ContDual.autAction σ (r • φ) = σ r • ContDual.autAction σ φ := by
  apply cd_ext
  intro x
  change φ.toAddMonoidHom (r * σ.symm x) = φ.toAddMonoidHom (σ.symm (σ r * x))
  rw [map_mul σ.symm, RingEquiv.symm_apply_apply]

theorem aut_socle (σ : R ≃+* R) (φ : ContDual R)
    (h : ∀ m ∈ IsLocalRing.maximalIdeal R, m • φ = 0) :
    ∀ m ∈ IsLocalRing.maximalIdeal R, m • ContDual.autAction σ φ = 0 := by
  intro m hm
  have hm' : σ.symm m ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal] at hm ⊢
    intro hu
    apply hm
    simpa using hu.map σ.toRingHom
  rw [← σ.apply_symm_apply m, ← aut_smul, h _ hm']
  exact cd_ext fun x => rfl

end General
end OMA.Aux_mo_347126

namespace OMA.Aux_mo_347126
open OMA.S_mo_347126

section Localized
variable (p : ℕ) [hp : Fact p.Prime]
variable [hP : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime]
variable (R : Type) [CommRing R] [Algebra ℤ R]
  [hL : IsLocalization.AtPrime R (Ideal.span ({(p : ℤ)} : Set ℤ))] [IsLocalRing R]

omit hp in
theorem loc_max :
    IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)}) R,
    Ideal.map_span, Set.image_singleton, map_natCast]

omit hp in
theorem loc_pow (n : ℕ) :
    IsLocalRing.maximalIdeal R ^ n = Ideal.span ({(p : R)^n} : Set R) := by
  rw [loc_max p R, Ideal.span_singleton_pow]

theorem loc_coprime (b : ℤ) (hb : b ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl)
    (n : ℕ) : IsCoprime b ((p : ℤ)^n) := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hnd : ¬ (p : ℤ) ∣ b := by
    intro h
    exact hb (Ideal.mem_span_singleton.mpr h)
  exact ((hprime.coprime_iff_not_dvd.mpr hnd).symm).pow_right

include hp hL in
theorem loc_congr_int (n : ℕ) (x : R) :
    ∃ a : ℤ, x - (a : R) ∈ IsLocalRing.maximalIdeal R ^ n := by
  obtain ⟨⟨a,b⟩, hx⟩ := IsLocalization.surj
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl x
  change x * (algebraMap ℤ R (b : ℤ)) = algebraMap ℤ R a at hx
  have hmap : algebraMap ℤ R = Int.castRingHom R := Subsingleton.elim _ _
  rw [hmap] at hx
  change x * ((b : ℤ) : R) = (a : R) at hx
  obtain ⟨u,v,huv⟩ := loc_coprime p b b.property n
  have hR := congrArg (Int.castRingHom R) huv
  simp only [map_add, map_mul, map_pow, map_natCast, map_one] at hR
  change (u : R) * ((b : ℤ) : R) + (v : R) * (p : R)^n = 1 at hR
  refine ⟨u*a, ?_⟩
  rw [loc_pow p R, Ideal.mem_span_singleton]
  refine ⟨(v : R) * x, ?_⟩
  push_cast
  calc
    x - (u : R) * (a : R) = x * (1 - (u : R) * (b : ℤ)) := by rw [← hx]; ring
    _ = (p : R)^n * ((v : R) * x) := by
      have hh : 1 - (u : R) * (b : ℤ) = (v : R) * (p : R)^n := by linear_combination -hR
      rw [hh]
      ring

omit hp in
theorem loc_p_mem : (p : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [loc_max p R]
  exact Ideal.subset_span (Set.mem_singleton _)

include hp hL in
theorem loc_residue_finite : Finite (IsLocalRing.ResidueField R) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let e := Int.quotientSpanNatEquivZMod p
  let : Finite (ℤ ⧸ P) := Finite.of_injective e e.injective
  let q := (IsLocalRing.residue R).comp (Int.castRingHom R)
  have hz : ∀ a ∈ P, q a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change IsLocalRing.residue R (((p : ℤ)*b : ℤ) : R) = 0
    push_cast
    rw [map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr (loc_p_mem p R), zero_mul]
  let f := Ideal.Quotient.lift P q hz
  apply Finite.of_surjective f
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := loc_congr_int p R 1 x
  rw [pow_one] at ha
  refine ⟨Ideal.Quotient.mk P a, ?_⟩
  change IsLocalRing.residue R (a : R) = IsLocalRing.residue R x
  have hh := (IsLocalRing.residue_eq_zero_iff _).mpr ha
  rw [map_sub, sub_eq_zero] at hh
  exact hh.symm

include hp hL in
theorem loc_no_residue_map [CharZero R] : IsEmpty (IsLocalRing.ResidueField R →+* R) := by
  refine ⟨fun f => ?_⟩
  have hz : (p : IsLocalRing.ResidueField R) = 0 := by
    simpa only [map_natCast] using (IsLocalRing.residue_eq_zero_iff _).mpr (loc_p_mem p R)
  have h := congrArg f hz
  rw [map_natCast, map_zero] at h
  exact hp.out.ne_zero (Nat.cast_eq_zero.mp h)

noncomputable def loc_to_zmod (n : ℕ) : R →+* ZMod (p^n) :=
  IsLocalization.lift (M := (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl)
    (g := Int.castRingHom (ZMod (p^n))) fun b => by
      obtain ⟨u,v,h⟩ := loc_coprime p b b.property n
      have h' := congrArg (Int.castRingHom (ZMod (p^n))) h
      simp only [map_add, map_mul, map_pow, map_natCast, map_one] at h'
      have hz : (p : ZMod (p^n))^n = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hz, mul_zero, add_zero] at h'
      exact IsUnit.of_mul_eq_one _ (mul_comm _ _ |>.trans h')

theorem loc_to_zmod_power_zero (n : ℕ) (x : R)
    (hx : x ∈ IsLocalRing.maximalIdeal R ^ n) : loc_to_zmod p R n x = 0 := by
  rw [loc_pow p R, Ideal.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem loc_eval :
      ∃ eval1 : ContDual R →+ QModZ,
        (∀ φ : ContDual R, eval1 φ = φ.toAddMonoidHom 1) ∧
        Function.Injective eval1 ∧
        ∀ z : QModZ, (∃ φ : ContDual R, eval1 φ = z) ↔ ∃ n : ℕ, (p ^ n) • z = 0 := by
  let eval1 : ContDual R →+ QModZ :=
    { toFun := fun f => f.toAddMonoidHom 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨eval1, fun _ => rfl, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero eval1).mpr
    intro f hf
    change f.toAddMonoidHom 1 = 0 at hf
    obtain ⟨n, hn⟩ := f.continuous
    apply (cd_zero f).mpr
    intro x
    obtain ⟨a, ha⟩ := loc_congr_int p R n x
    have hh := hn _ ha
    rw [map_sub, sub_eq_zero] at hh
    rw [hh, ← zsmul_one, map_zsmul, hf, smul_zero]
  · intro z
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨n, hn⟩ := f.continuous
      refine ⟨n, ?_⟩
      change (p^n) • f.toAddMonoidHom 1 = 0
      rw [← map_nsmul, nsmul_one, Nat.cast_pow]
      apply hn
      rw [loc_pow p R]
      exact Ideal.subset_span (Set.mem_singleton _)
    · rintro ⟨n, hn⟩
      let h : ℤ →+ QModZ := (LinearMap.toSpanSingleton ℤ QModZ z).toAddMonoidHom
      have hh : h (p^n : ℕ) = 0 := by
        change ((p^n : ℕ) : ℤ) • z = 0
        rw [natCast_zsmul]
        exact hn
      let χ : ZMod (p^n) →+ QModZ := ZMod.lift (p^n) ⟨h,hh⟩
      let f : ContDual R := ⟨χ.comp (loc_to_zmod p R n).toAddMonoidHom,
        ⟨n, fun x hx => by
          change χ (loc_to_zmod p R n x) = 0
          rw [loc_to_zmod_power_zero p R n x hx, map_zero]⟩⟩
      refine ⟨f, ?_⟩
      change χ (loc_to_zmod p R n 1) = z
      rw [map_one]
      have hone : ((1 : ℤ) : ZMod (p^n)) = 1 := Int.cast_one
      rw [← hone]
      change ZMod.lift (p^n) ⟨h,hh⟩ ((1 : ℤ) : ZMod (p^n)) = z
      rw [ZMod.lift_coe]
      exact one_zsmul z

end Localized
end OMA.Aux_mo_347126

open OMA.S_mo_347126 OMA.Aux_mo_347126 in
theorem OMA.solution : type_of% @OMA.S_mo_347126.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _
    exact ⟨dual_injective, fun f hf => essential f hf⟩
  · intro R _ _ _ _
    exact ⟨dual_injective, finite_hull⟩
  · intro R _ _
    exact ⟨aut_refl, aut_comp, aut_add, aut_smul, aut_socle⟩
  · intro p hp
    have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp.out)
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    let Rp := Localization.AtPrime P
    have : CharZero Rp := charZero_of_injective_algebraMap
      (IsLocalization.injective Rp P.primeCompl_le_nonZeroDivisors)
    have : Finite (IsLocalRing.ResidueField Rp) := loc_residue_finite p Rp
    exact ⟨inferInstance, loc_no_residue_map p Rp, dual_injective, finite_hull, loc_eval p Rp⟩
