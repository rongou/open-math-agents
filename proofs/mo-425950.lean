import OMAStatements.S_mo_425950
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TensorProduct Polynomial
open scoped Pointwise
universe u
namespace OMA.Aux425950
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev k := ULift.{u} (ZMod p)
abbrev K := AlgebraicClosure (ULift.{u} (ZMod p))
noncomputable instance (priority := high) modKK : Module (k.{u} p) (K.{u} p) := Algebra.toModule

lemma k_pow (c : k.{u} p) : c ^ p = c := by
  cases c with | up z => exact congrArg ULift.up (ZMod.pow_card z)

noncomputable def frobAlg : K.{u} p →ₐ[k.{u} p] K.{u} p :=
  { frobenius (K.{u} p) p with
    commutes' := fun c => by
      change (algebraMap (k.{u} p) (K.{u} p) c) ^ p = _
      rw [← map_pow, k_pow] }

lemma frobAlg_apply (x : K.{u} p) : frobAlg p x = x ^ p := rfl

lemma fixed_mem_range (x : K.{u} p) (hx : x ^ p = x) :
    ∃ c : k.{u} p, algebraMap (k.{u} p) (K.{u} p) c = x := by
  by_contra hne
  push Not at hne
  classical
  let P : (K.{u} p)[X] := X ^ p - X
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (K.{u} p) hp1
  let s : Finset (K.{u} p) := insert x (Finset.univ.image (algebraMap (k.{u} p) (K.{u} p)))
  have hsub : s ⊆ P.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp only [P, IsRoot, eval_sub, eval_pow, eval_X]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [hx, sub_self]
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← map_pow, k_pow, sub_self]
  have hcard : s.card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      (algebraMap (k.{u} p) (K.{u} p)).injective, Finset.card_univ]
    · simp [ZMod.card]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hne
  have h1 := Finset.card_le_card hsub
  have h2 := (Multiset.toFinset_card_le P.roots).trans (card_roots' P)
  have h3 : P.natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq (K.{u} p) hp1
  omega

variable (A : Type u) [CommRing A] [Algebra (k.{u} p) A]

noncomputable def tau : A ⊗[k.{u} p] K.{u} p →ₐ[A] A ⊗[k.{u} p] K.{u} p :=
  Algebra.TensorProduct.map (AlgHom.id A A) (frobAlg p)

lemma tau_tmul (a : A) (c : K.{u} p) : tau p A (a ⊗ₜ c) = a ⊗ₜ (c ^ p) := rfl

lemma fixed_points (x : A ⊗[k.{u} p] K.{u} p) (hx : tau p A x = x) :
    ∃ a : A, x = a ⊗ₜ 1 := by
  let L : K.{u} p →ₗ[k.{u} p] K.{u} p := (frobAlg p).toLinearMap - LinearMap.id
  have hex : Function.Exact (Algebra.linearMap (k.{u} p) (K.{u} p)) L := by
    intro y
    constructor
    · intro hy
      have : y ^ p = y := by
        have h2 : frobAlg p y - y = 0 := hy
        rw [sub_eq_zero] at h2; exact h2
      obtain ⟨c, hc⟩ := fixed_mem_range p y this
      exact ⟨c, hc⟩
    · rintro ⟨c, rfl⟩
      change frobAlg p (algebraMap (k.{u} p) (K.{u} p) c) - algebraMap (k.{u} p) (K.{u} p) c = 0
      rw [AlgHom.commutes, sub_self]
  have hex' := Module.Flat.lTensor_exact A hex
  have hL : ∀ z : A ⊗[k.{u} p] K.{u} p, L.lTensor A z = tau p A z - z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [LinearMap.lTensor_tmul, tau_tmul]
      change a ⊗ₜ (frobAlg p c - c) = _
      rw [TensorProduct.tmul_sub, frobAlg_apply]
    | add z w hz hw => rw [map_add, hz, hw, map_add]; abel
  have : L.lTensor A x = 0 := by rw [hL, hx, sub_self]
  obtain ⟨y, hy⟩ := (hex' x).1 this
  refine ⟨TensorProduct.rid (k.{u} p) A y, ?_⟩
  rw [← hy]
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    simp only [LinearMap.lTensor_tmul, Algebra.linearMap_apply, TensorProduct.rid_tmul]
    rw [Algebra.algebraMap_eq_smul_one]
    exact (TensorProduct.smul_tmul _ _ _).symm
  | add z w hz hw => rw [map_add, hz, hw, map_add, TensorProduct.add_tmul]

lemma includeLeft_inj :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom :
      A →+* A ⊗[k.{u} p] K.{u} p) :=
  Algebra.TensorProduct.includeLeft_injective (R := k.{u} p) (S := k.{u} p)
    (algebraMap (k.{u} p) (K.{u} p)).injective


lemma periodic_K (c : K.{u} p) : ∃ n, 0 < n ∧ c ^ (p ^ n) = c := by
  let L := IntermediateField.adjoin (k.{u} p) {c}
  haveI : FiniteDimensional (k.{u} p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  haveI : Finite L := Module.finite_of_finite (k.{u} p)
  letI : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = p ^ Module.finrank (k.{u} p) L := by
    rw [Module.card_eq_pow_finrank (K := k.{u} p) (V := L)]
    simp [ZMod.card]
  have hpos : 0 < Module.finrank (k.{u} p) L := Module.finrank_pos
  refine ⟨_, hpos, ?_⟩
  have := FiniteField.pow_card (⟨c, IntermediateField.subset_adjoin _ _ rfl⟩ : L)
  rw [hcard] at this
  exact congrArg Subtype.val this


lemma tau_pow_tmul (n : ℕ) (a : A) (c : K.{u} p) :
    (tau p A ^ n) (a ⊗ₜ c) = a ⊗ₜ (c ^ (p ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, tau_tmul, ← pow_mul, ← pow_succ]

lemma fixed_pow {B : Type*} [Semiring B] [Algebra A B] (g : B →ₐ[A] B) (x : B) (hx : g x = x)
    (m : ℕ) : (g ^ m) x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, AlgHom.mul_apply, hx, ih]

lemma periodic (x : A ⊗[k.{u} p] K.{u} p) : ∃ n, 0 < n ∧ (tau p A ^ n) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_pos, map_zero _⟩
  | tmul a c =>
    obtain ⟨n, hn, hc⟩ := periodic_K p c
    exact ⟨n, hn, by rw [tau_pow_tmul, hc]⟩
  | add x y hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have hx' : (tau p A ^ (n * m)) x = x := by rw [pow_mul]; exact fixed_pow A _ x hx m
    have hy' : (tau p A ^ (n * m)) y = y := by
      rw [mul_comm, pow_mul]; exact fixed_pow A _ y hy n
    rw [map_add, hx', hy']

section sat
variable (n : ℕ)

abbrev Sn : Subalgebra A (A ⊗[k.{u} p] K.{u} p) := AlgHom.equalizer (tau p A ^ n) (AlgHom.id A _)

lemma mem_Sn (x : A ⊗[k.{u} p] K.{u} p) : x ∈ Sn p A n ↔ (tau p A ^ n) x = x := Iff.rfl

def tauS : Sn p A n →ₐ[A] Sn p A n :=
  AlgHom.codRestrict ((tau p A).comp (Sn p A n).val) (Sn p A n) (fun s => by
    rw [mem_Sn]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val]
    show (tau p A ^ n) (tau p A s.1) = tau p A s.1
    rw [← AlgHom.mul_apply, ← pow_succ, pow_succ', AlgHom.mul_apply, s.2]; rfl)

lemma tauS_pow_val (m : ℕ) (s : Sn p A n) : ((tauS p A n ^ m) s).1 = (tau p A ^ m) s.1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', AlgHom.mul_apply, pow_succ', AlgHom.mul_apply, ← ih]; rfl

lemma tauS_pow_n : tauS p A n ^ n = 1 := by
  ext s
  rw [tauS_pow_val]; exact s.2

def tauE (hn : 0 < n) : Sn p A n ≃ₐ[A] Sn p A n :=
  AlgEquiv.ofAlgHom (tauS p A n) (tauS p A n ^ (n - 1))
    (by
      change tauS p A n * tauS p A n ^ (n - 1) = 1
      rw [← pow_succ', Nat.sub_add_cancel hn, tauS_pow_n])
    (by
      change tauS p A n ^ (n - 1) * tauS p A n = 1
      rw [← pow_succ, Nat.sub_add_cancel hn, tauS_pow_n])

lemma tauE_pow_val (hn : 0 < n) (m : ℕ) (s : Sn p A n) : ((tauE p A n hn ^ m) s).1 = (tau p A ^ m) s.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgHom.mul_apply, ← ih]; rfl

lemma tauE_finOrder (hn : 0 < n) : IsOfFinOrder (tauE p A n hn) := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  ext s
  rw [tauE_pow_val]; exact s.2

abbrev Gn (hn : 0 < n) : Subgroup (Sn p A n ≃ₐ[A] Sn p A n) := Subgroup.zpowers (tauE p A n hn)

instance (hn : 0 < n) : Finite (Gn p A n hn) := (tauE_finOrder p A n hn).finite_zpowers

instance (hn : 0 < n) : Algebra.IsInvariant A (Sn p A n) (Gn p A n hn) := by
  constructor
  intro b hb
  have h1 : tau p A b.1 = b.1 := by
    have := hb ⟨tauE p A n hn, Subgroup.mem_zpowers _⟩
    exact congrArg Subtype.val this
  obtain ⟨a, ha⟩ := fixed_points p A b.1 h1
  exact ⟨a, Subtype.ext (by rw [ha]; rfl)⟩

end sat

lemma sat_alg (P P' : Ideal (A ⊗[k.{u} p] K.{u} p)) [P.IsPrime] [P'.IsPrime]
    (h : P.comap (algebraMap A _) = P'.comap (algebraMap A _)) (f : A ⊗[k.{u} p] K.{u} p)
    (hf : f ∉ P) : ∃ i : ℕ, (tau p A ^ i) f ∉ P' := by
  obtain ⟨n, hn, hfn⟩ := periodic p A f
  let S := Sn p A n
  let Q := P.comap S.val.toRingHom
  let Q' := P'.comap S.val.toRingHom
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have : Q'.IsPrime := Ideal.comap_isPrime _ _
  have hQ : Q.under A = Q'.under A := by
    simp only [Ideal.under, Q, Q', Ideal.comap_comap]
    exact h
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A S (Gn p A n hn) Q Q' hQ
  obtain ⟨i, hi⟩ := ((tauE_finOrder p A n hn).mem_powers_iff_mem_zpowers).2 g.2
  refine ⟨i, ?_⟩
  let f' : S := ⟨f, hfn⟩
  have hf' : f' ∉ Q := hf
  have : g • f' ∉ Q' := by
    rw [hg]
    intro hmem
    apply hf'
    exact (Ideal.smul_mem_pointwise_smul_iff).1 hmem
  have e : (g • f').1 = (tau p A ^ i) f := by
    rw [← tauE_pow_val p A n hn i f']
    change ((g : Sn p A n ≃ₐ[A] Sn p A n) f').1 = _
    rw [← hi]
  rw [← e]
  exact this


open OMA.S_mo_425950

lemma iota_eq : closureToPrimeField.{u} p =
    Spec.map (CommRingCat.ofHom (algebraMap (k.{u} p) (K.{u} p))) := rfl

lemma frob_eq : closureFrobenius.{u} p =
    Spec.map (CommRingCat.ofHom (frobAlg p).toRingHom) := rfl

lemma Fr_iota : closureFrobenius.{u} p ≫ closureToPrimeField.{u} p = closureToPrimeField.{u} p := by
  rw [iota_eq, frob_eq, ← Spec.map_comp]
  congr 1
  ext c
  exact (frobAlg p).commutes c

variable {p}

def Phi {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) :
    pullback f (closureToPrimeField.{u} p) ⟶ pullback f (closureToPrimeField.{u} p) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ closureFrobenius.{u} p)
    (by rw [Category.assoc, Fr_iota, pullback.condition])

@[simp]
lemma Phi_fst {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) :
    Phi f ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[simp]
lemma Phi_snd {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) :
    Phi f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ closureFrobenius.{u} p := pullback.lift_snd _ _ _

@[simp]
lemma Phi_fst_assoc {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) {Z : Scheme.{u}} (h : Y ⟶ Z) :
    Phi f ≫ pullback.fst _ _ ≫ h = pullback.fst _ _ ≫ h := by
  rw [← Category.assoc, Phi_fst]

@[simp]
lemma Phi_snd_assoc {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) {Z : Scheme.{u}}
    (h : closureSpec.{u} p ⟶ Z) :
    Phi f ≫ pullback.snd _ _ ≫ h = pullback.snd _ _ ≫ closureFrobenius.{u} p ≫ h := by
  rw [← Category.assoc, Phi_snd, Category.assoc]

def bc {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) (f' : Y' ⟶ primeFieldSpec.{u} p)
    (m : Y' ⟶ Y) (hm : m ≫ f = f') :
    pullback f' (closureToPrimeField.{u} p) ⟶ pullback f (closureToPrimeField.{u} p) :=
  pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _)
    (by rw [Category.assoc, hm, pullback.condition])

@[simp]
lemma bc_fst {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) (f' : Y' ⟶ primeFieldSpec.{u} p)
    (m : Y' ⟶ Y) (hm : m ≫ f = f') : bc f f' m hm ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m :=
  pullback.lift_fst _ _ _

@[simp]
lemma bc_snd {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) (f' : Y' ⟶ primeFieldSpec.{u} p)
    (m : Y' ⟶ Y) (hm : m ≫ f = f') : bc f f' m hm ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[simp]
lemma bc_fst_assoc {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p)
    (f' : Y' ⟶ primeFieldSpec.{u} p) (m : Y' ⟶ Y) (hm : m ≫ f = f') {Z : Scheme.{u}} (h : Y ⟶ Z) :
    bc f f' m hm ≫ pullback.fst _ _ ≫ h = pullback.fst _ _ ≫ m ≫ h := by
  rw [← Category.assoc, bc_fst, Category.assoc]

@[simp]
lemma bc_snd_assoc {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p)
    (f' : Y' ⟶ primeFieldSpec.{u} p) (m : Y' ⟶ Y) (hm : m ≫ f = f') {Z : Scheme.{u}}
    (h : closureSpec.{u} p ⟶ Z) :
    bc f f' m hm ≫ pullback.snd _ _ ≫ h = pullback.snd _ _ ≫ h := by
  rw [← Category.assoc, bc_snd]

lemma bc_Phi {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) (f' : Y' ⟶ primeFieldSpec.{u} p)
    (m : Y' ⟶ Y) (hm : m ≫ f = f') : bc f f' m hm ≫ Phi f = Phi f' ≫ bc f f' m hm := by
  apply pullback.hom_ext <;> simp

lemma isPullback_bc {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p)
    (f' : Y' ⟶ primeFieldSpec.{u} p) (m : Y' ⟶ Y) (hm : m ≫ f = f') :
    IsPullback (bc f f' m hm) (pullback.fst _ _) (pullback.fst _ _) m := by
  have outer : IsPullback (bc f f' m hm ≫ pullback.snd f (closureToPrimeField.{u} p))
      (pullback.fst f' _) (closureToPrimeField.{u} p) (m ≫ f) := by
    rw [bc_snd, hm]
    exact (IsPullback.of_hasPullback f' _).flip
  exact IsPullback.of_right outer (bc_fst f f' m hm) (IsPullback.of_hasPullback f _).flip

def SatProp {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) : Prop :=
  ∀ (O : Set ↥(pullback f (closureToPrimeField.{u} p))), IsOpen O →
    (∀ z, (Phi f).base z ∈ O ↔ z ∈ O) → ∀ x x', x ∈ O →
      (pullback.fst f (closureToPrimeField.{u} p)).base x =
        (pullback.fst f (closureToPrimeField.{u} p)).base x' → x' ∈ O

section chart
variable (p) (A : Type u) [CommRing A] [Algebra (k.{u} p) A]

abbrev fA : Spec (CommRingCat.of A) ⟶ primeFieldSpec.{u} p :=
  Spec.map (CommRingCat.ofHom (algebraMap (k.{u} p) A))

def eA : pullback (fA p A) (closureToPrimeField.{u} p) ≅
    Spec (CommRingCat.of (A ⊗[k.{u} p] K.{u} p)) :=
  pullbackSpecIso (k.{u} p) A (K.{u} p)

lemma eA_inv_fst : (eA p A).inv ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      A →+* A ⊗[k.{u} p] K.{u} p)) :=
  pullbackSpecIso_inv_fst _ _ _

lemma eA_hom_fst : (eA p A).hom ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      A →+* A ⊗[k.{u} p] K.{u} p)) = pullback.fst _ _ := by
  rw [← eA_inv_fst, Iso.hom_inv_id_assoc]

lemma eA_inv_snd : (eA p A).inv ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      K.{u} p →ₐ[k.{u} p] A ⊗[k.{u} p] K.{u} p).toRingHom) :=
  pullbackSpecIso_inv_snd _ _ _

lemma eA_Phi : (eA p A).inv ≫ Phi (fA p A) =
    Spec.map (CommRingCat.ofHom (tau p A).toRingHom) ≫ (eA p A).inv := by
  apply pullback.hom_ext
  · rw [Category.assoc, Phi_fst, Category.assoc, eA_inv_fst, ← Spec.map_comp]
    congr 1
    ext a
    change a ⊗ₜ 1 = tau p A (a ⊗ₜ 1)
    rw [tau_tmul, one_pow]
  · rw [Category.assoc, Phi_snd, ← Category.assoc, eA_inv_snd, Category.assoc, eA_inv_snd,
      frob_eq, ← Spec.map_comp, ← Spec.map_comp]
    congr 1

lemma sat_chart : SatProp (fA p A) := by
  intro O hO hst x x' hx hxx'
  let e := eA p A
  let O' : Set (Spec (CommRingCat.of (A ⊗[k.{u} p] K.{u} p))) := e.inv.base ⁻¹' O
  have hO' : IsOpen O' := hO.preimage e.inv.base.hom.continuous
  have hx1 : e.inv.base (e.hom.base x) = x := by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  have hx2 : e.inv.base (e.hom.base x') = x' := by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  have hz : e.hom.base x ∈ O' := by
    change e.inv.base (e.hom.base x) ∈ O
    rw [hx1]; exact hx
  have hst' : ∀ w, (Spec.map (CommRingCat.ofHom (tau p A).toRingHom)).base w ∈ O' ↔ w ∈ O' := by
    intro w
    have key : e.inv.base ((Spec.map (CommRingCat.ofHom (tau p A).toRingHom)).base w) =
        (Phi (fA p A)).base (e.inv.base w) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← eA_Phi]
    exact (congrArg (· ∈ O) key).to_iff.trans (hst _)
  have hiter : ∀ (i : ℕ) w,
      (Spec.map (CommRingCat.ofHom (tau p A ^ i).toRingHom)).base w ∈ O' → w ∈ O' := by
    intro i
    induction i with
    | zero =>
      intro w hw
      have h0 : Spec.map (CommRingCat.ofHom (tau p A ^ 0).toRingHom) = 𝟙 _ := by
        rw [Spec.map_eq_id]; rfl
      rw [h0] at hw; exact hw
    | succ i ih =>
      intro w hw
      have h1 : Spec.map (CommRingCat.ofHom (tau p A ^ (i + 1)).toRingHom) =
          Spec.map (CommRingCat.ofHom (tau p A ^ i).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (tau p A).toRingHom) := by
        rw [← Spec.map_comp, pow_succ]; rfl
      rw [h1, Scheme.Hom.comp_apply, hst'] at hw
      exact ih w hw
  obtain ⟨_, ⟨f, rfl⟩, hzf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hO'
  have hcomap : (e.hom.base x).asIdeal.comap (algebraMap A (A ⊗[k.{u} p] K.{u} p)) =
      (e.hom.base x').asIdeal.comap (algebraMap A (A ⊗[k.{u} p] K.{u} p)) := by
    have h1 := hxx'
    rw [← eA_hom_fst, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  let z : PrimeSpectrum (A ⊗[k.{u} p] K.{u} p) := e.hom.base x
  let z' : PrimeSpectrum (A ⊗[k.{u} p] K.{u} p) := e.hom.base x'
  have := z.isPrime
  have := z'.isPrime
  obtain ⟨i, hi⟩ := sat_alg p A z.asIdeal z'.asIdeal hcomap f hzf
  have : e.hom.base x' ∈ O' := hiter i _ (by exact hsub hi)
  rw [← hx2]; exact this

end chart

lemma desc_chart (A : Type u) [CommRing A] [Algebra (k.{u} p) A] {W : Scheme.{u}} [IsAffine W]
    (g : pullback (fA p A) (closureToPrimeField.{u} p) ⟶ W) (hg : Phi (fA p A) ≫ g = g) :
    ∃ h : Spec (CommRingCat.of A) ⟶ W, pullback.fst _ _ ≫ h = g := by
  let e := eA p A
  let g0 := e.inv ≫ g ≫ W.isoSpec.hom
  let φ := Spec.preimage g0
  have hφ : Spec.map φ = g0 := Spec.map_preimage g0
  have hinv : Spec.map (CommRingCat.ofHom (tau p A).toRingHom) ≫ g0 = g0 := by
    simp only [g0]
    rw [← Category.assoc, ← eA_Phi, Category.assoc, reassoc_of% hg]
  have hφτ : φ ≫ CommRingCat.ofHom (tau p A).toRingHom = φ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, hinv]
  have hfix : ∀ w, tau p A (φ.hom w) = φ.hom w := fun w =>
    congrArg (fun ψ' : Γ(W, ⊤) ⟶ CommRingCat.of (A ⊗[k.{u} p] K.{u} p) => ψ'.hom w) hφτ
  let j : A →+* A ⊗[k.{u} p] K.{u} p := Algebra.TensorProduct.includeLeftRingHom
  have hj : Function.Injective j := includeLeft_inj p A
  have hrange : ∀ w, φ.hom w ∈ j.range := by
    intro w
    obtain ⟨a, ha⟩ := fixed_points p A _ (hfix w)
    exact ⟨a, ha.symm⟩
  let E : A ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let ψ : Γ(W, ⊤) →+* A := E.symm.toRingHom.comp (φ.hom.codRestrict j.range hrange)
  have hψ : ∀ w, j (ψ w) = φ.hom w := by
    intro w
    have h1 : E (ψ w) = φ.hom.codRestrict j.range hrange w := E.apply_symm_apply _
    exact congrArg Subtype.val h1
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ W.isoSpec.inv, ?_⟩
  have hcomp : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom j = φ := by
    ext w; exact hψ w
  rw [← eA_hom_fst]
  rw [Category.assoc, ← Category.assoc (Spec.map _), ← Spec.map_comp, hcomp, hφ]
  simp only [g0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact Iso.hom_inv_id_assoc (eA p A) g

lemma sat_transfer {Y Y' : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p)
    (f' : Y' ⟶ primeFieldSpec.{u} p) (m : Y' ⟶ Y) (hm : m ≫ f = f') (hS : SatProp f')
    (O : Set ↥(pullback f (closureToPrimeField.{u} p))) (hO : IsOpen O)
    (hst : ∀ z, (Phi f).base z ∈ O ↔ z ∈ O) (x x' : ↥(pullback f (closureToPrimeField.{u} p)))
    (hx : x ∈ O) (hxx' : (pullback.fst f (closureToPrimeField.{u} p)).base x =
        (pullback.fst f (closureToPrimeField.{u} p)).base x')
    (v : Y') (hv : m.base v = (pullback.fst f (closureToPrimeField.{u} p)).base x) : x' ∈ O := by
  have hP := isPullback_bc f f' m hm
  obtain ⟨z, hz1, hz2⟩ := Scheme.exists_preimage_of_isPullback hP x v hv.symm
  obtain ⟨z', hz1', hz2'⟩ := Scheme.exists_preimage_of_isPullback hP x' v (hv.trans hxx').symm
  let O' : Set ↥(pullback f' (closureToPrimeField.{u} p)) := (bc f f' m hm).base ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (bc f f' m hm).base.hom.continuous
  have hst' : ∀ w, (Phi f').base w ∈ O' ↔ w ∈ O' := by
    intro w
    change (bc f f' m hm).base ((Phi f').base w) ∈ O ↔ (bc f f' m hm).base w ∈ O
    rw [← Scheme.Hom.comp_apply, ← bc_Phi, Scheme.Hom.comp_apply, hst]
  have hzO : z ∈ O' := by change (bc f f' m hm).base z ∈ O; rw [hz1]; exact hx
  have hfz : (pullback.fst f' (closureToPrimeField.{u} p)).base z =
      (pullback.fst f' (closureToPrimeField.{u} p)).base z' := hz2.trans hz2'.symm
  have := hS O' hO' hst' z z' hzO hfz
  change (bc f f' m hm).base z' ∈ O at this
  rwa [hz1'] at this

lemma chart_alg {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) {V : Y.Opens}
    (hV : IsAffineOpen V) :
    ∃ _ : Algebra (k.{u} p) Γ(Y, V), hV.fromSpec ≫ f = fA p Γ(Y, V) := by
  let φ := Spec.preimage (hV.fromSpec ≫ f)
  letI : Algebra (k.{u} p) Γ(Y, V) := φ.hom.toAlgebra
  refine ⟨this, ?_⟩
  exact (Spec.map_preimage (hV.fromSpec ≫ f)).symm

lemma sat_general {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p) : SatProp f := by
  intro O hO hst x x' hx hxx'
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top ((pullback.fst f (closureToPrimeField.{u} p)).base x))
  obtain ⟨_, hm⟩ := chart_alg f hV
  have hr : (pullback.fst f (closureToPrimeField.{u} p)).base x ∈ Set.range hV.fromSpec.base := by
    rw [hV.range_fromSpec]; exact hyV
  obtain ⟨v, hv⟩ := hr
  exact sat_transfer f _ hV.fromSpec hm (sat_chart p _) O hO hst x x' hx hxx' v hv

lemma top_general {Y : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p)
    (O : Set ↥(pullback f (closureToPrimeField.{u} p))) (hO : IsOpen O)
    (hst : ∀ z, (Phi f).base z ∈ O ↔ z ∈ O) (x : ↥(pullback f (closureToPrimeField.{u} p)))
    (hx : x ∈ O) : ∃ V : Y.Opens, IsAffineOpen V ∧
      (pullback.fst f (closureToPrimeField.{u} p)).base x ∈ V ∧
      ∀ z, (pullback.fst f (closureToPrimeField.{u} p)).base z ∈ V → z ∈ O := by
  have hopen : IsOpen ((pullback.fst f (closureToPrimeField.{u} p)).base '' O) :=
    (pullback.fst f (closureToPrimeField.{u} p)).isOpenMap _ hO
  obtain ⟨V, hV, hyV, hVS⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, hopen⟩) (x := (pullback.fst f (closureToPrimeField.{u} p)).base x) ⟨x, hx, rfl⟩
  refine ⟨V, hV, hyV, fun z hz => ?_⟩
  obtain ⟨x0, hx0, hx0z⟩ := hVS hz
  exact sat_general f O hO hst x0 z hx0 hx0z

lemma kern_general {Y W : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p)
    (g : pullback f (closureToPrimeField.{u} p) ⟶ W) (hg : Phi f ≫ g = g) {T : Scheme.{u}}
    (a b : T ⟶ pullback f (closureToPrimeField.{u} p))
    (hab : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ g = b ≫ g := by
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨Wj, hWj, hgx, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (g.base (a.base t)))
  let O : Set ↥(pullback f (closureToPrimeField.{u} p)) := g.base ⁻¹' (Wj : Set W)
  have hO : IsOpen O := Wj.2.preimage g.base.hom.continuous
  have hst : ∀ z, (Phi f).base z ∈ O ↔ z ∈ O := by
    intro z
    change g.base ((Phi f).base z) ∈ (Wj : Set W) ↔ g.base z ∈ (Wj : Set W)
    rw [← Scheme.Hom.comp_apply, hg]
  obtain ⟨V, hV, hxV, hVO⟩ := top_general f O hO hst (a.base t) hgx
  obtain ⟨_, hm⟩ := chart_alg f hV
  let U : T.Opens := (a ≫ pullback.fst _ _) ⁻¹ᵁ V
  refine ⟨U, hxV, ?_⟩
  have hrU : Set.range (U.ι ≫ a ≫ pullback.fst _ _).base ⊆ Set.range hV.fromSpec.base := by
    rw [hV.range_fromSpec]
    rintro _ ⟨s, rfl⟩
    exact s.2
  let r := IsOpenImmersion.lift hV.fromSpec (U.ι ≫ a ≫ pullback.fst _ _) hrU
  have hr : r ≫ hV.fromSpec = U.ι ≫ a ≫ pullback.fst _ _ := IsOpenImmersion.lift_fac _ _ _
  have hP := isPullback_bc f _ hV.fromSpec hm
  let a' := hP.lift (U.ι ≫ a) r (by rw [Category.assoc, hr])
  let b' := hP.lift (U.ι ≫ b) r (by rw [Category.assoc, hr, hab])
  have hrg : Set.range (bc f _ hV.fromSpec hm ≫ g).base ⊆ Set.range Wj.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    apply hVO
    rw [← Scheme.Hom.comp_apply, bc_fst, Scheme.Hom.comp_apply]
    have : Set.range hV.fromSpec.base ⊆ (V : Set Y) := hV.range_fromSpec.le
    exact this ⟨_, rfl⟩
  let g' := IsOpenImmersion.lift Wj.ι (bc f _ hV.fromSpec hm ≫ g) hrg
  have hg'f : g' ≫ Wj.ι = bc f _ hV.fromSpec hm ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hg' : Phi _ ≫ g' = g' := by
    rw [← cancel_mono Wj.ι, Category.assoc, hg'f, ← Category.assoc, ← bc_Phi, Category.assoc, hg]
  have : IsAffine Wj := hWj
  obtain ⟨h, hh⟩ := desc_chart (p := p) Γ(Y, V) g' hg'
  have ha : U.ι ≫ a ≫ g = r ≫ h ≫ Wj.ι := by
    rw [← Category.assoc, ← hP.lift_fst (U.ι ≫ a) r (by rw [Category.assoc, hr]),
      Category.assoc, ← hg'f, ← hh, ← Category.assoc, ← Category.assoc, hP.lift_snd,
      Category.assoc]
  have hb : U.ι ≫ b ≫ g = r ≫ h ≫ Wj.ι := by
    rw [← Category.assoc, ← hP.lift_fst (U.ι ≫ b) r (by rw [Category.assoc, hr, hab]),
      Category.assoc, ← hg'f, ← hh, ← Category.assoc, ← Category.assoc, hP.lift_snd,
      Category.assoc]
  rw [ha, hb]

lemma desc_general {Y W : Scheme.{u}} (f : Y ⟶ primeFieldSpec.{u} p)
    (g : pullback f (closureToPrimeField.{u} p) ⟶ W) (hg : Phi f ≫ g = g) :
    ∃ h : Y ⟶ W, pullback.fst _ _ ≫ h = g := by
  have : EffectiveEpi (pullback.fst f (closureToPrimeField.{u} p)) := by
    rw [iota_eq]; infer_instance
  exact ⟨EffectiveEpi.desc _ g (fun a b hab => kern_general f g hg a b hab),
    EffectiveEpi.fac _ _ _⟩

lemma side_desc (Y : Over (primeFieldSpec.{u} p)) (X : Over (closureSpec.{u} p))
    (eY : (Over.pullback (closureToPrimeField p)).obj Y ≅ X) (φ : X.left ⟶ X.left)
    (hφ : IsModelFrobenius p eY φ) {W : Scheme.{u}} (g : X.left ⟶ W) (hg : φ ≫ g = g) :
    ∃ h : Y.left ⟶ W, (eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)) ≫ h = g := by
  have h1 : φ ≫ (eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)) =
      eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p) := hφ.1
  have h2 : φ ≫ X.hom = X.hom ≫ closureFrobenius p := hφ.2
  have hhi : eY.hom.left ≫ eY.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  have hih : eY.inv.left ≫ eY.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id]; rfl
  have hsnd : eY.inv.left ≫ pullback.snd Y.hom (closureToPrimeField p) = X.hom :=
    Over.w eY.inv
  have claim : φ ≫ eY.inv.left = eY.inv.left ≫ Phi Y.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Phi_fst, h1]
    · rw [Category.assoc, Category.assoc, Phi_snd, ← Category.assoc eY.inv.left, hsnd]
      exact h2
  have claim2 : Phi Y.hom ≫ eY.hom.left = eY.hom.left ≫ φ := by
    calc Phi Y.hom ≫ eY.hom.left = eY.hom.left ≫ eY.inv.left ≫ Phi Y.hom ≫ eY.hom.left := by
          rw [reassoc_of% hhi]
      _ = eY.hom.left ≫ φ ≫ eY.inv.left ≫ eY.hom.left := by rw [reassoc_of% claim]
      _ = eY.hom.left ≫ φ := by rw [hih, Category.comp_id]
  obtain ⟨h, hh⟩ := desc_general Y.hom (eY.hom.left ≫ g)
    (by rw [reassoc_of% claim2, hg])
  refine ⟨h, ?_⟩
  rw [Category.assoc, hh, reassoc_of% hih]

lemma side_epi (Y : Over (primeFieldSpec.{u} p)) (X : Over (closureSpec.{u} p))
    (eY : (Over.pullback (closureToPrimeField p)).obj Y ≅ X) :
    Epi (eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)) := by
  have : EffectiveEpi (pullback.fst Y.hom (closureToPrimeField.{u} p)) := by
    rw [iota_eq]; infer_instance
  have hhi : eY.hom.left ≫ eY.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  have hih : eY.inv.left ≫ eY.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id]; rfl
  have : IsIso eY.inv.left := ⟨⟨eY.hom.left, hih, hhi⟩⟩
  exact epi_comp _ _

lemma side_base (Y : Over (primeFieldSpec.{u} p)) (X : Over (closureSpec.{u} p))
    (eY : (Over.pullback (closureToPrimeField p)).obj Y ≅ X) :
    (eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)) ≫ Y.hom =
      X.hom ≫ closureToPrimeField p := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1
  exact Over.w eY.inv

theorem final : type_of% @OMA.S_mo_425950.main.{u} := by
  intro p _ Y Z X eY eZ ⟨φ, hY, hZ⟩
  have hφY : φ ≫ (eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)) =
      eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p) := hY.1
  have hφZ : φ ≫ (eZ.inv.left ≫ pullback.fst Z.hom (closureToPrimeField p)) =
      eZ.inv.left ≫ pullback.fst Z.hom (closureToPrimeField p) := hZ.1
  obtain ⟨hYZ, h1⟩ := side_desc Y X eY φ hY _ hφZ
  obtain ⟨hZY, h2⟩ := side_desc Z X eZ φ hZ _ hφY
  have eYp := side_epi Y X eY
  have eZp := side_epi Z X eZ
  have i1 : hYZ ≫ hZY = 𝟙 _ := by
    rw [← cancel_epi (eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)),
      ← Category.assoc _ hYZ, h1, h2, Category.comp_id]
  have i2 : hZY ≫ hYZ = 𝟙 _ := by
    rw [← cancel_epi (eZ.inv.left ≫ pullback.fst Z.hom (closureToPrimeField p)),
      ← Category.assoc _ hZY, h2, h1, Category.comp_id]
  have w : hYZ ≫ Z.hom = Y.hom := by
    rw [← cancel_epi (eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)),
      ← Category.assoc _ hYZ, h1, side_base, side_base]
  exact ⟨Over.isoMk ⟨hYZ, hZY, i1, i2⟩ w⟩
end
end OMA.Aux425950

theorem OMA.solution : type_of% @OMA.S_mo_425950.main := by
  exact OMA.Aux425950.final
