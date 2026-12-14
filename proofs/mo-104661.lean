import OMAStatements.S_mo_104661

namespace MO104661Proof

open OMA.S_mo_104661

/-! ## Section 1: Concrete Hyperbolic Triples and PresentedGroup Helpers -/

def tS : HyperbolicTriple := ⟨3, 3, 5, by omega, by omega⟩
def tT : HyperbolicTriple := ⟨2, 3, 10, by omega, by omega⟩

abbrev gen (tr : HyperbolicTriple) (i : Fin 3) : TriangleGroup tr := PresentedGroup.of i

lemma gen_pow_p (tr : HyperbolicTriple) : gen tr 0 ^ tr.p = 1 := by
  have hr : FreeGroup.of (0 : Fin 3) ^ tr.p ∈ relators tr := by simp [relators]
  have h1 : (PresentedGroup.mk (rels := relators tr)) (FreeGroup.of (0 : Fin 3) ^ tr.p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr)
  simpa [gen, PresentedGroup.of, map_pow] using h1

lemma gen_pow_q (tr : HyperbolicTriple) : gen tr 1 ^ tr.q = 1 := by
  have hr : FreeGroup.of (1 : Fin 3) ^ tr.q ∈ relators tr := by simp [relators]
  have h1 : (PresentedGroup.mk (rels := relators tr)) (FreeGroup.of (1 : Fin 3) ^ tr.q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr)
  simpa [gen, PresentedGroup.of, map_pow] using h1

lemma gen_pow_r (tr : HyperbolicTriple) : gen tr 2 ^ tr.r = 1 := by
  have hr : FreeGroup.of (2 : Fin 3) ^ tr.r ∈ relators tr := by simp [relators]
  have h1 : (PresentedGroup.mk (rels := relators tr)) (FreeGroup.of (2 : Fin 3) ^ tr.r) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr)
  simpa [gen, PresentedGroup.of, map_pow] using h1

lemma gen_mul_prod (tr : HyperbolicTriple) : gen tr 0 * gen tr 1 * gen tr 2 = 1 := by
  have hr : FreeGroup.of (0 : Fin 3) * FreeGroup.of (1 : Fin 3) * FreeGroup.of (2 : Fin 3) ∈ relators tr := by
    simp [relators]
  have h1 : (PresentedGroup.mk (rels := relators tr))
      (FreeGroup.of (0 : Fin 3) * FreeGroup.of (1 : Fin 3) * FreeGroup.of (2 : Fin 3)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr)
  simpa [gen, PresentedGroup.of, map_mul] using h1

noncomputable def liftTriangle (tr : HyperbolicTriple) {G : Type*} [Group G]
    (u v w : G) (hu : u ^ tr.p = 1) (hv : v ^ tr.q = 1) (hw : w ^ tr.r = 1)
    (hprod : u * v * w = 1) : TriangleGroup tr →* G :=
  PresentedGroup.toGroup (f := ![u, v, w]) (by
    intro r hr
    simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa [map_pow] using hu
    · simpa [map_pow] using hv
    · simpa [map_pow] using hw
    · simpa [map_mul] using hprod)

@[simp] lemma liftTriangle_gen0 (tr : HyperbolicTriple) {G : Type*} [Group G]
    (u v w : G) (hu : u ^ tr.p = 1) (hv : v ^ tr.q = 1) (hw : w ^ tr.r = 1) (hprod : u * v * w = 1) :
    liftTriangle tr u v w hu hv hw hprod (gen tr 0) = u := by
  simp [liftTriangle, gen, PresentedGroup.toGroup.of]

@[simp] lemma liftTriangle_gen1 (tr : HyperbolicTriple) {G : Type*} [Group G]
    (u v w : G) (hu : u ^ tr.p = 1) (hv : v ^ tr.q = 1) (hw : w ^ tr.r = 1) (hprod : u * v * w = 1) :
    liftTriangle tr u v w hu hv hw hprod (gen tr 1) = v := by
  simp [liftTriangle, gen, PresentedGroup.toGroup.of]

@[simp] lemma liftTriangle_gen2 (tr : HyperbolicTriple) {G : Type*} [Group G]
    (u v w : G) (hu : u ^ tr.p = 1) (hv : v ^ tr.q = 1) (hw : w ^ tr.r = 1) (hprod : u * v * w = 1) :
    liftTriangle tr u v w hu hv hw hprod (gen tr 2) = w := by
  simp [liftTriangle, gen, PresentedGroup.toGroup.of]

lemma extTriangle {tr : HyperbolicTriple} {G : Type*} [Group G]
    {f g : TriangleGroup tr →* G}
    (h0 : f (gen tr 0) = g (gen tr 0))
    (h1 : f (gen tr 1) = g (gen tr 1))
    (h2 : f (gen tr 2) = g (gen tr 2)) : f = g := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## Section 2: Semidirect Product by an Involution -/

structure InvSdp {G : Type*} [Group G] (τ : G ≃* G) (hτ : ∀ g, τ (τ g) = g) where
  fst : G
  snd : Bool

namespace InvSdp

variable {G : Type*} [Group G] {τ : G ≃* G} {hτ : ∀ g, τ (τ g) = g}

lemma ext {x y : InvSdp τ hτ} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

def mul (x y : InvSdp τ hτ) : InvSdp τ hτ :=
  ⟨x.fst * (if x.snd then τ y.fst else y.fst), xor x.snd y.snd⟩

def one : InvSdp τ hτ := ⟨1, false⟩

def inv (x : InvSdp τ hτ) : InvSdp τ hτ :=
  ⟨if x.snd then τ x.fst⁻¹ else x.fst⁻¹, x.snd⟩

instance : Group (InvSdp τ hτ) where
  one := one
  mul := mul
  inv := inv
  mul_assoc := fun ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ => by
    change mul (mul ⟨x1, x2⟩ ⟨y1, y2⟩) ⟨z1, z2⟩ = mul ⟨x1, x2⟩ (mul ⟨y1, y2⟩ ⟨z1, z2⟩)
    cases x2 <;> cases y2 <;> cases z2 <;> simp [mul, mul_assoc, hτ, map_mul]
  one_mul := fun ⟨x1, x2⟩ => by
    change mul one ⟨x1, x2⟩ = ⟨x1, x2⟩
    simp [mul, one]
  mul_one := fun ⟨x1, x2⟩ => by
    change mul ⟨x1, x2⟩ one = ⟨x1, x2⟩
    cases x2 <;> simp [mul, one]
  inv_mul_cancel := fun ⟨x1, x2⟩ => by
    change mul (inv ⟨x1, x2⟩) ⟨x1, x2⟩ = one
    cases x2 <;> simp [mul, inv, one]

@[simp] lemma one_fst : (1 : InvSdp τ hτ).fst = 1 := rfl
@[simp] lemma one_snd : (1 : InvSdp τ hτ).snd = false := rfl
@[simp] lemma mul_fst (x y : InvSdp τ hτ) :
    (x * y).fst = x.fst * (if x.snd then τ y.fst else y.fst) := rfl
@[simp] lemma mul_snd (x y : InvSdp τ hτ) : (x * y).snd = xor x.snd y.snd := rfl
@[simp] lemma inv_fst (x : InvSdp τ hτ) :
    x⁻¹.fst = if x.snd then τ x.fst⁻¹ else x.fst⁻¹ := rfl
@[simp] lemma inv_snd (x : InvSdp τ hτ) : x⁻¹.snd = x.snd := rfl

def sndHom : InvSdp τ hτ →* Multiplicative (ZMod 2) where
  toFun x := if x.snd then Multiplicative.ofAdd (1 : ZMod 2) else 1
  map_one' := rfl
  map_mul' := fun ⟨_, x2⟩ ⟨_, y2⟩ => by
    cases x2 <;> cases y2 <;> simp [mul_snd]
    decide

def inlHom : G →* InvSdp τ hτ where
  toFun g := ⟨g, false⟩
  map_one' := rfl
  map_mul' _ _ := by apply InvSdp.ext <;> simp

end InvSdp

/-! ## Section 3: Index-2 Embedding of `TriangleGroup tS` into `TriangleGroup tT` -/

private lemma tS_mul_inv : gen tS 0 * gen tS 1 = (gen tS 2)⁻¹ := by
  have h := gen_mul_prod tS
  exact eq_inv_of_mul_eq_one_left h

private lemma tS_zxy : gen tS 2 * gen tS 0 * gen tS 1 = 1 := by
  have h := gen_mul_prod tS
  calc gen tS 2 * gen tS 0 * gen tS 1
      = gen tS 2 * (gen tS 0 * gen tS 1) := mul_assoc _ _ _
    _ = gen tS 2 * (gen tS 2)⁻¹ := by rw [tS_mul_inv]
    _ = 1 := mul_inv_cancel _

private lemma tT_a_sq : gen tT 0 * gen tT 0 = 1 := by
  have h : gen tT 0 ^ 2 = 1 := gen_pow_p tT
  simpa [sq] using h

private lemma tT_a_inv : (gen tT 0)⁻¹ = gen tT 0 := by
  exact inv_eq_of_mul_eq_one_left tT_a_sq

private lemma tT_c_eq : gen tT 2 = (gen tT 1)⁻¹ * gen tT 0 := by
  have h := gen_mul_prod tT
  calc gen tT 2
      = (gen tT 0 * gen tT 1)⁻¹ * ((gen tT 0 * gen tT 1) * gen tT 2) := by group
    _ = (gen tT 0 * gen tT 1)⁻¹ * 1 := by rw [h]
    _ = (gen tT 1)⁻¹ * (gen tT 0)⁻¹ := by rw [mul_one, mul_inv_rev]
    _ = (gen tT 1)⁻¹ * gen tT 0 := by rw [tT_a_inv]

private lemma my_conj_pow {G : Type*} [Group G] (a b : G) (n : ℕ) :
    (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih]; group

noncomputable def tauHom : TriangleGroup tS →* TriangleGroup tS :=
  liftTriangle tS (gen tS 1) (gen tS 0) ((gen tS 0)⁻¹ * gen tS 2 * gen tS 0)
    (gen_pow_q tS) (gen_pow_p tS)
    (by
      have hconj : ((gen tS 0)⁻¹ * gen tS 2 * gen tS 0) ^ tS.r =
          (gen tS 0)⁻¹ * gen tS 2 ^ tS.r * gen tS 0 := by
        simpa [inv_inv] using my_conj_pow (gen tS 0)⁻¹ (gen tS 2) tS.r
      rw [hconj, gen_pow_r tS]; group)
    (by
      calc gen tS 1 * gen tS 0 * ((gen tS 0)⁻¹ * gen tS 2 * gen tS 0)
          = gen tS 1 * (gen tS 2 * gen tS 0) := by group
        _ = (gen tS 0)⁻¹ * ((gen tS 0 * gen tS 1 * gen tS 2) * gen tS 0) := by group
        _ = 1 := by rw [gen_mul_prod tS]; group)

@[simp] lemma tauHom_gen0 : tauHom (gen tS 0) = gen tS 1 := liftTriangle_gen0 ..
@[simp] lemma tauHom_gen1 : tauHom (gen tS 1) = gen tS 0 := liftTriangle_gen1 ..
@[simp] lemma tauHom_gen2 : tauHom (gen tS 2) = (gen tS 0)⁻¹ * gen tS 2 * gen tS 0 := liftTriangle_gen2 ..

lemma tauHom_comp_self : tauHom.comp tauHom = MonoidHom.id _ := by
  apply extTriangle
  · simp [MonoidHom.comp_apply]
  · simp [MonoidHom.comp_apply]
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, tauHom_gen2, map_mul, map_inv, tauHom_gen0]
    have hxy : gen tS 0 * gen tS 1 = (gen tS 2)⁻¹ := tS_mul_inv
    calc (gen tS 1)⁻¹ * ((gen tS 0)⁻¹ * gen tS 2 * gen tS 0) * gen tS 1
        = (gen tS 0 * gen tS 1)⁻¹ * gen tS 2 * (gen tS 0 * gen tS 1) := by group
      _ = ((gen tS 2)⁻¹)⁻¹ * gen tS 2 * (gen tS 2)⁻¹ := by rw [hxy]
      _ = gen tS 2 := by group

noncomputable def tauEquiv : TriangleGroup tS ≃* TriangleGroup tS :=
  { toFun := tauHom
    invFun := tauHom
    left_inv := fun g => DFunLike.congr_fun tauHom_comp_self g
    right_inv := fun g => DFunLike.congr_fun tauHom_comp_self g
    map_mul' := tauHom.map_mul }

@[simp] lemma tauEquiv_apply (g : TriangleGroup tS) : tauEquiv g = tauHom g := rfl

lemma tauEquiv_invol (g : TriangleGroup tS) : tauEquiv (tauEquiv g) = g :=
  DFunLike.congr_fun tauHom_comp_self g

abbrev SdpST := InvSdp tauEquiv tauEquiv_invol

noncomputable def alphaST : TriangleGroup tS →* TriangleGroup tT :=
  liftTriangle tS (gen tT 0 * gen tT 1 * gen tT 0) (gen tT 1) (gen tT 2 ^ 2)
    (by
      have ha : (gen tT 0)⁻¹ = gen tT 0 := tT_a_inv
      have hconj : (gen tT 0 * gen tT 1 * gen tT 0) ^ 3 = gen tT 0 * gen tT 1 ^ 3 * gen tT 0 := by
        simpa [ha] using my_conj_pow (gen tT 0) (gen tT 1) 3
      rw [show tS.p = 3 from rfl, hconj, show (gen tT 1) ^ 3 = 1 from gen_pow_q tT, mul_one, tT_a_sq])
    (gen_pow_q tT)
    (by
      rw [show tS.r = 5 from rfl, ← pow_mul]
      exact gen_pow_r tT)
    (by
      have h1 : gen tT 0 * gen tT 1 = (gen tT 2)⁻¹ := eq_inv_of_mul_eq_one_left (gen_mul_prod tT)
      calc (gen tT 0 * gen tT 1 * gen tT 0) * gen tT 1 * gen tT 2 ^ 2
          = (gen tT 0 * gen tT 1) * (gen tT 0 * gen tT 1) * (gen tT 2 * gen tT 2) := by
              rw [sq]; group
        _ = (gen tT 2)⁻¹ * (gen tT 2)⁻¹ * (gen tT 2 * gen tT 2) := by rw [h1]
        _ = 1 := by group)

@[simp] lemma alphaST_gen0 : alphaST (gen tS 0) = gen tT 0 * gen tT 1 * gen tT 0 := liftTriangle_gen0 ..
@[simp] lemma alphaST_gen1 : alphaST (gen tS 1) = gen tT 1 := liftTriangle_gen1 ..
@[simp] lemma alphaST_gen2 : alphaST (gen tS 2) = gen tT 2 ^ 2 := liftTriangle_gen2 ..

lemma alphaST_tau (g : TriangleGroup tS) :
    alphaST (tauEquiv g) = gen tT 0 * alphaST g * gen tT 0 := by
  let lhs : TriangleGroup tS →* TriangleGroup tT := alphaST.comp tauEquiv.toMonoidHom
  let rhs : TriangleGroup tS →* TriangleGroup tT :=
    (MulAut.conj (gen tT 0)).toMonoidHom.comp alphaST
  have heq : lhs = rhs := by
    apply extTriangle
    · change alphaST (tauEquiv (gen tS 0)) = gen tT 0 * alphaST (gen tS 0) * (gen tT 0)⁻¹
      rw [tauEquiv_apply, tauHom_gen0, alphaST_gen0, alphaST_gen1, tT_a_inv]
      calc gen tT 1 = 1 * gen tT 1 * 1 := by group
        _ = (gen tT 0 * gen tT 0) * gen tT 1 * (gen tT 0 * gen tT 0) := by rw [tT_a_sq]
        _ = gen tT 0 * (gen tT 0 * gen tT 1 * gen tT 0) * gen tT 0 := by group
    · change alphaST (tauEquiv (gen tS 1)) = gen tT 0 * alphaST (gen tS 1) * (gen tT 0)⁻¹
      rw [tauEquiv_apply, tauHom_gen1, alphaST_gen0, alphaST_gen1, tT_a_inv]
    · change alphaST (tauEquiv (gen tS 2)) = gen tT 0 * alphaST (gen tS 2) * (gen tT 0)⁻¹
      rw [tauEquiv_apply, tauHom_gen2, map_mul, map_mul, map_inv, alphaST_gen0, alphaST_gen2,
        tT_a_inv, sq, tT_c_eq]
      have ha : gen tT 0 * gen tT 0 = 1 := tT_a_sq
      have ha' : (gen tT 0)⁻¹ = gen tT 0 := tT_a_inv
      calc (gen tT 0 * gen tT 1 * gen tT 0)⁻¹ * ((gen tT 1)⁻¹ * gen tT 0 * ((gen tT 1)⁻¹ * gen tT 0)) *
            (gen tT 0 * gen tT 1 * gen tT 0)
          = (gen tT 0)⁻¹ * (gen tT 1)⁻¹ * (gen tT 0)⁻¹ * (gen tT 1)⁻¹ * gen tT 0 * (gen tT 1)⁻¹ *
            (gen tT 0 * gen tT 0) * gen tT 1 * gen tT 0 := by group
        _ = gen tT 0 * (gen tT 1)⁻¹ * gen tT 0 * (gen tT 1)⁻¹ * gen tT 0 * (gen tT 1)⁻¹ *
            1 * gen tT 1 * gen tT 0 := by rw [ha, ha']
        _ = gen tT 0 * (gen tT 1)⁻¹ * gen tT 0 * (gen tT 1)⁻¹ * (gen tT 0 * gen tT 0) := by group
        _ = gen tT 0 * (gen tT 1)⁻¹ * gen tT 0 * (gen tT 1)⁻¹ * 1 := by rw [ha]
        _ = gen tT 0 * (gen tT 1)⁻¹ * gen tT 0 * (gen tT 1)⁻¹ * (gen tT 0 * gen tT 0) := by rw [ha]
        _ = gen tT 0 * ((gen tT 1)⁻¹ * gen tT 0 * ((gen tT 1)⁻¹ * gen tT 0)) * gen tT 0 := by group
  have h := DFunLike.congr_fun heq g
  simpa [lhs, rhs, MulAut.conj_apply, tT_a_inv] using h

noncomputable def toSdpST : TriangleGroup tT →* SdpST :=
  liftTriangle tT ⟨1, true⟩ ⟨gen tS 1, false⟩ ⟨(gen tS 1)⁻¹, true⟩
    (by
      rw [show tT.p = 2 from rfl, sq]
      apply InvSdp.ext <;> simp)
    (by
      rw [show tT.q = 3 from rfl, pow_succ, sq]
      apply InvSdp.ext
      · change gen tS 1 * gen tS 1 * gen tS 1 = 1
        rw [← sq, ← pow_succ]
        exact gen_pow_q tS
      · rfl)
    (by
      have hsq : (⟨(gen tS 1)⁻¹, true⟩ : SdpST) ^ 2 = ⟨gen tS 2, false⟩ := by
        rw [sq]
        apply InvSdp.ext
        · change (gen tS 1)⁻¹ * tauEquiv (gen tS 1)⁻¹ = gen tS 2
          rw [map_inv, tauEquiv_apply, tauHom_gen1, ← mul_inv_rev, tS_mul_inv, inv_inv]
        · rfl
      rw [show tT.r = 2 * 5 from rfl, pow_mul, hsq]
      change (InvSdp.inlHom (gen tS 2)) ^ 5 = 1
      rw [← map_pow, show (gen tS 2) ^ 5 = 1 from gen_pow_r tS, map_one])
    (by
      apply InvSdp.ext
      · change 1 * tauEquiv (gen tS 1) * tauEquiv (gen tS 1)⁻¹ = 1
        simp
      · rfl)

@[simp] lemma toSdpST_gen0 : toSdpST (gen tT 0) = ⟨1, true⟩ := liftTriangle_gen0 ..
@[simp] lemma toSdpST_gen1 : toSdpST (gen tT 1) = ⟨gen tS 1, false⟩ := liftTriangle_gen1 ..
@[simp] lemma toSdpST_gen2 : toSdpST (gen tT 2) = ⟨(gen tS 1)⁻¹, true⟩ := liftTriangle_gen2 ..

noncomputable def fromSdpST : SdpST →* TriangleGroup tT where
  toFun x := alphaST x.fst * (if x.snd then gen tT 0 else 1)
  map_one' := by simp
  map_mul' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by
    have htau : alphaST (tauHom y1) = gen tT 0 * alphaST y1 * gen tT 0 := alphaST_tau y1
    cases x2 <;> cases y2 <;> simp [htau, mul_assoc, tT_a_sq]

noncomputable def equivSdpST : TriangleGroup tT ≃* SdpST :=
  { toFun := toSdpST
    invFun := fromSdpST
    left_inv := fun g => by
      have heq : fromSdpST.comp toSdpST = MonoidHom.id _ := by
        apply extTriangle
        · change fromSdpST (toSdpST (gen tT 0)) = gen tT 0
          simp [fromSdpST]
        · change fromSdpST (toSdpST (gen tT 1)) = gen tT 1
          simp [fromSdpST]
        · change fromSdpST (toSdpST (gen tT 2)) = gen tT 2
          simp [fromSdpST, tT_c_eq]
      exact DFunLike.congr_fun heq g
    right_inv := fun ⟨x1, x2⟩ => by
      have hinl : ∀ g : TriangleGroup tS, toSdpST (alphaST g) = ⟨g, false⟩ := by
        have heq : toSdpST.comp alphaST = InvSdp.inlHom := by
          apply extTriangle
          · change toSdpST (alphaST (gen tS 0)) = ⟨gen tS 0, false⟩
            rw [alphaST_gen0, map_mul, map_mul, toSdpST_gen0, toSdpST_gen1]
            apply InvSdp.ext
            · change 1 * tauEquiv (gen tS 1) * tauEquiv 1 = gen tS 0
              simp
            · rfl
          · change toSdpST (alphaST (gen tS 1)) = ⟨gen tS 1, false⟩
            rw [alphaST_gen1, toSdpST_gen1]
          · change toSdpST (alphaST (gen tS 2)) = ⟨gen tS 2, false⟩
            rw [alphaST_gen2, map_pow, sq, toSdpST_gen2]
            apply InvSdp.ext
            · change (gen tS 1)⁻¹ * tauEquiv (gen tS 1)⁻¹ = gen tS 2
              rw [map_inv, tauEquiv_apply, tauHom_gen1, ← mul_inv_rev, tS_mul_inv, inv_inv]
            · rfl
        intro g; exact DFunLike.congr_fun heq g
      cases x2
      · change toSdpST (alphaST x1 * 1) = ⟨x1, false⟩
        rw [mul_one, hinl]
      · change toSdpST (alphaST x1 * gen tT 0) = ⟨x1, true⟩
        rw [map_mul, hinl, toSdpST_gen0]; apply InvSdp.ext <;> simp
    map_mul' := toSdpST.map_mul }

noncomputable def indexTwoSubgroup : Subgroup (TriangleGroup tT) :=
  MonoidHom.ker (InvSdp.sndHom.comp equivSdpST.toMonoidHom)

lemma indexTwoSubgroup_finiteIndex : indexTwoSubgroup.FiniteIndex := by
  have : Finite (TriangleGroup tT ⧸ indexTwoSubgroup) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange
      (InvSdp.sndHom.comp equivSdpST.toMonoidHom)).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

noncomputable def equivS_indexTwoSubgroup : TriangleGroup tS ≃* indexTwoSubgroup :=
  { toFun := fun g => ⟨alphaST g, by
      change InvSdp.sndHom (equivSdpST (alphaST g)) = 1
      have h : equivSdpST (alphaST g) = ⟨g, false⟩ := by
        have h1 : fromSdpST ⟨g, false⟩ = alphaST g := by simp [fromSdpST]
        rw [← h1]
        exact equivSdpST.apply_symm_apply ⟨g, false⟩
      rw [h]; rfl⟩
    invFun := fun h => (equivSdpST h.1).fst
    left_inv := fun g => by
      have h : equivSdpST (alphaST g) = ⟨g, false⟩ := by
        have h1 : fromSdpST ⟨g, false⟩ = alphaST g := by simp [fromSdpST]
        rw [← h1]
        exact equivSdpST.apply_symm_apply ⟨g, false⟩
      simp [h]
    right_inv := fun ⟨h, hh⟩ => by
      apply Subtype.ext
      have hsnd : (equivSdpST h).snd = false := by
        change InvSdp.sndHom (equivSdpST h) = 1 at hh
        cases hb : (equivSdpST h).snd
        · rfl
        · have h1 : InvSdp.sndHom (equivSdpST h) = Multiplicative.ofAdd (1 : ZMod 2) := by
            change (if (equivSdpST h).snd then Multiplicative.ofAdd (1 : ZMod 2) else 1) = _
            rw [hb]; rfl
          rw [h1] at hh
          exact absurd hh (by decide)
      have h2 := equivSdpST.symm_apply_apply h
      change fromSdpST (equivSdpST h) = h at h2
      simpa [fromSdpST, hsnd] using h2
    map_mul' := fun g₁ g₂ => by
      apply Subtype.ext; exact map_mul alphaST g₁ g₂ }

/-! ## Section 4: Coxeter Group `W(3, 3, 5)` and Injection `TriangleGroup tS ↪ W(3, 3, 5)` -/

def M335 : CoxeterMatrix (Fin 3) where
  M := ![![1, 3, 5], ![3, 1, 3], ![5, 3, 1]]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal := by intro i; fin_cases i <;> rfl
  off_diagonal := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

abbrev W335 := M335.Group
noncomputable abbrev cs335 : CoxeterSystem M335 W335 := M335.toCoxeterSystem

noncomputable def thetaHom : TriangleGroup tS →* TriangleGroup tS :=
  liftTriangle tS (gen tS 0)⁻¹ (gen tS 0 * (gen tS 1)⁻¹ * (gen tS 0)⁻¹) (gen tS 2)⁻¹
    (by rw [inv_pow, gen_pow_p tS, inv_one])
    (by rw [conj_pow, inv_pow, gen_pow_q tS, inv_one]; group)
    (by rw [inv_pow, gen_pow_r tS, inv_one])
    (by
      calc (gen tS 0)⁻¹ * (gen tS 0 * (gen tS 1)⁻¹ * (gen tS 0)⁻¹) * (gen tS 2)⁻¹
          = (gen tS 2 * gen tS 0 * gen tS 1)⁻¹ := by group
        _ = 1 := by rw [tS_zxy, inv_one])

@[simp] lemma thetaHom_gen0 : thetaHom (gen tS 0) = (gen tS 0)⁻¹ := liftTriangle_gen0 ..
@[simp] lemma thetaHom_gen1 : thetaHom (gen tS 1) = gen tS 0 * (gen tS 1)⁻¹ * (gen tS 0)⁻¹ := liftTriangle_gen1 ..
@[simp] lemma thetaHom_gen2 : thetaHom (gen tS 2) = (gen tS 2)⁻¹ := liftTriangle_gen2 ..

lemma thetaHom_comp_self : thetaHom.comp thetaHom = MonoidHom.id _ := by
  apply extTriangle
  · simp [MonoidHom.comp_apply]
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, thetaHom_gen1, map_mul, map_inv, thetaHom_gen0]
    group
  · simp [MonoidHom.comp_apply]

noncomputable def thetaEquiv : TriangleGroup tS ≃* TriangleGroup tS :=
  { toFun := thetaHom
    invFun := thetaHom
    left_inv := fun g => DFunLike.congr_fun thetaHom_comp_self g
    right_inv := fun g => DFunLike.congr_fun thetaHom_comp_self g
    map_mul' := thetaHom.map_mul }

@[simp] lemma thetaEquiv_apply (g : TriangleGroup tS) : thetaEquiv g = thetaHom g := rfl

lemma thetaEquiv_invol (g : TriangleGroup tS) : thetaEquiv (thetaEquiv g) = g :=
  DFunLike.congr_fun thetaHom_comp_self g

abbrev SdpW := InvSdp thetaEquiv thetaEquiv_invol

noncomputable def betaSW : TriangleGroup tS →* W335 :=
  liftTriangle tS (cs335.simple 0 * cs335.simple 1)
    (cs335.simple 1 * cs335.simple 2) (cs335.simple 2 * cs335.simple 0)
    (cs335.simple_mul_simple_pow 0 1)
    (cs335.simple_mul_simple_pow 1 2)
    (cs335.simple_mul_simple_pow 2 0)
    (by
      have h0 := cs335.simple_mul_simple_self 0
      have h1 := cs335.simple_mul_simple_self 1
      have h2 := cs335.simple_mul_simple_self 2
      calc (cs335.simple 0 * cs335.simple 1) * (cs335.simple 1 * cs335.simple 2) *
            (cs335.simple 2 * cs335.simple 0)
          = cs335.simple 0 * (cs335.simple 1 * cs335.simple 1) *
            (cs335.simple 2 * cs335.simple 2) * cs335.simple 0 := by group
        _ = cs335.simple 0 * 1 * 1 * cs335.simple 0 := by rw [h1, h2]
        _ = 1 := by simpa using h0)

noncomputable def gammaW : W335 →* SdpW :=
  cs335.lift ⟨![⟨1, true⟩, ⟨(gen tS 0)⁻¹, true⟩, ⟨gen tS 2, true⟩], by
    intro i j
    have hth0 : thetaEquiv (gen tS 0) = (gen tS 0)⁻¹ := thetaHom_gen0
    have hth2 : thetaEquiv (gen tS 2) = (gen tS 2)⁻¹ := thetaHom_gen2
    fin_cases i <;> fin_cases j
    · change (⟨1, true⟩ * ⟨1, true⟩ : SdpW) ^ 1 = 1
      rw [pow_one]; apply InvSdp.ext <;> simp
    · have hmul : (⟨1, true⟩ * ⟨(gen tS 0)⁻¹, true⟩ : SdpW) = InvSdp.inlHom (gen tS 0) := by
        apply InvSdp.ext
        · change 1 * thetaEquiv (gen tS 0)⁻¹ = gen tS 0
          rw [map_inv, hth0, inv_inv, one_mul]
        · rfl
      change (⟨1, true⟩ * ⟨(gen tS 0)⁻¹, true⟩ : SdpW) ^ 3 = 1
      rw [hmul, ← map_pow, show (gen tS 0) ^ 3 = 1 from gen_pow_p tS, map_one]
    · have hmul : (⟨1, true⟩ * ⟨gen tS 2, true⟩ : SdpW) = InvSdp.inlHom (gen tS 2)⁻¹ := by
        apply InvSdp.ext
        · change 1 * thetaEquiv (gen tS 2) = (gen tS 2)⁻¹
          rw [hth2, one_mul]
        · rfl
      change (⟨1, true⟩ * ⟨gen tS 2, true⟩ : SdpW) ^ 5 = 1
      rw [hmul, ← map_pow, inv_pow, show (gen tS 2) ^ 5 = 1 from gen_pow_r tS, inv_one, map_one]
    · have hmul : (⟨(gen tS 0)⁻¹, true⟩ * ⟨1, true⟩ : SdpW) = InvSdp.inlHom (gen tS 0)⁻¹ := by
        apply InvSdp.ext
        · change (gen tS 0)⁻¹ * thetaEquiv 1 = (gen tS 0)⁻¹
          simp
        · rfl
      change (⟨(gen tS 0)⁻¹, true⟩ * ⟨1, true⟩ : SdpW) ^ 3 = 1
      rw [hmul, ← map_pow, inv_pow, show (gen tS 0) ^ 3 = 1 from gen_pow_p tS, inv_one, map_one]
    · change (⟨(gen tS 0)⁻¹, true⟩ * ⟨(gen tS 0)⁻¹, true⟩ : SdpW) ^ 1 = 1
      rw [pow_one]; apply InvSdp.ext
      · change (gen tS 0)⁻¹ * thetaEquiv (gen tS 0)⁻¹ = 1
        rw [map_inv, hth0, inv_inv, inv_mul_cancel]
      · rfl
    · have hmul : (⟨(gen tS 0)⁻¹, true⟩ * ⟨gen tS 2, true⟩ : SdpW) = InvSdp.inlHom (gen tS 1) := by
        apply InvSdp.ext
        · change (gen tS 0)⁻¹ * thetaEquiv (gen tS 2) = gen tS 1
          rw [hth2]
          calc (gen tS 0)⁻¹ * (gen tS 2)⁻¹
              = (gen tS 2 * gen tS 0)⁻¹ := (mul_inv_rev _ _).symm
            _ = (gen tS 2 * gen tS 0)⁻¹ * (gen tS 2 * gen tS 0 * gen tS 1) := by rw [tS_zxy, mul_one]
            _ = gen tS 1 := by group
        · rfl
      change (⟨(gen tS 0)⁻¹, true⟩ * ⟨gen tS 2, true⟩ : SdpW) ^ 3 = 1
      rw [hmul, ← map_pow, show (gen tS 1) ^ 3 = 1 from gen_pow_q tS, map_one]
    · have hmul : (⟨gen tS 2, true⟩ * ⟨1, true⟩ : SdpW) = InvSdp.inlHom (gen tS 2) := by
        apply InvSdp.ext
        · change gen tS 2 * thetaEquiv 1 = gen tS 2
          simp
        · rfl
      change (⟨gen tS 2, true⟩ * ⟨1, true⟩ : SdpW) ^ 5 = 1
      rw [hmul, ← map_pow, show (gen tS 2) ^ 5 = 1 from gen_pow_r tS, map_one]
    · have hmul : (⟨gen tS 2, true⟩ * ⟨(gen tS 0)⁻¹, true⟩ : SdpW) = InvSdp.inlHom (gen tS 1)⁻¹ := by
        apply InvSdp.ext
        · change gen tS 2 * thetaEquiv (gen tS 0)⁻¹ = (gen tS 1)⁻¹
          rw [map_inv, hth0, inv_inv]
          exact eq_inv_of_mul_eq_one_left tS_zxy
        · rfl
      change (⟨gen tS 2, true⟩ * ⟨(gen tS 0)⁻¹, true⟩ : SdpW) ^ 3 = 1
      rw [hmul, ← map_pow, inv_pow, show (gen tS 1) ^ 3 = 1 from gen_pow_q tS, inv_one, map_one]
    · change (⟨gen tS 2, true⟩ * ⟨gen tS 2, true⟩ : SdpW) ^ 1 = 1
      rw [pow_one]; apply InvSdp.ext
      · change gen tS 2 * thetaEquiv (gen tS 2) = 1
        rw [hth2, mul_inv_cancel]
      · rfl⟩

lemma betaSW_injective : Function.Injective betaSW := by
  have hth0 : thetaEquiv (gen tS 0) = (gen tS 0)⁻¹ := thetaHom_gen0
  have hth2 : thetaEquiv (gen tS 2) = (gen tS 2)⁻¹ := thetaHom_gen2
  have hg0 : gammaW (cs335.simple 0) = ⟨1, true⟩ := cs335.lift_apply_simple _ 0
  have hg1 : gammaW (cs335.simple 1) = ⟨(gen tS 0)⁻¹, true⟩ := cs335.lift_apply_simple _ 1
  have hg2 : gammaW (cs335.simple 2) = ⟨gen tS 2, true⟩ := cs335.lift_apply_simple _ 2
  have heq : gammaW.comp betaSW = InvSdp.inlHom := by
    apply extTriangle
    · change gammaW (betaSW (gen tS 0)) = ⟨gen tS 0, false⟩
      have hb0 : betaSW (gen tS 0) = cs335.simple 0 * cs335.simple 1 := liftTriangle_gen0 ..
      rw [hb0, map_mul, hg0, hg1]
      apply InvSdp.ext
      · change 1 * thetaEquiv (gen tS 0)⁻¹ = gen tS 0
        rw [map_inv, hth0, inv_inv, one_mul]
      · rfl
    · change gammaW (betaSW (gen tS 1)) = ⟨gen tS 1, false⟩
      have hb1 : betaSW (gen tS 1) = cs335.simple 1 * cs335.simple 2 := liftTriangle_gen1 ..
      rw [hb1, map_mul, hg1, hg2]
      apply InvSdp.ext
      · change (gen tS 0)⁻¹ * thetaEquiv (gen tS 2) = gen tS 1
        rw [hth2]
        calc (gen tS 0)⁻¹ * (gen tS 2)⁻¹
            = (gen tS 2 * gen tS 0)⁻¹ := (mul_inv_rev _ _).symm
          _ = (gen tS 2 * gen tS 0)⁻¹ * (gen tS 2 * gen tS 0 * gen tS 1) := by rw [tS_zxy, mul_one]
          _ = gen tS 1 := by group
      · rfl
    · change gammaW (betaSW (gen tS 2)) = ⟨gen tS 2, false⟩
      have hb2 : betaSW (gen tS 2) = cs335.simple 2 * cs335.simple 0 := liftTriangle_gen2 ..
      rw [hb2, map_mul, hg2, hg0]
      apply InvSdp.ext <;> simp
  intro g₁ g₂ h
  have h' := congrArg gammaW h
  have h1 := DFunLike.congr_fun heq g₁
  have h2 := DFunLike.congr_fun heq g₂
  simp only [MonoidHom.comp_apply] at h1 h2
  rw [h1, h2] at h'
  exact congrArg InvSdp.fst h'

/-! ## Section 5: General Exchange Condition for Coxeter Systems -/

section ExchangeCondition

open scoped Classical

variable {B W : Type*} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)

private abbrev Refl (cs : CoxeterSystem M W) := { t : W // cs.IsReflection t }

private structure ReflSdp (cs : CoxeterSystem M W) where
  fn : Refl cs → ZMod 2
  elt : W

private lemma ReflSdp.ext {x y : ReflSdp cs} (h1 : x.fn = y.fn) (h2 : x.elt = y.elt) : x = y := by
  cases x; cases y; congr

private def conjRefl (w : W) (t : Refl cs) : Refl cs :=
  ⟨w * t.1 * w⁻¹, t.2.conj w⟩

private lemma conjRefl_one (t : Refl cs) : conjRefl cs 1 t = t := by
  apply Subtype.ext; simp [conjRefl]

private lemma conjRefl_mul (w u : W) (t : Refl cs) :
    conjRefl cs (w * u) t = conjRefl cs w (conjRefl cs u t) := by
  apply Subtype.ext; simp [conjRefl, mul_assoc]

private def ReflSdp.mul (x y : ReflSdp cs) : ReflSdp cs :=
  ⟨x.fn + fun t => y.fn (conjRefl cs x.elt⁻¹ t), x.elt * y.elt⟩

private def ReflSdp.one : ReflSdp cs := ⟨0, 1⟩

private def ReflSdp.inv (x : ReflSdp cs) : ReflSdp cs :=
  ⟨fun t => x.fn (conjRefl cs x.elt t), x.elt⁻¹⟩

private instance : Group (ReflSdp cs) where
  one := ReflSdp.one cs
  mul := ReflSdp.mul cs
  inv := ReflSdp.inv cs
  mul_assoc x y z := by
    apply ReflSdp.ext
    · ext t
      change x.fn t + y.fn (conjRefl cs x.elt⁻¹ t) + z.fn (conjRefl cs (x.elt * y.elt)⁻¹ t) =
        x.fn t + (y.fn (conjRefl cs x.elt⁻¹ t) + z.fn (conjRefl cs y.elt⁻¹ (conjRefl cs x.elt⁻¹ t)))
      rw [mul_inv_rev, conjRefl_mul]; ring
    · exact mul_assoc _ _ _
  one_mul x := by
    apply ReflSdp.ext
    · ext t
      change (0 : Refl cs → ZMod 2) t + x.fn (conjRefl cs (1 : W)⁻¹ t) = x.fn t
      simp [conjRefl_one]
    · exact one_mul _
  mul_one x := by
    apply ReflSdp.ext
    · ext t
      change x.fn t + (0 : Refl cs → ZMod 2) (conjRefl cs x.elt⁻¹ t) = x.fn t
      simp
    · exact mul_one _
  inv_mul_cancel x := by
    apply ReflSdp.ext
    · ext t
      change x.fn (conjRefl cs x.elt t) + x.fn (conjRefl cs x.elt⁻¹⁻¹ t) = (0 : Refl cs → ZMod 2) t
      rw [inv_inv]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc x.fn (conjRefl cs x.elt t) + x.fn (conjRefl cs x.elt t)
          = (2 : ZMod 2) * x.fn (conjRefl cs x.elt t) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · exact inv_mul_cancel _

private lemma ReflSdp.one_fn : (1 : ReflSdp cs).fn = 0 := rfl
private lemma ReflSdp.one_elt : (1 : ReflSdp cs).elt = 1 := rfl
private lemma ReflSdp.mul_fn (x y : ReflSdp cs) :
    (x * y).fn = x.fn + fun t => y.fn (conjRefl cs x.elt⁻¹ t) := rfl
private lemma ReflSdp.mul_elt (x y : ReflSdp cs) : (x * y).elt = x.elt * y.elt := rfl

private noncomputable def reflGen (i : B) : ReflSdp cs :=
  ⟨fun t => if t.1 = cs.simple i then 1 else 0, cs.simple i⟩

private lemma prod_map_reflGen (ω : List B) :
    (ω.map (reflGen cs)).prod =
      ⟨fun t => (cs.leftInvSeq ω).countP (fun r => decide (t.1 = r)), cs.wordProd ω⟩ := by
  induction ω with
  | nil =>
    apply ReflSdp.ext
    · ext t
      change (0 : Refl cs → ZMod 2) t = _
      simp [CoxeterSystem.leftInvSeq]
    · change (1 : W) = cs.wordProd []
      simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, ih]
    apply ReflSdp.ext
    · ext t
      have hcount : ∀ (l : List W),
          (l.map (MulAut.conj (cs.simple i))).countP (fun r => decide (t.1 = r)) =
          l.countP (fun r => decide ((conjRefl cs (cs.simple i)⁻¹ t).1 = r)) := by
        intro l
        rw [List.countP_map]
        refine List.countP_congr fun r _ => ?_
        simp only [Function.comp_apply, MulAut.conj_apply, conjRefl, cs.inv_simple, decide_eq_true_eq]
        constructor
        · intro h
          calc cs.simple i * t.1 * cs.simple i
              = cs.simple i * (cs.simple i * r * cs.simple i) * cs.simple i := by rw [h]
            _ = (cs.simple i * cs.simple i) * r * (cs.simple i * cs.simple i) := by group
            _ = r := by rw [cs.simple_mul_simple_self, one_mul, mul_one]
        · intro h
          calc t.1 = (cs.simple i * cs.simple i) * t.1 * (cs.simple i * cs.simple i) := by
                rw [cs.simple_mul_simple_self, one_mul, mul_one]
            _ = cs.simple i * (cs.simple i * t.1 * cs.simple i) * cs.simple i := by group
            _ = cs.simple i * r * cs.simple i := by rw [h]
      rw [ReflSdp.mul_fn, Pi.add_apply]
      dsimp only [reflGen]
      rw [CoxeterSystem.leftInvSeq, List.countP_cons, hcount]
      by_cases hti : t.1 = cs.simple i <;> simp [hti, add_comm]
    · change cs.simple i * cs.wordProd ω = cs.wordProd (i :: ω)
      rw [cs.wordProd_cons]

private lemma alternatingWord_two_mul_prod (i j : B) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i j (2 * m)).map (reflGen cs)).prod =
      (reflGen cs i * reflGen cs j) ^ m := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 from by omega]
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    have hev : Even (2 * m) := ⟨m, by omega⟩
    have hodd : ¬ Even (2 * m + 1) := by simp
    simp only [hev, hodd, ↓reduceIte, List.map_cons, List.prod_cons, ih, pow_succ', mul_assoc]

private lemma reflGen_isLiftable : M.IsLiftable (reflGen cs) := by
  intro i j
  rw [← alternatingWord_two_mul_prod, prod_map_reflGen]
  apply ReflSdp.ext
  · ext t
    change (((cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))).countP
      (fun r => decide (t.1 = r)) : ℕ) : ZMod 2) = 0
    set L := cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))
    have hlen : L.length = 2 * M i j := by simp [L]
    have hper : ∀ k (hk : k < M i j),
        L[k + M i j]'(by omega) = L[k]'(by omega) := by
      intro k hk
      simp only [L]
      rw [cs.getElem_leftInvSeq_alternatingWord i j (M i j) (k + M i j) (by omega),
          cs.getElem_leftInvSeq_alternatingWord i j (M i j) k (by omega),
          cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow]
      have h1 : ¬ Even (2 * (k + M i j) + 1) := by simp [parity_simps]
      have h2 : ¬ Even (2 * k + 1) := by simp [parity_simps]
      have hd1 : (2 * (k + M i j) + 1) / 2 = k + M i j := by omega
      have hd2 : (2 * k + 1) / 2 = k := by omega
      simp only [h1, h2, ↓reduceIte, hd1, hd2, pow_add, cs.simple_mul_simple_pow' i j, mul_one]
    have hsplit : L = L.take (M i j) ++ L.drop (M i j) := (List.take_append_drop _ _).symm
    have heq_halves : L.drop (M i j) = L.take (M i j) := by
      apply List.ext_getElem
      · simp [hlen]; omega
      · intro k h1 h2
        rw [List.getElem_drop, List.getElem_take]
        have hk : k < M i j := by simp [hlen] at h1; omega
        simpa [add_comm] using hper k hk
    rw [hsplit, heq_halves, List.countP_append]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc ((L.take (M i j)).countP (fun r => decide (t.1 = r)) : ZMod 2) +
          ((L.take (M i j)).countP (fun r => decide (t.1 = r)) : ZMod 2)
        = (2 : ZMod 2) * ((L.take (M i j)).countP (fun r => decide (t.1 = r)) : ZMod 2) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · change cs.wordProd (CoxeterSystem.alternatingWord i j (2 * M i j)) = 1
    rw [cs.prod_alternatingWord_eq_mul_pow]
    have hev : Even (2 * M i j) := ⟨M i j, by omega⟩
    have hd : 2 * M i j / 2 = M i j := by omega
    simp [hev, hd, cs.simple_mul_simple_pow]

private noncomputable def reflSdpHom : W →* ReflSdp cs :=
  cs.lift ⟨reflGen cs, reflGen_isLiftable cs⟩

private lemma reflSdpHom_wordProd (ω : List B) :
    reflSdpHom cs (cs.wordProd ω) =
      ⟨fun t => (cs.leftInvSeq ω).countP (fun r => decide (t.1 = r)), cs.wordProd ω⟩ := by
  rw [← prod_map_reflGen]
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [CoxeterSystem.wordProd_cons, map_mul, List.map_cons, List.prod_cons, ih]
    congr 1
    exact cs.lift_apply_simple _ i

private lemma countP_eq_one_iff_mem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (a : α) :
    l.countP (fun r => decide (a = r)) = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, ih hl.2]
    by_cases hax : a = x
    · subst hax; simp [hl.1]
    · simp [hax]

theorem left_exchange {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hd : cs.IsLeftDescent (cs.wordProd ω) i) :
    ∃ j < ω.length, cs.simple i * cs.wordProd ω = cs.wordProd (ω.eraseIdx j) := by
  set w := cs.wordProd ω
  set w' := cs.simple i * w
  obtain ⟨ω', hω', hw'⟩ := cs.exists_isReduced w'
  have hw_eq : w = cs.simple i * cs.wordProd ω' := by
    rw [← hw']; simp [w', ← mul_assoc]
  have hsi_not_mem : cs.simple i ∉ cs.leftInvSeq ω' := by
    intro hmem
    have hinv := cs.isLeftInversion_of_mem_leftInvSeq hω' hmem
    have hlt : cs.length (cs.simple i * w') < cs.length w' := by
      have h2 := hinv.2
      rwa [← hw'] at h2
    have hww : cs.simple i * w' = w := by simp [w', ← mul_assoc]
    rw [hww] at hlt
    exact lt_asymm hd hlt
  have hEq : (⟨fun t => (cs.leftInvSeq ω).countP (fun r => decide (t.1 = r)), w⟩ : ReflSdp cs) =
      reflGen cs i * ⟨fun t => (cs.leftInvSeq ω').countP (fun r => decide (t.1 = r)), cs.wordProd ω'⟩ := by
    have h1 := reflSdpHom_wordProd cs ω
    have h2 := reflSdpHom_wordProd cs ω'
    have h3 : reflSdpHom cs w = reflGen cs i * reflSdpHom cs (cs.wordProd ω') := by
      rw [hw_eq, map_mul]; congr 1; exact cs.lift_apply_simple _ i
    rw [h1, h2] at h3
    exact h3
  have hΦ := congrArg (fun x : ReflSdp cs => x.fn ⟨cs.simple i, cs.isReflection_simple i⟩) hEq
  change (((cs.leftInvSeq ω).countP (fun r => decide (cs.simple i = r)) : ℕ) : ZMod 2) =
    (if cs.simple i = cs.simple i then (1 : ZMod 2) else 0) +
      (((cs.leftInvSeq ω').countP (fun r => decide ((conjRefl cs (cs.simple i)⁻¹ ⟨cs.simple i, cs.isReflection_simple i⟩).1 = r)) : ℕ) : ZMod 2) at hΦ
  have hconj_si : (conjRefl cs (cs.simple i)⁻¹ ⟨cs.simple i, cs.isReflection_simple i⟩).1 = cs.simple i := by
    simp [conjRefl, cs.inv_simple, cs.simple_mul_simple_self]
  rw [hconj_si, if_pos rfl, countP_eq_one_iff_mem hω.nodup_leftInvSeq,
    countP_eq_one_iff_mem hω'.nodup_leftInvSeq, if_neg hsi_not_mem] at hΦ
  have hmem : cs.simple i ∈ cs.leftInvSeq ω := by
    by_contra hnot
    rw [if_neg hnot] at hΦ
    simp at hΦ
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hj' : j < ω.length := by simpa using hj
  refine ⟨j, hj', ?_⟩
  have h1 := cs.getD_leftInvSeq_mul_wordProd ω j
  rw [List.getD_eq_getElem _ _ hj, hget] at h1
  exact h1

theorem right_exchange {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hd : cs.IsRightDescent (cs.wordProd ω) i) :
    ∃ j < ω.length, cs.wordProd ω * cs.simple i = cs.wordProd (ω.eraseIdx j) := by
  have hrev : cs.IsReduced ω.reverse := hω.reverse
  have hld : cs.IsLeftDescent (cs.wordProd ω.reverse) i := by
    rw [cs.wordProd_reverse]
    exact cs.isLeftDescent_inv_iff.mpr hd
  obtain ⟨k, hk, heq⟩ := left_exchange cs hrev hld
  have hk' : k < ω.length := by simpa using hk
  refine ⟨ω.length - 1 - k, by omega, ?_⟩
  have hinv := congrArg Inv.inv heq
  simp only [mul_inv_rev, cs.inv_simple, cs.wordProd_reverse, inv_inv] at hinv
  rw [hinv, ← cs.wordProd_reverse]
  congr 1
  apply List.ext_getElem
  · simp [List.length_eraseIdx, hk']
    omega
  · intro m hm1 hm2
    have hlen1 : (ω.reverse.eraseIdx k).length = ω.length - 1 := by
      rw [List.length_eraseIdx_of_lt (by simpa using hk')]; simp
    have hm : m < ω.length - 1 := by simpa [hlen1] using hm1
    rw [List.getElem_reverse, List.getElem_eraseIdx, List.getElem_eraseIdx]
    simp only [hlen1]
    split_ifs with h1 h2 h3
    · omega
    · rw [List.getElem_reverse]; congr 1; omega
    · rw [List.getElem_reverse]; congr 1; omega
    · omega

end ExchangeCondition

/-! ## Section 6: Explicit `sl_2(ℝ)` Realization and Tits Representation of `W(3, 3, 5)` -/

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def s3 : ℝ := Real.sqrt 3
noncomputable def y2 : ℝ := -(2 + phi) / (2 * s3)
noncomputable def z2 : ℝ := Real.sqrt (Real.sqrt 5 / 3)

lemma phi_pos : 0 < phi := by unfold phi; positivity
lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
lemma z2_pos : 0 < z2 := Real.sqrt_pos.mpr (by positivity)
lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith
lemma z2_sq : z2 ^ 2 = Real.sqrt 5 / 3 := Real.sq_sqrt (by positivity)
lemma two_phi_sub_one : 2 * phi - 1 = Real.sqrt 5 := by unfold phi; ring

/-- The bilinear form `B` of the `(3, 3, 5)` Coxeter matrix. -/
noncomputable def B335 (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | 0, 1 => -1 / 2
  | 1, 0 => -1 / 2
  | 1, 2 => -1 / 2
  | 2, 1 => -1 / 2
  | 0, 2 => -phi / 2
  | 2, 0 => -phi / 2

lemma B335_symm (i j : Fin 3) : B335 i j = B335 j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Three explicit traceless involutions `E 0, E 1, E 2 ∈ M_2(ℝ)` whose Gram matrix
under `(X, Y) ↦ (1/2) tr(XY)` is `B335`. -/
noncomputable def Emat : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 0, -1]
  | 1 => !![-1 / 2, s3 / 2; s3 / 2, 1 / 2]
  | 2 => !![-phi / 2, y2 - z2; y2 + z2, phi / 2]

lemma y2_sq_sub_z2_sq : (phi / 2) ^ 2 + (y2 ^ 2 - z2 ^ 2) = 1 := by
  unfold y2
  have hs3 : s3 ^ 2 = 3 := s3_sq
  have hphi : phi ^ 2 = phi + 1 := phi_sq
  have hz : z2 ^ 2 = Real.sqrt 5 / 3 := z2_sq
  have h5 : Real.sqrt 5 = 2 * phi - 1 := two_phi_sub_one.symm
  have hs3ne : s3 ≠ 0 := s3_pos.ne'
  rw [hz, h5]
  field_simp [hs3ne]
  rw [hs3]
  nlinarith

lemma Emat_sq (i : Fin 3) : Emat i * Emat i = 1 := by
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Emat, Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [Emat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (have := s3_sq; nlinarith)
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [Emat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (have := y2_sq_sub_z2_sq; nlinarith)

lemma Emat_det (i : Fin 3) : (Emat i).det = -1 := by
  fin_cases i
  · simp [Emat, Matrix.det_fin_two]
  · simp [Emat, Matrix.det_fin_two]; have := s3_sq; nlinarith
  · simp [Emat, Matrix.det_fin_two]; have := y2_sq_sub_z2_sq; nlinarith

lemma Emat_anticomm (i j : Fin 3) :
    Emat i * Emat j + Emat j * Emat i = (2 * B335 i j) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs3 : s3 ^ 2 = 3 := s3_sq
  have hs3ne : s3 ≠ 0 := s3_pos.ne'
  have hy2 : y2 * s3 = -(2 + phi) / 2 := by
    unfold y2; field_simp [hs3ne]
  have h2sq := y2_sq_sub_z2_sq
  fin_cases i <;> fin_cases j <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Emat, B335, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
      norm_num <;>
      try nlinarith)

lemma Emat_reflect (i j : Fin 3) :
    -(Emat i * Emat j * Emat i) = Emat j - (2 * B335 i j) • Emat i := by
  have h1 := congrArg (· * Emat i) (Emat_anticomm i j)
  simp only [add_mul, mul_assoc, Emat_sq, mul_one, smul_mul_assoc, one_mul] at h1
  -- h1 : Emat i * (Emat j * Emat i) + Emat j = (2 * B335 i j) • Emat i
  calc -(Emat i * Emat j * Emat i)
      = -(Emat i * (Emat j * Emat i)) := by rw [mul_assoc]
    _ = Emat j - (Emat i * (Emat j * Emat i) + Emat j) := by abel
    _ = Emat j - (2 * B335 i j) • Emat i := by rw [h1]

/-- Linear combination `c ↦ ∑ k, c k • Emat k`. -/
noncomputable def linComb : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun c := ∑ k : Fin 3, c k • Emat k
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, mul_smul]

lemma linComb_injective : Function.Injective linComb := by
  intro c₁ c₂ h
  have h0 : linComb (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
  set d := c₁ - c₂
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h0
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h0
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h0
  simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Emat, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.zero_apply] at h00 h01 h10
  have hz2 : z2 ≠ 0 := z2_pos.ne'
  have hs3 : s3 ≠ 0 := s3_pos.ne'
  have hd2 : d 2 = 0 := by
    have : 2 * d 2 * z2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith
    · exact absurd h2 hz2
  have hd1 : d 1 = 0 := by
    have : d 1 * (s3 / 2) = 0 := by rw [hd2] at h01; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd h1 (div_ne_zero hs3 (by norm_num))
  have hd0 : d 0 = 0 := by rw [hd1, hd2] at h00; linarith
  ext k
  fin_cases k
  · exact sub_eq_zero.mp hd0
  · exact sub_eq_zero.mp hd1
  · exact sub_eq_zero.mp hd2

/-- Simple reflection linear map on `ℝ^3` for the Tits representation of `W(3, 3, 5)`. -/
noncomputable def titsRefl (i : Fin 3) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofInvolutive
    { toFun := fun c => c - (2 * ∑ k : Fin 3, B335 i k * c k) • Pi.single i (1 : ℝ)
      map_add' := fun c₁ c₂ => by
        ext m; simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r c => by
        ext m
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, RingHom.id_apply]
        have : ∑ k : Fin 3, B335 i k * (r * c k) = r * ∑ k : Fin 3, B335 i k * c k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this]; ring }
    (fun c => by
      ext m
      have hBi : B335 i i = 1 := by fin_cases i <;> rfl
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ k : Fin 3, B335 i k * (c k - (2 * ∑ l : Fin 3, B335 i l * c l) * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k)) =
          -(∑ k : Fin 3, B335 i k * c k) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsing : (∑ k : Fin 3, B335 i k * ((2 * ∑ l : Fin 3, B335 i l * c l) * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k)) =
            2 * ∑ l : Fin 3, B335 i l * c l := by
          rw [Finset.sum_eq_single i]
          · simp [hBi]
          · intro k _ hki; simp [Pi.single_eq_of_ne hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsing]; ring
      rw [hsum]; ring)

@[simp] lemma titsRefl_apply (i : Fin 3) (c : Fin 3 → ℝ) :
    titsRefl i c = c - (2 * ∑ k : Fin 3, B335 i k * c k) • Pi.single i (1 : ℝ) := rfl

lemma linComb_titsRefl (i : Fin 3) (c : Fin 3 → ℝ) :
    linComb (titsRefl i c) = -(Emat i * linComb c * Emat i) := by
  have h1 : linComb (titsRefl i c) = linComb c - (2 * ∑ k : Fin 3, B335 i k * c k) • Emat i := by
    rw [titsRefl_apply, map_sub, map_smul]
    congr 2
    simp [linComb]
  rw [h1]
  simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_neg_distrib]
  have h2 : ∑ x : Fin 3, -(c x • (Emat i * Emat x * Emat i)) =
      ∑ x : Fin 3, c x • (Emat x - (2 * B335 i x) • Emat i) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_neg, Emat_reflect]
  rw [h2]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Explicit products `R_ij = E_i * E_j ∈ SL(2, ℝ)` and their exact orders. -/
lemma Emat_mul_pow_three_01 : (Emat 0 * Emat 1) ^ 3 = 1 := by
  have htr : Emat 0 * Emat 1 + Emat 1 * Emat 0 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have := Emat_anticomm 0 1
    norm_num [B335] at this
    exact this
  set R := Emat 0 * Emat 1
  have hRinv : Emat 1 * Emat 0 * R = 1 := by
    simp only [R, mul_assoc]
    rw [← mul_assoc (Emat 0) (Emat 0), Emat_sq, one_mul, Emat_sq]
  have hquad : R ^ 2 + R + 1 = 0 := by
    have h2 := congrArg (· * R) htr
    simp only [add_mul, hRinv, neg_mul, one_mul] at h2
    calc R ^ 2 + R + 1 = (R * R + 1) + R := by rw [sq]; abel
      _ = -R + R := by rw [h2]
      _ = 0 := neg_add_cancel R
  calc R ^ 3 = R * R ^ 2 := by rw [pow_succ']
    _ = R * (-(R + 1)) := by rw [show R ^ 2 = -(R + 1) by exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hquad)]
    _ = -(R ^ 2 + R) := by rw [mul_neg, mul_add, mul_one, sq]
    _ = 1 := by
        have : R ^ 2 + R = -1 := eq_neg_of_add_eq_zero_left hquad
        rw [this, neg_neg]

lemma Emat_mul_pow_three_12 : (Emat 1 * Emat 2) ^ 3 = 1 := by
  have htr : Emat 1 * Emat 2 + Emat 2 * Emat 1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have := Emat_anticomm 1 2
    norm_num [B335] at this
    exact this
  set R := Emat 1 * Emat 2
  have hRinv : Emat 2 * Emat 1 * R = 1 := by
    simp only [R, mul_assoc]
    rw [← mul_assoc (Emat 1) (Emat 1), Emat_sq, one_mul, Emat_sq]
  have hquad : R ^ 2 + R + 1 = 0 := by
    have h2 := congrArg (· * R) htr
    simp only [add_mul, hRinv, neg_mul, one_mul] at h2
    calc R ^ 2 + R + 1 = (R * R + 1) + R := by rw [sq]; abel
      _ = -R + R := by rw [h2]
      _ = 0 := neg_add_cancel R
  calc R ^ 3 = R * R ^ 2 := by rw [pow_succ']
    _ = R * (-(R + 1)) := by rw [show R ^ 2 = -(R + 1) by exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hquad)]
    _ = -(R ^ 2 + R) := by rw [mul_neg, mul_add, mul_one, sq]
    _ = 1 := by
        have : R ^ 2 + R = -1 := eq_neg_of_add_eq_zero_left hquad
        rw [this, neg_neg]

lemma Emat_mul_pow_five_20 : (Emat 2 * Emat 0) ^ 5 = 1 := by
  have htr : Emat 2 * Emat 0 + Emat 0 * Emat 2 = (-phi) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have := Emat_anticomm 2 0
    have hb : 2 * B335 2 0 = -phi := by unfold B335; ring
    rwa [hb] at this
  set R := Emat 2 * Emat 0
  have hRinv : Emat 0 * Emat 2 * R = 1 := by
    simp only [R, mul_assoc]
    rw [← mul_assoc (Emat 2) (Emat 2), Emat_sq, one_mul, Emat_sq]
  have hR2 : R ^ 2 = (-phi) • R - 1 := by
    have h2 := congrArg (· * R) htr
    simp only [add_mul, hRinv, smul_mul_assoc, one_mul] at h2
    rw [sq]
    exact eq_sub_of_add_eq h2
  have hR3 : R ^ 3 = phi • R + phi • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pow_succ', hR2, mul_sub, mul_smul_comm, ← sq, hR2, mul_one, smul_sub, smul_smul]
    have hps : (-phi) * (-phi) = phi + 1 := by nlinarith [phi_sq]
    rw [hps, add_smul, one_smul, neg_smul, sub_neg_eq_add]
    abel
  have hR4 : R ^ 4 = -R - phi • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pow_succ', hR3, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← sq, hR2,
      smul_sub, smul_smul]
    have hps : phi * (-phi) = -(phi + 1) := by nlinarith [phi_sq]
    rw [hps, neg_smul, add_smul, one_smul]
    abel
  rw [pow_succ', hR4, mul_sub, mul_neg, ← sq, hR2, mul_smul_comm, mul_one]
  simp only [neg_sub, neg_smul, sub_neg_eq_add]
  abel

lemma Emat_mul_pow_order (i j : Fin 3) : (Emat i * Emat j) ^ M335 i j = 1 := by
  have inv_pow_eq : ∀ (a b : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ),
      a * a = 1 → b * b = 1 → (a * b) ^ m = 1 → (b * a) ^ m = 1 := by
    intro a b m ha hb hab
    have hconj : ∀ k, a * (b * a) ^ k * a = (a * b) ^ k := by
      intro k; induction k with
      | zero => simpa using ha
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        calc a * ((b * a) ^ k * (b * a)) * a
            = a * (b * a) ^ k * b * (a * a) := by simp only [mul_assoc]
          _ = a * (b * a) ^ k * (a * a) * b := by rw [ha, mul_one, mul_one]
          _ = a * (b * a) ^ k * a * (a * b) := by simp only [mul_assoc]
    have h1 := hconj m
    rw [hab] at h1
    calc (b * a) ^ m = (a * a) * (b * a) ^ m * (a * a) := by rw [ha, one_mul, mul_one]
      _ = a * (a * (b * a) ^ m * a) * a := by simp only [mul_assoc]
      _ = a * 1 * a := by rw [h1]
      _ = 1 := by rw [mul_one, ha]
  fin_cases i <;> fin_cases j
  · simp [M335, Emat_sq]
  · exact Emat_mul_pow_three_01
  · exact inv_pow_eq _ _ 5 (Emat_sq 2) (Emat_sq 0) Emat_mul_pow_five_20
  · exact inv_pow_eq _ _ 3 (Emat_sq 0) (Emat_sq 1) Emat_mul_pow_three_01
  · simp [M335, Emat_sq]
  · exact Emat_mul_pow_three_12
  · exact Emat_mul_pow_five_20
  · exact inv_pow_eq _ _ 3 (Emat_sq 1) (Emat_sq 2) Emat_mul_pow_three_12
  · simp [M335, Emat_sq]

/-- Tits representation `σ : W335 →* (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
noncomputable def titsRep : W335 →* ((Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) :=
  cs335.lift ⟨titsRefl, by
    intro i j
    apply LinearEquiv.ext
    intro c
    apply linComb_injective
    have hpow : ∀ k (v : Fin 3 → ℝ),
        linComb (((titsRefl i * titsRefl j) ^ k) v) =
          (Emat i * Emat j) ^ k * linComb v * (Emat j * Emat i) ^ k := by
      intro k
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [pow_succ', pow_succ', pow_succ]
        change linComb ((titsRefl i * titsRefl j) (((titsRefl i * titsRefl j) ^ k) v)) = _
        rw [LinearEquiv.mul_apply, linComb_titsRefl, linComb_titsRefl, ih v]
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    rw [hpow, Emat_mul_pow_order i j, show M335 i j = M335 j i from M335.symmetric i j,
      Emat_mul_pow_order j i, one_mul, mul_one]
    rfl⟩

@[simp] lemma titsRep_simple (i : Fin 3) : titsRep (cs335.simple i) = titsRefl i :=
  cs335.lift_apply_simple _ i

/-! ## Section 7: Faithfulness of the Tits Representation of `W(3, 3, 5)` -/

private lemma titsRefl_single (a b : Fin 3) :
    titsRefl a (Pi.single b (1 : ℝ)) =
      Pi.single b (1 : ℝ) - (2 * B335 a b) • Pi.single a (1 : ℝ) := by
  rw [titsRefl_apply]
  congr 2
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma titsRefl_single_self (a : Fin 3) :
    titsRefl a (Pi.single a (1 : ℝ)) = -(Pi.single a (1 : ℝ)) := by
  rw [titsRefl_single]
  have hB : B335 a a = 1 := by fin_cases a <;> rfl
  rw [hB]; ext m; simp; ring

private lemma M335_B335_cases {i j : Fin 3} (hij : i ≠ j) :
    (M335 i j = 3 ∧ 2 * B335 i j = -1 ∧ 2 * B335 j i = -1) ∨
    (M335 i j = 5 ∧ 2 * B335 i j = -phi ∧ 2 * B335 j i = -phi) := by
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 1, 1 => exact absurd rfl hij
  | 2, 2 => exact absurd rfl hij
  | 0, 1 => left; exact ⟨rfl, by unfold B335; ring, by unfold B335; ring⟩
  | 1, 0 => left; exact ⟨rfl, by unfold B335; ring, by unfold B335; ring⟩
  | 1, 2 => left; exact ⟨rfl, by unfold B335; ring, by unfold B335; ring⟩
  | 2, 1 => left; exact ⟨rfl, by unfold B335; ring, by unfold B335; ring⟩
  | 0, 2 => right; exact ⟨rfl, by unfold B335; ring, by unfold B335; ring⟩
  | 2, 0 => right; exact ⟨rfl, by unfold B335; ring, by unfold B335; ring⟩

private lemma titsRefl_pair_pow_ne_one {i j : Fin 3} (hij : i ≠ j) {d : ℕ}
    (hd0 : 0 < d) (hdm : d < M335 i j) :
    (titsRefl i * titsRefl j) ^ d ≠ 1 := by
  intro h
  set ei : Fin 3 → ℝ := Pi.single i (1 : ℝ)
  set ej : Fin 3 → ℝ := Pi.single j (1 : ℝ)
  have h1 : (1 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) ei j = 0 := by
    simp [ei, Pi.single_eq_of_ne hij.symm]
  have hv : ((titsRefl i * titsRefl j) ^ d) ei j = 0 := by rw [h]; exact h1
  have hsi_i : titsRefl i ei = -ei := titsRefl_single_self i
  have hsj_j : titsRefl j ej = -ej := titsRefl_single_self j
  have hphi_pos : 0 < phi := phi_pos
  have hphi_sq : phi ^ 2 = phi + 1 := phi_sq
  have heij : ei j = 0 := Pi.single_eq_of_ne hij.symm 1
  have hejj : ej j = 1 := Pi.single_eq_same j 1
  rcases M335_B335_cases hij with ⟨hM, hBij, hBji⟩ | ⟨hM, hBij, hBji⟩
  · have hsi_j : titsRefl i ej = ej + ei := by
      rw [titsRefl_single, hBij]; ext m; simp; ring
    have hsj_i : titsRefl j ei = ei + ej := by
      rw [titsRefl_single, hBji]; ext m; simp; ring
    have hR1 : (titsRefl i * titsRefl j) ei = ej := by
      rw [LinearEquiv.mul_apply, hsj_i, map_add, hsi_i, hsi_j]; abel
    have hR2 : ((titsRefl i * titsRefl j) ^ 2) ei = -(ei + ej) := by
      rw [sq, LinearEquiv.mul_apply, hR1, LinearEquiv.mul_apply, hsj_j, map_neg, hsi_j]; abel
    rw [hM] at hdm
    interval_cases d
    · rw [pow_one, hR1, hejj] at hv; norm_num at hv
    · rw [hR2] at hv; simp [heij, hejj] at hv
  · have hsi_j : titsRefl i ej = ej + phi • ei := by
      rw [titsRefl_single, hBij]; ext m; simp; ring
    have hsj_i : titsRefl j ei = ei + phi • ej := by
      rw [titsRefl_single, hBji]; ext m; simp; ring
    have hR1 : (titsRefl i * titsRefl j) ei = phi • ei + phi • ej := by
      rw [LinearEquiv.mul_apply, hsj_i, map_add, map_smul, hsi_i, hsi_j]
      ext m; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ei m * hphi_sq
    have hR2 : ((titsRefl i * titsRefl j) ^ 2) ei = ej := by
      rw [sq, LinearEquiv.mul_apply, hR1, LinearEquiv.mul_apply, map_add, map_smul, map_smul,
        hsj_i, hsj_j, map_add, map_smul, map_smul, map_add, map_smul, map_neg, hsi_i, hsi_j]
      ext m; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (phi * ei m + ej m) * hphi_sq
    have hR3 : ((titsRefl i * titsRefl j) ^ 3) ei = -(phi • ei + ej) := by
      rw [pow_succ', LinearEquiv.mul_apply, hR2, LinearEquiv.mul_apply, hsj_j, map_neg, hsi_j]
      ext m; simp; ring
    have hR4 : ((titsRefl i * titsRefl j) ^ 4) ei = -(ei + phi • ej) := by
      rw [pow_succ', LinearEquiv.mul_apply, hR3, LinearEquiv.mul_apply, map_neg, map_add, map_smul,
        hsj_i, hsj_j, map_neg, map_add, map_smul, map_add, map_smul, map_neg, hsi_i, hsi_j]
      ext m; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-phi * ei m - ei m - ej m) * hphi_sq
    rw [hM] at hdm
    interval_cases d
    · rw [pow_one, hR1] at hv; simp [heij, hejj] at hv; linarith
    · rw [hR2, hejj] at hv; norm_num at hv
    · rw [hR3] at hv; simp [heij, hejj] at hv
    · rw [hR4] at hv; simp [heij, hejj] at hv; linarith

/-- Parity + dihedral exponent bound for any word in `{i, j}` under `titsRep`. -/
private lemma titsRep_word_in_pair {i j : Fin 3} (ω : List (Fin 3))
    (hω : ∀ a ∈ ω, a = i ∨ a = j) :
    let R := titsRefl i * titsRefl j
    let S := titsRefl i
    (Even ω.length → ∃ d : ℤ, 2 * |d| ≤ (ω.length : ℤ) ∧ titsRep (cs335.wordProd ω) = R ^ d) ∧
    (¬ Even ω.length → ∃ d : ℤ, |2 * d - 1| ≤ (ω.length : ℤ) ∧ titsRep (cs335.wordProd ω) = S * R ^ d) := by
  intro R S
  have hS2 : S * S = 1 := by
    have := titsRep.map_mul (cs335.simple i) (cs335.simple i)
    rw [cs335.simple_mul_simple_self, map_one, titsRep_simple] at this
    exact this.symm
  have hSj : titsRefl j = S * R := by
    simp only [R, S, ← mul_assoc, hS2, one_mul]
  have hSR : ∀ d : ℤ, R ^ d * S = S * R ^ (-d) := by
    have hconj : S * R * S = R⁻¹ := by
      have h1 : S * R * S = titsRefl j * titsRefl i := by
        simp only [R, S, ← mul_assoc, hS2, one_mul]
      have h2 : (titsRefl j * titsRefl i) * R = 1 := by
        simp only [R, mul_assoc]
        have hjj : titsRefl j * titsRefl j = 1 := by
          have := titsRep.map_mul (cs335.simple j) (cs335.simple j)
          rw [cs335.simple_mul_simple_self, map_one, titsRep_simple] at this
          exact this.symm
        rw [← mul_assoc (titsRefl i) (titsRefl i), show titsRefl i * titsRefl i = 1 from hS2,
          one_mul, hjj]
      rw [h1]
      exact eq_inv_of_mul_eq_one_left h2
    intro d
    have hSinv : S⁻¹ = S := inv_eq_of_mul_eq_one_left hS2
    calc R ^ d * S = S * (S * R ^ d * S) := by simp only [← mul_assoc, hS2, one_mul]
      _ = S * (S * R ^ d * S⁻¹) := by rw [hSinv]
      _ = S * ((S * R * S⁻¹) ^ d) := by rw [conj_zpow]
      _ = S * ((S * R * S) ^ d) := by rw [hSinv]
      _ = S * (R⁻¹) ^ d := by rw [hconj]
      _ = S * R ^ (-d) := by rw [inv_zpow, zpow_neg]
  induction ω using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => ⟨0, by norm_num, by simp⟩, fun h => absurd Even.zero h⟩
  | append_singleton l a ih =>
    have hl : ∀ x ∈ l, x = i ∨ x = j := fun x hx => hω x (List.mem_append_left _ hx)
    have ha : a = i ∨ a = j := hω a (List.mem_append_right _ (List.mem_singleton_self a))
    obtain ⟨ih_ev, ih_odd⟩ := ih hl
    have hmul : titsRep (cs335.wordProd (l ++ [a])) = titsRep (cs335.wordProd l) * titsRefl a := by
      rw [cs335.wordProd_append, cs335.wordProd_singleton, map_mul, titsRep_simple]
    have hlen : (l ++ [a]).length = l.length + 1 := by simp
    rw [hlen, hmul]
    constructor
    · intro hev_succ
      have hodd_l : ¬ Even l.length := by
        intro hev_l
        exact Nat.not_even_iff_odd.mpr (hev_l.add_one) hev_succ
      obtain ⟨d, hd, hrep⟩ := ih_odd hodd_l
      have hd' := abs_le.mp hd
      rw [hrep]
      rcases ha with hai | haj
      · rw [hai]
        refine ⟨-d, ?_, ?_⟩
        · have : 2 * |(-d)| = |2 * (-d)| := by rw [abs_mul]; norm_num
          rw [this, abs_le]; push_cast; omega
        · calc S * R ^ d * titsRefl i = S * (R ^ d * S) := mul_assoc _ _ _
            _ = S * (S * R ^ (-d)) := by rw [hSR]
            _ = R ^ (-d) := by rw [← mul_assoc, hS2, one_mul]
      · rw [haj]
        refine ⟨1 - d, ?_, ?_⟩
        · have : 2 * |1 - d| = |2 - 2 * d| := by
            rw [show 2 - 2 * d = 2 * (1 - d) by ring, abs_mul]; norm_num
          rw [this, abs_le]; push_cast; omega
        · calc S * R ^ d * titsRefl j = S * (R ^ d * S) * R := by rw [hSj]; simp only [mul_assoc]
            _ = S * (S * R ^ (-d)) * R := by rw [hSR]
            _ = R ^ (-d) * R := by rw [← mul_assoc S S, hS2, one_mul]
            _ = R ^ (1 - d) := by rw [← zpow_add_one, show -d + 1 = 1 - d by ring]
    · intro hodd_succ
      have hev_l : Even l.length := by
        by_contra hnot
        have hodd := Nat.not_even_iff_odd.mp hnot
        exact hodd_succ (hodd.add_one)
      obtain ⟨d, hd, hrep⟩ := ih_ev hev_l
      have hd1 : -(l.length : ℤ) ≤ 2 * d ∧ 2 * d ≤ (l.length : ℤ) := by
        have h := abs_le.mp (show |2 * d| ≤ (l.length : ℤ) by rw [abs_mul]; simpa using hd)
        exact h
      rw [hrep]
      rcases ha with hai | haj
      · rw [hai]
        refine ⟨-d, ?_, ?_⟩
        · rw [abs_le]; push_cast; omega
        · exact hSR d
      · rw [haj]
        refine ⟨1 - d, ?_, ?_⟩
        · rw [abs_le]; push_cast; omega
        · calc R ^ d * titsRefl j = (R ^ d * S) * R := by rw [hSj, mul_assoc]
            _ = S * R ^ (-d) * R := by rw [hSR]
            _ = S * (R ^ (-d) * R) := mul_assoc _ _ _
            _ = S * R ^ (1 - d) := by rw [← zpow_add_one, show -d + 1 = 1 - d by ring]

private lemma alternatingWord_ne_shorter {i j : Fin 3} (hij : i ≠ j) {k : ℕ}
    (hk : k ≤ M335 i j) {β : List (Fin 3)} (hβ : ∀ a ∈ β, a = i ∨ a = j)
    (hlen : β.length + 2 = k) :
    cs335.wordProd (CoxeterSystem.alternatingWord i j k) ≠ cs335.wordProd β := by
  intro heq
  have hrep := congrArg titsRep heq
  set R := titsRefl i * titsRefl j
  set S := titsRefl i
  have hS2 : S * S = 1 := by
    have := titsRep.map_mul (cs335.simple i) (cs335.simple i)
    rw [cs335.simple_mul_simple_self, map_one, titsRep_simple] at this
    exact this.symm
  have hSj : titsRefl j = S * R := by simp only [R, S, ← mul_assoc, hS2, one_mul]
  have halt : titsRep (cs335.wordProd (CoxeterSystem.alternatingWord i j k)) =
      (if Even k then 1 else titsRefl j) * R ^ (k / 2) := by
    rw [cs335.prod_alternatingWord_eq_mul_pow, map_mul, map_pow, map_mul, titsRep_simple, titsRep_simple]
    congr 1
    by_cases hk' : Even k
    · simp [hk']
    · simp only [hk', ↓reduceIte]; exact titsRep_simple j
  rw [halt] at hrep
  obtain ⟨hev_β, hodd_β⟩ := titsRep_word_in_pair β hβ
  by_cases hk_ev : Even k
  · have hβ_ev : Even β.length := by
      rcases hk_ev with ⟨a, ha⟩
      exact ⟨a - 1, by omega⟩
    obtain ⟨d, hd, hrepβ⟩ := hev_β hβ_ev
    have hd1 : -(β.length : ℤ) ≤ 2 * d ∧ 2 * d ≤ (β.length : ℤ) :=
      abs_le.mp (by rw [abs_mul]; simpa using hd)
    rw [if_pos hk_ev, one_mul, hrepβ] at hrep
    have hdiff : R ^ (((k / 2 : ℕ) : ℤ) - d) = 1 := by
      rw [zpow_sub, zpow_natCast, hrep, mul_inv_cancel]
    have hpos : 0 < ((k / 2 : ℕ) : ℤ) - d := by omega
    have hlt : ((k / 2 : ℕ) : ℤ) - d < (M335 i j : ℤ) := by omega
    have hpow : R ^ (((k / 2 : ℕ) : ℤ) - d).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]; exact hdiff
    exact titsRefl_pair_pow_ne_one hij (by omega) (by omega) hpow
  · have hβ_odd : ¬ Even β.length := by
      intro hβe
      rcases hβe with ⟨a, ha⟩
      exact hk_ev ⟨a + 1, by omega⟩
    obtain ⟨d, hd, hrepβ⟩ := hodd_β hβ_odd
    have hd1 := abs_le.mp hd
    rw [if_neg hk_ev, hSj, hrepβ, mul_assoc, ← pow_succ'] at hrep
    have hcancel : R ^ (k / 2 + 1) = R ^ d := mul_left_cancel hrep
    have hdiff : R ^ (((k / 2 + 1 : ℕ) : ℤ) - d) = 1 := by
      rw [zpow_sub, zpow_natCast, hcancel, mul_inv_cancel]
    have hpos : 0 < ((k / 2 + 1 : ℕ) : ℤ) - d := by omega
    have hlt : ((k / 2 + 1 : ℕ) : ℤ) - d < (M335 i j : ℤ) := by omega
    have hpow : R ^ (((k / 2 + 1 : ℕ) : ℤ) - d).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]; exact hdiff
    exact titsRefl_pair_pow_ne_one hij (by omega) (by omega) hpow

private lemma mem_alternatingWord_pair {i j : Fin 3} (k : ℕ) :
    ∀ a ∈ CoxeterSystem.alternatingWord i j k, a = i ∨ a = j := by
  induction k generalizing i j with
  | zero => intro a ha; simp [CoxeterSystem.alternatingWord] at ha
  | succ k ih =>
    intro a ha
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at ha
    rcases ha with h | rfl
    · exact (ih a h).symm
    · exact Or.inr rfl

private lemma mem_parabolic_alternating {i j : Fin 3} (hij : i ≠ j) {v : W335}
    (hv : v ∈ Subgroup.closure ({cs335.simple i, cs335.simple j} : Set W335)) :
    (∃ k < M335 i j, v = cs335.wordProd (CoxeterSystem.alternatingWord i j k)) ∨
    (∃ k, 1 ≤ k ∧ k ≤ M335 i j ∧ v = cs335.wordProd (CoxeterSystem.alternatingWord j i k)) := by
  have hMpos : 1 ≤ M335 i j := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals decide
  have hMji : M335 j i = M335 i j := M335.symmetric j i
  have hword : ∃ ω : List (Fin 3), (∀ a ∈ ω, a = i ∨ a = j) ∧ v = cs335.wordProd ω := by
    refine Subgroup.closure_induction (p := fun v _ => ∃ ω : List (Fin 3), (∀ a ∈ ω, a = i ∨ a = j) ∧ v = cs335.wordProd ω) ?_ ?_ ?_ ?_ hv
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨[i], by simp, by simp⟩
      · exact ⟨[j], by simp, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro _ _ _ _ ⟨ω₁, h₁, rfl⟩ ⟨ω₂, h₂, rfl⟩
      exact ⟨ω₁ ++ ω₂, fun a ha => (List.mem_append.mp ha).elim (h₁ a) (h₂ a), (cs335.wordProd_append ω₁ ω₂).symm⟩
    · rintro _ _ ⟨ω, hω, rfl⟩
      exact ⟨ω.reverse, fun a ha => hω a (List.mem_reverse.mp ha), (cs335.wordProd_reverse ω).symm⟩
  obtain ⟨ω, hω, rfl⟩ := hword
  clear hv
  -- Right multiplication step on alternating words of length ≤ M335 i j
  have hstep_r : ∀ (a b : Fin 3), M335 a b = M335 i j → ∀ k ≤ M335 i j,
      (∃ m ≤ M335 i j, cs335.wordProd (CoxeterSystem.alternatingWord a b k) * cs335.simple b =
        cs335.wordProd (CoxeterSystem.alternatingWord a b m) ∨
        cs335.wordProd (CoxeterSystem.alternatingWord a b k) * cs335.simple b =
        cs335.wordProd (CoxeterSystem.alternatingWord b a m)) ∧
      (∃ m ≤ M335 i j, cs335.wordProd (CoxeterSystem.alternatingWord a b k) * cs335.simple a =
        cs335.wordProd (CoxeterSystem.alternatingWord a b m) ∨
        cs335.wordProd (CoxeterSystem.alternatingWord a b k) * cs335.simple a =
        cs335.wordProd (CoxeterSystem.alternatingWord b a m)) := by
    intro a b hMab k hk
    constructor
    · cases k with
      | zero =>
        refine ⟨1, hMpos, Or.inl ?_⟩
        simp [CoxeterSystem.alternatingWord]
      | succ k =>
        refine ⟨k, by omega, Or.inr ?_⟩
        rw [CoxeterSystem.alternatingWord_succ, cs335.wordProd_concat, mul_assoc,
          cs335.simple_mul_simple_self, mul_one]
    · by_cases hlt : k < M335 i j
      · refine ⟨k + 1, by omega, Or.inr ?_⟩
        rw [CoxeterSystem.alternatingWord_succ, cs335.wordProd_concat]
      · have hkeq : k = M335 i j := by omega
        subst hkeq
        have hbraid : cs335.wordProd (CoxeterSystem.alternatingWord a b (M335 i j)) =
            cs335.wordProd (CoxeterSystem.alternatingWord b a (M335 i j)) := by
          have hsym : M335 b a = M335 a b := M335.symmetric b a
          rw [← hMab]
          simpa [CoxeterSystem.braidWord, hsym] using cs335.wordProd_braidWord_eq a b
        rw [hbraid]
        obtain ⟨k', hk'⟩ : ∃ k', M335 i j = k' + 1 := ⟨M335 i j - 1, by omega⟩
        refine ⟨k', by omega, Or.inl ?_⟩
        rw [hk', CoxeterSystem.alternatingWord_succ, cs335.wordProd_concat, mul_assoc,
          cs335.simple_mul_simple_self, mul_one]
  have hgen : ∃ k ≤ M335 i j,
      cs335.wordProd ω = cs335.wordProd (CoxeterSystem.alternatingWord i j k) ∨
      cs335.wordProd ω = cs335.wordProd (CoxeterSystem.alternatingWord j i k) := by
    induction ω using List.reverseRecOn with
    | nil => exact ⟨0, by omega, Or.inl (by simp [CoxeterSystem.alternatingWord])⟩
    | append_singleton l a ih =>
      obtain ⟨k, hk, hcur⟩ := ih (fun x hx => hω x (List.mem_append_left _ hx))
      have ha : a = i ∨ a = j := hω a (List.mem_append_right _ (List.mem_singleton_self a))
      rw [cs335.wordProd_append, cs335.wordProd_singleton]
      rcases hcur with hcur | hcur
      · rw [hcur]
        rcases ha with hai | haj
        · rw [hai]; exact (hstep_r i j rfl k hk).2
        · rw [haj]; exact (hstep_r i j rfl k hk).1
      · rw [hcur]
        rcases ha with hai | haj
        · rw [hai]; obtain ⟨m, hm, hres⟩ := (hstep_r j i hMji k hk).1
          exact ⟨m, hm, hres.symm⟩
        · rw [haj]; obtain ⟨m, hm, hres⟩ := (hstep_r j i hMji k hk).2
          exact ⟨m, hm, hres.symm⟩
  obtain ⟨k, hk, hres⟩ := hgen
  rcases hres with hres | hres
  · by_cases hlt : k < M335 i j
    · exact Or.inl ⟨k, hlt, hres⟩
    · have hkeq : k = M335 i j := by omega
      subst hkeq
      refine Or.inr ⟨M335 i j, hMpos, le_refl _, hres.trans ?_⟩
      simpa [CoxeterSystem.braidWord, hMji] using cs335.wordProd_braidWord_eq i j
  · cases k with
    | zero =>
      exact Or.inl ⟨0, by omega, by simpa [CoxeterSystem.alternatingWord] using hres⟩
    | succ k =>
      exact Or.inr ⟨k + 1, by omega, hk, hres⟩

private lemma isReduced_append_alternating {i j : Fin 3} (hij : i ≠ j) {u : W335}
    (hmin : ∀ v ∈ Subgroup.closure ({cs335.simple i, cs335.simple j} : Set W335),
      cs335.length u ≤ cs335.length (u * v))
    {ωu : List (Fin 3)} (hωu : cs335.IsReduced ωu) (hu : u = cs335.wordProd ωu) :
    ∀ (a b : Fin 3), (a = i ∧ b = j) ∨ (a = j ∧ b = i) → ∀ k ≤ M335 a b,
      cs335.IsReduced (ωu ++ CoxeterSystem.alternatingWord a b k) := by
  have hmem_pair : ∀ (a b : Fin 3), (a = i ∧ b = j) ∨ (a = j ∧ b = i) → ∀ (l : List (Fin 3)),
      (∀ x ∈ l, x = a ∨ x = b) →
      cs335.wordProd l ∈ Subgroup.closure ({cs335.simple i, cs335.simple j} : Set W335) := by
    intro a b hab l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [cs335.wordProd_cons]
      refine Subgroup.mul_mem _ ?_ (ih fun y hy => hl y (List.mem_cons_of_mem x hy))
      have hx := hl x (List.mem_cons_self)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
  intro a b hab k
  induction k generalizing a b with
  | zero =>
    intro _
    simpa [CoxeterSystem.alternatingWord] using hωu
  | succ k ih =>
    intro hk
    have hab' : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := hab.symm.imp (fun h => h.symm) (fun h => h.symm)
    have hMba : M335 b a = M335 a b := M335.symmetric b a
    have hprev : cs335.IsReduced (ωu ++ CoxeterSystem.alternatingWord b a k) :=
      ih b a hab' (by omega)
    set ω' := ωu ++ CoxeterSystem.alternatingWord b a k
    have hconcat : ωu ++ CoxeterSystem.alternatingWord a b (k + 1) = ω' ++ [b] := by
      rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.append_assoc]
    rw [hconcat]
    by_contra hnot
    have hle := cs335.length_wordProd_le (ω' ++ [b])
    have hne : cs335.length (cs335.wordProd (ω' ++ [b])) ≠ (ω' ++ [b]).length := hnot
    have hlt : cs335.length (cs335.wordProd (ω' ++ [b])) < (ω' ++ [b]).length := lt_of_le_of_ne hle hne
    rw [cs335.wordProd_append, cs335.wordProd_singleton, List.length_append, List.length_singleton,
      ← hprev.eq] at hlt
    have hdesc : cs335.IsRightDescent (cs335.wordProd ω') b := by
      rcases cs335.length_mul_simple (cs335.wordProd ω') b with h1 | h2
      · omega
      · show cs335.length (cs335.wordProd ω' * cs335.simple b) < cs335.length (cs335.wordProd ω')
        omega
    obtain ⟨p, hp, hexch⟩ := right_exchange cs335 hprev hdesc
    by_cases hpu : p < ωu.length
    · -- Deletion inside ωu contradicts minimality of u in u • P_ij!
      have herase : ω'.eraseIdx p = ωu.eraseIdx p ++ CoxeterSystem.alternatingWord b a k :=
        List.eraseIdx_append_of_lt_length hpu _
      rw [herase, cs335.wordProd_append, cs335.wordProd_append, ← hu] at hexch
      have hv_mem : cs335.wordProd (CoxeterSystem.alternatingWord b a k) * cs335.simple b *
          (cs335.wordProd (CoxeterSystem.alternatingWord b a k))⁻¹ ∈
          Subgroup.closure ({cs335.simple i, cs335.simple j} : Set W335) := by
        refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) (Subgroup.inv_mem _ ?_)
        · exact hmem_pair b a hab' _ (mem_alternatingWord_pair k)
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Subgroup.subset_closure (by simp)
        · exact hmem_pair b a hab' _ (mem_alternatingWord_pair k)
      have hu_eq : u * (cs335.wordProd (CoxeterSystem.alternatingWord b a k) * cs335.simple b *
          (cs335.wordProd (CoxeterSystem.alternatingWord b a k))⁻¹) =
          cs335.wordProd (ωu.eraseIdx p) := by
        calc u * (cs335.wordProd (CoxeterSystem.alternatingWord b a k) * cs335.simple b *
              (cs335.wordProd (CoxeterSystem.alternatingWord b a k))⁻¹)
            = (u * cs335.wordProd (CoxeterSystem.alternatingWord b a k) * cs335.simple b) *
              (cs335.wordProd (CoxeterSystem.alternatingWord b a k))⁻¹ := by group
          _ = (cs335.wordProd (ωu.eraseIdx p) * cs335.wordProd (CoxeterSystem.alternatingWord b a k)) *
              (cs335.wordProd (CoxeterSystem.alternatingWord b a k))⁻¹ := by rw [hexch]
          _ = cs335.wordProd (ωu.eraseIdx p) := by group
      have hle_min := hmin _ hv_mem
      rw [hu_eq] at hle_min
      have hlen_er : cs335.length (cs335.wordProd (ωu.eraseIdx p)) ≤ (ωu.eraseIdx p).length :=
        cs335.length_wordProd_le _
      have hlen_lt : (ωu.eraseIdx p).length < ωu.length := by
        rw [List.length_eraseIdx_of_lt hpu]; omega
      have hlu : cs335.length u = ωu.length := by rw [hu]; exact hωu.eq
      omega
    · -- Deletion inside alternatingWord b a k contradicts alternatingWord_ne_shorter!
      have hge : ωu.length ≤ p := Nat.le_of_not_lt hpu
      have herase : ω'.eraseIdx p = ωu ++ (CoxeterSystem.alternatingWord b a k).eraseIdx (p - ωu.length) :=
        List.eraseIdx_append_of_length_le hge _
      rw [herase, cs335.wordProd_append, cs335.wordProd_append, mul_assoc] at hexch
      have hcancel := mul_left_cancel hexch
      rw [← cs335.wordProd_concat, ← CoxeterSystem.alternatingWord_succ] at hcancel
      have hne_ab : a ≠ b := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij
        · exact hij.symm
      have hp_alt : p - ωu.length < (CoxeterSystem.alternatingWord b a k).length := by
        rw [List.length_append] at hp; omega
      have hβ_mem : ∀ x ∈ (CoxeterSystem.alternatingWord b a k).eraseIdx (p - ωu.length), x = a ∨ x = b := by
        intro x hx
        exact (mem_alternatingWord_pair k x (List.mem_of_mem_eraseIdx hx)).symm
      have hβ_len : ((CoxeterSystem.alternatingWord b a k).eraseIdx (p - ωu.length)).length + 2 = k + 1 := by
        rw [List.length_eraseIdx_of_lt hp_alt, CoxeterSystem.length_alternatingWord]
        have : 1 ≤ k := by rw [CoxeterSystem.length_alternatingWord] at hp_alt; omega
        omega
      exact alternatingWord_ne_shorter hne_ab hk hβ_mem hβ_len hcancel

/-- Positive cone in `ℝ^3`: all coordinates `≥ 0` and at least one coordinate `> 0`. -/
def IsPosCone (v : Fin 3 → ℝ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ ∃ k, 0 < v k

private lemma isPosCone_linComb {v₁ v₂ : Fin 3 → ℝ} (h₁ : IsPosCone v₁) (h₂ : IsPosCone v₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hpos : 0 < c₁ ∨ 0 < c₂) :
    IsPosCone (c₁ • v₁ + c₂ • v₂) := by
  constructor
  · intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc₁ (h₁.1 k)) (mul_nonneg hc₂ (h₂.1 k))
  · rcases hpos with hc₁' | hc₂'
    · obtain ⟨k, hk⟩ := h₁.2
      refine ⟨k, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_pos hc₁' hk, mul_nonneg hc₂ (h₂.1 k)]
    · obtain ⟨k, hk⟩ := h₂.2
      refine ⟨k, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg hc₁ (h₁.1 k), mul_pos hc₂' hk]

private lemma titsRep_alternating_pos {i j : Fin 3} (hij : i ≠ j) {k : ℕ} (hk : k < M335 i j) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (0 < c₁ ∨ 0 < c₂) ∧
      titsRep (cs335.wordProd (CoxeterSystem.alternatingWord i j k)) (Pi.single i 1) =
        c₁ • Pi.single i (1 : ℝ) + c₂ • Pi.single j (1 : ℝ) := by
  set ei : Fin 3 → ℝ := Pi.single i (1 : ℝ)
  set ej : Fin 3 → ℝ := Pi.single j (1 : ℝ)
  have hsi_i : titsRefl i ei = -ei := titsRefl_single_self i
  have hsj_j : titsRefl j ej = -ej := titsRefl_single_self j
  have hphi_pos : 0 < phi := phi_pos
  have hphi_sq : phi ^ 2 = phi + 1 := phi_sq
  have h0 : titsRep (cs335.wordProd (CoxeterSystem.alternatingWord i j 0)) ei = ei := by
    simp only [CoxeterSystem.alternatingWord, cs335.wordProd_nil, map_one]; rfl
  have h1 : titsRep (cs335.wordProd (CoxeterSystem.alternatingWord i j 1)) ei = titsRefl j ei := by
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      cs335.wordProd_singleton, titsRep_simple]
  have h2 : titsRep (cs335.wordProd (CoxeterSystem.alternatingWord i j 2)) ei =
      titsRefl i (titsRefl j ei) := by
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      cs335.wordProd_append, cs335.wordProd_singleton, map_mul, titsRep_simple, LinearEquiv.mul_apply]
  have h3 : titsRep (cs335.wordProd (CoxeterSystem.alternatingWord i j 3)) ei =
      titsRefl j (titsRefl i (titsRefl j ei)) := by
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      cs335.wordProd_append, cs335.wordProd_singleton, map_mul, titsRep_simple, LinearEquiv.mul_apply]
  have h4 : titsRep (cs335.wordProd (CoxeterSystem.alternatingWord i j 4)) ei =
      titsRefl i (titsRefl j (titsRefl i (titsRefl j ei))) := by
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      cs335.wordProd_append, cs335.wordProd_singleton, map_mul, titsRep_simple, LinearEquiv.mul_apply]
  rcases M335_B335_cases hij with ⟨hM, hBij, hBji⟩ | ⟨hM, hBij, hBji⟩
  · have hsi_j : titsRefl i ej = ej + ei := by
      rw [titsRefl_single, hBij]; ext m; simp; ring
    have hsj_i : titsRefl j ei = ei + ej := by
      rw [titsRefl_single, hBji]; ext m; simp; ring
    rw [hM] at hk
    interval_cases k
    · exact ⟨1, 0, by norm_num, by norm_num, Or.inl (by norm_num), by rw [h0]; simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, Or.inl (by norm_num), by rw [h1, hsj_i]; simp⟩
    · refine ⟨0, 1, by norm_num, by norm_num, Or.inr (by norm_num), ?_⟩
      rw [h2, hsj_i, map_add, hsi_i, hsi_j]; ext m; simp
  · have hsi_j : titsRefl i ej = ej + phi • ei := by
      rw [titsRefl_single, hBij]; ext m; simp; ring
    have hsj_i : titsRefl j ei = ei + phi • ej := by
      rw [titsRefl_single, hBji]; ext m; simp; ring
    have hv2 : titsRefl i (titsRefl j ei) = phi • ei + phi • ej := by
      rw [hsj_i, map_add, map_smul, hsi_i, hsi_j]
      ext m; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ei m * hphi_sq
    have hv3 : titsRefl j (titsRefl i (titsRefl j ei)) = phi • ei + ej := by
      rw [hv2, map_add, map_smul, map_smul, hsj_i, hsj_j]
      ext m; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ej m * hphi_sq
    have hv4 : titsRefl i (titsRefl j (titsRefl i (titsRefl j ei))) = ej := by
      rw [hv3, map_add, map_smul, hsi_i, hsi_j]; ext m; simp
    rw [hM] at hk
    interval_cases k
    · exact ⟨1, 0, by norm_num, by norm_num, Or.inl (by norm_num), by rw [h0]; simp⟩
    · exact ⟨1, phi, by norm_num, hphi_pos.le, Or.inl (by norm_num), by rw [h1, hsj_i]; simp⟩
    · exact ⟨phi, phi, hphi_pos.le, hphi_pos.le, Or.inl hphi_pos, by rw [h2, hv2]⟩
    · exact ⟨phi, 1, hphi_pos.le, by norm_num, Or.inr (by norm_num), by rw [h3, hv3]; simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h4, hv4]; simp⟩

/-- Humphreys's theorem for `W(3, 3, 5)`: `ℓ(w s_i) > ℓ(w) → σ(w)(e_i) > 0`. -/
theorem titsRep_pos_of_not_rightDescent :
    ∀ n : ℕ, ∀ (w : W335), cs335.length w = n → ∀ i : Fin 3,
      ¬ cs335.IsRightDescent w i → IsPosCone (titsRep w (Pi.single i 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hnd
    by_cases hn0 : n = 0
    · subst hn0
      have hw1 : w = 1 := cs335.length_eq_zero_iff.mp hlen
      subst hw1
      refine ⟨fun k => ?_, i, by simp⟩
      by_cases hki : k = i <;> simp [hki]
    · have hw1 : w ≠ 1 := fun h => hn0 (by rw [← hlen, h, cs335.length_one])
      obtain ⟨j, hj⟩ := cs335.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hnd (h ▸ hj)
      set Pij := Subgroup.closure ({cs335.simple i, cs335.simple j} : Set W335)
      have hex : ∃ m : ℕ, ∃ u : W335, u⁻¹ * w ∈ Pij ∧ cs335.length u = m :=
        ⟨cs335.length w, w, by simp [Pij], rfl⟩
      classical
      let m := Nat.find hex
      obtain ⟨u, hu_mem, hu_len⟩ := Nat.find_spec hex
      have hm_le : ∀ u' : W335, u'⁻¹ * w ∈ Pij → m ≤ cs335.length u' :=
        fun u' hu' => Nat.find_min' hex ⟨u', hu', rfl⟩
      have hm_lt : m < n := by
        have hwj : (w * cs335.simple j)⁻¹ * w ∈ Pij := by
          have : (w * cs335.simple j)⁻¹ * w = cs335.simple j := by
            rw [mul_inv_rev, cs335.inv_simple, mul_assoc, inv_mul_cancel, mul_one]
          rw [this]
          exact Subgroup.subset_closure (by simp)
        have h1 := hm_le (w * cs335.simple j) hwj
        have h2 : cs335.length (w * cs335.simple j) < n := hlen ▸ hj
        omega
      have hu_min : ∀ v ∈ Pij, cs335.length u ≤ cs335.length (u * v) := by
        intro v hv
        rw [hu_len]
        refine hm_le (u * v) ?_
        have : (u * v)⁻¹ * w = v⁻¹ * (u⁻¹ * w) := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hv) hu_mem
      have hu_ndi : ¬ cs335.IsRightDescent u i := by
        intro hdi
        have h1 := hu_min (cs335.simple i) (Subgroup.subset_closure (by simp))
        exact not_lt_of_ge h1 hdi
      have hu_ndj : ¬ cs335.IsRightDescent u j := by
        intro hdj
        have h1 := hu_min (cs335.simple j) (Subgroup.subset_closure (by simp))
        exact not_lt_of_ge h1 hdj
      have hpos_i : IsPosCone (titsRep u (Pi.single i 1)) := ih m hm_lt u hu_len i hu_ndi
      have hpos_j : IsPosCone (titsRep u (Pi.single j 1)) := ih m hm_lt u hu_len j hu_ndj
      set v := u⁻¹ * w
      have hw_uv : w = u * v := by simp [v]
      rcases mem_parabolic_alternating hij hu_mem with ⟨k, hk, hv_eq⟩ | ⟨k, hk1, hkM, hv_eq⟩
      · obtain ⟨c₁, c₂, hc₁, hc₂, hpos, hcomb⟩ := titsRep_alternating_pos hij hk
        rw [hw_uv, map_mul, LinearEquiv.mul_apply, hv_eq, hcomb, map_add, map_smul, map_smul]
        exact isPosCone_linComb hpos_i hpos_j hc₁ hc₂ hpos
      · -- Contradiction: w ends in s_i in a reduced expression, so i is a right descent of w!
        exfalso
        obtain ⟨ωu, hωu_red, hu_eq⟩ := cs335.exists_isReduced u
        have hMji : M335 j i = M335 i j := M335.symmetric j i
        have hred := isReduced_append_alternating hij hu_min hωu_red hu_eq j i (Or.inr ⟨rfl, rfl⟩) k (by omega)
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hconcat : ωu ++ CoxeterSystem.alternatingWord j i (k' + 1) =
            (ωu ++ CoxeterSystem.alternatingWord i j k') ++ [i] := by
          rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.append_assoc]
        have hw_prod : w = cs335.wordProd (ωu ++ CoxeterSystem.alternatingWord j i (k' + 1)) := by
          rw [hw_uv, hu_eq, hv_eq, cs335.wordProd_append]
        have hwi_prod : w * cs335.simple i = cs335.wordProd (ωu ++ CoxeterSystem.alternatingWord i j k') := by
          rw [hw_prod, hconcat, cs335.wordProd_append, cs335.wordProd_singleton, mul_assoc,
            cs335.simple_mul_simple_self, mul_one]
        have hlw : cs335.length w = (ωu ++ CoxeterSystem.alternatingWord i j k').length + 1 := by
          rw [hw_prod, hred.eq, hconcat, List.length_append, List.length_singleton]
        have hlwi : cs335.length (w * cs335.simple i) ≤ (ωu ++ CoxeterSystem.alternatingWord i j k').length := by
          rw [hwi_prod]; exact cs335.length_wordProd_le _
        have hdesc : cs335.IsRightDescent w i := by
          show cs335.length (w * cs335.simple i) < cs335.length w
          omega
        exact hnd hdesc

theorem titsRep_injective : Function.Injective titsRep := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs335.exists_rightDescent_of_ne_one hne
  have hnd : ¬ cs335.IsRightDescent (w * cs335.simple i) i := by
    rw [← cs335.isRightDescent_iff_not_isRightDescent_mul]
    exact hi
  have hpos := titsRep_pos_of_not_rightDescent (cs335.length (w * cs335.simple i))
    (w * cs335.simple i) rfl i hnd
  have heval : titsRep (w * cs335.simple i) (Pi.single i (1 : ℝ)) i = -1 := by
    rw [map_mul, hw, one_mul, titsRep_simple, titsRefl_apply]
    have hBi : B335 i i = 1 := by fin_cases i <;> rfl
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    have hsum : (∑ k : Fin 3, B335 i k * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hBi]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]; norm_num
  have hnonneg := hpos.1 i
  linarith

/-! ## Section 8: Faithful Embedding of `TriangleGroup tS` into `SL(2, ℝ)` -/

noncomputable def sl2Prod (i j : Fin 3) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Emat i * Emat j, by rw [Matrix.det_mul, Emat_det, Emat_det]; norm_num⟩

noncomputable def rhoSL2 : TriangleGroup tS →* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  liftTriangle tS (sl2Prod 0 1) (sl2Prod 1 2) (sl2Prod 2 0)
    (by apply Subtype.ext; exact Emat_mul_pow_three_01)
    (by apply Subtype.ext; exact Emat_mul_pow_three_12)
    (by apply Subtype.ext; exact Emat_mul_pow_five_20)
    (by
      apply Subtype.ext
      change (Emat 0 * Emat 1) * (Emat 1 * Emat 2) * (Emat 2 * Emat 0) = 1
      calc (Emat 0 * Emat 1) * (Emat 1 * Emat 2) * (Emat 2 * Emat 0)
          = Emat 0 * (Emat 1 * Emat 1) * (Emat 2 * Emat 2) * Emat 0 := by simp only [mul_assoc]
        _ = Emat 0 * 1 * 1 * Emat 0 := by rw [Emat_sq 1, Emat_sq 2]
        _ = 1 := by simp only [mul_one, Emat_sq 0])

private lemma linComb_titsRep_betaSW (g : TriangleGroup tS) :
    ∀ c : Fin 3 → ℝ,
      linComb (titsRep (betaSW g) c) =
        (rhoSL2 g).1 * linComb c * ((rhoSL2 g)⁻¹).1 := by
  have hpair : ∀ (i j : Fin 3) (c : Fin 3 → ℝ),
      linComb (titsRep (cs335.simple i * cs335.simple j) c) =
        (sl2Prod i j).1 * linComb c * ((sl2Prod i j)⁻¹).1 := by
    intro i j c
    have hinv : ((sl2Prod i j)⁻¹).1 = Emat j * Emat i := by
      have hmul : sl2Prod i j * sl2Prod j i = 1 := by
        apply Subtype.ext
        change (Emat i * Emat j) * (Emat j * Emat i) = 1
        calc (Emat i * Emat j) * (Emat j * Emat i)
            = Emat i * (Emat j * Emat j) * Emat i := by simp only [mul_assoc]
          _ = 1 := by rw [Emat_sq j, mul_one, Emat_sq i]
      have h1 : (sl2Prod i j)⁻¹ = sl2Prod j i := inv_eq_of_mul_eq_one_right hmul
      rw [h1]; rfl
    rw [map_mul, LinearEquiv.mul_apply, titsRep_simple, titsRep_simple, hinv]
    change linComb (titsRefl i (titsRefl j c)) = (Emat i * Emat j) * linComb c * (Emat j * Emat i)
    rw [linComb_titsRefl, linComb_titsRefl]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  have hgen_ok : ∀ (i : Fin 3) (c : Fin 3 → ℝ),
      linComb (titsRep (betaSW (gen tS i)) c) =
        (rhoSL2 (gen tS i)).1 * linComb c * ((rhoSL2 (gen tS i))⁻¹).1 := by
    intro i c
    match i with
    | 0 =>
      have hb : betaSW (gen tS 0) = cs335.simple 0 * cs335.simple 1 := liftTriangle_gen0 ..
      have hr : rhoSL2 (gen tS 0) = sl2Prod 0 1 := liftTriangle_gen0 ..
      rw [hb, hr]; exact hpair 0 1 c
    | 1 =>
      have hb : betaSW (gen tS 1) = cs335.simple 1 * cs335.simple 2 := liftTriangle_gen1 ..
      have hr : rhoSL2 (gen tS 1) = sl2Prod 1 2 := liftTriangle_gen1 ..
      rw [hb, hr]; exact hpair 1 2 c
    | 2 =>
      have hb : betaSW (gen tS 2) = cs335.simple 2 * cs335.simple 0 := liftTriangle_gen2 ..
      have hr : rhoSL2 (gen tS 2) = sl2Prod 2 0 := liftTriangle_gen2 ..
      rw [hb, hr]; exact hpair 2 0 c
  let K : Subgroup (TriangleGroup tS) :=
    { carrier := { x | ∀ c : Fin 3 → ℝ,
        linComb (titsRep (betaSW x) c) = (rhoSL2 x).1 * linComb c * ((rhoSL2 x)⁻¹).1 }
      one_mem' := fun c => by simp
      mul_mem' := fun {x y} hx hy c => by
        rw [map_mul, map_mul, map_mul, LinearEquiv.mul_apply, hx, hy, mul_inv_rev]
        simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
      inv_mem' := fun {x} hx c => by
        have h1 := hx (titsRep (betaSW x⁻¹) c)
        rw [← LinearEquiv.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one] at h1
        change linComb c = (rhoSL2 x).1 * linComb (titsRep (betaSW x⁻¹) c) * ((rhoSL2 x)⁻¹).1 at h1
        have hmulL : ((rhoSL2 x)⁻¹).1 * (rhoSL2 x).1 = 1 :=
          congrArg Subtype.val (inv_mul_cancel (rhoSL2 x))
        rw [map_inv rhoSL2, inv_inv]
        calc linComb (titsRep (betaSW x⁻¹) c)
            = 1 * linComb (titsRep (betaSW x⁻¹) c) * 1 := by rw [one_mul, mul_one]
          _ = (((rhoSL2 x)⁻¹).1 * (rhoSL2 x).1) * linComb (titsRep (betaSW x⁻¹) c) *
                (((rhoSL2 x)⁻¹).1 * (rhoSL2 x).1) := by rw [hmulL]
          _ = ((rhoSL2 x)⁻¹).1 *
                ((rhoSL2 x).1 * linComb (titsRep (betaSW x⁻¹) c) * ((rhoSL2 x)⁻¹).1) *
                (rhoSL2 x).1 := by simp only [mul_assoc]
          _ = ((rhoSL2 x)⁻¹).1 * linComb c * (rhoSL2 x).1 := by rw [← h1] }
  let f : TriangleGroup tS →* K :=
    liftTriangle tS ⟨gen tS 0, hgen_ok 0⟩ ⟨gen tS 1, hgen_ok 1⟩ ⟨gen tS 2, hgen_ok 2⟩
      (Subtype.ext (gen_pow_p tS)) (Subtype.ext (gen_pow_q tS)) (Subtype.ext (gen_pow_r tS))
      (Subtype.ext (gen_mul_prod tS))
  have hcomp : K.subtype.comp f = MonoidHom.id (TriangleGroup tS) := by
    apply extTriangle
    · change (f (gen tS 0)).1 = gen tS 0; simp [f]
    · change (f (gen tS 1)).1 = gen tS 1; simp [f]
    · change (f (gen tS 2)).1 = gen tS 2; simp [f]
  have hgf : (f g).1 = g := DFunLike.congr_fun hcomp g
  rw [← hgf]
  exact (f g).2

lemma rhoSL2_injective : Function.Injective rhoSL2 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hrep : titsRep (betaSW g) = 1 := by
    apply LinearEquiv.ext
    intro c
    apply linComb_injective
    rw [linComb_titsRep_betaSW, hg, inv_one]
    simp
  have hbeta : betaSW g = 1 := titsRep_injective (by rwa [map_one])
  exact betaSW_injective (by rwa [map_one])

noncomputable def gammaSL2 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) := rhoSL2.range

noncomputable def equivS_gammaSL2 : TriangleGroup tS ≃* gammaSL2 :=
  MulEquiv.ofBijective rhoSL2.rangeRestrict
    ⟨fun _ _ h => rhoSL2_injective (congrArg Subtype.val h), rhoSL2.rangeRestrict_surjective⟩

/-! ## Section 9: No Involution-Containing Triangle Group Embeds in `SL(2, ℝ)` -/

lemma sl2_involution_eq_one_or_neg_one (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : A ^ 2 = 1) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨ (A : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  have hsq : (A : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ)) hA
    simpa [sq] using this
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := A.prop
  set M := (A : Matrix (Fin 2) (Fin 2) ℝ)
  have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = 1 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : M 1 0 * M 0 0 + M 1 1 * M 1 0 = 0 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have htr_ne : M 0 0 + M 1 1 ≠ 0 := by
    intro h0
    have h2 : M 0 0 * (M 0 0 + M 1 1) = 2 := by linarith
    rw [h0, mul_zero] at h2
    norm_num at h2
  have hm01 : M 0 1 = 0 := by
    have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right htr_ne
  have hm10 : M 1 0 = 0 := by
    have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right htr_ne
  have hsq00 : M 0 0 * M 0 0 = 1 := by rw [hm01] at h00; linarith
  have hprod : M 0 0 * M 1 1 = 1 := by rw [hm01] at hd; linarith
  rcases sq_eq_one_iff.mp (by simpa [sq] using hsq00) with h1 | hneg1
  · left
    have h11 : M 1 1 = 1 := by rw [h1, one_mul] at hprod; exact hprod
    ext a b; fin_cases a <;> fin_cases b <;> simp [h1, hm01, hm10, h11]
  · right
    have h11 : M 1 1 = -1 := by rw [hneg1] at hprod; linarith
    ext a b; fin_cases a <;> fin_cases b <;> simp [hneg1, hm01, hm10, h11]

lemma tT_not_comm : gen tT 0 * gen tT 1 ≠ gen tT 1 * gen tT 0 := by
  let α : Equiv.Perm (Fin 5) :=
    { toFun := ![1, 0, 3, 2, 4]
      invFun := ![1, 0, 3, 2, 4]
      left_inv := by decide
      right_inv := by decide }
  let β : Equiv.Perm (Fin 5) :=
    { toFun := ![0, 2, 4, 3, 1]
      invFun := ![0, 4, 1, 3, 2]
      left_inv := by decide
      right_inv := by decide }
  let γ : Equiv.Perm (Fin 5) :=
    { toFun := ![4, 0, 3, 1, 2]
      invFun := ![1, 3, 4, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  have hα : α ^ tT.p = 1 := by ext i; fin_cases i <;> decide
  have hβ : β ^ tT.q = 1 := by ext i; fin_cases i <;> decide
  have hγ5 : γ ^ 5 = 1 := by ext i; fin_cases i <;> decide
  have hγ : γ ^ tT.r = 1 := by
    show γ ^ (5 * 2) = 1
    rw [pow_mul, hγ5, one_pow]
  have hprod : α * β * γ = 1 := by ext i; fin_cases i <;> decide
  let φ : TriangleGroup tT →* Equiv.Perm (Fin 5) := liftTriangle tT α β γ hα hβ hγ hprod
  intro hcomm
  have h1 := congrArg φ hcomm
  simp only [map_mul, φ, liftTriangle_gen0, liftTriangle_gen1] at h1
  have hne : (α * β) 0 ≠ (β * α) 0 := by decide
  exact hne (congrArg (fun f : Equiv.Perm (Fin 5) => f 0) h1)

theorem not_overgroupExists_two : ¬ OvergroupExists 2 := by
  intro h2
  obtain ⟨Γ₁, _, _, ⟨eT⟩⟩ :=
    h2 tS tT indexTwoSubgroup indexTwoSubgroup_finiteIndex ⟨equivS_indexTwoSubgroup⟩
      gammaSL2 ⟨equivS_gammaSL2⟩
  set A : Matrix.SpecialLinearGroup (Fin 2) ℝ := (eT (gen tT 0)).1
  set B : Matrix.SpecialLinearGroup (Fin 2) ℝ := (eT (gen tT 1)).1
  have hA2 : A ^ 2 = 1 := by
    have h : eT (gen tT 0) ^ 2 = 1 := by
      rw [← map_pow, show gen tT 0 ^ 2 = 1 from gen_pow_p tT, map_one]
    exact congrArg Subtype.val h
  have hcommAB : A * B = B * A := by
    apply Subtype.ext
    change (A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) =
      (B : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ)
    rcases sl2_involution_eq_one_or_neg_one A hA2 with h1 | hneg1
    · rw [h1, one_mul, mul_one]
    · rw [hneg1, neg_mul, one_mul, mul_neg, mul_one]
  have hcomm_sub : eT (gen tT 0 * gen tT 1) = eT (gen tT 1 * gen tT 0) := by
    rw [map_mul, map_mul]
    exact Subtype.ext hcommAB
  exact tT_not_comm (eT.injective hcomm_sub)

end MO104661Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104661.main) := by
  rintro ⟨_, h2⟩
  exact MO104661Proof.not_overgroupExists_two h2
