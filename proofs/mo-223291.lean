import OMAStatements.S_mo_223291
import Mathlib

open Set OMA.S_mo_223291
namespace OMA_Helpers

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- The idea of using two generators with the same action comes from
-- [Andrei Jaikin's example](https://mathoverflow.net/a/195407).
-- We lift the action in finite quotients and distribute a free basis
-- between the two subgroups so their join is dense.

section
variable {G D T R : Type*} [Group G] [Group D] [Group T] [Group R] [Finite G]

private lemma sylow_image {p : ℕ} [Fact p.Prime] (f : G →* D)
    (hp : IsPGroup p f.range) (P : Sylow p G) (x : G) :
    ∃ y ∈ (P : Subgroup G), f y = f x := by
  have he := (P.mapSurjective f.rangeRestrict_surjective).is_maximal'
    (hp.to_subgroup ⊤) le_top
  rw [Sylow.coe_mapSurjective] at he
  have hm : f.rangeRestrict x ∈ (P : Subgroup G).map f.rangeRestrict := he ▸ Subgroup.mem_top _
  obtain ⟨y, hy, e⟩ := hm
  exact ⟨y, hy, congrArg Subtype.val e⟩

-- A 3-group acting on a fiber of size a power of 2 fixes a lift.
private lemma fix_lift {K : Type*} [Group K] (P : Subgroup G) (hp : IsPGroup 2 P)
    (f : G →* D) (a : P) (g : K →* G) (hk : IsPGroup 3 K)
    (hn : ∀ k, g k ∈ Subgroup.normalizer (P : Set G))
    (hc : ∀ k, f (g k) * f a * (f (g k))⁻¹ = f a) :
    ∃ z : G, f z = f a ∧ z ∈ P ∧ ∀ k, g k * z * (g k)⁻¹ = z := by
  let L := f.comp P.subtype
  let X := {z : P // L z = L a}
  let : MulAction K X :=
    { smul := fun k z => ⟨⟨g k * z.val.val * (g k)⁻¹,
        (Subgroup.mem_normalizer_iff.mp (hn k) _).mp z.val.property⟩, by
          change f (g k * z.val.val * (g k)⁻¹) = f a
          rw [map_mul, map_mul, map_inv, show f z.val.val = f a from z.property, hc]⟩
      one_smul := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        change g 1 * z.val.val * (g 1)⁻¹ = _
        simp
      mul_smul := by
        intro k l z
        apply Subtype.ext
        apply Subtype.ext
        change g (k * l) * z.val.val * (g (k * l))⁻¹ =
          g k * (g l * z.val.val * (g l)⁻¹) * (g k)⁻¹
        simp [mul_assoc] }
  have e : L.ker ≃ X := Equiv.subtypeEquiv (Equiv.mulRight a) (by
    intro z
    change L z = 1 ↔ L (z * a) = L a
    simp)
  obtain ⟨n, hn'⟩ := IsPGroup.iff_card.mp (hp.to_subgroup L.ker)
  have hnd : ¬ 3 ∣ Nat.card X := by
    rw [← Nat.card_congr e, hn']
    exact fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h)
  obtain ⟨z, hz⟩ := hk.nonempty_fixed_point_of_prime_not_dvd_card X hnd
  exact ⟨z.val.val, z.property, z.val.property, fun k =>
    congrArg (fun w : X => w.val.val) (hz k)⟩

-- The Frattini argument lets us lift both shifts to a common Sylow
-- 3-subgroup normalizing M. The kernel of the action fixes z.
private lemma lift_eq (f : G →* D) (t : G →* T) (r : T →* R)
    (ht : IsPGroup 3 T) (hf : ∀ z, t z = 1 → f z ^ 2 = 1)
    (a b c : G) (hab : r (t a) = r (t b)) (hc : t c = 1)
    (hcomm : ∀ z, r (t z) = 1 → f z * f c * (f z)⁻¹ = f c) :
    ∃ x y z : G, t x = t a ∧ t y = t b ∧ t z = 1 ∧ f z = f c ∧
      ∀ i : ℕ, x ^ i * z * (x ^ i)⁻¹ = y ^ i * z * (y ^ i)⁻¹ := by
  let N := t.ker
  let P : Sylow 2 N := Classical.arbitrary _
  let M := (P : Subgroup N).map N.subtype
  let H := Subgroup.normalizer (M : Set G)
  let Q : Sylow 3 H := Classical.arbitrary _
  let g := H.subtype.comp (Q : Subgroup H).subtype
  have liftT (v : G) : ∃ w, t (g w) = t v := by
    have mem : v ∈ H ⊔ N := by rw [show H ⊔ N = ⊤ from P.normalizer_sup_eq_top]; trivial
    obtain ⟨u, hu, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp mem
    let l := t.comp H.subtype
    obtain ⟨w, hw, he⟩ := sylow_image l (ht.to_subgroup _) Q ⟨u, hu⟩
    exact ⟨⟨w, hw⟩, by rw [map_mul, show t n = 1 from hn, mul_one]; exact he⟩
  obtain ⟨x, hx⟩ := liftT a
  obtain ⟨y, hy⟩ := liftT b
  let l := f.comp N.subtype
  have hl : IsPGroup 2 l.range := by
    rintro ⟨_, v, rfl⟩
    exact ⟨1, Subtype.ext (by change f v.val ^ (2 ^ 1 : ℕ) = 1; rw [pow_one]; exact hf _ v.property)⟩
  obtain ⟨w, hw, he⟩ := sylow_image l hl P ⟨c, hc⟩
  let d : M := ⟨w, w, hw, rfl⟩
  have hd : f d = f c := he
  let u := r.comp (t.comp g)
  have hp : IsPGroup 2 M := P.isPGroup'.map N.subtype
  obtain ⟨z, hz, hm, hfix⟩ := fix_lift M hp f d (g.comp u.ker.subtype)
    (Q.isPGroup'.to_subgroup _) (fun k => k.val.val.property)
    (fun k => by rw [hd]; exact hcomm _ k.property)
  obtain ⟨v, _, rfl⟩ := hm
  refine ⟨g x, g y, v, hx, hy, v.property, hz.trans hd, fun i => ?_⟩
  have hxy : u x = u y := by change r (t (g x)) = r (t (g y)); rw [hx, hy, hab]
  have e := hfix ⟨(y ^ i)⁻¹ * x ^ i, by rw [MonoidHom.mem_ker, map_mul, map_inv,
    map_pow, map_pow, hxy, inv_mul_cancel]⟩
  change g ((y ^ i)⁻¹ * x ^ i) * v.val * (g ((y ^ i)⁻¹ * x ^ i))⁻¹ = v.val at e
  rw [map_mul, map_inv, map_pow, map_pow] at e
  calc
    _ = g y ^ i * ((g y ^ i)⁻¹ * g x ^ i * v.val * ((g y ^ i)⁻¹ * g x ^ i)⁻¹) *
        (g y ^ i)⁻¹ := by group
    _ = _ := by rw [e]

end

universe u

-- Complete the free group on three letters inside all its finite images.
private structure Index where
  n : ℕ
  grp : Group (Fin n)
  gen : Fin 3 → Fin n
  tag : ULift.{u} Unit := ⟨()⟩

private local instance (j : Index) : Group (Fin j.n) := j.grp

private abbrev Ambient := (j : Index) → Fin j.n

private noncomputable def words : FreeGroup (Fin 3) →* Ambient :=
  MonoidHom.pi fun j => FreeGroup.lift j.gen

private noncomputable def carrier : Subgroup Ambient := words.range.topologicalClosure

private abbrev F := ↥carrier

private local instance : CompactSpace F :=
  isCompact_iff_compactSpace.mp (words.range.isClosed_topologicalClosure.isCompact)

private noncomputable def denseWords : FreeGroup (Fin 3) →* F :=
  words.codRestrict carrier fun w => words.range.le_topologicalClosure ⟨w, rfl⟩

private noncomputable def basis (i : Fin 3) : F := denseWords (FreeGroup.of i)

private lemma words_dense : DenseRange denseWords := by
  intro y
  rw [closure_subtype]
  exact closure_mono (by rintro _ ⟨w, rfl⟩; exact ⟨denseWords w, ⟨w, rfl⟩, rfl⟩)
    (show (y : Ambient) ∈ closure (words.range : Set Ambient) from y.property)

private noncomputable def project (j : Index) : F →* Fin j.n :=
  (Pi.evalMonoidHom (fun j : Index => Fin j.n) j).comp carrier.subtype

private lemma project_cont (j : Index) : Continuous (project j) :=
  (continuous_apply j).comp continuous_subtype_val

@[simp] private lemma project_basis (j : Index) (i : Fin 3) :
    project j (basis i) = j.gen i := by
  change FreeGroup.lift j.gen (FreeGroup.of i) = _
  simp

private noncomputable def extend {D : Type*} [Group D] [Finite D]
    (v : Fin 3 → D) : F →* D :=
  let e := Finite.equivFin D
  let j : Index := ⟨Nat.card D, e.symm.group, e ∘ v, ⟨()⟩⟩
  { toFun := fun y => e.symm (project j y)
    map_one' := by change e.symm (e 1) = 1; simp
    map_mul' := by
      intro y z
      exact (congrArg e.symm (@MonoidHom.map_mul' F (Fin j.n) _ j.grp.toMulOneClass.toMulOne (project j) y z)).trans (e.symm_apply_apply _) }

@[simp] private lemma extend_basis {D : Type*} [Group D] [Finite D]
    (v : Fin 3 → D) (i : Fin 3) : extend v (basis i) = v i := by
  let e := Finite.equivFin D
  let j : Index := ⟨Nat.card D, e.symm.group, e ∘ v, ⟨()⟩⟩
  change e.symm (project j (basis i)) = v i
  rw [project_basis]
  exact e.symm_apply_apply _

private lemma extend_cont {D : Type*} [Group D] [Finite D] [TopologicalSpace D]
    (v : Fin 3 → D) : Continuous (extend v) := by
  let e := Finite.equivFin D
  let j : Index := ⟨Nat.card D, e.symm.group, e ∘ v, ⟨()⟩⟩
  exact (continuous_of_discreteTopology (f := ⇑e.symm)).comp (project_cont j)

private lemma free : IsFreeProfinite F.{u} := by
  refine ⟨ULift.{u} (Fin 3), fun i => basis i.down, ?_, fun _ _ _ => Set.toFinite _, ?_⟩
  · intro i j h
    let m : Index.{u} := ⟨3, (show Fin 3 ≃ Multiplicative (ZMod 3) from Equiv.refl _).group,
      id, ⟨()⟩⟩
    have hh := congrArg (project m) h
    simp only [project_basis] at hh
    exact ULift.ext _ _ hh
  intro n gn f _
  let m : Index.{u} := ⟨n, gn, fun i => f ⟨i⟩, ⟨()⟩⟩
  refine ⟨project m, ⟨fun x => (isOpen_discrete _).preimage (project_cont m),
    fun i => project_basis m i.down⟩, ?_⟩
  rintro φ ⟨hφ, he⟩
  have hc : Continuous φ := continuous_discrete_rng.mpr hφ
  have hh : φ.comp denseWords = (project m).comp denseWords := by
    apply FreeGroup.ext_hom
    intro i
    exact (he ⟨i⟩).trans (project_basis m i).symm
  exact MonoidHom.ext (congrFun (words_dense.equalizer hc (project_cont m)
    (congrArg DFunLike.coe hh)))

private lemma gen_top (H : Subgroup F) (h : ∀ i, basis i ∈ H) :
    closure (H : Set F) = univ := by
  apply eq_univ_of_forall
  intro x
  apply closure_mono _ (words_dense x)
  rintro _ ⟨w, rfl⟩
  change denseWords w ∈ H
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact h i
  | inv_of i => rw [map_inv]; exact H.inv_mem (h i)
  | mul _ _ a b => rw [map_mul]; exact H.mul_mem a b

open Multiplicative

-- Each cyclic factor acts by the same shift of the binary coordinates.
private abbrev C (n : ℕ) := Multiplicative (ZMod (3 ^ n))
private abbrev E := Multiplicative (ZMod 2)
private abbrev T (n : ℕ) := C n × C n
private abbrev V (n : ℕ) := C n → E

private lemma cardC (n : ℕ) : Nat.card (C n) = 3 ^ n := by
  rw [Nat.card_congr (toAdd : C n ≃ ZMod (3 ^ n)), Nat.card_eq_fintype_card, ZMod.card]

private def tick (n : ℕ) : C n := ofAdd 1

private lemma cyclicC {n : ℕ} (i : C n) : ∃ k : ℕ, tick n ^ k = i := by
  refine ⟨i.toAdd.val, ?_⟩
  apply toAdd.injective
  rw [toAdd_pow]
  change i.toAdd.val • (1 : ZMod (3 ^ n)) = _
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private def addT (n : ℕ) : T n →* C n :=
  (MonoidHom.fst _ _) * (MonoidHom.snd _ _)

private def shift (n : ℕ) : T n →* MulAut (V n) where
  toFun t := MulEquiv.arrowCongr (Equiv.mulLeft (addT n t)) (MulEquiv.refl E)
  map_one' := by
    ext v i
    change v ((addT n 1)⁻¹ * i) = v i
    simp
  map_mul' := by
    intro x y
    ext v i
    change v ((addT n (x * y))⁻¹ * i) = v ((addT n y)⁻¹ * ((addT n x)⁻¹ * i))
    simp [mul_assoc]

private abbrev D (n : ℕ) := SemidirectProduct (V n) (T n) (shift n)

private local instance (n : ℕ) : Finite (D n) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

private def rt (n : ℕ) : D n →* T n := SemidirectProduct.rightHom
private def lamp (n : ℕ) : V n := fun i => if i = 1 then ofAdd 1 else 1
private def bulb (n : ℕ) : D n := ⟨lamp n, 1⟩
private def targets (n : ℕ) : Fin 3 → D n :=
  ![⟨1, (tick n, 1)⟩, ⟨1, (1, tick n)⟩, bulb n]

private lemma lamp_sq {n : ℕ} (z : D n) (hz : rt n z = 1) : z ^ 2 = 1 := by
  change z.right = 1 at hz
  rw [sq]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, hz, map_one, MulAut.one_apply]
    funext i
    change z.left i * z.left i = (1 : E)
    exact (by decide : ∀ a : E, a * a = 1) _
  · change z.right * z.right = 1
    simp [hz]

private lemma lamp_conj {n : ℕ} (x : D n) :
    x * bulb n * x⁻¹ = (⟨shift n (rt n x) (lamp n), 1⟩ : D n) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · change x.left * shift n x.right (lamp n) = shift n x.right (lamp n) * shift n 1 x.left
    rw [map_one, MulAut.one_apply, mul_comm]
  · change x.right * 1 = 1 * x.right
    simp

private lemma lamp_comm {n : ℕ} (x : D n) (h : addT n (rt n x) = 1) :
    x * bulb n * x⁻¹ = bulb n := by
  rw [lamp_conj]
  refine SemidirectProduct.ext ?_ rfl
  funext i
  change lamp n ((addT n (rt n x))⁻¹ * i) = lamp n i
  simp [h]

private noncomputable def test (n : ℕ) : F →* D n := extend (targets n)

@[simp] private lemma test_basis (n : ℕ) (i : Fin 3) :
    test n (basis i) = targets n i := extend_basis _ _

private lemma three {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    IsPGroup 3 ((i : ι) → T (m i)) := by
  apply IsPGroup.iff_card.mpr
  use ∑ i, (m i + m i)
  rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  simp [T, pow_add]

private def conjN {G : Type*} [Group G] (x z : G) (i : ℕ) := x ^ i * z * (x ^ i)⁻¹

-- Use the finite image recording both the prescribed tests and
-- the coordinates where the conjugates must agree.
private lemma approx {ι : Type*} [Fintype ι] (m : ι → ℕ) (p : ι → Index.{u}) :
    ∃ x y z : F.{u}, (∀ i, rt (m i) (test (m i) x) = (tick (m i), 1)) ∧
      (∀ i, rt (m i) (test (m i) y) = (1, tick (m i))) ∧
      (∀ i, test (m i) z = bulb (m i)) ∧
      ∀ i k, project (p i) (conjN x z k) = project (p i) (conjN y z k) := by
  let d := MonoidHom.pi fun i => (test (m i) : F.{u} →* _)
  let e := MonoidHom.pi fun i => project (p i)
  let l := d.prod e
  let f := (MonoidHom.fst _ _).comp l.range.subtype
  let t := MonoidHom.pi fun i => (rt (m i)).comp
    ((Pi.evalMonoidHom (fun i => D (m i)) i).comp f)
  let r := MonoidHom.pi fun i => (addT (m i)).comp (Pi.evalMonoidHom (fun i => T (m i)) i)
  let a := l.rangeRestrict (basis 0)
  let b := l.rangeRestrict (basis 1)
  let c := l.rangeRestrict (basis 2)
  have ha (i : ι) : t a i = (tick (m i), 1) := by
    change rt _ (test _ (basis 0)) = _
    rw [test_basis]; rfl
  have hb (i : ι) : t b i = (1, tick (m i)) := by
    change rt _ (test _ (basis 1)) = _
    rw [test_basis]; rfl
  have hc (i : ι) : f c i = bulb (m i) := test_basis (m i) 2
  have hab : r (t a) = r (t b) := by
    funext i
    change addT _ (t a i) = addT _ (t b i)
    rw [ha, hb]
    exact (mul_one _).trans (one_mul _).symm
  have htc : t c = 1 := by
    funext i
    change rt _ (f c i) = 1
    rw [hc]; rfl
  have hf (w) (h : t w = 1) : f w ^ 2 = 1 := by
    funext i
    exact lamp_sq (f w i) (congrFun h i)
  have comm (w) (h : r (t w) = 1) : f w * f c * (f w)⁻¹ = f c := by
    funext i
    change f w i * f c i * (f w i)⁻¹ = f c i
    rw [hc]
    exact lamp_comm _ (congrFun h i)
  obtain ⟨x, y, z, hx, hy, _, hz, he⟩ :=
    lift_eq f t r (three m) hf a b c hab htc comm
  obtain ⟨x, rfl⟩ := l.rangeRestrict_surjective x
  obtain ⟨y, rfl⟩ := l.rangeRestrict_surjective y
  obtain ⟨z, rfl⟩ := l.rangeRestrict_surjective z
  refine ⟨x, y, z, fun i => (congrFun hx i).trans (ha i),
    fun i => (congrFun hy i).trans (hb i), fun i => (congrFun hz i).trans (hc i), ?_⟩
  intro i k
  have h : l.rangeRestrict (conjN x z k) = l.rangeRestrict (conjN y z k) := by
    simp only [conjN, map_mul, map_inv, map_pow, he]
  exact congrArg (fun w : l.range => w.val.2 i) h

private local instance (n : ℕ) : TopologicalSpace (D n) := ⊥
private local instance (n : ℕ) : DiscreteTopology (D n) := ⟨rfl⟩

private lemma cont_test (n : ℕ) : Continuous (test n) := extend_cont _

private lemma triple :
    ∃ x y z : F.{u}, (∀ n, rt n (test n x) = (tick n, 1)) ∧
      (∀ n, rt n (test n y) = (1, tick n)) ∧ (∀ n, test n z = bulb n) ∧
      ∀ k, conjN x z k = conjN y z k := by
  let S : ℕ × Index.{u} → Set (F.{u} × F.{u} × F.{u}) := fun (n, j) =>
    {w | rt n (test n w.1) = (tick n, 1)} ∩
    {w | rt n (test n w.2.1) = (1, tick n)} ∩
    {w | test n w.2.2 = bulb n} ∩
    ⋂ k : ℕ, {w | project j (conjN w.1 w.2.2 k) = project j (conjN w.2.1 w.2.2 k)}
  have closed : ∀ i, IsClosed (S i) := by
    rintro ⟨n,j⟩
    have hc : Continuous ((rt n) ∘ (test n : F.{u} →* D n)) :=
      continuous_of_discreteTopology.comp (cont_test n)
    refine (((isClosed_eq (hc.comp continuous_fst) continuous_const).inter
      (isClosed_eq (hc.comp continuous_snd.fst) continuous_const)).inter
      (isClosed_eq ((cont_test n).comp continuous_snd.snd) continuous_const)).inter ?_
    apply isClosed_iInter
    intro k
    exact isClosed_eq ((project_cont j).comp
      (((continuous_fst.pow k).mul continuous_snd.snd).mul (continuous_fst.pow k).inv))
      ((project_cont j).comp
      (((continuous_snd.fst.pow k).mul continuous_snd.snd).mul (continuous_snd.fst.pow k).inv))
  have fin (s : Finset (ℕ × Index.{u})) : (univ ∩ ⋂ i ∈ s, S i).Nonempty := by
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := approx (fun i : s => i.val.1) (fun i => i.val.2)
    refine ⟨(x,y,z), trivial, mem_iInter₂.mpr fun i hi => ?_⟩
    exact ⟨⟨⟨hx ⟨i,hi⟩, hy ⟨i,hi⟩⟩, hz ⟨i,hi⟩⟩, mem_iInter.mpr (he ⟨i,hi⟩)⟩
  obtain ⟨⟨x,y,z⟩, _, hw⟩ := isCompact_univ.inter_iInter_nonempty S closed fin
  have h (n : ℕ) (j : Index.{u}) := mem_iInter.mp hw (n,j)
  let j : Index.{u} := ⟨1, (show Fin 1 ≃ Multiplicative (ZMod 1) from Equiv.refl _).group,
    fun _ => 0, ⟨()⟩⟩
  refine ⟨x,y,z, fun n => (h n j).1.1.1, fun n => (h n j).1.1.2,
    fun n => (h n j).1.2, fun k => Subtype.ext (funext fun i => ?_)⟩
  exact mem_iInter.mp (h 0 i).2 k

private def same {n : ℕ} (i j : C n) : Subgroup (D n) where
  carrier := {d | d.right = 1 ∧ d.left i = d.left j}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    change (a * b).right = 1 ∧ (a * b).left i = (a * b).left j
    simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, ha, hb,
      one_mul, map_one, MulAut.one_apply, Pi.mul_apply, ea, eb, and_self]
  inv_mem' := by
    rintro a ⟨ha, ea⟩
    change a⁻¹.right = 1 ∧ a⁻¹.left i = a⁻¹.left j
    simp only [SemidirectProduct.inv_right, SemidirectProduct.inv_left, ha, inv_one,
      map_one, MulAut.one_apply, Pi.inv_apply, ea, and_self]

private noncomputable def span (s : Set F) := (Subgroup.closure s).topologicalClosure

private lemma in_span {s : Set F} {x : F} (h : x ∈ s) : x ∈ span s :=
  (Subgroup.closure s).le_topologicalClosure (Subgroup.subset_closure h)

private lemma span_test {s : Set F} {n : ℕ} (L : Subgroup (D n))
    (h : ∀ x ∈ s, test n x ∈ L) {x : F} (hx : x ∈ span s) : test n x ∈ L := by
  have hs : Subgroup.closure s ≤ L.comap (test n) :=
    (Subgroup.closure_le _).mpr (fun y hy => h y hy)
  exact closure_minimal (show (Subgroup.closure s : Set F) ⊆ test n ⁻¹' (L : Set (D n)) from hs)
    ((isClosed_discrete _).preimage (cont_test n)) hx

-- Every pair of positions is distinguished by some conjugate.
-- Thus their restrictions to any generating set must be distinct.
private lemma big (H : Subgroup F) (x z : F)
    (hx : ∀ n, rt n (test n x) = (tick n, 1))
    (hz : ∀ n, test n z = bulb n)
    (hk : ∀ k, conjN x z k ∈ H) (ht : ∀ n w, w ∈ H → rt n (test n w) = 1) :
    ¬ TopologicallyFG H := by
  rintro ⟨s, hs, he⟩
  have eq : span s = H := SetLike.coe_injective he
  let _ := hs.fintype
  let n := Nat.card (s → E)
  let v : C n → s → E := fun i w => (test n w.val).left i
  have hv : Function.Injective v := by
    intro i j e
    have h (w) (hw : w ∈ s) : test n w ∈ same i j :=
      ⟨ht n w (eq ▸ in_span hw), congrFun e ⟨w,hw⟩⟩
    obtain ⟨k, hk'⟩ := cyclicC i
    have hm := span_test (same i j) h (show conjN x z k ∈ span s by rw [eq]; exact hk k)
    have hl : (test n (conjN x z k)).left i = (test n (conjN x z k)).left j := hm.2
    have hshift : addT n (rt n (test n x ^ k)) = i := by
      rw [map_pow, hx, map_pow, ← hk']
      change (tick n * 1) ^ k = _
      rw [mul_one]
    rw [conjN, map_mul, map_mul, map_inv, map_pow, hz, lamp_conj] at hl
    change lamp n ((addT n (rt n (test n x ^ k)))⁻¹ * i) =
      lamp n ((addT n (rt n (test n x ^ k)))⁻¹ * j) at hl
    by_contra hij
    rw [hshift, inv_mul_cancel] at hl
    simp only [lamp, if_neg (mt inv_mul_eq_one.mp hij)] at hl
    exact (by decide : (ofAdd 1 : E) ≠ 1) hl
  have bound := Nat.card_le_card_of_injective v hv
  rw [cardC] at bound
  exact (Nat.not_le_of_lt (Nat.lt_pow_self (n := n) (by decide : 1 < 3))) bound

private lemma conj_mem {H : Subgroup F} {x z : F} (hx : x ∈ H) (hz : z ∈ H) (k : ℕ) :
    conjN x z k ∈ H :=
  H.mul_mem (H.mul_mem (H.pow_mem hx k) hz) (H.inv_mem (H.pow_mem hx k))

private lemma axes (x y z : F)
    (hx : ∀ n, rt n (test n x) = (tick n, 1))
    (hy : ∀ n, rt n (test n y) = (1, tick n))
    (hz : ∀ n, test n z = bulb n) (n : ℕ) (w : F)
    (hw : w ∈ span {x, z, basis 0, basis 2} ⊓ span {y, z, basis 1}) :
    rt n (test n w) = 1 := by
  apply Prod.ext
  · refine span_test ((MonoidHom.fst _ _).comp (rt n)).ker ?_ hw.2
    intro a ha
    simp only [Set.mem_insert_iff] at ha
    rcases ha with rfl | rfl | ha
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hy]; rfl
    · rw [hz]; rfl
    · rw [Set.mem_singleton_iff.mp ha, test_basis]; rfl
  · refine span_test ((MonoidHom.snd _ _).comp (rt n)).ker ?_ hw.1
    intro a ha
    simp only [Set.mem_insert_iff] at ha
    rcases ha with rfl | rfl | rfl | ha
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hx]; rfl
    · rw [hz]; rfl
    · rw [test_basis]; rfl
    · rw [Set.mem_singleton_iff.mp ha, test_basis]; rfl

private lemma counter : ¬ (∀ A B : Subgroup F.{u}, IsClosed (A : Set F) → IsClosed (B : Set F) →
    TopologicallyFG A → TopologicallyFG B →
    closure ((A ⊔ B : Subgroup F) : Set F) = univ → TopologicallyFG (A ⊓ B)) := by
  intro h
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := triple.{u}
  let s : Set F := {x, z, basis 0, basis 2}
  let t : Set F := {y, z, basis 1}
  have hs : TopologicallyFG (span s) := ⟨s, by simp [s], rfl⟩
  have ht : TopologicallyFG (span t) := ⟨t, by simp [t], rfl⟩
  have hd : closure ((span s ⊔ span t : Subgroup F) : Set F) = univ := by
    apply gen_top
    intro i
    fin_cases i
    · exact (show span s ≤ span s ⊔ span t from le_sup_left) (in_span (by simp [s]))
    · exact (show span t ≤ span s ⊔ span t from le_sup_right) (in_span (by simp [t]))
    · exact (show span s ≤ span s ⊔ span t from le_sup_left) (in_span (by simp [s]))
  refine big (span s ⊓ span t) x z hx hz ?_ (axes x y z hx hy hz) (h (span s) (span t)
    (Subgroup.closure s).isClosed_topologicalClosure
    (Subgroup.closure t).isClosed_topologicalClosure hs ht hd)
  · intro k
    refine ⟨conj_mem (in_span (by simp [s])) (in_span (by simp [s])) k, ?_⟩
    rw [he]
    exact conj_mem (in_span (by simp [t])) (in_span (by simp [t])) k

private lemma ctex : ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G)
    (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
    (_ : TotallyDisconnectedSpace G), IsFreeProfinite G ∧
    ¬ (∀ A B : Subgroup G, IsClosed (A : Set G) → IsClosed (B : Set G) →
    TopologicallyFG A → TopologicallyFG B →
    closure ((A ⊔ B : Subgroup G) : Set G) = univ → TopologicallyFG (A ⊓ B)) := by
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, free, counter⟩

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223291.main) := by
  intro h
  obtain ⟨G, g, t, it, c, t₂, d, hf, hc⟩ := OMA_Helpers.ctex
  exact hc (@h G g t it c t₂ d hf)
