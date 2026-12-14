import OMAStatements.S_mo_315195
import Mathlib

open OMA.S_mo_315195
open scoped BigOperators Matrix

namespace BieberbachProof

abbrev V (n : ℕ) := Fin n → ℝ
def A (n : ℕ) := AffElem n

theorem act_mul {n} (g h : AffElem n) (x : V n) :
    affAct (affMul g h) x = affAct g (affAct h x) := by
  simp [affAct, affMul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    add_left_comm, add_comm]

theorem act_one {n} (x : V n) : affAct (affOne n) x = x := by
  simp [affOne, affAct]

theorem act_faithful {n} {g h : AffElem n} (e : ∀ x, affAct g x = affAct h x) :
    g = h := by
  have b : g.2 = h.2 := by simpa [affAct] using e 0
  have a : g.1 = h.1 := by
    apply Units.ext
    apply Matrix.mulVec_injective
    funext x
    exact add_right_cancel (by simpa only [affAct, b] using e x)
  exact Prod.ext a b

instance (n : ℕ) : Group (A n) where
  mul := affMul
  one := affOne n
  inv := affInv
  mul_assoc g h j := act_faithful (fun x =>
    (act_mul (affMul g h) j x).trans ((act_mul g h _).trans
      ((act_mul g (affMul h j) x).trans (congrArg (affAct g) (act_mul h j x))).symm))
  one_mul g := act_faithful (fun x => (act_mul (affOne n) g x).trans (act_one _))
  mul_one g := act_faithful (fun x => (act_mul g (affOne n) x).trans (congrArg (affAct g) (act_one _)))
  inv_mul_cancel g := by
    apply act_faithful
    intro x
    change AffElem n at g
    change affAct (affMul (affInv g) g) x = affAct (affOne n) x
    rw [act_mul, act_one]
    simp only [affAct, affInv, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    abel

theorem act_prod {n} (g h : A n) (x : V n) :
    affAct (g * h) x = affAct g (affAct h x) := act_mul g h x

theorem act_id {n} (x : V n) : affAct (1 : A n) x = x := act_one x

def subgroup {n} (G : BieberbachGroup n) : Subgroup (A n) where
  carrier := G.carrier
  one_mem' := G.one_mem
  mul_mem' := G.mul_mem
  inv_mem' := G.inv_mem

def linearPart {n} : A n →* Matrix.GeneralLinearGroup (Fin n) ℝ where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl

def holo {n} (G : BieberbachGroup n) := (linearPart.comp (subgroup G).subtype).range

instance {n} (G : BieberbachGroup n) : Finite (holo G) := G.holonomy_finite

def hom {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (f : G.carrier → H.carrier) (hf : IsGroupHom G H f) : subgroup G →* subgroup H :=
  MonoidHom.mk' f (fun a b => Subtype.ext (hf a b))

def tr {n} (x : V n) : A n := (1, x)

def zvec {n} (v : Fin n → ℤ) : V n := fun i => v i

theorem act_tr {n} (x y : V n) : affAct (tr x) y = y + x := by
  simp [tr, affAct]

theorem tr_add {n} (x y : V n) : tr (x+y) = tr x * tr y := by
  apply act_faithful
  simp only [act_prod, act_tr]
  intro z
  abel

def lat {n} (G : BieberbachGroup n) (v : Fin n → ℤ) : subgroup G :=
  ⟨intTrans v, G.contains_lattice v⟩

theorem lat_add {n} (G : BieberbachGroup n) (v w : Fin n → ℤ) :
    lat G (v+w) = lat G v * lat G w := by
  apply Subtype.ext
  change tr (zvec (v+w)) = tr (zvec v) * tr (zvec w)
  rw [← tr_add]
  congr 1
  ext i
  simp [zvec]

theorem lat_inj {n} (G : BieberbachGroup n) : Function.Injective (lat G) := by
  intro v w h
  ext i
  have e := congrArg (fun g : subgroup G => g.val.2 i) h
  change (v i : ℝ) = (w i : ℝ) at e
  exact_mod_cast e

theorem tr_pow {n} (v : V n) (p : ℕ) :
    (tr v)^p = tr ((p : ℝ) • v) := by
  induction p with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul]; rfl
  | succ p ih => rw [pow_succ, ih, ← tr_add, Nat.cast_succ, add_smul, one_smul]

theorem mul_tr_comm {n} (g : A n) (v : V n) :
    g * tr v = tr v * g ↔ g.1.val.mulVec v = v := by
  change (g.1 * 1, g.2 + g.1.val.mulVec v) =
    (1 * g.1, v + (1 : Matrix (Fin n) (Fin n) ℝ).mulVec g.2) ↔ _
  simp only [mul_one, one_mul, Matrix.one_mulVec, Prod.mk.injEq, true_and]
  rw [add_comm v, add_right_inj]

theorem lattice_power {n} (G : BieberbachGroup n) (g : subgroup G) :
    ∃ p : ℕ, 0 < p ∧ ∃ v, g^p = lat G v := by
  let a : holo G := ⟨g.val.1, ⟨g, rfl⟩⟩
  refine ⟨orderOf a, orderOf_pos a, ?_⟩
  have e : (g.val.1)^orderOf a = 1 :=
    congrArg (fun x : holo G => x.val) (pow_orderOf_eq_one a)
  have he : ((g^orderOf a).val).1 = 1 := by
    change (linearPart.comp (subgroup G).subtype) (g^orderOf a) = 1
    rwa [map_pow]
  obtain ⟨v,hv⟩ := G.lattice_exact _ (g^orderOf a).property he
  exact ⟨v, Subtype.ext hv⟩

theorem trans_image {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (hs : Function.Surjective F) (v : Fin k → ℤ) :
    ∃ w, F (lat G v) = lat H w := by
  let g := (F (lat G v)).val
  have h (i : Fin m) : g.1.val.mulVec (Pi.single i (1 : ℝ)) = Pi.single i 1 := by
    let u : Fin m → ℤ := Pi.single i 1
    obtain ⟨a, ha⟩ := hs (lat H u)
    obtain ⟨p,hp,w,hw⟩ := lattice_power G a
    have hc : lat G v * a^p = a^p * lat G v := by rw [hw, ← lat_add, ← lat_add, add_comm]
    have hc' := congrArg (fun q : subgroup G => (F q).val) hc
    simp only [map_mul, map_pow, ha, Subgroup.coe_mul, Subgroup.coe_pow] at hc'
    change g * (tr (zvec u))^p = (tr (zvec u))^p * g at hc'
    rw [tr_pow, mul_tr_comm, Matrix.mulVec_smul] at hc'
    have hz : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have eq := (smul_right_injective (V m) hz) hc'
    convert eq using 2 <;> ext j <;> by_cases hj : j = i <;> simp [u, zvec, hj]
  have e : g.1 = 1 := by
    apply Units.ext
    ext j i
    have hi := congrFun (h i) j
    rw [Matrix.mulVec_single_one] at hi
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hi
  obtain ⟨w, hw⟩ := H.lattice_exact g (F (lat G v)).property e
  exact ⟨w, Subtype.ext hw⟩

noncomputable def latticeMap {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (hs : Function.Surjective F) :
    (Fin k → ℤ) →+ (Fin m → ℤ) := by
  classical
  let c := fun v => (trans_image F hs v).choose
  have hc v : F (lat G v) = lat H (c v) := (trans_image F hs v).choose_spec
  have hadd v w : c (v+w) = c v + c w := by
    apply lat_inj H
    rw [← hc, lat_add G, map_mul, hc, hc, lat_add H]
  exact { toFun := c, map_zero' := by
            have e : c 0 = c 0 + c 0 := by simpa using hadd 0 0
            exact add_left_cancel (e.symm.trans (add_zero _).symm)
          map_add' := hadd }

theorem latticeMap_spec {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (hs : Function.Surjective F) (v) :
    F (lat G v) = lat H (latticeMap F hs v) :=
  (trans_image F hs v).choose_spec

def intMatrix {k m} (c : (Fin k → ℤ) →+ (Fin m → ℤ)) : Matrix (Fin m) (Fin k) ℤ :=
  fun i j => c (Pi.single j 1) i

theorem intMatrix_spec {k m} (c : (Fin k → ℤ) →+ (Fin m → ℤ)) (v) :
    (intMatrix c).mulVec v = c v := by
  have hv : (∑ j, v j • Pi.single j (1 : ℤ)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have he (j : Fin k) := c.map_zsmul (v j) (Pi.single j (1 : ℤ))
  calc
    _ = ∑ j, v j • c (Pi.single j 1) := by
      ext i
      simp [Matrix.mulVec, dotProduct, intMatrix, Finset.sum_apply, mul_comm]
    _ = ∑ j, c (v j • Pi.single j 1) := Finset.sum_congr rfl fun j _ => (he j).symm
    _ = c v := by rw [← map_sum, hv]

abbrev T {k m} (C : Matrix (Fin m) (Fin k) ℤ) : V k →ₗ[ℝ] V m :=
  (C.map (Int.cast : ℤ → ℝ)).mulVecLin

theorem T_z {k m} (C : Matrix (Fin m) (Fin k) ℤ) (v : Fin k → ℤ) :
    T C (zvec v) = zvec (C.mulVec v) := by
  ext i
  simp [T, zvec, Matrix.mulVec, dotProduct]

theorem real_basis {n} (x : V n) : (∑ j, x j • zvec (Pi.single j 1)) = x := by
  have h (j : Fin n) : zvec (Pi.single j 1) = Pi.single j (1 : ℝ) := by
    ext i
    by_cases e : i = j <;> simp [zvec, e]
  ext i
  simp [h, Finset.sum_apply, Pi.single_apply]

theorem T_surj {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (hs : Function.Surjective F)
    (C : Matrix (Fin m) (Fin k) ℤ)
    (hc : ∀ v, F (lat G v) = lat H (C.mulVec v)) : Function.Surjective (T C) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro y _
  rw [← real_basis y]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  let u : Fin m → ℤ := Pi.single i 1
  obtain ⟨g, hg⟩ := hs (lat H u)
  obtain ⟨p, hp, v, hv⟩ := lattice_power G g
  have he := congrArg (fun q : subgroup H => q.val) (congrArg F hv)
  simp only [map_pow, hg, hc, Subgroup.coe_pow] at he
  change (tr (zvec u))^p = tr (zvec (C.mulVec v)) at he
  rw [tr_pow] at he
  have e := congrArg (fun a : A m => a.2) he
  change (p : ℝ) • zvec u = zvec (C.mulVec v) at e
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨(p : ℝ)⁻¹ • zvec v, ?_⟩
  rw [map_smul, T_z, ← e, smul_smul, inv_mul_cancel₀ hp', one_smul]

theorem conj_lat {n} (G : BieberbachGroup n) (g : subgroup G) (v : Fin n → ℤ) :
    ∃ w, g * lat G v = lat G w * g := by
  let q := g * lat G v * g⁻¹
  have hq : q.val.1 = 1 := by
    change (linearPart.comp (subgroup G).subtype) (g * lat G v * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv]
    change g.val.1 * 1 * g.val.1⁻¹ = 1
    simp
  obtain ⟨w, hw⟩ := G.lattice_exact q.val q.property hq
  refine ⟨w, ?_⟩
  have he := congrArg (fun a : subgroup G => a * g) (Subtype.ext hw : q = lat G w)
  simpa [q, mul_assoc] using he

theorem vec_of_comm {n} (g : A n) (x y : V n) (h : g * tr x = tr y * g) :
    g.1.val.mulVec x = y := by
  have e := congrArg (fun q : A n => q.2) h
  change g.2 + g.1.val.mulVec x = y + (1 : Matrix (Fin n) (Fin n) ℝ).mulVec g.2 at e
  rw [Matrix.one_mulVec, add_comm y] at e
  exact add_left_cancel e

theorem intertwines {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (C : Matrix (Fin m) (Fin k) ℤ)
    (hc : ∀ v, F (lat G v) = lat H (C.mulVec v)) (g : subgroup G) (x : V k) :
    T C (g.val.1.val.mulVec x) = (F g).val.1.val.mulVec (T C x) := by
  let L := (T C).comp g.val.1.val.mulVecLin
  let R := (F g).val.1.val.mulVecLin.comp (T C)
  change L x = R x
  have e (i : Fin k) : L (zvec (Pi.single i 1)) = R (zvec (Pi.single i 1)) := by
    let v : Fin k → ℤ := Pi.single i 1
    obtain ⟨w, hw⟩ := conj_lat G g v
    have e₁ := vec_of_comm g.val (zvec v) (zvec w)
      (congrArg (fun q : subgroup G => q.val) hw)
    have h := congrArg (fun q : subgroup H => q.val) (congrArg F hw)
    simp only [map_mul, hc, Subgroup.coe_mul] at h
    have e₂ := vec_of_comm (F g).val (zvec (C.mulVec v)) (zvec (C.mulVec w)) h
    change T C (g.val.1.val.mulVec (zvec v)) = (F g).val.1.val.mulVec (T C (zvec v))
    rw [e₁, T_z, T_z, e₂]
  rw [← real_basis x, map_sum, map_sum]
  simp only [map_smul, e]

def holoMap {n} (G : BieberbachGroup n) : subgroup G →* holo G :=
  (linearPart.comp (subgroup G).subtype).rangeRestrict

theorem holo_surj {n} (G : BieberbachGroup n) : Function.Surjective (holoMap G) := by
  intro a
  obtain ⟨g, hg⟩ := a.property
  exact ⟨g, Subtype.ext hg⟩

theorem shift_exists {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (C : Matrix (Fin m) (Fin k) ℤ)
    (hc : ∀ v, F (lat G v) = lat H (C.mulVec v)) :
    ∃ d : V m, ∀ (g : subgroup G) x,
      T C (affAct g.val x) + d = affAct (F g).val (T C x + d) := by
  classical
  let L (g : subgroup G) := (F g).val.1.val.mulVecLin
  let b (g : subgroup G) := (F g).val.2 - T C g.val.2
  have bmul (g h : subgroup G) : b (g * h) = b g + L g (b h) := by
    have e : (F (g*h)).val.2 = (F g).val.2 + L g (F h).val.2 := by rw [map_mul]; rfl
    change (F (g*h)).val.2 - T C (g.val.2 + g.val.1.val.mulVec h.val.2) = _
    rw [e, map_add, intertwines F C hc]
    simp only [L, b, map_sub, Matrix.mulVecLin_apply]
    abel
  have blat (v : Fin k → ℤ) : b (lat G v) = 0 := by
    change (F (lat G v)).val.2 - T C (zvec v) = 0
    rw [hc, T_z]
    exact sub_self _
  have factor (g h : subgroup G) (e : holoMap G g = holoMap G h) : b g = b h := by
    let a := g * h⁻¹
    have e' : holoMap G a = 1 := by rw [show a = g * h⁻¹ from rfl, map_mul, map_inv, e, mul_inv_cancel]
    obtain ⟨v,hv⟩ := G.lattice_exact a.val a.property
      (congrArg (fun q : holo G => q.val) e')
    have hg : g = lat G v * h := by
      have he := congrArg (fun q : subgroup G => q * h) (Subtype.ext hv : a = lat G v)
      simpa [a, mul_assoc] using he
    have eL (x : V m) : L (lat G v) x = x := by
      change (F (lat G v)).val.1.val.mulVec x = x
      rw [hc]
      exact Matrix.one_mulVec x
    calc
      b g = b (lat G v * h) := congrArg b hg
      _ = b h := by rw [bmul, blat, eL, zero_add]
  let r (a : holo G) := (holo_surj G a).choose
  have hr a : holoMap G (r a) = a := (holo_surj G a).choose_spec
  let : Fintype (holo G) := Fintype.ofFinite _
  let N : ℝ := Fintype.card (holo G)
  have hN : N ≠ 0 := by
    have hp : 0 < Fintype.card (holo G) := Fintype.card_pos
    change ((Fintype.card (holo G) : ℕ) : ℝ) ≠ 0
    exact_mod_cast hp.ne'
  let s := ∑ a : holo G, b (r a)
  refine ⟨N⁻¹ • s, fun g x => ?_⟩
  have hsum : s = N • b g + L g s := by
    calc
      s = ∑ a : holo G, b (r ((holoMap G g) * a)) :=
        (Equiv.sum_comp (Equiv.mulLeft (holoMap G g)) (fun a => b (r a))).symm
      _ = ∑ a : holo G, (b g + L g (b (r a))) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← bmul]
        apply factor
        rw [hr, map_mul, hr]
      _ = _ := by
        simp only [s, N, Finset.sum_add_distrib, map_sum, Finset.sum_const,
          Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hd : N⁻¹ • s = b g + L g (N⁻¹ • s) := by
    have e := congrArg (fun u : V m => N⁻¹ • u) hsum
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ hN, one_smul, map_smul] using e
  change T C (g.val.1.val.mulVec x + g.val.2) + N⁻¹ • s =
    L g (T C x + N⁻¹ • s) + (F g).val.2
  rw [map_add, map_add, intertwines F C hc]
  conv_lhs => rw [hd]
  change L g (T C x) + T C g.val.2 + (b g + L g (N⁻¹ • s)) =
    L g (T C x) + L g (N⁻¹ • s) + (F g).val.2
  dsimp [b]
  abel

theorem standard_matrix {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (hs : Function.Surjective F) :
    ∃ C : Matrix (Fin m) (Fin k) ℤ, ∀ v, F (lat G v) = lat H (C.mulVec v) := by
  refine ⟨intMatrix (latticeMap F hs), fun v => ?_⟩
  rw [intMatrix_spec, latticeMap_spec]

theorem dim_le {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (hs : Function.Surjective F) : m ≤ k := by
  obtain ⟨C,hc⟩ := standard_matrix F hs
  simpa only [Module.finrank_fin_fun] using
    LinearMap.finrank_le_finrank_of_surjective (T_surj F hs C hc)

theorem lat_eq_of_val {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (C : Matrix (Fin m) (Fin k) ℤ)
    (hc : ∀ v, F (lat G v) = lat H (C.mulVec v)) (C' : Matrix (Fin m) (Fin k) ℤ)
    (hc' : ∀ v, (F (lat G v)).val = intTrans (C'.mulVec v)) : C' = C := by
  apply Matrix.mulVec_injective
  funext v
  apply lat_inj H
  exact (Subtype.ext (hc' v)).symm.trans (hc v)

theorem equiv_inj {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (hkm : k = m) (F : subgroup G →* subgroup H) (hs : Function.Surjective F) :
    Function.Injective F := by
  obtain ⟨C,hc⟩ := standard_matrix F hs
  obtain ⟨d,hd⟩ := shift_exists F C hc
  have ht : Function.Injective (T C) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa only [Module.finrank_fin_fun] using hkm)).2 (T_surj F hs C hc)
  intro g h e
  apply Subtype.ext
  apply act_faithful
  intro x
  apply ht
  apply add_right_cancel (b := d)
  rw [hd, hd, e]

theorem reverse_dim {k m} {G : BieberbachGroup k} {H : BieberbachGroup m}
    (F : subgroup G →* subgroup H) (hf : Function.Bijective F) : k = m :=
  Nat.le_antisymm
    (dim_le (MulEquiv.ofBijective F hf).symm.toMonoidHom (MulEquiv.ofBijective F hf).symm.surjective)
    (dim_le F hf.2)

theorem conjugation {k} {G H : BieberbachGroup k}
    (F : subgroup G →* subgroup H) (hs : Function.Surjective F) :
    ∃ S : AffElem k, ∀ g : subgroup G, (F g).val = affMul (affMul S g.val) (affInv S) := by
  obtain ⟨C,hc⟩ := standard_matrix F hs
  obtain ⟨d,hd⟩ := shift_exists F C hc
  obtain ⟨U,hU⟩ := Matrix.mulVec_surjective_iff_isUnit.mp (T_surj F hs C hc)
  let S : A k := (U,d)
  refine ⟨S, fun g => ?_⟩
  have he : (F g).val * S = S * g.val := by
    apply act_faithful
    intro x
    rw [act_prod, act_prod]
    have hS (y : V k) : affAct S y = T C y + d := by
      change U.val.mulVec y + d = T C y + d
      rw [hU]
      rfl
    rw [hS, hS, hd]
  have e := congrArg (fun a : A k => a * S⁻¹) he
  change (F g).val = S * (show A k from g.val) * S⁻¹
  rwa [mul_assoc (F g).val S S⁻¹, mul_inv_cancel, mul_one] at e

def reflectMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

def reflect : Matrix.GeneralLinearGroup (Fin 2) ℝ where
  val := reflectMat
  inv := reflectMat
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflectMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflectMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem reflect_ne : reflect ≠ 1 := by
  intro h
  have e := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) ℝ => u.val 1 1) h
  norm_num [reflect, reflectMat, Matrix.one_apply] at e

noncomputable def glide (s : ℝ) (b : Bool) (p q : ℤ) : A 2 :=
  (if b then reflect else 1,
    ![(p : ℝ) + (if b then 1/2 else 0), (q : ℝ) + (if b then s else 0)])

theorem glide_zero (s : ℝ) (p q : ℤ) :
    glide s false p q = intTrans ![p, q] := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> simp [glide, intTrans]

theorem glide_x (s : ℝ) (b : Bool) (p q : ℤ) (x : V 2) :
    affAct (glide s b p q) x 0 = x 0 + p + (if b then 1/2 else 0) := by
  cases b <;>
    simp [affAct, glide, reflect, reflectMat, dotProduct, Fin.sum_univ_two, add_assoc]

theorem glide_y (s : ℝ) (b : Bool) (p q : ℤ) (x : V 2) :
    affAct (glide s b p q) x 1 = (if b then -x 1 else x 1) + q + (if b then s else 0) := by
  cases b <;>
    simp [affAct, glide, reflect, reflectMat, dotProduct, Fin.sum_univ_two, add_assoc]

theorem glide_mul (s : ℝ) (b c : Bool) (p q r t : ℤ) :
    glide s b p q * glide s c r t =
      glide s (b ^^ c) (p + r + (if b && c then 1 else 0)) (q + (if b then -t else t)) := by
  apply act_faithful
  intro x
  rw [act_prod]
  ext i
  fin_cases i
  · change affAct _ (affAct _ x) (0 : Fin 2) = affAct _ x 0
    simp only [glide_x]
    cases b <;> cases c <;> norm_num <;> ring
  · change affAct _ (affAct _ x) (1 : Fin 2) = affAct _ x 1
    simp only [glide_y]
    cases b <;> cases c <;> norm_num <;> ring

theorem glide_one (s : ℝ) : glide s false 0 0 = (1 : A 2) := by
  rw [glide_zero]
  change intTrans ![0, 0] = affOne 2
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> simp [affOne, intTrans]

theorem glide_inv (s : ℝ) (b : Bool) (p q : ℤ) :
    (glide s b p q)⁻¹ = glide s b (-p - (if b then 1 else 0)) (if b then q else -q) := by
  apply inv_eq_of_mul_eq_one_right
  rw [glide_mul, ← glide_one s]
  cases b <;> simp [sub_eq_add_neg, add_comm]

theorem half_not_int (p : ℤ) : (p : ℝ) + 1/2 ≠ 0 := by
  intro e
  have h : ((2 * p + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h' : (2 * p + 1 : ℤ) = 0 := by exact_mod_cast h
  omega

def klein (s : ℝ) : BieberbachGroup 2 where
  carrier := {g | ∃ b p q, g = glide s b p q}
  one_mem := ⟨false, 0, 0, (glide_one s).symm⟩
  mul_mem := by
    rintro g h ⟨b,p,q,rfl⟩ ⟨c,r,t,rfl⟩
    exact ⟨_, _, _, glide_mul s b c p q r t⟩
  inv_mem := by
    rintro g ⟨b,p,q,rfl⟩
    exact ⟨_, _, _, glide_inv s b p q⟩
  contains_lattice := by
    intro v
    refine ⟨false, v 0, v 1, ?_⟩
    rw [glide_zero]
    congr 1
    ext i
    fin_cases i <;> rfl
  lattice_exact := by
    rintro g ⟨b,p,q,rfl⟩ hg
    cases b
    · exact ⟨_, glide_zero s p q⟩
    · exact (reflect_ne hg).elim
  holonomy_finite := by
    apply Set.Finite.to_subtype
    apply Set.Finite.subset (s := ({1, reflect} : Set _)) (by simp)
    rintro _ ⟨⟨g, b, p, q, rfl⟩, rfl⟩
    cases b <;> simp [glide]
  free_action := by
    rintro g ⟨b,p,q,rfl⟩ x h
    have e₀ := congrFun h 0
    have e₁ := congrFun h 1
    rw [glide_x] at e₀
    rw [glide_y] at e₁
    cases b
    · have hp : (p : ℝ) = 0 := by simpa using e₀
      have hq : (q : ℝ) = 0 := by simpa using e₁
      have hp' : p = 0 := by exact_mod_cast hp
      have hq' : q = 0 := by exact_mod_cast hq
      rw [hp', hq']
      exact glide_one s
    · exact (half_not_int p (by norm_num at e₀; linarith)).elim

def moveGlide (d : ℝ) (g : A 2) : A 2 :=
  MulAut.conj (tr ![0, d]) g

theorem act_move (d : ℝ) (g : A 2) (x : V 2) :
    affAct (moveGlide d g) x = affAct g (x - ![0, d]) + ![0, d] := by
  have hi : (tr (![0, d] : V 2))⁻¹ = tr (-(![0, d] : V 2)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← tr_add, add_neg_cancel]
    rfl
  simp only [moveGlide, MulAut.conj_apply, act_prod, hi, act_tr, sub_eq_add_neg]

theorem move_glide (d s : ℝ) (b : Bool) (p q : ℤ) :
    moveGlide d (glide s b p q) = glide (s + 2*d) b p q := by
  apply act_faithful
  intro x
  rw [act_move]
  ext i
  fin_cases i
  · change affAct _ (x - ![0, d]) (0 : Fin 2) + 0 = affAct _ x 0
    simp [glide_x, Matrix.vecHead]
  · change affAct _ (x - ![0, d]) (1 : Fin 2) + d = affAct _ x 1
    rw [glide_y, glide_y]
    change (if b then -(x 1 - d) else x 1 - d) + q + (if b then s else 0) + d =
      (if b then -x 1 else x 1) + q + (if b then s + 2*d else 0)
    cases b <;> simp <;> ring

theorem orbit_exact {n} (G : BieberbachGroup n) {x y : V n}
    (h : flatProj G x = flatProj G y) : FlatRel G x y := by
  let S : Setoid (V n) := ⟨FlatRel G,
    ⟨fun x => ⟨affOne n, G.one_mem, act_one x⟩,
      by
        rintro x y ⟨g,hg,rfl⟩
        refine ⟨affInv g, G.inv_mem hg, ?_⟩
        let a : A n := g
        have e := (act_prod a⁻¹ a x).symm
        rw [inv_mul_cancel, act_id] at e
        exact e,
      by
        rintro x y z ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
        exact ⟨affMul h g, G.mul_mem hh hg, act_mul h g x⟩⟩⟩
  exact @Quotient.exact _ S _ _ h

theorem klein_example :
    ∃ (G H : BieberbachGroup 2) (f : G.carrier → H.carrier),
      IsGroupHom G H f ∧ Function.Bijective f ∧
      (∀ v, (f ⟨intTrans v, G.contains_lattice v⟩).1 = intTrans v) ∧
      ¬ ∃ That : FlatManifold G → FlatManifold H,
          ∀ t : Torus 2, That (coverProj G t) = coverProj H t := by
  let G := klein 0
  let H := klein (1/2)
  have he (b : Bool) (p q : ℤ) :
      moveGlide (1/4) (glide 0 b p q) = glide (1/2) b p q := by
    rw [move_glide]
    norm_num
  let f : G.carrier → H.carrier := fun g => ⟨moveGlide (1/4) g.val, by
    obtain ⟨b,p,q,h⟩ := g.property
    exact ⟨b,p,q, by rw [h, he]⟩⟩
  refine ⟨G, H, f, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    change moveGlide (1/4) (⟨a.val, a.property⟩ * ⟨b.val, b.property⟩ : subgroup G).val =
      moveGlide (1/4) a.val * moveGlide (1/4) b.val
    exact (MulAut.conj (tr (![0, 1/4] : V 2))).map_mul
      (show A 2 from a.val) (show A 2 from b.val)
  · intro a b hab
    apply Subtype.ext
    have e : moveGlide (1/4) a.val = moveGlide (1/4) b.val :=
      congrArg Subtype.val hab
    exact (MulAut.conj (tr (![0, 1/4] : V 2))).injective e
  · rintro ⟨g, b, p, q, rfl⟩
    exact ⟨⟨glide 0 b p q, b, p, q, rfl⟩, Subtype.ext (he b p q)⟩
  · intro v
    change moveGlide (1/4) (intTrans v) = intTrans v
    have ev : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [← ev]
    exact (congrArg (moveGlide (1/4)) (glide_zero 0 (v 0) (v 1)).symm).trans
      ((he false (v 0) (v 1)).trans (glide_zero (1/2) (v 0) (v 1)))
  · rintro ⟨That, h⟩
    let x : V 2 := 0
    let y : V 2 := affAct (glide 0 true 0 0) x
    have hg : flatProj G x = flatProj G y :=
      Quot.sound ⟨glide 0 true 0 0, ⟨true, 0, 0, rfl⟩, rfl⟩
    have hx : That (flatProj G x) = flatProj H x := h (torusProj 2 x)
    have hy : That (flatProj G y) = flatProj H y := h (torusProj 2 y)
    rw [hg, hy] at hx
    obtain ⟨g, ⟨b,p,q,rfl⟩, e⟩ := orbit_exact H hx.symm
    have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    change affAct (glide (1/2) b p q) x 0 = affAct (glide 0 true 0 0) x 0 at e₀
    change affAct (glide (1/2) b p q) x 1 = affAct (glide 0 true 0 0) x 1 at e₁
    rw [glide_x, glide_x] at e₀
    rw [glide_y, glide_y] at e₁
    cases b
    · exact half_not_int (-p) (by norm_num [x] at e₀ ⊢; linarith)
    · exact half_not_int q (by norm_num [x] at e₁; linarith)

end BieberbachProof

open BieberbachProof

theorem OMA.solution : type_of% @OMA.S_mo_315195.main := by
  refine ⟨?_, ?_, ?_, klein_example⟩
  · intro k m G H f hf hs
    let F := hom f hf
    obtain ⟨C,hc⟩ := standard_matrix F hs
    have ht := T_surj F hs C hc
    obtain ⟨d,hd⟩ := shift_exists F C hc
    let S (x : V k) := T C x + d
    have hS : Function.Surjective S := by
      intro y
      obtain ⟨x,hx⟩ := ht (y-d)
      refine ⟨x, ?_⟩
      change T C x + d = y
      rw [hx, sub_add_cancel]
    have hlat (v : Fin k → ℤ) (x : V k) :
        S (affAct (intTrans v) x) = affAct (intTrans (C.mulVec v)) (S x) := by
      have e := hd (lat G v) x
      rw [hc] at e
      exact e
    let Stilde : Torus k → Torus m :=
      Quot.lift (fun x => torusProj m (S x)) (by
        rintro x y ⟨v,rfl⟩
        exact Quot.sound ⟨C.mulVec v, (hlat v x).symm⟩)
    let Shat : FlatManifold G → FlatManifold H :=
      Quot.lift (fun x => flatProj H (S x)) (by
        rintro x y ⟨g,hg,rfl⟩
        exact Quot.sound ⟨(f ⟨g,hg⟩).val, (f ⟨g,hg⟩).property, (hd ⟨g,hg⟩ x).symm⟩)
    refine ⟨C, fun v => congrArg Subtype.val (hc v), lat_eq_of_val F C hc,
      intertwines F C hc, ht, dim_le F hs, d, Stilde, Shat, hd, hS, ?_, ?_, ?_, ?_⟩
    · intro t
      induction t using Quot.ind with
      | mk y =>
        obtain ⟨x,rfl⟩ := hS y
        exact ⟨torusProj k x, rfl⟩
    · intro t
      induction t using Quot.ind with
      | mk y =>
        obtain ⟨x,rfl⟩ := hS y
        exact ⟨flatProj G x, rfl⟩
    · intro x
      rfl
    · intro t
      induction t using Quot.ind with
      | mk x => rfl
  · intro k m G H f hf hs
    let F := hom f hf
    exact ⟨fun h => ⟨equiv_inj h F hs, hs⟩, reverse_dim F⟩
  · intro k G H f hf hs
    exact conjugation (hom f hf) hs
