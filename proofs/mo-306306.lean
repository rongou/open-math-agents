import OMAStatements.S_mo_306306

namespace NormCounterexample

-- The base is the ring of dual numbers in characteristic three.

abbrev K := ZMod 3
abbrev R := TrivSqZeroExt K K
abbrev W := R × R
abbrev G := Equiv.Perm K

def eps : R := TrivSqZeroExt.inr 1

lemma eps_sq : eps ^ 2 = 0 := by
  ext <;> simp [eps, pow_two]

lemma eps_ne : eps ≠ 0 := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  change (1 : K) = 0 at h'
  exact one_ne_zero h'

-- The first coordinate is the scalar part. The two copies of W have square-zero
-- product, and the last coordinate is a square-zero ideal acted on through phi.
def S := R × W × W × R

instance : AddCommGroup S := inferInstanceAs (AddCommGroup (R × W × W × R))
instance : Module R S := inferInstanceAs (Module R (R × W × W × R))

def mk (a : R) (w z : W) (b : R) : S := (a, w, z, b)
def coeff (s : S) : R := s.1
def first (s : S) : W := s.2.1
def second (s : S) : W := s.2.2.1
def last (s : S) : R := s.2.2.2
def phi (s : S) : R := coeff s + eps * (first s).1
def oneS : S := mk 1 0 0 0
def mulS (s t : S) : S :=
  mk (coeff s * coeff t) (coeff s • first t + coeff t • first s)
    (coeff s • second t + coeff t • second s)
    (phi s * last t + phi t * last s)

lemma phi_mul (s t : S) : phi (mulS s t) = phi s * phi t := by
  change coeff s * coeff t + eps * (coeff s * (first t).1 + coeff t * (first s).1) =
    phi s * phi t
  unfold phi
  linear_combination -((first s).1 * (first t).1) * eps_sq

lemma eqS {s t : S} (ha : coeff s = coeff t) (hw : first s = first t)
    (hz : second s = second t) (hb : last s = last t) : s = t :=
  Prod.ext ha (Prod.ext hw (Prod.ext hz hb))

instance : CommRing S where
  __ := (inferInstance : AddCommGroup S)
  one := oneS
  mul := mulS
  mul_comm s t := by
    apply eqS
    · exact mul_comm _ _
    · exact add_comm _ _
    · exact add_comm _ _
    · exact add_comm _ _
  mul_assoc s t u := by
    apply eqS
    · exact mul_assoc _ _ _
    · change (coeff s * coeff t) • first u + coeff u •
        (coeff s • first t + coeff t • first s) =
        coeff s • (coeff t • first u + coeff u • first t) +
          (coeff t * coeff u) • first s
      simp only [smul_add, smul_smul]
      rw [mul_comm (coeff u) (coeff s), mul_comm (coeff u) (coeff t), add_assoc]
    · change (coeff s * coeff t) • second u + coeff u •
        (coeff s • second t + coeff t • second s) =
        coeff s • (coeff t • second u + coeff u • second t) +
          (coeff t * coeff u) • second s
      simp only [smul_add, smul_smul]
      rw [mul_comm (coeff u) (coeff s), mul_comm (coeff u) (coeff t), add_assoc]
    · change phi (mulS s t) * last u + phi u * (phi s * last t + phi t * last s) =
        phi s * (phi t * last u + phi u * last t) + phi (mulS t u) * last s
      rw [phi_mul, phi_mul]
      ring
  one_mul s := by
    apply eqS
    · exact one_mul _
    · change (1 : R) • first s + coeff s • (0 : W) = _
      simp
    · change (1 : R) • second s + coeff s • (0 : W) = _
      simp
    · change (1 + eps * 0) * last s + phi s * 0 = _
      simp
  mul_one s := by
    apply eqS
    · exact mul_one _
    · change coeff s • (0 : W) + (1 : R) • first s = _
      simp
    · change coeff s • (0 : W) + (1 : R) • second s = _
      simp
    · change phi s * 0 + (1 + eps * 0) * last s = _
      simp
  zero_mul s := by
    apply eqS
    · exact zero_mul _
    · change (0 : R) • first s + coeff s • (0 : W) = 0
      simp
    · change (0 : R) • second s + coeff s • (0 : W) = 0
      simp
    · change (0 + eps * 0) * last s + phi s * 0 = 0
      simp
  mul_zero s := by
    apply eqS
    · exact mul_zero _
    · change coeff s • (0 : W) + (0 : R) • first s = 0
      simp
    · change coeff s • (0 : W) + (0 : R) • second s = 0
      simp
    · change phi s * 0 + (0 + eps * 0) * last s = 0
      simp
  left_distrib s t u := by
    apply eqS
    · exact mul_add _ _ _
    · change coeff s • (first t + first u) + (coeff t + coeff u) • first s =
        (coeff s • first t + coeff t • first s) + (coeff s • first u + coeff u • first s)
      rw [smul_add, add_smul]
      abel
    · change coeff s • (second t + second u) + (coeff t + coeff u) • second s =
        (coeff s • second t + coeff t • second s) + (coeff s • second u + coeff u • second s)
      rw [smul_add, add_smul]
      abel
    · change phi s * (last t + last u) + (coeff t + coeff u + eps *
        ((first t).1 + (first u).1)) * last s =
        (phi s * last t + phi t * last s) + (phi s * last u + phi u * last s)
      unfold phi
      ring
  right_distrib s t u := by
    apply eqS
    · exact add_mul _ _ _
    · change (coeff s + coeff t) • first u + coeff u • (first s + first t) =
        (coeff s • first u + coeff u • first s) + (coeff t • first u + coeff u • first t)
      rw [smul_add, add_smul]
      abel
    · change (coeff s + coeff t) • second u + coeff u • (second s + second t) =
        (coeff s • second u + coeff u • second s) + (coeff t • second u + coeff u • second t)
      rw [smul_add, add_smul]
      abel
    · change (coeff s + coeff t + eps * ((first s).1 + (first t).1)) * last u + phi u * (last s + last t) =
        (phi s * last u + phi u * last s) + (phi t * last u + phi u * last t)
      unfold phi
      ring

lemma phi_smul (r : R) (s : S) : phi (r • s) = r * phi s := by
  change r * coeff s + eps * (r * (first s).1) = r * phi s
  unfold phi
  ring

instance : Algebra R S := Algebra.ofModule
  (fun r s t => by
    apply eqS
    · exact mul_assoc _ _ _
    · change (r * coeff s) • first t + coeff t • (r • first s) =
        r • (coeff s • first t + coeff t • first s)
      simp only [smul_add, smul_smul]
      rw [mul_comm (coeff t) r]
    · change (r * coeff s) • second t + coeff t • (r • second s) =
        r • (coeff s • second t + coeff t • second s)
      simp only [smul_add, smul_smul]
      rw [mul_comm (coeff t) r]
    · change phi (r • s) * last t + phi t * (r * last s) =
        r * (phi s * last t + phi t * last s)
      rw [phi_smul]
      ring)
  (fun r s t => by
    apply eqS
    · change coeff s * (r * coeff t) = r * (coeff s * coeff t)
      ring
    · change coeff s • (r • first t) + (r * coeff t) • first s =
        r • (coeff s • first t + coeff t • first s)
      simp only [smul_add, smul_smul]
      rw [mul_comm (coeff s) r]
    · change coeff s • (r • second t) + (r * coeff t) • second s =
        r • (coeff s • second t + coeff t • second s)
      simp only [smul_add, smul_smul]
      rw [mul_comm (coeff s) r]
    · change phi s * (r * last t) + phi (r • t) * last s =
        r * (phi s * last t + phi t * last s)
      rw [phi_smul]
      ring)

lemma algebraMap_eq (r : R) : algebraMap R S r = mk r 0 0 0 := by
  apply eqS
  · change r * 1 = r
    simp
  · change r • (0 : W) = 0
    simp
  · change r • (0 : W) = 0
    simp
  · change r * 0 = 0
    simp


-- Permutations of the three elements of K act as affine transformations.
-- The first coordinate of W is invariant as a functional on W.
def slope (g : G) : K := g 1 - g 0
def shift (g : G) : K := g 0

lemma affine : ∀ (g : G) (x : K), g x = slope g * x + shift g := by
  decide

def ar (g : G) : R := algebraMap K R (slope g)
def br (g : G) : R := algebraMap K R (shift g)

lemma br_mul (g h : G) : br (g * h) = ar g * br h + br g := by
  have he : shift (g * h) = slope g * shift h + shift g := affine g (h 0)
  simp only [ar, br, he, map_add, map_mul]

lemma ar_mul (g h : G) : ar (g * h) = ar g * ar h := by
  have he : slope (g * h) = slope g * slope h := by
    change g (h 1) - g (h 0) = slope g * (h 1 - h 0)
    rw [affine g (h 1), affine g (h 0)]
    ring
  simp only [ar, he, map_mul]

lemma ar_one : ar 1 = 1 := by simp [ar, slope]
lemma br_one : br 1 = 0 := by simp [br, shift]

def wact (g : G) (w : W) : W := (w.1, ar g * w.2 + br g * w.1)

lemma wact_zero (g : G) : wact g 0 = 0 := by
  apply Prod.ext
  · rfl
  · change ar g * 0 + br g * 0 = 0
    simp

lemma wact_add (g : G) (v w : W) : wact g (v + w) = wact g v + wact g w := by
  apply Prod.ext
  · rfl
  · change ar g * (v.2 + w.2) + br g * (v.1 + w.1) =
      (ar g * v.2 + br g * v.1) + (ar g * w.2 + br g * w.1)
    ring

lemma wact_smul (g : G) (r : R) (w : W) : wact g (r • w) = r • wact g w := by
  apply Prod.ext
  · rfl
  · change ar g * (r * w.2) + br g * (r * w.1) = r * (ar g * w.2 + br g * w.1)
    ring

lemma wact_one (w : W) : wact 1 w = w := by
  apply Prod.ext
  · rfl
  · change ar 1 * w.2 + br 1 * w.1 = w.2
    simp [ar_one, br_one]

lemma wact_mul (g h : G) (w : W) : wact (g * h) w = wact g (wact h w) := by
  apply Prod.ext
  · rfl
  · change ar (g * h) * w.2 + br (g * h) * w.1 =
      ar g * (ar h * w.2 + br h * w.1) + br g * w.1
    rw [ar_mul, br_mul]
    ring

def act (g : G) (s : S) : S :=
  mk (coeff s) (wact g (first s)) (wact g (second s)) (ar g * last s)

instance : MulSemiringAction G S where
  smul := act
  one_smul s := eqS rfl (wact_one _) (wact_one _) (by
    change ar 1 * last s = last s
    simp [ar_one])
  mul_smul g h s := eqS rfl (wact_mul _ _ _) (wact_mul _ _ _) (by
    change ar (g * h) * last s = ar g * (ar h * last s)
    rw [ar_mul, mul_assoc])
  smul_zero g := eqS rfl (wact_zero _) (wact_zero _) (mul_zero _)
  smul_add g s t := eqS rfl (wact_add _ _ _) (wact_add _ _ _) (mul_add _ _ _)
  smul_one g := eqS rfl (wact_zero _) (wact_zero _) (mul_zero _)
  smul_mul g s t := by
    apply eqS
    · rfl
    · change wact g (coeff s • first t + coeff t • first s) = _
      (rw [wact_add, wact_smul, wact_smul]; rfl)
    · change wact g (coeff s • second t + coeff t • second s) = _
      (rw [wact_add, wact_smul, wact_smul]; rfl)
    · change ar g * (phi s * last t + phi t * last s) =
        phi s * (ar g * last t) + phi t * (ar g * last s)
      ring

-- Translation kills the first coordinate of a fixed vector, and reflection
-- kills the second coordinate and the last coordinate of S.
def translation : G := Equiv.addRight 1
def reflection : G := Equiv.swap 1 2

lemma ar_translation : ar translation = 1 := by
  have h : slope translation = 1 := by decide
  simp [ar, h]

lemma br_translation : br translation = 1 := by
  have h : shift translation = 1 := by decide
  simp [br, h]

lemma ar_reflection : ar reflection = 2 := by
  have h : slope reflection = 2 := by decide
  rw [ar, h]
  simpa only [Nat.cast_ofNat] using (map_natCast (algebraMap K R) 2)

lemma br_reflection : br reflection = 0 := by
  have h : shift reflection = 0 := by decide
  simp [br, h]

lemma eq_zero_of_two_mul_eq {x : R} (h : 2 * x = x) : x = 0 := by
  apply add_left_cancel (a := x)
  simpa only [two_mul, add_zero] using h

lemma wact_fixed (w : W) (h : ∀ g : G, wact g w = w) : w = 0 := by
  have ht := congrArg Prod.snd (h translation)
  change ar translation * w.2 + br translation * w.1 = w.2 at ht
  rw [ar_translation, br_translation, one_mul, one_mul] at ht
  have h1 : w.1 = 0 := add_left_cancel (ht.trans (add_zero w.2).symm)
  have hr := congrArg Prod.snd (h reflection)
  change ar reflection * w.2 + br reflection * w.1 = w.2 at hr
  rw [ar_reflection, br_reflection, zero_mul, add_zero] at hr
  exact Prod.ext h1 (eq_zero_of_two_mul_eq hr)

lemma fixed (s : S) : (∀ g : G, g • s = s) ↔ s ∈ Set.range (algebraMap R S) := by
  constructor
  · intro h
    refine ⟨coeff s, ?_⟩
    rw [algebraMap_eq]
    have hw : first s = 0 := wact_fixed _ (fun g => congrArg first (h g))
    have hz : second s = 0 := wact_fixed _ (fun g => congrArg second (h g))
    have hb := congrArg last (h reflection)
    change ar reflection * last s = last s at hb
    rw [ar_reflection] at hb
    exact eqS rfl hw.symm hz.symm (eq_zero_of_two_mul_eq hb).symm
  · rintro ⟨r, rfl⟩ g
    rw [algebraMap_eq]
    exact eqS rfl (wact_zero g) (wact_zero g) (mul_zero _)

def coeffHom : S →+* R where
  toFun := coeff
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def sample : S := mk 1 (1, 0) 0 0

lemma group_norm : (∏ g : G, g • sample) = algebraMap R S 1 := by
  have hfix (h : G) : h • (∏ g : G, g • sample) = ∏ g : G, g • sample := by
    change (MulSemiringAction.toRingHom G S h) (∏ g : G, g • sample) = _
    simp only [map_prod, MulSemiringAction.toRingHom_apply, ← mul_smul]
    exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
  obtain ⟨r, hr⟩ := (fixed _).mp hfix
  have hc := congrArg coeffHom hr
  have hleft : coeffHom (algebraMap R S r) = r := by
    rw [algebraMap_eq]
    rfl
  rw [hleft, map_prod] at hc
  have ha (g : G) : coeffHom (g • sample) = 1 := rfl
  simp only [ha, Finset.prod_const, one_pow] at hc
  simpa only [hc] using hr.symm

def coordFun (s : S) : Fin 6 → R :=
  ![coeff s, (first s).1, (first s).2, (second s).1, (second s).2, last s]

def coordInv (v : Fin 6 → R) : S := mk (v 0) (v 1, v 2) (v 3, v 4) (v 5)

def coords : S ≃ₗ[R] (Fin 6 → R) where
  toFun := coordFun
  invFun := coordInv
  left_inv s := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' s t := by
    funext i
    fin_cases i <;> rfl
  map_smul' r s := by
    funext i
    fin_cases i <;> rfl

noncomputable def basis : Module.Basis (Fin 6) R S := (Pi.basisFun R (Fin 6)).map coords.symm

instance : Module.Free R S := Module.Free.of_basis basis
instance : Module.Finite R S := Module.Finite.of_basis basis

lemma rank_eq (p : PrimeSpectrum R) : Module.rankAtStalk S p = Fintype.card G := by
  rw [Module.rankAtStalk_eq_finrank_of_free, Fintype.card_perm, ZMod.card,
    Module.finrank_eq_card_basis basis, Fintype.card_fin]
  rfl

-- Multiplication by sample adds the scalar coordinate to the first coordinate
-- of W and scales the last coordinate by 1 + eps.
lemma mul_sample_coords (v : Fin 6 → R) :
    coordFun (sample * coordInv v) =
      ![v 0, v 1 + v 0, v 2, v 3, v 4, (1 + eps) * v 5] := by
  funext i
  fin_cases i
  · change (1 : R) * v 0 = v 0
    simp
  · change (1 : R) * v 1 + v 0 * 1 = v 1 + v 0
    simp
  · change (1 : R) * v 2 + v 0 * 0 = v 2
    simp
  · change (1 : R) * v 3 + v 0 * 0 = v 3
    simp
  · change (1 : R) * v 4 + v 0 * 0 = v 4
    simp
  · change (1 + eps * 1) * v 5 + phi (coordInv v) * 0 = (1 + eps) * v 5
    simp

noncomputable def mulMatrix : Matrix (Fin 6) (Fin 6) R :=
  LinearMap.toMatrix basis basis (LinearMap.mulLeft R sample)

lemma mulMatrix_entry (i j : Fin 6) :
    let v : Fin 6 → R := Pi.single j 1
    mulMatrix i j = (![v 0, v 1 + v 0, v 2, v 3, v 4, (1 + eps) * v 5] : Fin 6 → R) i := by
  dsimp only
  unfold mulMatrix
  rw [LinearMap.toMatrix_apply]
  simp only [basis, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Pi.basisFun_repr, Pi.basisFun_apply]
  change coordFun (sample * coordInv (Pi.single j 1)) i = _
  rw [mul_sample_coords]

lemma mulMatrix_triangular : mulMatrix.IsLowerTriangular := by
  intro i j hij
  rw [mulMatrix_entry]
  change i < j at hij
  fin_cases i <;> fin_cases j <;> (try norm_num at hij) <;> simp

lemma det_sample : LinearMap.det (LinearMap.mulLeft R sample) = 1 + eps := by
  rw [← LinearMap.det_toMatrix basis]
  change mulMatrix.det = _
  rw [Matrix.det_of_isLowerTriangular _ mulMatrix_triangular]
  have hdiag (i : Fin 6) :
      mulMatrix i i = if i = 5 then 1 + eps else 1 := by
    rw [mulMatrix_entry]
    fin_cases i <;> simp
  simp [hdiag]

lemma ordinary_norm : OMA.S_mo_306306.IsOrdinaryNorm R S sample (1 + eps) := by
  refine ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [LinearMap.det_prodMap, det_sample, LinearMap.det_id, mul_one]

lemma alg_injective : Function.Injective (algebraMap R S) := by
  intro a b h
  rw [algebraMap_eq, algebraMap_eq] at h
  exact congrArg coeff h

end NormCounterexample

open NormCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306306.main) := by
  intro h
  have he := h R S G alg_injective fixed (inferInstance : Module.Finite R S)
    Module.Projective.of_free rank_eq sample (1 + eps) ordinary_norm
  rw [group_norm] at he
  have hh := alg_injective he
  exact eps_ne (add_left_cancel (hh.trans (add_zero (1 : R)).symm))
