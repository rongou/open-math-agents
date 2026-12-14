import OMAStatements.S_mo_163364

-- Crux: For every finite group H, let K be the permutation group of Option H → H
-- and let e : H →* K send h to left translation by the tuple supported at none.
-- For every unital complex C⋆-algebra B, every u : K →* unitary B, and every
-- proper two-sided ideal I of B, the sum ∑ h : H, (u (e h) : B) is outside I.

noncomputable section

namespace Mo163364

open CategoryTheory

def reg {H : Type*} [Group H] : H →* Equiv.Perm H where
  toFun := Equiv.mulLeft
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

theorem reg_inj {H : Type*} [Group H] : Function.Injective (reg (H := H)) := by
  intro x y h
  simpa [reg] using congrArg (fun p : Equiv.Perm H => p 1) h

def coord {H : Type*} [Group H] (i : Option H) :
    H →* Equiv.Perm (Option H → H) := by
  classical
  exact reg.comp (MonoidHom.mulSingle (fun _ : Option H => H) i)

theorem coord_inj {H : Type*} [Group H] (i : Option H) :
    Function.Injective (coord (H := H) i) := by
  classical
  intro x y h
  have h' := reg_inj h
  simpa using congrFun h' i

def Stage : ℕ → Type
  | 0 => Equiv.Perm Bool
  | n + 1 => Equiv.Perm (Option (Stage n) → Stage n)

instance stageGroup (n : ℕ) : Group (Stage n) := by
  cases n <;> unfold Stage <;> infer_instance

instance stageFinite (n : ℕ) : Finite (Stage n) := by
  induction n with
  | zero => unfold Stage; infer_instance
  | succ n ih =>
    letI : Finite (Stage n) := ih
    unfold Stage
    infer_instance

def stageMap (n : ℕ) : Stage n →* Stage (n+1) := coord none

abbrev tower : ℕ ⥤ GrpCat :=
  Functor.ofSequence (X := fun n => GrpCat.of (Stage n)) (fun n => GrpCat.ofHom (stageMap n))

abbrev G := GrpCat.FilteredColimits.colimit tower

def incl (n : ℕ) : Stage n →* G :=
  ((GrpCat.FilteredColimits.colimitCocone tower).ι.app n).hom

theorem incl_natural {n m : ℕ} (f : n ⟶ m) (a : Stage n) :
    incl m (tower.map f a) = incl n a := by
  exact ConcreteCategory.congr_hom ((GrpCat.FilteredColimits.colimitCocone tower).ι.naturality f) a

theorem incl_step (n : ℕ) (x : Stage n) : incl (n+1) (stageMap n x) = incl n x := by
  have h := incl_natural (homOfLE (Nat.le_succ n)) x
  rw [show tower.map (homOfLE (Nat.le_succ n)) = GrpCat.ofHom (stageMap n) from
    Functor.ofSequence_map_homOfLE_succ _ _] at h
  exact h

theorem tower_inj {n m : ℕ} (f : n ⟶ m) : Function.Injective (tower.map f) := by
  obtain h : n ≤ m := leOfHom f
  induction m, h using Nat.le_induction with
  | base =>
    have : f = 𝟙 n := Subsingleton.elim _ _
    subst f
    rw [tower.map_id n]
    exact Function.injective_id
  | succ m h ih =>
    have : f = homOfLE h ≫ homOfLE (Nat.le_succ m) := Subsingleton.elim _ _
    rw [this, Functor.map_comp]
    have hs : tower.map (homOfLE (Nat.le_succ m)) = GrpCat.ofHom (stageMap m) :=
      Functor.ofSequence_map_homOfLE_succ _ _
    rw [hs]
    exact (coord_inj none).comp (ih (homOfLE h))

theorem G_covered (g : G) : ∃ n a, incl n a = g := by
  exact (tower ⋙ forget GrpCat).ιColimitType_jointly_surjective g

theorem incl_inj (n : ℕ) : Function.Injective (incl n) := by
  intro a b h
  change (tower ⋙ forget GrpCat).ιColimitType n a =
    (tower ⋙ forget GrpCat).ιColimitType n b at h
  obtain ⟨k, f, he⟩ :=
    (Functor.ιColimitType_eq_iff_of_isFiltered' (tower ⋙ forget GrpCat) a b).mp h
  exact tower_inj f he


open Equiv.Perm

theorem reg_period {H : Type*} [Group H] (a x : H) (n : ℕ) :
    (reg a ^ n) x = x ↔ a ^ n = 1 := by
  rw [← map_pow]
  change a ^ n * x = x ↔ a ^ n = 1
  rw [mul_eq_right]

theorem reg_cycles {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (a : H) (ha : a ≠ 1) :
    (reg a).cycleType = Multiset.replicate (Fintype.card H / orderOf a) (orderOf a) := by
  have hn (x : H) : reg a x ≠ x := by
    simpa using (reg_period a x 1).not.mpr (by simpa using ha)
  have hc (x : H) : ((reg a).cycleOf x).support.card = orderOf a := by
    rw [← (isCycle_cycleOf _ (hn x)).orderOf]
    apply Nat.dvd_antisymm
    · simpa [orderOf_injective reg reg_inj] using orderOf_cycleOf_dvd_orderOf (reg a) x
    · apply orderOf_dvd_of_pow_eq_one
      apply (reg_period a x _).mp
      rw [← cycleOf_pow_apply_self, pow_orderOf_eq_one]
      rfl
  have hr : (reg a).cycleType =
      Multiset.replicate (reg a).cycleType.card (orderOf a) := by
    apply Multiset.eq_replicate_of_mem
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hd
    have hpf : p ∈ (reg a).cycleFactorsFinset := hp
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hpf).1.nonempty_support
    rw [(eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hpf x).mpr hx]
    exact hc x
  have hcard : (reg a).cycleType.card * orderOf a = Fintype.card H := by
    have h := sum_cycleType (reg a)
    have hsum := congrArg Multiset.sum hr
    simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsum
    rw [← hsum, h, Finset.eq_univ_of_forall (fun x => mem_support.mpr (hn x)),
      Finset.card_univ]
  rw [← hcard, Nat.mul_div_cancel _ (orderOf_pos a), ← hr]

theorem reg_conj {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (a b : H) (h : orderOf a = orderOf b) : IsConj (reg a) (reg b) := by
  by_cases ha : a = 1
  · subst a
    have hb : b = 1 := orderOf_eq_one_iff.mp (by simpa using h.symm)
    subst b
    exact IsConj.refl _
  · have hb : b ≠ 1 := by
      intro hb
      subst b
      exact ha (orderOf_eq_one_iff.mp (by simpa using h))
    rw [isConj_iff_cycleType_eq, reg_cycles a ha, reg_cycles b hb, h]

theorem coord_conj {H : Type*} [Group H] [Fintype H] (h : H)
    (i j : Option H) (hij : i ≠ j) :
    IsConj ((coord i h)⁻¹ * coord j h) (coord none h) := by
  classical
  let e := fun i : Option H => MonoidHom.mulSingle (fun _ : Option H => H) i
  change IsConj ((reg (e i h))⁻¹ * reg (e j h)) (reg (e none h))
  rw [← map_inv, ← map_mul]
  apply reg_conj
  rw [orderOf_injective (e none) (show Function.Injective (e none) from
    Pi.mulSingle_injective (M := fun _ : Option H => H) none)]
  have period (n : ℕ) : ((e i h)⁻¹ * e j h) ^ n = 1 ↔ h ^ n = 1 := by
    constructor
    · intro hn
      simpa [e, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, hij.symm] using congrFun hn j
    · intro hn
      ext k
      by_cases hk : k = i
      · subst k
        simp only [e, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, MonoidHom.mulSingle_apply,
          Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, mul_one]
        change h⁻¹ ^ n = (1 : H)
        rw [inv_pow, hn, inv_one]
      by_cases hk' : k = j
      · subst k
        simp [e, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, hk, hn]
      · simp [e, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, hk, hk']
  exact Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((period _).mpr (pow_orderOf_eq_one _)))
    (orderOf_dvd_of_pow_eq_one ((period _).mp (pow_orderOf_eq_one _)))


open OMA.S_mo_163364
open scoped BigOperators

theorem idealSum {B X : Type*} [Ring B] {I : Set B} (hi : IsTwoSidedIdeal I)
    (s : Finset X) (f : X → B) (hf : ∀ x ∈ s, f x ∈ I) : (∑ x ∈ s, f x) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hi.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hi.2.1 _ _ (hf a (Finset.mem_insert_self _ _))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

theorem idealNsmul {B : Type*} [Ring B] {I : Set B} (hi : IsTwoSidedIdeal I)
    {x : B} (hx : x ∈ I) (n : ℕ) : n • x ∈ I := by
  rw [nsmul_eq_mul]
  exact (hi.2.2.2 _ _ hx).1

theorem idealNoUnit {B : Type*} [Ring B] {I : Set B} (hi : IsTwoSidedIdeal I)
    (hp : (1 : B) ∉ I) {x : B} (hx : x ∈ I) : ¬ IsUnit x := by
  rintro ⟨v, rfl⟩
  exact hp (by simpa using (hi.2.2.2 (↑v⁻¹) _ hx).1)

set_option maxHeartbeats 1200000 in
theorem finiteAverage {H B : Type*} [Group H] [Fintype H] [CStarAlgebra B]
    (u : Equiv.Perm (Option H → H) →* unitary B) {I : Set B}
    (hi : IsTwoSidedIdeal I) (hp : (1 : B) ∉ I) :
    (∑ h : H, (u (coord none h) : B)) ∉ I := by
  classical
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let K := Equiv.Perm (Option H → H)
  let v : K →* B := (unitary B).subtype.comp u
  have vinv (k : K) : v k⁻¹ = star (v k) := by
    change (↑(u k⁻¹) : B) = star (↑(u k) : B)
    rw [map_inv]
    rfl
  have vcancel (k : K) : v k * v k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  -- Average conjugates to obtain the same value on every conjugacy class.
  let T : B →+ B :=
    { toFun := fun b => ∑ k : K, v k * b * v k⁻¹
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, add_mul, Finset.sum_add_distrib] }
  have Tone : T 1 = Fintype.card K • (1 : B) := by
    change (∑ k : K, v k * 1 * v k⁻¹) = _
    simp [vcancel]
  have Tmem {b : B} (hb : b ∈ I) : T b ∈ I :=
    idealSum hi _ _ fun k _ => (hi.2.2.2 _ _ (hi.2.2.2 _ _ hb).1).2
  have Tconj {a b : K} (h : IsConj a b) : T (v a) = T (v b) := by
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    change (∑ k : K, v k * v a * v k⁻¹) =
      ∑ k : K, v k * v (c * a * c⁻¹) * v k⁻¹
    rw [← Equiv.sum_comp (Equiv.mulRight c) (fun k : K => v k * v a * v k⁻¹)]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_inv_rev, mul_assoc]
  have Tnonneg (a : B) : 0 ≤ T (star a * a) := by
    change 0 ≤ ∑ k : K, v k * (star a * a) * v k⁻¹
    apply Finset.sum_nonneg
    intro k _
    simpa only [star_mul, vinv, star_star, mul_assoc] using
      (star_mul_self_nonneg (a * v k⁻¹))
  let m := Fintype.card H
  let S : H → B := fun h => ∑ i : Option H, v (coord i h)
  let Q : H → B := fun h => T (star (S h) * S h)
  -- The mixed terms in each row are conjugate to the same coordinate element.
  have qeq (h : H) : Q h = (m + 1) • (T 1 + m • T (v (coord none h))) := by
    have hterm (i j : Option H) :
        T (star (v (coord i h)) * v (coord j h)) =
          if i = j then T 1 else T (v (coord none h)) := by
      rw [← vinv, ← map_mul]
      split_ifs with hij
      · subst j
        rw [inv_mul_cancel, map_one]
      · exact Tconj (coord_conj h i j hij)
    have hrow (i : Option H) :
        (∑ j : Option H, T (star (v (coord i h)) * v (coord j h))) =
          T 1 + m • T (v (coord none h)) := by
      simp_rw [hterm]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hh : (∑ j ∈ (Finset.univ : Finset (Option H)).erase i,
          if i = j then T 1 else T (v (coord none h))) =
          ∑ _j ∈ (Finset.univ : Finset (Option H)).erase i, T (v (coord none h)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [(Finset.ne_of_mem_erase hj).symm]
      rw [hh]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_option, Nat.add_sub_cancel]
      exact add_comm _ _
    calc
      Q h = ∑ i : Option H, ∑ j : Option H, T (star (v (coord i h)) * v (coord j h)) := by
        simp only [Q, S, star_sum, Finset.sum_mul, Finset.mul_sum, map_sum]
        exact Finset.sum_comm
      _ = _ := by
        simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_option, m]
  let s := (Finset.univ : Finset H).erase 1
  have hs : s.card + 1 = m := by rw [show s = Finset.univ.erase 1 from rfl, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
  have htotal :
      (m + 1) • T 1 + ∑ h ∈ s, Q h = (m + 1) • (m • T (∑ h : H, v (coord none h))) := by
    simp_rw [qeq]
    rw [← Finset.smul_sum, ← smul_add, Finset.sum_add_distrib, Finset.sum_const,
      ← Finset.smul_sum]
    congr 1
    calc
      _ = (s.card + 1) • T 1 + m • ∑ h ∈ s, T (v (coord none h)) := by
        rw [add_nsmul, one_nsmul]
        abel
      _ = m • T (∑ h : H, v (coord none h)) := by
        rw [hs, ← smul_add, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : H))]
        have h1 : v (coord none (1 : H)) = 1 := by rw [map_one, map_one]
        rw [h1]
        congr 1
        exact add_comm _ _
  intro hmem
  have hmem' : (m + 1) • T 1 + ∑ h ∈ s, Q h ∈ I := by
    rw [htotal]
    exact idealNsmul hi (idealNsmul hi (Tmem hmem) m) (m + 1)
  apply idealNoUnit hi hp hmem'
  apply CStarAlgebra.isUnit_of_le 1 _ isStrictlyPositive_one
  have hn : 0 ≤ ∑ h ∈ s, Q h := Finset.sum_nonneg (fun h _ => Tnonneg (S h))
  have hone : (1 : B) ≤ T 1 := by
    rw [Tone]
    exact le_self_nsmul zero_le_one (Fintype.card_pos (α := K)).ne'
  exact hone.trans ((le_self_nsmul (zero_le_one.trans hone) (by omega : m + 1 ≠ 0)).trans
    (le_add_of_nonneg_right hn))

open scoped ComplexConjugate ENNReal BigOperators

abbrev Hilb (G : Type*) := lp (fun _ : G => ℂ) 2
abbrev Ops (G : Type*) := Hilb G →L[ℂ] Hilb G

def lpMove {G : Type*} (e : Equiv.Perm G) (f : Hilb G) : Hilb G := by
  refine ⟨fun x => f (e x), ?_⟩
  exact memℓp_gen (e.summable_iff.mpr ((lp.memℓp f).summable (by norm_num)))

def lpPerm {G : Type*} (e : Equiv.Perm G) : Hilb G ≃ₗᵢ[ℂ] Hilb G where
  toFun := lpMove e.symm
  invFun := lpMove e
  left_inv f := by ext x; change f (e.symm (e x)) = f x; simp
  right_inv f := by ext x; change f (e (e.symm x)) = f x; simp
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl
  norm_map' f := by
    change ‖lpMove e.symm f‖ = ‖f‖
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact e.symm.tsum_eq (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal)

def regular {G : Type*} [Group G] : G →* unitary (Ops G) where
  toFun g := ⟨(lpPerm (Equiv.mulLeft g) : Ops G), by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
    constructor <;> ext x j
    · change x (g⁻¹ * (g * j)) = x j
      simp
    · change x (g * (g⁻¹ * j)) = x j
      simp⟩
  map_one' := by apply Subtype.ext; ext x j; change x (1⁻¹ * j) = x j; simp
  map_mul' g h := by
    apply Subtype.ext
    ext x j
    change x ((g*h)⁻¹ * j) = x (h⁻¹ * (g⁻¹ * j))
    simp [mul_assoc]

@[simp] theorem regular_apply {G : Type*} [Group G] (g : G) (x : Hilb G) (j : G) :
    (regular g : Ops G) x j = x (g⁻¹ * j) := rfl

abbrev GA (G : Type*) := MonoidAlgebra ℂ G

def groupStar {G : Type*} [Group G] (a : GA G) : GA G :=
  .ofCoeff (Finsupp.domCongr (Equiv.inv G) (a.coeff.mapRange star (star_zero ℂ)))

@[simp] theorem groupStar_coeff {G : Type*} [Group G] (a : GA G) (g : G) :
    (groupStar a).coeff g = star (a.coeff g⁻¹) := by
  simp [groupStar, Finsupp.domCongr_apply]

@[simp] theorem groupStar_add {G : Type*} [Group G] (a b : GA G) :
    groupStar (a + b) = groupStar a + groupStar b := by
  ext g
  simp

@[simp] theorem groupStar_smul {G : Type*} [Group G] (c : ℂ) (a : GA G) :
    groupStar (c • a) = star c • groupStar a := by
  ext g
  simp [smul_eq_mul, mul_comm]

@[simp] theorem groupStar_of {G : Type*} [Group G] (g : G) :
    groupStar (MonoidAlgebra.of ℂ G g) = MonoidAlgebra.of ℂ G g⁻¹ := by
  classical
  ext h
  by_cases hh : h = g⁻¹
  · subst h
    simp [MonoidAlgebra.of_apply]
  · have hh' : h⁻¹ ≠ g := by simpa [inv_eq_iff_eq_inv] using hh
    simp [MonoidAlgebra.of_apply, Finsupp.single_eq_of_ne, hh, hh']

theorem groupStar_mul {G : Type*} [Group G] (a b : GA G) :
    groupStar (a * b) = groupStar b * groupStar a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => simp only [← map_mul, groupStar_of, mul_inv_rev]
    | add x y hx hy => simp only [mul_add, add_mul, groupStar_add, hx, hy]
    | smul c x hx => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, groupStar_smul, hx]
  | add x y hx hy => simp only [mul_add, add_mul, groupStar_add, hx, hy]
  | smul c x hx => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, groupStar_smul, hx]

instance gaStarRing {G : Type*} [Group G] : StarRing (GA G) where
  star := groupStar
  star_involutive a := by ext g; simp
  star_add := groupStar_add
  star_mul := groupStar_mul

instance gaStarModule {G : Type*} [Group G] : StarModule ℂ (GA G) where
  star_smul := groupStar_smul

def unitValues {G B : Type*} [Monoid G] [Monoid B] [StarMul B]
    (u : G →* unitary B) : G →* B := (unitary B).subtype.comp u

theorem unitValues_inv {G B : Type*} [Group G] [Monoid B] [StarMul B]
    (u : G →* unitary B) (g : G) : unitValues u g⁻¹ = star (unitValues u g) := by
  change (↑(u g⁻¹) : B) = star (↑(u g) : B)
  rw [map_inv]
  rfl

def liftUnitary {G B : Type*} [Group G] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (u : G →* unitary B) : GA G →⋆ₐ[ℂ] B where
  toAlgHom := MonoidAlgebra.lift ℂ B G (unitValues u)
  map_star' a := by
    change MonoidAlgebra.lift ℂ B G (unitValues u) (star a) =
      star (MonoidAlgebra.lift ℂ B G (unitValues u) a)
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      change MonoidAlgebra.lift ℂ B G (unitValues u) (groupStar (MonoidAlgebra.of ℂ G g)) = _
      rw [groupStar_of]
      simpa [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single] using unitValues_inv u g
    | add x y hx hy => simp [star_add, map_add, hx, hy]
    | smul c x hx => simp [star_smul, map_smul, hx]

@[simp] theorem lift_of {G B : Type*} [Group G] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (u : G →* unitary B) (g : G) : liftUnitary u (MonoidAlgebra.of ℂ G g) = (u g : B) := by
  change MonoidAlgebra.lift ℂ B G (unitValues u) (MonoidAlgebra.of ℂ G g) = _
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, unitValues]

def delta {G : Type*} (g : G) : Hilb G := by
  classical
  exact lp.single 2 g 1

theorem lift_regular_eval {G : Type*} [Group G] (a : GA G) (g : G) :
    liftUnitary (regular (G := G)) a (delta 1) g = a.coeff g := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    rw [lift_of, regular_apply]
    simp [delta, MonoidAlgebra.of_apply, Finsupp.single_apply, lp.single_apply, Pi.single_apply,
      inv_mul_eq_one, eq_comm]
  | add x y hx hy => simp only [map_add, add_apply, lp.coeFn_add,
      Pi.add_apply, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  | smul c x hx => simp only [map_smul, smul_apply, lp.coeFn_smul,
      Pi.smul_apply, hx, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]

theorem lift_regular_inj {G : Type*} [Group G] :
    Function.Injective (liftUnitary (regular (G := G))) := by
  classical
  intro a b hab
  ext g
  simpa [lift_regular_eval] using
    congrArg (fun f : Ops G => f (delta 1) g) hab


def gaMap {H J : Type*} [Group H] [Group J] (f : H →* J) : GA H →ₐ[ℂ] GA J :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ f

@[simp] theorem gaMap_of {H J : Type*} [Group H] [Group J] (f : H →* J) (h : H) :
    gaMap f (MonoidAlgebra.of ℂ H h) = MonoidAlgebra.of ℂ J (f h) := by
  change MonoidAlgebra.mapDomain f (MonoidAlgebra.single h 1) = _
  simp [MonoidAlgebra.of_apply]

theorem lift_domain {H J B : Type*} [Group H] [Group J] [Ring B] [Algebra ℂ B]
    [StarRing B] [StarModule ℂ B] (u : J →* unitary B) (f : H →* J) (a : GA H) :
    liftUnitary u (gaMap f a) = liftUnitary (u.comp f) a := by
  induction a using MonoidAlgebra.induction_on with
  | of h => rw [gaMap_of, lift_of, lift_of]; rfl
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]

def up {n m : ℕ} (h : n ≤ m) : Stage n →* Stage m := (tower.map (homOfLE h)).hom

theorem gaUp {n m : ℕ} (h : n ≤ m) (x : GA (Stage n)) :
    gaMap (incl m) (gaMap (up h) x) = gaMap (incl n) x := by
  have he : (incl m).comp (up h) = incl n := MonoidHom.ext (incl_natural (homOfLE h))
  have hh : gaMap ((incl m).comp (up h)) = (gaMap (incl m)).comp (gaMap (up h)) :=
    MonoidAlgebra.mapDomainAlgHom_comp (up h) (incl m)
  change ((gaMap (incl m)).comp (gaMap (up h))) x = _
  rw [← hh, he]

theorem ga_covered (x : GA G) : ∃ (n : ℕ) (a : GA (Stage n)), gaMap (incl n) a = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨n, a, rfl⟩ := G_covered g
    exact ⟨n, MonoidAlgebra.of ℂ (Stage n) a, gaMap_of _ _⟩
  | add x y hx hy =>
    obtain ⟨n, a, rfl⟩ := hx
    obtain ⟨m, b, rfl⟩ := hy
    refine ⟨max n m, gaMap (up (le_max_left _ _)) a + gaMap (up (le_max_right _ _)) b, ?_⟩
    rw [map_add, gaUp, gaUp]
  | smul r x hx =>
    obtain ⟨n, a, rfl⟩ := hx
    exact ⟨n, r • a, map_smul _ _ _⟩

def regularLift : GA G →⋆ₐ[ℂ] Ops G := liftUnitary regular
abbrev DenseAlg : StarSubalgebra ℂ (Ops G) := regularLift.range
abbrev FullAlg : StarSubalgebra ℂ (Ops G) := DenseAlg.topologicalClosure

instance fullCStar : CStarAlgebra FullAlg := by
  letI : IsClosed (FullAlg : Set (Ops G)) := DenseAlg.isClosed_topologicalClosure
  exact StarSubalgebra.cstarAlgebra FullAlg

def inclDense : DenseAlg →⋆ₐ[ℂ] FullAlg :=
  StarSubalgebra.inclusion DenseAlg.le_topologicalClosure

def fromGA : GA G →⋆ₐ[ℂ] FullAlg := inclDense.comp regularLift.rangeRestrict

theorem inclDense_dense : DenseRange inclDense := by
  change DenseRange (Set.inclusion DenseAlg.le_topologicalClosure)
  exact (denseRange_inclusion_iff _).mpr subset_rfl

theorem fromGA_dense : DenseRange fromGA := by
  have hs : Function.Surjective regularLift.rangeRestrict := fun ⟨_, x, hx⟩ =>
    ⟨x, Subtype.ext hx⟩
  intro a
  have ha := inclDense_dense a
  apply closure_mono _ ha
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hs x
  exact ⟨y, rfl⟩

def gaEquiv : GA G ≃⋆ₐ[ℂ] DenseAlg :=
  StarAlgEquiv.ofInjective regularLift lift_regular_inj

def onDense {B : Type*} [CStarAlgebra B] (u : G →* unitary B) : DenseAlg →⋆ₐ[ℂ] B :=
  (liftUnitary u).comp gaEquiv.symm.toStarAlgHom

@[simp] theorem onDense_range {B : Type*} [CStarAlgebra B] (u : G →* unitary B) (x : GA G) :
    onDense u (regularLift.rangeRestrict x) = liftUnitary u x :=
  congrArg (liftUnitary u) (gaEquiv.symm_apply_apply x)

theorem onDense_bound {B : Type*} [CStarAlgebra B] (u : G →* unitary B) (x : DenseAlg) :
    ‖onDense u x‖ ≤ ‖x‖ := by
  obtain ⟨a, rfl⟩ := gaEquiv.surjective x
  change ‖onDense u (regularLift.rangeRestrict a)‖ ≤ ‖regularLift a‖
  obtain ⟨n, b, rfl⟩ := ga_covered a
  rw [onDense_range, lift_domain]
  change ‖liftUnitary (u.comp (incl n)) b‖ ≤ ‖liftUnitary regular (gaMap (incl n) b)‖
  rw [lift_domain]
  -- The range on a finite stage is closed, so it has a C⋆-algebra norm.
  let v := liftUnitary (regular.comp (incl n))
  have hv : Function.Injective v := by
    have hm : Function.Injective (gaMap (incl n)) := MonoidAlgebra.mapDomain_injective (incl_inj n)
    intro x y h
    exact hm (lift_regular_inj (by simpa only [lift_domain] using h))
  let e := StarAlgEquiv.ofInjective v hv
  letI : Module.Finite ℂ (GA (Stage n)) :=
    Module.Finite.of_surjective (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap
      (MonoidAlgebra.coeffLinearEquiv ℂ).symm.surjective
  letI : Module.Finite ℂ v.range :=
    Module.Finite.of_surjective v.rangeRestrict.toAlgHom.toLinearMap
      (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  letI : IsClosed (v.range : Set (Ops G)) :=
    v.range.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  letI : CStarAlgebra v.range := StarSubalgebra.cstarAlgebra v.range
  let w := (liftUnitary (u.comp (incl n))).comp e.symm.toStarAlgHom
  have h := NonUnitalStarAlgHom.norm_apply_le w (e b)
  change ‖liftUnitary (u.comp (incl n)) (e.symm (e b))‖ ≤ ‖v b‖ at h
  simpa only [e.symm_apply_apply] using h

def inclCLM : DenseAlg →L[ℂ] FullAlg :=
  inclDense.toAlgHom.toLinearMap.mkContinuous 1 (by intro x; change ‖x‖ ≤ 1 * ‖x‖; simp)

theorem inclCLM_isometry : Isometry inclCLM := fun _ _ => rfl

def extendCLM {B : Type*} [CStarAlgebra B] (u : G →* unitary B) : FullAlg →L[ℂ] B :=
  ((onDense u).toAlgHom.toLinearMap.mkContinuous 1 (by intro x; change ‖onDense u x‖ ≤ 1 * ‖x‖; rw [one_mul]; exact onDense_bound u x)).extend inclCLM

theorem extendCLM_eq {B : Type*} [CStarAlgebra B] (u : G →* unitary B) (x : DenseAlg) :
    extendCLM u (inclDense x) = onDense u x := by
  exact ContinuousLinearMap.extend_eq _ inclDense_dense inclCLM_isometry.isUniformInducing x

def extendRep {B : Type*} [CStarAlgebra B] (u : G →* unitary B) : FullAlg →⋆ₐ[ℂ] B where
  toFun := extendCLM u
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by simpa only [map_one] using extendCLM_eq u 1
  map_mul' a b := by
    refine inclDense_dense.induction_on₂ (p := fun a b => extendCLM u (a*b) =
      extendCLM u a * extendCLM u b) ?_ ?_ a b
    · exact isClosed_eq ((extendCLM u).continuous.comp (continuous_fst.mul continuous_snd))
        (((extendCLM u).continuous.comp continuous_fst).mul
          ((extendCLM u).continuous.comp continuous_snd))
    · intro x y
      rw [← map_mul, extendCLM_eq, extendCLM_eq, extendCLM_eq, map_mul]
  commutes' r := by
    have h := extendCLM_eq u (algebraMap ℂ DenseAlg r)
    have h₁ : inclDense (algebraMap ℂ DenseAlg r) = algebraMap ℂ FullAlg r := inclDense.commutes r
    have h₂ : onDense u (algebraMap ℂ DenseAlg r) = algebraMap ℂ B r := (onDense u).commutes r
    exact (congrArg (extendCLM u) h₁).symm.trans (h.trans h₂)
  map_star' a := by
    refine inclDense_dense.induction_on (p := fun a => extendCLM u (star a) =
      star (extendCLM u a)) a ?_ ?_
    · exact isClosed_eq ((extendCLM u).continuous.comp continuous_star)
        (continuous_star.comp (extendCLM u).continuous)
    · intro x
      rw [← map_star, extendCLM_eq, extendCLM_eq, map_star]

@[simp] theorem extendRep_ga {B : Type*} [CStarAlgebra B] (u : G →* unitary B) (a : GA G) :
    extendRep u (fromGA a) = liftUnitary u a := by
  change extendCLM u (inclDense (regularLift.rangeRestrict a)) = _
  rw [extendCLM_eq, onDense_range]

def gaUnitary : G →* unitary (GA G) where
  toFun g := ⟨MonoidAlgebra.of ℂ G g, by
    rw [Unitary.mem_iff]
    change groupStar (MonoidAlgebra.of ℂ G g) * _ = _ ∧
      _ * groupStar (MonoidAlgebra.of ℂ G g) = _
    simp only [groupStar_of, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, and_self]⟩
  map_one' := Subtype.ext (map_one (MonoidAlgebra.of ℂ G))
  map_mul' x y := Subtype.ext (map_mul (MonoidAlgebra.of ℂ G) x y)

def fullGen : G →* unitary FullAlg :=
  (Unitary.map (StarMonoidHom.ofClass fromGA)).toMonoidHom.comp gaUnitary

@[simp] theorem fullGen_eq (g : G) : (fullGen g : FullAlg) = fromGA (MonoidAlgebra.of ℂ G g) := rfl

theorem full_universal : IsFullGroupCStarAlgebra G FullAlg fullGen := by
  intro B _ _ _ _ _ _ u
  letI : CStarAlgebra B := {}
  refine ⟨extendRep u, fun g => by rw [fullGen_eq, extendRep_ga, lift_of], fun f hf => ?_⟩
  ext a
  refine fromGA_dense.induction_on (p := fun a => f a = extendRep u a) a
    (isClosed_eq ?_ ?_) ?_
  · exact AddMonoidHomClass.continuous_of_bound f 1 (by
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le f)
  · exact (extendCLM u).continuous
  · intro x
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [extendRep_ga, lift_of, ← fullGen_eq]; exact hf g
    | add x y hx hy => simp [hx, hy]
    | smul r x hx => simp [hx]


def aug : FullAlg →⋆ₐ[ℂ] ℂ := extendRep (1 : G →* unitary ℂ)

@[simp] theorem aug_gen (g : G) : aug (fullGen g : FullAlg) = 1 := by
  rw [aug, fullGen_eq, extendRep_ga, lift_of]
  rfl

theorem fromGA_inj : Function.Injective fromGA := by
  intro x y h
  apply lift_regular_inj
  exact congrArg (fun a : FullAlg => (a : Ops G)) h

instance fullNontrivial : Nontrivial FullAlg :=
  ⟨⟨0, 1, by intro h; have h' := congrArg aug h; simpa using h'⟩⟩

theorem aug_kernel_nonzero : ∃ x : FullAlg, x ≠ 0 ∧ aug x = 0 := by
  let b : Stage 0 := Equiv.swap false true
  have hb : b ≠ 1 := by
    intro he
    have h := congrArg (fun e : Equiv.Perm Bool => e false) he
    change (Equiv.swap false true) false = false at h
    simp at h
  have hg : incl 0 b ≠ 1 := by
    intro h
    exact hb (incl_inj 0 (by simpa using h))
  refine ⟨(fullGen (incl 0 b) : FullAlg) - 1, ?_, ?_⟩
  swap
  · rw [map_sub, map_one, aug_gen, sub_self]
  intro h
  apply hg
  apply MonoidAlgebra.of_injective (R := ℂ)
  apply fromGA_inj
  simpa only [map_one, fullGen_eq] using sub_eq_zero.mp h

theorem aug_kernel_ideal : IsTwoSidedIdeal {x : FullAlg | aug x = 0} := by
  refine ⟨map_zero _, ?_, ?_, ?_⟩
  · intro x y hx hy
    change aug x = 0 at hx
    change aug y = 0 at hy
    change aug (x+y) = 0
    simp [hx, hy]
  · intro x hx
    change aug x = 0 at hx
    change aug (-x) = 0
    simp [hx]
  · intro a x hx
    change aug x = 0 at hx
    change aug (a*x) = 0 ∧ aug (x*a) = 0
    simp [hx]

set_option maxHeartbeats 1000000 in
theorem proper_in_aug {I : Set FullAlg} (hi : IsTwoSidedIdeal I) (hp : (1 : FullAlg) ∉ I) :
    I ⊆ {x | aug x = 0} := by
  classical
  intro x hx
  change aug x = 0
  by_contra hn
  let y := (aug x)⁻¹ • x
  have hy : y ∈ I := by
    rw [show y = algebraMap ℂ FullAlg ((aug x)⁻¹) * x from Algebra.smul_def _ _]
    exact (hi.2.2.2 _ _ hx).1
  have hay : aug y = 1 := by simp [y, smul_eq_mul, hn]
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (fromGA_dense y) (1/3) (by norm_num)
  rw [dist_eq_norm] at hz
  obtain ⟨n, a, rfl⟩ := ga_covered z
  let b := fromGA (gaMap (incl n) a)
  letI : Fintype (Stage n) := Fintype.ofFinite _
  let v := (unitValues fullGen).comp (incl n)
  let P : FullAlg := ∑ h : Stage n, v h
  let c : ℂ := Fintype.card (Stage n)
  have hc : c ≠ 0 := by
    have hc0 : 0 < Fintype.card (Stage n) := Fintype.card_pos
    change ((Fintype.card (Stage n) : ℕ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt hc0)
  let p : FullAlg := c⁻¹ • P
  have Pmul (h : Stage n) : P * v h = P := by
    change (∑ k : Stage n, v k) * v h = _
    rw [Finset.sum_mul]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight h) v
  have pmul (w : GA (Stage n)) :
      p * fromGA (gaMap (incl n) w) = aug (fromGA (gaMap (incl n) w)) • p := by
    induction w using MonoidAlgebra.induction_on with
    | of h =>
      rw [gaMap_of, ← fullGen_eq, aug_gen, one_smul]
      change p * v h = p
      rw [show p = c⁻¹ • P from rfl, Algebra.smul_mul_assoc, Pmul]
    | add r s hr hs => simp only [map_add, mul_add, add_smul, hr, hs]
    | smul r s hs =>
      simp only [map_smul, Algebra.mul_smul_comm, hs, smul_smul, smul_eq_mul]
  have hPN : ‖P‖ ≤ Fintype.card (Stage n) := by
    calc
      ‖P‖ ≤ ∑ h : Stage n, ‖v h‖ := norm_sum_le _ _
      _ = _ := by
        have hnorm (h : Stage n) : ‖v h‖ = 1 := CStarRing.norm_coe_unitary (fullGen (incl n h))
        simp [hnorm]
  have hcn : ‖c‖ = (Fintype.card (Stage n) : ℝ) := by simp [c]
  have hpN : ‖p‖ ≤ 1 := by
    calc
      ‖p‖ = ‖c‖⁻¹ * ‖P‖ := by rw [show p = c⁻¹ • P from rfl, norm_smul, norm_inv]
      _ ≤ ‖c‖⁻¹ * ‖c‖ := by gcongr; rwa [hcn]
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)
  have hPb : p * b = aug b • p := pmul a
  have hdiff : ‖aug b - 1‖ ≤ ‖y - b‖ := by
    rw [← hay, ← map_sub, ← norm_neg (y-b), neg_sub]
    exact NonUnitalStarAlgHom.norm_apply_le aug (b-y)
  have herr : ‖p*y-p‖ < 1 := by
    have he : p*y-p = p*(y-b) + (aug b - 1) • p := by
      rw [mul_sub, sub_smul, one_smul, ← hPb]
      abel
    have hbnd : ‖y-b‖ < 1/3 := hz
    calc
      ‖p*y-p‖ ≤ ‖p*(y-b)‖ + ‖(aug b-1) • p‖ := by rw [he]; exact norm_add_le _ _
      _ ≤ ‖p‖ * ‖y-b‖ + ‖aug b-1‖ * ‖p‖ := by
        rw [norm_smul]
        exact add_le_add_left (norm_mul_le _ _) _
      _ ≤ 1 * ‖y-b‖ + ‖y-b‖ * 1 := by gcongr
      _ < 1 := by linarith
  -- An ideal containing p * y also contains p by a perturbation of the identity.
  let w := p*y-p
  have hw : IsUnit (1+w) := by
    have hnw : ‖-w‖ < 1 := by simpa only [norm_neg, w] using herr
    simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub (-w) hnw).isUnit
  have hpw : p * (1+w) ∈ I := by
    have hpv (h : Stage n) : p * v h = p := by
      change (c⁻¹ • P) * v h = c⁻¹ • P
      rw [Algebra.smul_mul_assoc, Pmul]
    have hp2 : p * p = p := by
      calc
        p * p = c⁻¹ • (p * P) := Algebra.mul_smul_comm _ _ _
        _ = c⁻¹ • (Fintype.card (Stage n) • p) := by
          congr 1
          change p * (∑ h : Stage n, v h) = _
          simp only [Finset.mul_sum, hpv, Finset.sum_const, Finset.card_univ]
        _ = p := by
          rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          change (c⁻¹ * c) • p = p
          rw [inv_mul_cancel₀ hc, one_smul]
    have he : p * (1+w) = p*y := by
      change p * (1 + (p*y-p)) = p*y
      rw [mul_add, mul_sub, mul_one, ← mul_assoc, hp2]
      abel
    rw [he]
    exact (hi.2.2.2 _ _ hy).1
  obtain ⟨q, hq⟩ := hw
  have hpm : p ∈ I := by
    have ht := (hi.2.2.2 (↑q⁻¹) _ hpw).2
    simpa [← hq, mul_assoc] using ht
  have hPmem : P ∈ I := by
    have ht := (hi.2.2.2 (algebraMap ℂ FullAlg c) _ hpm).1
    simpa [p, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc] using ht
  apply finiteAverage (fullGen.comp (incl (n+1))) hi hp
  convert hPmem using 1
  apply Finset.sum_congr rfl
  intro h _
  change (fullGen (incl (n+1) (stageMap n h)) : FullAlg) = (fullGen (incl n h) : FullAlg)
  rw [incl_step]

end Mo163364

open Mo163364

theorem OMA.solution : type_of% @OMA.S_mo_163364.main := by
  refine ⟨G, inferInstance, FullAlg, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fullGen, aug, full_universal,
    aug_gen, aug_kernel_nonzero, ?_⟩
  intro I hI
  exact (hI.2.2 _ aug_kernel_ideal (by simp) (proper_in_aug hI.1 hI.2.1)).symm
