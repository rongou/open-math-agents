import OMAStatements.S_mo_409985

/- Crux. For every natural n, every complex module V with an additive
commutative group structure, every CartanRealization D of rank n on V,
every w in (coxeterMatrix D.A).Group, and every i : Fin n, if the Coxeter
length of w times the simple generator i exceeds the length of w, then
the image of root i under the homomorphism sending every simple generator
to its simpleReflection D is a nonnegative integer combination of the
simple roots of D. -/

namespace OMA.Mo409985

open OMA.S_mo_409985

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

private abbrev sys (D : CartanRealization n V) := (coxeterMatrix D.A).toCoxeterSystem

private theorem refl_apply (D : CartanRealization n V) (i : Fin n) (x : V) :
    simpleReflection D i x = x - D.coroot i x • D.root i :=
  Module.reflection_apply x _

private theorem refl_self (D : CartanRealization n V) (i : Fin n) :
    simpleReflection D i (D.root i) = -D.root i :=
  Module.reflection_apply_self _

private theorem refl_inv (D : CartanRealization n V) (i : Fin n) :
    (simpleReflection D i)⁻¹ = simpleReflection D i :=
  Module.reflection_inv _

private def rankVec (D : CartanRealization n V) (i j : Fin n) (x y : ℤ) : V :=
  (x : ℂ) • D.root i + (y : ℂ) • D.root j

private theorem rank_reflect_first (D : CartanRealization n V) (i j : Fin n)
    (x y : ℤ) :
    simpleReflection D i (rankVec D i j x y) =
      rankVec D i j (-D.A i j * y - x) y := by
  simp only [rankVec, refl_apply, map_add, map_smul, D.pairing, D.diagonal, smul_eq_mul]
  push_cast
  module

private theorem rank_reflect_second (D : CartanRealization n V) (i j : Fin n)
    (x y : ℤ) :
    simpleReflection D j (rankVec D i j x y) =
      rankVec D i j x (-D.A j i * x - y) := by
  simpa only [rankVec, add_comm] using rank_reflect_first D j i y x

private def rankCoeff (p : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 =>
    let q := rankCoeff p m
    ((p - 1) * q.1 - p * q.2, q.1 - q.2)

private theorem rank_pow (D : CartanRealization n V) (i j : Fin n) (m : ℕ) :
    let q := rankCoeff (D.A i j * D.A j i) m
    ((simpleReflection D i * simpleReflection D j) ^ m) (D.root i) =
      rankVec D i j q.1 (-D.A j i * q.2) := by
  induction m with
  | zero => simp [rankCoeff, rankVec]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [pow_succ', LinearEquiv.mul_apply, ih, LinearEquiv.mul_apply,
      rank_reflect_second, rank_reflect_first]
    simp only [rankCoeff]
    congr 1 <;> ring

private theorem rank_coeff_infinite (p : ℤ) (hp : 4 ≤ p) (m : ℕ) :
    0 ≤ (rankCoeff p m).2 ∧ 2 * (rankCoeff p m).2 ≤ (rankCoeff p m).1 := by
  induction m with
  | zero => norm_num [rankCoeff]
  | succ m ih =>
    rcases ih with ⟨hy, hxy⟩
    have hdiff : 0 ≤ (rankCoeff p m).1 - (rankCoeff p m).2 := by omega
    simp only [rankCoeff]
    refine ⟨hdiff, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hdiff]

private def rankAltCoeff (p : ℤ) (k : ℕ) : ℤ × ℤ :=
  let q := rankCoeff p (k / 2)
  (q.1, if Even k then q.2 else q.1 - q.2)

private theorem exponent_cases (D : CartanRealization n V) (i j : Fin n) (hij : i ≠ j) :
    let p := D.A i j * D.A j i
    let m := coxeterMatrix D.A i j
    (p = 0 ∧ m = 2) ∨ (p = 1 ∧ m = 3) ∨ (p = 2 ∧ m = 4) ∨
      (p = 3 ∧ m = 6) ∨ (4 ≤ p ∧ m = 0) := by
  dsimp only
  change _ ∨ _ ∨ _ ∨ _ ∨ (4 ≤ D.A i j * D.A j i ∧ coxeterExponent D.A i j = 0)
  have hp : 0 ≤ D.A i j * D.A j i :=
    mul_nonneg_of_nonpos_of_nonpos (D.offDiagonal i j hij) (D.offDiagonal j i hij.symm)
  by_cases h : 4 ≤ D.A i j * D.A j i
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ?_⟩)))
    unfold coxeterExponent
    rw [if_neg hij]
    split <;> omega
  · have hlt : D.A i j * D.A j i < 4 := by omega
    interval_cases heq : D.A i j * D.A j i <;>
      simpa [heq, coxeterExponent, coxeterMatrix, hij]

private theorem rank_alt_nonneg {p : ℤ} {m k : ℕ}
    (hcase : (p = 0 ∧ m = 2) ∨ (p = 1 ∧ m = 3) ∨ (p = 2 ∧ m = 4) ∨
      (p = 3 ∧ m = 6) ∨ (4 ≤ p ∧ m = 0))
    (hk : m = 0 ∨ k < m) :
    0 ≤ (rankAltCoeff p k).1 ∧ 0 ≤ (rankAltCoeff p k).2 := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, rfl⟩
  all_goals try
    have hk' := hk.resolve_left (by decide)
    interval_cases k <;> norm_num [rankAltCoeff, rankCoeff, Nat.even_iff]
  obtain ⟨hy, hxy⟩ := rank_coeff_infinite p hp (k / 2)
  by_cases he : Even k <;> simp only [rankAltCoeff, he, if_true, if_false] <;> omega

private theorem rank_pow_fixed_first (D : CartanRealization n V) (i j : Fin n)
    (hij : i ≠ j) (hm : coxeterMatrix D.A i j ≠ 0) :
    ((simpleReflection D i * simpleReflection D j) ^ coxeterMatrix D.A i j)
      (D.root i) = D.root i := by
  rw [rank_pow]
  rcases exponent_cases D i j hij with
    ⟨hp, hm'⟩ | ⟨hp, hm'⟩ | ⟨hp, hm'⟩ | ⟨hp, hm'⟩ | ⟨_, hm'⟩
  · have hz : D.A j i = 0 := (mul_eq_zero.mp hp).elim (D.zeroSymmetric i j) id
    norm_num [hp, hm', hz, rankVec, rankCoeff]
  · norm_num [hp, hm', rankVec, rankCoeff]
  · norm_num [hp, hm', rankVec, rankCoeff]
  · norm_num [hp, hm', rankVec, rankCoeff]
  · exact (hm hm').elim

private theorem coxeter_relations (D : CartanRealization n V) :
    (coxeterMatrix D.A).IsLiftable (simpleReflection D) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [(coxeterMatrix D.A).diagonal, pow_one]
    simpa only [refl_inv] using inv_mul_cancel (simpleReflection D i)
  by_cases hm : coxeterMatrix D.A i j = 0
  · rw [hm, pow_zero]
  let F := (simpleReflection D i * simpleReflection D j) ^ coxeterMatrix D.A i j
  have hri : F (D.root i) = D.root i := rank_pow_fixed_first D i j hij hm
  have hsymm := (coxeterMatrix D.A).symmetric i j
  have hswap := rank_pow_fixed_first D j i (Ne.symm hij) (by rwa [← hsymm])
  have hinv :
      (simpleReflection D j * simpleReflection D i) ^ coxeterMatrix D.A i j = F⁻¹ := by
    dsimp only [F]
    rw [← inv_pow, mul_inv_rev, refl_inv, refl_inv]
  rw [← hsymm, hinv] at hswap
  have hrj : F (D.root j) = D.root j := by
    calc
      F (D.root j) = F (F⁻¹ (D.root j)) := congrArg F hswap.symm
      _ = D.root j := by rw [← LinearEquiv.mul_apply, mul_inv_cancel] <;> rfl
  have hp : D.A i j * D.A j i ≠ 4 := by
    rcases exponent_cases D i j hij with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    all_goals omega
  let t : ℂ := 4 - (D.A i j : ℂ) * (D.A j i : ℂ)
  have ht : t ≠ 0 := by
    intro h
    apply hp
    have he : ((D.A i j * D.A j i : ℤ) : ℂ) = 4 := by
      push_cast
      exact (sub_eq_zero.mp h).symm
    exact_mod_cast he
  apply LinearEquiv.ext
  intro x
  change F x = x
  let ci := 2 * D.coroot i x - (D.A i j : ℂ) * D.coroot j x
  let cj := 2 * D.coroot j x - (D.A j i : ℂ) * D.coroot i x
  let z := t • x - ci • D.root i - cj • D.root j
  have hzi : D.coroot i z = 0 := by
    simp only [z, t, ci, cj, map_sub, map_smul, smul_eq_mul, D.pairing, D.diagonal]
    push_cast
    ring
  have hzj : D.coroot j z = 0 := by
    simp only [z, t, ci, cj, map_sub, map_smul, smul_eq_mul, D.pairing, D.diagonal]
    push_cast
    ring
  have hfix : (simpleReflection D i * simpleReflection D j) z = z := by
    rw [LinearEquiv.mul_apply, refl_apply D j, hzj, zero_smul, sub_zero,
      refl_apply D i, hzi, zero_smul, sub_zero]
  have hpow (m : ℕ) : ((simpleReflection D i * simpleReflection D j) ^ m) z = z := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hfix]
  have he := hpow (coxeterMatrix D.A i j)
  change F (t • x - ci • D.root i - cj • D.root j) =
      t • x - ci • D.root i - cj • D.root j at he
  rw [map_sub, map_sub, map_smul, map_smul, map_smul, hri, hrj] at he
  apply smul_right_injective V ht
  simpa only [sub_add_cancel] using
    congrArg (fun v : V => v + cj • D.root j + ci • D.root i) he

private def representation (D : CartanRealization n V) :
    (coxeterMatrix D.A).Group →* (V ≃ₗ[ℂ] V) :=
  (sys D).lift ⟨simpleReflection D, coxeter_relations D⟩

private theorem representation_simple (D : CartanRealization n V) (i : Fin n) :
    representation D ((sys D).simple i) = simpleReflection D i :=
  (sys D).lift_apply_simple (coxeter_relations D) i

private theorem alternating_positive (D : CartanRealization n V) (i j : Fin n)
    (hij : i ≠ j) (k : ℕ)
    (hk : coxeterMatrix D.A i j = 0 ∨ k < coxeterMatrix D.A i j) :
    ∃ a b : ℕ,
      representation D ((sys D).wordProd (CoxeterSystem.alternatingWord i j k))
        (D.root i) = a • D.root i + b • D.root j := by
  let q := rankAltCoeff (D.A i j * D.A j i) k
  obtain ⟨hx, hy⟩ := rank_alt_nonneg (exponent_cases D i j hij) hk
  have hby : 0 ≤ -D.A j i * q.2 := mul_nonneg (by have := D.offDiagonal j i hij.symm; omega) hy
  have hact :
      representation D ((sys D).wordProd (CoxeterSystem.alternatingWord i j k)) (D.root i) =
        rankVec D i j q.1 (-D.A j i * q.2) := by
    rw [(sys D).prod_alternatingWord_eq_mul_pow, map_mul, map_pow, map_mul,
      representation_simple, representation_simple, LinearEquiv.mul_apply, rank_pow]
    by_cases he : Even k
    · simp [q, rankAltCoeff, he]
    · rw [if_neg he, representation_simple D j, rank_reflect_second]
      simp only [q, rankAltCoeff, he, if_false]
      congr 1 <;> ring
  have hc₁ : (q.1.toNat : ℂ) = (q.1 : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hx
  have hc₂ : ((-D.A j i * q.2).toNat : ℂ) = ((-D.A j i * q.2 : ℤ) : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hby
  refine ⟨q.1.toNat, (-D.A j i * q.2).toNat, ?_⟩
  simp only [hact, rankVec, ← Nat.cast_smul_eq_nsmul ℂ, hc₁, hc₂]

private theorem alternating_suffix {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (w : W) (i j : I) (hi : ¬ cs.IsRightDescent w i) :
    ∃ v k, w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k) ∧
      cs.length w = cs.length v + k ∧
      ¬ cs.IsRightDescent v i ∧ ¬ cs.IsRightDescent v j ∧
      (cs.IsRightDescent w j → 0 < k) := by
  by_cases hj : cs.IsRightDescent w j
  · have hj' := cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
    obtain ⟨v, k, hprod, hlen, hvi, hvj, _⟩ :=
      alternating_suffix cs (w * cs.simple j) j i hj'
    have hdrop := cs.isRightDescent_iff.mp hj
    refine ⟨v, k + 1, ?_, by omega, hvj, hvi, by omega⟩
    rw [CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, ← mul_assoc, ← hprod,
      cs.simple_mul_simple_cancel_right]
  · exact ⟨w, 0, by simp [CoxeterSystem.alternatingWord], by simp, hi, hj, by simp [hj]⟩
termination_by cs.length w
decreasing_by exact hj

private theorem alternating_bound {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) {w v : W} {i j : I} {k : ℕ}
    (hi : ¬ cs.IsRightDescent w i)
    (hprod : w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k))
    (hlen : cs.length w = cs.length v + k) :
    M i j = 0 ∨ k < M i j := by
  by_cases hm : M i j = 0
  · exact Or.inl hm
  right
  let u := CoxeterSystem.alternatingWord j i (k + 1)
  have hu : w * cs.simple i = v * cs.wordProd u := by
    dsimp only [u]
    rw [hprod, mul_assoc, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat]
  have h₁ := cs.not_isRightDescent_iff.mp hi
  rw [hu, hlen] at h₁
  have h₂ := cs.length_mul_le v (cs.wordProd u)
  have h₃ := cs.length_wordProd_le u
  have h₄ : u.length = k + 1 := CoxeterSystem.length_alternatingWord _ _ _
  have hred : cs.IsReduced u := by unfold CoxeterSystem.IsReduced; omega
  have hs : M j i = M i j := M.symmetric _ _
  by_contra! h
  exact cs.not_isReduced_alternatingWord j i (by rwa [hs]) (by rw [hs]; omega) hred

private abbrev rootCone (D : CartanRealization n V) : AddSubmonoid V :=
  AddSubmonoid.closure (Set.range D.root)

private theorem root_mem (D : CartanRealization n V) (i : Fin n) :
    D.root i ∈ rootCone D :=
  AddSubmonoid.subset_closure (Set.mem_range_self i)

private theorem positive_of_ascent (D : CartanRealization n V)
    (w : (coxeterMatrix D.A).Group) (i : Fin n) (hi : ¬ (sys D).IsRightDescent w i) :
    representation D w (D.root i) ∈ rootCone D := by
  by_cases hw : w = 1
  · simpa [hw] using root_mem D i
  obtain ⟨j, hj⟩ := (sys D).exists_rightDescent_of_ne_one hw
  have hij : i ≠ j := by rintro rfl; exact hi hj
  obtain ⟨v, k, hprod, hlen, hvi, hvj, hk⟩ := alternating_suffix (sys D) w i j hi
  have hlt : (sys D).length v < (sys D).length w := by have := hk hj; omega
  obtain ⟨a, b, hab⟩ := alternating_positive D i j hij k
    (alternating_bound (sys D) hi hprod hlen)
  have hai := positive_of_ascent D v i hvi
  have hbj := positive_of_ascent D v j hvj
  rw [hprod, map_mul, LinearEquiv.mul_apply, hab, map_add, map_nsmul, map_nsmul]
  exact (rootCone D).add_mem ((rootCone D).nsmul_mem hai a) ((rootCone D).nsmul_mem hbj b)
termination_by (sys D).length w
decreasing_by all_goals exact hlt

private theorem neg_root_not_mem (D : CartanRealization n V) (i : Fin n) :
    -D.root i ∉ rootCone D := by
  have hcoeff : ∀ x ∈ rootCone D, ∃ c : Fin n → ℕ, ∑ j, c j • D.root j = x := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨fun k => if k = j then 1 else 0, by simp [ite_smul]⟩
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨d, rfl⟩ := hy
      exact ⟨fun j => c j + d j, by simp [add_nsmul, Finset.sum_add_distrib]⟩
  intro h
  obtain ⟨c, hc⟩ := hcoeff _ h
  have heq : ∑ j, (c j : ℂ) • D.root j =
      ∑ j, (if j = i then (-1 : ℂ) else 0) • D.root j := by
    simp [Nat.cast_smul_eq_nsmul, hc, ite_smul]
  have hi := Fintype.linearIndependent_iffₛ.mp D.rootIndependent _ _ heq i
  have hre := congrArg Complex.re hi
  simp at hre
  have hn : 0 ≤ (c i : ℝ) := Nat.cast_nonneg _
  linarith

private theorem representation_injective (D : CartanRealization n V) :
    Function.Injective (representation D) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  by_contra h
  obtain ⟨i, hi⟩ := (sys D).exists_rightDescent_of_ne_one h
  have hvi := (sys D).isRightDescent_iff_not_isRightDescent_mul.mp hi
  have hp := positive_of_ascent D _ i hvi
  rw [map_mul, hw, one_mul, representation_simple, refl_self] at hp
  exact neg_root_not_mem D i hp

private theorem representation_range (D : CartanRealization n V) :
    (representation D).range = weylGroup D := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    induction w using (sys D).simple_induction with
    | simple i => rw [representation_simple]; exact Subgroup.subset_closure (Set.mem_range_self i)
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul w w' h h' => rw [map_mul]; exact Subgroup.mul_mem _ h h'
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨(sys D).simple i, representation_simple D i⟩

theorem result (D : CartanRealization n V) :
    ∃ e : (coxeterMatrix D.A).Group ≃* weylGroup D,
      ∀ i, (e ((coxeterMatrix D.A).simple i) : V ≃ₗ[ℂ] V) = simpleReflection D i := by
  let ρ := representation D
  let e := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.2 (representation_injective D),
      ρ.rangeRestrict_surjective⟩
  refine ⟨e.trans (MulEquiv.subgroupCongr (representation_range D)), ?_⟩
  exact representation_simple D

end OMA.Mo409985

theorem OMA.solution : type_of% @OMA.S_mo_409985.main := by
  intro n V _ _ _ D
  exact OMA.Mo409985.result D
