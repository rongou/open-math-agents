import OMAStatements.S_mo_365790
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group

open OMA.S_mo_365790

namespace OMA.P_mo_365790

lemma diag_mem {R : Type} [Ring R] (u : Rˣ) :
    diagUnit2 u u⁻¹ ∈ elementarySubgroup2 R := by
  have upper (r : R) : elemUpperUnit r ∈ elementarySubgroup2 R :=
    Subgroup.subset_closure (Or.inl ⟨r, rfl⟩)
  have lower (r : R) : elemLowerUnit r ∈ elementarySubgroup2 R :=
    Subgroup.subset_closure (Or.inr ⟨r, rfl⟩)
  have h := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (upper (u : R)) (lower (-(↑u⁻¹ : R))))
      (upper (u : R)))
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (upper (-1)) (lower 1)) (upper (-1)))
  convert h using 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit2, elemUpperUnit, elemLowerUnit, Matrix.mul_apply, Fin.sum_univ_two]

lemma diag_mul {R : Type} [Ring R] (a b c d : Rˣ) :
    diagUnit2 a b * diagUnit2 c d = diagUnit2 (a * c) (b * d) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagUnit2, Matrix.mul_apply, Fin.sum_univ_two]

lemma unit_trivial : Subsingleton (WhiteheadAb Unit) := by
  let e : MonoidAlgebra ℤ Unit ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv Unit
  have he (u : (MonoidAlgebra ℤ Unit)ˣ) : u ∈ trivialUnits Unit := by
    let z := Units.map e.toRingHom.toMonoidHom u
    have hz : (z : ℤ) = 1 ∨ (z : ℤ) = -1 := by
      rcases Int.units_eq_one_or z with h | h
      · left
        simpa using congrArg Units.val h
      · right
        simpa using congrArg Units.val h
    refine ⟨(z : ℤ), 1, hz, ?_⟩
    change (u : MonoidAlgebra ℤ Unit) = MonoidAlgebra.single 1 (e (u : MonoidAlgebra ℤ Unit))
    rw [← MonoidAlgebra.uniqueRingEquiv_symm_apply]
    exact (e.symm_apply_apply _).symm
  have hall (x : WhiteheadAb Unit) : x = 1 := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff u).mpr (he u)
  exact ⟨fun a b => (hall a).trans (hall b).symm⟩

abbrev C5 := Multiplicative (ZMod 5)

noncomputable def s (a : ZMod 5) (i : ℤ) : MonoidAlgebra ℤ C5 :=
  MonoidAlgebra.single (Multiplicative.ofAdd a) i

lemma s_mul (a b : ZMod 5) (i j : ℤ) : s a i * s b j = s (a+b) (i*j) :=
  MonoidAlgebra.single_mul_single _ _ _ _

noncomputable def hval : MonoidAlgebra ℤ C5 := s 0 (-1) + s 1 1 + s 4 1

noncomputable def hinv : MonoidAlgebra ℤ C5 := s 0 (-1) + s 2 1 + s 3 1

lemma hval_mul : hval * hinv = 1 := by
  simp only [hval, hinv, add_mul, mul_add, s_mul, zero_add, add_zero]
  rw [show (1+2 : ZMod 5) = 3 by decide, show (1+3 : ZMod 5) = 4 by decide,
      show (4+2 : ZMod 5) = 1 by decide, show (4+3 : ZMod 5) = 2 by decide]
  change s 0 ((-1 : ℤ) * -1) + s 1 (1 * -1) + s 4 (1 * -1) +
    (s 2 (-1 * 1) + s 3 (1 * 1) + s 1 (1 * 1)) +
    (s 3 (-1 * 1) + s 4 (1 * 1) + s 2 (1 * 1)) = 1
  have hs (a : ZMod 5) : s a (-1) = -s a 1 := by simp [s]
  have h0 : s 0 1 = 1 := MonoidAlgebra.one_def.symm
  simp only [neg_mul_neg, mul_one, one_mul, hs, h0]
  abel

lemma nontrivial : ∃ x : WhiteheadAb C5, x ≠ 1 := by
  let u : (MonoidAlgebra ℤ C5)ˣ := ⟨hval, hinv, hval_mul, (mul_comm _ _).trans hval_mul⟩
  refine ⟨QuotientGroup.mk u, fun h => ?_⟩
  obtain ⟨i, g, _, hg⟩ := (QuotientGroup.eq_one_iff u).mp h
  change hval = MonoidAlgebra.single g i at hg
  have h01 : Multiplicative.ofAdd (0 : ZMod 5) ≠ Multiplicative.ofAdd 1 := by decide
  have h40 : Multiplicative.ofAdd (4 : ZMod 5) ≠ Multiplicative.ofAdd 0 := by decide
  have h41 : Multiplicative.ofAdd (4 : ZMod 5) ≠ Multiplicative.ofAdd 1 := by decide
  have hg0 : g = Multiplicative.ofAdd (0 : ZMod 5) := by
    by_contra hn
    have hc := congrArg (fun x : MonoidAlgebra ℤ C5 =>
      x.coeff (Multiplicative.ofAdd (0 : ZMod 5))) hg
    simp only [hval, s, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_single_apply, hn, h01.symm, h40, if_false, if_true, eq_self] at hc
    norm_num at hc
  subst g
  have hc := congrArg (fun x : MonoidAlgebra ℤ C5 =>
    x.coeff (Multiplicative.ofAdd (1 : ZMod 5))) hg
  simp only [hval, s, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single_apply, h01, h41, if_false, if_true, eq_self] at hc
  norm_num at hc

end OMA.P_mo_365790

open OMA.P_mo_365790

theorem OMA.solution : type_of% @OMA.S_mo_365790.main := by
  refine ⟨?_, ⟨unit_trivial, ?_⟩, nontrivial, ?_⟩
  · intro R _ u a b
    refine ⟨diag_mem u, ?_⟩
    have h := Subgroup.mul_mem _ (Subgroup.mul_mem _ (diag_mem a) (diag_mem b))
      (diag_mem ((b * a)⁻¹))
    rw [diag_mul, diag_mul] at h
    convert h using 2 <;> group
  · intro G H _ _ φ
    let f := Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom
    have hf : trivialUnits G ≤ (trivialUnits H).comap f := by
      rintro u ⟨s, g, hs, hu⟩
      refine ⟨s, φ g, hs, ?_⟩
      change MonoidAlgebra.mapDomain φ (u : MonoidAlgebra ℤ G) = _
      rw [hu, MonoidAlgebra.mapDomain_single]
    exact ⟨QuotientGroup.map _ _ f hf, fun _ => rfl⟩
  · intro Obj W _ Hom idHom compHom isHomeo push τ hid hpush hτ hzero hinv
      X' X Y Y' hX f hY hx hy
    have eqτ : τ (compHom hY (compHom f hX)) = push hY (τ f) := by
      rw [hτ, hτ, hzero hX hx, hzero hY hy, map_zero, add_zero, zero_add]
    refine ⟨eqτ, ?_⟩
    rw [eqτ]
    constructor
    · intro h
      obtain ⟨g, hg, _⟩ := hinv hY hy
      have he := congrArg (fun k : W Y →+ W Y => k (τ f)) (hpush g hY)
      rw [hg, hid] at he
      simpa [h] using he
    · intro h
      rw [h, map_zero]
