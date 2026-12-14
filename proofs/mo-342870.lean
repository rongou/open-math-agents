import OMAStatements.S_mo_342870
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
The matrix I + Adj(P6) has determinant one. Any split basic realization
has radical square zero since the doubled path has no triangles and every
diagonal corner is a copy of the field. The semisimple quotient is a
nonprojective retract of its first syzygy. Thus every such realization has
infinite global dimension. Source: https://mathoverflow.net/questions/342870
-/

namespace SchurCounter
open OMA.S_mo_342870
open CategoryTheory
abbrev V := Fin 6
def path : Matrix V V ℤ := fun i j => if i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 then 1 else 0

set_option maxHeartbeats 3000000 in
theorem det : path.det = 1 := by
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, path, Fin.succAbove,
    Fin.predAbove, Fin.insertNth, Function.comp_def, Fin.pred]
  decide +kernel

theorem path01 : zeroOne path := by
  intro i j; unfold path; split <;> simp
theorem pathDiag : ∀ i, path i i = 1 := by decide +kernel
theorem noTriangles : ∀ i j k : V, i = j ∨ j = k ∨ i = k ∨
    path i j = 0 ∨ path j k = 0 ∨ path i k = 0 := by
  intro i j k; simp only [path, Fin.ext_iff]; split_ifs <;> omega

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable (e : V → A) (q : A →ₐ[K] (V → K))

abbrev corner (i j : V) := LinearMap.range (LinearMap.mulLeftRight K (e i,e j))
theorem missing [Module.Finite K A]
    (hc : cartan K e = path)
    (i j : V) (h : path i j = 0) (z : A) : e i * z * e j = 0 := by
  have hd := congrFun (congrFun hc i) j
  change (Module.finrank K (corner (K := K) e i j) : ℤ) = path i j at hd
  rw [h] at hd
  have hzero : Module.finrank K (corner (K := K) e i j) = 0 := by exact_mod_cast hd
  have := (Module.finrank_eq_zero_iff_of_free K _).mp hzero
  let w : corner (K := K) e i j := ⟨_, ⟨z,rfl⟩⟩
  exact congrArg Subtype.val (Subsingleton.elim w 0)

theorem diagonal_zero
    (he : CompleteOrthogonalIdempotents e)
    (hq : ∀ i j, q (e i) j = if i = j then 1 else 0)
    (hc : cartan K e = path)
    (i : V) (x : A) (hx : q x = 0) : e i * x * e i = 0 := by
  let P := corner (K := K) e i i
  have hd := congrFun (congrFun hc i) i
  change (Module.finrank K P : ℤ) = path i i at hd
  rw [pathDiag] at hd
  have hone : Module.finrank K P = 1 := by exact_mod_cast hd
  let v : P := ⟨e i, 1, by simp [LinearMap.mulLeftRight_apply, (he.idem i).eq]⟩
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun z : P => q z.val i) h
    simp [v,hq] at h'
  let w : P := ⟨_, ⟨x,rfl⟩⟩
  obtain ⟨k,hk⟩ := exists_smul_eq_of_finrank_eq_one hone hv w
  have h := congrArg (fun z : P => q z.val i) hk
  have hk0 : k = 0 := by simpa [v,w,hq,hx,LinearMap.mulLeftRight_apply] using h
  have hw : w = 0 := by simpa [hk0] using hk.symm
  exact congrArg Subtype.val hw

theorem radicalSquare [Module.Finite K A]
    (he : CompleteOrthogonalIdempotents e)
    (hq : ∀ i j, q (e i) j = if i = j then 1 else 0)
    (hc : cartan K e = path)
    (x y : A) (hx : q x = 0) (hy : q y = 0) : x*y = 0 := by
  have term (i j k : V) : e i * x * e j * y * e k = 0 := by
    have hmiddle : e i * x * e j * y * e k = e i * x * (e j * y * e k) := by simp only [mul_assoc]
    rcases noTriangles i j k with h|h|h|h|h|h
    · subst j; rw [diagonal_zero e q he hq hc i x hx, zero_mul, zero_mul]
    · subst k; rw [hmiddle, diagonal_zero e q he hq hc j y hy, mul_zero]
    · subst k
      have hq' : q (x * e j * y) = 0 := by simp [hx]
      simpa only [mul_assoc] using diagonal_zero e q he hq hc i (x * e j * y) hq'
    · rw [missing e hc i j h x, zero_mul, zero_mul]
    · rw [hmiddle, missing e hc j k h y, mul_zero]
    · simpa only [mul_assoc] using missing e hc i k h (x * e j * y)
  calc
    x*y = (∑ i, e i) * x * (∑ j, e j) * y * (∑ k, e k) := by rw [he.complete]; simp
    _ = 0 := by simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, term]; simp

def neighbor (i : V) : V := if i = 0 then 1 else i - 1
theorem hneighbor (i : V) : i ≠ neighbor i ∧ path i (neighbor i) = 1 := by
  fin_cases i <;> decide

theorem arrows
    (he : CompleteOrthogonalIdempotents e)
    (hq : ∀ i j, q (e i) j = if i = j then 1 else 0)
    (hc : cartan K e = path)
    (i : V) : ∃ u : A, u ≠ 0 ∧ q u = 0 ∧
    ∀ j, e j * u = if j = i then u else 0 := by
  let j := neighbor i
  have hne := (hneighbor i).1
  have hd := congrFun (congrFun hc i) j
  change (Module.finrank K (corner (K := K) e i j) : ℤ) = path i j at hd
  rw [(hneighbor i).2] at hd
  have hf : Module.finrank K (corner (K := K) e i j) = 1 := by exact_mod_cast hd
  obtain ⟨v,hv,-⟩ := finrank_eq_one_iff'.mp hf
  obtain ⟨t,ht⟩ := v.property
  change e i * t * e j = v.val at ht
  refine ⟨v.val, fun h => hv (Subtype.ext h), ?_, ?_⟩
  · ext a
    rw [← ht, map_mul, map_mul]
    change q (e i) a * q t a * q (e j) a = 0
    rw [hq,hq]
    split_ifs <;> simp_all [j]
  · intro a
    rw [← ht, ← mul_assoc, ← mul_assoc, he.toOrthogonalIdempotents.mul_eq]
    split_ifs <;> simp_all

theorem right_diag
    (hq : ∀ i j, q (e i) j = if i = j then 1 else 0)
    (a : A) (i : V) : q (e i * a - q a i • e i) = 0 := by
  ext j
  simp only [map_sub, map_mul, map_smul, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul,hq]
  split_ifs with h <;> simp_all

theorem left_diag
    (hq : ∀ i j, q (e i) j = if i = j then 1 else 0)
    (a : A) (i : V) : q (a * e i - q a i • e i) = 0 := by
  ext j
  simp only [map_sub, map_mul, map_smul, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul,hq]
  split_ifs with h <;> simp_all

theorem infinite_pd {R D : Type} [Ring R] [AddCommGroup D] [Module R D]
    (p : R →ₗ[R] D) (hs : Function.Surjective p)
    (ret : Retract (ModuleCat.of R D) (ModuleCat.of R (LinearMap.ker p)))
    (hn : ¬Projective (ModuleCat.of R D)) (n : ℕ) :
    ¬ HasProjectiveDimensionLE (ModuleCat.of R D) n := by
  induction n with
  | zero => exact fun h => hn ((projective_iff_hasProjectiveDimensionLE_zero _).mpr h)
  | succ n ih =>
    intro h
    have := ((LinearMap.shortExact_shortComplexKer hs).hasProjectiveDimensionLT_X₃_iff n
      (by change Projective (ModuleCat.of R R); infer_instance)).mp h
    exact ih (ret.hasProjectiveDimensionLT (n+1))

theorem obstruct [Module.Finite K A]
    (he : CompleteOrthogonalIdempotents e)
    (hq : ∀ i j, q (e i) j = if i = j then 1 else 0)
    (hc : cartan K e = path)
    (hs : Function.Surjective q) (nil : ∀ z, q z = 0 → IsNilpotent z) :
    ¬finiteGlobalDimension A := by
  classical
  choose u hu huq heu using arrows e q he hq hc
  choose l hl using fun i => Module.Projective.exists_dual_eq_one K (hu i)
  let : Module A (V → K) := Module.compHom (V → K) q.toRingHom
  let p : A →ₗ[A] (V → K) := {
    toFun := q
    map_add' := q.map_add
    map_smul' := fun r x => q.map_mul r x }
  let D := ModuleCat.of A (V → K)
  let J := LinearMap.ker p
  have sq := radicalSquare e q he hq hc
  have ha (a : A) (i : V) : a * u i = q a i • u i := by
    have h := sq _ _ (left_diag e q hq a i) (huq i)
    rw [sub_mul, mul_assoc, heu i i, if_pos rfl, smul_mul_assoc, heu i i, if_pos rfl] at h
    exact sub_eq_zero.mp h
  have hb (a : A) (i : V) (z : J) : e i * (a * z.val) = q a i • (e i * z.val) := by
    have h := sq _ _ (right_diag e q hq a i) z.property
    rw [sub_mul,mul_assoc,smul_mul_assoc] at h
    exact sub_eq_zero.mp h
  let ins : D →ₗ[A] J := {
    toFun := fun t => ⟨∑ i, t i • u i, by
      change q (∑ i, t i • u i) = 0
      simp [huq]⟩
    map_add' := fun t z => by
      apply Subtype.ext
      change (∑ i, (t i + z i) • u i) = _
      simp [add_smul,Finset.sum_add_distrib]
    map_smul' := fun a t => by
      apply Subtype.ext
      change (∑ i, (q a i * t i) • u i) = a * (∑ i, t i • u i)
      simp_rw [Finset.mul_sum, mul_smul_comm, ha, smul_smul, mul_comm (q a _) (t _)] }
  let proj : J →ₗ[A] D := {
    toFun := fun z i => l i (e i * z.val)
    map_add' := fun x y => by ext i; change l i (e i * (x.val + y.val)) = l i (e i * x.val) + l i (e i * y.val); simp [mul_add]
    map_smul' := fun a z => by
      funext i
      change l i (e i * (a * z.val)) = q a i * l i (e i * z.val)
      rw [hb a i z, (l i).map_smul]; rfl }
  have ret : Retract D (ModuleCat.of A J) := {
    i := ModuleCat.ofHom ins
    r := ModuleCat.ofHom proj
    retract := by
      apply ModuleCat.hom_ext
      ext t i
      change l i (e i * ∑ j, t j • u j) = t i
      simp [Finset.mul_sum, heu,hl,Finset.sum_ite_eq] }
  have hn : ¬ Projective D := by
    intro hp
    let g : ModuleCat.of A A ⟶ D := ModuleCat.ofHom p
    have : Epi g := (ModuleCat.epi_iff_surjective g).mpr hs
    let s := Projective.factorThru (𝟙 D) g
    have h := congrArg (fun f : D ⟶ D => f.hom (1 : V → K)) (Projective.factorThru_comp (𝟙 D) g)
    change q (s.hom 1) = 1 at h
    have hunit : IsUnit (s.hom 1) := by
      have hk : q (s.hom 1 - 1) = 0 := by simp [h]
      simpa using (nil _ hk).isUnit_add_one
    have hzero : u 0 * s.hom 1 = 0 := by
      have hs0 := s.hom.map_smul (u 0) (1 : V → K)
      change s.hom (q (u 0) * 1) = u 0 * s.hom 1 at hs0
      simpa [huq] using hs0.symm
    exact hu 0 (hunit.mul_left_inj.mp (hzero.trans (zero_mul _).symm))
  rintro ⟨n,h⟩
  exact infinite_pd p hs ret hn n (h D)


end SchurCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342870.main) := by
  intro h
  obtain ⟨K,A,k,r,alg,fin,e,⟨he,q,hs,hn,hq⟩,hc,hd⟩ :=
    h.2 6 SchurCounter.path SchurCounter.path01 SchurCounter.pathDiag SchurCounter.det
  exact SchurCounter.obstruct e q he hq hc hs hn hd
