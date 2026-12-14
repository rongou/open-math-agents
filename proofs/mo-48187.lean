/-
SPDX-License-Identifier: Apache-2.0
Formal statement by petepp2 (upstream commit bd566b10e9479ffd91c23d659ba4d1f4004d2ebc).
Proof from @bufoproover (PR #196944, commit 5fb36c652214cc80a0743f437a601ca52ddb0055).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5fb36c652214cc80a0743f437a601ca52ddb0055/proofs/mo-48187.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_48187

namespace OMA48187
open Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]
abbrev S := Equiv.Perm (Fin 3)

def sgn (R : Type*) [CommRing R] (p : S) : R := ((Equiv.Perm.sign p : ℤˣ) : ℤ)

theorem sgn_sq (p : S) : sgn R p ^ 2 = 1 := by
  unfold sgn
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]

def s3 (R : Type*) [CommRing R] : S →* SL(3,R) where
  toFun p := ⟨sgn R p • (permMatrixHom p : Matrix (Fin 3) (Fin 3) R), by
    rw [det_smul, permMatrixHom_apply, det_permutation]
    simp only [Fintype.card_fin, map_inv]
    have hi : (Equiv.Perm.sign p)⁻¹ = Equiv.Perm.sign p := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
    rw [hi]
    change sgn R p ^ 3 * sgn R p = 1
    rw [← pow_succ]
    change sgn R p ^ (2 * 2) = 1
    rw [pow_mul, sgn_sq, one_pow]⟩
  map_one' := by
    apply Subtype.ext
    change sgn R 1 • (permMatrixHom 1 : Matrix (Fin 3) (Fin 3) R) = 1
    simp [sgn]
  map_mul' p q := by
    apply Subtype.ext
    change sgn R (p * q) • (permMatrixHom (p * q) : Matrix (Fin 3) (Fin 3) R) =
      (sgn R p • permMatrixHom p) * (sgn R q • permMatrixHom q)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul]
    congr 1
    simp [sgn]

theorem s3_inj [Nontrivial R] : Function.Injective (s3 R) := by
  intro p q h
  apply Equiv.ext
  intro i
  by_contra hn
  have hE := congrArg (fun A : SL(3,R) => A.val (p i) i) h
  change (sgn R p • (p⁻¹).permMatrix R) (p i) i = (sgn R q • (q⁻¹).permMatrix R) (p i) i at hE
  have hq : q.symm (p i) ≠ i := by
    intro he
    have he' := congrArg q he
    simp only [Equiv.apply_symm_apply] at he'
    exact hn he'
  have hZ : sgn R p = 0 := by
    simpa [PEquiv.toMatrix, hq] using hE
  have hs := sgn_sq (R := R) p
  rw [hZ, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  exact zero_ne_one hs

def sa : S := Equiv.swap 0 1
def sb : S := Equiv.swap 1 2

theorem srels : sa ^ 2 = 1 ∧ sb ^ 2 = 1 ∧ (sa * sb) ^ 3 = 1 ∧ sa * sb ≠ 1 := by decide

def slx : SL(3,ZMod 2) := ⟨!![1,0,1;0,1,0;0,1,1], by rw [det_fin_three]; decide⟩
def sly : SL(3,ZMod 2) := ⟨!![1,0,0;0,1,1;1,0,1], by rw [det_fin_three]; decide⟩

set_option maxRecDepth 4096 in
theorem slrels : (slx ^ 2) ^ 2 = 1 ∧ (sly ^ 2) ^ 2 = 1 ∧
    (slx ^ 2 * sly ^ 2) ^ 3 = 1 ∧ slx ^ 2 * sly ^ 2 ≠ 1 := by decide

abbrev M (a : SL(2,R)) : Matrix (Fin 2) (Fin 2) R := a.val

theorem inv_sum (a : SL(2,R)) : M a + M a⁻¹ = trace (M a) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two, add_comm]

theorem tr_inv (a : SL(2,R)) : trace (M a⁻¹) = trace (M a) := by
  change trace (M a).adjugate = _
  simp [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two, add_comm]

theorem sq_add_one (a : SL(2,R)) : M (a ^ 2) + 1 = trace (M a) • M a := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) R => B * M a) (inv_sum a)
  change (M a + M a⁻¹) * M a = _ at h
  rw [add_mul, Matrix.smul_mul, one_mul] at h
  change M (a * a) + M (a⁻¹ * a) = _ at h
  simpa [pow_two] using h

theorem inv_sq_of_cube {G : Type*} [Group G] {a : G} (h : a ^ 3 = 1) : a⁻¹ = a ^ 2 := by
  calc
    a⁻¹ = a⁻¹ * a ^ 3 := by rw [h, mul_one]
    _ = a ^ 2 := by rw [pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]

theorem inv_self_of_sq {G : Type*} [Group G] {a : G} (h : a ^ 2 = 1) : a⁻¹ = a := by
  calc
    a⁻¹ = a⁻¹ * a ^ 2 := by rw [h, mul_one]
    _ = a := by rw [pow_two, ← mul_assoc, inv_mul_cancel, one_mul]

theorem two_prod_inv (a b : SL(2,R)) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (2 : R) • M (a * b) = (2 : R) • M (a * b)⁻¹ := by
  have hs := inv_sum a
  rw [inv_self_of_sq ha, ← two_smul R] at hs
  rw [_root_.mul_inv_rev, inv_self_of_sq ha, inv_self_of_sq hb]
  change (2 : R) • (M a * M b) = (2 : R) • (M b * M a)
  calc
    _ = ((2 : R) • M a) * M b := (Matrix.smul_mul _ _ _).symm
    _ = M b * ((2 : R) • M a) := by rw [hs, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    _ = _ := Matrix.mul_smul _ _ _

theorem two_prod (a b : SL(2,R)) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : (a * b) ^ 3 = 1) :
    (2 : R) • M (a * b) = (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  let c := a * b
  have h := two_prod_inv a b ha hb
  change (2 : R) • M c = (2 : R) • M c⁻¹ at h
  have hh := congrArg (fun B : Matrix (Fin 2) (Fin 2) R => B * M c) h
  change ((2 : R) • M c) * M c = ((2 : R) • M c⁻¹) * M c at hh
  rw [Matrix.smul_mul, Matrix.smul_mul] at hh
  change (2 : R) • M (c * c) = (2 : R) • M (c⁻¹ * c) at hh
  rw [← pow_two, inv_mul_cancel] at hh
  rw [inv_sq_of_cube (show c ^ 3 = 1 from hc)] at h
  exact h.trans hh

theorem trace_idem (a b : SL(2,R)) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hc : (a * b) ^ 3 = 1) :
    let e := trace (M (a * b)) - 2
    IsIdempotentElem e ∧ (2 : R) * e = 0 ∧ (a * b ≠ 1 → e ≠ 0) := by
  let c := a * b
  let t := trace (M c)
  have htwo := two_prod a b ha hb hc
  change (2 : R) • M c = (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) at htwo
  have ht := congrArg Matrix.trace htwo
  have ht' : (2 : R) * t = 2 * 2 := by
    simpa [t, trace_one, Fintype.card_fin, trace_smul] using ht
  have hsq := congrArg Matrix.trace (sq_add_one c)
  have hsq' : t + 2 = t * t := by
    change trace (M (c ^ 2) + 1) = trace (trace (M c) • M c) at hsq
    rw [← inv_sq_of_cube (show c ^ 3 = 1 from hc), trace_add, tr_inv c] at hsq
    simpa [trace_one, Fintype.card_fin, trace_smul, t] using hsq
  change IsIdempotentElem (t - 2) ∧ (2 : R) * (t - 2) = 0 ∧ (c ≠ 1 → t - 2 ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · change (t - 2) * (t - 2) = t - 2
    linear_combination -hsq' - 2 * ht'
  · linear_combination ht'
  · intro hn hz
    have htr : t = 2 := sub_eq_zero.mp hz
    have hi := inv_sum c
    change M c + M c⁻¹ = t • (1 : Matrix (Fin 2) (Fin 2) R) at hi
    rw [htr, ← htwo, two_smul R, inv_sq_of_cube hc] at hi
    have hmat := add_left_cancel hi
    have hg : c ^ 2 = c := Subtype.ext hmat
    apply hn
    exact mul_left_cancel (show c * c = c * 1 from by simpa only [pow_two, mul_one] using hg)

theorem char2_sq (h2 : (2 : R) = 0) (x : SL(2,R)) : M (x ^ 2) = trace (M x) • M x + 1 := by
  have hm : (1 : Matrix (Fin 2) (Fin 2) R) + 1 = 0 := by
    rw [← two_smul R, h2, zero_smul]
  calc
    M (x ^ 2) = M (x ^ 2) + (1 + 1) := by rw [hm, add_zero]
    _ = _ := by rw [← add_assoc, sq_add_one]

theorem char2_trace_sq (h2 : (2 : R) = 0) (x : SL(2,R)) (hx : (x ^ 2) ^ 2 = 1) :
    (trace (M x)) ^ 2 = 0 := by
  let t := trace (M x)
  have h := char2_sq h2 x
  change M (x ^ 2) = t • M x + 1 at h
  have hu : M (x ^ 2) * M (x ^ 2) = 1 := by
    change M (x ^ 2 * x ^ 2) = M (1 : SL(2,R))
    rw [← pow_two, hx]
  have hv : t ^ 2 • M (x ^ 2) = 0 := by
    have he : (t • M x) + (t • M x) = 0 := by rw [← two_smul R, h2, zero_smul]
    rw [h, add_mul, mul_add, mul_add, mul_one, one_mul, one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← pow_two] at hu
    change t ^ 2 • M (x * x) + t • M x + (t • M x + 1) = 1 at hu
    rw [← add_assoc, add_assoc (t ^ 2 • M (x * x)), he, add_zero] at hu
    simpa [pow_two] using hu
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A * M (x ^ 2)⁻¹) hv
  change (t ^ 2 • M (x ^ 2)) * M (x ^ 2)⁻¹ = 0 * M (x ^ 2)⁻¹ at hh
  rw [Matrix.smul_mul, zero_mul] at hh
  change t ^ 2 • M (x ^ 2 * (x ^ 2)⁻¹) = 0 at hh
  rw [mul_inv_cancel] at hh
  simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 0) hh

theorem char2_trace_prod (h2 : (2 : R) = 0) (x y : SL(2,R))
    (hx : (x ^ 2) ^ 2 = 1) (hy : (y ^ 2) ^ 2 = 1) :
    trace (M (x ^ 2 * y ^ 2)) ^ 2 = 0 := by
  let t := trace (M x)
  let u := trace (M y)
  have ht : t ^ 2 = 0 := char2_trace_sq h2 x hx
  have hu : u ^ 2 = 0 := char2_trace_sq h2 y hy
  have he : trace (M (x ^ 2 * y ^ 2)) = (t * u) * trace (M (x * y)) := by
    change trace (M (x ^ 2) * M (y ^ 2)) = (t * u) * trace (M x * M y)
    rw [char2_sq h2 x, char2_sq h2 y]
    change trace ((t • M x + 1) * (u • M y + 1)) = _
    rw [add_mul, mul_add, mul_add, mul_one, one_mul, one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, trace_add, trace_add, trace_add, trace_smul, trace_smul,
      trace_smul, trace_one, Fintype.card_fin]
    change (t * u) * trace (M x * M y) + t * t + (u * u + 2) = _
    rw [← pow_two, ← pow_two, ht, hu, h2]
    simp
  rw [he, mul_pow, mul_pow, ht, zero_mul, zero_mul]

abbrev corner (e : R) := R ⧸ Ideal.span {1 - e}

abbrev cornerMap (e : R) : R →+* corner e := Ideal.Quotient.mk (Ideal.span {1 - e})

theorem corner_nontriv (e : R) (hi : IsIdempotentElem e) (hn : e ≠ 0) : Nontrivial (corner e) := by
  apply nontrivial_of_ne (1 : corner e) 0
  intro hz
  have hm : (1 : R) ∈ Ideal.span {1 - e} := Ideal.Quotient.eq_zero_iff_mem.mp hz
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
  have h := congrArg (fun x : R => e * x) hr
  change e * 1 = e * ((1 - e) * r) at h
  apply hn
  simpa [← mul_assoc, mul_sub, hi.eq] using h

theorem corner_e (e : R) : cornerMap e e = 1 := by
  have hz : cornerMap e (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub, map_one, sub_eq_zero] at hz
  exact hz.symm

theorem corner_two (e : R) (ht : (2 : R) * e = 0) : (2 : corner e) = 0 := by
  have hh := congrArg (cornerMap e) ht
  change cornerMap e (2 * e) = cornerMap e 0 at hh
  simpa only [map_mul, corner_e, mul_one, map_zero, map_ofNat] using hh

theorem sl_map_inj {T : Type*} [CommRing T] {n : ℕ} (f : R →+* T) (hf : Function.Injective f) :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin n) f) := by
  intro A B h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact hf (congrArg (fun C : SL(n,T) => C.val i j) h)

def paired {T : Type*} (A : Matrix (Fin 3) (Fin 3) R) (B : Matrix (Fin 3) (Fin 3) T) : Matrix (Fin 3) (Fin 3) (R × T) := fun i j => (A i j, B i j)

def embedProd (R T : Type*) [CommRing R] [CommRing T] : SL(3,R) →* SL(3,R × T) where
  toFun A := ⟨paired A.val 1, by
    apply Prod.ext
    · have h := (RingHom.fst R T).map_det (paired A.val (1 : Matrix (Fin 3) (Fin 3) T))
      exact h.trans A.prop
    · have h := (RingHom.snd R T).map_det (paired A.val (1 : Matrix (Fin 3) (Fin 3) T))
      exact h.trans (det_one : (1 : Matrix (Fin 3) (Fin 3) T).det = 1)⟩
  map_one' := by
    apply Subtype.ext
    change paired (1 : Matrix (Fin 3) (Fin 3) R) (1 : Matrix (Fin 3) (Fin 3) T) = 1
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [paired, Matrix.one_apply, h]
  map_mul' A B := by
    apply Subtype.ext
    change paired (A.val * B.val) (1 : Matrix (Fin 3) (Fin 3) T) = paired A.val 1 * paired B.val 1
    apply Matrix.ext
    intro i j
    apply Prod.ext
    · simp [paired, Matrix.mul_apply, Fin.sum_univ_three]
    · let I : Matrix (Fin 3) (Fin 3) T := 1
      have h : (I * I) i j = I i j := by simp [I]
      simpa [paired, Matrix.mul_apply, Fin.sum_univ_three, I] using h.symm

theorem embedProd_inj (T : Type*) [CommRing T] : Function.Injective (embedProd R T) := by
  intro A B h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrArg (fun C : SL(3,R × T) => (C.val i j).1) h

theorem lift_corner (e : R) (hi : IsIdempotentElem e) (ht : (2 : R) * e = 0) (hn : e ≠ 0) :
    ∃ g : SL(3,ZMod 2) →* SL(3,R), Function.Injective g := by
  let : Nontrivial (corner e) := corner_nontriv e hi hn
  let : CharP (corner e) 2 := by
    have hh := CharP.ringChar_of_prime_eq_zero (R := corner e) (by decide : Nat.Prime 2) (corner_two e ht)
    rw [← hh]
    exact ringChar.charP _
  let f : ZMod 2 →+* corner e := ZMod.castHom (dvd_refl 2) _
  have hzero : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hi.eq, sub_self]
  let E := AlgEquiv.prodQuotientOfIsIdempotentElem R hi.one_sub hi (by ring) (by rw [mul_comm]; exact hzero)
  let g := Matrix.SpecialLinearGroup.map (n := Fin 3) E.symm.toRingEquiv.toRingHom
  exact ⟨g.comp ((embedProd (corner e) (R ⧸ Ideal.span {e})).comp (Matrix.SpecialLinearGroup.map f)),
    (sl_map_inj _ E.symm.injective).comp ((embedProd_inj _).comp (sl_map_inj f f.injective))⟩

theorem impossible (f : SL(3,ZMod 2) →* SL(2,R)) (hf : Function.Injective f) : False := by
  let x := f slx
  let y := f sly
  have hx : (x ^ 2) ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg f slrels.1
  have hy : (y ^ 2) ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg f slrels.2.1
  have hc : (x ^ 2 * y ^ 2) ^ 3 = 1 := by
    simpa only [map_pow, map_mul, map_one] using congrArg f slrels.2.2.1
  have hn : x ^ 2 * y ^ 2 ≠ 1 := by
    intro hh
    apply slrels.2.2.2
    apply hf
    simpa only [map_mul, map_pow, map_one] using hh
  let e := trace (M (x ^ 2 * y ^ 2)) - 2
  obtain ⟨hi, ht, hh⟩ := trace_idem (x ^ 2) (y ^ 2) hx hy hc
  change IsIdempotentElem e at hi
  change (2 : R) * e = 0 at ht
  have he0 : e ≠ 0 := hh hn
  let : Nontrivial (corner e) := corner_nontriv e hi he0
  have h2 := corner_two e ht
  let g := Matrix.SpecialLinearGroup.map (n := Fin 2) (cornerMap e)
  have hx' : ((g x) ^ 2) ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg g hx
  have hy' : ((g y) ^ 2) ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg g hy
  have hh' := char2_trace_prod h2 (g x) (g y) hx' hy'
  have htr : trace (M ((g x) ^ 2 * (g y) ^ 2)) = 1 := by
    rw [← map_pow g x, ← map_pow g y, ← map_mul g]
    change trace ((M (x ^ 2 * y ^ 2)).map (cornerMap e)) = 1
    have he := corner_e e
    change cornerMap e (trace (M (x ^ 2 * y ^ 2)) - 2) = 1 at he
    rw [map_sub, map_ofNat, h2, sub_zero] at he
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.map_apply, map_add] using he
  rw [htr, one_pow] at hh'
  exact one_ne_zero hh'

end OMA48187

open OMA48187
open scoped MatrixGroups

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48187.main) := by
  rintro ⟨R, r, hR, H⟩
  let : CommRing R := r
  let : Nontrivial R := hR
  have transfer (G : Type) [Group G] [Finite G] (f : G →* SL(3,R)) (hf : Function.Injective f) :
      ∃ g : G →* SL(2,R), Function.Injective g := by
    let E : ULift G ≃* G := MulEquiv.ulift
    obtain ⟨g, hg⟩ := (H (ULift G)).mp ⟨f.comp E.toMonoidHom, hf.comp E.injective⟩
    exact ⟨g.comp E.symm.toMonoidHom, hg.comp E.symm.injective⟩
  obtain ⟨f, hf⟩ := transfer S (s3 R) s3_inj
  obtain ⟨ha, hb, hc, hn⟩ := srels
  have ha' : f sa ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg f ha
  have hb' : f sb ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg f hb
  have hc' : (f sa * f sb) ^ 3 = 1 := by simpa only [map_mul, map_pow, map_one] using congrArg f hc
  have hn' : f sa * f sb ≠ 1 := by
    intro he
    apply hn
    apply hf
    simpa only [map_mul, map_one] using he
  obtain ⟨hi, ht, hh⟩ := trace_idem (f sa) (f sb) ha' hb' hc'
  obtain ⟨j, hj⟩ := lift_corner _ hi ht (hh hn')
  obtain ⟨k, hk⟩ := transfer _ j hj
  exact impossible k hk
