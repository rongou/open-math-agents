import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
/-!
For every subset of the prime factors of M=2^s-1, take a prime congruent
to 3 modulo 8 from its double-index cyclotomic component. The first two
namespaces reproduce the needed lemmas from the merged Erdos1052
reduction by @witeg4, using the special-prime observation of @aroth01.
Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.lean.
Distinct subset products give distinct primes: their orders are exact,
since no prime of 2^M+1 can divide M when s is odd. Counting before
removing 3 avoids a separate exceptional case for the empty subset.
-/
namespace MersenneSupport
namespace UnitaryCyclo
open Polynomial

/-- An even-index cyclotomic factor divides the plus binomial at its half-index. -/
theorem half_factor {e : ℕ} (he : 0<e) :
    cyclotomic (2*e) ℤ ∣ (X:ℤ[X])^e+1 := by
  have pos : 0<2*e := by omega
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / ((2*e:ℕ):ℂ))
  have prim : IsPrimitiveRoot z (2*e) := Complex.isPrimitiveRoot_exp (2*e) pos.ne'
  rw [cyclotomic_eq_minpoly prim pos]
  apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral pos)
  have sq : (z^e)^2=1 := by
    rw [← pow_mul,Nat.mul_comm e 2]
    exact prim.pow_eq_one
  have neg := (sq_eq_one_iff.mp sq).resolve_left (prim.pow_ne_one_of_pos_of_lt he.ne' (by omega))
  simpa using add_eq_zero_iff_eq_neg.mpr neg

/-- Any prime divisor of such a component reaches the full dyadic seed. -/
theorem reaches_seed {m e q : ℕ} (odd : Odd m) (em : e∣m)
    (h : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) : q∣2^m+1 := by
  have ep : 0<e := Nat.pos_of_dvd_of_pos em (Nat.pos_of_ne_zero (by rintro rfl; simp at odd))
  have ev := Polynomial.eval_dvd (x:=(2:ℤ)) (half_factor ep)
  have small : q∣2^e+1 := by
    have integer : (q:ℤ)∣(2:ℤ)^e+1 := by simpa using h.trans ev
    exact_mod_cast integer
  obtain ⟨k,rfl⟩ := em
  have ko := (Nat.odd_mul.mp odd).2
  rw [pow_mul]
  exact small.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^e) 1)

end UnitaryCyclo

namespace CyclotomicEight
open Polynomial Finset




theorem value_cast (d : ℕ) : ((fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d : ZMod 8)=(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d := by
  have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 8)) (cyclotomic (2*d) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at h
  simpa [] using h.symm

theorem squarefree_residue (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ p≠2) :
    (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) (∏ p∈S,p)=3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cyclotomic_two] <;> decide
  | @insert p S hp ih =>
    have h := pr p (mem_insert_self _ _)
    have hpS : ∀ q∈S, q.Prime ∧ q≠2 := fun q hq => pr q (mem_insert_of_mem hq)
    have previous := ih hpS
    let d := ∏ q∈S,q
    have dpos : 0<d := prod_pos fun q hq => (hpS q hq).1.pos
    have dprime : ¬p∣d := by
      intro dv
      have inside : p∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨h.1,dv,dpos.ne'⟩
      rw [show d.primeFactors=S from Nat.primeFactors_prod fun q hq => (hpS q hq).1] at inside
      exact hp inside
    have not2 : ¬p∣2 := fun dv => h.2 (((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left h.1.ne_one)
    have cop : ¬p∣2*d := fun dv => (h.1.dvd_mul.mp dv).elim not2 dprime
    have eq := congrArg (Polynomial.eval (2:ZMod 8)) (cyclotomic_expand_eq_cyclotomic_mul h.1 cop (ZMod 8))
    rw [expand_eval,eval_mul] at eq
    have pbig : 3≤p := by have := h.1.two_le; omega
    have zero : (2:ZMod 8)^p=0 := by
      rw [show p=3+(p-3) by omega,pow_add]
      rw [show (2:ZMod 8)^3=0 by decide,zero_mul]
    have one : (cyclotomic (2*d) (ZMod 8)).eval 0=1 := by
      rw [← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega)]
    change (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d=3 at previous
    change (cyclotomic (2*d) (ZMod 8)).eval ((2:ZMod 8)^p) =
      (cyclotomic (2*d*p) (ZMod 8)).eval 2 * (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d at eq
    rw [zero,one,previous] at eq
    have inverse : (3:ZMod 8)*3=1 := by decide
    have result := congrArg (fun x : ZMod 8 => x*3) eq
    simp only [one_mul,mul_assoc,inverse,mul_one] at result
    rw [prod_insert hp]
    change (cyclotomic (2*(p*d)) (ZMod 8)).eval 2=3
    rw [show 2*(p*d)=2*d*p by ring]
    simpa only [Nat.mul_assoc] using result.symm

theorem seed_class {m q : ℕ} (odd : Odd m) (pr : q.Prime) (hit : q∣2^m+1) :
    q%8=1 ∨ q%8=3 := by
  let _ : Fact q.Prime := ⟨pr⟩
  have mpos : m≠0 := by rintro rfl; simp at odd
  have d : 2∣2^m := dvd_pow_self 2 mpos
  have q2 : q≠2 := by
    rintro rfl
    omega
  obtain ⟨k,rfl⟩ := odd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have neg : (2 : ZMod q)^(2*k+1) = -1 := by linear_combination z
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  refine ⟨(2:ZMod q)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=(2*k+1)+1 by omega,pow_succ,neg]
  ring

theorem special {m d : ℕ} (odd : Odd m) (dm : d∣m) (res : (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d=3) :
    ∃ q : ℕ, q.Prime ∧ (q:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d ∧ q%8=3 := by
  let x := ((fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d).toNat
  have positive : 0<(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := cyclotomic_pos' _ (by decide)
  have cast : (x:ℤ)=(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := Int.toNat_of_nonneg positive.le
  have xpos : x≠0 := by intro z; rw [z] at cast; omega
  by_contra! no
  have collapse (L : List ℕ) (all : ∀ q∈L,(q:ZMod 8)=1) : (L.prod : ZMod 8)=1 := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.prod_cons,Nat.cast_mul]
      rw [all a List.mem_cons_self,ih (fun q hq => all q (List.mem_cons_of_mem _ hq)),one_mul]
  have each (q : ℕ) (mem : q∈x.primeFactorsList) : (q:ZMod 8)=1 := by
    have pr := Nat.prime_of_mem_primeFactorsList mem
    have dv := Nat.dvd_of_mem_primeFactorsList mem
    have di : (q:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := by rw [← cast]; exact_mod_cast dv
    have seed := UnitaryCyclo.reaches_seed odd dm di
    have one := (seed_class odd pr seed).resolve_right (no q pr di)
    exact (ZMod.natCast_eq_natCast_iff q 1 8).mpr (by simpa [Nat.ModEq] using one)
  have eq := collapse x.primeFactorsList each
  rw [Nat.prod_primeFactorsList xpos] at eq
  have ex : (x:ZMod 8)=3 := by exact_mod_cast (show ((x:ℤ):ZMod 8)=3 by rw [cast,value_cast,res])
  exact (by decide : (1:ZMod 8)≠3) (eq.symm.trans ex)

end CyclotomicEight
open Polynomial Finset

private theorem index_coprime {s M p : ℕ} (hs : Odd s) (hm : M+1=2^s)
    (hp : p.Prime) (hp2 : p ≠ 2) (hit : p ∣ 2^M+1) : ¬ p ∣ M := by
  intro hdiv
  let _ : Fact p.Prime := ⟨hp⟩
  have ha := (ZMod.natCast_eq_zero_iff M p).mpr hdiv
  have hb := (ZMod.natCast_eq_zero_iff _ p).mpr hit
  push_cast at hb
  have hx := congrArg (fun t : ℕ => (t : ZMod p)) hm
  push_cast at hx
  rw [ha, zero_add] at hx
  have hneg : (2 : ZMod p)^M = -1 := by linear_combination hb
  have eq : (-1 : ZMod p)^s = 1 := by
    rw [← hneg, ← pow_mul, Nat.mul_comm, pow_mul, ← hx, one_pow]
  rw [hs.neg_one_pow] at eq
  have hz : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -eq
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff ..).mp hz)).resolve_left hp.ne_one)

private theorem witness {s M : ℕ} (hs : Odd s) (hm : M+1=2^s)
    (ho : Odd M) {T : Finset ℕ} (sub : T ⊆ M.primeFactors) :
    ∃ p : ℕ, p.Prime ∧ p%8=3 ∧ p ∣ 2^M+1 ∧ orderOf (2:ZMod p) = 2*T.prod id := by
  classical
  let d := T.prod id
  have props (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ≠ 2 := by
    have mem := Nat.mem_primeFactors.mp (sub hq)
    exact ⟨mem.1, fun e => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (e ▸ mem.2.1))⟩
  have dm : d ∣ M := (Finset.prod_dvd_prod_of_subset T M.primeFactors id sub).trans (Nat.prod_primeFactors_dvd M)
  obtain ⟨p,hp,hv,hr⟩ := CyclotomicEight.special ho dm (CyclotomicEight.squarefree_residue T props)
  have hit := UnitaryCyclo.reaches_seed ho dm hv
  have hp2 : p≠2 := by omega
  have hnot := index_coprime hs hm hp hp2 hit
  have hn : ¬p ∣ 2*d := by
    intro hh
    rcases hp.dvd_mul.mp hh with h | h
    · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
    · exact hnot (h.trans dm)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero ((2*d : ℕ):ZMod p) := ⟨fun h => hn ((ZMod.natCast_eq_zero_iff ..).mp h)⟩
  have hrz : IsRoot (cyclotomic (2*d) (ZMod p)) 2 := by
    have he := cyclotomic.eval_apply (2:ℤ) (2*d) (Int.castRingHom (ZMod p))
    rw [IsRoot.def]
    change (cyclotomic (2*d) (ZMod p)).eval 2 = 0
    rw [show (2:ZMod p)=(Int.castRingHom (ZMod p)) (2:ℤ) by simp,he]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hv
  exact ⟨p,hp,hr,hit,(isRoot_cyclotomic_iff.mp hrz).eq_orderOf.symm⟩

theorem count {s : ℕ} (hs : 2 < s) (odd : Odd s) :
    ∃ P : Finset ℕ, 2 ^ ((2 : ℕ)^s-1).primeFactors.card-1 ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p≠3 ∧ p%8=3 ∧ p ∣ 1+(2^(2^s)+1) := by
  classical
  let M := 2^s-1
  have one : M+1=2^s := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have evenPower : Even ((2:ℕ)^s) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have ho : Odd M := by rw [← one] at evenPower; grind
  let D := M.primeFactors.powerset
  have w (T : Finset ℕ) (h : T ∈ D) := witness odd one ho (Finset.mem_powerset.mp h)
  let f (T : Finset ℕ) : ℕ := if h : T ∈ D then (w T h).choose else 0
  have spec {T : Finset ℕ} (h : T ∈ D) :
      (f T).Prime ∧ f T%8=3 ∧ f T ∣ 2^M+1 ∧ orderOf (2:ZMod (f T)) = 2*T.prod id := by
    have hf : f T = (w T h).choose := dif_pos h
    rw [hf]
    exact (w T h).choose_spec
  have inject : Set.InjOn f (D : Set (Finset ℕ)) := by
    intro U hu V hv eq
    have e := congrArg (fun p : ℕ => orderOf (2:ZMod p)) eq
    rw [(spec hu).2.2.2,(spec hv).2.2.2] at e
    have same : U.prod id = V.prod id := by omega
    have recover {T : Finset ℕ} (h : T ∈ D) : (T.prod id).primeFactors=T :=
      Nat.primeFactors_prod fun _ ht => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp h ht)
    exact (recover hu).symm.trans ((congrArg Nat.primeFactors same).trans (recover hv))
  let W := D.image f
  have cw : W.card=2^M.primeFactors.card := (Finset.card_image_of_injOn inject).trans (Finset.card_powerset _)
  refine ⟨W.erase 3, ?_, ?_⟩
  · change 2^M.primeFactors.card-1 ≤ _
    by_cases h : 3∈W
    · rw [Finset.card_erase_of_mem h,cw]
    · rw [Finset.erase_eq_of_notMem h,cw]; omega
  · intro p hp
    obtain ⟨h3,hw⟩ := Finset.mem_erase.mp hp
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hp,hr,hf,_⟩ := spec ht
    have he : 1+(2^(2^s)+1) = 2*(2^M+1) := by rw [← one,pow_succ]; ring
    exact ⟨hp,h3,hr,he ▸ dvd_mul_of_dvd_right hf 2⟩
end MersenneSupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro s hs ho
  exact MersenneSupport.count hs ho
