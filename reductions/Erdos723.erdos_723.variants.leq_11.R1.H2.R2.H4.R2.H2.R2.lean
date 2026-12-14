import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2
import Mathlib.LinearAlgebra.Dual.Lemmas

-- Credit: @Baelfur

/-! Reconstruct the support from the six switched twenty-point sets. The strict exceptional case recovers the omitted point as the center of the pencil of even lines. -/


/- Recover binary row coefficients from the parity condition in local H2. -/
open Finset Matrix
namespace WeightNineteen

/-- Every parity check vanishes on the support exactly when its indicator is a row sum. -/
theorem parity_iff_rowSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 2)) (S : Finset ι) :
    (∀ z : ι → ZMod 2, (∀ l, ∑ p, M l p * z p = 0) → ∑ p ∈ S, z p = 0) ↔
      ∃ a : ι → ZMod 2, ∀ p, (∑ l, a l * M l p) = if p ∈ S then 1 else 0 := by
  classical
  let v : ι → ZMod 2 := fun p => if p ∈ S then 1 else 0
  have pairing (z : ι → ZMod 2) : v ⬝ᵥ z = ∑ p ∈ S, z p := by
    simp [dotProduct, v, ite_mul]
  constructor
  · intro orth
    let W := LinearMap.range M.vecMulLinear
    suffices v ∈ W by
      obtain ⟨a, ha⟩ := this
      exact ⟨a, congrFun ha⟩
    apply (Submodule.Quotient.mk_eq_zero W).mp
    apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
    intro f
    let g := f.comp W.mkQ
    let z : ι → ZMod 2 := fun p => g (Pi.single p 1)
    have eval (x : ι → ZMod 2) : g x = x ⬝ᵥ z := by
      have decomp : x = ∑ p, x p • Pi.single p (1 : ZMod 2) := by
        ext q
        simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
      conv_lhs => rw [decomp, map_sum]
      simp [dotProduct, z]
    change g v = 0
    rw [eval, pairing]
    apply orth
    intro l
    change M.row l ⬝ᵥ z = 0
    rw [← eval]
    have mem : M.row l ∈ W := by
      change _ ∈ LinearMap.range M.vecMulLinear
      rw [range_vecMulLinear]
      exact Submodule.subset_span ⟨l, rfl⟩
    change f (Submodule.Quotient.mk (M.row l)) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr mem, map_zero]
  · rintro ⟨a, ha⟩ z hz
    have eq : a ᵥ* M = v := funext ha
    rw [← pairing, ← eq, ← Matrix.dotProduct_mulVec]
    have zero : M *ᵥ z = 0 := funext hz
    simp [zero]

theorem localH2_iff_noRowSum :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ a : Fin 111 → ZMod 2, ∀ p,
      (∑ l, a l * (if incidence l p = true then (1 : ZMod 2) else 0)) =
        if p ∈ S then 1 else 0 := by
  constructor <;> intro exclude I rows cols rp cp <;> dsimp only <;> rintro ⟨S, prof, h⟩
  · exact exclude I rows cols rp cp ⟨S, prof, (parity_iff_rowSum _ S).mpr h⟩
  · exact exclude I rows cols rp cp ⟨S, prof, (parity_iff_rowSum _ S).mp h⟩

end WeightNineteen



/- Identifying local H2 with the pinned public profile exclusion. -/
open Finset
namespace WeightNineteen

private def plainProfile : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S

/-- The 37 three-secants themselves represent the support. The local parity
condition therefore gives exactly the same exclusion as the public profile. -/
theorem localH2_iff_publicProfile :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
    plainProfile := by
  rw [localH2_iff_noRowSum]
  constructor
  · intro exclude I rows cols rp cp
    dsimp only
    rintro ⟨S, prof⟩
    let k l := (S.filter fun p => I l p = true).card
    refine exclude I rows cols rp cp ⟨S, prof, fun l => if k l = 3 then 1 else 0, ?_⟩
    intro p
    let d (j : ℕ) := (univ.filter fun l => k l = j ∧ I l p = true).card
    have eq : d 3 + 2 * d 5 = if p ∈ S then 9 else 4 := prof.2.2.2 p
    calc
      _ = ∑ l : Fin 111, (if k l = 3 ∧ I l p = true then (1 : ZMod 2) else 0) := by
        apply sum_congr rfl
        intro l _
        by_cases h : k l = 3 <;> simp [h]
      _ = (d 3 : ZMod 2) := by simp [d]
      _ = _ := by
        have castEq := congrArg (fun n : ℕ => (n : ZMod 2)) eq
        by_cases h : p ∈ S <;>
          simp only [h, if_true, if_false] <;> simpa [h, show (2 : ZMod 2) = 0 by decide, show (9 : ZMod 2) = 1 by decide,
            show (4 : ZMod 2) = 0 by decide] using castEq
  · intro exclude I rows cols rp cp
    dsimp only
    rintro ⟨S, prof, _⟩
    exact exclude I rows cols rp cp ⟨S, prof⟩

end WeightNineteen


/- Switch the support on a five-secant to obtain an even set of twenty points. -/
open Finset
namespace WeightNineteen

private abbrev X := Fin 111
private def traceOn (I : X → X → Bool) (S : Finset X) (l : X) :=
  S.filter fun p => I l p = true

/-- Toggle a five-secant. Its unique crossing with each other line determines
whether that line gains or loses a support point. -/
theorem fiveSecantSwitch (I : X → X → Bool) (S : Finset X) (t : X)
    (rows : ∀ l, (traceOn I univ l).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (size : S.card = 19) (five : (traceOn I S t).card = 5) :
    ∃ E : Finset X, E = univ.filter (fun p => (p ∈ S) ≠ (I t p = true)) ∧ E.card = 20 ∧ (traceOn I E t).card = 6 ∧
      ∀ m, m ≠ t → ∀ q, I m q = true → I t q = true →
        (traceOn I E m).card + (if q ∈ S then 2 else 0) =
          (traceOn I S m).card + 1 := by
  classical
  let E := univ.filter fun p => (p ∈ S) ≠ (I t p = true)
  have term (p : X) :
      (if p ∈ E then 1 else 0 : ℕ) + 2*(if p ∈ S ∧ I t p = true then 1 else 0) =
      (if p ∈ S then 1 else 0) + (if I t p then 1 else 0) := by
    by_cases h : p ∈ S <;> cases ht : I t p <;> simp [E,h,ht]
  have sumOn (U : Finset X) := sum_congr (s₁ := U) rfl (fun p _ => term p)
  have global := sumOn univ
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at global
  have common : (univ.filter fun p => p ∈ S ∧ I t p = true) = traceOn I S t := by
    ext; simp [traceOn]
  simp [common, size, five, ← show traceOn I univ t = univ.filter (fun p => I t p = true) from rfl, rows] at global
  have lineEq (m : X) :
      (traceOn I E m).card + 2*((traceOn I S m).filter fun p => I t p = true).card =
      (traceOn I S m).card + ((traceOn I univ m).filter fun p => I t p = true).card := by
    have restricted (U : Finset X) :
        ((traceOn I univ m).filter fun p => p ∈ U) = traceOn I U m := by
      ext; simp [traceOn,and_comm]
    have both : ((traceOn I univ m).filter fun p => p ∈ S ∧ I t p = true) =
        ((traceOn I S m).filter fun p => I t p = true) := by
      ext; simp [traceOn,and_comm,and_left_comm]
    simpa only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, restricted, both]
      using sumOn (traceOn I univ m)
  have atT := lineEq t
  simp [traceOn,filter_filter] at atT
  change (traceOn I E t).card + 2 * (traceOn I S t).card =
    (traceOn I S t).card + (traceOn I univ t).card at atT
  refine ⟨E,rfl,by omega,by rw [five,rows] at atT; omega,?_⟩
  intro m ne q mq tq
  have eq (U : Finset X) : ((traceOn I U m).filter fun p => I t p = true) =
      ({q} : Finset X).filter (fun p => p ∈ U) := by
    ext p
    simp only [traceOn,mem_filter,mem_singleton]
    constructor
    · rintro ⟨⟨hp,hm⟩,ht⟩
      exact ⟨(rp m t ne).unique ⟨hm,ht⟩ ⟨mq,tq⟩,hp⟩
    · rintro ⟨rfl,h⟩
      exact ⟨⟨h,mq⟩,tq⟩
  have h := lineEq m
  rw [eq,eq] at h
  by_cases hq : q ∈ S <;> simpa [Finset.filter_singleton,hq] using h

theorem localH2_iff_evenTwenty :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∀ t, k S t = 5 → ∃ E : Finset (Fin 111),
      E = univ.filter (fun p => (p ∈ S) ≠ (incidence t p = true)) ∧
      E.card = 20 ∧ k E t = 6 ∧
      (∀ m, k E m ∈ ({0,2,4,6} : Finset ℕ)) ∧
      ∀ m, m ≠ t → ∀ q, incidence m q = true → incidence t q = true →
        k E m + (if q ∈ S then 2 else 0) = k S m + 1 := by
  rw [localH2_iff_publicProfile]
  constructor <;> intro exc I rows cols rp cp <;> dsimp only
  · rintro ⟨S,prof,_⟩
    exact exc I rows cols rp cp ⟨S,prof⟩
  · rintro ⟨S,prof⟩
    apply exc I rows cols rp cp
    refine ⟨S,prof,?_⟩
    intro t five
    obtain ⟨E,switched,size,six,cross⟩ := fiveSecantSwitch I S t rows rp prof.1 five
    refine ⟨E,switched,size,six,?_,cross⟩
    intro m
    change (traceOn I E m).card ∈ _
    by_cases h : m = t
    · simp [h,six]
    obtain ⟨q,⟨mq,tq⟩,_⟩ := rp m t h
    have balance := cross m h q mq tq
    have types : (traceOn I S m).card = 1 ∨ (traceOn I S m).card = 3 ∨
        (traceOn I S m).card = 5 := prof.2.1 m
    simp only [mem_insert,mem_singleton]
    split at balance <;> omega

end WeightNineteen


/- Pairwise intersections of the six switched twenty-point sets. -/

open Finset
namespace WeightNineteen



/-- Two switches on distinct five-secants have ten common points. -/
theorem switchIntersection (I : X → X → Bool) (S E F : Finset X) (t u : X)
    (rows : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (ne : t ≠ u)
    (he : E = univ.filter (fun p => (p ∈ S) ≠ (I t p = true)))
    (hf : F = univ.filter (fun p => (p ∈ S) ≠ (I u p = true)))
    (se : E.card = 20) (sf : F.card = 20) : (E ∩ F).card = 10 := by
  classical
  obtain ⟨q,hq,unique⟩ := rp t u ne
  have both : univ.filter (fun p => I t p = true ∧ I u p = true) = {q} := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨unique p,fun h => h ▸ hq⟩
  have pt (p : X) :
      (if p ∈ E then 1 else 0 : ℕ) + (if p ∈ F then 1 else 0) +
          2*(if I t p = true ∧ I u p = true then 1 else 0) =
      (if I t p = true then 1 else 0) + (if I u p = true then 1 else 0) +
          2*(if p ∈ E ∩ F then 1 else 0) := by
    by_cases h : p ∈ S <;> cases ht : I t p <;> cases hu : I u p <;>
      simp [he,hf,h,ht,hu]
  have eq := sum_congr (s₁ := univ) rfl (fun p _ => pt p)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id,both,card_singleton,rows] at eq
  simp [se,sf] at eq
  rw [show univ.filter (fun x => x ∈ E ∧ x ∈ F) = E ∩ F by ext; simp] at eq
  omega

theorem localH2_iff_switchFamily :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ E : Fin 111 → Finset (Fin 111),
      (∀ t, k S t = 5 → E t = univ.filter (fun p => (p ∈ S) ≠ (incidence t p = true)) ∧
        (E t).card = 20 ∧ k (E t) t = 6 ∧ ∀ m, k (E t) m ∈ ({0,2,4,6} : Finset ℕ)) ∧
      ∀ t u, t ≠ u → k S t = 5 → k S u = 5 → (E t ∩ E u).card = 10 := by
  constructor
  · rw [localH2_iff_publicProfile]
    intro exc I rows cols rp cp
    dsimp only
    rintro ⟨S,prof,_⟩
    exact exc I rows cols rp cp ⟨S,prof⟩
  · rw [localH2_iff_evenTwenty]
    intro exc I rows cols rp cp
    dsimp only
    rintro ⟨S,prof,sw⟩
    let E (t : X) := univ.filter (fun p => (p ∈ S) ≠ (I t p = true))
    apply exc I rows cols rp cp
    refine ⟨S,prof,E,?_,?_⟩
    · intro t ht
      obtain ⟨_,rfl,h⟩ := sw t ht
      exact ⟨rfl,h.1,h.2.1,h.2.2.1⟩
    · intro t u ne ht hu
      obtain ⟨_,rfl,h⟩ := sw t ht
      obtain ⟨_,rfl,g⟩ := sw u hu
      exact switchIntersection I S (E t) (E u) t u rows rp ne rfl rfl h.1 g.1

end WeightNineteen


/- Recover the support from its six switches up to a unique four-fold point. -/

open Finset
namespace WeightNineteen

theorem localH2_iff_switchRecovery :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ E : Fin 111 → Finset (Fin 111),
      (∀ t, k S t = 5 → E t = univ.filter (fun p => (p ∈ S) ≠ (incidence t p = true)) ∧
        (E t).card = 20 ∧ k (E t) t = 6 ∧ ∀ m, k (E t) m ∈ ({0,2,4,6} : Finset ℕ)) ∧
      (∀ t u, t ≠ u → k S t = 5 → k S u = 5 → (E t ∩ E u).card = 10) ∧
      let freq p := (univ.filter fun t => k S t = 5 ∧ p ∈ E t).card
      (∀ p, p ∈ S ↔ 3 ≤ freq p ∨ d S p 5 = 4) ∧
        (S.filter fun p => d S p 5 = 4).card ≤ 1 := by
  rw [localH2_iff_switchFamily]
  constructor <;> intro exc I rows cols rp cp <;> dsimp only
  · rintro ⟨S,prof,E,h,pairs,_⟩
    exact exc I rows cols rp cp ⟨S,prof,E,h,pairs⟩
  · rintro ⟨S,prof,E,h,pairs⟩
    apply exc I rows cols rp cp
    refine ⟨S,prof,E,h,pairs,?_⟩
    classical
    let F := univ.filter fun t => (S.filter fun p => I t p = true).card = 5
    have size : F.card = 6 := prof.2.2.1.2.2
    let P (p : Fin 111) := F.filter fun t => I t p = true
    have deg p : P p = univ.filter (fun t => (S.filter fun q => I t q = true).card = 5 ∧ I t p = true) := by
      simp [P,F,filter_filter]
    constructor
    · intro p
      let W := F.filter fun t => p ∈ E t
      have eqW : W = univ.filter (fun t => (S.filter fun q => I t q = true).card = 5 ∧ p ∈ E t) := by
        simp [W,F,filter_filter]
      dsimp only
      rw [← eqW, ← deg]
      have budget := prof.2.2.2 p
      rw [← deg] at budget
      by_cases hp : p ∈ S
      · have partition : W = F.filter fun t => ¬ I t p = true := by
          apply filter_congr
          intro t ht
          rw [(h t (mem_filter.mp ht).2).1]
          simp [hp]
        have total := card_filter_add_card_filter_not (s := F) (fun t => I t p = true)
        rw [← partition,size] at total
        change (P p).card + W.card = 6 at total
        simp [hp] at budget ⊢
        omega
      · have same : W = P p := by
          apply filter_congr
          intro t ht
          rw [(h t (mem_filter.mp ht).2).1]
          simp [hp]
        rw [same]
        simp [hp] at budget ⊢
        omega
    · apply card_le_one.mpr
      intro p hp q hq
      by_contra ne
      have fourP := (mem_filter.mp hp).2
      have fourQ := (mem_filter.mp hq).2
      dsimp only at fourP fourQ
      rw [← deg] at fourP fourQ
      obtain ⟨t,_,unique⟩ := cp p q ne
      have common : P p ∩ P q ⊆ {t} := by
        intro u hu
        obtain ⟨hu,hv⟩ := mem_inter.mp hu
        exact mem_singleton.mpr (unique u ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩)
      have bound := card_le_card common
      have unionBound := card_le_card (union_subset (filter_subset _ F) (filter_subset _ F) :
        P p ∪ P q ⊆ F)
      have total := card_union_add_card_inter (P p) (P q)
      simp only [card_singleton] at bound
      omega

end WeightNineteen


/- Identify the exceptional support point by the even lines of the majority set. -/

open Finset
namespace WeightNineteen

theorem localH2_iff_majorityPencil :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ E : Fin 111 → Finset (Fin 111),
      (∀ t, k S t = 5 → E t = univ.filter (fun p => (p ∈ S) ≠ (incidence t p = true)) ∧
        (E t).card = 20 ∧ k (E t) t = 6 ∧ ∀ m, k (E t) m ∈ ({0,2,4,6} : Finset ℕ)) ∧
      (∀ t u, t ≠ u → k S t = 5 → k S u = 5 → (E t ∩ E u).card = 10) ∧
      let freq p := (univ.filter fun t => k S t = 5 ∧ p ∈ E t).card
      (∀ p, p ∈ S ↔ 3 ≤ freq p ∨ d S p 5 = 4) ∧
        (S.filter fun p => d S p 5 = 4).card ≤ 1 ∧
        let M := univ.filter fun p => 3 ≤ freq p
        (M = S ∨ ∃ x ∈ S, M = S.erase x ∧
          ∀ l, (k M l) % 2 = 0 ↔ incidence l x = true) := by
  rw [localH2_iff_switchRecovery]
  constructor <;> intro exc I rows cols rp cp <;> dsimp only
  · rintro ⟨S,prof,E,h,pairs,recov,bound,_⟩
    exact exc I rows cols rp cp ⟨S,prof,E,h,pairs,recov,bound⟩
  · rintro ⟨S,prof,E,h,pairs,recov,bound⟩
    apply exc I rows cols rp cp
    refine ⟨S,prof,E,h,pairs,recov,bound,?_⟩
    classical
    let M := univ.filter fun p => 3 ≤ (univ.filter fun t =>
      (S.filter fun q => I t q = true).card = 5 ∧ p ∈ E t).card
    change M = S ∨ _
    by_cases eq : M = S
    · exact Or.inl eq
    have sub : M ⊆ S := fun p hp => (recov p).2 (Or.inl (mem_filter.mp hp).2)
    obtain ⟨x,hx,miss⟩ := not_subset.mp (show ¬ S ⊆ M from fun z => eq (Subset.antisymm sub z))
    have exceptional (p) (hp : p ∈ S) (hm : p ∉ M) := ((recov p).1 hp).resolve_left
      (fun hf => hm (mem_filter.mpr ⟨mem_univ _,hf⟩))
    have erased : M = S.erase x := by
      ext p
      constructor
      · intro hp
        exact mem_erase.mpr ⟨fun e => miss (e ▸ hp),sub hp⟩
      · intro hp
        obtain ⟨ne,hs⟩ := mem_erase.mp hp
        by_contra hm
        exact ne (card_le_one.mp bound p (mem_filter.mpr ⟨hs,exceptional p hs hm⟩)
          x (mem_filter.mpr ⟨hx,exceptional x hx miss⟩))
    refine Or.inr ⟨x,hx,erased,?_⟩
    intro l
    change (M.filter _).card % 2 = 0 ↔ _
    rw [erased, filter_erase]
    have sizes := prof.2.1 l
    by_cases hit : I l x = true
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hx,hit⟩)]
      simp only [hit, iff_true]
      omega
    · have absent : x ∉ S.filter (fun p => I l p = true) := fun hp => hit (mem_filter.mp hp).2
      rw [erase_eq_of_notMem absent]
      apply iff_of_false _ hit
      rcases sizes with v | v | v <;> rw [v] <;> decide

end WeightNineteen

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R2

open Finset

def H1 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ E : Fin 111 → Finset (Fin 111),
      (∀ t, k S t = 5 → E t = univ.filter (fun p => (p ∈ S) ≠ (incidence t p = true)) ∧
        (E t).card = 20 ∧ k (E t) t = 6 ∧ ∀ m, k (E t) m ∈ ({0,2,4,6} : Finset ℕ)) ∧
      (∀ t u, t ≠ u → k S t = 5 → k S u = 5 → (E t ∩ E u).card = 10) ∧
      let freq p := (univ.filter fun t => k S t = 5 ∧ p ∈ E t).card
      (∀ p, p ∈ S ↔ 3 ≤ freq p ∨ d S p 5 = 4) ∧
        (S.filter fun p => d S p 5 = 4).card ≤ 1 ∧
        let M := univ.filter fun p => 3 ≤ freq p
        M = S

def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ E : Fin 111 → Finset (Fin 111),
      (∀ t, k S t = 5 → E t = univ.filter (fun p => (p ∈ S) ≠ (incidence t p = true)) ∧
        (E t).card = 20 ∧ k (E t) t = 6 ∧ ∀ m, k (E t) m ∈ ({0,2,4,6} : Finset ℕ)) ∧
      (∀ t u, t ≠ u → k S t = 5 → k S u = 5 → (E t ∩ E u).card = 10) ∧
      let freq p := (univ.filter fun t => k S t = 5 ∧ p ∈ E t).card
      (∀ p, p ∈ S ↔ 3 ≤ freq p ∨ d S p 5 = 4) ∧
        (S.filter fun p => d S p 5 = 4).card ≤ 1 ∧
        let M := univ.filter fun p => 3 ≤ freq p
        ∃ x ∈ S, M = S.erase x ∧
          ∀ l, (k M l) % 2 = 0 ↔ incidence l x = true

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 := by
  intro regular exceptional
  apply WeightNineteen.localH2_iff_majorityPencil.mpr
  intro I rows cols rp cp
  dsimp only
  rintro ⟨S, prof, E, switches, pairs, recovery, bound, branches⟩
  rcases branches with ordinary | special
  · exact regular I rows cols rp cp ⟨S, prof, E, switches, pairs, recovery, bound, ordinary⟩
  · exact exceptional I rows cols rp cp ⟨S, prof, E, switches, pairs, recovery, bound, special⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R2
