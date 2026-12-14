import OMAStatements.S_mo_390602
import Mathlib

open MvPolynomial OMA.S_mo_390602
open scoped BigOperators

private lemma evalSub {d : ℕ} (M : Mat d) (v : Fin d → ℂ) (p : Poly d) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [substitute]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, substitute, Matrix.mulVec, dotProduct] at *

private lemma avgInv {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d)
    (p : Poly d) (k : G) (v : Fin d → ℂ) :
    eval ((ρ k).mulVec v) (reynolds ρ p) = eval v (reynolds ρ p) := by
  classical
  simp only [reynolds, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    MvPolynomial.smul_eval, map_sum, evalSub, Matrix.mulVec_mulVec, ← map_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight k) (fun x => eval ((ρ x).mulVec v) p)

private lemma avgFix {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d)
    (p : Poly d) (h : ∀ (g : G) (v : Fin d → ℂ), eval ((ρ g).mulVec v) p = eval v p) :
    reynolds ρ p = p := by
  classical
  have eqn (g : G) : substitute (ρ g) p = p := MvPolynomial.funext (fun v => (evalSub _ _ _).trans (h g v))
  simp [reynolds, LinearMap.sum_apply, eqn, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Fintype.card_ne_zero]

private lemma degMon {d : ℕ} (M : Mat d) (e : Fin d →₀ ℕ) :
    (substitute M (monomial e 1)).totalDegree ≤ e.sum (fun _ k => k) := by
  classical
  simp only [substitute, aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.sum]
  apply le_trans (totalDegree_finsetProd _ _)
  apply Finset.sum_le_sum
  intro i hi
  apply le_trans (totalDegree_pow _ _)
  have h : (∑ j, C (M i j) * X j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j hj
    simpa using totalDegree_mul (C (M i j)) (X j)
  nlinarith [Nat.mul_le_mul_left (e i) h]

private lemma degAvg {G : Type} [Group G] [Fintype G] {d n : ℕ} (ρ : G →* Mat d)
    (e : Exponents d n) : averagedMonomial ρ e ∈ restrictTotalDegree (Fin d) ℂ n := by
  classical
  simp only [averagedMonomial, reynolds, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro g hg
  exact (mem_restrictTotalDegree _ _ _).2 ((degMon _ _).trans e.property)

private lemma avgSpan {G : Type} [Group G] [Fintype G] {d n : ℕ} (ρ : G →* Mat d)
    (p : Poly d) (hp : p.totalDegree ≤ n) : reynolds ρ p ∈ Submodule.span ℂ
      (Set.range (averagedMonomial (n := n) ρ)) := by
  classical
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  have hedeg : e.sum (fun _ k => k) ≤ n := (MvPolynomial.le_totalDegree he).trans hp
  let ee : Exponents d n := ⟨e, hedeg⟩
  have hm := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := averagedMonomial ρ) ee)
  have eqn : monomial e (coeff e p) = (coeff e p) • monomial e (1 : ℂ) := by simp [MvPolynomial.smul_monomial]
  rw [eqn, map_smul]
  exact Submodule.smul_mem _ _ hm

private lemma expFinite (d n : ℕ) : Finite (Exponents d n) := by
  classical
  have bd (e : Exponents d n) (i : Fin d) : e.val i ≤ n := by
    have h := Finsupp.single_le_sum e.val (g := fun _ k => k) (by intro x y; exact Nat.zero_le _) i
    simpa using h.trans e.property
  apply Finite.of_injective (β := Fin d → Fin (n+1)) (fun e i => ⟨e.val i, Nat.lt_succ_of_le (bd e i)⟩)
  intro x y h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

theorem OMA.solution : type_of% @OMA.S_mo_390602.main := by
  classical
  intro G _ _ d n ρ
  let f := averagedMonomial (n := n) ρ
  haveI := expFinite d n
  obtain ⟨B, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ f
  refine ⟨B, Finite.of_injective a ha, a, ha, hli, ?_⟩
  intro p
  change p ∈ Submodule.span ℂ (Set.range (f ∘ a)) ↔ _
  rw [hspan]
  constructor
  · intro hp
    have hdeg : Submodule.span ℂ (Set.range f) ≤ restrictTotalDegree (Fin d) ℂ n := by
      apply Submodule.span_le.2
      rintro _ ⟨e, rfl⟩
      exact degAvg _ _
    refine ⟨(mem_restrictTotalDegree _ _ _).1 (hdeg hp), ?_⟩
    intro g v
    induction hp using Submodule.span_induction with
    | mem x hx => obtain ⟨e,rfl⟩ := hx; exact avgInv _ _ _ _
    | zero => simp
    | add x y hx hy ihx ihy => simp [ihx,ihy]
    | smul r x hx ih => simp [MvPolynomial.smul_eval, ih]
  · rintro ⟨hdeg, hinv⟩
    simpa only [avgFix ρ p hinv] using avgSpan ρ p hdeg
