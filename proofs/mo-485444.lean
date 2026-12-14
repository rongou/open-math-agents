import OMAStatements.S_mo_485444
import Mathlib

-- Problem: mo-485444
-- Upstream: https://mathoverflow.net/questions/485444
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_485444
open OMA.S_mo_485444 Polynomial
variable {K : Type*} [Field K]

lemma degU (n : ℕ) : (chebyshevU K n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshevU]
  | one => simp [chebyshevU]
  | more n h g =>
    have hn : chebyshevU K (n+1) ≠ 0 := by
      intro e
      simp [e] at g
    rw [chebyshevU, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_mul hn, g]
    rw [natDegree_X_mul hn, g, h]
    omega

lemma values (x : K) (n : ℕ) :
    let u := fun i => (chebyshevU K i).eval x
    let d := fun i => (derivative (chebyshevU K i)).eval x
    (x^2-4)*d n = 2*(n+1 : K)*u (n+1) - (n+2 : K)*x*u n ∧
    (x^2-4)*d (n+1) = (n+1 : K)*x*u (n+1) - 2*(n+2 : K)*u n ∧
    u n ^ 2 + u (n+1)^2 - x*u n*u (n+1) = 1 := by
  induction n with
  | zero => simp [chebyshevU]; constructor <;> ring
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [Nat.cast_add, Nat.cast_one, chebyshevU,
      derivative_sub, derivative_mul, derivative_X, eval_add, eval_mul, eval_sub, eval_one, eval_X]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination b
    · linear_combination x*b - a
    · linear_combination c

lemma sepU [CharZero K] [IsAlgClosed K] (n : ℕ) : (chebyshevU K n).Separable := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (chebyshevU K n) (derivative (chebyshevU K n))]
  intro x
  change (chebyshevU K n).eval x ≠ 0 ∨ (derivative (chebyshevU K n)).eval x ≠ 0
  by_contra! h
  obtain ⟨a,_,c⟩ := values x n
  dsimp only at a c
  rw [h.1, h.2, mul_zero, mul_zero, sub_zero] at a
  have hn : 2 * ((n : K)+1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have e := (mul_eq_zero.mp a.symm).resolve_left hn
  simp [h.1,e] at c

lemma atTwo (n : ℕ) : (chebyshevU K n).eval 2 = (n : K)+1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshevU]
  | one => simp [chebyshevU]; ring
  | more n a b =>
    rw [chebyshevU, eval_sub, eval_mul, eval_X, a, b]
    push_cast
    ring

lemma spec (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) (r : ℕ) :
    t (cyclicIndec K p r) = (chebyshevU K (r-1)).eval (t (cyclicIndec K p 2)) := by
  have e : t.comp (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)) =
      aeval (t (cyclicIndec K p 2)) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  exact DFunLike.congr_fun e (chebyshevU K (r-1))

lemma liftRoot (p : ℕ) (x : K) (hx : (chebyshevU K (p-1)).eval x = 0) :
    ∃! t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = x := by
  have h : ∀ a ∈ cyclicGreenIdeal K p, aeval x a = 0 := by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_mul, show aeval x (chebyshevU K (p-1)) = 0 from hx, mul_zero, zero_mul]
  let t := Ideal.Quotient.liftₐ (cyclicGreenIdeal K p) (aeval x) h
  have ht : t (cyclicIndec K p 2) = x := aeval_X x
  refine ⟨t, ht, ?_⟩
  intro s hs
  apply Ideal.Quotient.algHom_ext K
  apply Polynomial.algHom_ext
  exact hs.trans ht.symm

lemma projective (p r : ℕ) (hr : 1 ≤ r) :
    cyclicIndec K p r * cyclicIndec K p p = (r : K) • cyclicIndec K p p := by
  let q := Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)
  have he : (chebyshevU K (r-1)).eval 2 = (r : K) := by
    rw [atTwo, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  have hd : X - 2 ∣ chebyshevU K (r-1) - C (r : K) := by
    have h : X - C (2 : K) ∣ chebyshevU K (r-1) - C ((chebyshevU K (r-1)).eval 2) :=
      X_sub_C_dvd_sub_C_eval
    simpa only [he, map_ofNat] using h
  have hz : q ((chebyshevU K (r-1) - C (r : K)) * chebyshevU K (p-1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (mul_dvd_mul_right hd _))
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hz
  refine hz.trans ?_
  exact (congrArg (· * cyclicIndec K p p) (q.commutes (r : K))).trans (Algebra.smul_def (r : K) (cyclicIndec K p p)).symm

lemma rootSet [CharZero K] [IsAlgClosed K] (n : ℕ) :
    ∃ S : Finset K, S.card = n ∧ ∀ x, x ∈ S ↔ (chebyshevU K n).eval x = 0 := by
  classical
  have hs := sepU (K := K) n
  refine ⟨(chebyshevU K n).roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, degU]
  · intro x
    rw [Multiset.mem_toFinset, mem_roots hs.ne_zero]
    rfl

end OMA.Aux_mo_485444

open OMA.S_mo_485444 OMA.Aux_mo_485444 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_485444.main := by
  intro K _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ t
    constructor
    · intro T U E h
      rw [map_sub, map_add, sub_eq_zero] at h
      exact h.symm
    intro P hP f k d hf hd
    have e := hP _ hd
    rw [map_sub, map_pow, map_one, sub_eq_zero] at e
    have iter : ∀ (n : ℕ) (M : A), t (f^[n] M) = t k ^ n * t M := by
      intro n M
      induction n with
      | zero => simp
      | succ n ih =>
        have h := hP _ (hf (f^[n] M))
        rw [map_sub, map_mul, sub_eq_zero] at h
        rw [Function.iterate_succ_apply', h, ih, pow_succ', mul_assoc]
    exact ⟨e, iter, fun M => by rw [iter, e, one_mul]⟩
  · intro p _
    refine ⟨?_, fun r hr _ => projective p r hr⟩
    intro r hr _
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm 2 n]
    unfold cyclicIndec
    simp only [show 2 - 1 = 1 from rfl, show n+2-1 = n+1 by omega,
      show n+1-1 = n by omega, Nat.add_sub_cancel, chebyshevU, map_sub, map_mul]
    ring
  · intro p _
    refine ⟨?_, liftRoot p⟩
    intro t
    refine ⟨fun r _ => spec p t r, ?_⟩
    have h1 : t (cyclicIndec K p 1) = 1 := by rw [spec]; simp [chebyshevU]
    rw [map_sub, map_add, h1, one_add_one_eq_two]
    by_cases h : t (cyclicIndec K p 2) = 2
    · left
      refine ⟨h, ?_, by rw [h, sub_self]⟩
      intro r hr _
      rw [spec, h, atTwo, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
    · right
      have e := congrArg t (projective (K := K) p 2 (by decide))
      rw [map_mul, map_smul, smul_eq_mul, Nat.cast_ofNat] at e
      have z := (mul_eq_zero.mp (show (t (cyclicIndec K p 2) - 2) * t (cyclicIndec K p p) = 0 by
        rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr h)
      exact ⟨(spec p t p).symm.trans z, z, sub_ne_zero.mpr (Ne.symm h)⟩
  · intro p hp
    have hs := rootSet (K := K) (p-1)
    refine ⟨hs, ?_⟩
    obtain ⟨S,hc,he⟩ := hs
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have ex := (he x).mp hx
    have ey := (he y).mp hy
    obtain ⟨s,hs,_⟩ := liftRoot p x ex
    obtain ⟨t,ht,_⟩ := liftRoot p y ey
    have a : s (cyclicIndec K p p) = 0 := by rw [spec, hs, ex]
    have b : t (cyclicIndec K p p) = 0 := by rw [spec, ht, ey]
    refine ⟨s,t,?_,a,by rw [hs,ht]; exact hxy⟩
    exact AlgHom.eqOn_adjoin_iff.mpr (Set.eqOn_singleton.mpr (a.trans b.symm))
