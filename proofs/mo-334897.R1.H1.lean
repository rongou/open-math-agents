import OMAReductions.R_mo_334897_R1

-- Step mo-334897.R1.H1 of reduction mo-334897.R1.
-- The body below is the ACCEPTED root proof proofs/mo-334897.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_334897, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_334897).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-
Crux. For every field k of characteristic zero, all A B : Weyl k and all c : k,
if c ≠ 0, weylMul A B - weylMul B A = Finsupp.single (0, 0) c, and
∀ p ∈ A.support, 0 < p.2, then ∀ p ∈ A.support, (p.1 : ℤ) - p.2 < 0.

The argument uses the polynomial representation and the weighted leading
commutator from the weight lemma in https://zenodo.org/records/24701228.
-/

open OMA.S_mo_334897 Polynomial
open scoped BigOperators
noncomputable section

namespace WeylProof
variable {k : Type*} [Field k]

-- The ordered monomial x^i y^j multiplies by X^i after taking j derivatives.
private def monOp (p : ℕ × ℕ) : Polynomial k →ₗ[k] Polynomial k :=
  (LinearMap.mulLeft k (X ^ p.1)).comp (derivative ^ p.2)

private def act : Weyl k →ₗ[k] (Polynomial k →ₗ[k] Polynomial k) :=
  Finsupp.linearCombination k monOp

private theorem monOp_apply (p : ℕ × ℕ) (f : Polynomial k) :
    monOp p f = X ^ p.1 * derivative^[p.2] f := by
  simp [monOp, Module.End.pow_apply]

private theorem act_apply (A : Weyl k) (f : Polynomial k) :
    act A f = ∑ p ∈ A.support, A p • (X ^ p.1 * derivative^[p.2] f) := by
  simp [act, Finsupp.linearCombination_apply, Finsupp.sum, monOp_apply]

private theorem act_scalar (c : k) (f : Polynomial k) :
    act (Finsupp.single (0, 0) c) f = c • f := by
  simp [act, Finsupp.linearCombination_single, monOp_apply]

private theorem monOp_comp (p q : ℕ × ℕ) (f : Polynomial k) :
    monOp p (monOp q f) =
      ∑ r ∈ Finset.range (min p.2 q.1 + 1),
        (p.2.choose r * q.1.descFactorial r : ℕ) •
          monOp (p.1 + q.1 - r, p.2 + q.2 - r) f := by
  simp only [monOp_apply]
  rw [mul_comm (X ^ q.1), iterate_derivative_mul_X_pow, Finset.mul_sum, min_comm q.1]
  apply Finset.sum_congr rfl
  intro r hr
  have h₁ : r ≤ p.2 := by have := Finset.mem_range.mp hr; omega
  have h₂ : r ≤ q.1 := by have := Finset.mem_range.mp hr; omega
  have hy : p.2 - r + q.2 = p.2 + q.2 - r := by omega
  have hx : p.1 + (q.1 - r) = p.1 + q.1 - r := by omega
  rw [← Function.iterate_add_apply, hy, ← hx, pow_add]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

private theorem act_mul (A B : Weyl k) (f : Polynomial k) :
    act (weylMul A B) f = act A (act B f) := by
  simp only [weylMul, Finsupp.sum, map_sum, LinearMap.sum_apply,
    act, Finsupp.linearCombination_single, LinearMap.smul_apply]
  conv_rhs =>
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, monOp_comp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  simp only [smul_eq_C_mul, nsmul_eq_mul, Nat.cast_mul, map_mul, C_eq_natCast]
  ring

private theorem act_comm {A B : Weyl k} {c : k}
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c) (f : Polynomial k) :
    act A (act B f) - act B (act A f) = c • f := by
  have hh := congrArg (fun E => act E f) h
  simpa only [map_sub, LinearMap.sub_apply, act_mul, act_scalar] using hh


private def shift (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private theorem act_one_of_axis_zero (A : Weyl k)
    (hA : ∀ p ∈ A.support, 0 < p.2) : act A 1 = 0 := by
  rw [act_apply]
  exact Finset.sum_eq_zero fun p hp => by simp [iterate_derivative_one (hA p hp)]

private theorem act_coeff (A : Weyl k) (f : Polynomial k) (m : ℕ) :
    (act A f).coeff m = ∑ p ∈ A.support, if p.1 ≤ m then
      A p * ((m - p.1 + p.2).descFactorial p.2 : k) * f.coeff (m - p.1 + p.2) else 0 := by
  classical
  simp only [act_apply, finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_X_pow_mul']
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h <;> simp [coeff_iterate_derivative, nsmul_eq_mul, mul_assoc]

-- A nonnegative maximal shift preserves or raises sufficiently large degrees.
private theorem exists_large_natDegree_act [CharZero k] (A : Weyl k)
    (a : ℕ × ℕ) (ha : a ∈ A.support) (ha₀ : 0 ≤ shift a)
    (ha_max : ∀ p ∈ A.support, shift p ≤ shift a) :
    ∃ N : ℕ, ∀ f : Polynomial k, f ≠ 0 → N ≤ f.natDegree →
      act A f ≠ 0 ∧ f.natDegree ≤ (act A f).natDegree := by
  classical
  let T := A.support.filter (fun p => shift p = shift a)
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image T Prod.snd ⟨a, haT⟩
  let P : Polynomial k := ∑ p ∈ T, C (A p) * descPochhammer k p.2
  have hP : P ≠ 0 := by
    apply ne_of_apply_ne (fun f : Polynomial k => f.coeff b.2)
    simp only [P, finsetSum_coeff, coeff_zero, coeff_C_mul]
    rw [Finset.sum_eq_single_of_mem b hb]
    · have H : (descPochhammer k b.2).Monic := monic_descPochhammer k b.2
      have hc := H.coeff_natDegree
      rw [descPochhammer_natDegree] at hc
      simpa [hc] using Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hb).1
    · intro p hp hpb
      have hlt : p.2 < b.2 := by
        have hle := hbmax p hp
        have h₁ := (Finset.mem_filter.mp hp).2
        have h₂ := (Finset.mem_filter.mp hb).2
        by_contra! h
        apply hpb
        apply Prod.ext <;> dsimp [shift] at * <;> omega
      rw [coeff_eq_zero_of_natDegree_lt (by simpa [descPochhammer_natDegree] using hlt),
        mul_zero]
  have hfinite : {n : ℕ | P.eval (n : k) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hP).preimage
      (show Function.Injective (fun n : ℕ => (n : k)) from Nat.cast_injective).injOn
  obtain ⟨M, hM⟩ := hfinite.bddAbove
  let N := max (M + 1) (A.support.sup Prod.fst)
  refine ⟨N, fun f hf hn => ?_⟩
  let m := f.natDegree + (shift a).toNat
  have hm : f.natDegree ≤ m := Nat.le_add_right _ _
  have hcast : ((shift a).toNat : ℤ) = shift a := Int.toNat_of_nonneg ha₀
  have hmcast : (m : ℤ) = (f.natDegree : ℤ) + shift a := by
    change (↑(f.natDegree + (shift a).toNat) : ℤ) = _
    rw [Nat.cast_add, hcast]
  have h_eval : P.eval (f.natDegree : k) ≠ 0 := by
    intro h
    have hM' := hM (show f.natDegree ∈ {n : ℕ | P.eval (n : k) = 0} from h)
    dsimp [N] at hn
    omega
  have hformula : (act A f).coeff m = P.eval (f.natDegree : k) * f.leadingCoeff := by
    rw [act_coeff]
    have h₁ (p : ℕ × ℕ) (hp : p ∈ A.support) : p.1 ≤ m :=
      (Finset.le_sup (f := Prod.fst) hp).trans ((le_max_right _ _).trans (hn.trans hm))
    simp only [P, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
    rw [Finset.sum_mul]
    simp only [T, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [if_pos (h₁ p hp)]
    have hle := ha_max p hp
    by_cases he : shift p = shift a
    · rw [if_pos he]
      have heq : m - p.1 + p.2 = f.natDegree := by
        have := h₁ p hp
        unfold shift at he hmcast
        omega
      rw [heq, coeff_natDegree]
    · rw [if_neg he]
      have hlt : f.natDegree < m - p.1 + p.2 := by
        have := h₁ p hp
        unfold shift at he hle hmcast
        omega
      rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hcoeff : (act A f).coeff m ≠ 0 := by
    rw [hformula]
    exact mul_ne_zero h_eval (leadingCoeff_ne_zero.mpr hf)
  exact ⟨fun h => hcoeff (by simp [h]), hm.trans (le_natDegree_of_ne_zero hcoeff)⟩

-- The cyclic vectors have unbounded degrees, even though each is killed by a power of U.
private theorem cyclic_unbounded [CharZero k]
    (U V : Polynomial k →ₗ[k] Polynomial k) {c : k} (hc : c ≠ 0)
    (h : ∀ f, U (V f) - V (U f) = c • f) (hU : U 1 = 0) :
    ∀ N : ℕ, ∃ n : ℕ, (V ^ n) 1 ≠ 0 ∧ N ≤ ((V ^ n) 1).natDegree ∧
      (U ^ (n + 1)) ((V ^ n) 1) = 0 := by
  classical
  let f : ℕ → Polynomial k := fun n => (V ^ n) 1
  have hstep (n : ℕ) : U (f (n + 1)) = (c * (n + 1 : ℕ)) • f n := by
    induction n with
    | zero =>
      have hh := h (1 : Polynomial k)
      simpa [f, hU] using hh
    | succ n ih =>
      have hV (m : ℕ) : V (f m) = f (m + 1) := by simp [f, pow_succ', Module.End.mul_apply]
      rw [← hV, sub_eq_iff_eq_add.mp (h (f (n + 1))), ih, map_smul, hV,
        ← add_smul]
      congr 1
      push_cast
      ring
  have hkill (m n : ℕ) (hmn : n < m) : (U ^ m) (f n) = 0 := by
    induction m generalizing n with
    | zero => omega
    | succ m ih =>
      cases n with
      | zero => simp [f, pow_succ, Module.End.mul_apply, hU]
      | succ n =>
        rw [pow_succ, Module.End.mul_apply, hstep, map_smul, ih n (by omega), smul_zero]
  have hnonzero (n : ℕ) : (U ^ n) (f n) ≠ 0 := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, hstep, map_smul]
      exact smul_ne_zero (mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))) ih
  have hli : LinearIndependent k f := by
    rw [linearIndependent_iff']
    intro s g hg
    by_contra! hn
    let T := s.filter fun n => g n ≠ 0
    have hT : T.Nonempty := by
      obtain ⟨i, hi, hgi⟩ := hn
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    let m := T.max' hT
    have hm : m ∈ T := Finset.max'_mem _ _
    have hg' : ∑ i ∈ T, g i • f i = 0 := by
      simp only [T, Finset.sum_filter]
      convert hg using 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hgi : g i = 0 <;> simp [hgi]
    have hh := congrArg (fun P : Polynomial k => (U ^ m) P) hg'
    simp only [map_sum, map_smul, map_zero] at hh
    rw [Finset.sum_eq_single_of_mem m hm] at hh
    · exact smul_ne_zero (Finset.mem_filter.mp hm).2 (hnonzero m) hh
    · intro i hi him
      have hi' := Finset.le_max' T i hi
      simp [hkill m i (lt_of_le_of_ne hi' him)]
  intro N
  by_cases H : ∀ n, (f n).natDegree < N
  swap
  · push_neg at H
    obtain ⟨n, hn⟩ := H
    have hfne : f n ≠ 0 := fun hz => hnonzero n (by rw [hz, map_zero])
    exact ⟨n, hfne, hn, hkill (n + 1) n (by omega)⟩
  have hf (n : ℕ) : f n ∈ degreeLT k N :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (H n)))
  let g : ℕ → degreeLT k N := fun n => ⟨f n, hf n⟩
  have hg : LinearIndependent k g := LinearIndependent.of_comp (degreeLT k N).subtype hli
  letI : Module.Finite k (degreeLT k N) :=
    Module.Finite.of_surjective (degreeLTEquiv k N).symm.toLinearMap
      (degreeLTEquiv k N).symm.surjective
  exact (Module.Finite.not_linearIndependent_of_infinite g hg).elim

private theorem strict_negative_shift [CharZero k] {A B : Weyl k} {c : k}
    (hc : c ≠ 0) (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    (hA : ∀ p ∈ A.support, 0 < p.2) :
    ∀ p ∈ A.support, shift p < 0 := by
  classical
  intro p hp
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image A.support shift ⟨p, hp⟩
  by_contra! h'
  have ha₀ := h'.trans (hamax p hp)
  obtain ⟨N, hN⟩ := exists_large_natDegree_act A a ha ha₀ hamax
  let U := act A
  let V := act B
  have hU : U 1 = 0 := act_one_of_axis_zero A hA
  obtain ⟨n, hf, hn, hz⟩ := cyclic_unbounded U V hc (act_comm h) hU N
  let f : Polynomial k := (V ^ n) 1
  have hiter (m : ℕ) : U^[m] f ≠ 0 ∧ N ≤ (U^[m] f).natDegree := by
    induction m with
    | zero => exact ⟨hf, hn⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hN _ ih.1 ih.2).1, ih.2.trans (hN _ ih.1 ih.2).2⟩
  exact (hiter (n + 1)).1 (by simpa only [f, Module.End.pow_apply] using hz)

private def exponent (p q : ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  (p.1 + q.1 - r, p.2 + q.2 - r)

private def coefficient (p q : ℕ × ℕ) (r : ℕ) : ℕ :=
  p.2.choose r * q.1.descFactorial r

private def contractionBound (p q : ℕ × ℕ) : ℕ :=
  min (p.1 + q.1) (p.2 + q.2)

private theorem exponent_comm (p q : ℕ × ℕ) (r : ℕ) :
    exponent q p r = exponent p q r := by
  simp [exponent, add_comm]

private theorem contractionBound_comm (p q : ℕ × ℕ) :
    contractionBound q p = contractionBound p q := by
  simp [contractionBound, add_comm]

private theorem weylMul_wide (A B : Weyl k) :
    weylMul A B = ∑ p ∈ A.support, ∑ q ∈ B.support,
      ∑ r ∈ Finset.range (contractionBound p q + 1),
        Finsupp.single (exponent p q r) (A p * B q * (coefficient p q r : k)) := by
  classical
  unfold weylMul Finsupp.sum
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_subset ?_ ?_
  · apply Finset.range_mono
    unfold contractionBound
    omega
  · intro r _ hr
    have h : min p.2 q.1 < r := by
      have hn : ¬ r < min p.2 q.1 + 1 := fun hh => hr (Finset.mem_range.mpr hh)
      omega
    rcases lt_or_ge p.2 q.1 with h' | h'
    · have : p.2 < r := by omega
      simp [coefficient, Nat.choose_eq_zero_of_lt this]
    · have : q.1 < r := by omega
      simp [coefficient, Nat.descFactorial_eq_zero_iff_lt.mpr this]

-- The terms with zero contractions cancel in the commutator.
private theorem comm_coeff (A B : Weyl k) (e : ℕ × ℕ) :
    (weylMul A B - weylMul B A) e =
      ∑ p ∈ A.support, ∑ q ∈ B.support, ∑ s ∈ Finset.range (contractionBound p q),
        if e = exponent p q (s + 1) then
          A p * B q * ((coefficient p q (s + 1) : k) - (coefficient q p (s + 1) : k))
        else 0 := by
  classical
  simp only [weylMul_wide, Finsupp.sub_apply, Finsupp.finset_sum_apply]
  rw [Finset.sum_comm (s := B.support) (t := A.support)]
  simp only [exponent_comm, contractionBound_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have hzero : coefficient p q 0 = 1 := by simp [coefficient]
  have hzero' : coefficient q p 0 = 1 := by simp [coefficient]
  simp only [hzero, hzero', Nat.cast_one, mul_one, Finsupp.single_apply]
  rw [show (if exponent p q 0 = e then A p * B q else 0) -
      (if exponent p q 0 = e then B q * A p else 0) = 0 by split <;> simp [mul_comm],
    add_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases he : e = exponent p q (s + 1)
  · simp [he]
    ring
  · have he' := Ne.symm he
    simp [he, he']

private theorem comm_const_congr {A A' B : Weyl k}
    (h : ∀ p : ℕ × ℕ, p ≠ (0, 0) → A p = A' p) :
    weylMul A B - weylMul B A = weylMul A' B - weylMul B A' := by
  classical
  ext e
  rw [comm_coeff, comm_coeff]
  let S := A.support ∪ A'.support
  have H (E : Weyl k) (hE : E.support ⊆ S) :
      (∑ p ∈ E.support, ∑ q ∈ B.support, ∑ s ∈ Finset.range (contractionBound p q),
        if e = exponent p q (s + 1) then
          E p * B q * ((coefficient p q (s + 1) : k) - (coefficient q p (s + 1) : k))
        else 0) =
      ∑ p ∈ S, ∑ q ∈ B.support, ∑ s ∈ Finset.range (contractionBound p q),
        if e = exponent p q (s + 1) then
          E p * B q * ((coefficient p q (s + 1) : k) - (coefficient q p (s + 1) : k))
        else 0 := by
    refine Finset.sum_subset hE fun p _ hp => ?_
    simp [Finsupp.notMem_support_iff.mp hp]
  rw [H A Finset.subset_union_left, H A' Finset.subset_union_right]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p = (0, 0)
  · subst p
    simp [coefficient, Nat.choose_eq_zero_of_lt, Nat.descFactorial_eq_zero_iff_lt]
  · rw [h p hp]

section Weight

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

-- Positive contractions can reach the leading coefficient only from the leading pair.
private theorem comm_at_leading (A B : Weyl k) (w : ℕ × ℕ → G) (d : G)
    (hd : 0 ≤ d)
    (hw : ∀ p q r, r ≤ contractionBound p q →
      w (exponent p q r) = w p + w q - r • d)
    (a b : ℕ × ℕ) (ha : a ∈ A.support) (hb : b ∈ B.support)
    (hA : ∀ p ∈ A.support, p ≠ a → w p < w a)
    (hB : ∀ q ∈ B.support, q ≠ b → w q < w b)
    (hbound : 0 < contractionBound a b) :
    (weylMul A B - weylMul B A) (exponent a b 1) =
      A a * B b * ((a.2 : k) * b.1 - (b.2 : k) * a.1) := by
  classical
  rw [comm_coeff, Finset.sum_eq_single_of_mem a ha]
  · rw [Finset.sum_eq_single_of_mem b hb]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hbound)]
      · simp [coefficient, Nat.descFactorial_one, Nat.cast_mul]
      · intro s hs hs0
        have hh : s + 1 ≤ contractionBound a b := by simpa using hs
        have hne : exponent a b 1 ≠ exponent a b (s + 1) := by
          intro h
          have he := congrArg Prod.fst h
          dsimp [exponent] at he
          have hcb := min_le_left (a.1 + b.1) (a.2 + b.2)
          change contractionBound a b ≤ a.1 + b.1 at hcb
          omega
        simp [hne]
    · intro q hq hqa
      have hq' := hB q hq hqa
      apply Finset.sum_eq_zero
      intro s hs
      have hh : s + 1 ≤ contractionBound a q := by simpa using hs
      have hle : d ≤ (s + 1) • d := by simpa using (nsmul_le_nsmul_left hd (show 1 ≤ s + 1 by omega))
      have hlt : w (exponent a q (s + 1)) < w (exponent a b 1) := by
        rw [hw _ _ _ hh, hw _ _ _ (by omega), one_nsmul]
        exact (sub_lt_sub_right (add_lt_add_of_le_of_lt le_rfl hq') _).trans_le (sub_le_sub_left hle _)
      have hne : exponent a b 1 ≠ exponent a q (s + 1) :=
        fun h => (ne_of_gt hlt) (congrArg w h)
      simp [hne]
  · intro p hp hpa
    have hp' := hA p hp hpa
    apply Finset.sum_eq_zero
    intro q hq
    have hq' : w q ≤ w b := by
      by_cases h : q = b
      · simp [h]
      · exact (hB q hq h).le
    apply Finset.sum_eq_zero
    intro s hs
    have hh : s + 1 ≤ contractionBound p q := by simpa using hs
    have hle : d ≤ (s + 1) • d := by simpa using (nsmul_le_nsmul_left hd (show 1 ≤ s + 1 by omega))
    have hlt : w (exponent p q (s + 1)) < w (exponent a b 1) := by
      rw [hw _ _ _ hh, hw _ _ _ (by omega), one_nsmul]
      exact (sub_lt_sub_right (add_lt_add_of_lt_of_le hp' hq') _).trans_le
        (sub_le_sub_left hle _)
    have hne : exponent a b 1 ≠ exponent p q (s + 1) :=
      fun h => (ne_of_gt hlt) (congrArg w h)
    simp [hne]

end Weight

private def weight (u v : ℚ) (byX : Bool) (p : ℕ × ℕ) : ℚ ×ₗ ℚ :=
  toLex (u * p.1 + v * p.2, if byX then p.1 else p.2)

private theorem weight_exponent (u v : ℚ) (byX : Bool) (p q : ℕ × ℕ) (r : ℕ)
    (hr : r ≤ contractionBound p q) :
    weight u v byX (exponent p q r) =
      weight u v byX p + weight u v byX q - r • toLex (u + v, (1 : ℚ)) := by
  have hx : r ≤ p.1 + q.1 := hr.trans (min_le_left _ _)
  have hy : r ≤ p.2 + q.2 := hr.trans (min_le_right _ _)
  apply ofLex.injective
  cases byX <;> apply Prod.ext <;>
    simp [weight, exponent, ← toLex_add, ← toLex_sub, nsmul_eq_mul, Nat.cast_sub hx,
      Nat.cast_sub hy] <;> ring

private theorem weight_injective {u v : ℚ} {byX : Bool}
    (h : if byX then v ≠ 0 else u ≠ 0) : Function.Injective (weight u v byX) := by
  intro p q hpq
  have h' := toLex.injective hpq
  have h₁ := congrArg Prod.fst h'
  have h₂ := congrArg Prod.snd h'
  cases byX <;> dsimp [weight] at h₁ h₂ h
  · have hs : p.2 = q.2 := by exact_mod_cast h₂
    rw [hs] at h₁
    have hF : (p.1 : ℚ) = q.1 := mul_left_cancel₀ h (add_right_cancel h₁)
    exact Prod.ext (by exact_mod_cast hF) hs
  · have hf : p.1 = q.1 := by exact_mod_cast h₂
    rw [hf] at h₁
    have hS : (p.2 : ℚ) = q.2 := mul_left_cancel₀ h (add_left_cancel h₁)
    exact Prod.ext hf (by exact_mod_cast hS)

private theorem weight_le_primary {u v : ℚ} {byX : Bool} {p q : ℕ × ℕ}
    (h : weight u v byX p ≤ weight u v byX q) :
    u * p.1 + v * p.2 ≤ u * q.1 + v * q.2 :=
  (Prod.Lex.toLex_le_toLex'.mp h).1

private theorem comm_support_pair {A B : Weyl k} {c : k} (hc : c ≠ 0)
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c) :
    ∃ p ∈ A.support, ∃ q ∈ B.support, (p.1 : ℤ) - p.2 + ((q.1 : ℤ) - q.2) = 0 := by
  classical
  have hn : (weylMul A B - weylMul B A) (0, 0) ≠ 0 := by simpa [h] using hc
  rw [comm_coeff] at hn
  obtain ⟨p, hp, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨q, hq, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨s, hs, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have he : (0, 0) = exponent p q (s + 1) := by
    by_contra hne
    simp [hne] at hn
  have hs' : s + 1 ≤ contractionBound p q := by simpa using hs
  have hx := hs'.trans (min_le_left (p.1 + q.1) (p.2 + q.2))
  have hy := hs'.trans (min_le_right (p.1 + q.1) (p.2 + q.2))
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  refine ⟨p, hp, q, hq, ?_⟩
  dsimp [exponent] at h₁ h₂
  omega

private theorem weight_max {u v : ℚ} {byX : Bool} {S : Finset (ℕ × ℕ)}
    (hS : S.Nonempty) (hinj : if byX then v ≠ 0 else u ≠ 0) :
    ∃ a ∈ S, (∀ p ∈ S, weight u v byX p ≤ weight u v byX a) ∧
      (∀ p ∈ S, p ≠ a → weight u v byX p < weight u v byX a) := by
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image S (weight u v byX) hS
  exact ⟨a, ha, hamax, fun p hp hne => lt_of_le_of_ne (hamax p hp)
    (fun he => hne (weight_injective hinj he))⟩

private theorem leading_collision [CharZero k] {A B : Weyl k} {c : k}
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    {u v : ℚ} {byX : Bool} (hd : 0 ≤ u + v)
    {a b : ℕ × ℕ} (ha : a ∈ A.support) (hb : b ∈ B.support)
    (hA : ∀ p ∈ A.support, p ≠ a → weight u v byX p < weight u v byX a)
    (hB : ∀ q ∈ B.support, q ≠ b → weight u v byX q < weight u v byX b)
    (hdet : (b.2 : ℚ) * a.1 < (a.2 : ℚ) * b.1) :
    a.1 + b.1 = 1 ∧ a.2 + b.2 = 1 := by
  have hd' : 0 ≤ (toLex (u + v, (1 : ℚ)) : ℚ ×ₗ ℚ) := by
    change toLex (0, 0) ≤ toLex (u + v, 1)
    exact Prod.Lex.toLex_le_toLex'.mpr ⟨hd, fun _ => zero_le_one⟩
  have hpos : 0 < a.2 * b.1 := by
    exact_mod_cast (mul_nonneg (Nat.cast_nonneg b.2) (Nat.cast_nonneg a.1)).trans_lt hdet
  have hbnd : 0 < contractionBound a b := by
    have h₁ : 0 < a.2 := Nat.pos_of_ne_zero (fun he => by simp [he] at hpos)
    have h₂ : 0 < b.1 := Nat.pos_of_ne_zero (fun he => by simp [he] at hpos)
    unfold contractionBound
    omega
  have H := comm_at_leading A B _ _ hd' (weight_exponent u v byX) a b ha hb hA hB hbnd
  have hnonzero : (a.2 : k) * b.1 - (b.2 : k) * a.1 ≠ 0 := by
    intro he
    have hh : a.2 * b.1 = b.2 * a.1 := by exact_mod_cast sub_eq_zero.mp he
    have hh' : (a.2 : ℚ) * b.1 = (b.2 : ℚ) * a.1 := by exact_mod_cast hh
    exact (ne_of_gt hdet) hh'
  have hne : (weylMul A B - weylMul B A) (exponent a b 1) ≠ 0 := H.trans_ne
    (mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)) hnonzero)
  have he : exponent a b 1 = (0, 0) := by
    by_contra hneq
    simp [h, Finsupp.single_apply, Ne.symm hneq] at hne
  have hx := hbnd.trans_le (min_le_left (a.1 + b.1) (a.2 + b.2))
  have hy := hbnd.trans_le (min_le_right (a.1 + b.1) (a.2 + b.2))
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp [exponent] at h₁ h₂
  omega

private theorem shift_leading [CharZero k] {A B : Weyl k} {c : k} (hc : c ≠ 0)
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    (hshift : ∀ p ∈ A.support, p.1 < p.2) :
    (0, 1) ∈ A.support ∧ (1, 0) ∈ B.support ∧
      ∀ p ∈ A.support, p ≠ (0, 1) → p.1 + 2 ≤ p.2 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := comm_support_pair hc h
  obtain ⟨a, ha, ha_max, ha_lt⟩ := weight_max (u := 1) (v := -1) (byX := true)
    ⟨p, hp⟩ (by norm_num)
  obtain ⟨b, hb, hb_max, hb_lt⟩ := weight_max (u := 1) (v := -1) (byX := true)
    ⟨q, hq⟩ (by norm_num)
  have ha_neg : (a.1 : ℚ) < a.2 := by exact_mod_cast hshift a ha
  have hab : 0 ≤ (a.1 : ℚ) - a.2 + ((b.1 : ℚ) - b.2) := by
    have hpa := weight_le_primary (ha_max p hp)
    have hqb := weight_le_primary (hb_max q hq)
    have hh : (p.1 : ℚ) - p.2 + ((q.1 : ℚ) - q.2) = 0 := by exact_mod_cast hpq
    linarith
  have hb_pos : (b.2 : ℚ) < b.1 := by linarith
  have ha_pos : (0 : ℚ) < a.2 := (Nat.cast_nonneg a.1).trans_lt ha_neg
  have hdet : (b.2 : ℚ) * a.1 < (a.2 : ℚ) * b.1 := calc
    (b.2 : ℚ) * a.1 ≤ (b.2 : ℚ) * a.2 := mul_le_mul_of_nonneg_left ha_neg.le (Nat.cast_nonneg _)
    _ < _ := by simpa [mul_comm] using (mul_lt_mul_of_pos_right hb_pos ha_pos)
  obtain ⟨h₁, h₂⟩ := leading_collision h (by norm_num) ha hb ha_lt hb_lt hdet
  have hh₁ := hshift a ha
  have hh₂ : b.2 < b.1 := by exact_mod_cast hb_pos
  have hA : a = (0, 1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hB : b = (1, 0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
  subst a
  subst b
  refine ⟨ha, hb, fun p hp hne => ?_⟩
  have hh := Prod.Lex.toLex_lt_toLex.mp (ha_lt p hp hne)
  have hp' := hshift p hp
  change (1 : ℚ) * p.1 + (-1) * p.2 < 1 * 0 + (-1) * 1 ∨
    ((1 : ℚ) * p.1 + (-1) * p.2 = 1 * 0 + (-1) * 1 ∧ (p.1 : ℚ) < 0) at hh
  rcases hh with hh | ⟨_, hh⟩
  · have he : (p.1 : ℚ) + 1 < p.2 := by linarith
    have he' : p.1 + 1 < p.2 := by exact_mod_cast he
    omega
  · exact (not_lt_of_ge (Nat.cast_nonneg p.1) hh).elim

-- This slope puts y and a term involving x on the same leading face.
private theorem only_y_powers [CharZero k] {A B : Weyl k} {c : k}
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    (hA : (0, 1) ∈ A.support) (hB : (1, 0) ∈ B.support)
    (hshift : ∀ p ∈ A.support, p ≠ (0, 1) → p.1 + 2 ≤ p.2) :
    ∀ p ∈ A.support, p.1 = 0 := by
  classical
  intro p hp
  by_contra hpx
  let S := A.support.filter (fun q => 0 < q.1)
  let ratio (q : ℕ × ℕ) : ℚ := ((q.2 : ℚ) - 1) / q.1
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero hpx⟩⟩
  obtain ⟨a₀, ha₀, ha₀min⟩ := Finset.exists_min_image S ratio hS
  let ρ := ratio a₀
  have ha₀x : 0 < a₀.1 := (Finset.mem_filter.mp ha₀).2
  have ha₀support : a₀ ∈ A.support := (Finset.mem_filter.mp ha₀).1
  have ha₀y : (a₀.1 : ℚ) + 2 ≤ a₀.2 := by
    exact_mod_cast hshift a₀ ha₀support (by rintro rfl; simp at ha₀x)
  have ha₀x' : (0 : ℚ) < a₀.1 := by exact_mod_cast ha₀x
  have hρ : 1 < ρ := by
    apply (lt_div_iff₀ ha₀x').mpr
    linarith
  have hρeq : ρ * a₀.1 = (a₀.2 : ℚ) - 1 := by
    dsimp [ρ, ratio]
    exact div_mul_cancel₀ _ ha₀x'.ne'
  have hAtop (q : ℕ × ℕ) (hq : q ∈ A.support) :
      ρ * q.1 - q.2 ≤ -1 := by
    by_cases hx : q.1 = 0
    · by_cases hq' : q = (0, 1)
      · simp [hq']
      · have hy : (q.1 : ℚ) + 2 ≤ q.2 := by exact_mod_cast hshift q hq hq'
        simp only [hx, Nat.cast_zero, mul_zero, zero_sub] at hy ⊢
        linarith
    · have hx' : (0 : ℚ) < q.1 := by exact_mod_cast Nat.pos_of_ne_zero hx
      have hh := (le_div_iff₀ hx').mp (ha₀min q (Finset.mem_filter.mpr ⟨hq, Nat.pos_of_ne_zero hx⟩))
      linarith
  obtain ⟨a, ha, ha_max, ha_lt⟩ := weight_max (u := ρ) (v := -1) (byX := true)
    ⟨a₀, ha₀support⟩ (by norm_num)
  obtain ⟨b, hb, hb_max, hb_lt⟩ := weight_max (u := ρ) (v := -1) (byX := true)
    ⟨(1, 0), hB⟩ (by norm_num)
  have ha_eq : ρ * a.1 - a.2 = -1 := by
    have hh := weight_le_primary (ha_max a₀ ha₀support)
    linarith [hAtop a ha]
  have hax : 0 < a.1 := by
    have hh := (Prod.Lex.toLex_le_toLex'.mp (ha_max a₀ ha₀support)).2
    have he : ρ * a₀.1 + (-1) * (a₀.2 : ℚ) = ρ * a.1 + (-1) * (a.2 : ℚ) := by
      linarith
    have hl' : (a₀.1 : ℚ) ≤ a.1 := hh he
    have hl : a₀.1 ≤ a.1 := by exact_mod_cast hl'
    omega
  let u : ℚ := ρ * b.1 - b.2
  have hu : ρ ≤ u := by
    have hh := weight_le_primary (hb_max (1, 0) hB)
    simpa [u, sub_eq_add_neg] using hh
  have hu_pos : 0 < u := by linarith
  have hbx : (0 : ℚ) < b.1 := by
    by_contra! hx
    have hx' : (b.1 : ℚ) = 0 := le_antisymm hx (Nat.cast_nonneg _)
    simp only [u, hx', mul_zero, zero_sub] at hu_pos
    linarith [Nat.cast_nonneg (α := ℚ) b.2]
  have hdet : (b.2 : ℚ) * a.1 < (a.2 : ℚ) * b.1 := by
    have he : (a.2 : ℚ) * b.1 - (b.2 : ℚ) * a.1 = b.1 + u * a.1 := by
      dsimp [u]
      linear_combination - (b.1 : ℚ) * ha_eq
    have hnonneg : 0 ≤ u * (a.1 : ℚ) := mul_nonneg hu_pos.le (Nat.cast_nonneg _)
    linarith
  obtain ⟨hcontr, _⟩ := leading_collision h (by linarith) ha hb ha_lt hb_lt hdet
  have hbx' : 0 < b.1 := by exact_mod_cast hbx
  omega

private theorem pure_y_linear [CharZero k] {A B : Weyl k} {c : k}
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    (hA : (0, 1) ∈ A.support) (hB : (1, 0) ∈ B.support)
    (hY : ∀ p ∈ A.support, p.1 = 0) :
    ∀ p ∈ A.support, p.1 + p.2 ≤ 1 := by
  obtain ⟨a, ha, ha_max, ha_lt⟩ := weight_max (u := 1) (v := 0) (byX := false)
    ⟨(0, 1), hA⟩ (by norm_num)
  obtain ⟨b, hb, hb_max, hb_lt⟩ := weight_max (u := 1) (v := 0) (byX := false)
    ⟨(1, 0), hB⟩ (by norm_num)
  have hax := hY a ha
  have hay : (1 : ℚ) ≤ a.2 := by
    have hh := (Prod.Lex.toLex_le_toLex'.mp (ha_max (0, 1) hA)).2
    exact hh (by simp [hax])
  have hbx : (1 : ℚ) ≤ b.1 := by simpa using weight_le_primary (hb_max (1, 0) hB)
  have hdet : (b.2 : ℚ) * a.1 < (a.2 : ℚ) * b.1 := by
    simp [hax, mul_pos (zero_lt_one.trans_le hay) (zero_lt_one.trans_le hbx)]
  obtain ⟨_, hy⟩ := leading_collision h (by norm_num) ha hb ha_lt hb_lt hdet
  intro p hp
  have hpx := hY p hp
  have hh := (Prod.Lex.toLex_le_toLex'.mp (ha_max p hp)).2
  have hp_le : (p.2 : ℚ) ≤ a.2 := hh (by simp [hax, hpx])
  have hp_le' : p.2 ≤ a.2 := by exact_mod_cast hp_le
  omega


private theorem tx_positive [CharZero k] {A B : Weyl k} {c : k} (hc : c ≠ 0)
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    (hdegree : 1 < totalDegree A) : 0 < tx A := by
  classical
  by_contra! htx
  let P := A.erase (0, 0)
  have hP : weylMul P B - weylMul B P = Finsupp.single (0, 0) c := by
    rw [← h]
    symm
    refine comm_const_congr fun p hp => ?_
    simp [P, Finsupp.erase_apply, hp]
  have hPs (p : ℕ × ℕ) (hp : p ∈ P.support) : p ∈ A.support ∧ p ≠ (0, 0) := by
    have hh := Finset.mem_erase.mp (by simpa [P] using hp : p ∈ A.support.erase (0, 0))
    exact ⟨hh.2, hh.1⟩
  have haxis (p : ℕ × ℕ) (hp : p ∈ P.support) : 0 < p.2 := by
    obtain ⟨hpA, hpne⟩ := hPs p hp
    by_contra! hpy
    have hpy' : p.2 = 0 := by omega
    have hh : p ∈ A.support.filter (fun q => q.2 = 0) := Finset.mem_filter.mpr ⟨hpA, hpy'⟩
    have hpx : p.1 ≤ tx A := Finset.le_sup hh
    exact hpne (Prod.ext (show p.1 = 0 by omega) hpy')
  have hshift (p : ℕ × ℕ) (hp : p ∈ P.support) : p.1 < p.2 := by
    have hh := strict_negative_shift hc hP haxis p hp
    unfold shift at hh
    omega
  obtain ⟨hy, hx, hshift'⟩ := shift_leading hc hP hshift
  have hpure := only_y_powers hP hy hx hshift'
  have hdeg := pure_y_linear hP hy hx hpure
  have hA : totalDegree A ≤ 1 := by
    apply Finset.sup_le
    intro p hp
    by_cases he : p = (0, 0)
    · simp [he]
    · exact hdeg p (by simp [P, Finset.mem_erase, he, hp])
  omega

-- Swapping the exponents reverses the order of Weyl multiplication.
private def swapFactors : Weyl k ≃+ Weyl k :=
  Finsupp.domCongr (Equiv.prodComm ℕ ℕ)

private theorem swapFactors_apply (A : Weyl k) (p : ℕ × ℕ) :
    swapFactors A p = A p.swap := rfl

private theorem swapFactors_support (A : Weyl k) :
    (swapFactors A).support = A.support.map (Equiv.prodComm ℕ ℕ).toEmbedding := rfl

private theorem swapFactors_single (p : ℕ × ℕ) (c : k) :
    swapFactors (Finsupp.single p c) = Finsupp.single p.swap c := by
  simp [swapFactors]

private theorem swapFactors_mul (A B : Weyl k) :
    swapFactors (weylMul A B) = weylMul (swapFactors B) (swapFactors A) := by
  classical
  simp only [weylMul, Finsupp.sum, map_sum, swapFactors_single, swapFactors_support,
    Finset.sum_map, Function.comp_apply, Equiv.toEmbedding_apply, Equiv.prodComm_apply,
    swapFactors_apply, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
  rw [Finset.sum_comm (s := B.support) (t := A.support)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [min_comm q.1, add_comm q.2 p.2, add_comm q.1 p.1, mul_comm (B q) (A p)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show p.2.choose r * q.1.descFactorial r = q.1.choose r * p.2.descFactorial r by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    ac_rfl]
  rfl

private theorem totalDegree_swap (A : Weyl k) :
    totalDegree (swapFactors A) = totalDegree A := by
  simp only [totalDegree, swapFactors_support, Finset.sup_map]
  apply Finset.sup_congr rfl
  intro p _
  exact Nat.add_comm _ _

private theorem tx_swap (A : Weyl k) : tx (swapFactors A) = ty A := by
  classical
  simp only [tx, ty, swapFactors_support, Finset.filter_map, Finset.sup_map]
  rfl

private theorem comm_reverse {A B : Weyl k} {c : k}
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c) :
    weylMul B A - weylMul A B = Finsupp.single (0, 0) (-c) := by
  simpa only [neg_sub, Finsupp.single_neg] using congrArg Neg.neg h

private theorem comm_swap {A B : Weyl k} {c : k}
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c) :
    weylMul (swapFactors B) (swapFactors A) - weylMul (swapFactors A) (swapFactors B) =
      Finsupp.single (0, 0) c := by
  simpa only [map_sub, swapFactors_mul, swapFactors_single, Prod.swap_prod_mk] using
    congrArg (fun W => swapFactors W) h

end WeylProof

open WeylProof in
theorem oma_root_main_mo_334897 : type_of% @OMA.S_mo_334897.main := by
  intro k _ _ A B h hdA hdB
  obtain ⟨c, hc, h⟩ := h
  have hR := comm_reverse h
  have hS := comm_swap h
  have hSR := comm_reverse hS
  refine ⟨tx_positive hc h hdA, ?_, tx_positive (neg_ne_zero.mpr hc) hR hdB, ?_⟩
  · simpa only [tx_swap] using
      tx_positive (neg_ne_zero.mpr hc) hSR (by simpa only [totalDegree_swap] using hdA)
  · simpa only [tx_swap] using
      tx_positive hc hS (by simpa only [totalDegree_swap] using hdB)

theorem OMA.solution : OMA.R_mo_334897_R1.H1 := by
  intro k _ _ A B c hc hcomm hA hB
  have h := oma_root_main_mo_334897 A B ⟨c, hc, hcomm⟩ (by omega) (by omega)
  exact ⟨h.1, h.2.1⟩
