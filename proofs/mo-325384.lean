import OMAStatements.S_mo_325384

/- Crux: For every n : ℕ, every left WeylAlgebra n module M with a compatible
complex scalar action, every finite subset s of M, every Weyl-linear
endomorphism f of M, every b : ℕ, and every polynomial p with coefficients
in ℂ[T] in the variables indexed by Generator n, suppose that every monomial
with nonzero coefficient in p has total generator degree at most b.
If the ordered evaluation of p, with T acting by f, vanishes on the degree-b
Bernstein piece of s, then p is zero or there exists a nonzero q : ℂ[T]
such that q evaluated at f kills every g ∈ s. -/

open OMA.S_mo_325384
open scoped BigOperators

universe u

namespace OMA.Mo325384

noncomputable section

variable {n : ℕ} {M : Type u} [AddCommGroup M] [Module (WeylAlgebra n) M]
  [Module ℂ M] [IsScalarTower ℂ (WeylAlgebra n) M]

private abbrev E (M : Type u) [AddCommGroup M] [Module ℂ M] := Module.End ℂ M

private abbrev B (s : Finset M) (k : ℕ) :=
  bernsteinPiece (n := n) s k

private theorem piece_mono (s : Finset M) : Monotone (B (n := n) s) := by
  intro j k hjk
  apply Submodule.span_mono
  rintro _ ⟨g, w, hg, hw, rfl⟩
  exact ⟨g, w, hg, hw.trans hjk, rfl⟩

private theorem word_mem (s : Finset M) {g : M} (hg : g ∈ s)
    (w : List (Generator n)) {k : ℕ} (hw : w.length ≤ k) :
    (w.map (generator n)).prod • g ∈ B (n := n) s k :=
  Submodule.subset_span ⟨g, w, hg, hw, rfl⟩

private theorem piece_finite (s : Finset M) (k : ℕ) :
    Module.Finite ℂ (B (n := n) s k) := by
  classical
  apply Module.Finite.span_of_finite
  let fn : ↥(s : Set M) × (Σ l : Fin (k + 1), Fin l.val → Generator n) → M :=
    fun a => ((List.ofFn a.2.2).map (generator n)).prod • a.1.val
  apply (Set.finite_range fn).subset
  rintro _ ⟨g, w, hg, hw, rfl⟩
  exact ⟨(⟨g, hg⟩, ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩), by dsimp only [fn]; rw [List.ofFn_get]⟩

private def act : WeylAlgebra n →ₐ[ℂ] E M := by
  letI : SMulCommClass (WeylAlgebra n) ℂ M :=
    ⟨fun a c m => by
      rw [← IsScalarTower.algebraMap_smul (WeylAlgebra n) c m,
        ← IsScalarTower.algebraMap_smul (WeylAlgebra n) c (a • m),
        smul_smul, smul_smul, Algebra.commutes]⟩
  exact Algebra.lsmul ℂ ℂ M

private abbrev G (i : Generator n) : E M := act (generator n i)

private theorem gen_moves (s : Finset M) (k : ℕ) (i : Generator n)
    {m : M} (hm : m ∈ B (n := n) s k) :
    G i m ∈ B (n := n) s (k + 1) := by
  have h : B (n := n) s k ≤ (B (n := n) s (k + 1)).comap (G i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, w, hg, hw, rfl⟩
    change G i ((w.map (generator n)).prod • g) ∈ B (n := n) s (k + 1)
    change generator n i • (w.map (generator n)).prod • g ∈ B (n := n) s (k + 1)
    rw [← mul_smul]
    exact word_mem s hg (i :: w) (by simpa using Nat.succ_le_succ hw)
  exact h hm

private theorem covered (s : Finset M)
    (hs : Submodule.span (WeylAlgebra n) (s : Set M) = ⊤) (m : M) :
    ∃ k, m ∈ B (n := n) s k := by
  let P := ⨆ k, B (n := n) s k
  have hm : m ∈ P := by
    have hclosure (a : WeylAlgebra n) (v : M) (hv : v ∈ P) : a • v ∈ P := by
      let Q := Ideal.Quotient.mkₐ ℂ (relationIdeal n)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := relationIdeal n) a
      change Q a • v ∈ P
      refine FreeAlgebra.induction ℂ (Generator n) (motive := fun a =>
        ∀ v ∈ P, Q a • v ∈ P) ?_ ?_ ?_ ?_ a v hv
      · intro c v hv
        rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
        exact P.smul_mem c hv
      · intro i v hv
        obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed (B (n := n) s)
          ((piece_mono (n := n) s).directed_le)).mp hv
        exact (le_iSup (B (n := n) s) (k + 1)) (gen_moves s k i hk)
      · intro a b ha hb v hv
        rw [map_mul, mul_smul]
        exact ha _ (hb _ hv)
      · intro a b ha hb v hv
        rw [map_add, add_smul]
        exact P.add_mem (ha _ hv) (hb _ hv)
    have hv : m ∈ Submodule.span (WeylAlgebra n) (s : Set M) := by rw [hs]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      apply (le_iSup (B (n := n) s) 0)
      simpa using word_mem s hv ([] : List (Generator n)) (k := 0) (by simp)
    | zero => exact P.zero_mem
    | add v w _ _ hv hw => exact P.add_mem hv hw
    | smul a v _ hv => exact hclosure a v hv
  exact (Submodule.mem_iSup_of_directed (B (n := n) s) ((piece_mono (n := n) s).directed_le)).mp hm

private theorem f_moves (s : Finset M)
    (hs : Submodule.span (WeylAlgebra n) (s : Set M) = ⊤)
    (f : M →ₗ[WeylAlgebra n] M) :
    ∃ d : ℕ, ∀ k (m : M), m ∈ B (n := n) s k → f m ∈ B (n := n) s (k + d) := by
  classical
  have hf : ∀ g : M, ∃ k, f g ∈ B (n := n) s k := fun g => covered s hs (f g)
  choose d hd using hf
  let D := s.sup d
  have hf' : ∀ g ∈ s, f g ∈ B (n := n) s D := fun g hg =>
    piece_mono s (Finset.le_sup (f := d) hg) (hd g)
  have hword (w : List (Generator n)) {v : M} (hv : v ∈ B (n := n) s D) :
      (w.map (generator n)).prod • v ∈ B (n := n) s (w.length + D) := by
    induction w with
    | nil => simpa
    | cons i w ih =>
      have hh := gen_moves s (w.length + D) i ih
      change generator n i • (w.map (generator n)).prod • v ∈ B (n := n) s (w.length + D + 1) at hh
      simpa [List.length_cons, Nat.add_right_comm, mul_smul] using hh
  refine ⟨D, fun k m hm => ?_⟩
  have h : B (n := n) s k ≤ (B (n := n) s (k + D)).comap (f.restrictScalars ℂ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, w, hg, hw, rfl⟩
    change f ((w.map (generator n)).prod • g) ∈ B (n := n) s (k + D)
    rw [map_smul]
    exact piece_mono s (Nat.add_le_add_right hw D) (hword w (hf' g hg))
  exact h hm

private def bracket {A : Type*} [Ring A] (D a : A) : A := D * a - a * D

private theorem bracket_mul {A : Type*} [Ring A] (D a b : A) :
    bracket D (a * b) = bracket D a * b + a * bracket D b := by
  unfold bracket
  noncomm_ring

private theorem bracket_neg_left {A : Type*} [Ring A] (a b : A) :
    bracket (-a) b = -bracket a b := by
  unfold bracket
  rw [neg_mul, mul_neg]
  abel

private theorem bracket_swap {A : Type*} [Ring A] (a b : A) :
    -bracket a b = bracket b a := by
  unfold bracket
  abel

private theorem bracket_pow {A : Type*} [Ring A] (D a : A) (h : bracket D a = 1) (k : ℕ) :
    bracket D (a ^ k) = k • a ^ (k - 1) := by
  cases k with
  | zero => simp [bracket]
  | succ k =>
    simp only [Nat.add_one_sub_one]
    induction k with
    | zero => simp [h]
    | succ k ih =>
      rw [pow_succ a (k + 1), bracket_mul, ih, h, smul_mul_assoc, ← pow_succ, mul_one,
        add_nsmul, one_nsmul]
      simp only [add_nsmul, one_nsmul]

private def dual (i : Generator n) : WeylAlgebra n :=
  match i with
  | .inl j => generator n (.inr j)
  | .inr j => -generator n (.inl j)

private theorem rel_zero (r : Free n) (hr : r ∈ relations n) :
    Ideal.Quotient.mkₐ ℂ (relationIdeal n) r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.subset_span hr)

private theorem raw_rel_xx (i j : Fin n) :
    bracket (generator n (.inl i)) (generator n (.inl j)) = 0 := by
  have h := rel_zero (x n i * x n j - x n j * x n i) ⟨i, j, Or.inl rfl⟩
  rw [map_sub, map_mul, map_mul] at h
  exact h

private theorem raw_rel_dd (i j : Fin n) :
    bracket (generator n (.inr i)) (generator n (.inr j)) = 0 := by
  have h := rel_zero (d n i * d n j - d n j * d n i) ⟨i, j, Or.inr (Or.inl rfl)⟩
  rw [map_sub, map_mul, map_mul] at h
  exact h

private theorem raw_rel_dx (i j : Fin n) :
    bracket (generator n (.inr i)) (generator n (.inl j)) = if i = j then 1 else 0 := by
  have h := rel_zero (d n i * x n j - x n j * d n i - (if i = j then 1 else 0))
    ⟨i, j, Or.inr (Or.inr rfl)⟩
  rw [map_sub, map_sub, map_mul, map_mul] at h
  have he := sub_eq_zero.mp h
  change bracket (generator n (.inr i)) (generator n (.inl j)) = _ at he
  rw [he]
  split <;> simp_all

private theorem dual_rel (i j : Generator n) :
    bracket (dual i) (generator n j) = if i = j then 1 else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [dual] using raw_rel_dx i j
    | inr j => simpa [dual] using raw_rel_dd i j
  | inr i =>
    cases j with
    | inl j =>
      have he : bracket (dual (Sum.inr i)) (generator n (Sum.inl j)) =
          -bracket (generator n (Sum.inl i)) (generator n (Sum.inl j)) := by
        exact bracket_neg_left _ _
      rw [he, raw_rel_xx, neg_zero]
      rfl
    | inr j =>
      have he : bracket (dual (Sum.inr i)) (generator n (Sum.inr j)) =
          bracket (generator n (Sum.inr j)) (generator n (Sum.inl i)) := by
        exact (bracket_neg_left _ _).trans (bracket_swap _ _)
      rw [he, raw_rel_dx]
      by_cases e : i = j
      · subst j
        simp
      · simp [e, Ne.symm e]


private theorem end_rel (i j : Generator n) :
    bracket (act (M := M) (dual i)) (G j) = if i = j then 1 else 0 := by
  have h := congrArg (act (M := M)) (dual_rel i j)
  simp only [bracket, map_sub, map_mul] at h ⊢
  split <;> simp_all

private def ordered {ι A : Type*} [Monoid A] (U : ι → A) (l : List ι)
    (a : ι →₀ ℕ) : A := (l.map fun j => U j ^ a j).prod

private theorem ordered_decrease {ι A : Type*} [DecidableEq ι] [Monoid A]
    (U : ι → A) (l : List ι) (a : ι →₀ ℕ) (i : ι) (h : i ∉ l) :
    ordered U l (a - Finsupp.single i 1) = ordered U l a := by
  unfold ordered
  congr 1
  apply List.map_congr_left
  intro j hj
  have hji : i ≠ j := fun e => h (e ▸ hj)
  simp [Finsupp.tsub_apply, Finsupp.single_apply, hji]

private theorem bracket_ordered {ι A : Type*} [DecidableEq ι] [Ring A]
    (U : ι → A) (D : A) (i : ι) (h : ∀ j, bracket D (U j) = if i = j then 1 else 0)
    (l : List ι) (hl : l.Nodup) (a : ι →₀ ℕ) :
    bracket D (ordered U l a) =
      if i ∈ l then a i • ordered U l (a - Finsupp.single i 1) else 0 := by
  induction l with
  | nil => simp [bracket, ordered]
  | cons j l ih =>
    have hnod := List.nodup_cons.mp hl
    change bracket D (U j ^ a j * ordered U l a) =
      if i ∈ j :: l then a i • (U j ^ ((a - Finsupp.single i 1 : ι →₀ ℕ) j) *
        ordered U l (a - Finsupp.single i 1)) else 0
    rw [bracket_mul]
    rw [ih hnod.2]
    by_cases e : i = j
    · subst j
      have hb : bracket D (U i) = 1 := by simpa using h i
      rw [bracket_pow D (U i) hb, if_neg hnod.1]
      simp only [mul_zero, add_zero, List.mem_cons, or_true, true_or, if_true, true_or, eq_self, smul_mul_assoc,
        Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [ordered_decrease U l a i hnod.1]
    · have hc : Commute D (U j) := sub_eq_zero.mp (by simpa [e, bracket] using h j)
      have hz : bracket D (U j ^ a j) = 0 := sub_eq_zero.mpr ((hc.pow_right _).eq)
      rw [hz, zero_mul, zero_add]
      simp only [List.mem_cons, e, false_or]
      by_cases hm : i ∈ l
      · simp only [if_pos hm, Finsupp.tsub_apply, Finsupp.single_apply, if_neg e, Nat.sub_zero]
        exact mul_smul_comm (a i) _ _
      · simp [hm]

private abbrev F (f : M →ₗ[WeylAlgebra n] M) : E M := f.restrictScalars ℂ

private theorem commute_eval (f : M →ₗ[WeylAlgebra n] M) (a : WeylAlgebra n)
    (p : Polynomial ℂ) : Commute (act a) (Polynomial.aeval (F f) p) := by
  have hf : Commute (act a) (F f) := by
    show act a * F f = F f * act a
    ext m
    change a • f m = f (a • m)
    exact (f.map_smul a m).symm
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (map_add (Polynomial.aeval (F f)) p q).symm ▸ hp.add_right hq
  | monomial j c =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right c (act a)).mul_right (hf.pow_right j)

private abbrev vars (n : ℕ) := (Finset.univ : Finset (Generator n)).toList

private abbrev Sym (n : ℕ) := MvPolynomial (Generator n) (Polynomial ℂ)

private def eval (f : M →ₗ[WeylAlgebra n] M) : Sym n →+ E M where
  toFun p := Finsupp.sum (AddMonoidAlgebra.coeff p) fun a q => Polynomial.aeval (F f) q * ordered G (vars n) a
  map_zero' := Finsupp.sum_zero_index
  map_add' p q := by
    classical
    change Finsupp.sum (AddMonoidAlgebra.coeff (p + q)) _ = _
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index (by simp) (by simp [add_mul])

private theorem eval_monomial (f : M →ₗ[WeylAlgebra n] M) (a : Generator n →₀ ℕ)
    (q : Polynomial ℂ) :
    eval f (MvPolynomial.monomial a q) = Polynomial.aeval (F f) q * ordered G (vars n) a := by
  change (Finsupp.single a q).sum
    (fun a q => Polynomial.aeval (F f) q * ordered G (vars n) a) = _
  rw [Finsupp.sum_single_index]
  simp

private theorem eval_constant (f : M →ₗ[WeylAlgebra n] M) (q : Polynomial ℂ) :
    eval f (MvPolynomial.monomial 0 q) = Polynomial.aeval (F f) q := by
  rw [eval_monomial]
  simp [ordered]

private theorem eval_pderiv (f : M →ₗ[WeylAlgebra n] M) (i : Generator n) (p : Sym n) :
    eval f (MvPolynomial.pderiv i p) = bracket (act (dual i)) (eval f p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, bracket, mul_add, add_mul]
    abel
  | monomial a q =>
    rw [MvPolynomial.pderiv_monomial, eval_monomial, eval_monomial, bracket_mul,
      show bracket (act (dual i)) (Polynomial.aeval (F f) q) = 0 from
        sub_eq_zero.mpr (commute_eval f (dual i) q).eq,
      zero_mul, zero_add, bracket_ordered G (act (dual i)) i (end_rel i) _
        (Finset.nodup_toList _) a, if_pos (by simp [vars])]
    rw [map_mul, map_natCast, mul_assoc, nsmul_eq_mul]

private theorem algebraic_of_vanish (s : Finset M)
    (hs : Submodule.span (WeylAlgebra n) (s : Set M) = ⊤)
    (f : M →ₗ[WeylAlgebra n] M) (q : Polynomial ℂ) (hq : q ≠ 0)
    (hv : ∀ g ∈ s, Polynomial.aeval (F f) q g = 0) : IsIntegral ℂ (F f) := by
  apply IsAlgebraic.isIntegral
  refine ⟨q, hq, ?_⟩
  ext m
  change Polynomial.aeval (F f) q m = 0
  have hm : m ∈ Submodule.span (WeylAlgebra n) (s : Set M) := by rw [hs]; trivial
  induction hm using Submodule.span_induction with
  | mem g hg => exact hv g hg
  | zero => exact map_zero _
  | add g h _ _ hg hh => simp [hg, hh]
  | smul a g _ hg =>
    have he := LinearMap.congr_fun (commute_eval f a q).eq g
    change a • (Polynomial.aeval (F f) q g) = Polynomial.aeval (F f) q (a • g) at he
    rw [← he, hg, smul_zero]

private theorem dual_moves (s : Finset M) (k : ℕ) (i : Generator n)
    {m : M} (hm : m ∈ B (n := n) s k) :
    act (dual i) m ∈ B (n := n) s (k + 1) := by
  cases i with
  | inl i => exact gen_moves s k (.inr i) hm
  | inr i =>
    simp only [dual, map_neg, LinearMap.neg_apply]
    exact Submodule.neg_mem _ (gen_moves s k (.inl i) hm)

private theorem eval_injective_on_piece (s : Finset M) (f : M →ₗ[WeylAlgebra n] M)
    (hT : ∀ q : Polynomial ℂ, (∀ g ∈ s, Polynomial.aeval (F f) q g = 0) → q = 0)
    (b : ℕ) (p : Sym n)
    (hb : ∀ a, MvPolynomial.coeff a p ≠ 0 → a.degree ≤ b)
    (hz : ∀ m ∈ B (n := n) s b, eval f p m = 0) :
    p = 0 := by
  classical
  induction b using Nat.strong_induction_on generalizing p with
  | h b ih =>
    by_cases he : ∃ a, MvPolynomial.coeff a p ≠ 0 ∧ a ≠ 0
    · obtain ⟨a, ha, ha0⟩ := he
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! hn
        exact ha0 (Finsupp.ext hn)
      let a' := a - Finsupp.single i 1
      have ha' : a' + Finsupp.single i 1 = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))
      have hpos : 0 < b := by
        have hh := hb a ha
        rw [← ha', map_add, Finsupp.degree_single] at hh
        omega
      let p' := MvPolynomial.pderiv i p
      have hdeg (w : Generator n →₀ ℕ) (hw : MvPolynomial.coeff w p' ≠ 0) :
          w.degree ≤ b - 1 := by
        have hc : MvPolynomial.coeff (w + Finsupp.single i 1) p ≠ 0 := by
          intro h0
          exact hw (by simp [p', MvPolynomial.coeff_pderiv, h0])
        have hh := hb _ hc
        rw [map_add, Finsupp.degree_single] at hh
        omega
      have hkill (m : M) (hm : m ∈ B (n := n) s (b - 1)) : eval f p' m = 0 := by
        have hh : b - 1 + 1 = b := by omega
        have hm' := piece_mono s (Nat.sub_le b 1) hm
        have hd := dual_moves s (b - 1) i hm
        rw [hh] at hd
        change eval f (MvPolynomial.pderiv i p) m = 0
        rw [eval_pderiv]
        change act (dual i) (eval f p m) - eval f p (act (dual i) m) = 0
        rw [hz m hm', hz _ hd, map_zero, sub_zero]
      have hzero := ih (b - 1) (by omega) p' hdeg hkill
      have hne : MvPolynomial.coeff a' p' ≠ 0 := by
        change MvPolynomial.coeff a' (MvPolynomial.pderiv i p) ≠ 0
        rw [MvPolynomial.coeff_pderiv, ha']
        apply mul_ne_zero ha
        exact_mod_cast (Nat.succ_ne_zero (a' i))
      exact (hne (by simp [hzero])).elim
    · have hconst : p = MvPolynomial.monomial 0 (MvPolynomial.coeff 0 p) := by
        apply MvPolynomial.ext
        intro a
        rw [MvPolynomial.coeff_monomial]
        by_cases h : a = 0
        · subst a
          simp
        · have hcoeff : MvPolynomial.coeff a p = 0 := by
            by_contra hn
            exact he ⟨a, hn, h⟩
          simp [Ne.symm h, hcoeff]
      have hcoeff : MvPolynomial.coeff 0 p = 0 := by
        apply hT
        intro g hg
        have hgb : g ∈ B (n := n) s b := by
          simpa using word_mem s hg ([] : List (Generator n)) (k := b) (by simp)
        have hg0 := hz g hgb
        rw [hconst, eval_constant] at hg0
        exact hg0
      rw [hconst, hcoeff, map_zero]

private theorem powers_move (s : Finset M) (T : E M) (d : ℕ)
    (h : ∀ k (m : M), m ∈ B (n := n) s k → T m ∈ B (n := n) s (k + d))
    (a k : ℕ) (m : M) (hm : m ∈ B (n := n) s k) :
    (T ^ a) m ∈ B (n := n) s (k + d * a) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [pow_succ', Nat.mul_succ, ← Nat.add_assoc]
    exact h _ _ ih

private theorem ordered_moves (s : Finset M) (l : List (Generator n))
    (a : Generator n →₀ ℕ) (k b : ℕ) (ha : ∀ i, a i ≤ k) (m : M)
    (hm : m ∈ B (n := n) s b) :
    ordered G l a m ∈ B (n := n) s (b + l.length * k) := by
  induction l with
  | nil => simpa [ordered]
  | cons i l ih =>
    change (G i ^ a i) (ordered G l a m) ∈ B (n := n) s (b + (l.length + 1) * k)
    have h := powers_move s (G i) 1 (fun j _ hv => gen_moves s j i hv)
      (a i) (b + l.length * k) _ ih
    refine piece_mono s ?_ h
    simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_left (ha i) _

private abbrev Exp (n k : ℕ) := (Generator n → Fin (k + 1)) × Fin (k + 1)

private def exponent {k : ℕ} (e : Generator n → Fin (k + 1)) : Generator n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

private theorem exponent_apply {k : ℕ} (e : Generator n → Fin (k + 1)) (i : Generator n) :
    exponent e i = (e i).val :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

private theorem exponent_injective {k : ℕ} :
    Function.Injective (exponent (n := n) (k := k)) := by
  intro e e' h
  funext i
  apply Fin.ext
  simpa only [exponent_apply] using DFunLike.congr_fun h i

private theorem exponent_bound {k : ℕ} (e : Generator n → Fin (k + 1)) :
    (exponent e).degree ≤ Fintype.card (Generator n) * k := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ _ : Generator n, k := Finset.sum_le_sum fun i _ => by
      rw [exponent_apply]
      exact Nat.le_of_lt_succ (e i).isLt
    _ = _ := by simp

private theorem filtered_card (s : Finset M) (f : M →ₗ[WeylAlgebra n] M)
    (hT : ∀ q : Polynomial ℂ, (∀ g ∈ s, Polynomial.aeval (F f) q g = 0) → q = 0)
    (d : ℕ) (hf : ∀ k (m : M), m ∈ B (n := n) s k → f m ∈ B (n := n) s (k + d))
    (k : ℕ) :
    let L := Fintype.card (Generator n)
    (k + 1) ^ (n + n) * (k + 1) ≤
      Module.finrank ℂ (B (n := n) s (L * k)) *
        Module.finrank ℂ (B (n := n) s ((L + L + d) * k)) := by
  classical
  let L := Fintype.card (Generator n)
  let b := L * k
  let t := (L + L + d) * k
  let raw (e : Exp n k) : E M := F f ^ (e.2 : ℕ) * ordered G (vars n) (exponent e.1)
  have ht (e : Exp n k) (m : M) (hm : m ∈ B (n := n) s b) :
      raw e m ∈ B (n := n) s t := by
    have hbounded (i : Generator n) : exponent e.1 i ≤ k := by
      rw [exponent_apply]
      exact Nat.le_of_lt_succ (e.1 i).isLt
    have hw := ordered_moves s (vars n) (exponent e.1) k b hbounded m hm
    rw [Finset.length_toList, Finset.card_univ] at hw
    have hp := powers_move s (F f) d hf (e.2 : ℕ) (b + L * k) _ hw
    change raw e m ∈ B (n := n) s (b + L * k + d * (e.2 : ℕ)) at hp
    refine piece_mono s ?_ hp
    dsimp only [t, b]
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ e.2.isLt)) _
  let T (e : Exp n k) : B (n := n) s b →ₗ[ℂ] B (n := n) s t :=
    ((raw e).domRestrict _).codRestrict _ fun m => ht e m m.property
  have hlin : LinearIndependent ℂ T := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let p : Sym n := ∑ e : Exp n k,
      MvPolynomial.monomial (exponent e.1) (Polynomial.monomial e.2 (c e))
    have hdegree (a : Generator n →₀ ℕ) (ha : MvPolynomial.coeff a p ≠ 0) : a.degree ≤ b := by
      obtain ⟨e, rfl⟩ : ∃ e : Exp n k, exponent e.1 = a := by
        by_contra! hn
        apply ha
        simp [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hn]
      exact exponent_bound e.1
    have hterm (e : Exp n k) :
        eval f (MvPolynomial.monomial (exponent e.1) (Polynomial.monomial e.2 (c e))) =
          c e • raw e := by
      rw [eval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc]
    have hvanish (m : M) (hm : m ∈ B (n := n) s b) : eval f p m = 0 := by
      have hh := congrArg (fun A : B (n := n) s b →ₗ[ℂ] B (n := n) s t =>
        ((A ⟨m, hm⟩ : B (n := n) s t) : M)) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at hh
      change (∑ e, c e • raw e m) = 0 at hh
      simpa only [p, map_sum, hterm, LinearMap.sum_apply, LinearMap.smul_apply] using hh
    have hp := eval_injective_on_piece s f hT b p hdegree hvanish
    intro e
    have hcoeff : (MvPolynomial.coeff (exponent e.1) p).coeff e.2 = c e := by
      simp only [p, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single e]
      · simp [MvPolynomial.coeff_monomial]
      · intro e' _ hne
        by_cases he : exponent e'.1 = exponent e.1
        · have hv : (e'.2 : ℕ) ≠ (e.2 : ℕ) := fun h =>
            hne (Prod.ext (exponent_injective he) (Fin.ext h))
          simp [MvPolynomial.coeff_monomial, he, Polynomial.coeff_monomial, hv, Ne.symm hv]
        · simp [MvPolynomial.coeff_monomial, he]
      · simp
    simpa [hp] using hcoeff.symm
  letI := piece_finite (n := n) s b
  letI := piece_finite (n := n) s t
  have hc := hlin.fintype_card_le_finrank
  rw [Module.finrank_linearMap] at hc
  simpa [Exp, Generator, Fintype.card_fun, Fintype.card_sum, L, b, t] using hc

private theorem growth_contradiction (n C L d : ℕ)
    (h : ∀ k : ℕ, (k + 1) ^ (n + n) * (k + 1) ≤
      (C * (L * k + 1) ^ n) * (C * ((L + L + d) * k + 1) ^ n)) : False := by
  let A := C * C * ((L + 1) * (L + L + d + 1)) ^ n
  let k := A
  have h₁ : L * k + 1 ≤ (L + 1) * (k + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have h₂ : (L + L + d) * k + 1 ≤ (L + L + d + 1) * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul (L + L + d) 1, Nat.one_mul]
    omega
  have hupper :
      (C * (L * k + 1) ^ n) * (C * ((L + L + d) * k + 1) ^ n) ≤
        A * (k + 1) ^ (n + n) := by
    calc
      _ ≤ (C * ((L + 1) * (k + 1)) ^ n) * (C * ((L + L + d + 1) * (k + 1)) ^ n) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h₁ n))
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h₂ n))
      _ = _ := by simp only [A, mul_pow, pow_add]; ring
  have habs := (h k).trans hupper
  rw [Nat.mul_comm ((k + 1) ^ (n + n)) (k + 1)] at habs
  have hpos : 0 < (k + 1) ^ (n + n) := pow_pos (Nat.succ_pos _) _
  have hlt := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hpos
  exact (Nat.not_lt_of_ge habs) hlt

private theorem integral_endomorphism (f : M →ₗ[WeylAlgebra n] M) (h : Holonomic n M) :
    IsIntegral ℂ (F f) := by
  rcases h with hm | ⟨s, C, hs, hC⟩
  · haveI := hm
    rw [Subsingleton.elim (F f) 0]
    exact isIntegral_zero
  · by_contra hn
    have hT (q : Polynomial ℂ) (hq : ∀ g ∈ s, Polynomial.aeval (F f) q g = 0) :
        q = 0 := by
      by_contra hq0
      exact hn (algebraic_of_vanish s hs f q hq0 hq)
    obtain ⟨d, hd⟩ := f_moves s hs f
    let L := Fintype.card (Generator n)
    apply growth_contradiction n C L d
    intro k
    exact (filtered_card s f hT d hd k).trans (Nat.mul_le_mul (hC _).2 (hC _).2)

end
end OMA.Mo325384

theorem OMA.solution : type_of% @OMA.S_mo_325384.main := by
  intro n M _ _ _ _ h f
  exact OMA.Mo325384.integral_endomorphism f h
