import OMAStatements.S_mo_134362
import Mathlib

-- Problem: mo-134362
-- Upstream: https://mathoverflow.net/questions/134362
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_134362
open OMA.S_mo_134362
open scoped BigOperators Matrix
noncomputable section

noncomputable instance kField (K : OrderedFieldS) : Field K.E := by
  classical
  letI : Add K.E := ⟨K.add⟩
  letI : Mul K.E := ⟨K.mul⟩
  letI : Neg K.E := ⟨K.neg⟩
  letI : Zero K.E := ⟨K.zero⟩
  letI : One K.E := ⟨K.one⟩
  letI : Inv K.E := ⟨fun a => if a = K.zero then K.zero else K.inv a⟩
  apply Field.ofMinimalAxioms K.E K.add_assoc K.zero_add K.add_left_neg
    K.mul_assoc K.mul_comm K.one_mul
  · intro a ha
    change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    change a ≠ K.zero at ha
    rw [if_neg ha]
    exact K.mul_inv_cancel a ha
  · change (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero
    simp
  · exact K.left_distrib
  · exact ⟨K.one, K.zero, K.one_ne_zero⟩

instance kLT (K : OrderedFieldS) : LT K.E := ⟨K.lt⟩
instance kLE (K : OrderedFieldS) : LE K.E := ⟨fun a b => a = b ∨ K.lt a b⟩

instance kOrder (K : OrderedFieldS) : LinearOrder K.E := by
  classical
  refine { le_refl := ?_
           le_trans := ?_
           le_antisymm := ?_
           le_total := ?_
           toDecidableLE := Classical.decRel _
           toDecidableEq := Classical.decEq _
           toDecidableLT := Classical.decRel _
           lt_iff_le_not_ge := ?_ }
  · intro a; exact Or.inl rfl
  · intro a b c h1 h2
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    exact Or.inr (K.lt_trans _ _ _ h1 h2)
  · intro a b
    change K.lt a b ↔ (a = b ∨ K.lt a b) ∧ ¬ (b = a ∨ K.lt b a)
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl|h')
      · exact K.lt_irrefl _ h
      · exact K.lt_irrefl _ (K.lt_trans _ _ _ h h')
    · rintro ⟨rfl|h, hn⟩
      · exact False.elim (hn (Or.inl rfl))
      · exact h
  · intro a b h1 h2
    rcases h1 with h | h
    · exact h
    rcases h2 with h' | h'
    · exact h'.symm
    exact False.elim (K.lt_irrefl _ (K.lt_trans _ _ _ h h'))
  · intro a b
    rcases K.lt_trichotomy a b with h|h|h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)

instance kAddOrd (K : OrderedFieldS) : IsOrderedAddMonoid K.E := by
  constructor <;> intro a b h c
  · rw [add_comm a c, add_comm b c]
    rcases h with rfl | h
    · exact le_rfl
    · exact Or.inr (K.add_lt_add_left _ _ _ h)
  · rcases h with rfl | h
    · exact le_rfl
    · exact Or.inr (K.add_lt_add_left _ _ _ h)

instance kZLE (K : OrderedFieldS) : ZeroLEOneClass K.E := by
  constructor
  change K.zero = K.one ∨ K.lt K.zero K.one
  rcases K.lt_trichotomy K.zero K.one with h|h|h
  · exact Or.inr h
  · exact Or.inl h
  · have h' := K.add_lt_add_left _ _ (K.neg K.one) h
    change K.neg K.one + (1 : K.E) < K.neg K.one + 0 at h'
    rw [show K.neg K.one = -(1 : K.E) from rfl, neg_add_cancel, add_zero] at h'
    have hh := K.mul_pos _ _ h' h'
    change (0 : K.E) < (-(1 : K.E)) * (-(1 : K.E)) at hh
    simp at hh
    exact Or.inr hh

instance kSOR (K : OrderedFieldS) : IsStrictOrderedRing K.E :=
  IsStrictOrderedRing.of_mul_pos K.mul_pos

abbrev C (K : OrderedFieldS) := QuadraticAlgebra K.E (-1) 0

def ce (K : OrderedFieldS) : ComplexK K ≃ C K where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv := by intro z; cases z; rfl
  right_inv := by intro z; cases z; rfl

def cm {K : OrderedFieldS} {a b : Nat} (M : MatC K a b) : Matrix (Fin a) (Fin b) (C K) :=
  fun i j => ce K (M i j)

def cv {K : OrderedFieldS} {a : Nat} (v : VecC K a) : Fin a → C K :=
  fun i => ce K (v i)

def rc (K : OrderedFieldS) : ℚ →+* C K :=
  (algebraMap K.E (C K)).comp (Rat.castHom K.E)

def qc (K : OrderedFieldS) {a b : Nat} (M : Matrix (Fin a) (Fin b) ℚ) : Matrix (Fin a) (Fin b) (C K) :=
  M.map (rc K)

theorem cm_inj {K : OrderedFieldS} {a b : Nat} : Function.Injective (@cm K a b) := by
  intro A B h
  funext i j
  exact (ce K).injective (congr_fun (congr_fun h i) j)

theorem cv_inj {K : OrderedFieldS} {a : Nat} : Function.Injective (@cv K a) := by
  intro A B h
  funext i
  exact (ce K).injective (congr_fun h i)

theorem cv_surj {K : OrderedFieldS} {a : Nat} : Function.Surjective (@cv K a) := by
  intro v
  exact ⟨fun i => (ce K).symm (v i), by funext i; exact (ce K).apply_symm_apply _⟩

theorem ce_zero (K : OrderedFieldS) : ce K (cZero K) = 0 := rfl
theorem ce_one (K : OrderedFieldS) : ce K (cOne K) = 1 := rfl
theorem ce_add (K : OrderedFieldS) (x y : ComplexK K) : ce K (cAdd K x y) = ce K x + ce K y := rfl
theorem ce_neg (K : OrderedFieldS) (x : ComplexK K) : ce K (cNeg K x) = -ce K x := rfl
theorem ce_mul (K : OrderedFieldS) (x y : ComplexK K) : ce K (cMul K x y) = ce K x * ce K y := by
  ext
  · change x.re * y.re + -(x.im * y.im) = x.re * y.re + (-1 : K.E) * x.im * y.im
    ring
  · change x.re * y.im + x.im * y.re = x.re * y.im + x.im * y.re + (0 : K.E) * x.im * y.im
    simp

theorem ce_conj (K : OrderedFieldS) (x : ComplexK K) : ce K (cConj K x) = star (ce K x) := by
  ext <;> simp [ce, cConj]
  rfl

theorem nat_cast (K : OrderedFieldS) (n : Nat) : natCastF K n = (n : K.E) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [natCastF, Nat.cast_succ, ← h]
    rfl

theorem int_cast (K : OrderedFieldS) (z : Int) : intCastF K z = (z : K.E) := by
  cases z with
  | ofNat n => exact nat_cast K n
  | negSucc n =>
    simp only [intCastF, Int.cast_negSucc, ← nat_cast K]
    rfl

theorem rat_cast (K : OrderedFieldS) (q : ℚ) : ratCastF K q = (q : K.E) := by
  classical
  rw [ratCastF, Rat.cast_def, div_eq_mul_inv, ← int_cast K, ← nat_cast K]
  change K.mul _ (K.inv _) = K.mul _ (if natCastF K q.den = K.zero then K.zero else K.inv _)
  rw [if_neg]
  rw [nat_cast]
  exact Nat.cast_ne_zero.mpr q.den_nz

theorem ce_rat (K : OrderedFieldS) (q : ℚ) : ce K (cOfRat K q) = rc K q := by
  change (⟨ratCastF K q, 0⟩ : C K) = ⟨(q : K.E), 0⟩
  rw [rat_cast]

theorem sum_eq {A : Type} [AddCommMonoid A] (n : Nat) (f : Fin n → A) :
    sumFin 0 (· + ·) n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

theorem sum_map {A B : Type} [AddCommMonoid B] (f : A → B) (z : A) (add : A → A → A)
    (hz : f z = 0) (ha : ∀ x y, f (add x y) = f x + f y)
    (n : Nat) (g : Fin n → A) :
    f (sumFin z add n g) = ∑ i, f (g i) := by
  induction n with
  | zero => simp [sumFin, hz]
  | succ n ih => rw [sumFin, ha, ih, Fin.sum_univ_castSucc]

theorem qmul {a b c : Nat} (A : MatQ a b) (B : MatQ b c) :
    Matrix.of (matQMul A B) =
    Matrix.of A * Matrix.of B := by
  apply Matrix.ext
  intro i j
  exact sum_eq _ _

theorem qvec {a b : Nat} (A : MatQ a b) (v : VecQ b) :
    matQVec A v = (A : Matrix (Fin a) (Fin b) ℚ) *ᵥ v := by
  funext i
  exact sum_eq _ _

theorem qbil {d : Nat} (A : MatQ d d) (u v : VecQ d) :
    bilinearQ A u v = u ⬝ᵥ ((A : Matrix (Fin d) (Fin d) ℚ) *ᵥ v) := by
  simp only [bilinearQ, sum_eq, dotProduct, Matrix.mulVec]

theorem qid (d : Nat) : Matrix.of (matQId d) = (1 : Matrix (Fin d) (Fin d) ℚ) := by
  apply Matrix.ext
  intro i j; change (if i = j then (1 : ℚ) else 0) = _
  rw [Matrix.one_apply]

theorem cm_zero (K : OrderedFieldS) (a b : Nat) : cm (matCZero K a b) = 0 := rfl
theorem cv_zero (K : OrderedFieldS) (a : Nat) : cv (vecCZero K a) = 0 := rfl
theorem cm_id (K : OrderedFieldS) (a : Nat) : cm (matCId K a) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [cm, matCId, Matrix.one_apply, h, ce_zero, ce_one]

theorem cm_add {K : OrderedFieldS} {a b : Nat} (A B : MatC K a b) :
    cm (matCAdd K A B) = cm A + cm B := rfl

theorem cm_smul {K : OrderedFieldS} {a b : Nat} (x : ComplexK K) (A : MatC K a b) :
    cm (matCSmul K x A) = ce K x • cm A := by
  apply Matrix.ext
  intro i j
  exact ce_mul _ _ _

theorem cm_mul {K : OrderedFieldS} {a b c : Nat} (A : MatC K a b) (B : MatC K b c) :
    cm (matCMul K A B) = cm A * cm B := by
  apply Matrix.ext
  intro i j
  simp only [cm, matCMul, Matrix.mul_apply, sum_map (ce K) (cZero K) (cAdd K) (ce_zero K) (ce_add K), ce_mul]

theorem cv_mul {K : OrderedFieldS} {a b : Nat} (A : MatC K a b) (v : VecC K b) :
    cv (matCVec K A v) = cm A *ᵥ cv v := by
  funext i
  simp only [cv, cm, matCVec, Matrix.mulVec, dotProduct,
    sum_map (ce K) (cZero K) (cAdd K) (ce_zero K) (ce_add K), ce_mul]

theorem cv_conj {K : OrderedFieldS} {a : Nat} (v : VecC K a) :
    cv (vecCConj K v) = star (cv v) := by
  funext i
  exact ce_conj K (v i)

theorem cm_conj {K : OrderedFieldS} {a b : Nat} (A : MatC K a b) :
    cm (matCConj K A) = (cm A).map star := by
  apply Matrix.ext
  intro i j
  exact ce_conj K (A i j)

theorem cm_rat {K : OrderedFieldS} {a b : Nat} (A : MatQ a b) : cm (matQToC K A) = qc K A := by
  apply Matrix.ext
  intro i j; exact ce_rat K (A i j)

theorem cbil {K : OrderedFieldS} {a : Nat} (A : MatC K a a) (u v : VecC K a) :
    ce K (bilinearC K A u v) = cv u ⬝ᵥ (cm A *ᵥ cv v) := by
  simp only [bilinearC, dotProduct, Matrix.mulVec, cm, cv,
    sum_map (ce K) (cZero K) (cAdd K) (ce_zero K) (ce_add K), ce_mul]

theorem cm_sum {K : OrderedFieldS} {a b m : Nat} (A : Fin m → MatC K a b) :
    cm (sumFin (matCZero K a b) (matCAdd K) m A) = ∑ i, cm (A i) :=
  sum_map cm _ _ (cm_zero K a b) cm_add _ _

theorem qc_mul {K : OrderedFieldS} {a b c : Nat} (A : Matrix (Fin a) (Fin b) ℚ)
    (B : Matrix (Fin b) (Fin c) ℚ) : qc K (A * B) = qc K A * qc K B := by
  exact Matrix.map_mul (L := A) (M := B) (f := rc K)

theorem qc_one {K : OrderedFieldS} {a : Nat} : qc K (1 : Matrix (Fin a) (Fin a) ℚ) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [qc, Matrix.one_apply, h]

theorem qc_transpose {K : OrderedFieldS} {a b : Nat} (A : Matrix (Fin a) (Fin b) ℚ) :
    qc K Aᵀ = (qc K A)ᵀ := rfl


def pp {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) (p : Fin (n+1)) :=
  cm (H.P p)

def dual {n : Nat} (p : Fin (n+1)) : Fin (n+1) :=
  ⟨n - p.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem dual_sum {n : Nat} (p : Fin (n+1)) : p.val + (dual p).val = n := by
  have := p.isLt
  simp [dual]; omega

theorem dual_eq_iff {n : Nat} (p q : Fin (n+1)) : dual p = q ↔ p.val + q.val = n := by
  constructor
  · rintro rfl; exact dual_sum p
  · intro h; apply Fin.ext; simp [dual]; omega

theorem dual_dual {n : Nat} (p : Fin (n+1)) : dual (dual p) = p := by
  apply Fin.ext; have := dual_sum p; have := dual_sum (dual p); omega

theorem pp_idem {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) (p : Fin (n+1)) :
    pp H p * pp H p = pp H p := by
  simpa only [pp, cm_mul] using congrArg cm (H.idem p)

theorem pp_orth {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) (p q : Fin (n+1))
    (h : p ≠ q) : pp H p * pp H q = 0 := by
  simpa only [pp, cm_mul, cm_zero] using congrArg cm (H.orth p q h)

theorem pp_complete {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) :
    ∑ p, pp H p = 1 := by
  simpa only [pp, cm_sum, cm_id] using congrArg cm H.complete

theorem pp_conj {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) (p : Fin (n+1)) :
    (pp H p).map star = pp H (dual p) := by
  simpa only [pp, cm_conj, dual] using congrArg cm (H.conj_symm p)

def ip (K : OrderedFieldS) {n : Nat} (p : Fin (n+1)) : C K :=
  ce K (iPowZ K (2 * (p.val : Int) - (n : Int)))

def B {R : Type} [CommSemiring R] {d : Nat} (Q : Matrix (Fin d) (Fin d) R) (v w : Fin d → R) :=
  v ⬝ᵥ (Q *ᵥ w)

def pos {K : OrderedFieldS} (x : C K) : Prop := 0 < x.re ∧ x.im = 0

structure Polar {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n)
    (Q : Matrix (Fin d) (Fin d) ℚ) : Prop where
  symm : Qᵀ = signPowQ n • Q
  hr1 : ∀ (p q : Fin (n+1)), p.val + q.val ≠ n →
    ∀ (u v : Fin d → C K), pp H p *ᵥ u = u → pp H q *ᵥ v = v →
      B (qc K Q) u v = 0
  hr2 : ∀ (p : Fin (n+1)) (v : Fin d → C K), pp H p *ᵥ v = v → v ≠ 0 →
      pos (ip K p * B (qc K Q) v (star v))

theorem polar_iff {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n)
    (Q : MatQ d d) : IsPolarization H Q ↔ Polar H Q := by
  constructor
  · intro h
    constructor
    · apply Matrix.ext; intro i j; exact h.symm i j
    · intro p q hp u v hu hv
      obtain ⟨u, rfl⟩ := cv_surj u
      obtain ⟨v, rfl⟩ := cv_surj v
      have hu' : matCVec K (H.P p) u = u := cv_inj (by rw [cv_mul]; exact hu)
      have hv' : matCVec K (H.P q) v = v := cv_inj (by rw [cv_mul]; exact hv)
      simpa only [cbil, cm_rat, ce_zero, B] using congrArg (ce K) (h.hr1 p q hp u v hu' hv')
    · intro p v hv hn
      obtain ⟨v, rfl⟩ := cv_surj v
      have hv' : matCVec K (H.P p) v = v := cv_inj (by rw [cv_mul]; exact hv)
      have hn' : v ≠ vecCZero K d := by intro e; exact hn (by rw [e, cv_zero])
      have hh := h.hr2 p v hv' hn'
      change pos (ce K (cMul K (iPowZ K (2 * (p.val : Int) - (n : Int))) (bilinearC K (matQToC K Q) v (vecCConj K v)))) at hh
      simpa only [ce_mul, cbil, cm_rat, cv_conj, ip, B] using hh
  · intro h
    constructor
    · intro i j; exact congr_fun (congr_fun h.symm i) j
    · intro p q hp u v hu hv
      apply (ce K).injective
      rw [cbil, cm_rat, ce_zero]
      exact h.hr1 p q hp (cv u) (cv v) (by rw [pp, ← cv_mul, hu]) (by rw [pp, ← cv_mul, hv])
    · intro p v hv hn
      have hv' : pp H p *ᵥ cv v = cv v := by rw [pp, ← cv_mul, hv]
      have hn' : cv v ≠ 0 := by intro e; apply hn; apply cv_inj; rw [cv_zero]; exact e
      have hh := h.hr2 p (cv v) hv' hn'
      change pos (ce K (cMul K (iPowZ K (2 * (p.val : Int) - (n : Int))) (bilinearC K (matQToC K Q) v (vecCConj K v)))) 
      rw [ce_mul, cbil, cm_rat, cv_conj]
      exact hh

theorem pp_fixed {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) (p : Fin (n+1))
    (v : Fin d → C K) : pp H p *ᵥ (pp H p *ᵥ v) = pp H p *ᵥ v := by
  rw [Matrix.mulVec_mulVec, pp_idem]

theorem pp_split {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) (v : Fin d → C K) :
    ∑ p, pp H p *ᵥ v = v := by
  rw [← Matrix.sum_mulVec, pp_complete, Matrix.one_mulVec]

theorem star_mulvec {K : OrderedFieldS} {a b : Nat} (A : Matrix (Fin a) (Fin b) (C K))
    (v : Fin b → C K) : star (A *ᵥ v) = A.map star *ᵥ star v := by
  funext i
  change star (∑ j, A i j * v j) = ∑ j, star (A i j) * star (v j)
  simp only [star_sum, star_mul, mul_comm]

theorem star_qc {K : OrderedFieldS} {a b : Nat} (A : Matrix (Fin a) (Fin b) ℚ) :
    (qc K A).map star = qc K A := by
  apply Matrix.ext; intro i j
  change star (rc K (A i j)) = rc K (A i j)
  ext <;> simp [rc, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

theorem B_pull {R : Type} [CommSemiring R] {a b : Nat} (Q : Matrix (Fin a) (Fin a) R)
    (J : Matrix (Fin a) (Fin b) R) (u v : Fin b → R) :
    B (Jᵀ * (Q * J)) u v = B Q (J *ᵥ u) (J *ᵥ v) := by
  simp only [B, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

theorem B_rightSum {R : Type} [CommSemiring R] {d : Nat} (Q : Matrix (Fin d) (Fin d) R)
    (u : Fin d → R) {ι : Type} [Fintype ι] (v : ι → Fin d → R) :
    B Q u (∑ i, v i) = ∑ i, B Q u (v i) := by
  simp only [B, Matrix.mulVec_sum, dotProduct_sum]

theorem B_leftSum {R : Type} [CommSemiring R] {d : Nat} (Q : Matrix (Fin d) (Fin d) R)
    (v : Fin d → R) {ι : Type} [Fintype ι] (u : ι → Fin d → R) :
    B Q (∑ i, u i) v = ∑ i, B Q (u i) v := by
  simp only [B, sum_dotProduct]

theorem B_smul {R : Type} [CommSemiring R] {d : Nat} (Q : Matrix (Fin d) (Fin d) R)
    (a : R) (u v : Fin d → R) :
    B Q (a • u) v = a * B Q u v := by
  simp only [B, smul_dotProduct, smul_eq_mul]

theorem pos_sum {K : OrderedFieldS} {ι : Type} [Fintype ι] (f : ι → C K)
    (h : ∀ i, f i = 0 ∨ pos (f i)) (hn : ∃ i, pos (f i)) : pos (∑ i, f i) := by
  classical
  have hr : (∑ i, f i).re = ∑ i, (f i).re := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  have hi : (∑ i, f i).im = ∑ i, (f i).im := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  refine ⟨?_, ?_⟩
  · rw [hr]
    apply Finset.sum_pos'
    · intro i _
      rcases h i with e | e
      · rw [e]; simp
      · exact e.1.le
    · obtain ⟨i, hi⟩ := hn
      exact ⟨i, Finset.mem_univ _, hi.1⟩
  · rw [hi]
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with e | e
    · rw [e]; rfl
    · exact e.2


theorem B_sum {R : Type} [CommSemiring R] {d : Nat} {ι : Type} [Fintype ι]
    (Q : ι → Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    B (∑ r, Q r) u v = ∑ r, B (Q r) u v := by
  simp only [B, Matrix.sum_mulVec, dotProduct_sum]

theorem qc_sum {K : OrderedFieldS} {a b : Nat} {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin a) (Fin b) ℚ) : qc K (∑ i, A i) = ∑ i, qc K (A i) := by
  apply Matrix.ext; intro i j
  simp [qc, Matrix.sum_apply]

theorem qc_zero {K : OrderedFieldS} {a b : Nat} :
    qc K (0 : Matrix (Fin a) (Fin b) ℚ) = 0 := Matrix.map_zero _ (map_zero _)

theorem qc_inj {K : OrderedFieldS} : Function.Injective (rc K) := by
  intro x y h
  have hh : (x : K.E) = (y : K.E) := congrArg QuadraticAlgebra.re h
  exact Rat.cast_injective hh

theorem scalar_symm {R : Type} [CommSemiring R] {a b : Nat} (Q : Matrix (Fin a) (Fin a) R)
    (J : Matrix (Fin a) (Fin b) R) (s : R) (h : Qᵀ = s • Q) :
    (Jᵀ * (Q * J))ᵀ = s • (Jᵀ * (Q * J)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

theorem fixed_map {R : Type} [CommSemiring R] {a b : Nat}
    (P : Matrix (Fin a) (Fin a) R) (P' : Matrix (Fin b) (Fin b) R)
    (J : Matrix (Fin a) (Fin b) R) (h : P * J = J * P')
    (v : Fin b → R) (hv : P' *ᵥ v = v) : P *ᵥ (J *ᵥ v) = J *ᵥ v := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hv]

theorem star_fixed {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n)
    (p : Fin (n+1)) (v : Fin d → C K) (h : pp H p *ᵥ v = v) :
    pp H (dual p) *ᵥ star v = star v := by
  rw [← pp_conj, ← star_mulvec, h]

theorem bc_zero {R : Type} [CommSemiring R] {d : Nat} (Q : Matrix (Fin d) (Fin d) R)
    (u : Fin d → R) : B Q 0 u = 0 := by simp [B]

theorem weil_pos {K : OrderedFieldS} {d n : Nat} {H : PureHodgeStructure K d n} {Q}
    (h : Polar H Q) (v : Fin d → C K) (hn : v ≠ 0) :
    pos (B (qc K Q) (cm (weilOp H) *ᵥ v) (star v)) := by
  have hw : cm (weilOp H) *ᵥ v = ∑ p, ip K p • (pp H p *ᵥ v) := by
    simp only [weilOp, cm_sum, cm_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, ip, pp]
  rw [hw, B_leftSum]
  have ht : ∀ p, B (qc K Q) (ip K p • (pp H p *ᵥ v)) (star v) =
      ip K p * B (qc K Q) (pp H p *ᵥ v) (star (pp H p *ᵥ v)) := by
    intro p
    rw [B_smul]
    congr 1
    have hh : star v = ∑ q, star (pp H q *ᵥ v) := by rw [← star_sum, pp_split]
    rw [hh, B_rightSum]
    rw [Finset.sum_eq_single p]
    · intro q _ hnq
      apply h.hr1 p (dual q)
      · intro hh
        have eq := (dual_eq_iff p (dual q)).mpr hh
        exact hnq (by rw [← dual_dual q, ← eq, dual_dual])
      · exact pp_fixed H p v
      · exact star_fixed H q _ (pp_fixed H q v)
    · simp
  simp_rw [ht]
  apply pos_sum
  · intro p
    by_cases e : pp H p *ᵥ v = 0
    · left; rw [e, bc_zero, mul_zero]
    · right; exact h.hr2 p _ (pp_fixed H p v) e
  · by_contra! hh
    apply hn
    rw [← pp_split H v]
    apply Finset.sum_eq_zero
    intro p _
    by_contra he
    exact hh p (h.hr2 p _ (pp_fixed H p v) he)

theorem qc_leftInv {a b : Nat} (J : Matrix (Fin a) (Fin b) ℚ)
    (hi : ∀ x : Fin b → ℚ, J *ᵥ x = 0 → x = 0) :
    ∃ L : Matrix (Fin b) (Fin a) ℚ, L * J = 1 := by
  have hker : (Matrix.toLin' J).ker = ⊥ := LinearMap.ker_eq_bot'.mpr hi
  obtain ⟨L, hL⟩ := (Matrix.toLin' J).exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  have h := congrArg LinearMap.toMatrix' hL
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] using h

theorem qc_mulvec_inj {K : OrderedFieldS} {a b : Nat} (J : Matrix (Fin a) (Fin b) ℚ)
    (hi : ∀ x : Fin b → ℚ, J *ᵥ x = 0 → x = 0) :
    ∀ x : Fin b → C K, qc K J *ᵥ x = 0 → x = 0 := by
  obtain ⟨L, hL⟩ := qc_leftInv J hi
  have hh := congrArg (qc K) hL
  rw [qc_mul, qc_one] at hh
  intro x hx
  calc
    x = (1 : Matrix (Fin b) (Fin b) (C K)) *ᵥ x := by simp
    _ = qc K L *ᵥ (qc K J *ᵥ x) := by rw [Matrix.mulVec_mulVec, hh]
    _ = 0 := by simp [hx]

theorem pull_polar {K : OrderedFieldS} {a b n : Nat}
    {H : PureHodgeStructure K a n} {W : PureHodgeStructure K b n}
    {Q : Matrix (Fin a) (Fin a) ℚ} (h : Polar H Q) (J : Matrix (Fin a) (Fin b) ℚ)
    (hj : ∀ x : Fin b → ℚ, J *ᵥ x = 0 → x = 0)
    (hc : ∀ p, pp H p * qc K J = qc K J * pp W p) :
    Polar W (Jᵀ * (Q * J)) := by
  constructor
  · exact scalar_symm Q J _ h.symm
  · intro p q hp u v hu hv
    rw [qc_mul, qc_mul, qc_transpose, B_pull]
    exact h.hr1 p q hp _ _ (fixed_map _ _ _ (hc p) _ hu) (fixed_map _ _ _ (hc q) _ hv)
  · intro p v hv hn
    rw [qc_mul, qc_mul, qc_transpose, B_pull]
    have hs : qc K J *ᵥ star v = star (qc K J *ᵥ v) := by rw [star_mulvec, star_qc]
    rw [hs]
    apply h.hr2 p _ (fixed_map _ _ _ (hc p) _ hv)
    exact fun e => hn (qc_mulvec_inj J hj _ e)

theorem lefschetz_polar {K : OrderedFieldS} {d n m : Nat}
    {H : PureHodgeStructure K d n} {dims : Fin m → Nat}
    {pieces : ∀ r : Fin m, PureHodgeStructure K (dims r) n}
    (L : LefschetzDecomposition H m dims pieces)
    (Qs : ∀ r : Fin m, MatQ (dims r) (dims r)) (h : ∀ r, Polar (pieces r) (Qs r)) :
    Polar H (lefschetzPolarization L Qs) := by
  let E (r : Fin m) := qc K (L.E r)
  let T (r : Fin m) := qc K (L.Pi r)
  have hself (r : Fin m) : T r * E r = 1 := by
    have hh := congrArg (qc K) (L.pi_e_self r)
    change qc K (Matrix.of (matQMul (L.Pi r) (L.E r))) = qc K (Matrix.of (matQId (dims r))) at hh
    rw [qmul, qc_mul, qid, qc_one] at hh
    exact hh
  have hother (r s : Fin m) (hne : r ≠ s) : T r * E s = 0 := by
    have hh := congrArg (qc K) (L.pi_e_other r s hne)
    change qc K (Matrix.of (matQMul (L.Pi r) (L.E s))) = qc K (0 : Matrix (Fin (dims r)) (Fin (dims s)) ℚ) at hh
    rw [qmul, qc_mul, qc_zero] at hh
    exact hh
  have hsum : ∑ r, E r * T r = 1 := by
    have hh := congrArg (qc K) L.sum_e_pi
    change qc K (sumFin (0 : Matrix (Fin d) (Fin d) ℚ) (· + ·) m (fun r => Matrix.of (matQMul (L.E r) (L.Pi r)))) = qc K (Matrix.of (matQId d)) at hh
    rw [sum_eq, qc_sum, qid, qc_one] at hh
    simp only [qmul, qc_mul] at hh
    exact hh
  have hc (r : Fin m) (p : Fin (n+1)) : pp H p * E r = E r * pp (pieces r) p := by
    simpa only [cm_mul, cm_rat, pp, E] using congrArg cm (L.hodge_compat r p)
  have hT (r : Fin m) (p : Fin (n+1)) : pp (pieces r) p * T r = T r * pp H p := by
    calc
      pp (pieces r) p * T r = T r * (E r * (pp (pieces r) p * T r)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hself, Matrix.one_mul]
      _ = T r * (pp H p * (E r * T r)) := by rw [← Matrix.mul_assoc (E r), ← hc, Matrix.mul_assoc (pp H p)]
      _ = T r * pp H p := by
        have hs : T r * pp H p = ∑ s, T r * (pp H p * (E s * T s)) := by
          rw [← Matrix.mul_sum, ← Matrix.mul_sum, hsum, mul_one]
        rw [hs]
        symm
        apply Finset.sum_eq_single r
        · intro s _ hn
          rw [← Matrix.mul_assoc (pp H p), hc, ← Matrix.mul_assoc (T r), ← Matrix.mul_assoc (T r), hother r s (Ne.symm hn), Matrix.zero_mul, Matrix.zero_mul]
        · simp
  have hQ : Matrix.of (lefschetzPolarization L Qs) =
      ∑ r, (Matrix.of (L.Pi r))ᵀ * (Matrix.of (Qs r) * Matrix.of (L.Pi r)) := by
    change sumFin (0 : Matrix (Fin d) (Fin d) ℚ) (· + ·) m (fun r => Matrix.of (matQMul (matQTranspose (L.Pi r)) (matQMul (Qs r) (L.Pi r)))) = _
    rw [sum_eq]
    apply Finset.sum_congr rfl
    intro r _
    rw [qmul]
    change (Matrix.of (L.Pi r))ᵀ * Matrix.of (matQMul (Qs r) (L.Pi r)) = _
    rw [qmul]
  have hqc : qc K (lefschetzPolarization L Qs) =
      ∑ r, (T r)ᵀ * (qc K (Qs r) * T r) := by
    change qc K (Matrix.of (lefschetzPolarization L Qs)) = _
    rw [hQ, qc_sum]
    simp only [qc_mul, qc_transpose]
    rfl
  constructor
  · change (Matrix.of (lefschetzPolarization L Qs))ᵀ = signPowQ n • Matrix.of (lefschetzPolarization L Qs)
    rw [hQ, Matrix.transpose_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact scalar_symm (Matrix.of (Qs r)) (Matrix.of (L.Pi r)) _ (h r).symm
  · intro p q hp u v hu hv
    rw [hqc, B_sum]
    apply Finset.sum_eq_zero
    intro r _
    rw [B_pull]
    exact (h r).hr1 p q hp _ _ (fixed_map _ _ _ (hT r p) _ hu) (fixed_map _ _ _ (hT r q) _ hv)
  · intro p v hv hn
    rw [hqc, B_sum, Finset.mul_sum]
    simp_rw [B_pull]
    have hs (r : Fin m) : T r *ᵥ star v = star (T r *ᵥ v) := by
      rw [star_mulvec]; exact congrArg (fun A => A *ᵥ star v) (star_qc (L.Pi r)).symm
    simp_rw [hs]
    apply pos_sum
    · intro r
      by_cases hz : T r *ᵥ v = 0
      · left; rw [hz, bc_zero, mul_zero]
      · right; exact (h r).hr2 p _ (fixed_map _ _ _ (hT r p) _ hv) hz
    · by_contra! hne
      apply hn
      have hh : ∀ r, T r *ᵥ v = 0 := by
        intro r
        by_contra hz
        exact hne r ((h r).hr2 p _ (fixed_map _ _ _ (hT r p) _ hv) hz)
      calc
        v = (∑ r, E r * T r) *ᵥ v := by rw [hsum, Matrix.one_mulVec]
        _ = 0 := by simp [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hh]


theorem pol_kernel {K : OrderedFieldS} {d n : Nat} {H : PureHodgeStructure K d n}
    {Q : Matrix (Fin d) (Fin d) ℚ} (h : Polar H Q) (v : Fin d → C K)
    (hv : qc K Q *ᵥ v = 0) : v = 0 := by
  by_contra hn
  have hh := weil_pos h v hn
  have e : qc K Q *ᵥ star v = 0 := by
    rw [← star_qc Q, ← star_mulvec, hv, star_zero]
  rw [B, e, dotProduct_zero] at hh
  exact (lt_irrefl (0 : K.E)) hh.1

theorem pol_unit {K : OrderedFieldS} {d n : Nat} {H : PureHodgeStructure K d n}
    {Q : Matrix (Fin d) (Fin d) ℚ} (h : Polar H Q) : IsUnit Q := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (LinearMap.ker_eq_bot (f := Q.mulVecLin)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hv' : Q *ᵥ v = 0 := hv
  have e : qc K Q *ᵥ (fun i => rc K (v i)) = 0 := by
    funext i
    change (Q.map (rc K) *ᵥ ((rc K) ∘ v)) i = 0
    rw [← RingHom.map_mulVec, hv']
    exact map_zero _
  have hz := pol_kernel h _ e
  funext i
  apply qc_inj (K := K)
  simpa only [Pi.zero_apply, map_zero] using congr_fun hz i

theorem B_cross {R : Type} [CommSemiring R] {d a b : Nat} (Q : Matrix (Fin d) (Fin d) R)
    (A : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R)
    (u : Fin a → R) (v : Fin b → R) :
    u ⬝ᵥ ((Aᵀ * Q * D) *ᵥ v) = B Q (A *ᵥ u) (D *ᵥ v) := by
  simp only [B, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

theorem pol_orth_mat {K : OrderedFieldS} {d n : Nat} {H : PureHodgeStructure K d n}
    {Q : Matrix (Fin d) (Fin d) ℚ} (h : Polar H Q) (p q : Fin (n+1))
    (hne : p.val + q.val ≠ n) : (pp H p)ᵀ * qc K Q * pp H q = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec]
  apply dotProduct_eq_zero
  intro u
  rw [dotProduct_comm, B_cross]
  exact h.hr1 p q hne _ _ (pp_fixed H p u) (pp_fixed H q v)

theorem pol_adj {K : OrderedFieldS} {d n : Nat} {H : PureHodgeStructure K d n}
    {Q : Matrix (Fin d) (Fin d) ℚ} (h : Polar H Q) (p : Fin (n+1)) :
    qc K Q * pp H p = (pp H (dual p))ᵀ * qc K Q := by
  have hs : ∑ q, (pp H q)ᵀ = 1 := by rw [← Matrix.transpose_sum, pp_complete, Matrix.transpose_one]
  calc
    qc K Q * pp H p = ∑ q, (pp H q)ᵀ * qc K Q * pp H p := by
      rw [← Matrix.sum_mul, ← Matrix.sum_mul, hs, Matrix.one_mul]
    _ = (pp H (dual p))ᵀ * qc K Q * pp H p := by
      apply Finset.sum_eq_single (dual p)
      · intro q _ hn
        apply pol_orth_mat h
        intro e
        exact hn ((dual_eq_iff p q).mpr (by omega)).symm
      · simp
    _ = ∑ q, (pp H (dual p))ᵀ * qc K Q * pp H q := by
      symm
      apply Finset.sum_eq_single p
      · intro q _ hn
        apply pol_orth_mat h
        intro e
        have h' := (dual_eq_iff (dual p) q).mpr e
        rw [dual_dual] at h'
        exact hn h'.symm
      · simp
    _ = (pp H (dual p))ᵀ * qc K Q := by
      rw [← Matrix.mul_sum, pp_complete, Matrix.mul_one]

theorem projection {K : OrderedFieldS} {a b n : Nat}
    {H : PureHodgeStructure K a n} {W : PureHodgeStructure K b n}
    {Q : Matrix (Fin a) (Fin a) ℚ} (h : Polar H Q)
    (J : Matrix (Fin a) (Fin b) ℚ)
    (hc : ∀ p, pp H p * qc K J = qc K J * pp W p)
    (hW : Polar W (Jᵀ * (Q * J))) :
    ∃ L : Matrix (Fin b) (Fin a) ℚ,
      L * J = 1 ∧
      (∀ p, pp W p * qc K L = qc K L * pp H p) ∧
      (∀ (w : Fin b → ℚ) (y : Fin a → ℚ),
        L *ᵥ y = 0 → B Q (J *ᵥ w) y = 0) := by
  let G := Jᵀ * (Q * J)
  obtain ⟨U, hU⟩ := pol_unit hW
  let D : Matrix (Fin b) (Fin b) ℚ := ↑(U⁻¹)
  have hd : D * G = 1 := by
    change D * (Jᵀ * (Q * J)) = 1
    rw [← hU]
    exact U.inv_mul
  have hd' : G * D = 1 := by
    change (Jᵀ * (Q * J)) * D = 1
    rw [← hU]
    exact U.mul_inv
  let L := D * (Jᵀ * Q)
  have hL : L * J = 1 := by
    dsimp only [L, G] at *
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hd]
  have hL' : G * L = Jᵀ * Q := by
    change G * (D * (Jᵀ * Q)) = _
    rw [← Matrix.mul_assoc, hd', Matrix.one_mul]
  have hdc : qc K D * qc K G = 1 := by
    have e := congrArg (qc K) hd
    rw [qc_mul, qc_one] at e
    exact e
  have hGc : qc K G * qc K L = (qc K J)ᵀ * qc K Q := by
    have e := congrArg (qc K) hL'
    rw [qc_mul (K := K) G L, qc_mul (K := K) Jᵀ Q, qc_transpose] at e
    exact e
  refine ⟨L, hL, ?_, ?_⟩
  · intro p
    have ha := pol_adj hW p
    change qc K G * pp W p = _ at ha
    have ht := congrArg Matrix.transpose (hc (dual p))
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at ht
    have e : qc K G * (pp W p * qc K L) = qc K G * (qc K L * pp H p) := by
      rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc, hGc, ← Matrix.mul_assoc, ← ht,
        Matrix.mul_assoc, ← pol_adj h p, ← Matrix.mul_assoc, ← hGc, Matrix.mul_assoc]
    have ee := congrArg (fun A => qc K D * A) e
    simpa only [← Matrix.mul_assoc (qc K D), hdc, Matrix.one_mul] using ee
  · intro w y hy
    have hh : (Jᵀ * Q) *ᵥ y = 0 := by rw [← hL', ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
    rw [B, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hh, dotProduct_zero]


abbrev RK : OrderedFieldS where
  E := ℝ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  lt := (· < ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  one_ne_zero := one_ne_zero
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  lt_irrefl := lt_irrefl
  lt_trans := fun _ _ _ => lt_trans
  lt_trichotomy := lt_trichotomy
  add_lt_add_left := fun _ _ _ h => add_lt_add_right h _
  mul_pos := fun _ _ => mul_pos

def ze : ComplexK RK ≃ ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv := by intro z; cases z; rfl
  right_inv := by intro z; cases z; rfl

def zm {a b : Nat} (A : MatC RK a b) : Matrix (Fin a) (Fin b) ℂ := fun i j => ze (A i j)
def zv {a : Nat} (v : VecC RK a) : Fin a → ℂ := fun i => ze (v i)
def Z {a b : Nat} (A : Matrix (Fin a) (Fin b) ℂ) : MatC RK a b := fun i j => ze.symm (A i j)
def zq {a b : Nat} (A : Matrix (Fin a) (Fin b) ℚ) : Matrix (Fin a) (Fin b) ℂ :=
  A.map (Rat.castHom ℂ)

theorem zm_Z {a b : Nat} (A : Matrix (Fin a) (Fin b) ℂ) : zm (Z A) = A := by
  apply Matrix.ext
  intro i j
  exact ze.apply_symm_apply _

theorem zm_inj {a b : Nat} : Function.Injective (@zm a b) := by
  intro A B h
  funext i j
  exact ze.injective (congr_fun (congr_fun h i) j)

theorem zv_inj {a : Nat} : Function.Injective (@zv a) := by
  intro A B h
  funext i
  exact ze.injective (congr_fun h i)

theorem ze_zero : ze (cZero RK) = 0 := rfl
theorem ze_one : ze (cOne RK) = 1 := rfl
theorem ze_add (x y : ComplexK RK) : ze (cAdd RK x y) = ze x + ze y := rfl
theorem ze_neg (x : ComplexK RK) : ze (cNeg RK x) = -ze x := rfl
theorem ze_i : ze (cI RK) = Complex.I := rfl
theorem ze_mul (x y : ComplexK RK) : ze (cMul RK x y) = ze x * ze y := by
  apply Complex.ext <;> simp [ze, cMul, RK, sub_eq_add_neg]
theorem ze_conj (x : ComplexK RK) : ze (cConj RK x) = star (ze x) := rfl

theorem real_nat (n : Nat) : natCastF RK n = (n : ℝ) := by
  induction n with
  | zero => simp [natCastF]
  | succ n h =>
    rw [natCastF, Nat.cast_succ, ← h]

theorem real_int (z : Int) : intCastF RK z = (z : ℝ) := by
  cases z with
  | ofNat n => exact real_nat n
  | negSucc n =>
    simp only [intCastF, Int.cast_negSucc, ← real_nat]

theorem real_rat (q : ℚ) : ratCastF RK q = (q : ℝ) := by
  rw [ratCastF, real_int, real_nat, Rat.cast_def, div_eq_mul_inv]

theorem ze_rat (q : ℚ) : ze (cOfRat RK q) = (q : ℂ) := by
  apply Complex.ext
  · exact real_rat q
  · symm; exact Complex.ratCast_im q

theorem zm_zero (a b : Nat) : zm (matCZero RK a b) = 0 := rfl
theorem zv_zero (a : Nat) : zv (vecCZero RK a) = 0 := rfl
theorem zm_id (a : Nat) : zm (matCId RK a) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [zm, matCId, h, ze_zero, ze_one, Matrix.one_apply]

theorem zm_add {a b : Nat} (A B : MatC RK a b) :
    zm (matCAdd RK A B) = zm A + zm B := rfl

theorem zm_mul {a b c : Nat} (A : MatC RK a b) (B : MatC RK b c) :
    zm (matCMul RK A B) = zm A * zm B := by
  apply Matrix.ext
  intro i j
  simp only [zm, matCMul, Matrix.mul_apply, sum_map ze (cZero RK) (cAdd RK) ze_zero ze_add, ze_mul]

theorem zv_mul {a b : Nat} (A : MatC RK a b) (v : VecC RK b) :
    zv (matCVec RK A v) = zm A *ᵥ zv v := by
  funext i
  simp only [zv, zm, matCVec, Matrix.mulVec, dotProduct,
    sum_map ze (cZero RK) (cAdd RK) ze_zero ze_add, ze_mul]

theorem zm_conj {a b : Nat} (A : MatC RK a b) :
    zm (matCConj RK A) = (zm A).map star := by
  apply Matrix.ext
  intro i j
  exact ze_conj (A i j)

theorem zv_conj {a : Nat} (v : VecC RK a) : zv (vecCConj RK v) = star (zv v) := rfl

theorem zm_rat {a b : Nat} (A : MatQ a b) : zm (matQToC RK A) = zq A := by
  apply Matrix.ext
  intro i j
  exact ze_rat (A i j)

theorem zbil {a : Nat} (A : MatC RK a a) (u v : VecC RK a) :
    ze (bilinearC RK A u v) = B (zm A) (zv u) (zv v) := by
  simp only [B, bilinearC, dotProduct, Matrix.mulVec, zm, zv,
    sum_map ze (cZero RK) (cAdd RK) ze_zero ze_add, ze_mul]

theorem zm_sum {a b m : Nat} (A : Fin m → MatC RK a b) :
    zm (sumFin (matCZero RK a b) (matCAdd RK) m A) = ∑ i, zm (A i) :=
  sum_map zm _ _ (zm_zero a b) zm_add _ _

def HP {d n : Nat} (P : Fin (n+1) → Matrix (Fin d) (Fin d) ℂ)
    (idem : ∀ p, P p * P p = P p)
    (orth : ∀ p q, p ≠ q → P p * P q = 0)
    (complete : ∑ p, P p = 1)
    (conj : ∀ p, (P p).map star = P (dual p)) : PureHodgeStructure RK d n where
  P p := Z (P p)
  idem p := zm_inj (by rw [zm_mul, zm_Z, idem])
  orth p q h := zm_inj (by rw [zm_mul, zm_Z, zm_Z, orth _ _ h, zm_zero])
  complete := zm_inj (by rw [zm_sum, zm_id]; simpa only [zm_Z] using complete)
  conj_symm p := zm_inj (by rw [zm_conj, zm_Z, zm_Z]; exact conj p)

theorem real_polar {d n : Nat} (H : PureHodgeStructure RK d n) (Q : MatQ d d)
    (hs : ∀ i j, Q j i = signPowQ n * Q i j)
    (h1 : ∀ p q : Fin (n+1), p.val + q.val ≠ n →
      ∀ u v : Fin d → ℂ, zm (H.P p) *ᵥ u = u → zm (H.P q) *ᵥ v = v → B (zq Q) u v = 0)
    (h2 : ∀ p : Fin (n+1), ∀ v : Fin d → ℂ, zm (H.P p) *ᵥ v = v → v ≠ 0 →
      let x := ze (iPowZ RK (2 * (p.val : Int) - (n : Int))) * B (zq Q) v (star v)
      0 < x.re ∧ x.im = 0) : IsPolarization H Q := by
  constructor
  · exact hs
  · intro p q hp u v hu hv
    apply ze.injective
    rw [zbil, zm_rat, ze_zero]
    exact h1 p q hp _ _ (by rw [← zv_mul, hu]) (by rw [← zv_mul, hv])
  · intro p v hv hn
    have hv' : zm (H.P p) *ᵥ zv v = zv v := by rw [← zv_mul, hv]
    have hn' : zv v ≠ 0 := by intro e; exact hn (zv_inj (by rw [e, zv_zero]))
    have h := h2 p (zv v) hv' hn'
    let x := cMul RK (iPowZ RK (2 * (p.val : Int) - (n : Int)))
      (bilinearC RK (matQToC RK Q) v (vecCConj RK v))
    change 0 < (ze x).re ∧ (ze x).im = 0
    dsimp only [x]
    rw [ze_mul, zbil, zm_rat, zv_conj]
    exact h


def PL (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨1/2, t/2⟩, ⟨0, -1/2⟩; ⟨0, (t^2+1)/2⟩, ⟨1/2, -t/2⟩]

theorem PL_idem (t : ℝ) : PL t * PL t = PL t := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [PL, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem PL_conj (t : ℝ) : (PL t).map star = 1 - PL t := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [PL, Matrix.one_apply, Complex.sub_re, Complex.sub_im, Complex.star_def]

theorem PR_idem (t : ℝ) : (1 - PL t) * (1 - PL t) = 1 - PL t := by
  rw [sub_mul, one_mul, mul_sub, mul_one, PL_idem, sub_self, sub_zero]

theorem PL_PR (t : ℝ) : PL t * (1 - PL t) = 0 := by
  rw [mul_sub, mul_one, PL_idem, sub_self]

theorem PR_PL (t : ℝ) : (1 - PL t) * PL t = 0 := by
  rw [sub_mul, one_mul, PL_idem, sub_self]

theorem PR_conj (t : ℝ) : (1 - PL t).map star = PL t := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.map star) (PL_conj t)
  rw [show ((PL t).map star).map star = PL t from by
    apply Matrix.ext; intro i j; exact star_star _] at h
  exact h.symm

def PF1 (p : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p = 0 then PL 0 else 1 - PL 0

def PF2 (t : ℝ) (p : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p = 0 then PL t else if p = 1 then 0 else 1 - PL t

def Wgood : PureHodgeStructure RK 2 1 :=
  HP PF1 (by intro p; fin_cases p <;> simp [PF1, PL_idem, PR_idem])
    (by intro p q hn; fin_cases p <;> fin_cases q <;> simp_all [PF1, PL_PR, PR_PL])
    (by simp [Fin.sum_univ_two, PF1])
    (by intro p; fin_cases p; exact PL_conj 0; exact PR_conj 0)

def Hbad (t : ℝ) : PureHodgeStructure RK 2 2 :=
  HP (PF2 t) (by intro p; fin_cases p <;> simp [PF2, PL_idem, PR_idem])
    (by intro p q hn; fin_cases p <;> fin_cases q <;> simp_all [PF2, PL_PR, PR_PL])
    (by simp [Fin.sum_univ_three, PF2])
    (by
      intro p
      fin_cases p
      · exact PL_conj t
      · exact Matrix.map_zero star (star_zero ℂ)
      · exact PR_conj t)

theorem zm_Wgood (p : Fin 2) : zm (Wgood.P p) = PF1 p := zm_Z _
theorem zm_Hbad (t : ℝ) (p : Fin 3) : zm ((Hbad t).P p) = PF2 t p := zm_Z _

def Qgood : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

theorem Qgood_eval (u v : Fin 2 → ℂ) :
    B (zq Qgood) u v = -(u 0 * v 1) + u 1 * v 0 := by
  simp [B, zq, Qgood, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem PL_fixed (v : Fin 2 → ℂ) (h : PL 0 *ᵥ v = v) : v 1 = Complex.I * v 0 := by
  have e := congr_fun h 1
  norm_num [PL, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
  have he : (⟨0, 1 / 2⟩ : ℂ) = Complex.I / 2 := by apply Complex.ext <;> norm_num
  have hf : (⟨1 / 2, 0⟩ : ℂ) = 1/2 := by apply Complex.ext <;> norm_num
  rw [he, hf] at e
  linear_combination -2 * e

theorem PR_fixed (v : Fin 2 → ℂ) (h : (1 - PL 0) *ᵥ v = v) : v 1 = -Complex.I * v 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self] at h
  have e := congr_fun h 1
  norm_num [PL, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
  have he : (⟨0, 1 / 2⟩ : ℂ) = Complex.I / 2 := by apply Complex.ext <;> norm_num
  have hf : (⟨1 / 2, 0⟩ : ℂ) = 1/2 := by apply Complex.ext <;> norm_num
  rw [he, hf] at e
  linear_combination 2 * e

theorem iPow0 : ze (iPowZ RK (-1)) = -Complex.I := by
  rfl

theorem iPow1 : ze (iPowZ RK 1) = Complex.I := rfl

theorem Wgood_polar : IsPolarization Wgood Qgood := by
  apply real_polar
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Qgood, signPowQ]
  · intro p q hp u v hu hv
    rw [zm_Wgood] at hu hv
    fin_cases p <;> fin_cases q
    · change PL 0 *ᵥ u = u at hu
      change PL 0 *ᵥ v = v at hv
      rw [Qgood_eval, PL_fixed u hu, PL_fixed v hv]; ring
    · exact (hp (by decide)).elim
    · exact (hp (by decide)).elim
    · change (1 - PL 0) *ᵥ u = u at hu
      change (1 - PL 0) *ᵥ v = v at hv
      rw [Qgood_eval, PR_fixed u hu, PR_fixed v hv]; ring
  · intro p v hv hn
    rw [zm_Wgood] at hv
    have hn0 : v 0 ≠ 0 := by
      intro e
      apply hn
      funext i
      fin_cases i
      · exact e
      · fin_cases p
        · change PL 0 *ᵥ v = v at hv
          simp [PL_fixed v hv, e]
        · change (1 - PL 0) *ᵥ v = v at hv
          simp [PR_fixed v hv, e]
    have hnorm : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
      by_contra! h
      apply hn0
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
    fin_cases p
    · change PL 0 *ᵥ v = v at hv
      change 0 < (ze (iPowZ RK (-1)) * B (zq Qgood) v (star v)).re ∧
        (ze (iPowZ RK (-1)) * B (zq Qgood) v (star v)).im = 0
      rw [iPow0, Qgood_eval]
      simp only [Pi.star_apply]
      rw [PL_fixed v hv]
      constructor
      · simp [Complex.mul_re, Complex.mul_im]
        nlinarith
      · simp [Complex.mul_re, Complex.mul_im]; ring
    · change (1 - PL 0) *ᵥ v = v at hv
      change 0 < (ze (iPowZ RK 1) * B (zq Qgood) v (star v)).re ∧
        (ze (iPowZ RK 1) * B (zq Qgood) v (star v)).im = 0
      rw [iPow1, Qgood_eval]
      simp only [Pi.star_apply]
      rw [PR_fixed v hv]
      constructor
      · simp [Complex.mul_re, Complex.mul_im]
        nlinarith
      · simp [Complex.mul_re, Complex.mul_im]; ring


def block2 {R : Type} [Zero R] (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0;
     0, 0, A 0 0, A 0 1; 0, 0, A 1 0, A 1 1]

theorem block_mul {R : Type} [Semiring R] (A D : Matrix (Fin 2) (Fin 2) R) :
    block2 A * block2 D = block2 (A * D) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem block_add {R : Type} [AddMonoid R] (A D : Matrix (Fin 2) (Fin 2) R) :
    block2 (A + D) = block2 A + block2 D := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block2]

theorem block_zero {R : Type} [Zero R] : block2 (0 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block2]

theorem block_one {R : Type} [Zero R] [One R] : block2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block2]

theorem block_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (block2 A).map star = block2 (A.map star) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block2]

def Hgood : PureHodgeStructure RK 4 1 :=
  HP (fun p => block2 (PF1 p))
    (by
      intro p
      rw [block_mul]
      congr 1
      fin_cases p <;> simp [PF1, PL_idem, PR_idem])
    (by
      intro p q h
      rw [block_mul, ← block_zero]
      congr 1
      fin_cases p <;> fin_cases q <;> simp_all [PF1, PL_PR, PR_PL])
    (by
      rw [Fin.sum_univ_two, ← block_add]
      simp [PF1, block_one])
    (by
      intro p
      rw [block_star]
      congr 1
      fin_cases p
      · exact PL_conj 0
      · exact PR_conj 0)

theorem zm_Hgood (p : Fin 2) : zm (Hgood.P p) = block2 (PF1 p) := zm_Z _

def emb (r : Fin 2) : Matrix (Fin 4) (Fin 2) ℚ :=
  fun i j => if i.val = 2 * r.val + j.val then 1 else 0

theorem emb_self (r : Fin 2) : (emb r)ᵀ * emb r = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    norm_num [emb, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem emb_other (r s : Fin 2) (h : r ≠ s) : (emb r)ᵀ * emb s = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases r <;> fin_cases s <;> try contradiction
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [emb, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

theorem emb_sum : ∑ r : Fin 2, emb r * (emb r)ᵀ = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [emb, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem emb_comm (r : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    block2 A * zq (emb r) = zq (emb r) * A := by
  apply Matrix.ext
  intro i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [emb, block2, zq, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

def embQ (r : Fin 2) : MatQ 4 2 := emb r

def Lgood : LefschetzDecomposition Hgood 2 (fun _ => 2) (fun _ => Wgood) where
  E r := embQ r
  Pi r := matQTranspose (embQ r)
  pi_e_self r := by
    change Matrix.of (matQMul (matQTranspose (embQ r)) (embQ r)) = Matrix.of (matQId 2)
    rw [qmul, qid]
    exact emb_self r
  pi_e_other r s hn := by
    change Matrix.of (matQMul (matQTranspose (embQ r)) (embQ s)) = (0 : Matrix (Fin 2) (Fin 2) ℚ)
    rw [qmul]
    exact emb_other r s hn
  sum_e_pi := by
    change sumFin (0 : Matrix (Fin 4) (Fin 4) ℚ) (· + ·) 2 (fun r => Matrix.of (matQMul (embQ r) (matQTranspose (embQ r)))) = Matrix.of (matQId 4)
    rw [sum_eq, qid]
    simp only [qmul]
    exact emb_sum
  hodge_compat r p := by
    apply zm_inj
    rw [zm_mul, zm_mul, zm_rat, zm_Hgood, zm_Wgood]
    exact emb_comm r (PF1 p)

theorem Jgood : IsHodgeSubstructure Hgood Wgood (embQ 0) := by
  constructor
  · intro x hx
    have h : emb 0 *ᵥ x = 0 := by rw [qvec] at hx; exact hx
    calc
      x = (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ x := by simp
      _ = (emb 0)ᵀ *ᵥ (emb 0 *ᵥ x) := by rw [Matrix.mulVec_mulVec, emb_self]
      _ = vecQZero 2 := by rw [h, Matrix.mulVec_zero]; rfl
  · exact Lgood.hodge_compat 0

theorem example_good :
    ∃ (H : PureHodgeStructure RK 4 1) (Q : MatQ 4 4)
      (W : PureHodgeStructure RK 2 1) (J : MatQ 4 2),
      IsPolarization H Q ∧ IsHodgeSubstructure H W J ∧
        IsPolarization W (matQMul (matQTranspose J) (matQMul Q J)) := by
  let Q := lefschetzPolarization Lgood (fun _ => Qgood)
  have hp : Polar Hgood Q := lefschetz_polar Lgood _ (fun _ => (polar_iff _ _).mp Wgood_polar)
  refine ⟨Hgood, Q, Wgood, embQ 0, (polar_iff _ _).mpr hp, Jgood, ?_⟩
  apply (polar_iff _ _).mpr
  change Polar Wgood (Matrix.of (matQMul (matQTranspose (embQ 0)) (matQMul Q (embQ 0))))
  rw [qmul]
  change Polar Wgood ((emb 0)ᵀ * Matrix.of (matQMul Q (embQ 0)))
  rw [qmul]
  apply pull_polar hp (emb 0)
  · intro x hx
    exact Jgood.injective x (by rw [qvec]; exact hx)
  · intro p
    have hh := congrArg cm (Jgood.compat p)
    simp only [cm_mul, cm_rat] at hh
    exact hh


def badV (t : ℝ) : Fin 2 → ℂ := ![1, ⟨t, 1⟩]

theorem badV_fixed (t : ℝ) : PL t *ᵥ badV t = badV t := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [PL, badV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem example_bad : ¬ IsPolarizable (Hbad (Real.sqrt 2)) := by
  rintro ⟨Q, h⟩
  let t : ℝ := Real.sqrt 2
  let v : VecC RK 2 := fun i => ze.symm (badV t i)
  have hv : zv v = badV t := by
    funext i
    exact ze.apply_symm_apply _
  have hfix : matCVec RK ((Hbad t).P 0) v = v := by
    apply zv_inj
    rw [zv_mul, zm_Hbad, hv]
    exact badV_fixed t
  have hn : v ≠ vecCZero RK 2 := by
    intro e
    have he := congrArg (fun w => zv w 0) e
    rw [show zv v 0 = 1 by rw [hv]; rfl, zv_zero] at he
    exact one_ne_zero he
  have h0 := h.hr1 0 0 (by decide) v v hfix hfix
  have hB := congrArg ze h0
  rw [zbil, zm_rat, hv, ze_zero] at hB
  have hs : Q 1 0 = Q 0 1 := by simpa [signPowQ] using h.symm 0 1
  have him : (Q 0 1 : ℝ) + (Q 1 1 : ℝ) * t = 0 := by
    have e := congrArg Complex.im hB
    simp [B, zq, badV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at e
    change ((Q 0 0 : ℂ)).im + (((Q 0 1 : ℂ)).re + ((Q 0 1 : ℂ)).im * t) +
      (t * (((Q 1 0 : ℂ)).im + (((Q 1 1 : ℂ)).re + ((Q 1 1 : ℂ)).im * t)) +
        (((Q 1 0 : ℂ)).re + (((Q 1 1 : ℂ)).re * t - ((Q 1 1 : ℂ)).im))) = 0 at e
    simp [hs] at e
    linarith
  have h11 : Q 1 1 = 0 := by
    by_contra hne
    have hne' : (Q 1 1 : ℝ) ≠ 0 := by exact_mod_cast hne
    have hmem : t ∈ Set.range ((↑) : ℚ → ℝ) := by
      refine ⟨-Q 0 1 / Q 1 1, ?_⟩
      push_cast
      apply (div_eq_iff hne').mpr
      linarith
    exact irrational_sqrt_two hmem
  have h01 : Q 0 1 = 0 := by
    have e : (Q 0 1 : ℝ) = 0 := by simpa [h11] using him
    exact_mod_cast e
  have h10 : Q 1 0 = 0 := hs.trans h01
  have h00 : Q 0 0 = 0 := by
    have e := congrArg Complex.re hB
    simp [B, zq, badV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at e
    change ((Q 0 0 : ℂ)).re + (((Q 0 1 : ℂ)).re * t - ((Q 0 1 : ℂ)).im) +
      (t * (((Q 1 0 : ℂ)).re + (((Q 1 1 : ℂ)).re * t - ((Q 1 1 : ℂ)).im)) -
        (((Q 1 0 : ℂ)).im + (((Q 1 1 : ℂ)).re + ((Q 1 1 : ℂ)).im * t))) = 0 at e
    simpa [h11, h01, h10] using e
  have hQ : Matrix.of Q = (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hpos := h.hr2 0 v hfix hn
  change 0 < (ze (cMul RK (iPowZ RK (-2)) (bilinearC RK (matQToC RK Q) v (vecCConj RK v)))).re ∧ _ at hpos
  rw [ze_mul, zbil, zm_rat] at hpos
  have hZ : zq Q = 0 := by
    change zq (Matrix.of Q) = _
    rw [hQ]
    exact Matrix.map_zero _ (map_zero _)
  rw [hZ] at hpos
  simp [B] at hpos

end
end OMA.Aux_mo_134362

open OMA.S_mo_134362 OMA.Aux_mo_134362
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_134362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K d n m H dims pieces L Qs hp
    exact (polar_iff _ _).mpr (lefschetz_polar L Qs (fun r => (polar_iff _ _).mp (hp r)))
  · intro K d k n H Q h W J hj
    have hp := (polar_iff H Q).mp h
    have hin : ∀ x : VecQ k, Matrix.of J *ᵥ x = 0 → x = 0 := by
      intro x hx
      apply hj.injective x
      rw [qvec]
      exact hx
    have hc : ∀ p, pp H p * qc K J = qc K J * pp W p := by
      intro p
      simpa only [pp, cm_mul, cm_rat] using congrArg cm (hj.compat p)
    have hw := pull_polar hp (Matrix.of J) hin hc
    refine ⟨?_, ?_, ?_⟩
    · apply (polar_iff _ _).mpr
      change Polar W (Matrix.of (matQMul (matQTranspose J) (matQMul Q J)))
      rw [qmul]
      change Polar W ((Matrix.of J)ᵀ * Matrix.of (matQMul Q J))
      rw [qmul]
      exact hw
    · intro v hn
      have hn' : cv v ≠ 0 := by
        intro e
        exact hn (cv_inj (by rw [cv_zero]; exact e))
      have hh := weil_pos hp (cv v) hn'
      change pos (ce K (bilinearC K (matQToC K Q) (matCVec K (weilOp H) v) (vecCConj K v)))
      rw [cbil, cm_rat, cv_mul, cv_conj]
      exact hh
    · obtain ⟨P, hP, hpc, horth⟩ := projection hp (Matrix.of J) hc hw
      let Pi : MatQ k d := P
      refine ⟨Pi, ?_, ?_, ?_⟩
      · change Matrix.of (matQMul Pi J) = Matrix.of (matQId k)
        rw [qmul, qid]
        exact hP
      · intro p
        apply cm_inj
        rw [cm_mul, cm_mul, cm_rat]
        exact hpc p
      · intro w y hy
        rw [qbil, qvec]
        apply horth w y
        rw [qvec] at hy
        exact hy
  · obtain ⟨H, Q, W, J, hQ, hJ, hW⟩ := example_good
    exact ⟨RK, H, Q, W, J, hQ, hJ, hW⟩
  · exact ⟨RK, Hbad (Real.sqrt 2), example_bad⟩
