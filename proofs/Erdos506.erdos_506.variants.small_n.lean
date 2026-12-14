import FormalConjectures.ErdosProblems.«506»

/-!
# A finite algebraic formula for the minimum in Erdős 506

The operations required are arithmetic, determinants, univariate real root
isolation, equality tests on real algebraic numbers and finite sums/products.
The matrices are very large. This formula is intended for exactness, not speed.

For a nonnegative polynomial F we sample its zero locus using the stationary
equations of (1-t) F + t ∑ xᵢ^(d+1)/(d+1). Multiplying the equations by
monomials gives a square matrix for each coordinate. Its determinant is
nonzero by specialization at t=1. Taking the lowest nonvanishing coefficient
in t produces a univariate polynomial. Compactness shows that the product
of these finite root lists contains a zero whenever F has one.
-/

noncomputable section
namespace Grid506
open MvPolynomial Filter Topology
open scoped Polynomial

abbrev Bi := Polynomial (Polynomial ℝ)

def atPair (t z : ℝ) : Bi →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom z) t

@[simp] lemma atPair_C (t z : ℝ) (a : Polynomial ℝ) :
    atPair t z (Polynomial.C a) = a.eval z := by
  simp [atPair]

@[simp] lemma atPair_X (t z : ℝ) : atPair t z Polynomial.X = t := by
  simp [atPair]

lemma pass (p : Bi) {t z : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun n => atPair (t n) (z n) p) atTop (𝓝 (atPair 0 a p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial m c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, atPair_C, atPair_X]
    exact ((c.continuous.tendsto a).comp hz).mul (ht.pow m)

lemma limit_root (p : Bi) (hp : p ≠ 0) {t z : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 a))
    (hn : ∀ n, t n ≠ 0) (h : ∀ n, atPair (t n) (z n) p = 0) :
    a ∈ p.trailingCoeff.roots.toFinset := by
  obtain ⟨q,hq⟩ : Polynomial.X ^ p.natTrailingDegree ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have eq : p.trailingCoeff = q.coeff 0 := by
    change p.coeff p.natTrailingDegree = _
    exact (congrArg (fun r : Bi => r.coeff p.natTrailingDegree) hq).trans
      (by simpa only [zero_add] using Polynomial.coeff_X_pow_mul q p.natTrailingDegree 0)
  have hqz : ∀ n, atPair (t n) (z n) q = 0 := by
    intro n
    have he := h n
    rw [hq, map_mul, map_pow, atPair_X] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hn n))
  have hlim := pass q ht hz
  simp only [hqz] at hlim
  have e : atPair 0 a q = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
    (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp), Polynomial.IsRoot, eq]
  have E := congrArg (atPair 0 a) (Polynomial.X_mul_divX_add q)
  simpa only [map_add, map_mul, atPair_X, zero_mul, zero_add, atPair_C, e] using E

variable {σ : Type} [Fintype σ]

def bound (p : MvPolynomial σ ℝ) : ℕ :=
  2 * (Finset.univ.sup fun i => (pderiv i p).totalDegree) + 1

def cap (p : MvPolynomial σ ℝ) := Fintype.card σ * bound p + 1

def mons (p : MvPolynomial σ ℝ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) (cap p)).toFinset

abbrev Idx (p : MvPolynomial σ ℝ) := ↥(mons p)

lemma mem_mons {p : MvPolynomial σ ℝ} {m : σ →₀ ℕ} :
    m ∈ mons p ↔ m.degree ≤ cap p := Set.Finite.mem_toFinset _

def mono (m : σ →₀ ℕ) : MvPolynomial σ ℝ := monomial m 1

lemma expand (p q : MvPolynomial σ ℝ) (hq : q.totalDegree ≤ cap p) (x : σ → ℝ) :
    ∑ m : Idx p, q.coeff m.val * eval x (mono m.val) = eval x q := by
  classical
  rw [Finset.sum_coe_sort (mons p) (fun m => q.coeff m * eval x (mono m))]
  have hs : q.support ⊆ mons p := fun m hm => mem_mons.mpr ((le_totalDegree hm).trans hq)
  rw [← Finset.sum_subset hs (fun m _ hm => by
    rw [notMem_support_iff.mp hm, zero_mul])]
  conv_rhs => rw [q.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => by simp [mono, eval_monomial]

variable [LinearOrder σ]

def divisorsOf (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :=
  Finset.univ.filter (fun i => bound p ≤ m i)

def row (p : MvPolynomial σ ℝ) (j : σ) (m : Idx p) :
    Bi × MvPolynomial σ ℝ :=
  if h : (divisorsOf p m.val).Nonempty then
    let i := (divisorsOf p m.val).min' h
    (Polynomial.X, mono (m.val - Finsupp.single i (bound p)) * pderiv i p)
  else
    (Polynomial.C Polynomial.X, -(mono m.val * X j))

def mat (p : MvPolynomial σ ℝ) (j : σ) : Matrix (Idx p) (Idx p) Bi :=
  Matrix.of fun m l =>
    (if m = l then (row p j m).1 else 0) +
    (1 - Polynomial.X) * Polynomial.C (Polynomial.C ((row p j m).2.coeff l.val))

lemma regular (p : MvPolynomial σ ℝ) (j : σ) : (mat p j).det ≠ 0 := by
  have H : (atPair 1 1).mapMatrix (mat p j) = 1 := by
    ext m l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply,
      map_add, map_mul, map_sub, map_one, atPair_X, sub_self, zero_mul, add_zero,
      Matrix.one_apply]
    by_cases e : m = l
    · rw [if_pos e, if_pos e]
      unfold row
      split <;> simp
    · simp [e]
  intro h
  have h' := congrArg (atPair 1 1) h
  rw [RingHom.map_det, H, Matrix.det_one, map_zero] at h'
  exact one_ne_zero h'

def Crit (p : MvPolynomial σ ℝ) (t : ℝ) (x : σ → ℝ) : Prop :=
  ∀ i, (1 - t) * eval x (pderiv i p) + t * x i ^ bound p = 0

lemma row_ok (p : MvPolynomial σ ℝ) (j : σ) (m : Idx p)
    (t : ℝ) (x : σ → ℝ) (hx : Crit p t x) :
    (row p j m).2.totalDegree ≤ cap p ∧
    atPair t ((1-t)*x j) (row p j m).1 * eval x (mono m.val) +
      (1-t) * eval x (row p j m).2 = 0 := by
  unfold row
  split
  next h =>
    let i := (divisorsOf p m.val).min' h
    let r := m.val - Finsupp.single i (bound p)
    have hi : bound p ≤ m.val i :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    have e : r + Finsupp.single i (bound p) = m.val :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    change (mono r * pderiv i p).totalDegree ≤ _ ∧ _
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      have hr : (mono r).totalDegree = r.degree := totalDegree_monomial r one_ne_zero
      have hd : (pderiv i p).totalDegree ≤ bound p := by
        have hh := Finset.le_sup (f := fun k => (pderiv k p).totalDegree)
          (Finset.mem_univ i)
        unfold bound
        omega
      rw [hr]
      have hdeg := congrArg Finsupp.degree e
      rw [map_add, Finsupp.degree_single] at hdeg
      exact (Nat.add_le_add_left hd _).trans (hdeg.le.trans (mem_mons.mp m.property))
    · have hm : mono m.val = mono r * X i ^ bound p := by
        rw [← e, mono, mono, X_pow_eq_monomial, monomial_mul, one_mul]
      change atPair t _ Polynomial.X * eval x (mono m.val) +
        (1-t) * eval x (mono r * pderiv i p) = 0
      rw [hm, atPair_X, map_mul, map_pow, eval_X, map_mul]
      linear_combination eval x (mono r) * hx i
  next h =>
    have hd : m.val.degree ≤ Fintype.card σ * bound p := by
      rw [Finsupp.degree_eq_sum]
      calc
        _ ≤ ∑ _i : σ, bound p := Finset.sum_le_sum fun i _ => by
          by_contra! he
          exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.le⟩⟩
        _ = _ := by simp
    constructor
    · change (-(mono m.val * X j)).totalDegree ≤ _
      rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, show (mono m.val).totalDegree = m.val.degree from
        totalDegree_monomial m.val one_ne_zero]
      exact Nat.add_le_add_right hd _
    · simp only [atPair_C, Polynomial.eval_X, map_neg, map_mul, eval_X]
      ring

lemma singular (p : MvPolynomial σ ℝ) (j : σ) (t : ℝ) (x : σ → ℝ)
    (hx : Crit p t x) : atPair t ((1-t)*x j) (mat p j).det = 0 := by
  let v : Idx p → ℝ := fun m => eval x (mono m.val)
  have hv : v ≠ 0 := by
    intro h
    have e := congrFun h ⟨0, mem_mons.mpr (by simp)⟩
    simp [v, mono, eval_monomial] at e
  rw [RingHom.map_det]
  by_contra h
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  ext m
  obtain ⟨hd, he⟩ := row_ok p j m t x hx
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    mat, Matrix.of_apply, map_add, map_mul, map_sub, map_one, atPair_X, atPair_C,
    Polynomial.eval_C, apply_ite (atPair t ((1-t)*x j)), map_zero, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Pi.zero_apply, v, mul_assoc, ← Finset.mul_sum]
  rw [expand p _ hd]
  exact he


omit [Fintype σ] in
lemma slice (q : MvPolynomial σ ℝ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun u : ℝ => eval (Function.update x i u) q)
      (eval x (pderiv i q)) (x i) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (x i) a
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb
  | mul_X q j h =>
    have hj : HasDerivAt (fun u : ℝ => Function.update x i u j)
        (eval x (pderiv i (X j))) (x i) := by
      by_cases he : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simpa [he, Function.update_of_ne he, pderiv_X_of_ne he] using
          hasDerivAt_const (x i) (x j)
    simpa only [pderiv_mul, map_add, map_mul, eval_X, Function.update_eq_self,
      mul_comm, add_comm] using h.fun_mul hj

def penalty (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i : σ, X i ^ (bound p + 1)

def region (p : MvPolynomial σ ℝ) (b : σ → ℝ) :=
  {x : σ → ℝ | eval x (penalty p) ≤ eval b (penalty p)}

omit [LinearOrder σ] in
lemma compact_region (p : MvPolynomial σ ℝ) (b : σ → ℝ) :
    IsCompact (region p b) := by
  let R := max 1 (eval b (penalty p))
  refine (isCompact_Icc (a := fun _ : σ => -R) (b := fun _ : σ => R)).of_isClosed_subset
    (isClosed_le (continuous_eval (penalty p)) continuous_const) ?_
  intro x hx
  have he : Even (bound p + 1) := by
    unfold bound
    exact ⟨(Finset.univ.sup fun i => (pderiv i p).totalDegree) + 1, by ring⟩
  have ha (i : σ) : |x i| ≤ R := by
    rcases le_total |x i| 1 with h | h
    · exact h.trans (le_max_left _ _)
    refine (le_self_pow₀ h (Nat.succ_ne_zero (bound p))).trans ?_
    rw [he.pow_abs]
    refine le_trans ?_ ((show eval x (penalty p) ≤ _ from hx).trans (le_max_right _ _))
    simp only [penalty, map_sum, map_pow, eval_X]
    exact Finset.single_le_sum (f := fun j => x j ^ (bound p + 1))
      (fun _ _ => he.pow_nonneg _) (Finset.mem_univ i)
  exact ⟨fun i => (abs_le.mp (ha i)).1, fun i => (abs_le.mp (ha i)).2⟩

lemma min_crit (p : MvPolynomial σ ℝ) (b : σ → ℝ) (hb : eval b p = 0)
    (hp : ∀ x, 0 ≤ eval x p) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    ∃ x ∈ region p b, Crit p t x ∧
      (1-t) * ((bound p : ℝ)+1) * eval x p + t * eval x (penalty p) ≤
        t * eval b (penalty p) := by
  let q := C ((1-t) * ((bound p : ℝ)+1)) * p + C t * penalty p
  have H (y : σ → ℝ) : eval y q =
      (1-t) * ((bound p : ℝ)+1) * eval y p + t * eval y (penalty p) := by
    simp only [q, map_add, map_mul, eval_C]
  have HB : b ∈ region p b := by exact le_refl (eval b (penalty p))
  obtain ⟨x,hx,hm⟩ := (compact_region p b).exists_isMinOn ⟨b,HB⟩
    (continuous_eval q).continuousOn
  have hxb : eval x q ≤ t * eval b (penalty p) := by
    simpa only [H, hb, mul_zero, zero_add] using (show eval x q ≤ eval b q from hm HB)
  have glob (y : σ → ℝ) : eval x q ≤ eval y q := by
    by_cases hy : y ∈ region p b
    · exact hm hy
    have hle : eval b (penalty p) ≤ eval y (penalty p) := le_of_not_ge hy
    rw [H y]
    exact (hxb.trans (mul_le_mul_of_nonneg_left hle ht.1.le)).trans
      (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2)
        (by positivity)) (hp y)))
  refine ⟨x, hx, ?_, by rwa [← H]⟩
  intro i
  have loc : IsLocalMin (fun u : ℝ => eval (Function.update x i u) q) (x i) := by
    apply Filter.Eventually.of_forall
    intro u
    simpa only [Function.update_eq_self] using glob (Function.update x i u)
  have hz := loc.hasDerivAt_eq_zero (slice q x i)
  have hp' : eval x (pderiv i (penalty p)) = ((bound p : ℝ) + 1) * x i ^ bound p := by
    rw [penalty, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp only [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
    · simp
  unfold q at hz
  rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, map_mul, eval_C, map_mul, eval_C, hp'] at hz
  apply (mul_eq_zero.mp (show ((bound p : ℝ)+1) *
    ((1-t) * eval x (pderiv i p) + t * x i ^ bound p) = 0 by
      linear_combination hz)).resolve_left
  positivity

def grid (p : MvPolynomial σ ℝ) : Finset (σ → ℝ) :=
  Fintype.piFinset fun j => (mat p j).det.trailingCoeff.roots.toFinset

lemma sample (p : MvPolynomial σ ℝ) (hp : ∀ x, 0 ≤ eval x p)
    (b : σ → ℝ) (hb : eval b p = 0) :
    ∃ x ∈ grid p, eval x p = 0 := by
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi (n : ℕ) : t n ∈ Set.Ioc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  choose y hy hc he using fun n => min_crit p b hb hp (t n) (hi n)
  obtain ⟨x,_,f,hf,hx⟩ := (compact_region p b).tendsto_subseq hy
  have ht' := ht.comp hf.tendsto_atTop
  have h1 : Tendsto (fun n => 1 - t (f n)) atTop (𝓝 (1:ℝ)) := by
    simpa only [sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ht'
  refine ⟨x, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro j
    have hz : Tendsto (fun n => (1-t (f n)) * y (f n) j) atTop (𝓝 (x j)) := by
      simpa only [one_mul, Function.comp_def] using h1.mul (tendsto_pi_nhds.mp hx j)
    exact limit_root _ (regular p j) ht' hz (fun n => (hi (f n)).1.ne')
      (fun n => singular p j _ _ (hc (f n)))
  · have H := le_of_tendsto_of_tendsto'
      (((h1.mul_const ((bound p : ℝ)+1)).mul (((continuous_eval p).tendsto x).comp hx)).add
        (ht'.mul (((continuous_eval (penalty p)).tendsto x).comp hx)))
      (ht'.mul_const (eval b (penalty p))) (fun n => he (f n))
    simp only [one_mul, zero_mul, add_zero] at H
    exact le_antisymm (nonpos_of_mul_nonpos_right H (by positivity)) (hp x)

end Grid506
end

/-
The Cartesian circle equations, geometric bridge, and example with one
point off the circle below are excerpts from the local proof of the large-n
variant, proofs/Erdos506.erdos_506.variants.large_n.lean. Its namespace
E506P credits the formal authors at github.com/plby/lean-proofs,
ErdosProblems/Erdos506.lean. The namespace OMA506Bridge is from OMA.
-/
namespace E506P

abbrev Point := ℝ × ℝ

/-- Twice the signed area of the triangle `a b c`. -/
def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Three points are collinear precisely when their signed-area determinant
vanishes. -/
def Collinear (a b c : Point) : Prop := det a b c = 0

/-- Three points are non-collinear.  This condition already implies that the
three points are pairwise distinct. -/
def Noncollinear (a b c : Point) : Prop := det a b c ≠ 0

@[simp] lemma collinear_iff_det_eq_zero (a b c : Point) :
    Collinear a b c ↔ det a b c = 0 := Iff.rfl

@[simp] lemma noncollinear_iff_det_ne_zero (a b c : Point) :
    Noncollinear a b c ↔ det a b c ≠ 0 := Iff.rfl

lemma noncollinear_ne_left {a b c : Point} (h : Noncollinear a b c) : a ≠ b := by
  intro hab
  subst b
  exact h (by simp [det])

lemma noncollinear_ne_right {a b c : Point} (h : Noncollinear a b c) : a ≠ c := by
  intro hac
  subst c
  exact h (by simp [det])

lemma noncollinear_ne_last {a b c : Point} (h : Noncollinear a b c) : b ≠ c := by
  intro hbc
  subst c
  exact h (by simp [det]; ring)

/-- Coefficients of the monic circle equation
`x² + y² + u*x + v*y + w = 0`. -/
structure Circle where
  u : ℝ
  v : ℝ
  w : ℝ

lemma Circle.ext {C D : Circle}
    (hu : C.u = D.u) (hv : C.v = D.v) (hw : C.w = D.w) : C = D := by
  cases C
  cases D
  simp_all

/-- Squared Euclidean norm in coordinate form. -/
def normSq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Incidence of a point with a circle equation. -/
def OnCircle (C : Circle) (p : Point) : Prop :=
  normSq p + C.u * p.1 + C.v * p.2 + C.w = 0

/-- The total algebraic formula for the circle through `a`, `b`, and `c`.
Its geometric specification is used only under `Noncollinear a b c`. -/
noncomputable def circleThrough (a b c : Point) : Circle :=
  let d := det a b c
  let qab := normSq a - normSq b
  let qac := normSq a - normSq c
  let u := (qab * (c.2 - a.2) - (b.2 - a.2) * qac) / d
  let v := ((b.1 - a.1) * qac - qab * (c.1 - a.1)) / d
  { u := u
    v := v
    w := -normSq a - u * a.1 - v * a.2 }

lemma circleThrough_on_left (a b c : Point) : OnCircle (circleThrough a b c) a := by
  simp [circleThrough, OnCircle]

lemma circleThrough_on_middle {a b c : Point} (h : Noncollinear a b c) :
    OnCircle (circleThrough a b c) b := by
  have hd : det a b c ≠ 0 := h
  simp only [circleThrough, OnCircle]
  field_simp [hd]
  simp only [det, normSq] at *
  ring

lemma circleThrough_on_right {a b c : Point} (h : Noncollinear a b c) :
    OnCircle (circleThrough a b c) c := by
  have hd : det a b c ≠ 0 := h
  simp only [circleThrough, OnCircle]
  field_simp [hd]
  simp only [det, normSq] at *
  ring

/-- Subtracting two circle equations leaves an affine-linear equation. -/
lemma circle_difference {C D : Circle} {p : Point}
    (hC : OnCircle C p) (hD : OnCircle D p) :
    (C.u - D.u) * p.1 + (C.v - D.v) * p.2 + (C.w - D.w) = 0 := by
  simp only [OnCircle] at hC hD
  linarith

/-- A non-collinear triple determines at most one monic circle equation. -/
lemma circle_eq_of_three {C D : Circle} {a b c : Point}
    (hnc : Noncollinear a b c)
    (hCa : OnCircle C a) (hCb : OnCircle C b) (hCc : OnCircle C c)
    (hDa : OnCircle D a) (hDb : OnCircle D b) (hDc : OnCircle D c) : C = D := by
  have ha := circle_difference hCa hDa
  have hb := circle_difference hCb hDb
  have hc := circle_difference hCc hDc
  have hd : det a b c ≠ 0 := hnc
  let U := C.u - D.u
  let V := C.v - D.v
  let W := C.w - D.w
  have hba : U * (b.1 - a.1) + V * (b.2 - a.2) = 0 := by
    dsimp [U, V, W] at *
    linarith
  have hca : U * (c.1 - a.1) + V * (c.2 - a.2) = 0 := by
    dsimp [U, V, W] at *
    linarith
  have hUdet : U * det a b c = 0 := by
    calc
      U * det a b c =
          (U * (b.1 - a.1)) * (c.2 - a.2) -
            (U * (c.1 - a.1)) * (b.2 - a.2) := by
              simp only [det]
              ring
      _ = (-V * (b.2 - a.2)) * (c.2 - a.2) -
            (-V * (c.2 - a.2)) * (b.2 - a.2) := by
              rw [show U * (b.1 - a.1) = -V * (b.2 - a.2) by linarith,
                show U * (c.1 - a.1) = -V * (c.2 - a.2) by linarith]
      _ = 0 := by ring
  have hVdet : V * det a b c = 0 := by
    calc
      V * det a b c =
          (b.1 - a.1) * (V * (c.2 - a.2)) -
            (c.1 - a.1) * (V * (b.2 - a.2)) := by
              simp only [det]
              ring
      _ = (b.1 - a.1) * (-U * (c.1 - a.1)) -
            (c.1 - a.1) * (-U * (b.1 - a.1)) := by
              rw [show V * (c.2 - a.2) = -U * (c.1 - a.1) by linarith,
                show V * (b.2 - a.2) = -U * (b.1 - a.1) by linarith]
      _ = 0 := by ring
  have hU : U = 0 := (mul_eq_zero.mp hUdet).resolve_right hd
  have hV : V = 0 := (mul_eq_zero.mp hVdet).resolve_right hd
  have hu : C.u = D.u := sub_eq_zero.mp hU
  have hv : C.v = D.v := sub_eq_zero.mp hV
  apply Circle.ext hu hv
  have hw0 : C.w - D.w = 0 := by
    simpa [hu, hv] using ha
  exact sub_eq_zero.mp hw0

lemma circleThrough_eq_of_on {C : Circle} {a b c : Point}
    (hnc : Noncollinear a b c)
    (ha : OnCircle C a) (hb : OnCircle C b) (hc : OnCircle C c) :
    circleThrough a b c = C := by
  exact circle_eq_of_three hnc (circleThrough_on_left a b c)
    (circleThrough_on_middle hnc) (circleThrough_on_right hnc) ha hb hc

/-- Three distinct points on one proper circle equation cannot be collinear.
This is the algebraic form of the fact that a line meets a circle at most
twice. -/
lemma noncollinear_of_onCircle_of_pairwise {C : Circle} {a b c : Point}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnCircle C a) (hb : OnCircle C b) (hc : OnCircle C c) :
    Noncollinear a b c := by
  intro hdet
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  let ex := c.1 - a.1
  let ey := c.2 - a.2
  let d2 := dx ^ 2 + dy ^ 2
  let e2 := ex ^ 2 + ey ^ 2
  let de := dx * ex + dy * ey
  let lx := 2 * a.1 + C.u
  let ly := 2 * a.2 + C.v
  have hd2pos : 0 < d2 := by
    have hd2nonneg : 0 ≤ d2 := by
      dsimp [d2]
      positivity
    have hd2ne : d2 ≠ 0 := by
      intro hz
      have hdx : dx = 0 := by
        dsimp [d2] at hz
        nlinarith [sq_nonneg dx, sq_nonneg dy]
      have hdy : dy = 0 := by
        dsimp [d2] at hz
        nlinarith [sq_nonneg dx, sq_nonneg dy]
      apply hab
      apply Prod.ext
      · dsimp [dx] at hdx
        linarith
      · dsimp [dy] at hdy
        linarith
    exact lt_of_le_of_ne hd2nonneg (Ne.symm hd2ne)
  have he2pos : 0 < e2 := by
    have he2nonneg : 0 ≤ e2 := by
      dsimp [e2]
      positivity
    have he2ne : e2 ≠ 0 := by
      intro hz
      have hex : ex = 0 := by
        dsimp [e2] at hz
        nlinarith [sq_nonneg ex, sq_nonneg ey]
      have hey : ey = 0 := by
        dsimp [e2] at hz
        nlinarith [sq_nonneg ex, sq_nonneg ey]
      apply hac
      apply Prod.ext
      · dsimp [ex] at hex
        linarith
      · dsimp [ey] at hey
        linarith
    exact lt_of_le_of_ne he2nonneg (Ne.symm he2ne)
  have hbdiff : lx * dx + ly * dy + d2 = 0 := by
    simp only [OnCircle, normSq] at ha hb
    dsimp [lx, ly, dx, dy, d2]
    nlinarith
  have hcdiff : lx * ex + ly * ey + e2 = 0 := by
    simp only [OnCircle, normSq] at ha hc
    dsimp [lx, ly, ex, ey, e2]
    nlinarith
  have hparallel : dx * ey - dy * ex = 0 := by
    simpa only [det, dx, dy, ex, ey] using hdet
  have hlinearIdentity :
      d2 * (lx * ex + ly * ey) - de * (lx * dx + ly * dy) = 0 := by
    have hid :
        d2 * (lx * ex + ly * ey) - de * (lx * dx + ly * dy) =
          (dx * ey - dy * ex) * (-lx * dy + ly * dx) := by
      dsimp [d2, de]
      ring
    rw [hid, hparallel, zero_mul]
  have hde : de = e2 := by
    have hbd : lx * dx + ly * dy = -d2 := by
      linarith only [hbdiff]
    have hcd : lx * ex + ly * ey = -e2 := by
      linarith only [hcdiff]
    rw [hcd, hbd] at hlinearIdentity
    have hfactor : d2 * (de - e2) = 0 := by
      nlinarith only [hlinearIdentity]
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hfactor).resolve_left (ne_of_gt hd2pos))
  have hlagrange : d2 * e2 - de ^ 2 = 0 := by
    have hid : d2 * e2 - de ^ 2 = (dx * ey - dy * ex) ^ 2 := by
      dsimp [d2, e2, de]
      ring
    rw [hid, hparallel, zero_pow (by norm_num)]
  have hd2eq : d2 = e2 := by
    rw [hde] at hlagrange
    nlinarith only [hlagrange, he2pos]
  have hsame : (ex - dx) ^ 2 + (ey - dy) ^ 2 = 0 := by
    calc
      (ex - dx) ^ 2 + (ey - dy) ^ 2 = e2 + d2 - 2 * de := by
        dsimp [d2, e2, de]
        ring
      _ = 0 := by rw [hd2eq, hde]; ring
  have hex : ex = dx := by
    have hx2 : (ex - dx) ^ 2 = 0 := by
      nlinarith only [hsame, sq_nonneg (ex - dx), sq_nonneg (ey - dy)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx2)
  have hey : ey = dy := by
    have hy2 : (ey - dy) ^ 2 = 0 := by
      nlinarith only [hsame, sq_nonneg (ex - dx), sq_nonneg (ey - dy)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy2)
  apply hbc
  apply Prod.ext
  · dsimp [ex, dx] at hex
    linarith
  · dsimp [ey, dy] at hey
    linarith


/-- Ordered non-collinear triples from a finite point set. -/
noncomputable def noncollinearTriples (P : Finset Point) :
    Finset ((Point × Point) × Point) := by
  classical
  exact (((P ×ˢ P) ×ˢ P).filter fun t ↦ Noncollinear t.1.1 t.1.2 t.2)

/-- The finite set of distinct circles determined by `P`.  Taking an image
identifies all orderings and all triples lying on the same circle. -/
noncomputable def determinedCircles (P : Finset Point) : Finset Circle := by
  classical
  exact (noncollinearTriples P).image fun t ↦ circleThrough t.1.1 t.1.2 t.2

lemma mem_noncollinearTriples {P : Finset Point} {a b c : Point} :
    ((a, b), c) ∈ noncollinearTriples P ↔
      a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ Noncollinear a b c := by
  simp [noncollinearTriples, and_assoc]

lemma mem_determinedCircles {P : Finset Point} {C : Circle} :
    C ∈ determinedCircles P ↔
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        Noncollinear a b c ∧
        OnCircle C a ∧ OnCircle C b ∧ OnCircle C c := by
  classical
  constructor
  · intro hC
    rcases Finset.mem_image.mp hC with ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩
    rw [mem_noncollinearTriples] at habc
    exact ⟨a, habc.1, b, habc.2.1, c, habc.2.2.1, habc.2.2.2,
      circleThrough_on_left a b c, circleThrough_on_middle habc.2.2.2,
      circleThrough_on_right habc.2.2.2⟩
  · rintro ⟨a, ha, b, hb, c, hc, hnc, hCa, hCb, hCc⟩
    apply Finset.mem_image.mpr
    refine ⟨((a, b), c), ?_, ?_⟩
    · exact mem_noncollinearTriples.mpr ⟨ha, hb, hc, hnc⟩
    · exact circleThrough_eq_of_on hnc hCa hCb hCc

/-- A finite point set is contained in one affine line. -/
def ContainedInLine (P : Finset Point) : Prop :=
  ∃ a b : Point, a ≠ b ∧ ∀ p ∈ P, Collinear a b p

/-- A finite point set is contained in one circle equation.  For a
non-collinear set this equation necessarily represents a proper circle. -/
def ContainedInCircle (P : Finset Point) : Prop :=
  ∃ C : Circle, ∀ p ∈ P, OnCircle C p

/-- The exact non-degeneracy condition in the corrected resolution. -/
def Admissible (n : ℕ) (P : Finset Point) : Prop :=
  P.card = n ∧ ¬ ContainedInLine P ∧ ¬ ContainedInCircle P


lemma collinear_iff_slope {a b p : Point} (h : b.1 - a.1 ≠ 0) :
    Collinear a b p ↔
      p.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (p.1 - a.1) := by
  simp only [Collinear, det]
  constructor
  · intro hcol
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff h).2
    nlinarith
  · intro hslope
    rw [div_mul_eq_mul_div, eq_div_iff h] at hslope
    nlinarith

lemma collinear_iff_vertical {a b p : Point} (hfst : b.1 = a.1)
    (hne : a ≠ b) : Collinear a b p ↔ p.1 = a.1 := by
  have hsnd : b.2 - a.2 ≠ 0 := by
    intro hz
    apply hne
    apply Prod.ext hfst.symm
    linarith
  simp only [Collinear, det, hfst, sub_self, zero_mul, zero_sub]
  constructor
  · intro h
    have : p.1 - a.1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hsnd
    linarith
  · intro h
    rw [h, sub_self, mul_zero, neg_zero]

/-- Two distinct points on the line through another distinct pair determine
the same affine line. -/
lemma collinear_line_unique {a b c d p : Point} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : Collinear a b c) (hd : Collinear a b d) :
    Collinear a b p ↔ Collinear c d p := by
  by_cases hdx : b.1 - a.1 = 0
  · have hba : b.1 = a.1 := sub_eq_zero.mp hdx
    have hc1 : c.1 = a.1 := (collinear_iff_vertical hba hab).mp hc
    have hd1 : d.1 = a.1 := (collinear_iff_vertical hba hab).mp hd
    have hdc : d.1 = c.1 := by rw [hd1, hc1]
    rw [collinear_iff_vertical hba hab,
      collinear_iff_vertical hdc hcd]
    exact ⟨fun h ↦ h.trans hc1.symm, fun h ↦ h.trans hc1⟩
  · have hcp :
        c.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (c.1 - a.1) :=
      (collinear_iff_slope hdx).mp hc
    have hdp :
        d.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (d.1 - a.1) :=
      (collinear_iff_slope hdx).mp hd
    have hdcx : d.1 - c.1 ≠ 0 := by
      intro hz
      apply hcd
      apply Prod.ext
      · linarith
      · have hdc1 : d.1 = c.1 := by linarith
        rw [hdc1] at hdp
        linarith
    rw [collinear_iff_slope hdx, collinear_iff_slope hdcx]
    have hslope :
        (d.2 - c.2) / (d.1 - c.1) =
          (b.2 - a.2) / (b.1 - a.1) := by
      apply (div_eq_iff hdcx).2
      nlinarith
    rw [hslope]
    constructor <;> intro hp <;> linarith



def origin : Point := (0, 0)

def eastPoint : Point := (1, 0)

def unitCircle : Circle := ⟨0, 0, -1⟩

def negPoint (x : Point) : Point := (-x.1, -x.2)

noncomputable def unitParam (t : ℝ) : Point :=
  ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))

@[simp] lemma negPoint_fst (x : Point) : (negPoint x).1 = -x.1 := rfl
@[simp] lemma negPoint_snd (x : Point) : (negPoint x).2 = -x.2 := rfl

lemma negPoint_injective : Function.Injective negPoint := by
  intro x y h
  apply Prod.ext
  · have := congrArg Prod.fst h
    simp only [negPoint_fst] at this
    linarith
  · have := congrArg Prod.snd h
    simp only [negPoint_snd] at this
    linarith

lemma unitParam_on_unitCircle (t : ℝ) : OnCircle unitCircle (unitParam t) := by
  have hd : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  simp only [OnCircle, unitCircle, unitParam, normSq]
  field_simp [hd]
  ring

lemma unitParam_recover (t : ℝ) :
    (unitParam t).2 / (1 + (unitParam t).1) = t := by
  have hd : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  simp only [unitParam]
  field_simp [hd]
  ring

lemma unitParam_injective : Function.Injective unitParam := by
  intro s t h
  have h' := congrArg (fun x : Point ↦ x.2 / (1 + x.1)) h
  simpa only [unitParam_recover] using h'

lemma unitParam_snd_pos {t : ℝ} (ht : 0 < t) : 0 < (unitParam t).2 := by
  simp only [unitParam]
  positivity

lemma unitParam_ne_negPoint_unitParam {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    unitParam s ≠ negPoint (unitParam t) := by
  intro h
  have h' := congrArg Prod.snd h
  have hspos := unitParam_snd_pos hs
  have htpos := unitParam_snd_pos ht
  simp only [negPoint_snd] at h'
  linarith

lemma eastPoint_ne_unitParam {t : ℝ} (ht : 0 < t) : eastPoint ≠ unitParam t := by
  intro h
  have h' := congrArg Prod.snd h
  have htpos := unitParam_snd_pos ht
  simp only [eastPoint] at h'
  linarith

lemma eastPoint_ne_negPoint_unitParam {t : ℝ} (ht : 0 < t) :
    eastPoint ≠ negPoint (unitParam t) := by
  intro h
  have h' := congrArg Prod.snd h
  have htpos := unitParam_snd_pos ht
  simp only [eastPoint, negPoint_snd] at h'
  linarith

lemma negPoint_on_unitCircle {x : Point} (hx : OnCircle unitCircle x) :
    OnCircle unitCircle (negPoint x) := by
  simp only [OnCircle, unitCircle, normSq, negPoint]
  simp only [OnCircle, unitCircle, normSq] at hx
  nlinarith

lemma origin_not_on_unitCircle : ¬ OnCircle unitCircle origin := by
  norm_num [OnCircle, unitCircle, origin, normSq]

lemma eastPoint_on_unitCircle : OnCircle unitCircle eastPoint := by
  norm_num [OnCircle, unitCircle, eastPoint, normSq]

noncomputable def upperPoints (q : ℕ) : Finset Point := by
  classical
  exact (Finset.range q).image fun i ↦ unitParam ((i + 1 : ℕ) : ℝ)

noncomputable def lowerPoints (q : ℕ) : Finset Point := by
  classical
  exact (upperPoints q).image negPoint

noncomputable def pairedPoints (q : ℕ) : Finset Point := by
  classical
  exact upperPoints q ∪ lowerPoints q

lemma mem_upperPoints {q : ℕ} {x : Point} :
    x ∈ upperPoints q ↔ ∃ i < q, x = unitParam ((i + 1 : ℕ) : ℝ) := by
  classical
  simp [upperPoints, eq_comm]

lemma mem_lowerPoints {q : ℕ} {x : Point} :
    x ∈ lowerPoints q ↔ ∃ i < q, x = negPoint (unitParam ((i + 1 : ℕ) : ℝ)) := by
  classical
  simp only [lowerPoints, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_upperPoints] at hy
    rcases hy with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨unitParam ((i + 1 : ℕ) : ℝ), mem_upperPoints.mpr ⟨i, hi, rfl⟩, rfl⟩

lemma card_upperPoints (q : ℕ) : (upperPoints q).card = q := by
  classical
  have hinj : Set.InjOn (fun i : ℕ ↦ unitParam ((i + 1 : ℕ) : ℝ))
      (Finset.range q) := by
    intro i hi j hj hij
    have hc : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) :=
      unitParam_injective hij
    have hc' : i + 1 = j + 1 := Nat.cast_injective hc
    omega
  rw [upperPoints, Finset.card_image_iff.mpr hinj, Finset.card_range]

lemma card_lowerPoints (q : ℕ) : (lowerPoints q).card = q := by
  classical
  rw [lowerPoints, Finset.card_image_iff.mpr negPoint_injective.injOn,
    card_upperPoints]

lemma upperPoints_disjoint_lowerPoints (q : ℕ) :
    Disjoint (upperPoints q) (lowerPoints q) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxU hxL
  rw [mem_upperPoints] at hxU
  rw [mem_lowerPoints] at hxL
  rcases hxU with ⟨i, hi, rfl⟩
  rcases hxL with ⟨j, hj, hbad⟩
  have hiPos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have hjPos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  exact unitParam_ne_negPoint_unitParam hiPos hjPos hbad

lemma card_pairedPoints (q : ℕ) : (pairedPoints q).card = 2 * q := by
  classical
  rw [pairedPoints, Finset.card_union_of_disjoint (upperPoints_disjoint_lowerPoints q),
    card_upperPoints, card_lowerPoints]
  omega

lemma mem_pairedPoints {q : ℕ} {x : Point} :
    x ∈ pairedPoints q ↔ x ∈ upperPoints q ∨ x ∈ lowerPoints q := by
  classical
  simp [pairedPoints]

lemma pairedPoints_on_unitCircle {q : ℕ} {x : Point} (hx : x ∈ pairedPoints q) :
    OnCircle unitCircle x := by
  rw [mem_pairedPoints] at hx
  rcases hx with hx | hx
  · rw [mem_upperPoints] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact unitParam_on_unitCircle _
  · rw [mem_lowerPoints] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact negPoint_on_unitCircle (unitParam_on_unitCircle _)

lemma eastPoint_not_mem_pairedPoints (q : ℕ) : eastPoint ∉ pairedPoints q := by
  intro h
  rw [mem_pairedPoints] at h
  rcases h with h | h
  · rw [mem_upperPoints] at h
    rcases h with ⟨i, hi, h⟩
    exact eastPoint_ne_unitParam
      (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ)) h
  · rw [mem_lowerPoints] at h
    rcases h with ⟨i, hi, h⟩
    exact eastPoint_ne_negPoint_unitParam
      (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ)) h

/-- `m` explicit unit-circle points: antipodal pairs, plus one extra point
when `m` is odd. -/
noncomputable def sharpBase (m : ℕ) : Finset Point := by
  classical
  exact if m % 2 = 0 then pairedPoints (m / 2)
    else insert eastPoint (pairedPoints (m / 2))

lemma card_sharpBase (m : ℕ) : (sharpBase m).card = m := by
  classical
  rw [sharpBase]
  split_ifs with heven
  · rw [card_pairedPoints]
    omega
  · rw [Finset.card_insert_of_notMem (eastPoint_not_mem_pairedPoints _),
      card_pairedPoints]
    omega

lemma sharpBase_on_unitCircle {m : ℕ} {x : Point} (hx : x ∈ sharpBase m) :
    OnCircle unitCircle x := by
  classical
  rw [sharpBase] at hx
  split_ifs at hx with heven
  · exact pairedPoints_on_unitCircle hx
  · rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact eastPoint_on_unitCircle
    · exact pairedPoints_on_unitCircle hx

lemma admissible_insert_off_circle
    {A : Finset Point} {G : Circle} {p : Point}
    (hA : ∀ x ∈ A, OnCircle G x) (hp : ¬ OnCircle G p)
    (hcard : 3 ≤ A.card) :
    Admissible (A.card + 1) (insert p A) := by
  classical
  have hpA : p ∉ A := by
    intro hpA
    exact hp (hA p hpA)
  refine ⟨by rw [Finset.card_insert_of_notMem hpA], ?_, ?_⟩
  · rintro ⟨r, s, hrs, hline⟩
    have hthree : 2 < A.card := by omega
    rcases Finset.two_lt_card.mp hthree with
      ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
    have hnc : Noncollinear x y z := noncollinear_of_onCircle_of_pairwise
      hxy hxz hyz (hA x hx) (hA y hy) (hA z hz)
    have hrx := hline x (Finset.mem_insert_of_mem hx)
    have hry := hline y (Finset.mem_insert_of_mem hy)
    have hrz := hline z (Finset.mem_insert_of_mem hz)
    exact hnc ((collinear_line_unique hrs hxy hrx hry).mp hrz)
  · rintro ⟨D, hD⟩
    have hthree : 2 < A.card := by omega
    rcases Finset.two_lt_card.mp hthree with
      ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
    have hnc : Noncollinear x y z := noncollinear_of_onCircle_of_pairwise
      hxy hxz hyz (hA x hx) (hA y hy) (hA z hz)
    have hDG : D = G := circle_eq_of_three hnc
      (hD x (Finset.mem_insert_of_mem hx))
      (hD y (Finset.mem_insert_of_mem hy))
      (hD z (Finset.mem_insert_of_mem hz))
      (hA x hx) (hA y hy) (hA z hz)
    exact hp (hDG ▸ hD p (Finset.mem_insert_self p A))

noncomputable def sharpConfiguration (n : ℕ) : Finset Point :=
  insert origin (sharpBase (n - 1))

lemma sharpConfiguration_admissible {n : ℕ} (hn : 4 ≤ n) :
    Admissible n (sharpConfiguration n) := by
  have h := admissible_insert_off_circle
    (A := sharpBase (n - 1))
    (fun x hx ↦ sharpBase_on_unitCircle hx) origin_not_on_unitCircle
    (by rw [card_sharpBase]; omega)
  rw [card_sharpBase] at h
  have hnsub : n - 1 + 1 = n := by omega
  rw [hnsub] at h
  simpa [sharpConfiguration] using h


end E506P

namespace OMA506Bridge

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def toP (x : E2) : E506P.Point := (x 0, x 1)

noncomputable def ofP (p : E506P.Point) : E2 := !₂[p.1, p.2]

lemma toP_ofP (p : E506P.Point) : toP (ofP p) = p := by
  simp [toP, ofP]

lemma toP_inj : Function.Injective toP := by
  intro x y h
  simp only [toP, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

def toPE : E2 ↪ E506P.Point := ⟨toP, toP_inj⟩

lemma dist_sq (x y : E2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma mem_map_toPE {P : Finset E2} {x : E2} (hx : x ∈ P) : toP x ∈ P.map toPE :=
  Finset.mem_map_of_mem toPE hx

lemma collinear_of_line {P : Finset E2} (h : E506P.ContainedInLine (P.map toPE)) :
    Collinear ℝ (P : Set E2) := by
  obtain ⟨a, b, hab, hall⟩ := h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨ofP a, ofP b - ofP a, ?_⟩
  intro p hp
  have hd : E506P.det a b (toP p) = 0 := hall (toP p) (mem_map_toPE hp)
  simp only [E506P.det, toP] at hd
  by_cases h1 : b.1 = a.1
  · have h2 : b.2 - a.2 ≠ 0 := by
      intro h2
      apply hab
      exact Prod.ext h1.symm (by linarith)
    have hp1 : p 0 = a.1 := by
      have : (b.2 - a.2) * (p 0 - a.1) = 0 := by rw [h1] at hd; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · linarith
    refine ⟨(p 1 - a.2) / (b.2 - a.2), ?_⟩
    ext i
    fin_cases i
    · simp [ofP, h1, hp1]
    · simp [ofP]
      field_simp
      ring
  · have h2 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h1
    refine ⟨(p 0 - a.1) / (b.1 - a.1), ?_⟩
    ext i
    fin_cases i
    · simp [ofP]
      field_simp
      ring
    · simp [ofP]
      field_simp
      linarith

lemma line_of_collinear {P : Finset E2} (h : Collinear ℝ (P : Set E2)) :
    E506P.ContainedInLine (P.map toPE) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  by_cases hv0 : v = 0
  · refine ⟨toP p₀, toP p₀ + (1, 0), ?_, ?_⟩
    · intro h0
      have := congrArg Prod.fst h0
      simp at this
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨r, hr⟩ := hv p hp
      rw [hv0, smul_zero, zero_vadd] at hr
      subst hr
      show E506P.det (toP p) (toP p + (1, 0)) (toP p) = 0
      simp [E506P.det]
  · refine ⟨toP p₀, toP (v + p₀), ?_, ?_⟩
    · intro h0
      apply hv0
      have h0' := toP_inj h0
      have : v + p₀ - p₀ = p₀ - p₀ := by rw [← h0']
      simpa using this
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨r, hr⟩ := hv p hp
      subst hr
      show E506P.det (toP p₀) (toP (v + p₀)) (toP (r • v +ᵥ p₀)) = 0
      simp only [E506P.det, toP, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

lemma circle_of_cospherical {P : Finset E2} (h : EuclideanGeometry.Cospherical (P : Set E2)) :
    E506P.ContainedInCircle (P.map toPE) := by
  obtain ⟨c, r, hr⟩ := h
  refine ⟨⟨-2 * c 0, -2 * c 1, c 0 ^ 2 + c 1 ^ 2 - r ^ 2⟩, ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
  have hd := hr p hp
  have h2 := dist_sq p c
  rw [hd] at h2
  simp only [E506P.OnCircle, E506P.normSq]
  change (p 0) ^ 2 + (p 1) ^ 2 + -2 * c 0 * p 0 + -2 * c 1 * p 1 + (c 0 ^ 2 + c 1 ^ 2 - r ^ 2) = 0
  nlinarith

lemma cospherical_of_circle {P : Finset E2} (h : E506P.ContainedInCircle (P.map toPE)) :
    EuclideanGeometry.Cospherical (P : Set E2) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨ofP (-C.u / 2, -C.v / 2), Real.sqrt (C.u ^ 2 / 4 + C.v ^ 2 / 4 - C.w), ?_⟩
  intro p hp
  have hon := hC (toP p) (mem_map_toPE hp)
  simp only [E506P.OnCircle, E506P.normSq, toP] at hon
  have h2 := dist_sq p (ofP (-C.u / 2, -C.v / 2))
  have h3 : dist p (ofP (-C.u / 2, -C.v / 2)) ^ 2 = C.u ^ 2 / 4 + C.v ^ 2 / 4 - C.w := by
    rw [h2]
    simp [ofP]
    linarith
  rw [← h3, Real.sqrt_sq dist_nonneg]

def φ (s : EuclideanGeometry.Sphere E2) : E506P.Circle :=
  ⟨-2 * s.center 0, -2 * s.center 1, s.center 0 ^ 2 + s.center 1 ^ 2 - s.radius ^ 2⟩

lemma on_φ {s : EuclideanGeometry.Sphere E2} {x : E2} (hx : x ∈ s) :
    E506P.OnCircle (φ s) (toP x) := by
  have hd : dist x s.center = s.radius := EuclideanGeometry.mem_sphere.mp hx
  have h2 := dist_sq x s.center
  rw [hd] at h2
  simp only [E506P.OnCircle, E506P.normSq, φ, toP]
  nlinarith

lemma φ_injOn : Set.InjOn φ {s | ∃ x, x ∈ s} := by
  rintro s ⟨x, hx⟩ t ⟨y, hy⟩ hst
  have hs0 : 0 ≤ s.radius := by
    rw [← EuclideanGeometry.mem_sphere.mp hx]; exact dist_nonneg
  have ht0 : 0 ≤ t.radius := by
    rw [← EuclideanGeometry.mem_sphere.mp hy]; exact dist_nonneg
  simp only [φ, E506P.Circle.mk.injEq] at hst
  obtain ⟨h1, h2, h3⟩ := hst
  have hc0 : s.center 0 = t.center 0 := by linarith
  have hc1 : s.center 1 = t.center 1 := by linarith
  have hc : s.center = t.center := by
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
  have hr2 : s.radius ^ 2 = t.radius ^ 2 := by rw [hc0, hc1] at h3; linarith
  have hr : s.radius = t.radius := by
    have := (sq_eq_sq₀ hs0 ht0).mp hr2
    exact this
  exact EuclideanGeometry.Sphere.ext hc hr

lemma numCircles_eq (P : Finset E2) :
    Erdos506.numCircles (P : Set E2) = (E506P.determinedCircles (P.map toPE)).card := by
  classical
  unfold Erdos506.numCircles
  set S := {s : EuclideanGeometry.Sphere E2 | 3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard} with hS
  have hfin : ∀ s : EuclideanGeometry.Sphere E2, {p ∈ (P : Set E2) | p ∈ s}.Finite :=
    fun s => P.finite_toSet.subset (Set.sep_subset _ _)
  have hsub : S ⊆ {s | ∃ x, x ∈ s} := by
    intro s hs
    have h2 : 2 < {p ∈ (P : Set E2) | p ∈ s}.ncard := hs
    obtain ⟨a, b, c, ha, -, -, -, -, -⟩ := (Set.two_lt_ncard_iff (hfin s)).mp h2
    exact ⟨a, ha.2⟩
  rw [← (φ_injOn.mono hsub).ncard_image, ← Set.ncard_coe_finset]
  congr 1
  ext C
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h2 : 2 < {p ∈ (P : Set E2) | p ∈ s}.ncard := hs
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff (hfin s)).mp h2
    have hab' : toP a ≠ toP b := fun h => hab (toP_inj h)
    have hac' : toP a ≠ toP c := fun h => hac (toP_inj h)
    have hbc' : toP b ≠ toP c := fun h => hbc (toP_inj h)
    have hoa := on_φ ha.2
    have hob := on_φ hb.2
    have hoc := on_φ hc.2
    exact E506P.mem_determinedCircles.mpr
      ⟨toP a, mem_map_toPE ha.1, toP b, mem_map_toPE hb.1, toP c, mem_map_toPE hc.1,
        E506P.noncollinear_of_onCircle_of_pairwise hab' hac' hbc' hoa hob hoc, hoa, hob, hoc⟩
  · intro hC
    obtain ⟨a, ha, b, hb, c, hc, hnc, hCa, hCb, hCc⟩ := E506P.mem_determinedCircles.mp hC
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
    set val := C.u ^ 2 / 4 + C.v ^ 2 / 4 - C.w with hval
    let s : EuclideanGeometry.Sphere E2 := ⟨ofP (-C.u / 2, -C.v / 2), Real.sqrt val⟩
    have hmem : ∀ x : E2, E506P.OnCircle C (toP x) → x ∈ s := by
      intro x hx
      simp only [E506P.OnCircle, E506P.normSq, toP] at hx
      apply EuclideanGeometry.mem_sphere.mpr
      have h2 := dist_sq x (ofP (-C.u / 2, -C.v / 2))
      have h3 : dist x (ofP (-C.u / 2, -C.v / 2)) ^ 2 = val := by
        rw [h2, hval]
        simp [ofP]
        linarith
      show dist x (ofP (-C.u / 2, -C.v / 2)) = Real.sqrt val
      rw [← h3, Real.sqrt_sq dist_nonneg]
    have hval0 : 0 ≤ val := by
      have hCa' : E506P.OnCircle C (toP a') := hCa
      simp only [E506P.OnCircle, E506P.normSq, toP] at hCa'
      rw [hval]
      nlinarith [sq_nonneg (a' 0 + C.u / 2), sq_nonneg (a' 1 + C.v / 2)]
    refine ⟨s, ?_, ?_⟩
    · have hab : a' ≠ b' := fun h => E506P.noncollinear_ne_left hnc (by rw [h])
      have hac : a' ≠ c' := fun h => E506P.noncollinear_ne_right hnc (by rw [h])
      have hbc : b' ≠ c' := fun h => E506P.noncollinear_ne_last hnc (by rw [h])
      have h3 : ({a', b', c'} : Set E2).ncard = 3 := Set.ncard_eq_three.mpr ⟨a', b', c', hab, hac, hbc, rfl⟩
      show 3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard
      rw [← h3]
      apply Set.ncard_le_ncard _ (hfin s)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha', hmem _ hCa⟩
      · exact ⟨hb', hmem _ hCb⟩
      · exact ⟨hc', hmem _ hCc⟩
    · apply E506P.Circle.ext
      · simp [φ, s, ofP]
        ring
      · simp [φ, s, ofP]
        ring
      · simp only [φ, s]
        rw [Real.sq_sqrt hval0, hval]
        simp [ofP]
        ring

end OMA506Bridge



noncomputable section
namespace Cover506

open MvPolynomial E506P

/- A slot for the reciprocal, two per point, three per monic equation. -/
abbrev Slots (n k : ℕ) :=
  Option ((Fin n ⊕ Fin n) ⊕ (Fin k ⊕ Fin k ⊕ Fin k))

abbrev Poly (n k : ℕ) := MvPolynomial (Slots n k) ℝ
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

variable {n k : ℕ}

def pt (x : Slots n k → ℝ) (i : Fin n) : Point :=
  (x (some (.inl (.inl i))), x (some (.inl (.inr i))))

def circ (x : Slots n k → ℝ) (j : Fin k) : E506P.Circle :=
  ⟨x (some (.inr (.inl j))), x (some (.inr (.inr (.inl j)))),
    x (some (.inr (.inr (.inr j))))⟩

def pack (p : Fin n → Point) (c : Fin k → E506P.Circle) (u : ℝ) : Slots n k → ℝ
  | none => u
  | some (.inl (.inl i)) => (p i).1
  | some (.inl (.inr i)) => (p i).2
  | some (.inr (.inl j)) => (c j).u
  | some (.inr (.inr (.inl j))) => (c j).v
  | some (.inr (.inr (.inr j))) => (c j).w

def a (i : Fin n) : Poly n k := X (some (.inl (.inl i)))
def b (i : Fin n) : Poly n k := X (some (.inl (.inr i)))

def area (t : Triple n) : Poly n k :=
  (a t.2.1 - a t.1) * (b t.2.2 - b t.1) -
  (b t.2.1 - b t.1) * (a t.2.2 - a t.1)

def power (i : Fin n) (j : Fin k) : Poly n k :=
  a i ^ 2 + b i ^ 2 + X (some (.inr (.inl j))) * a i +
  X (some (.inr (.inr (.inl j)))) * b i + X (some (.inr (.inr (.inr j))))

def separation (i l : Fin n) : Poly n k :=
  if i = l then 1 else (a i - a l)^2 + (b i - b l)^2

def ss {ι : Type} [Fintype ι] (f : ι → Poly n k) : Poly n k :=
  ∑ i, (f i)^2

def guardPoly (n k : ℕ) : Poly n k :=
  (∏ i : Fin n, ∏ l : Fin n, separation i l) *
    ss (fun t : Triple n => area t) *
    ∏ j : Fin k, ss (fun i : Fin n => power i j)

def block (t : Triple n) (j : Fin k) : Poly n k :=
  (power t.1 j)^2 + (power t.2.1 j)^2 + (power t.2.2 j)^2

def residual (n k : ℕ) : Poly n k :=
  ss (fun t : Triple n => area t * ∏ j : Fin k, block t j)

/-- A system of equations reduced to one nonnegative integer-coefficient
polynomial. The reciprocal enforces the three non-degeneracy conditions. -/
def cost (n k : ℕ) : Poly n k :=
  (X none * guardPoly n k - 1)^2 + residual n k

lemma squares {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r + s = 0 ↔ r = 0 ∧ s = 0 := by
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    simp

lemma ss_zero {ι : Type} [Fintype ι] (x : Slots n k → ℝ) (f : ι → Poly n k) :
    eval x (ss f) = 0 ↔ ∀ i, eval x (f i) = 0 := by
  simp only [ss, map_sum, map_pow, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

lemma area_zero (x : Slots n k → ℝ) (t : Triple n) :
    eval x (area t) = 0 ↔ E506P.Collinear (pt x t.1) (pt x t.2.1) (pt x t.2.2) := by
  simp only [area, a, b, map_sub, map_mul, eval_X, E506P.Collinear, det, pt]

lemma power_zero (x : Slots n k → ℝ) (i : Fin n) (j : Fin k) :
    eval x (power i j) = 0 ↔ OnCircle (circ x j) (pt x i) := by
  simp only [power, a, b, map_add, map_mul, map_pow, eval_X, OnCircle, normSq, pt, circ]

lemma sep_zero (x : Slots n k → ℝ) (i l : Fin n) :
    eval x (separation i l) = 0 ↔ i ≠ l ∧ pt x i = pt x l := by
  by_cases h : i = l
  · simp [separation, h]
  · simp only [separation, if_false, map_add, map_pow, map_sub, a, b, eval_X,
      squares (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sub_eq_zero,
      h, ne_eq, not_false_eq_true, true_and, pt, Prod.mk.injEq]

lemma block_zero (x : Slots n k → ℝ) (t : Triple n) (j : Fin k) :
    eval x (block t j) = 0 ↔ OnCircle (circ x j) (pt x t.1) ∧
      OnCircle (circ x j) (pt x t.2.1) ∧ OnCircle (circ x j) (pt x t.2.2) := by
  simp only [block, map_add, map_pow,
    squares (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    squares (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, power_zero, and_assoc]

def Good (p : Fin n → Point) (c : Fin k → E506P.Circle) : Prop :=
  (Function.Injective p ∧ ∃ i l m, Noncollinear (p i) (p l) (p m)) ∧
    ∀ j, ¬ ∀ i, OnCircle (c j) (p i)

lemma guard_iff (x : Slots n k → ℝ) :
    eval x (guardPoly n k) ≠ 0 ↔ Good (pt x) (circ x) := by
  simp only [guardPoly, map_mul, map_prod, ne_eq, mul_eq_zero, not_or,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists, sep_zero,
    ss_zero, area_zero, power_zero, Good]
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · exact ⟨fun h i l hil => Classical.byContradiction fun e => h i l ⟨e, hil⟩,
      fun h i l he => he.1 (h he.2)⟩
  · simp only [not_forall, Prod.exists, E506P.Collinear, Noncollinear, ne_eq]

def Covers (p : Fin n → Point) (c : Fin k → E506P.Circle) : Prop :=
  ∀ i l m, Noncollinear (p i) (p l) (p m) →
    ∃ j, OnCircle (c j) (p i) ∧ OnCircle (c j) (p l) ∧ OnCircle (c j) (p m)

lemma res_iff (x : Slots n k → ℝ) :
    eval x (residual n k) = 0 ↔ Covers (pt x) (circ x) := by
  simp only [residual, ss_zero, map_mul, map_prod, mul_eq_zero, area_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, block_zero, Prod.forall,
    Covers, E506P.Collinear, Noncollinear, ne_eq]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => or_iff_not_imp_left

lemma res_pos (x : Slots n k → ℝ) : 0 ≤ eval x (residual n k) := by
  simp only [residual, ss, map_sum, map_pow]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cost_iff (x : Slots n k → ℝ) :
    eval x (cost n k) = 0 ↔
    x none * eval x (guardPoly n k) = 1 ∧ Covers (pt x) (circ x) := by
  rw [cost, map_add, map_pow, squares (sq_nonneg _) (res_pos x), sq_eq_zero_iff,
    map_sub, map_mul, eval_X, map_one, sub_eq_zero, res_iff]

lemma pack_guard (p : Fin n → Point) (c : Fin k → E506P.Circle) (u : ℝ) :
    eval (pack p c u) (guardPoly n k) = eval (pack p c 0) (guardPoly n k) := by
  simp only [guardPoly, map_prod, ss, map_sum, area, separation,
    power, a, b, map_add, map_mul, map_sub, map_pow, eval_X, apply_ite (eval (pack p c u)), apply_ite (eval (pack p c 0)), map_one, pack]

lemma system_iff (n k : ℕ) :
    (∃ x, eval x (cost n k) = 0) ↔
    ∃ (p : Fin n → Point) (c : Fin k → E506P.Circle), Good p c ∧ Covers p c := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨hu,hr⟩ := (cost_iff x).mp h
    exact ⟨pt x, circ x, (guard_iff x).mp (right_ne_zero_of_mul_eq_one hu), hr⟩
  · rintro ⟨p,c,hg,hc⟩
    have hn := (guard_iff (pack p c 0)).mpr hg
    refine ⟨pack p c (eval (pack p c 0) (guardPoly n k))⁻¹, (cost_iff _).mpr ⟨?_,hc⟩⟩
    rw [pack_guard p c (eval (pack p c 0) (guardPoly n k))⁻¹]
    exact inv_mul_cancel₀ hn


lemma plane_iff (hn : 4 ≤ n) (k : ℕ) :
    (∃ x, eval x (cost n k) = 0) ↔
    ∃ P, Admissible n P ∧ (determinedCircles P).card ≤ k := by
  classical
  rw [system_iff]
  constructor
  · rintro ⟨p,c,⟨⟨hp,⟨i,l,m,ht⟩⟩,hoff⟩,hc⟩
    let P := Finset.univ.image p
    have mem (j) : p j ∈ P := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    refine ⟨P, ⟨?_,?_,?_⟩, ?_⟩
    · unfold P
      rw [Finset.card_image_of_injective _ hp, Finset.card_univ,
        Fintype.card_fin]
    · rintro ⟨u,v,huv,h⟩
      exact ht ((collinear_line_unique huv (noncollinear_ne_left ht)
        (h _ (mem i)) (h _ (mem l))).mp (h _ (mem m)))
    · rintro ⟨D,hD⟩
      obtain ⟨j,ha,hb,hc'⟩ := hc i l m ht
      have e : c j = D := circle_eq_of_three ht ha hb hc'
        (hD _ (mem i)) (hD _ (mem l)) (hD _ (mem m))
      apply hoff j
      rw [e]
      exact fun r => hD _ (mem r)
    · have hsub : determinedCircles P ⊆ Finset.univ.image c := by
        intro D hD
        obtain ⟨u,hu,v,hv,w,hw,ht',ha,hb,hd⟩ := mem_determinedCircles.mp hD
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨j,hr,hs,hz⟩ := hc r s z ht'
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
          circle_eq_of_three ht' hr hs hz ha hb hd⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
  · rintro ⟨P,⟨hP,hL,hC⟩,hK⟩
    let e := (P.equivFinOfCardEq hP).symm
    let p : Fin n → Point := fun i => (e i).val
    have mem (i) : p i ∈ P := (e i).property
    have onto (u) (hu : u ∈ P) : ∃ i, p i = u := by
      obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(determinedCircles P) ≤ Fintype.card (Fin k) by simpa using hK)
    let c : Fin k → E506P.Circle := Function.extend g (fun D => D.val) (fun _ => unitCircle)
    refine ⟨p,c,⟨⟨fun _ _ h => e.injective (Subtype.ext h), ?_⟩,?_⟩,?_⟩
    · obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
      obtain ⟨i,rfl⟩ := onto u hu
      obtain ⟨l,rfl⟩ := onto v hv
      by_contra h
      push Not at h
      apply hL
      refine ⟨p i,p l,huv,?_⟩
      intro w hw
      obtain ⟨m,rfl⟩ := onto w hw
      exact Classical.byContradiction (h i l m)
    · intro j hj
      apply hC
      refine ⟨c j,?_⟩
      intro w hw
      obtain ⟨m,rfl⟩ := onto w hw
      exact hj m
    · intro i l m ht
      let D := circleThrough (p i) (p l) (p m)
      have ha : OnCircle D (p i) := circleThrough_on_left _ _ _
      have hb : OnCircle D (p l) := circleThrough_on_middle ht
      have hd : OnCircle D (p m) := circleThrough_on_right ht
      have hm : D ∈ determinedCircles P := mem_determinedCircles.mpr
        ⟨_,mem i,_,mem l,_,mem m,ht,ha,hb,hd⟩
      refine ⟨g ⟨D,hm⟩, ?_⟩
      rw [show c (g ⟨D,hm⟩) = D from g.injective.extend_apply
        (fun A => A.val) (fun _ => unitCircle) ⟨D,hm⟩]
      exact ⟨ha,hb,hd⟩

/-- Number of vanishing grid entries. Any ordering of the finitely many
slots can be used in the rows of the determinant. -/
def hits (n k : ℕ) : ℕ :=
  letI := LinearOrder.lift' _ (Fintype.equivFin (Slots n k)).injective
  ((Grid506.grid (cost n k)).filter fun x => eval x (cost n k) = 0).card

lemma hits_pos (hn : 4 ≤ n) (k : ℕ) :
    0 < hits n k ↔ ∃ P, Admissible n P ∧ (determinedCircles P).card ≤ k := by
  rw [← plane_iff hn]
  let _ := LinearOrder.lift' _ (Fintype.equivFin (Slots n k)).injective
  unfold hits
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x,hx⟩
    have hp (y) : 0 ≤ eval y (cost n k) := by
      rw [cost, map_add, map_pow]
      exact add_nonneg (sq_nonneg _) (res_pos _)
    obtain ⟨y,hy,hz⟩ := Grid506.sample _ hp x hx
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,hz⟩⟩

end Cover506

/-- Count the thresholds below the first nonzero algebraic test. -/
noncomputable def OMA.answer (n : ℕ) : ℕ :=
  ((Finset.range (n ^ 3)).filter fun k => Cover506.hits n k = 0).card

open E506P in
lemma Cover506.optimal {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {m : ℕ | ∃ P, Admissible n P ∧ (determinedCircles P).card = m}
      (OMA.answer n) := by
  classical
  let S := {m : ℕ | ∃ P, Admissible n P ∧ (determinedCircles P).card = m}
  have hS : S.Nonempty := ⟨_, _, sharpConfiguration_admissible hn, rfl⟩
  have H : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem hS, fun _ h => Nat.sInf_le h⟩
  obtain ⟨Q, hQ, he⟩ := H.1
  have hbound : sInf S ≤ n ^ 3 := by
    rw [← he, determinedCircles]
    refine Finset.card_image_le.trans ?_
    unfold noncollinearTriples
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_product, hQ.1]
    exact le_of_eq (by ring)
  have heq : OMA.answer n = sInf S := by
    have hset : ((Finset.range (n ^ 3)).filter fun k => Cover506.hits n k = 0) =
        Finset.range (sInf S) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨_,hk⟩
        by_contra! ha
        have hpos := (Cover506.hits_pos hn k).mpr ⟨Q,hQ,he.le.trans ha⟩
        omega
      · intro hk
        refine ⟨hk.trans_le hbound, ?_⟩
        by_contra h
        obtain ⟨P,hP,hle⟩ := (Cover506.hits_pos hn k).mp (Nat.pos_of_ne_zero h)
        exact (not_le_of_gt hk) ((H.2 (show (determinedCircles P).card ∈ S from
          ⟨P,hP,rfl⟩)).trans hle)
    rw [OMA.answer, hset, Finset.card_range]
  rw [heq]
  exact H

theorem OMA.solution : Erdos506.erdos_506.variants.small_n.answer = OMA.answer → type_of% @Erdos506.erdos_506.variants.small_n := by
  intro ans n hn _
  rw [ans]
  classical
  have H := Cover506.optimal hn
  constructor
  · obtain ⟨Q, ⟨hcard, hl, hc⟩, hQ⟩ := H.1
    have hPQ : (Q.image OMA506Bridge.ofP).map OMA506Bridge.toPE = Q := by
      ext x
      simp only [Finset.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        show OMA506Bridge.toP (OMA506Bridge.ofP z) ∈ Q
        rw [OMA506Bridge.toP_ofP]; exact hz
      · intro hx
        exact ⟨OMA506Bridge.ofP x, ⟨x, hx, rfl⟩, OMA506Bridge.toP_ofP x⟩
    refine ⟨Q.image OMA506Bridge.ofP, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.card_map OMA506Bridge.toPE, hPQ, hcard]
    · intro h
      exact hl (hPQ ▸ OMA506Bridge.line_of_collinear h)
    · intro h
      exact hc (hPQ ▸ OMA506Bridge.circle_of_cospherical h)
    · rw [OMA506Bridge.numCircles_eq, hPQ, hQ]
  · rintro k ⟨P, hcard, hncol, hncos, rfl⟩
    rw [OMA506Bridge.numCircles_eq]
    exact H.2 ⟨P.map OMA506Bridge.toPE,
      ⟨by rw [Finset.card_map, hcard], fun h => hncol (OMA506Bridge.collinear_of_line h),
        fun h => hncos (OMA506Bridge.cospherical_of_circle h)⟩, rfl⟩

end
