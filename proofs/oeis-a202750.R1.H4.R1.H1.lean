import OMAReductions.R_oeis_a202750_R1_H4_R1

-- Step oeis-a202750.R1.H4.R1.H1. Credit: @MK-Henry

/-! Rows x = x196 of step R1.H4.R1.H1 at the primes not dividing x.

Method (localised Laurent certificate, no power series, no number field), for each row (x, A, B):
* L = (1+a)(1+b)(1+c)(1 + x/(abc)), G = L - 1, H = (B - A) G - A. Then S_k(x) = CT(L^k), and
  T(n) = Σ_k (A k + B) S_k = Σ_J C(n, J) (J A (c_(J-1) + c_(J-2)) + CT(G^(J-2) H)), c_j = CT(G^j), so
  p^r | n follows from p^s | CT(G^(J-2) H) for all J with p^s | J (term_dvd).
* A pole factor h (product of Galois orbits of curves on G = 0) and Laurent polynomials R_1, R_2, R_3 satisfy
  D H h^2 = Σ_i (G h θ_i R_i - R_i θ_i (G h)), θ_i = x_i d/dx_i. The identity is checked by the kernel through a
  Kronecker substitution (one integer identity, plus support and coefficient bounds that make it injective).
* Over ZMod (p^s), p not dividing D and the corner coefficient c of h, the truncated inverse of h at the corner
  gives CT(G^m H) = (m + 2) X; error terms have negative weight. Every prime of D c divides x.
-/

-- ===== ACore =====
/-! Laurent polynomials in three variables over a commutative ring, Euler operators, support bounds,
the l1 norm, list data and the Kronecker evaluation. -/

namespace A202750
open AddMonoidAlgebra

abbrev V := ℤ × ℤ × ℤ
abbrev L (R : Type*) [CommRing R] := AddMonoidAlgebra R V

section Basic
variable {R : Type*} [CommRing R]

lemma ext' {f g : L R} (h : ∀ m, f.coeff m = g.coeff m) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

lemma coeff_sgl (m n : V) (r : R) : (single m r : L R).coeff n = if m = n then r else 0 := by
  rw [coeff_single, Finsupp.single_apply]

/-- The Euler operator `θ_φ`: multiply the coefficient of `m` by `φ m`. -/
noncomputable def th (φ : V →+ ℤ) : L R →+ L R where
  toFun f := ofCoeff (Finsupp.ofSupportFinite (fun m => (φ m : R) * f.coeff m)
    (f.coeff.finite_support.subset (fun m hm => by
      simp only [Function.mem_support] at hm ⊢
      exact right_ne_zero_of_mul hm)))
  map_zero' := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe]
  map_add' f g := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe, coeff_add, mul_add]

lemma th_coeff (φ : V →+ ℤ) (f : L R) (m : V) : (th φ f).coeff m = (φ m : R) * f.coeff m := by
  simp [th, Finsupp.ofSupportFinite_coe]

lemma th_single (φ : V →+ ℤ) (m : V) (r : R) : th φ (single m r : L R) = single m ((φ m : R) * r) := by
  apply ext'; intro n
  rw [th_coeff, coeff_sgl, coeff_sgl]
  split_ifs with h
  · rw [h]
  · simp

lemma th_mul (φ : V →+ ℤ) (f g : L R) : th φ (f * g) = th φ f * g + f * th φ g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => rw [add_mul, map_add, h1, h2, map_add]; ring
  | single a r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g1 g2 h1 h2 => rw [mul_add, map_add, h1, h2, map_add]; ring
    | single b s =>
      rw [single_mul_single, th_single, th_single, th_single, single_mul_single, single_mul_single,
        ← single_add, map_add]
      congr 1
      push_cast
      ring

lemma th_pow (φ : V →+ ℤ) (f : L R) (k : ℕ) : th φ (f ^ (k+1)) = ((k+1 : ℕ) : L R) * f ^ k * th φ f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, th_mul, ih]
    push_cast
    ring

lemma th_ct (φ : V →+ ℤ) (f : L R) : (th φ f).coeff 0 = 0 := by
  rw [th_coeff, map_zero]; simp

lemma th_smul_int (φ : V →+ ℤ) (c : R) (f : L R) : th φ (single 0 c * f) = single 0 c * th φ f := by
  rw [th_mul, th_single, map_zero]; simp

end Basic

/-! Support bounds for linear forms -/

section WtB
variable {R : Type*} [CommRing R]

/-- Every monomial `m` of `f` has `φ m ≤ A`. -/
def WtB (φ : V →+ ℤ) (A : ℤ) (f : L R) : Prop := ∀ m ∈ f.coeff.support, φ m ≤ A

variable {φ : V →+ ℤ}

lemma WtB.mono {A B : ℤ} {f : L R} (h : WtB φ A f) (hAB : A ≤ B) : WtB φ B f :=
  fun m hm => (h m hm).trans hAB

lemma WtB.add {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma WtB.neg {A : ℤ} {f : L R} (hf : WtB φ A f) : WtB φ A (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma WtB.sub {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma WtB.zero (A : ℤ) : WtB φ A (0 : L R) := by
  intro m hm; simp at hm

lemma WtB.mul {A B : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ B g) : WtB φ (A + B) (f * g) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  rw [map_add]
  exact add_le_add (hf a ha) (hg b hb)

lemma WtB.single {A : ℤ} (m : V) (r : R) (h : φ m ≤ A) : WtB φ A (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma WtB.one : WtB φ 0 (1 : L R) := by
  rw [one_def]; exact WtB.single _ _ (by simp)

lemma WtB.pow {A : ℤ} {f : L R} (hf : WtB φ A f) (k : ℕ) : WtB φ (k * A) (f ^ k) := by
  induction k with
  | zero => simpa using (WtB.one (φ := φ) (R := R))
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hf
    convert this using 1
    push_cast; ring

lemma WtB.th {A : ℤ} {f : L R} (hf : WtB φ A f) (ψ : V →+ ℤ) : WtB φ A (th ψ f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [th_coeff] at hm
  exact right_ne_zero_of_mul hm

lemma WtB.sum {A : ℤ} (s : Finset ℕ) (f : ℕ → L R) (h : ∀ i ∈ s, WtB φ A (f i)) :
    WtB φ A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WtB.zero (φ := φ) (R := R) A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma WtB.map {S : Type*} [CommRing S] (F : R →+* S) {A : ℤ} {f : L R} (hf : WtB φ A f) :
    WtB φ A (mapRingHom V F f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [coeff_mapRingHom] at hm
  intro h0; apply hm; rw [h0, map_zero]

lemma ct_eq_zero {A : ℤ} {f : L R} (hf : WtB φ A f) (hA : A < 0) : f.coeff 0 = 0 := by
  by_contra h
  have := hf 0 (Finsupp.mem_support_iff.mpr h)
  rw [map_zero] at this
  omega

end WtB

/-! List data -/

section Lists
variable {R : Type*} [CommRing R]

/-- A Laurent polynomial from a list of (exponent, coefficient). -/
noncomputable def toL (l : List (V × ℤ)) : L R := (l.map (fun t => single t.1 (t.2 : R))).sum

lemma toL_nil : (toL [] : L R) = 0 := rfl

lemma toL_cons (t : V × ℤ) (l : List (V × ℤ)) :
    (toL (t :: l) : L R) = single t.1 (t.2 : R) + toL l := by
  simp [toL]

lemma map_toL {S : Type*} [CommRing S] (F : R →+* S) (l : List (V × ℤ)) :
    mapRingHom V F (toL l) = toL l := by
  induction l with
  | nil => simp [toL_nil]
  | cons t l ih => rw [toL_cons, toL_cons, map_add, ih, mapRingHom_single, map_intCast]

lemma toL_append (l1 l2 : List (V × ℤ)) : (toL (l1 ++ l2) : L R) = toL l1 + toL l2 := by
  simp [toL]

/-- Product of lists (no merging of equal exponents; computable). -/
def lmul (l1 l2 : List (V × ℤ)) : List (V × ℤ) :=
  l1.flatMap (fun a => l2.map (fun b => (a.1 + b.1, a.2 * b.2)))

lemma toL_map_single (a : V × ℤ) (l2 : List (V × ℤ)) :
    (toL (l2.map (fun b => (a.1 + b.1, a.2 * b.2))) : L R) = single a.1 (a.2 : R) * toL l2 := by
  induction l2 with
  | nil => simp [toL_nil]
  | cons b l ih =>
    rw [List.map_cons, toL_cons, ih, toL_cons, mul_add, single_mul_single]
    simp

lemma toL_lmul (l1 l2 : List (V × ℤ)) : (toL (lmul l1 l2) : L R) = toL l1 * toL l2 := by
  induction l1 with
  | nil => simp [lmul, toL_nil]
  | cons a l ih =>
    rw [lmul, List.flatMap_cons, toL_append, toL_map_single, ← lmul, ih, toL_cons, add_mul]

/-- Euler operator on lists (computable). -/
def thl (f : V → ℤ) (l : List (V × ℤ)) : List (V × ℤ) := l.map (fun t => (t.1, f t.1 * t.2))

lemma th_toL (φ : V →+ ℤ) (l : List (V × ℤ)) : th φ (toL l : L R) = toL (thl φ l) := by
  induction l with
  | nil => simp [toL_nil, thl]
  | cons t l ih =>
    rw [toL_cons, map_add, ih, th_single]
    simp [thl, toL_cons]

/-- Componentwise box check of the exponents of a list. -/
def inBox (a : V) (b : V) (l : List (V × ℤ)) : Bool :=
  l.all (fun t => decide (a.1 ≤ t.1.1 ∧ t.1.1 ≤ b.1 ∧ a.2.1 ≤ t.1.2.1 ∧ t.1.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ t.1.2.2 ∧ t.1.2.2 ≤ b.2.2))

/-- Every monomial lies in the box `[a, b]`. -/
def Box (a b : V) (f : L R) : Prop := ∀ m ∈ f.coeff.support,
  a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧ a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2

lemma Box.mono {a b a' b' : V} {f : L R} (h : Box a b f) (h1 : a'.1 ≤ a.1) (h2 : b.1 ≤ b'.1)
    (h3 : a'.2.1 ≤ a.2.1) (h4 : b.2.1 ≤ b'.2.1) (h5 : a'.2.2 ≤ a.2.2) (h6 : b.2.2 ≤ b'.2.2) :
    Box a' b' f := by
  intro m hm
  have := h m hm
  omega

lemma Box.add {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma Box.neg {a b : V} {f : L R} (hf : Box a b f) : Box a b (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma Box.sub {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Box.mul {a b a' b' : V} {f g : L R} (hf : Box a b f) (hg : Box a' b' g) :
    Box (a + a') (b + b') (f * g) := by
  classical
  intro m hm
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  have h1 := hf u hu
  have h2 := hg v hv
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma Box.single {a b : V} (m : V) (r : R) (h : a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2) : Box a b (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma Box.toL {a b : V} (l : List (V × ℤ)) (h : inBox a b l = true) : Box a b (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [inBox, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    apply Box.add _ (ih h.2)
    intro m hm
    rw [coeff_single] at hm
    have := Finsupp.support_single_subset hm
    rw [Finset.mem_singleton] at this
    rw [this]; exact h.1

end Lists

/-! The l1 norm over ℤ -/

section Norm

noncomputable def l1 (f : L ℤ) : ℤ := f.coeff.sum (fun _ a => |a|)

lemma l1_nonneg (f : L ℤ) : 0 ≤ l1 f := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_coeff_le (f : L ℤ) (m : V) : |f.coeff m| ≤ l1 f := by
  by_cases h : m ∈ f.coeff.support
  · exact Finset.single_le_sum (f := fun m => |f.coeff m|) (fun _ _ => abs_nonneg _) h
  · rw [Finsupp.notMem_support_iff.mp h, abs_zero]; exact l1_nonneg f

lemma l1_add (f g : L ℤ) : l1 (f + g) ≤ l1 f + l1 g := by
  classical
  unfold l1
  rw [coeff_add, Finsupp.sum_of_support_subset (f.coeff + g.coeff) Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset f.coeff Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset g.coeff Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun m _ => by simpa using abs_add_le (f.coeff m) (g.coeff m))

lemma l1_neg (f : L ℤ) : l1 (-f) = l1 f := by
  unfold l1
  rw [coeff_neg, Finsupp.sum, Finsupp.support_neg]
  simp [Finsupp.sum]

lemma l1_sub (f g : L ℤ) : l1 (f - g) ≤ l1 f + l1 g := by
  rw [sub_eq_add_neg]; exact (l1_add f (-g)).trans (by rw [l1_neg])

lemma l1_single (m : V) (c : ℤ) : l1 (single m c) = |c| := by
  unfold l1
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

lemma l1_zero : l1 (0 : L ℤ) = 0 := by simp [l1]

lemma l1_fsum {ι : Type*} (s : Finset ι) (f : ι → L ℤ) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (add_le_add le_rfl ih)

lemma l1_mul (f g : L ℤ) : l1 (f * g) ≤ l1 f * l1 g := by
  calc l1 (f * g) = l1 (∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
        single (a + b) (f.coeff a * g.coeff b)) := by rw [mul_def]; rfl
    _ ≤ ∑ a ∈ f.coeff.support, l1 (∑ b ∈ g.coeff.support, single (a + b) (f.coeff a * g.coeff b)) :=
        l1_fsum _ _
    _ ≤ ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, l1 (single (a + b) (f.coeff a * g.coeff b)) :=
        Finset.sum_le_sum (fun a _ => l1_fsum _ _)
    _ = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, |f.coeff a| * |g.coeff b| := by
        simp only [l1_single, abs_mul]
    _ = l1 f * l1 g := by rw [l1, l1, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]

/-- Sum of absolute values of a list. -/
def labs (l : List (V × ℤ)) : ℤ := l.foldr (fun t acc => |t.2| + acc) 0

lemma l1_toL (l : List (V × ℤ)) : l1 (toL l) ≤ labs l := by
  induction l with
  | nil => simp [toL_nil, l1_zero, labs]
  | cons t l ih =>
    rw [toL_cons]
    refine (l1_add _ _).trans ?_
    rw [l1_single]
    simp only [labs, List.foldr_cons] at ih ⊢
    simp only [Int.cast_id]
    linarith

end Norm

/-! Kronecker evaluation -/

section Kron

/-- Exponent of `T` for the monomial `m` (computable). -/
def kexp (d1 d2 : ℤ) (m : V) : ℤ := m.1 + d1 * m.2.1 + d1 * d2 * m.2.2

def kexpHom (d1 d2 : ℤ) : V →+ ℤ where
  toFun := kexp d1 d2
  map_zero' := by simp [kexp]
  map_add' a b := by simp only [kexp, Prod.fst_add, Prod.snd_add]; ring

/-- The monoid hom `m ↦ T^(kexp m)` into `ℚ`. -/
noncomputable def kmon (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : Multiplicative V →* ℚ where
  toFun m := T ^ (kexp d1 d2 (Multiplicative.toAdd m))
  map_one' := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd 1) = 1
    simp [kexp]
  map_mul' a b := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd (a * b)) =
      T ^ kexp d1 d2 (Multiplicative.toAdd a) * T ^ kexp d1 d2 (Multiplicative.toAdd b)
    rw [toAdd_mul, ← zpow_add₀ hT]
    congr 1
    exact (kexpHom d1 d2).map_add _ _

noncomputable def ev (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : L ℤ →+* ℚ :=
  (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)).toRingHom

lemma ev_single (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) (m : V) (c : ℤ) :
    ev T hT d1 d2 (single m c) = c * T ^ (kexp d1 d2 m) := by
  simp [ev, kmon]

/-- Integer value of a list: `Σ c · T^(kexp m + S)` (all exponents nonnegative). -/
def kv (T : ℕ) (d1 d2 S : ℤ) (l : List (V × ℤ)) : ℤ :=
  l.foldr (fun t acc => t.2 * ((T ^ (kexp d1 d2 t.1 + S).toNat : ℕ) : ℤ) + acc) 0

def kpos (d1 d2 S : ℤ) (l : List (V × ℤ)) : Bool := l.all (fun t => decide (0 ≤ kexp d1 d2 t.1 + S))

lemma ev_toL (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 S : ℤ) (l : List (V × ℤ)) (h : kpos d1 d2 S l = true) :
    ev T hT d1 d2 (toL l) * (T : ℚ) ^ S = kv T d1 d2 S l := by
  induction l with
  | nil => simp [toL_nil, kv]
  | cons t l ih =>
    simp only [kpos, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons, map_add, add_mul, ih h.2, ev_single]
    simp only [kv, List.foldr_cons]
    push_cast
    rw [mul_assoc, ← zpow_add₀ hT, ← zpow_natCast, Int.toNat_of_nonneg h.1]

/-- A Laurent polynomial over `ℤ` with small coefficients and `kexp` injective on its support
vanishes if its Kronecker value does. -/
theorem eq_zero_of_ev (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 : ℤ) (P : L ℤ)
    (hinj : ∀ a ∈ P.coeff.support, ∀ b ∈ P.coeff.support, kexp d1 d2 a = kexp d1 d2 b → a = b)
    (hbd : ∀ m, |P.coeff m| < T) (h : ev T hT d1 d2 P = 0) : P = 0 := by
  classical
  by_contra hP
  have hne : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hP (AddMonoidAlgebra.ext h0)
  obtain ⟨m0, hm0, hmin⟩ := P.coeff.support.exists_min_image (kexp d1 d2) hne
  set e0 := kexp d1 d2 m0
  -- integer version of `T^(-e0) · ev P`
  set N : ℤ := ∑ m ∈ P.coeff.support, P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) with hN
  have hev : ev T hT d1 d2 P = ∑ m ∈ P.coeff.support, (P.coeff m : ℚ) * (T : ℚ) ^ (kexp d1 d2 m) := by
    rw [show ev T hT d1 d2 P = (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)) P from rfl,
      AddMonoidAlgebra.lift_apply]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro m _
    dsimp only
    rw [zsmul_eq_mul]
    rfl
  have hNq : (N : ℚ) * (T : ℚ) ^ e0 = 0 := by
    rw [← h, hev, hN]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [hmin m hm]), ← zpow_add₀ hT]
    congr 2; ring
  have hN0 : N = 0 := by
    have := (mul_eq_zero.mp hNq).resolve_right (zpow_ne_zero _ hT)
    exact_mod_cast this
  -- the lowest digit
  have hsplit : N = P.coeff m0 + ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    rw [hN, ← Finset.add_sum_erase _ _ hm0]
    simp [e0]
  have hdvd : (T : ℤ) ∣ ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hne' : m ≠ m0 := Finset.ne_of_mem_erase hm
    have hlt : e0 < kexp d1 d2 m := by
      rcases (hmin m hm').lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (hinj m hm' m0 hm0 h1.symm) hne'
    have hpos : 0 < (kexp d1 d2 m - e0).toNat := by omega
    apply Dvd.dvd.mul_left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hk, pow_succ]
    push_cast
    exact Dvd.intro_left _ rfl
  have hd0 : (T : ℤ) ∣ P.coeff m0 := by
    have : P.coeff m0 = N - ∑ m ∈ P.coeff.support.erase m0,
        P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by rw [hsplit]; ring
    rw [this, hN0, zero_sub]
    exact (dvd_neg).mpr hdvd
  have hz : P.coeff m0 = 0 := Int.eq_zero_of_abs_lt_dvd hd0 (hbd m0)
  exact (Finsupp.mem_support_iff.mp hm0) hz

end Kron

end A202750

-- ===== ACert =====
/-! The localised certificate argument over an arbitrary commutative ring, without power series:
the inverse of the pole factor `h` is truncated at a corner, the error has very negative weight.
General weight `wt w` (a linear form), corner monomial `v`, weight bounds `K` for `G`, `H` and `KR` for the
`R_i`. -/

namespace A202750
open AddMonoidAlgebra

def px : V →+ ℤ where
  toFun m := m.1
  map_zero' := rfl
  map_add' _ _ := rfl

def py : V →+ ℤ where
  toFun m := m.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def pz : V →+ ℤ where
  toFun m := m.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Computable linear form `m ↦ w.1 m.1 + w.2.1 m.2.1 + w.2.2 m.2.2`. -/
def wtf (w : V) (m : V) : ℤ := w.1 * m.1 + w.2.1 * m.2.1 + w.2.2 * m.2.2

/-- The weight `w · m`. -/
def wt (w : V) : V →+ ℤ where
  toFun := wtf w
  map_zero' := by simp [wtf]
  map_add' a b := by simp only [wtf, Prod.fst_add, Prod.snd_add]; ring

lemma wt_apply (w m : V) : wt w m = wtf w m := rfl

section
variable {R : Type*} [CommRing R]

lemma WtB.of_all (w : V) (l : List (V × ℤ)) (A : ℤ) (h : l.all (fun t => decide (wtf w t.1 ≤ A)) = true) :
    WtB (wt w) A (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    exact (WtB.single t.1 _ h.1).add (ih h.2)

noncomputable def ct : L R →+ R where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ct_apply (f : L R) : ct f = f.coeff 0 := rfl

lemma ct_natCast_mul (k : ℕ) (f : L R) : ct ((k : L R) * f) = (k : R) * ct f := by
  rw [ct_apply, ct_apply, natCast_def, coeff_single_mul_apply]
  simp

/-- One summand of the certificate, rewritten: `θ` is any Euler operator. -/
lemma piece (δ : V →+ ℤ) (G h g R0 E : L R) (n : ℕ) (hE : th δ (h * g) = - th δ E) :
    G ^ n * (G * h * th δ R0 - R0 * th δ (G * h)) * g ^ 2 =
      (h * g) * th δ (G ^ (n+1) * R0 * g) - ((n+2 : ℕ) : L R) * ((h * g) * (G ^ n * th δ G * R0 * g))
        + G ^ (n+1) * R0 * g * th δ E := by
  have e1 : th δ (G ^ (n+1) * R0 * g) =
      ((n+1 : ℕ) : L R) * G ^ n * th δ G * R0 * g + G ^ (n+1) * th δ R0 * g + G ^ (n+1) * R0 * th δ g := by
    rw [th_mul, th_mul, th_pow]; ring
  have e2 : th δ (G * h) = th δ G * h + G * th δ h := th_mul _ _ _
  have e3 : th δ h * g + h * th δ g = - th δ E := by rw [← hE, th_mul]
  rw [e1, e2]
  push_cast
  linear_combination (-(G ^ (n+1) * R0 * g)) * e3

lemma ct_th (δ : V →+ ℤ) (f : L R) : ct (th δ f) = 0 := th_ct δ f

theorem cert_main (φ : V →+ ℤ) (G H h r R1 R2 R3 : L R) (c ci : R) (v : V) (K KR : ℤ)
    (hid : H * h ^ 2 = (G * h * th px R1 - R1 * th px (G * h)) + (G * h * th py R2 - R2 * th py (G * h))
      + (G * h * th pz R3 - R3 * th pz (G * h)))
    (hh : h = single v 1 * (single 0 c + r)) (hv : 0 ≤ φ v) (hc : c * ci = 1)
    (hr : WtB φ (-1) r) (hG : WtB φ K G) (hH : WtB φ K H)
    (hR1 : WtB φ KR R1) (hR2 : WtB φ KR R2) (hR3 : WtB φ KR R3) (hK : 0 ≤ K) (hKR : 0 ≤ KR) (n : ℕ) :
    ∃ X : R, ct (G ^ n * H) = ((n+2 : ℕ) : R) * X := by
  set e : L R := -(single 0 ci * r) with he
  set M : ℕ := ((n : ℤ) * K + K + KR).toNat + 1 with hM
  have hnK : 0 ≤ (n : ℤ) * K := mul_nonneg (Int.natCast_nonneg n) hK
  have hMz : (M : ℤ) = (n : ℤ) * K + K + KR + 1 := by
    have h0 : 0 ≤ (n : ℤ) * K + K + KR := by linarith
    rw [hM]; push_cast; rw [Int.toNat_of_nonneg h0]
  have hn1 : ((n + 1 : ℕ) : ℤ) * K = (n : ℤ) * K + K := by push_cast; ring
  set E : L R := e ^ M with hEdef
  set S : L R := ∑ k ∈ Finset.range M, e ^ k with hS
  set g : L R := single (-v) ci * S with hg
  -- the truncated inverse
  have hhg : h * g = 1 - E := by
    have h1 : single v (1 : R) * single (-v) ci = single 0 ci := by
      rw [single_mul_single, one_mul, add_neg_cancel]
    have h2 : (single 0 c + r) * single 0 ci = 1 - e := by
      rw [he, add_mul, single_mul_single, add_zero, hc, ← one_def]; ring
    have h3 : (1 - e) * S = 1 - E := mul_neg_geom_sum e M
    rw [hh, hg]
    linear_combination ((single 0 c + r) * S) * h1 + S * h2 + h3
  -- weights
  have he_w : WtB φ (-1) e := by
    have := (WtB.single (φ := φ) (A := 0) (0 : V) ci (by simp)).mul hr
    rw [he]
    simpa using this.neg
  have hpow : ∀ k : ℕ, WtB φ 0 (e ^ k) := fun k => (he_w.pow k).mono (by
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith)
  have hg_w : WtB φ 0 g := by
    have h1 := WtB.single (φ := φ) (R := R) (-v) ci (le_refl _)
    have h2 := WtB.sum (φ := φ) (A := 0) (Finset.range M) (fun k => e ^ k) (fun k _ => hpow k)
    refine (h1.mul h2).mono ?_
    rw [map_neg]; linarith
  have hE_w : WtB φ (-(M : ℤ)) E := (he_w.pow M).mono (by linarith)
  have hGn : ∀ k : ℕ, WtB φ (k * K) (G ^ k) := fun k => hG.pow k
  -- the identity, summed
  have hthE : ∀ δ : V →+ ℤ, th δ (h * g) = - th δ E := by
    intro δ
    rw [hhg, map_sub]
    have : th δ (1 : L R) = 0 := by rw [one_def, th_single]; simp
    rw [this, zero_sub]
  have key : G ^ n * H * (1 - E) ^ 2 =
      ((1 - E) * th px (G ^ (n+1) * R1 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th px G * R1 * g))
        + G ^ (n+1) * R1 * g * th px E)
      + ((1 - E) * th py (G ^ (n+1) * R2 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th py G * R2 * g))
        + G ^ (n+1) * R2 * g * th py E)
      + ((1 - E) * th pz (G ^ (n+1) * R3 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th pz G * R3 * g))
        + G ^ (n+1) * R3 * g * th pz E) := by
    have p1 := piece px G h g R1 E n (hthE px)
    have p2 := piece py G h g R2 E n (hthE py)
    have p3 := piece pz G h g R3 E n (hthE pz)
    rw [hhg] at p1 p2 p3
    linear_combination p1 + p2 + p3 + G ^ n * g ^ 2 * hid - G ^ n * H * (h * g + 1 - E) * hhg
  -- constant terms
  have v1 : ct (G ^ n * H * E) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + -(M : ℤ))
    · exact ((hGn n).mul hH).mul hE_w
    · rw [hMz]; linarith
  have v2 : ct (G ^ n * H * (E * (1 - E))) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + (-(M : ℤ) + 0))
    · exact ((hGn n).mul hH).mul (hE_w.mul ((WtB.one (φ := φ)).sub (hE_w.mono (by linarith))))
    · rw [hMz]; linarith
  have vW : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 →
      ct ((1 - E) * th δ (G ^ (n+1) * R0 * g)) = 0 := by
    intro δ R0 hR0
    rw [sub_mul, one_mul, map_sub, ct_th, zero_sub, neg_eq_zero, ct_apply]
    apply ct_eq_zero (φ := φ) (A := -(M : ℤ) + (((n+1 : ℕ) : ℤ) * K + KR + 0))
    · exact hE_w.mul ((((hGn (n+1)).mul hR0).mul hg_w).th δ)
    · rw [hMz]; linarith
  have vE : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 → ct (G ^ (n+1) * R0 * g * th δ E) = 0 := by
    intro δ R0 hR0
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := ((n+1 : ℕ) : ℤ) * K + KR + 0 + -(M : ℤ))
    · exact (((hGn (n+1)).mul hR0).mul hg_w).mul (hE_w.th δ)
    · rw [hMz]; linarith
  refine ⟨-(ct ((1 - E) * (G ^ n * th px G * R1 * g)) + ct ((1 - E) * (G ^ n * th py G * R2 * g))
    + ct ((1 - E) * (G ^ n * th pz G * R3 * g))), ?_⟩
  have hsq : G ^ n * H * (1 - E) ^ 2 = G ^ n * H - G ^ n * H * E - G ^ n * H * (E * (1 - E)) := by ring
  have hct := congrArg ct key
  rw [hsq] at hct
  simp only [map_add, map_sub, ct_natCast_mul, v1, v2, vW px R1 hR1, vW py R2 hR2, vW pz R3 hR3,
    vE px R1 hR1, vE py R2 hR2, vE pz R3 hR3] at hct
  linear_combination hct

end

end A202750

-- ===== AIdent =====
/-! From an integer identity of Kronecker values (checked by the kernel) to the certificate identity
in the Laurent ring. All lists lie in one box `[lo, hi]`; the difference of the two sides then lies in
`[3 lo, 3 hi]`, where `m ↦ m.1 + d1 m.2.1 + d1 d2 m.2.2` is injective as soon as `3 (hi - lo) < d`. -/

namespace A202750
open AddMonoidAlgebra

lemma l1_mul3 (a b c : L ℤ) {A B C : ℤ} (ha : l1 a ≤ A) (hb : l1 b ≤ B) (hc : l1 c ≤ C) :
    l1 (a * b * c) ≤ A * B * C := by
  have h0a := l1_nonneg a
  have h0b := l1_nonneg b
  have h0c := l1_nonneg c
  calc l1 (a * b * c) ≤ l1 a * l1 b * l1 c :=
        (l1_mul _ _).trans (mul_le_mul_of_nonneg_right (l1_mul _ _) h0c)
    _ ≤ A * B * C := by
        apply mul_le_mul (mul_le_mul ha hb h0b (h0a.trans ha)) hc h0c
        exact mul_nonneg (h0a.trans ha) (h0b.trans hb)

/-- One summand `G h θR - R (θG h + G θh)` of the certificate. -/
noncomputable def term (G h R tR tG th' : L ℤ) : L ℤ := G * h * tR - R * (tG * h + G * th')

lemma l1_term (G h R tR tG th' : L ℤ) {g hh r tr tg t : ℤ} (h1 : l1 G ≤ g) (h2 : l1 h ≤ hh)
    (h3 : l1 R ≤ r) (h4 : l1 tR ≤ tr) (h5 : l1 tG ≤ tg) (h6 : l1 th' ≤ t) :
    l1 (term G h R tR tG th') ≤ g * hh * tr + (r * tg * hh + r * g * t) := by
  unfold term
  refine (l1_sub _ _).trans (add_le_add (l1_mul3 _ _ _ h1 h2 h4) ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact (l1_add _ _).trans (add_le_add (l1_mul3 _ _ _ h3 h5 h2) (l1_mul3 _ _ _ h3 h1 h6))

/-- Injectivity of the Kronecker exponent on a box. -/
lemma kexp_inj (d1 d2 : ℤ) (lo hi a b : V)
    (hd1 : hi.1 - lo.1 < d1) (hd2 : hi.2.1 - lo.2.1 < d2)
    (ha : lo.1 ≤ a.1 ∧ a.1 ≤ hi.1 ∧ lo.2.1 ≤ a.2.1 ∧ a.2.1 ≤ hi.2.1 ∧ lo.2.2 ≤ a.2.2 ∧ a.2.2 ≤ hi.2.2)
    (hb : lo.1 ≤ b.1 ∧ b.1 ≤ hi.1 ∧ lo.2.1 ≤ b.2.1 ∧ b.2.1 ≤ hi.2.1 ∧ lo.2.2 ≤ b.2.2 ∧ b.2.2 ≤ hi.2.2)
    (h : kexp d1 d2 a = kexp d1 d2 b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [kexp] at h
  dsimp only at ha hb
  have hd1p : 0 < d1 := by omega
  have hd2p : 0 < d2 := by omega
  have e0 : (a1 - b1) + d1 * ((a2 - b2) + d2 * (a3 - b3)) = 0 := by linear_combination h
  have h1 : a1 - b1 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := d1)
    · exact ⟨-((a2 - b2) + d2 * (a3 - b3)), by linear_combination e0⟩
    · rw [abs_lt]; constructor <;> omega
  have e1 : d1 * ((a2 - b2) + d2 * (a3 - b3)) = 0 := by linear_combination e0 - h1
  have e2 : (a2 - b2) + d2 * (a3 - b3) = 0 := (mul_eq_zero.mp e1).resolve_left hd1p.ne'
  have h2 : a2 - b2 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := d2)
    · exact ⟨-(a3 - b3), by linear_combination e2⟩
    · rw [abs_lt]; constructor <;> omega
  have e3 : d2 * (a3 - b3) = 0 := by linear_combination e2 - h2
  have h3 : a3 - b3 = 0 := (mul_eq_zero.mp e3).resolve_left hd2p.ne'
  have : a1 = b1 := by linarith
  have : a2 = b2 := by linarith
  have : a3 = b3 := by linarith
  subst_vars; rfl

set_option maxHeartbeats 2000000 in
theorem ident_of_kron (D : ℤ) (H h G R1 R2 R3 : List (V × ℤ)) (lo hi : V) (d1 d2 : ℤ)
    (T : ℕ) (hT : (T : ℚ) ≠ 0) (S : ℤ)
    (hd1 : 3 * hi.1 - 3 * lo.1 < d1) (hd2 : 3 * hi.2.1 - 3 * lo.2.1 < d2)
    (hbox : (inBox lo hi H && inBox lo hi h && inBox lo hi G &&
      inBox lo hi (thl px G) && inBox lo hi (thl py G) && inBox lo hi (thl pz G) &&
      inBox lo hi (thl px h) && inBox lo hi (thl py h) && inBox lo hi (thl pz h) &&
      inBox lo hi R1 && inBox lo hi R2 && inBox lo hi R3 &&
      inBox lo hi (thl px R1) && inBox lo hi (thl py R2) && inBox lo hi (thl pz R3)) = true)
    (hpos : (kpos d1 d2 S H && kpos d1 d2 S h && kpos d1 d2 S G &&
      kpos d1 d2 S (thl px G) && kpos d1 d2 S (thl py G) && kpos d1 d2 S (thl pz G) &&
      kpos d1 d2 S (thl px h) && kpos d1 d2 S (thl py h) && kpos d1 d2 S (thl pz h) &&
      kpos d1 d2 S R1 && kpos d1 d2 S R2 && kpos d1 d2 S R3 &&
      kpos d1 d2 S (thl px R1) && kpos d1 d2 S (thl py R2) && kpos d1 d2 S (thl pz R3)) = true)
    (hbd : |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h))))
      < T)
    (hk : D * kv T d1 d2 S H * kv T d1 d2 S h * kv T d1 d2 S h -
      ((kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl px R1) - kv T d1 d2 S R1 *
          (kv T d1 d2 S (thl px G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl px h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl py R2) - kv T d1 d2 S R2 *
          (kv T d1 d2 S (thl py G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl py h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl pz R3) - kv T d1 d2 S R3 *
          (kv T d1 d2 S (thl pz G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl pz h)))) = 0) :
    single 0 D * toL H * toL h ^ 2 =
      (toL G * toL h * th px (toL R1) - toL R1 * th px (toL G * toL h)) +
      (toL G * toL h * th py (toL R2) - toL R2 * th py (toL G * toL h)) +
      (toL G * toL h * th pz (toL R3) - toL R3 * th pz (toL G * toL h)) := by
  simp only [Bool.and_eq_true] at hbox hpos
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bH, bh⟩, bG⟩, bGx⟩, bGy⟩, bGz⟩, bhx⟩, bhy⟩, bhz⟩, b1⟩, b2⟩, b3⟩, bt1⟩, bt2⟩, bt3⟩ := hbox
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pH, ph⟩, pG⟩, pGx⟩, pGy⟩, pGz⟩, phx⟩, phy⟩, phz⟩, p1⟩, p2⟩, p3⟩, pt1⟩, pt2⟩, pt3⟩ := hpos
  rw [th_mul, th_mul, th_mul, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL]
  rw [← sub_eq_zero]
  set P : L ℤ := single 0 D * toL H * toL h ^ 2 -
      (term (toL G) (toL h) (toL R1) (toL (thl px R1)) (toL (thl px G)) (toL (thl px h)) +
       term (toL G) (toL h) (toL R2) (toL (thl py R2)) (toL (thl py G)) (toL (thl py h)) +
       term (toL G) (toL h) (toL R3) (toL (thl pz R3)) (toL (thl pz G)) (toL (thl pz h))) with hP
  have hPeq : single 0 D * toL H * toL h ^ 2 -
      ((toL G * toL h * toL (thl px R1) - toL R1 * (toL (thl px G) * toL h + toL G * toL (thl px h))) +
       (toL G * toL h * toL (thl py R2) - toL R2 * (toL (thl py G) * toL h + toL G * toL (thl py h))) +
       (toL G * toL h * toL (thl pz R3) - toL R3 * (toL (thl pz G) * toL h + toL G * toL (thl pz h)))) = P := by
    rw [hP]; simp only [term]
  rw [hPeq]
  -- box of P
  have BT : ∀ (lR : List (V × ℤ)) (lt lg lh' : List (V × ℤ)), inBox lo hi lR = true →
      inBox lo hi lt = true → inBox lo hi lg = true → inBox lo hi lh' = true →
      Box (lo + lo + lo) (hi + hi + hi) (term (toL G) (toL h) (toL lR) (toL lt) (toL lg) (toL lh')) := by
    intro lR lt lg lh' hR ht hg hh'
    unfold term
    have a1 := ((Box.toL (R := ℤ) G bG).mul (Box.toL h bh)).mul (Box.toL lt ht)
    have a2 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL lg hg).mul (Box.toL h bh))
    have a3 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL G bG).mul (Box.toL lh' hh'))
    rw [← add_assoc, ← add_assoc] at a2 a3
    apply Box.sub a1
    rw [mul_add]
    exact Box.add a2 a3
  have BP : Box (lo + lo + lo) (hi + hi + hi) P := by
    have bD : Box (0 : V) 0 (single (0 : V) D : L ℤ) := Box.single _ _ (by simp)
    have a0 := (bD.mul (Box.toL H bH)).mul ((Box.toL (R := ℤ) h bh).mul (Box.toL h bh))
    rw [zero_add, zero_add, ← add_assoc, ← add_assoc] at a0
    rw [hP, sq]
    exact Box.sub a0 (((BT R1 _ _ _ b1 bt1 bGx bhx).add (BT R2 _ _ _ b2 bt2 bGy bhy)).add
      (BT R3 _ _ _ b3 bt3 bGz bhz))
  -- coefficient bound
  have hl1 : l1 P ≤ |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h)))) := by
    rw [hP]
    refine (l1_sub _ _).trans (add_le_add ?_ ?_)
    · rw [sq, ← mul_assoc]
      refine (l1_mul _ _).trans ?_
      have hh0 := l1_nonneg (toL (R := ℤ) h)
      have e1 := l1_mul3 (single 0 D) (toL H) (toL h) (le_of_eq (l1_single 0 D)) (l1_toL H) (l1_toL h)
      have e0 : 0 ≤ |D| * labs H * labs h := le_trans (l1_nonneg _) e1
      exact mul_le_mul e1 (l1_toL h) hh0 e0
    · refine (l1_add _ _).trans (add_le_add ((l1_add _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        exact l1_term _ _ _ _ _ _ (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _)
  apply eq_zero_of_ev T hT d1 d2 P
  · intro a ha b hb hab
    have h1 := BP a ha
    have h2 := BP b hb
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    exact kexp_inj d1 d2 (lo + lo + lo) (hi + hi + hi) a b
      (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.fst_add, Prod.snd_add]; linarith)
      (by simp only [Prod.fst_add, Prod.snd_add]; exact h1)
      (by simp only [Prod.fst_add, Prod.snd_add]; exact h2) hab
  · intro m
    exact lt_of_le_of_lt ((abs_coeff_le P m).trans hl1) hbd
  · -- the Kronecker value
    have e := fun (l : List (V × ℤ)) (hl : kpos d1 d2 S l = true) => ev_toL T hT d1 d2 S l hl
    have eD : ev T hT d1 d2 (single 0 D) = D := by rw [ev_single]; simp [kexp]
    have hTS : ((T : ℚ) ^ S) ≠ 0 := zpow_ne_zero _ hT
    have hmain : ev T hT d1 d2 P * ((T : ℚ) ^ S * (T : ℚ) ^ S * (T : ℚ) ^ S) =
        ((D * kv T d1 d2 S H * kv T d1 d2 S h * kv T d1 d2 S h -
      ((kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl px R1) - kv T d1 d2 S R1 *
          (kv T d1 d2 S (thl px G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl px h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl py R2) - kv T d1 d2 S R2 *
          (kv T d1 d2 S (thl py G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl py h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl pz R3) - kv T d1 d2 S R3 *
          (kv T d1 d2 S (thl pz G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl pz h)))) : ℤ) : ℚ) := by
      rw [hP]
      simp only [term, map_sub, map_add, map_mul, map_pow, eD]
      push_cast
      rw [← e H pH, ← e h ph, ← e G pG, ← e R1 p1, ← e R2 p2, ← e R3 p3, ← e _ pGx, ← e _ pGy, ← e _ pGz,
        ← e _ phx, ← e _ phy, ← e _ phz, ← e _ pt1, ← e _ pt2, ← e _ pt3]
      ring
    rw [hk, Int.cast_zero] at hmain
    exact (mul_eq_zero.mp hmain).resolve_right (mul_ne_zero (mul_ne_zero hTS hTS) hTS)

end A202750

-- ===== AFinal =====
/-! The certificate over `ZMod (p^s)` for every prime `p` not dividing `D·c` (`c` the corner coefficient). -/

namespace A202750
open AddMonoidAlgebra

lemma map_th {R : Type*} [CommRing R] (φ : V →+ ℤ) (f : L ℤ) :
    mapRingHom V (Int.castRingHom R) (th φ f) = th φ (mapRingHom V (Int.castRingHom R) f) := by
  apply ext'; intro m
  simp [th_coeff]

/-- The certificate argument for given data, over any ring where `c` and `D` are units. -/
theorem cert_R {R : Type*} [CommRing R] (lG lH : List (V × ℤ)) (cD c : ℤ) (v w : V) (K KR : ℤ)
    (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), c) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hGw : lG.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : lH.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (ci Di : R) (hc : (c : R) * ci = 1) (hD : (cD : R) * Di = 1) (n : ℕ) :
    ∃ X : R, ct ((toL lG : L R) ^ n * toL lH) = ((n+2 : ℕ) : R) * X := by
  simp only [Bool.and_eq_true] at hRw
  obtain ⟨⟨r1, r2⟩, r3⟩ := hRw
  have hm := congrArg (mapRingHom V (Int.castRingHom R)) hid
  simp only [map_add, map_sub, map_mul, map_pow, map_th, map_toL, mapRingHom_single, eq_intCast] at hm
  have hDi : single (0 : V) Di * single 0 (cD : R) = 1 := by
    rw [single_mul_single, add_zero, mul_comm, hD, one_def]
  have ths : ∀ (φ : V →+ ℤ) (f : L R), th φ (single 0 Di * f) = single 0 Di * th φ f :=
    fun φ f => th_smul_int φ Di f
  have sR : ∀ l : List (V × ℤ), l.all (fun t => decide (wtf w t.1 ≤ KR)) = true →
      WtB (wt w) KR (single 0 Di * toL l : L R) :=
    fun l hl => ((WtB.single (φ := wt w) (A := 0) 0 Di (by simp)).mul (WtB.of_all w l KR hl)).mono
      (by simp)
  apply cert_main (wt w) (toL lG) (toL lH) (toL lh) (toL lr) (single 0 Di * toL lR1) (single 0 Di * toL lR2)
    (single 0 Di * toL lR3) (c : R) ci v K KR
  · rw [ths, ths, ths]
    linear_combination (single (0 : V) Di) * hm - (toL lH * toL lh ^ 2) * hDi
  · rw [hlh, toL_lmul, toL_cons, toL_cons, toL_nil, add_zero]
    simp
    rfl
  · rw [wt_apply]; exact hv
  · exact hc
  · exact WtB.of_all w lr (-1) hrw
  · exact WtB.of_all w lG K hGw
  · exact WtB.of_all w lH K hHw
  · exact sR lR1 r1
  · exact sR lR2 r2
  · exact sR lR3 r3
  · exact hK
  · exact hKR

/-- An integer prime to `n` is a unit in `ZMod n`. -/
lemma int_unit (c : ℤ) (n : ℕ) (h : Nat.Coprime c.natAbs n) : ∃ ci : ZMod n, (c : ZMod n) * ci = 1 := by
  have hu := ZMod.coe_mul_inv_eq_one _ h
  rcases Int.natAbs_eq c with hc | hc
  · refine ⟨((c.natAbs : ℕ) : ZMod n)⁻¹, ?_⟩
    have e : (c : ZMod n) = ((c.natAbs : ℕ) : ZMod n) := by
      conv_lhs => rw [hc]
      exact Int.cast_natCast _
    rw [e]; exact hu
  · refine ⟨-((c.natAbs : ℕ) : ZMod n)⁻¹, ?_⟩
    have e : (c : ZMod n) = -((c.natAbs : ℕ) : ZMod n) := by
      conv_lhs => rw [hc]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, neg_mul_neg]; exact hu

/-- The certificate gives `p^s ∣ CT(G^n H)` whenever `p^s ∣ n + 2`, for every prime `p ∤ D c`. -/
theorem ctdiv_of (lG lH : List (V × ℤ)) (cD c : ℤ) (v w : V) (K KR : ℤ)
    (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), c) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hGw : lG.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : lH.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (p s n : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD.natAbs * c.natAbs) (hdvd : p ^ s ∣ n + 2) :
    (p : ℤ) ^ s ∣ ct (toL lG ^ n * toL lH : L ℤ) := by
  have hcop : ∀ a : ℤ, ¬ p ∣ a.natAbs → Nat.Coprime a.natAbs (p ^ s) := fun a ha =>
    Nat.Coprime.pow_right s ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
  have hpD : ¬ p ∣ cD.natAbs := fun h => hpc (Dvd.dvd.mul_right h _)
  have hpc' : ¬ p ∣ c.natAbs := fun h => hpc (Dvd.dvd.mul_left h _)
  obtain ⟨ci, hci⟩ := int_unit c (p ^ s) (hcop c hpc')
  obtain ⟨Di, hDi⟩ := int_unit cD (p ^ s) (hcop cD hpD)
  obtain ⟨X, hX⟩ := cert_R lG lH cD c v w K KR lh lr lR1 lR2 lR3 hid hlh hv hrw hGw hHw hRw hK hKR
    ci Di hci hDi n
  have hz : ((n + 2 : ℕ) : ZMod (p ^ s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hct : ct ((toL lG : L (ZMod (p ^ s))) ^ n * toL lH) =
      ((ct (toL lG ^ n * toL lH : L ℤ) : ℤ) : ZMod (p ^ s)) := by
    rw [← map_toL (Int.castRingHom (ZMod (p ^ s))) lG, ← map_toL (Int.castRingHom (ZMod (p ^ s))) lH,
      ← map_pow, ← map_mul, ct_apply, ct_apply, coeff_mapRingHom]
    rfl
  rw [hct, hz, zero_mul] at hX
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mp hX
  exact_mod_cast this

end A202750

-- ===== ACt =====
/-! From the sum `T(n) = Σ_{k<n} (A k + B) S_k(x)` to constant terms:
`L = (1+a)(1+b)(1+c)(1 + x/(abc))`, `G = L - 1`, `H = (B - A) G - A`;
`S_k(x) = CT(L^k)`, `T(n) = Σ_J C(n, J) (J A α_J + β_J)` with `β_J = CT(G^(J-2) H)`. -/

namespace A202750
open AddMonoidAlgebra Polynomial Finset

/-- `L` as a list. -/
def lL (x : ℤ) : List (V × ℤ) :=
  lmul (lmul (lmul [((0,0,0),1),((1,0,0),1)] [((0,0,0),1),((0,1,0),1)]) [((0,0,0),1),((0,0,1),1)])
    [((0,0,0),1),((-1,-1,-1),x)]

/-- `G = L - 1`. -/
def lG (x : ℤ) : List (V × ℤ) := lL x ++ [((0,0,0),-1)]

/-- `H = (B - A) G - A`. -/
def lH (x A B : ℤ) : List (V × ℤ) := lmul [((0,0,0), B - A)] (lG x) ++ [((0,0,0), -A)]

/-- The coefficient at `m` as an additive map. -/
noncomputable def cfm (m : V) : L ℤ →+ ℤ where
  toFun f := f.coeff m
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cfm_single (m m' : V) (r : ℤ) : cfm m (single m' r) = if m' = m then r else 0 := coeff_sgl m' m r

lemma toL_two (e : V) (a : ℤ) : (toL [((0,0,0),1),(e,a)] : L ℤ) = single e a + 1 := by
  rw [toL_cons, toL_cons, toL_nil, one_def]
  simp only [Int.cast_id, Prod.mk_zero_zero, add_zero]
  rw [add_comm]

lemma pow_binom (e : V) (a : ℤ) (k : ℕ) :
    (single e a + 1 : L ℤ) ^ k = ∑ u ∈ range (k + 1), single (u • e) (a ^ u * (k.choose u : ℤ)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro u _
  rw [one_pow, mul_one, single_pow, natCast_def, single_mul_single, add_zero]

lemma L_eq (x : ℤ) : (toL (lL x) : L ℤ) = (single (1,0,0) 1 + 1) * (single (0,1,0) 1 + 1) *
    (single (0,0,1) 1 + 1) * (single (-1,-1,-1) x + 1) := by
  rw [lL, toL_lmul, toL_lmul, toL_lmul, toL_two, toL_two, toL_two, toL_two]

lemma nsmul_e1 (u : ℕ) : u • ((1,0,0) : V) = ((u : ℤ), 0, 0) := by simp [Prod.smul_mk]
lemma nsmul_e2 (u : ℕ) : u • ((0,1,0) : V) = (0, (u : ℤ), 0) := by simp [Prod.smul_mk]
lemma nsmul_e3 (u : ℕ) : u • ((0,0,1) : V) = (0, 0, (u : ℤ)) := by simp [Prod.smul_mk]
lemma nsmul_m (u : ℕ) : u • ((-1,-1,-1) : V) = (-(u : ℤ), -(u : ℤ), -(u : ℤ)) := by simp [Prod.smul_mk]

/-- `CT(L^k) = S_k(x)`. -/
theorem ct_L_pow (x : ℤ) (k : ℕ) : ct ((toL (lL x) : L ℤ) ^ k) = OMA.S_oeis_a202750.row x k := by
  rw [L_eq, mul_pow, mul_pow, mul_pow, pow_binom, pow_binom, pow_binom, pow_binom, Finset.mul_sum, map_sum]
  unfold OMA.S_oeis_a202750.row
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ct_apply, coeff_mul_single_apply, nsmul_m, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, single_mul_single, nsmul_e1, nsmul_e2, nsmul_e3]
  have hc : ∀ f : L ℤ, f.coeff ((0 : V) + -(-(j : ℤ), -(j : ℤ), -(j : ℤ))) = cfm ((j : ℤ), (j : ℤ), (j : ℤ)) f := by
    intro f; simp only [zero_add, Prod.neg_mk, neg_neg]; rfl
  rw [hc, map_sum]
  simp only [map_sum, cfm_single]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp only [Prod.mk_add_mk, add_zero, zero_add, if_true]
        ring
      · intro w _ hw
        rw [if_neg]
        intro h
        apply hw
        simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
        tauto
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      intro h
      apply hv
      simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
      tauto
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro h
    apply hu
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
    tauto
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h

lemma G_eq (x : ℤ) : (toL (lG x) : L ℤ) + 1 = toL (lL x) := by
  rw [lG, toL_append, toL_cons, toL_nil, add_zero, one_def]
  simp only [Int.cast_id, Prod.mk_zero_zero]
  rw [add_assoc, ← single_add]
  simp

lemma H_eq (x A B : ℤ) : (toL (lH x A B) : L ℤ) = ((B - A : ℤ) : L ℤ) * toL (lG x) + ((-A : ℤ) : L ℤ) := by
  rw [lH, toL_append, toL_lmul, toL_cons, toL_cons, toL_nil, intCast_def, intCast_def]
  simp only [Prod.mk_zero_zero, add_zero, Int.cast_id]

/-! The binomial reduction -/

noncomputable def Sp (n : ℕ) : ℤ[X] := ∑ k ∈ range n, (X + 1) ^ k

noncomputable def Qp (n : ℕ) : ℤ[X] := ∑ i ∈ range n, C (n.choose (i+1) : ℤ) * X ^ i

noncomputable def Fp (A B : ℕ) (n : ℕ) : ℤ[X] := ∑ k ∈ range n, C (((A * k + B : ℕ) : ℤ)) * (X + 1) ^ k

lemma Sp_eq_Qp (n : ℕ) : Sp n = Qp n := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  have h1 : X * Sp n = (X + 1) ^ n - 1 := by
    have := geom_sum_mul (X + 1 : ℤ[X]) n
    rw [add_sub_cancel_right] at this
    rw [Sp, mul_comm X, this]
  have h2 : X * Qp n = (X + 1) ^ n - 1 := by
    rw [add_pow, Finset.sum_range_succ', Qp, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow,
      add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_natCast]
    ring
  rw [h1, h2]

lemma Fp_eq (A B n : ℕ) : Fp A B n = C (A : ℤ) * (X + 1) * derivative (Sp n) + C (B : ℤ) * Sp n := by
  rw [Fp, Sp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hd : derivative ((X + 1 : ℤ[X]) ^ k) = C (k : ℤ) * (X + 1) ^ (k - 1) := by
    have := derivative_X_add_C_pow (R := ℤ) 1 k
    rw [map_one] at this
    rw [this]
  rw [hd]
  have hk : (X + 1) * (C (k : ℤ) * (X + 1) ^ (k - 1)) = C (k : ℤ) * (X + 1 : ℤ[X]) ^ k := by
    rcases k with _ | k
    · simp
    · rw [show k + 1 - 1 = k by omega, pow_succ]; ring
  have hc : C (((A * k + B : ℕ) : ℤ)) = C (A : ℤ) * C (k : ℤ) + C (B : ℤ) := by
    push_cast; simp only [map_add, map_mul]
  rw [hc]
  linear_combination (-C (A : ℤ)) * hk

lemma Fp_formula (A B n : ℕ) : Fp A B n = ∑ i ∈ range n, C (n.choose (i+1) : ℤ) *
    (C ((A : ℤ) * i + B) * X ^ i + C ((A : ℤ) * i) * X ^ (i - 1)) := by
  rw [Fp_eq, Sp_eq_Qp, Qp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul, derivative_X_pow]
  have hk : X * (C (i : ℤ) * X ^ (i - 1)) = C (i : ℤ) * (X : ℤ[X]) ^ i := by
    rcases i with _ | i
    · simp
    · rw [show i + 1 - 1 = i by omega, pow_succ]; ring
  have e1 : C ((A : ℤ) * i + B) = C (A : ℤ) * C (i : ℤ) + C (B : ℤ) := by simp only [map_add, map_mul]
  have e2 : C ((A : ℤ) * i) = C (A : ℤ) * C (i : ℤ) := by simp only [map_mul]
  rw [e1, e2]
  linear_combination (C (A : ℤ) * C (n.choose (i+1) : ℤ)) * hk

/-- `ψ(f) = CT(f(G))`. -/
noncomputable def ψ (x : ℤ) (f : ℤ[X]) : ℤ := ct (aeval (toL (lG x) : L ℤ) f)

lemma ct_intCast_mul (a : ℤ) (f : L ℤ) : ct ((a : L ℤ) * f) = a * ct f := by
  rw [ct_apply, ct_apply, intCast_def, coeff_single_mul_apply]
  simp

lemma ψ_C_mul (x a : ℤ) (f : ℤ[X]) : ψ x (C a * f) = a * ψ x f := by
  rw [ψ, ψ, map_mul, aeval_C, eq_intCast, ct_intCast_mul]

lemma ψ_sum (x : ℤ) (s : Finset ℕ) (f : ℕ → ℤ[X]) : ψ x (∑ i ∈ s, f i) = ∑ i ∈ s, ψ x (f i) := by
  rw [ψ, map_sum, map_sum]; rfl

lemma ψ_add (x : ℤ) (f g : ℤ[X]) : ψ x (f + g) = ψ x f + ψ x g := by
  rw [ψ, ψ, ψ, map_add, map_add]

lemma ψ_L (x : ℤ) (k : ℕ) : ψ x ((X + 1) ^ k) = OMA.S_oeis_a202750.row x k := by
  rw [ψ, map_pow, map_add, aeval_X, map_one, G_eq, ct_L_pow]

/-- Divisibility of one term `C(n, j) (j a - b)`, `j = i + 1`. -/
lemma term_dvd (p r n i : ℕ) (hp : p.Prime) (hn : p ^ r ∣ n) (hi : i < n) (a b : ℤ)
    (hB : ∀ s : ℕ, p ^ s ∣ i + 1 → (p : ℤ) ^ s ∣ b) :
    (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * a - b) := by
  obtain ⟨e, t, hpt, hjt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i + 1) (by omega) p hp.ne_one
  have hjn : (i + 1) * n.choose (i+1) = n * (n - 1).choose i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, Nat.add_one_mul_choose_eq m i]
    ring
  have h1 : p ^ r ∣ (i + 1) * n.choose (i+1) := by rw [hjn]; exact Dvd.dvd.mul_right hn _
  have h2 : p ^ r ∣ p ^ e * n.choose (i+1) := by
    have hc : Nat.Coprime (p ^ r) t := Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt)
    have h3 : p ^ r ∣ (p ^ e * n.choose (i+1)) * t := by
      have : (p ^ e * n.choose (i+1)) * t = (p ^ e * t) * n.choose (i+1) := by ring
      rw [this, ← hjt]; exact h1
    exact (Nat.Coprime.dvd_mul_right hc).mp h3
  have hBe := hB e (by rw [hjt]; exact Dvd.intro _ rfl)
  have h1' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * (i + 1 : ℕ) := by
    have := Int.natCast_dvd_natCast.mpr h1
    push_cast at this ⊢
    rw [mul_comm]; exact this
  have h2' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * b := by
    have := Int.natCast_dvd_natCast.mpr h2
    push_cast at this
    obtain ⟨q, hq⟩ := hBe
    rw [hq, show (n.choose (i+1) : ℤ) * ((p : ℤ) ^ e * q) = ((p : ℤ) ^ e * (n.choose (i+1) : ℤ)) * q by ring]
    exact Dvd.dvd.mul_right this q
  rw [mul_sub, show (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * a) = (n.choose (i+1) : ℤ) * (i + 1 : ℕ) * a by ring]
  exact dvd_sub (Dvd.dvd.mul_right h1' a) h2'

/-- The local statement at a prime `p` from the divisibility of the constant terms `β_J`. -/
theorem local_of_ctdiv (x : ℤ) (A B p : ℕ) (hp : p.Prime)
    (hct : ∀ s m : ℕ, p ^ s ∣ m + 2 → (p : ℤ) ^ s ∣ ct (toL (lG x) ^ m * toL (lH x A B) : L ℤ)) :
    ∀ n r : ℕ, p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
      ((A * k + B : ℕ) : ℤ) * OMA.S_oeis_a202750.row x k := by
  intro n r hn
  have hsum : ∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * OMA.S_oeis_a202750.row x k = ψ x (Fp A B n) := by
    rw [Fp, ψ_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ψ_C_mul, ψ_L]
  rw [hsum, Fp_formula, ψ_sum]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [ψ_C_mul, ψ_add, ψ_C_mul, ψ_C_mul]
  have hcm : ∀ m, ψ x (X ^ m) = ct ((toL (lG x) : L ℤ) ^ m) := fun m => by rw [ψ, map_pow, aeval_X]
  rcases i with _ | i
  · -- J = 1: the term is n B CT(1)
    have h0 : (p : ℤ) ^ r ∣ (n : ℤ) := by exact_mod_cast hn
    rw [Nat.zero_add, Nat.choose_one_right]
    exact Dvd.dvd.mul_right h0 _
  · -- J = i + 2
    have hB : ∀ s : ℕ, p ^ s ∣ (i + 1) + 1 →
        (p : ℤ) ^ s ∣ -(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i)) := by
      intro s hs
      have h := hct s i hs
      have e : (toL (lG x) : L ℤ) ^ i * toL (lH x A B) =
          (((B : ℤ) - A : ℤ) : L ℤ) * toL (lG x) ^ (i+1) + ((-(A : ℤ) : ℤ) : L ℤ) * toL (lG x) ^ i := by
        rw [H_eq]; ring
      rw [e, map_add, ct_intCast_mul, ct_intCast_mul] at h
      rw [hcm, hcm, dvd_neg]; exact h
    have := term_dvd p r n (i+1) hp hn hi' ((A : ℤ) * (ψ x (X ^ (i+1)) + ψ x (X ^ i)))
      (-(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i))) hB
    rw [show i + 1 - 1 = i by omega]
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by rw [← hq]; push_cast; ring⟩

/-- A prime not dividing `x` does not divide a number all of whose primes divide `x`. -/
lemma not_dvd_bad (x : ℤ) (p N E : ℕ) (hp : p.Prime) (hpx : ¬ (p : ℤ) ∣ x) (hN : N ∣ x.natAbs ^ E) :
    ¬ p ∣ N := fun h => hpx (Int.natCast_dvd.2 (hp.dvd_of_dvd_pow (h.trans hN)))

/-- One data entry: bits 0..14 exponent (x+10) + 32 (y+10) + 1024 (z+10), then the zigzag coefficient. -/
def decE (e : ℕ) : V × ℤ :=
  ((((e % 32 : ℕ) : ℤ) - 10, (((e / 32) % 32 : ℕ) : ℤ) - 10, (((e / 1024) % 32 : ℕ) : ℤ) - 10),
    if (e / 32768) % 2 = 0 then (((e / 32768) / 2 : ℕ) : ℤ) else -((((e / 32768) / 2 : ℕ) : ℤ) + 1))

/-- `k` entries of `w` bits each, lowest first. -/
def dec (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE (N % 2 ^ w) :: dec w k (N / 2 ^ w)

end A202750

-- ===== AData_x196 =====
/-! Row x = 196 (A = 120, B = 109): certificate data generated by gen/gen_row.py from cert_x196.json.
`D = 1000` ({2: 3, 5: 3}), corner (6, 0, 0) with weight (1, -1, 0) and coefficient -5488; lists encoded as natural
numbers (`dec`, 425 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def cD_x196 : ℤ := 1000

def lr_x196 : List (V × ℤ) := dec 425 45 10952017290747906560960716579261297574246718728289791689376224427680870808347107043692179265832628405144963185185097045204639086748296806143615190047562527809817490018043704335681644898815311232828019175937370548353557004268682338007360244300802070663215238265301229553027635861294673791773695715591837407866473131702338558407219370763985568898838971931272349821301120342001256406048559165485608475135622772747088191587280457331930802445925859548194911240400712832324216346532083339466012965886879775332990693823153985726482781558965319089123638676972175913458001022717998212131252921410727873317844905259616984840761117528927641238105644399130631787929782345020000925298147194676677159429912226612098319414361324122626938873710436997601523381892525318727360775027923978413679348414343744432252338981828414643368968608957345214227208355846158794148805184933151452381245720735885304711130787682762381025208522593468093030146474507114032891585699904291151942339669567563926837990865336659395447432546084249339000662300518482507667110620262128350055351700252968362814823768296840664560415056966266076974008078601847065503703400903622903107873896675258972857304947610257062471065898503599016965155958805719108802310559524089946738782626320720665980085344694600129352614913638677848099455556481388235593503409879254065269661424068725560734811028010358847059955382952452629376495739617766371682088012801057561132978619875639123535561087697172426873081142671425026331892210082618459883359597995288136347422271392468069527066447683336338335560050480488132043979991299463383936455237411386785885956596233883953550323957343042753512012929546572465117919231283853644051743491062263307944788885357185206485974198522371309442335006807987358556530848714042202068017479871333785425219679600536036409268391255415068125103043851125285898508614427396902028532047129172693816990183445862991954144087950392863100285545853247067977466649477961596938654893482462696540856976099780533179501950059245898041667019848788907588868468965902924586713403009900897805934667373004567607112403603149304314871899928095866882023828706112787730581888209743420901344199101538203723990610821325930322194836589222188467490155935596737530117349578533467272973974318077974715784355211632050138306317603311136466273168921179166860677574965094000986182422173198733800667191927876001109755598719184531979086885131993817101853418063787220880789998413722502251875097864986426738903355903965527949799317599834891889459518695231264232123558825144725797510286010225531274848837002677593880749931132356875965466544304370905309661902802880436385084415995123929362905578594769369072293532589866930799685926712849107513408502375285568236330816817805847646649260968143824011088676787705232448458833988790517649528220213208579957782667212608723533697396713724007492906765838373109706326190173155301941283142694425948634591323433313652072447334999659543982836535164514171933554762065882046121362360777139043796547310405878120231435044731153607380606122885278203752975741854572636039767032667399019990335997099223108885285610049248887938127286346001722070841749945209641385845115791370530641449629654204865645215992273711767489922009568408189947667746132208829069253696906434709297439164582628027632240192476192438800433157446853105753819282155929536222594417520259220492776122336748481935503026859383757834941461439996196131730489995350576246471551929390909846091031196081131089731485985481257166487398461967841043275780618857505300899048446285362741177080949615674724243694691902877027956820547551423682582282053146671261911622594640664192097974395783788047610281137829330157212975258263504008423618937606689683053051765137205355961132070422204025735238075729461489104471109996443211488848638941453286500815596507139662435383127575641947528421511010429193719620138451721419165989053461921049309484153404541757217045587457426658634517298942943413727689049239040398681876761919897063397340631066853836587632436226903555919912935080696465959690558061885530795829973547772917255866344101375708881309310076855812984935618676591976816158973721923205506054593203364702928696137086655807039957758170838138422456479861207108985083483102442050892883079462447184330351726119742590565169179894090449987227542564887370322368939655260526070330706464274388203124845582671063384916762869766872249391531033111077059787036990020232125163875743186825281787905313649243825371202223213484389844152918158033701925178696791191991999827647727759016775095045719699288173779082331616484137384329309511513981982544850030940655893702311745894368035538660979383454023818035709831722787654590331640051410904200156161562747298148034790216093089157352963371825634530961710738920511863620803711471777322245014380844220145727261877243179674532366157241378892504423906736417239719102271292902005728251201959249698013475175868057156392382160520854552693882296693204279309848370112251859563822365124654777301713840698980279748390754296446632269871443357010763479394570478086705663187284238351374015855884798021630637733484269134684390159167786977236106250427979562628827717037671670501625270454073321683127045327055704542223480668113372606401702656758665544754521828871298036169516270593522026148370464827074752322571738713689484658768669902918663943460733367619388489988396093994865988187791478940415253122415034091811704301553006248599967092974677970644084761557158437799579830700650818409747748768043607986937180261276966443710040127158045722989858576969023844101111623808799273696376911223895125503875928763322368809183370995519246328559308548541401697708570328658463419982891899333361093012542921816362541482846545321634116

def lh_x196 : List (V × ℤ) := lmul [((6,0,0), 1)] (((0,0,0), -5488) :: lr_x196)

def lR1_x196 : List (V × ℤ) := dec 425 190 5807043200841865824644678505180685504802168534077553115266976481777788032038735006451118971026775320845804462133202267448343898540056242734391495597113183753404285392298276592525863888228847160773283302457932217782264104978374618436201744516125152567013771351421433086937891815021265828033252771944811521973110777262064954110190899553576771204567929569020214344641332136742033217346530044691678641486678125818180679380062032260372454035523386006924760286688296971446645677008918964192712024872168109834067864242860211443867685983700824806390633268961270684741371743610034077807707731999403249604152432264928721077091982169017146484147572979192814772659228894629686104678511512200090394721972847014110449281061463390975808729500909186782769319117010394699043126429190191634349074852357000376367307753090014110792843756577248321872678663069884478006654080888491779096739996549306338813878730704911915022661430164753767639538827104265562923589852324967815375665935991645206072179618629508535134799649557919238373778144517211474627561270980520153828800928613375242000862955671524201906263813388150536011068865017496441614344711648773480923353124212803059593172793222376649427957114194212807779166936664050495508006504840940880574709157161031935511533222507769747945404522509436822616170857084709987690785131617748376371170852013352969421978604682226065257345453193222663706062852190772532441277953510957364328941852287038334423305616171273667438236603916144495485980762081391386323793468876631540239742212984289555809479346396800349407816283578233688673732686923977775317596998557060732642054006683597957004665416187441388958745700519981338115124247568638429215890446139486843046755145678273364253277327180335929177139868928305731310546920753770579640614037386876896548403231803537504968704096007754364388515226485992231861802887949562738506163003772333535054865570348684851771138779465265212612061491164106746972007775862903521644867803678537943607024871444168618539209766469598483986872596632363324103584605957900542053207514245631270388784288417684846608719268555823496461611927812928300294226573504854883495410963537598019195452026101364341360982066259537885335972053575286699514672532668772063983605844128552615034016785105613771931451232787601474780015700758790002882034493179159546140910117874155979515708086628163603676414748163232681500616875314696941170168415031786064058192716513204476862474170543340707182215443738877521474106221672197894439507699707129603123291010465682613700341944742038674680342638203584604990264082660894779077341554462196122351488622563224802611038722886576847785666617227430485295396595995478968354244901332603658523765040685717039218697208861778976226001165076372718557351566787987032445534135190006036617028468403798516845761654469694229618489494545706785672782529554817716337189248869783717137545839862689662340184963943464607013633581665923569762060286706166093742604948294228801109404640934945692166018965521847636441332770869179984613346323821346753308782241062354609176040574678279336930385665711974529621407350476216845331567689732976273218947164103170408388084758863566435234168837736770301939873558199478869783786927525082608677658408303620814358943084421173002090814782519013497253223538112054022483720565675023269212040606670803218487529084679214855612950805682929840228708281702530182456300310054729829134626108632638656703923373297627167157730580101868927353403616516741331950504747773354249499091115878458796808041375291137927773908595228479822944689349375376107374715388724963671651358616109463673185781219575002742848675325411951062741410186297528418940240981975285352775512870098442555627650848535832314330248398124411447098359827378080762131995810194050299870420383982883356147197905939021205130454530086698779320010708612333313594546390550122036569828720515610554266784136187994991867900793085328419798619234123097621492221795657573960701446330197773859391034201796677429779031168150309960914075874736327736713967611543395657938339881690404004338076993945151925737037164917719301365190599352830736499016841524751339648850112138381384284295960622773282115371165974240803882528018601481607503576091210664177018873018920427604653955163982761202035194259572111770633724966353172964005991057834208769122364822254222545951353062372572307407343868158160477166995497197379025889883974632881719506520321143312015687934475802405318515997972621277140229282395701812166356257192978384802940339107311172813362054549855139772523370603801256841217543890505654147621059676624751884440612280782775806049800394241410742278992881365720229344949690493032887229274123121036456816550635744469811989212472474199597501898422450007360286148653703236311548346467052009973315853700461435113512752621635688803026711216533063431355832260525928893954895910313568935719986552207045028061802176631909127877858606511666688413795120080949363332711134759480965834885964476537031956699028310638125006815117893169962999969847189722945568332221625761441094153305878599332982343514636376356373868763353332979887803431780044482696566473208934728039930724004516376769318692006197215976319865919160807266315818104330719374639258978390966002999375005471062157799562725344146869536190454043375914147695069572072446629204892987150760763040057370714206551008719448580006864160183006337309865834057045297604946646567846821702781227265951831061782985581460911424980354901072398541796206041668403111181354777725102044243886271687666549013437263924060009510709523128619885511166539460755469317140610150680709871377662279184768158233276768822105963221932948518937921768133748782695662615052282696092733053113871516725421808361534008651535531290112624166793539784003527429938510156839342376742937637689982933089432776441356888566564193507109084289838894275501209301335975908183001816671539107756689363096225147262347166755637547171519553871726455379865388258379748980133567187724078469193285052788076682854494123169615816204624192253916283206179384355160213490500950052265278366443673456018339591996333996558512873094098000929137496530187079866800088820022661285657996185306855887982980858649818773542400054390998781993522708856487250450779057291723987009781279325391049577561284710790369108178806105966670291166037286640066742789339428816224572738241558619063209197973178702191353004242668167104677823642320655211753540750422851602027179461115720976141647793472819495762793153170602722956030945215074711535987894954220269063382606141037197847237464702167480973942846806233015482726562514347891136073912604663469653966380093239606907964338010739553333526472562920261256299183067146947723838282250679209069030335490068068940006950327921144949430541794406990467655945989592756789327106126423579273637900994436650813183453530794817615158906322702343536480503797953031810324859799582925641964995665722831389776607990784659347135724745758924227306758334628921691807651552639001135230963877262770168280328400623892080710739953527036057280019936503361658130045220868053428313280606259199065592591782888665750326235317541865727870794477769418858567960420286609168219302584395476327438231359535015755187607449932222689511109661325480085306628206469288646890630780874815046830133061292347017846809318999855758345294857735636365005770650205553080219068838584896720287756313160031056084630875861219892629160926679356305197401107397452060048868586446478509572360898307848529786537254288517586947967188256950856620717630232648630900401038163175366052165965384215896269982232018842154137586604576542136064119805486773308519471389863791718259441360677428022863424869481025117010309191919085783901022163459967089231213341226439193181883019037338162563646796220572744263208811970455738011954273572076854085694066014601376751101617795380917417958431220844413663767349361497421123287486574763145000732627264038696159478714354003794857189744613902744700796641862604810133735784043396827621944329732766870442761077816840673190779477826414405999615425227753993741843831477374066392661722139829299596822810439666877429420573414191942407430273055825471761975942355675776763491133557987007630440126906756917054813376477674964286889695292514662170345587833143347867235926156385340326299105989822741066800488089266932645031229812641163349327406508765485898534895244578937539306193419040328082697028115125165742905575420235520759192791617456155488016379086588119166592199399116956854820539501876703234100038154564129250422938860208888197758187726655300970579261581466879565725301486222104162074365196994064448366859653929129198321371004487621512198812287165652982438254258189779469525897092618078323947472404877926476675691491972582519355175883699580602840025100203486221910534605275384370403764397437469238534530217231627547547848146759727382200480761999962181123640841395714833563454309102165549798853632311877442284392359515720155685818112843179825412792312645846638325514928595676674508622586314800849826086132389074730734004331579826908923793156309311104672748014253167198937596391160621897646364971787071630719575352889517474082406593019682466521558082408952727153139310703255943145825575273624668369685644551264041081850241367170051306556935953394166909482283317805427657588197926036096900155213349316478113847276395491704439564213454335463953497081495576324084563614464398655073226833295068969126659346078416239207779211575521221120197662355711046548875429990362365183828805684901995406029233437931634010420084396781186330562834563707311983302461945058588086926416124836319500687801870078128302061115800642604030767341050241937886646394523024694561395264892019022651819347475606588170801489929508384343217120043661972349144394351300365043017425646629603607771646288615509212595996418018501969571212188471371072194998128371594719442326588898856016142628142224158309739864080431908643748343015380817505684924350214259750349980029254953656562705353442111234970593445697422817738132231714484622527574734896782970100059827695486579173137138892344969676285481528206335839767312522994974194402599534886088335752044674483668662023811747323746058909465014390572816193979745291342055109987263571517018475077129667073372154404438752109545235236274716817715176934885283100966957078717249213467792764730617597044566032509825015990270306039488040336850887480817304491545946559494926107333178474712395298989832291871693287694289671594603581783651549488722974750159381639186057725812575110265821182220910680636612144555544016272486400400609148164101494710300148426155869232068592726264731598123169296554090080637605740647206847624599695112504734542380241196308724196854478355261143956486599466155002777030031998771083812060025467755121110124352734827527540001418157641498273424269936581037695924360882466435505242621488653185968006950102489431879006434091287984336903190594805781251686981144347409536213915868787850352157271767780157476536376426408772210149249798006543332717157537654719953168052717387712134919216412739620414878289715717007730850061584026298176406114284177654907976677127253312438169224059724869964495016899910683011612298773987723328877000360904096465494726072182487231550064621509329336648274837603115336912515175061774692339854909544163527331328187390285575672334897305033324769897828442283711222924674048995938130772738341638337986659037753139605361691977549826827445500376893886103916696244564615521416414230748607783062471293422371710545149504049508678975407863661499077102884984189716202475973666542885899418335459360579474093354178004925548040657758847822788955326122480371112806215680309905021061186712889184749992077152380045847481009831233835294611178658780174317437506887069358939591847167786685158015570028248271611044972707173120522693937301604132247664658653793217088099234388424017505829719015694121478492575705117833362204392833100923304290804190773705089303065283153180243192811847180804548382214959774363012063374998222761033900386880482568224480408959145198775466232217581008334839831084151557071739993800862070729214027909418417289414771731213725210459425592780185760496106830779877452687179677849601099141563287392746849344264865962373648329694232617481604094463109834005991715393125681139969942313454906614011594380527403132899563115394733292865419531138019651712348248602061222809914357671566268430743200870436613403488755063541434379483463364663299669505003031178203736885735144807319815672581410732792053079686756262346238785672370410286609361847087326016094631864012473681676713562258917377966929163332271346580614955241271698739464480164477086890065505631135939507658440777908072319180240783099212985141715092529533983604593067642735701535340128861467471160712182718358434889703414317383210888573430835717811526387995126964423922449384808454583587467986547927759506633052141246861231479782393266916578227436009960504911929142415963313159238219964066833878175965863771562382118644474059461301174189504120646181123974989050576586148867176561689819710674358175714515044889861628981396934986385602256913415945114923644534322439246641692432720945963434427510695817407772055883325728222481525171896213681324884017891819975046377730520170902870483541135829255424963358601573526488738935956078210122114272265477210440181305747219697562553249480632540353454590186527607437226910107179712402884791983840012096476839464017760084711527658721116407586380525851057858334748840740394692116286298855733758272346365679812882141666796927404239273646718451673291412734040841537865212037410495583280848234576528691548679922541317345088372188239574002359723265260109327157988165872124081853514659582634103104533953458606628600657542434578494509366058533956449463084971630284659963617450199717367408544043260065340343351142592104204373869613698347327012988529498420377417553708177084170341971212011100978376221728741186653594204777891679078695215404151752284376851924603604290337944565738130502283537494157346111661933428665207774749931718186601270485931329336949423832146711754704963892460892277257832155778551374993949676637375289505595376253903264459169619391045664990752225146230849287433605817837113431039849893855395182500853138012600501382384119945866506613074585574265540837733899494548833398521569011690776397945246844841305203655408135960087311629519056283178189274561921157358291031091382033346667151118521526300493968491383787219469100744179448285309004197084187409098028253078051147901646975102861964539016224310471103284016260600126105141030611811181637574661597923168993241754968012681325837464071082266865628544166341113494738833732826406489723814956534159624102962375718230853840063137999740341259659508036778859456210986670738302751130179796624256582829112148504775438428914056718348042299090837426021323606563031834750495679980874132299232317463993149118671630567963407909024671178564368147650403879270427242340601271145859851492303372829130503963399213913038534310714256165776808811268580172447572291454150806762195571089744715099023160642111171474064421571695341835497597598734890072335720818524792947252532296968054015321075516275338448146020641456856875273387064850561288171353489602061611868377123963122509136085887941925414045315261315149107501836134937035967741654366335094317811097724397708576153010100535129285580742164816948993388021093290964418485334404156100675962790539392393991621440309448758253156716412832698594226727784809805060543348847681025286617370760145575864491883124097059034218086535973680202069571074133630044391364818605586013400863907211996626750012696273557099697114840509191339657499322163447634094623532513177816843955895835015466393674418887777966871993041156621314390709679962239856174413994713416661981496429571046898873082148840207051805159327402083079309975483591941226683766091216318831144886599138488439899708367787803300135134949880945879571751455369342406846618183222643643862465502734668688875786105214538910673038271693154613150510684218173646361313609508154226978997803121996063540667068298941981283411247563734065598775680347096533289005539245585671984912729489900746532768550146349338352565172487133899829738941189649967432952823131630068032005168542000271534992063715814587775057430925129287003559177877218464223476975416242793174712445325450570175188846260316987485332028562409409311580847823320607589358773810846807196166235358676205812839294897050344277481404645073332651858203447391323346744869236369479520258641891194256820864405719338860721918718922733822809336627044956226095842105027560533138664715817066424447563184466200555798726250725857057460223126261219092076713907564415707104950844799261269710755249527078081581314003779855836445284430172657911695099149921925678183391313933985673244133126003114030477771489742333442736418183546528054353553784978051285173769251721560286605875260107973667149075764025350654196283110831899153312079252230522628206838729927279391995731751676707933956080244240909017116227217901023153500628490252947985777333108710721173974959316533138700432907820941459431250591190017187748538316621060333275377434134915763651127148865072636012796125864239443295112308673405369292321154691394250739256528672699523590244634028329835756228675131999884304740777470701273991499487767105719375470899323592667368170048647067408261938163960749795595697620999741253886302470448869250320226684233127035655494729124586072993043781305856684155866123187132514162136259343758486682669978177180883102577615579138977411948532430728197807889464421546434626375315228624214354142662129692299619348034342761585814240781267822784258836786451627380485893788346308813642227731514646246479023642797742725402995154267375539808263643901248087670723599009518346122956174764662677924118191123231655758774701681691167386979849419940008023464604209879922705522838648234309553032083843105776240816751559166422253606269796805504800996445440648208193508148589691970262594520496868749140747007893861562558970423920367253402783989015831941108727952275676293675716475189100107930980258168170724233721548398640834699080011788373381469955838149891606857077307878054365219103004030839467555497037495778245758008001548984450618229931394081440981483336985037662162596457165446195604852696393680063235805060107645147049336930219979969630211464311990295419201678224810773844258408541146001215739290967613440539073020485611066512468115531669097403505774054395156265804162623163302884661105397549606622433667117396474799768291849702277730249999536750722315243186282804422852585350627017269419729950611613146306088868178203492682784710109383801547755437559464050400763422240794734063501316863012058969253612416985407348957455041922778788074890588001763612093197858693869357395204613160063434152012167830043485925366203562296327566856781104667079431423810623353651629975464673324598034809085659367191615953450649333265303829940420299773941574940819750964721106574778514994296764177115498431793841847985205171068332715420382790842786876850120853551312556121396726799326258909283400335872955981579494682500107822341136142607639051044936653863690807518867119555727283695115075477277138999983832623852419967266867013454278358141199432710092017735691885970686826321150407791119245109181508222599458449285870589742594363916686504527418649073228664437422146334284766858330178947853142695581276729890387825791119273514506199263112442138782213445899493625386257132031335369474212962959299263572893864996637882318670841516197196434672569899729098756546056665601817682909225518862548414470731297892759687552721433117148837034848444865470420687593265413719638604656366457721733204395285166522230466491875360992418907248060974626074822234809124300109185034733191443939235951305769528326740284939029445632051013660387215802108371577246893960783419501336396955400636468259571343728485406934363620819973950332949420603963651025455055460433318216599729552864707669474937657634401166334143445897179814820462545050817164885243654303558216539429706204304820094648511511810031439511193738413898229411021388290981399704231346140785023789541153720774292088775407440202335150948526894276806580528609309859428142441103688670580162607976872921037592974053848564993318022088865078170238811976848023790514145378501583726731357422054468029165646281804529868005290742313457208803786705436981757185672811798981557621071860625899163068690818985406642031265501794657857186425045808000984313681942330117740994765093524004255649871589274030276434968345802472500281587108322209120137616483291503129733479653586263858784784730782543658357997062051377772299132948869499527198045663766985944404525979215832713544762157326428135313542151795179340052554830716242607226142120655578474560693162608404272381975512432982112644757852935648549836393116315960574391973201908556681355345108567351244734820686004041358711837037375059129608154275783874195138823342004157107858329485411099502294745601263179942059164099057311759158466804994929709774278013998772757082464672516314964181784691314763412259724307631090866931599848492196228942019287592112815823044749552297267857672806578784215469497693142395081659103405311617011706447787589751079843419920168156479319223985216238155751222840762622269485503327890685127150425020548555223974568555050661165336874362010594272845240901120239442159646609748652167754028301279921433852435727782095538485607769616293075006807113046490740099683757327911524545052750380055249779458220072367872013554662282793000466843250530695816822766492739521884332851516689300829393402161584239253022156984653042142536036958601174995789428624273253416822015220353478634751221034674470580324405809062528723981739855035133313312169794901305247469277029393346216338522418722334485785637123939519465668686560795900298719588416599137827061352773513744928660666971516639288144421082972735494838620941280062809085689957093077604462572663795307743082539567625844760849942183764531662583288757856580212476304459967387053839139966879241504799868704236572106315123079313036775435118233054112714830536580454192143788461674542010021761430229093906913594084210242616699945218841245474673040713685657938975346464309114293704730484215800515784942216706399053313999686206603657054744018615949566082599611264513351026565386841775767475684850641949175342902823115845590789179760784175922415453324287644222335294120096931384275772039215424488927302413483538486405994433436538940881654622998557645734102216565407411694712478670780265350142148499339535240621896245761771351886315523535823279361948370979187952155534969946702380199520203264565546187908098343533900287699497071210436331384385246823221693518983697794607602093919306088882037018344433072088150774812174846548035298487929043837394241693697620585069098078147326771622299096647794244167621224213696598003009632097146085945892652901019111570207653329988862998190954743735477567713804379288190003952606863870301996036420805519613556996117958090156584569323719571815301069380934929915659787169263971746443889148969484603329164154253177882353959912674513807080053197840227424886179645214143966736328863430779710443171881627005679960933526889062473850014666497608854277786083167416995343605381710748630919146980754446014257159559461214357951602046114835854711544272955915786407297381366638158051060855136496524254104235076932225584800226008938115176403459673213278250634165824382049037355866912459013192914075840148005644702376809175114944267514602716012949527361828703641821074045669991884720399928344579648829361773357646622437278741624493158516969558383534080372418324565880559930325457739612607119759413491713594064193932715409908013346532904170346018413004367897456306970738580642154329794384053309222662847929727068107979683067941781773024242455604768071660928335239562112892175564283240948104832089221164814442991546015342497879259441145295614316488130318315189283466991352550971912429267205398074130966684504975603207677868807437543589327481860827638299061322556616903375259660980390786618951941150961047274062024378605557602307190350706653512548368263112519598985651019161860337498537856925292997934076033116972535504956135770653972532386034163124855581087900371066127882498847688914946378821032038297863718911410945267517082957214428806917492859585033177754128135878818782958604771878790391809890969270111995231941789327312569079058590608338625708480262495164942734086031925363760917911528426695316650735355770396159464077259459878796959482183750370388400388832442194075105953259224903669239833111016663132872375936214860817391157697226745129

def lR2_x196 : List (V × ℤ) := dec 425 196 346416332151828631627139117968334181564227847279012737198945116501295029547581682493510626170129777468974071491819336128889082119405149613182423553698313555934418872508585294351666952459123669476019659783471098103790011255046422277528760834159262029904813360803162737264279773258523412954701748501540286145422878849378319228155712809281992249491128191614028902309712139201155753756367374043104724990929475602149032439321239645240141771073686584049416627528393019220019070335084773540849731549873628302517887017858273802942859771188836299155841574326727654228870079339640353137069962758389897256916716075567939118674770085785088631119492241699481713636182616939384662131028529326445092425425108546660030305792779679214474828184077361906494315892382066665280161121943732935585780559277408861912050850328403607100121842091824339032310701840027692072441756762890569559296355364085368283728000847441864006779694606738372993035033317540471588345546428091523009893525743596813210709557290290100927502334526375745444910761422531926288325527964607643139234721313462352699300081952331010333032464238310042980557039141279612518242245867927128640162770241624903623543897119878225396361765176619905871883128188688062234015974604654155541609128513145089510656263908077460602442676803106338008920444740685952487749970761321193699582525502920905595134776100111251193687674130948889372902527806787834551246676663840646191870263586603961562768444605199893145951065596384903489208524956100519692315274001658910589395616148529071720636385734756640061985137835903349027679939312277449690469797051158582392777746098641684450424617953375074700831629632774795219998928880129764770815261531764125515577728500528512158463298041535688816581447051475510430773218861104643541917013960822849198046188545795116659668370889365386231790079732312229844022332534395000539359920607734097349648400333428812997146392887904699559161131619920582303763772654877280369853522581029391444752427940786019945437362409125538353533269320709495786424912331971901085622705322918356602254735459620404928900562614639099081698048554304403348478479529884008073688553559214654562662169574879979106550764952977100304625734137567485483728941488055639734017798200208912448060461159208386490872100982627334122959843071693657330545617551298011264187443596641743741729022753234722716158021010984499649954282406287872793800973725516198245558262192152313982787010542322656624501169447349258931811741227762831629131659467602274208587533053696818666337087302730600692011423175805796051910288875908327186038467957160459758654875566842835258753616975424081367077510981539918235814712101402364695558227372665739149740408222816608919550117415633475849911423337747851293117019983174739840112311301691453086476087000140077367118167668218558931761250534149720559802158617705971322158047364027391919535504529067372105584018727621518733023169311650808466341706958762975366702720871407615125176852018923141036417244863914464047362408775568905226422636333959109285116167713263281880112824583946995795449571117496876805043134096817211194845281233567987669153334178778266844043400134361555798068462223922380048398350583349935148319517175409605976848122534919431477632873764906974126585485185816512320937652166798177589451594184568010947976040024013661287086546219092646529814968110828848106291742916494370920928774670806820078041721032140461367986580607626434576361049300627200814984928209420038686164312498070066752000485336812880405033375140006276322008438801134457971408173772805204788979842069799741180610919758212223116346432294748089658447816863038125668946939388152802318084388428340514368707615220149094388949727089130834658084301979034387580941458528250812791665409335299890149771635203095053091461329970316606084167395980429882285250575599852062894926531928395594676111448420443153955188279444572340048346164543143729763760182585388799441416071322829214157840021862836402811540045541987737567514654866509409514780464266458277029445478625069832046631930789525105791756075354948533211475356966097608274573469800695615871052324235622050280502050940990563306451173289352062649496424135832549998399163923803735698541777213678122050695676446622386252717089382202244923874239102342581660447870716360871768432680249686464007119481410250724599878399645306523829337724691113487214735705862114550835273768591694325039498583084462505248154761096203477839450232965958035900905795899137171898009036812869157001483999541051265082009395550716248367754775541454490933725708366791515283782085669335329863984890936318996564654311848379688032512417943534626514083304685885980754236681552450341334783240821257094257715750986121941604394518388328443230001509107210971337023250883017901831342546135864579996977909308444700276264089511110393598538710322712345860324971446846328181501668551961238978141648724109764392241211470447695143303995797220661387794244002067889443993031333698705168517406093258024341948295208577808447473695000509017682249765353137090202367791800225509663978873971671798866577339263802963594575490403674731177470323402098347800488021524352128580833673111697978201671513678264565174259053113008163255019053621691336634004068669492579071049561558609107113466032660146152287135879351593928061915347357501215020529315130674509921148592542767715896606341677691004766316314625506034370808109482491880152640566404323985100215859083789833823536452386117002453110246055538142980552550940857257622570574201982756677598290793666862561742480500362462859780378332595688241035742679961180931245031680305708546461567377387821795556280323294451265758781048158670921037751186417116282665949689618245938703056320360163626609570705184293570221301226990122845211801225595845854016012328615741412701036055818850673650715815877050421283085074045730242104465960973016184318520686427629503168817750529286933105569799120415880047265350700287821440021989120968863680715065215237800279861541706884212117539940688711055772900396564704987028677072903061307290318420013368044163292696295305318682450221126814530729113453449264817528809335871796552888160233820035734692991270553250888206173220704429021062692953583921876616585966096835056904972955035265798308890370343328777886615827824064608249135417733323937454603896921094736426588535569335648094018242913284084428388974773310628692104239194367169390500849679228050283390981502992230307877521065753379950486181243199589587576266949978429363972409772640711984555873353985130454915141055593889063466919612973595555434744940614759599891301298069810459251653581412396333604757777262018455347480429512219552180511793013025589086727590363168969989912463489700252107849194838349798638231842718658768106579323072241518127861584897153280685173336131958606079246327709107402911614099251904390760127490487137968995526411380197685108552215594991837868069084219485378461427975295792531213998161770257507960760042401634701253399192932786078571899308037564445151059175019106380394720726972538065042438691822271902296674235596147217505241956709137751729492870152309308673356994508910240061577098828235314310663280854229859267830617838490556364381617686014963343037943266816290079390024585426542532220750727204240417321088633734569852518238607749270820014599202998690290434871405641807732389754942403311525659965602734344951552898880492690483553000110202352561273236622036778704524822821619522265543531824931303387688992538702301575328771825452192542236795131938261842056941530156958131864889530037870999161397339050536393086424039941659570794796353231314435060906407530719476880669282513076966794568446453029585111607867958754777867566821641880160564748065993922248199016427267117912119577179939199187871554038455734837996258641552637652707972589489537057414258475416228422676919475544692388648351900059798751401416676958648254432929426713127923925653100813205483574203111102235056745071814744401369790252183944070739675661912662864491181351370274206340997781305579083129120716061006672106576435956601262519544548292601503823508645091085512859523435990300575891199501154598054729143263150729137566888802667312809211868119959930948489664499258610993035885956594615076849723630250523001232226804345835812340554402547247955588947781954312823053365103428731838456178150069526827895091475167968967414803948253781442473111894755617805293589528132276399964651950888605878456816021423419490071521346123901553643326316283936579667310227762794354495552259427202320385735428598380041400611317623280165920881121879890831677852789403135915306550871142569414265518389876080968961083269274811619974639333646675237693373141536766011539857152240588827311300949641354698092794147941191861249708250129660380580033336967658553049517185445346521125278033340228446643413902084591076115731290242156895850744248411810496285654742259883586254170009820969878624183158997926284804533915792712026324732540269623273648654709899749553803255154685528720475434615483197152692493532516692790779817936284624398752138908740372734402668103300647669487432006378072852827531591519918416918597622342528317660708401823017555087000494748644206089134708300112985792235969327395687586110702971856811952977901637759536882432304050012644162056223997754472508479975379875487851680548913015633610701956527055050024799460830318863359093888950687692040209055862245670582563619729880036708168946115264550826493009072355481518705877292582054798837385029492475372036939765703506134644117413663508412229911504152590717839929474951518135088366826903054851794350757504981920055102578627469626285320951335710396601822579393645944274737085803027575841505875317955752413024813104885373267047115265504919990658460363947516934422593417510906477154013672930177850374756070275998093417958036637812757698174225114124516910823172633088719107562498602110846346007772537624176618703378284240506579954233449837912945566512673019259771301370351303074044756583318506960080460559230458470638835867919540567987817528135965384011956214612677907492788716335650750664377694356249078404903572739974196721944019375989224586106302866036690087157756244415112603692287032904998090380163717722227004264354385960020089488308167845738610244863869729969146012810879297883289470751056700054012674647783251568424025641961168105834752547901444535650127193567222451329368565305277039604942715271952280400135313309165875121245877059959456306551274159047343662979181509498556423100972662594810186794223840265081415188595812370868698374068027780025776319249461939545087625053825905161987647110218732627746239273975768999541653657094447979655393229000462418041230860194446859354612384107156654609595635638500294337080997650618839940228475821396066977730073220063250960192059228323852178731780322127596637077512399253580203336473399524840816406411432157003999427449240473521326290672176898783713986301222090534061194350934662797486710420195957789591101621398952663669417799093698484911201048032096303724281751499240457590478727218624915780596791786959310012745246148475744825009068638165849456959029650595838935367216416694738268052233663525089011249007231517322795521971556903644676606782018848111811382543039939244692517598167044860516833981912885912977088534335791295101812101824973502618154972391648800775558370175619655121533742812560538639767134633868053107220216397093895000946869432592956308459765173778495778792234425955046431551056489460459548197328910387611951303996004794488499536508928305505059889391452080824200027238536607695326532100705228610718714272983683068139433360729264565436872186534586167838251857572131028826254439156137297666205586019151884913413280114687035517483261081704443544833042751259698345754466143598469570602598401067370548747072877852416610126172168625827920190467297520582121021370947398714596855872582367850569888040968042471814732789577229344040643184299028816659860905501272618578076488873160584170827489003138501964432217459558761112279461630182318254704170708865609960748177138427977015437149324069351715323061107665664950970999721158370872780443932521178187430728102542258051903482014546401947897899790455771692603104998389940398172471851990037969358048955989921374639043824925683122836375591707007206886540298266022643125483108090403033132579781493350659774418255777179940760749734970027751167004505376727968150248293958462197173045043773278955641810346086295785553610127836240140774389577071441628041295748427694684223677304799169824021796550338712189500426810263926477310184168315877216061152200063327886432217142499730558525587071376074431516677545033773787160681373030802679927271860986631685371905605566711826628012846277281773200105004199475676644006159429032873558421569178243193785667420448958354693840318737144149950806769180932355312165566064322975940945967209090944319600036537194971156289095420802586526341653618889652842693189879160869705882793350812805288921873138369380320792202177527121618916203505463681077982235127708862378373215402737738597790296013802768767172150093956492654898426814162640204645524729657123391395587981527961099530371358193873132405611311800093726748951232520315770585495004461108600899236375830222318422119045493723705836752446499195266039240394662337570807704189626567063485360536081678401560374848065116931703628599123975097756940355030293271315038543027771211959837228294869284379733110367949681722914868738352030977172274283171928547423157852919838515723052829778109883456757515025762326145006517087029072593510581530008403991156852413401549430342898650858228839338337913610219451659803680316103579127524110509562239551734001143166793922109401772677077057313116993577209617605856932330110271146013715877732381924645237218711865367688891780013731471223505440395529485407917302391546592187053937610122066294976678745357169905742061563583382240965621373557390750280495018300755615035541205437257640929526161940032683328804455525825568819245708825390851074159506460427563673149518016252429040037211248793623065845533587454147031229342389851719307186468958550945951256824766051242681635198342794656550699541354450982679335456993636726038848878405825699894519271548045370869523768883986486930194716360204912861149243184301838268023797830253810540013955180208163498221159784780845889684934237325015573390023224078130625724057951268633452317143635758102814044421845027717113284795329291362697550967844286565940501085045230629082003913027324735592176468084902381492690230798764827176738801149734032633753854077604144068199204673392617583760928163325913144342048273950822123664374974685569418714385394039163558672695979418720508774362503623625001639745558853934921634915424768901361571841245623825799656420955469986037645971365957565583541883350682133987870089724495987195547714766852998823686512706267966223740192595948990283990778108636092749826310858275623273034280564369752153283082317680460982380370878583038181330210779889418734411450848515925180766748256854344743963487811769135697637071165209589768299176571457173984033612615065272153413448093387794988792804987685678009742961777936694025983629686453900718107434792719779833135661365468201931631620332303441069706785188786382279172078828507528810029104618808295640253786824837125800865023064941575391074440501097031506498252148364639296180458584295727312336033863786438038737482502183274091845001256932796013771657132555902231743951943888339117007398578131037144523854376380435882917692890413144230106978483704732798447510478538325838214035898074649262746544774655508066427367583710803201024548930867392104778650633978435038548229593759109908144268229910392395752684806604069656343696228577453191064747555204526341491502243994671038831434006017643013229309436474761051098295924783562200809559291965715076635773811642624227767550357709306698169462348309096270921488700087106815787338676268676137446345067974818139259463007532396553966389672704619517181415509007378236207906262009757451980839409058469574770969592719289080287266049250777773738449977779570975108608005115079868203126016326717911182924379628364418564579471707888104472498864201556523856383770250698376092393477139832931662419443160293702496468780520336772554170109058574606392886230443294349938946198786126319249382652967623776987491398703746123402974421518180257989872211724263809523500305330606098288054338169794500880954783770671416431912207976777430790340410713366266648044155866585774328087734932292432574710353241966209312641683567515574975144520189532735404997568950725266659940303698796145252737011486278778373725096650218882352967926136470909784445620530026756222799101482935936781065062984731812146330884758653889654765294466126814267077447156440655698930111783324795684098410254838461263652359707834122785391978831609546553386944243191655151640715127413867605365247785759553801799748542444741985283690174005803664143327532589053912037159990304836697585053082774101018106431712329970640008037196144740488739734515429817636161283828438988240802555283762170512847414365700690205347311598048556361965837125023246976756529764076427414073433236235947484094460058821704289463044397241586361746969489476620399803557148074932966363576726043124135565314774506882939822088697316169728106319983217064303911944082613664154754298530710227556096510694270566816011965893102482255232870717820268604354395047408979448375996674105937523014565806272184402650551073724020765726527637174390587742734280039660222785894485834511831963740762161993115047715807285586141474934617507309619398028231762607724740176555351183597402294044674751562837271890205010865954884166742561991577927788792432889096350550522017884428097534972142067938405692398884862119406215074128642835376728361001541095142957996175184033759274000440681672078673295530811647574156856118616657841017587531851021918874535432273144516701001550985031612872584340848050006640390369690203408845070922726813640783069892381037556412220319167145720660309915236149640272862518527437518119883615928510305077283098402295377346079896588540330052579324396260438219176247681671285241127862155466008819533507589667149410215338762105263785208226003501051182680619677456041600944032718766963377504104698584754187347147833557022657784341254624083026521224919727252964235313812362606025972663381205420941708992466945222305623889550678426170380726592217337595600687222886598302598009678276840129602306825856988032210035317837047906482886316482763797198456096547875325168784142450237311811876080089329069809312633314023821288854239894717760831529180934627110914218952346000541301193702309338050114361446050626093021514032949639902195123273643306493824528293365815843083880102301542323893513174819176627571546105270191057554021571459229476264781928511411607938425445021307847019311977867171040445648463392363068544617805615447087290181194526090657748231632522173072386945613439030862662384974682194862917384069716923188232079879483596603548181805175986973351416203567266283809750952677068776673533451791866479992632949445091535475781407169974061960481713770088347351948723249099787997878066020023271702678145990417107217379770927258860629315828601084869458366562056626482754249143453583756021742536483126148268310549089218112694985902698470722979547682440763603505559704699171515525408648315408494102945307394916315050805430957344407702110725538876250684432940466764163468007780763942554150591772652730584507921165130463679023223681444972172515547299432249394311382076960268593127346575392956264656942802321942805545216305569963806073397237658182607588482221657622550776499908128322819022267636113593655336824228950314999081548901445055714775267710021781238902418845444880320666794946017496241137062407026685058810894005085634533591854983924855664692787515492622069567370908092701387681434344106120124811763176487746857256748517431727342644749372520198284576934726402932762237850918713845530691587387195151999443353459065277351323845898591163406152000043794669792145518343222651533596882350571192201123412855582435067980927740328874346560519555539289342013681014279152451365866712906238413770812882662188596336672728714925329946117907434024316713557609015821027893503029736423306123796175248624005107676856024065654843919448072269098586455591263242718433829153371105363406100017139168598563228260157852945452000809602432955662314030645088919100899664829869903004302272887555776955189908606740614801569564701325277839100813156142843419920382237013462460278394302255083488160740097609709829707026889017818891455325410937400008115270681243492024690812930802952341184731640256601357871502938788289216922853091525621830980062525445119571150219051484699706304550865538142747151036455975288842723971101783420542766782403029530449698519291799710560036179140343016592602425938562448503252424092453108347614277273804123851064754941010878408395103980270217754570391643320359845130769002596461804456160318658373866384228218786568370072273925778990240995298661739785459206345947243169427290205815283121020689554752120666584677906849492423526920024258103983718468315020948667841063555057558481185007047273294645045652781495351335347570802833586803812739126209281553765653299260265407395548798287650395625099231290994411982993954755665039366482570465488869573426394641292695126089211200792296018526553493564851677253229438563202321077427275666074323317517157384775273101539052185259942129367247573791942255482089488758637990629009226717549899375556980986306424525365093061997612322708502896648037204974514357244068559208725418552177125516913610883012678903064115588675960983423484270916247568429609952426115400526259960902481897679067677131851416925626542780190023947542039601348368135500126423175119115482749676623430086382868563241865964952087359006021548031642597808223533400483456908798920872599457102189876615718878212397916977355552531537410398578203834287442119182187208882921750734188989561988053456623822470211459574845368357124409630267078041736036092170204200435123458926425196495777326200624125157218543832560505806346332600782586561787672206208328105792231418847033573713166536035701306656560444264130258188753743898248672832757079467064580202532027009432541485701735862107549439472019117718210170933660603014237508369597325341719430433265577976554974580173335347531147121195618621719797217943545692406373623565804434600947582831537746695312485392221844247362160897520170209244444242148864972482534376458495061938115680069568563413364181510181044978960622929452854073732221826304168813976018964154991138287094583003680159760195514178034910926909014510007493596492010299817849078647649385562203104453605608193303345775230951742250750152729779858663537192726544823982486110653398581957397535951146505590738253747901104256904910005528937640081386848402973697906215248363189927327002440658952808457399962852012928300008616199836563950855760937815530055941235941977306741167682321686673286494218458147536966125313175154969650343641862641980035908809509685710908281510400555242152884149893261891304042214142566016138436801771979838146088510486593265188447660288698161174216681245964808203542144158230783819815334936239836958173746665886029692718596322887737801337193606979646768047314929639002227484698786673354123817270714163234674476797650615192773271574207271638541339867420000901278215557734351868760475286942205152225287901834644018590937910469529116280519371277942337350728774391545544539867605646055849049171092955047181156087640998023471630854942914904662146621431123229927374807026254082806715416867454284640595352623028322363297591790540419613882847126978432309326247267618677069657808183599230439935401448599589417028313505075490550334370903647406398840937343732595623816572476153537799028692766302691048658162744062776090120360468981610275090781610806772713495676716337452060851477786390313468318029823221039157589740177390223787445010693385960849218871331102563550464258993712223630811078767639359828682087815702418671423305843960715326818914907300434092342661534404988002771854082974627336137766565270195435248024478544990667497053503399701026034253868465830589293518972563022757749343816727653636247035628326490447760686128215619139765414182718476525471928631476840194663490500534193325443394706375491387446793123525798918300003636938738050292329251998155920998158075076230028500233042147960003757132533322721574725801727643607117946891179808705590959448540992439837092912612284632846030222587179325071873131187119173706186792315133787247898415877470269828284896330965970621786555425566475589328264379243835935396111111679274608024035356198060618894369223217654222982497689547442216962154823916520583829364450508046605301560895258574341798462471703057179751406805874103098815213413657890299254723090280302637618148279645115949313942338588608636193155320036190195658829152168060842249198944684713109028123043233629001605861472862551944107532862435803389845396768103784500157796514166798145674694035297207204017316904965008455542623418916484975340118907043929523666558492116460756725709635744128767036082450659653057495247743926832322110926655953565637144639175898214510008438190225944040167731674169851068080972043561220492847538305347837622492563525933080690007664284456238790886768528412162079105684041259063289200166996378839258460698402764478205821541790843426783109853455657

def lR3_x196 : List (V × ℤ) := dec 425 181 23954152080443739895724956086071180378191863668137116836775817265060915986368940742417388172296588867392043675105462085785045601276521827853038471460585943683918021119376786087411596504586610157636361271599045773908083668114191041609139519580907860547599065501274287946680552771997485303929000521620961613726230717928061843451902151351320902025598746075742710819367874054302694871919567008216216801617288598983429245172530295680400433689146480456191759336421231685900861135615973465121562127507823298785825911665078172507825740716902029506573589943486797302426879551563463357038065295071045601237141578630652060051868578352696481136397048656518363731738373791060130006976625424121412323826724609596255889868069017402234090444126993842870776010700776515485286885400733174238938984074093197147324848236330639892881181179702474666568252791822530310181143627015069444148941351958348857403003296880727708281528245939865940542809034103100641834948222919397574168658745620560288890407509618977864044901333224696964849802770404885262964920836908068927438172940016730693546678364240431387009509091689713068765568610008083426212131259930359818314607921605101813156707052360485229997680468759077833672359509177259982409672085720066993358679255425307896328179313752890556362379035788304766613996359787637382039054875572342411101468843100504361150280864046014746878655837235943867683312728618354457876178830620100759072170012216128654634018615513776087157523619784790385337791747213638406717537593443916659553190692720508063152668873520767007381205763566479169531903034835702178476897695039304311165646513675012336839865584359311874486588659114196143448807017199979871639432414144789744761138010856938111470686508484980327020418147494650372277471552111320768901779523473581216577499814311504154762606895026685503337557459774218595593288109828163202572043419421493979516790230995885450242000749104206111545744640215155121316957423561535602361760386265636231270352619652071109832805126260873221238659413731192673501050110980891864981998191792202584199831465990799654037359072692838893169196559024334079884387692149890810059814335595955486298004270513030188392054516032050662393619379612016587233011995559626447937665432205598368695469961844551001008216987304174038516445633269604112584791404880652842674708805895293530317817415748558648238048342343855978300997805708435274891627260598685491831120734027312862728095095033620509180248429504345855049114187098907315712125583249734221759272121109323816105424725189366238681409370522762658815483976349415780221223210350336325801431157817948709359622019266263338764279674047340395441670898382816191253670964012413959051045716532608901582942369288124921561169743261718808817891557984819332831868060919585217208524696918164032002814513912417417585400117299362226911735124547743266064317168500527481540264876400802600258767396690853653928858356692556503021656336155926402081254715621841375407128000636880457835077249332685723556728671858075584196164085428998165470222695770133168392050709831974807985893857084281918079089462149251364799548507862475069880758359149953841868862032380072888283136131186826916355779956174353616286750193812334638647607878215651113818021107784843153852925479476304757915841778474442521367453337894367656300080145200762430765783353116505773142430441293978443747735704629767496718844428223001570945387837503346828058072153118506698826324429182820121421767443767873408937988694065547040754644005668190590089813476219087197750541440440828434045996311996901989739762177544461826795656989945940136894433963757891301216285897185472016266141105361844440797483800133125902541977882911567810212494261992741633777338171641391885901995826336885851998370814853377806709904804953743327935720859028633884523407664258011876636184374815756851114500696991150925341275909292680110346868802901794352527461875930487617920206386052778183136096965957390568088468710722693604209329257194362489819483698501975597608688495776745535296081647241281503666483944423586467973561352318122892883267627645530130027468816619219753810695991097150075905217348578754473796360679302354056687729641547339153563160199730314148032979795668478451596309132207621595961299662185819877276344752777659654401758612730654683346938642931516637414238929980020220926858753605752542258604823510361416458818010780375165621030298991642593974850103272193846486413999845436361178761572827822904743225040970888319633327427157675642714300817686350600852851701654896520181334483036298144988228810171895304715497399147236521454913766936145600447404826595382323032655499094404191709176250010950146513549105556079248274561443819536344380047890609478245893618587878353970346717341568996339146210767710833713566459654099538068489655681013479263422340855053226023578609622365136929685632737185926175165955284990708522571988940123595868960662014185425200994385804380596621389916603366836176687121837937826561913242273848020360935014858331000247755003983242304123174695290289294731520253054473691449719603744842429822956326518986881203428067859776622907707813216982923083280210319846142970447000257313201366497692026383781406580346662862891178226943676836060472266512550223441802687280229913506832539823707028800472272414257885215137018582947894290604155690890940904938444075921999245517534584154648481325128670558560731897508634812568441192448177445222111924303844861085513387082394965942905526146082109098129959738750853317858248443098260455930994762462069390667876766415404721820172830456029793322645884557858175758524893384802883388219438619976989232424007242552389008960221883141906190738139221860037385485496436795804510118975609752115817824267038780160595515675356965560430482181797384399543517543581643523907494300240630433006865835250803955084363585637883666448900010690439862774816207005170928171391101175276408213798346197895980937099934896639722045224226009298199706368471725120868663732592609721360333091537865836204226293988855696803319112142742901619261069590664495982356455384233904001238044528161454442584662731227543047692143110884247868045424524513532806797974120415610842179031305258340583954824955424443154596969629287257908106865056302120653304996432899180547563106810258634376479983897141369791896237814181231426026311471827114516087226807386432903936642491646022688622554791918185014040637462622298638999245740807787957104578820448832988531656852868132386151418675390689105756884773796709516600534300152536817947452640333595581318393363013413902756334774953162580775642641468336451940885473922117781986409811200180134446132803274894904644010120246940309857003877001124516498067982736691840055293826273343440627260579923363166956582184537348692884416696454162742361536675204839729555605715706528115043049259413442080075995597555470175078835601082289843746934179683853269376530672302392914698624693898499655308756164140884586001710813427320892139548474039034795937929019713610816462548743944419559322558071628463350695102384101288409511676234460732180042588891995235749931302659998730103834256983946405238620908219945999051815860593474114759627363479619365368671107636067321666704089490545702014928283006925611937811358707913908230180689321790040327573477081773519745876975662489887843210278012247594611503304324809944568790307871922769331066583414528970881720395218838148738667219363056615602230019551729804840883644981258064440282233324596102537379340835805194620571473652328950858799215718246563054369225114356678721802419839228543523289024873194882351669850815492802362533461993125718823136876474209103040540698870655032330885943488415935027618055128575229870821964052100897049843851910975625065270961917051551685053128552214695248794837943523409932023015675859827696186949302905918938110909773780241423173442437809737248397233983061364337948915512578761734022126599433467373386960538040452546662126479350855664609791695877980040774053799701053466343228038011485673272588603891302554036603763911474263457562246018435002184511886510963942341886377362837727584555174485739108193136135312602495608443485186350264431805506315391668784717020443633629601107717797136646718858180311871502083794473371263067156913279345457490031896276147629634095430208831522798348314240874709554102480069625770044266706952594193740277280652052588453476576655770577770239748674843666375688126854325520532116887151107356359309821855355150355703849336058955859479332194595890336451268705564061174738075485977083558774882331429893328637484089961435078613002490764287613988150542554909978618592718008026187558104689079206684655655152533658433457661516108219031591709699744442692747287404709419959933659757629307602121869910342052778643650429968460831570251596157882379506325626342381344569708650755387841727956128556439458955432450254743282641368649880955444878695815901036283437648942939443280963502328444075100074084461038973122463410124344502598328353940728709274925849978153587296691055449478096292101673332260207874114395281840304714926476258319947672447146950676575861756559755262423432759213555002548852155680716339452136830059103598544163026032800726754146214596826892853538978255134130312946293552202952499023969356662414101837940275492828391586903364683279178218395519809007548397463245653794170097434867703499312650944565355009182553365777810131955230332305303813320045847805936182087291811232886197567580817085344650507392681030461963158299984654881193912474615621461866024608998523498661852517754520023925543388346472167127714489522802484496001414460296303970667962002876637232220832620120284303999963183452434310797370045477924898931581054358491263249931824417937894975921519097395531723499080122296432763135388268156531090031737961433910403576892798533471812426479407956967115061803685598806393334997087652587229213266843038031873215880501227392774466350827284590460526572293147713226711744488988183185335973353418612758365687463909688553043161436142056744195204461970729270937470588583985949762454996007903599305120863838927065956881135518675843280441031525389014288369138414215519252348767288250785172975469859553032892577931195736991906284439894301480249527651677639160460990278054225916045623696829482569607929774995730773701543300038604133303264322021397918074487584442190385269399905287130896391359651860119441677413762879324968016469756855028626004865390144338470656822291463001550181398969258307928129515724769665728534239967882283352973080726038626163060110815437440245558466809784174919268530716007776281367258707916351904841763776633132772431697346639445214972948967946493907648681795345158283686777266095427943576144470225218268904605635832672415182352805363374267063846057773174619653982955984008555634623200503356391118993766229966948472743110960514499052342757409558861593001617615613557298145562549544786309863436533502286981671377632211092286296906515196096213219490130238282868614867989775088695910445912839235060760984962669312089583264296911691059964464252032537778189330732099501528515117874102273612067959978127027838317829055829280959176933634299516374764706536424357555645322938392828733483460832304250852456750188036965350252495945584488795293041799361224051147361185443515953764493530652889734078944904184581941925344466882226377119073818643025613687728787930324078579443262402990254118106757570679174927526631880088752212351364145520867906480259621393762942996293049091986778449893735898865167754208360029733447988875492311109287495291642131292680745403487356342020414310726512526263003164648445152895632626016164668169592066946322749349883128978534131487439010328195877785447725807819865283223010632778971617515436379472260126019223877195066219380770097323616080621297039133616699103612161797122947765995589719044274306127861358246410253856643667857238388971144215518304338329849155887362990348304918008406560614785414243611530578671619779065442424312080590930992557235559054245717270509663524687209087416224819870217899088222771862840449996073560036020818715914241697835281411085694993272355166554986516340920426448097830215509758874973082334468102224274939482970108815224968573265700782859586364557380591322800559337744837067081240778228529148163886494637408269010872458052272097959375207297845514362670568396774849156253424443398600801628623041722991533372588212259104171709345950514420641753250492086282367854770499900593008550481652328578323456111492428673058787340954022959608069004642779103680694739893715881531502536194391525352142869655441637761252796009200317495101974372228918390497917040078528129458479955807724270242165913900141167071885988039526643582844327917488865604803683632583680834419677927332413259813089401709126182556915703324726881024849046516313798819907571443985331991213926716860632586845703174697763065379803258664909069379182650833658081809342382280633002910417655257207077231313012883920632614347972179538739979560568439602216259823308057963397504291090618992858514743026195112254420194440244703102643884158062904168327086390457056252435667368596872044584157772593089888922244859252951184855197951089339214846598811852434083523133785199786576712358482992996645182775921038080277229647160012353134262185905216873130150073947237144669018550281428245606100632818640804407487685933923477300026718921735365420017928273946876013116514113151757651467758523241017172887306979213112511556210953689723352928042223927103488260858147720593479894179972018150106437414976950008779509849629369952970155701729752381564097956558448091259642465126182353804416070836904833394914924476555501754592465889106797177362093998543056116783178028121577264870924041483521164629197362735092475344415776534671249375739065555418693773870106664244716266136070426322605746485326397431485963311150185405348458766167673535365052132914616319334587088548806694066767095910494794239293220649783760644969694798773391612858647937855555479915192332331980224448489154415203384387144609001410519874769609358360077610909783832146511978652632398662755825709511165818802529744293885603134689293023549472458462531930253006303920733822224475431388422752732941109974673229387378465682295403320805244037341843179524429294330837539701799931722157355329390557298177223877022408008196315620661705547353959676251114856499493432116374393802139953981060684147446457648497172125848128210706686103420855976438632824344110951565777559482268553401708862342412049453900743914675673143167709424289995447087512909741094190522837798593001873245532858003408601216050953345130748596178337444682432380602282217102052914200814124568496669057357420475087920491529948507295558410517820237195036534514273102530893463216037661121058961057305080581635269705253720398333372897095132661905782761904655259969869904784745577536193449661511178237134915837077069118630460549073483881512632472530779759312040356446805165230531119376358348048554154005102334826268186061217956031037901960007349810096206662214501341254056875611724973831269690546750417210995725175704010886243733276591721804014678715171201081306215061536466635131916862687216820281238057413536588285185679118023743425490736709047857451787487230281708782920745313955983962208972391771526696684204149533491485591817479896478363276805466516645484182502541608826318727792902430353542445591670308656934549124416901770993789604235618602040780289306560717492576159596298533132434848961446664740169878610231673834878611400174284373606990028733435998178848731370569540169209866689398398816259223252613761831992937306022658866474870396611909266592894669764119532278263395151539892129327096261791535464750090393578622747580874753890548501778367417481421172766836016189016183953383732319796650052966039885917202445040041820692029014679081109485365222458107520620789237572676449900330804220906142715133260603317334206691956154736650777540730919011313589087193512594191440184970975212934210897830293017410113092196886226887733784113681236871474927542403534399322730203288048399261615697846452770095334533957466420711522522898532038753897060350508209053217160798753926446054808799572502608646370804438312430818116689748073414523679360764567108393784286042450659073824514556796936741670423675860478882865719259602935301642101975547979549416253272916631792265837860485379342051674948577281766231667210836624611652689329944464451398912865590879422151537834389270405578511831497618224246205414740008320091112803126696710112229797059579112299675992823241791371255943283047093939352286865648289448695054218940406525464846221308167186931166811639120137216732096877679002128325713583288878849915528700982338445282554341992508119899813232642216818897064534498428604414974726889482762346060537523297263820425101937688572936460384034117064870153237509930105164457196279019731165706240456538433211141811611630781586636149124561167883079899147262072553590348823130617439881087331297333958502926130390663352309035971410324213941057372310806564159815526123030082082475681305739105088313551235619403402549892324103152876921398764885835333647673661717246696520302671103622684860400006514509877342585054761532635080539467338902516653342205557829135354381695809522157055006372071675546509194509130186634155269700670348918164159027390731795141491971775821789907211204698025970141175894270899585635302771607934630026163510652421517375635283044937610355894839473318042243559892576854051582579057361924735790373597158156915955747776762067002891392067694796838708016627725704851934279809141771525906348376851107580056811339719876399270192950609437356520028624341142085514616065423832290231768983894989640672425578574367645542665255918354182012112717270886027810367357430551874737230657427555322667169534468119000162748987423725971290892187061177357494161483320334598444872027993576596219860873084397687843252453658741731881314955986260188881221889589613612449065438097164826033189482501312826446214243668182800987430115455388937797421496204829326098404424010916276971853160695756823726763614169903292250621797115155712556391278492564687976543908426973076746764731343198122477894337915092640559449456245999148656364958695221604049082457460477470468800087649373849357244472976890450587208246988698690908843669798227898966618362993732637878041879791022554186753652076828085818107862914399039376872865976010725746152312256183261496786488961185959210397144801952666563568893003794359066518222377333711116899732796748747700095345671105527999570979984459559593399093459555642368947445394425537070473664845134916494897272975801575835764164640548277427177944078507162638803385438761391516195521046038668562840047671640091719798391141403478140838854743777459491891691323840197794969507482225436028292587741864909717622149780162282982101959381210851513611114057005444691764922109720580968479658429896245132085730307767186996565930216118913496476511335507384470719693589910619751641403739527449776115750650945693443459141733777531531862502993035876867862988017440157542612982528435322310029369118858174117529436685871280957727351914817800855613306820742957153687442951418516668956816206576747112157238958275517598957360355089923512139856632467535431902240112894764297383417931822930524552247882493558039326954660886843305831143575885327604611467437794806136008006965918433101524547555091162438407034852033314680132510049730099892849049767367138024996608589106325691189409194480053803728097972414446726465724858903423241388603102444195738743617323487656845297879973607531105277892145087442810500368711333312306638503241397062602827175117887922529596067980787816924433760465066638473324080525539360107135195492923780745313976992757804202335000553724686725612181536915102960082218307670547477041176272606944987799542762874507962176079440497123605543421352588879097562310501502304581511685553839589864437367118792655233254228514843823947795843209500062234778195166183079216724539074650207310755207660833674369706773944205451648476687926255838547990140491427854970441582065878131159780864193170534503928759820898975165587458978698049030444328023227905265077627128588149492239970595933682274475580038964169326421359214898009497980624646366812174456670228117170503531327053997779591293063811699503382485308942193711120454853898469716586255969869175253069633788811546230760388360469965081089635645051357622779697803484220513035515728467172458419762482406868672074853609316641313058862300032731665373560351633694430126600739967543468681303933998205468304380911010844049594585105791175140093112787644265560469316194699942522210735383854324769290419401613634778236421180137992734021680284640318398345538328893456907607550864444905697356730658392867499461131930459592022261416225716289058858851319121005080768548326397455578804585443884544982691492426363976328473823723084045119000181702703128626198889688668571028193982806089705847005110606110104877239654614268835329307832782497995331696775623836819194931828453183327197203758756347096087578596740693748614940496135567987183343337332460350182818389030967307161094549871858647234761892819614293965175188302861083504756771057325943652310846544873934636167343392591372913296127299959839263675111844224464725859424387848610336353972587033017162712564278401635685149100861812212850281085680665836106985441799315454205079350153431570454296596641993998788800610648458062434526267303281236008053275047870238198276273314683017605541214494381785120481008645192126496538727631327367168441984313660576490077379296589281231721184042982536340950977732812239571924955134837695799499509273092744040971244549793663142102505551296191472266054569472401446868615592068421713162158937662416812074256725707373019911986395615771033697485444449770543588239391221184897415793140663604997974773096454590361397007764324961697566482612836514682229498981052344733251543813661259855356221394769337278537460889265538860857784751368962910619924636164385060645000561958633171050950450744787077494464002325843114993169696257024460638287544771138278355515364559360181025366667367144856161894137766308653067456723733600978482586747496203485094376176547284702494341882652573451218499770675287731439823084336302364308984333040631689517638572368499277381178497464880996705200387880134625756226425434588410386040553972787791898563684648386729207689403588507170334875247522427447497295960762914325265071858727532496504117105595878107104065570938972706463134830654266554172955490671819751381320157585036614197104500371487153540434232788522221958577848898090552600365085105174160863240872371126847817976661256532654989935419123596116393879941279691834128212324983689653696395086883285173972797886725391461355408126352493212991920973164802326962353827511175815155684866316581949252611656865279621352110453213947387972072888329413743732283669724859725592712724778293508145347419074520188263741177444326939667134242359252374870252068040993100014038212408208523896763189175786151265628476271650097409865525934897028299764570750705744658954146796595818151807461594042056643797978523959988832267334642263352301661677868698645277663920924641591187986977755088818008648147268693372683692592907574193479432665966191903037237655083086936028011365039991922496624110784061286840362689532055215468648909481023926027336744690926532746091940887331172189338630146337958311686036687696813883652858529449237926027910918099377095305858555727316613518665976762841044692772137

set_option maxRecDepth 100000 in
theorem identZ_x196 : single 0 cD_x196 * toL (lH 196 120 109) * toL lh_x196 ^ 2 =
      (toL (lG 196) * toL lh_x196 * th px (toL lR1_x196) - toL lR1_x196 * th px (toL (lG 196) * toL lh_x196)) +
      (toL (lG 196) * toL lh_x196 * th py (toL lR2_x196) - toL lR2_x196 * th py (toL (lG 196) * toL lh_x196)) +
      (toL (lG 196) * toL lh_x196 * th pz (toL lR3_x196) - toL lR3_x196 * th pz (toL (lG 196) * toL lh_x196)) :=
  ident_of_kron cD_x196 (lH 196 120 109) lh_x196 (lG 196) lR1_x196 lR2_x196 lR3_x196 (-1,-1,-1) (7,7,1) 25 25
    (2 ^ 450) (by norm_num) 651 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_x196 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_x196.natAbs * (-5488 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG 196) ^ m * toL (lH 196 120 109) : L ℤ) :=
  ctdiv_of (lG 196) (lH 196 120 109) cD_x196 (-5488) (6,0,0) (1,-1,0) 1 7 lh_x196 lr_x196 lR1_x196 lR2_x196 lR3_x196
    identZ_x196 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

end A202750

-- ===== CartierResidue =====
/-! The finite Laurent action on coefficient functions. No convergence or
cohomology is needed for logarithmic differentiation and constant terms. -/
namespace A329105.CartierResidue

open scoped BigOperators
open AddMonoidAlgebra

variable {G : Type*} [AddCommGroup G]

abbrev Laurent (G : Type*) := AddMonoidAlgebra ℤ G

noncomputable def act (f : Laurent G) (v : G → ℤ) (e : G) : ℤ :=
  f.coeff.sum fun a c => c * v (e - a)

@[simp] lemma act_single (a : G) (c : ℤ) (v : G → ℤ) (e : G) :
    act (single a c : Laurent G) v e = c * v (e - a) := by
  simp [act, Finsupp.sum_single_index]

@[simp] lemma act_add (f g : Laurent G) (v : G → ℤ) (e : G) :
    act (f + g) v e = act f v e + act g v e := by
  classical
  simp only [act, coeff_add]
  exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)

@[simp] lemma act_add_right (f : Laurent G) (v w : G → ℤ) (e : G) :
    act f (v + w) e = act f v e + act f w e := by
  simp only [act, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] lemma act_one (v : G → ℤ) (e : G) : act (1 : Laurent G) v e = v e := by
  change act (single 0 1 : Laurent G) v e = _
  simp

lemma induction_single_add {R : Type*} [Semiring R] {P : AddMonoidAlgebra R G → Prop} (f : AddMonoidAlgebra R G)
    (hs : ∀ a c, P (single a c))
    (ha : ∀ a b, P a → P b → P (a+b)) : P f := by
  have h : ∀ fc : G →₀ R, P (ofCoeff fc) := by
    intro fc
    induction fc using Finsupp.induction_linear with
    | zero => simpa using hs 0 0
    | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
    | single a c => exact hs a c
  exact h f.coeff

lemma act_mul (f g : Laurent G) (v : G → ℤ) (e : G) :
    act (f*g) v e = act f (act g v) e := by
  induction f using induction_single_add with
  | hs a c =>
    induction g using induction_single_add with
    | hs b d => simp [single_mul_single, mul_assoc, sub_sub]
    | ha f g hf hg => simp [mul_add, hf, hg, mul_add]
  | ha f g hf hg => simp [add_mul, hf, hg]

lemma act_coeff (f g : Laurent G) (e : G) : act f g.coeff e = (f*g).coeff e := by
  rw [coeff_mul_apply_left]
  simp only [act, sub_eq_add_neg, add_comm e]

@[simp] lemma act_zsmul_left (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
    act (k • f) v e = k * act f v e := by
  induction f using induction_single_add with
  | hs a c => simp [smul_single, mul_assoc]
  | ha f g hf hg => simp only [smul_add, act_add, hf, hg, mul_add]

lemma coeff_int_mul (f : Laurent G) (z : ℤ) (a : G) :
    ((z : Laurent G)*f).coeff a = z*f.coeff a := by
  have hz : (z : Laurent G) = z • (1 : Laurent G) := by simp [zsmul_eq_mul]
  rw [hz, ← act_coeff, act_zsmul_left, act_one]

@[simp] lemma act_int_mul (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
    act f (fun a => k * v a) e = k * act f v e := by
  simp only [act, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def logPolyOver {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) : AddMonoidAlgebra R G :=
  ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a : R) * f.coeff a) (by
    intro a ha
    exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h, mul_zero]))))

@[simp] lemma logPolyOver_coeff {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) (a : G) :
    (logPolyOver w f).coeff a = (w a : R) * f.coeff a := rfl

lemma logPolyOver_add {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
    logPolyOver w (f+g) = logPolyOver w f + logPolyOver w g := by
  ext e
  simp [mul_add]

lemma logPolyOver_single {R : Type*} [CommRing R] (w : G →+ ℤ) (a : G) (c : R) :
    logPolyOver w (single a c) = single a ((w a:R)*c) := by
  classical
  ext e
  by_cases h : a=e
  · subst e; simp
  · simp [coeff_single, h]

lemma logPolyOver_mul {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
    logPolyOver w (f*g) = logPolyOver w f*g + f*logPolyOver w g := by
  induction f using induction_single_add with
  | hs a c =>
    induction g using induction_single_add with
    | hs b d => simp only [single_mul_single, logPolyOver_single, map_add, Int.cast_add, ← single_add]; congr 1; ring
    | ha f g hf hg => simp only [mul_add, logPolyOver_add, hf, hg]; abel
  | ha f g hf hg => simp only [add_mul, logPolyOver_add, hf, hg]; abel

noncomputable abbrev logPoly (w : G →+ ℤ) (f : Laurent G) : Laurent G := logPolyOver w f

@[simp] lemma logPoly_coeff (w : G →+ ℤ) (f : Laurent G) (a : G) :
    (logPoly w f).coeff a = w a * f.coeff a := by
  simpa only [Int.cast_id] using logPolyOver_coeff w f a

lemma logPoly_add (w : G →+ ℤ) (f g : Laurent G) :
    logPoly w (f+g) = logPoly w f + logPoly w g := logPolyOver_add w f g

lemma logPoly_single (w : G →+ ℤ) (a : G) (c : ℤ) :
    logPoly w (single a c) = single a (w a*c) := by
  simpa only [Int.cast_id] using logPolyOver_single w a c

lemma logPoly_mul (w : G →+ ℤ) (f g : Laurent G) :
    logPoly w (f*g) = logPoly w f*g + f*logPoly w g := logPolyOver_mul w f g

lemma logPoly_pow_succ (w : G →+ ℤ) (f : Laurent G) (n : ℕ) :
    logPoly w (f^(n+1)) = (n+1 : ℤ) • (f^n * logPoly w f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ f (n+1), logPoly_mul, ih, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul]
    have h : f^n * logPoly w f * f = f^(n+1) * logPoly w f := by
      rw [mul_assoc, mul_comm (logPoly w f) f, ← mul_assoc, ← pow_succ]
    rw [h, add_smul, add_smul, one_smul]

lemma act_log_zero (w : G →+ ℤ) (f : Laurent G) (v : G → ℤ) :
    act f (fun a => w a*v a) 0 = -act (logPoly w f) v 0 := by
  classical
  induction f using induction_single_add with
  | hs a c => simp [logPoly_single]; ring
  | ha f g hf hg => simp only [act_add, logPoly_add, hf, hg]; ring

lemma dvd_act_log (w : G →+ ℤ) (f : Laurent G) (v : G → ℤ) (n : ℕ) :
    (n+1 : ℤ) ∣ act (f^(n+1)) (fun a => w a*v a) 0 := by
  rw [act_log_zero, logPoly_pow_succ]
  refine ⟨-act (f^n * logPoly w f) v 0, ?_⟩
  rw [act_zsmul_left, mul_neg]

@[simp] lemma act_sub_right (f : Laurent G) (v w : G → ℤ) (e : G) :
    act f (v - w) e = act f v e - act f w e := by
  simp only [act, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dvd_act_of_pointwise (f : Laurent G) (v : G → ℤ) (e : G) (m : ℤ)
    (h : ∀ a, m ∣ v a) : m ∣ act f v e := by
  exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (h (e-a)) _

abbrev XYZ := ℤ × ℤ × ℤ

def xExp : XYZ →+ ℤ where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl

def yExp : XYZ →+ ℤ where
  toFun e := e.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def zExp : XYZ →+ ℤ where
  toFun e := e.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coefficients selected by the r-fold Cartier operator, reduced modulo a fixed
power of p. Lifts of these finitely used coefficients to integers need not be
compatible across different moduli. -/
def CartierCondition (p r : ℕ) (W : XYZ → ℤ) : Prop :=
  ∀ s ≤ r, ∀ e : XYZ, (p : ℤ)^s ∣ e.1 → (p : ℤ)^s ∣ e.2.1 →
    (p : ℤ)^s ∣ e.2.2 → (p : ℤ)^s ∣ W e

lemma cartier_decompose (p r : ℕ) (hp : p.Prime) (W : XYZ → ℤ)
    (hw : CartierCondition p r W) :
    ∃ Vx Vy Vz R : XYZ → ℤ,
      ∀ e, W e = e.1*Vx e + e.2.1*Vy e + e.2.2*Vz e + (p : ℤ)^r*R e := by
  have hv : ∀ e : XYZ, ∃ vx vy vz R : ℤ,
      W e = e.1*vx + e.2.1*vy + e.2.2*vz + (p : ℤ)^r*R := by
    intro e
    let m : ℤ := (p : ℤ)^r
    let g₁ := Int.gcd e.2.2 m
    let g₂ := Int.gcd e.2.1 (g₁ : ℤ)
    let g := Int.gcd e.1 (g₂ : ℤ)
    have hg₁z : (g₁ : ℤ) ∣ e.2.2 := Int.gcd_dvd_left _ _
    have hg₁m : (g₁ : ℤ) ∣ m := Int.gcd_dvd_right _ _
    have hg₂y : (g₂ : ℤ) ∣ e.2.1 := Int.gcd_dvd_left _ _
    have hg₂₁ : (g₂ : ℤ) ∣ (g₁ : ℤ) := Int.gcd_dvd_right _ _
    have hgx : (g : ℤ) ∣ e.1 := Int.gcd_dvd_left _ _
    have hg₂ : (g : ℤ) ∣ (g₂ : ℤ) := Int.gcd_dvd_right _ _
    have hgm : g ∣ p^r := by
      have hd : (g : ℤ) ∣ (p : ℤ)^r := hg₂.trans (hg₂₁.trans hg₁m)
      exact_mod_cast hd
    obtain ⟨s, hs, he⟩ := (Nat.dvd_prime_pow hp).1 hgm
    have hg' : (g : ℤ) = (p : ℤ)^s := by exact_mod_cast he
    have hf : (g : ℤ) ∣ W e := by
      rw [hg'] at hgx hg₂ ⊢
      exact hw s hs e hgx (hg₂.trans hg₂y) (hg₂.trans (hg₂₁.trans hg₁z))
    obtain ⟨k, hk⟩ := hf
    refine ⟨Int.gcdA e.1 (g₂ : ℤ)*k,
      Int.gcdA e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k,
      Int.gcdA e.2.2 m*Int.gcdB e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k,
      Int.gcdB e.2.2 m*Int.gcdB e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k, ?_⟩
    change W e = _ + m * _
    rw [hk]
    have h₀ : (g : ℤ) = _ := Int.gcd_eq_gcd_ab e.1 (g₂ : ℤ)
    have h₁ : (g₂ : ℤ) = _ := Int.gcd_eq_gcd_ab e.2.1 (g₁ : ℤ)
    have h₂ : (g₁ : ℤ) = _ := Int.gcd_eq_gcd_ab e.2.2 m
    linear_combination k*h₀ + k*(Int.gcdB e.1 (g₂ : ℤ))*h₁ +
      k*(Int.gcdB e.1 (g₂ : ℤ))*(Int.gcdB e.2.1 (g₁ : ℤ))*h₂
  choose vx vy vz rem h using hv
  exact ⟨vx, vy, vz, rem, h⟩

/-- The Cartier condition on a pole-two expansion implies the weighted
constant-term congruence at every index divisible by this prime power. -/
theorem dvd_const_of_cartier (p r k : ℕ) (hp : p.Prime) (hn : p^r ∣ k+2)
    (F H : Laurent XYZ) (W : XYZ → ℤ) (hw : CartierCondition p r W)
    (hW : ∀ e, (p : ℤ)^r ∣ act (F^2) W e - H.coeff e) :
    (p : ℤ)^r ∣ (F^k * H).coeff 0 := by
  have hn' : (p : ℤ)^r ∣ (k : ℤ)+1+1 := by
    exact_mod_cast hn
  obtain ⟨vx, vy, vz, rem, h⟩ := cartier_decompose p r hp W hw
  let vx' : XYZ → ℤ := fun e => xExp e*vx e
  let vy' : XYZ → ℤ := fun e => yExp e*vy e
  let vz' : XYZ → ℤ := fun e => zExp e*vz e
  have he : W = vx'+vy'+vz'+fun e => (p : ℤ)^r*rem e := funext h
  have d1 := hn'.trans (dvd_act_log xExp F vx (k+1))
  have d2 := hn'.trans (dvd_act_log yExp F vy (k+1))
  have d3 := hn'.trans (dvd_act_log zExp F vz (k+1))
  have dW : (p : ℤ)^r ∣ act (F^(k+2)) W 0 := by
    rw [he, act_add_right, act_add_right, act_add_right, act_int_mul]
    exact dvd_add (dvd_add (dvd_add d1 d2) d3) (dvd_mul_right _ _)
  have hd := dvd_act_of_pointwise (F^k) (act (F^2) W - H.coeff) 0 ((p : ℤ)^r) hW
  rw [act_sub_right, ← act_mul, ← pow_add, act_coeff] at hd
  exact (dvd_sub dW hd).trans (by rw [sub_sub_cancel])


end A329105.CartierResidue

-- ===== CartierAction =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]

noncomputable def dilate {R : Type*} [CommSemiring R] (p : ℕ) :
    AddMonoidAlgebra R G →+* AddMonoidAlgebra R G :=
  AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom p)

/-- The formal-coefficient Cartier operation does not require the coefficient
function to have finite support. -/
def select (p : ℕ) (v : G → ℤ) (e : G) : ℤ := v (p • e)

lemma select_comp (p q : ℕ) (v : G → ℤ) :
    select p (select q v) = select (p*q) v := by
  funext e
  simp only [select, smul_smul, Nat.mul_comm q p]

theorem cartierCondition_iff_select (p r : ℕ) (W : XYZ → ℤ) :
    CartierCondition p r W ↔ ∀ s ≤ r, ∀ e : XYZ, (p : ℤ)^s ∣ select (p^s) W e := by
  constructor
  · intro h s hs e
    apply h s hs (p^s • e)
    · change (p : ℤ)^s ∣ (p^s : ℕ) • e.1
      simp
    · change (p : ℤ)^s ∣ (p^s : ℕ) • e.2.1
      simp
    · change (p : ℤ)^s ∣ (p^s : ℕ) • e.2.2
      simp
  · intro h s hs e hx hy hz
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    obtain ⟨z, hz⟩ := hz
    have he : e = (p^s : ℕ) • (x,y,z) := by
      apply Prod.ext
      · change e.1 = (p^s : ℕ) • x
        simpa only [nsmul_eq_mul, Nat.cast_pow] using hx
      · apply Prod.ext
        · change e.2.1 = (p^s : ℕ) • y
          simpa only [nsmul_eq_mul, Nat.cast_pow] using hy
        · change e.2.2 = (p^s : ℕ) • z
          simpa only [nsmul_eq_mul, Nat.cast_pow] using hz
    rw [he]
    exact h s hs (x,y,z)

lemma select_act (p : ℕ) (f : Laurent G) (v : G → ℤ) (e : G) :
    select p (act (dilate p f) v) e = act f (select p v) e := by
  induction f using induction_single_add with
  | hs a c => simp [dilate, mapDomain_single, select, smul_sub]
  | ha f g hf hg => simp only [map_add, select, act_add] at hf hg ⊢; rw [hf, hg]

lemma dilate_frobenius_zmod (p : ℕ) [Fact p.Prime] (f : Laurent G) :
    AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (f^p) =
      AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (dilate p f) := by
  have : CharP (AddMonoidAlgebra (ZMod p) G) p :=
    charP_of_injective_algebraMap' (ZMod p) p
  induction f using induction_single_add with
  | hs a c => simp [dilate, mapDomain_single, single_pow, ZMod.pow_card]
  | ha f g hf hg =>
    simp only [map_add, map_pow] at hf hg ⊢
    rw [add_pow_char, hf, hg]

lemma dvd_frobenius_coeff (p : ℕ) (hp : p.Prime) (f : Laurent G) (e : G) :
    (p : ℤ) ∣ (dilate p f - f^p).coeff e := by
  have : Fact p.Prime := ⟨hp⟩
  have he := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff e)
    (dilate_frobenius_zmod p f)
  simp only [coeff_mapRingHom, Int.coe_castRingHom] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  simpa only [coeff_sub, Finsupp.sub_apply, Int.cast_sub, sub_eq_zero] using he.symm

@[simp] lemma act_sub_left (f g : Laurent G) (v : G → ℤ) (e : G) :
    act (f-g) v e = act f v e - act g v e := by
  have h := act_add (f-g) g v e
  rw [sub_add_cancel] at h
  omega

private lemma dvd_act_left (m : ℤ) (f : Laurent G) (v : G → ℤ) (e : G)
    (h : ∀ a, m ∣ f.coeff a) : m ∣ act f v e :=
  Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (h a) _

private lemma dvd_act_sq (m : ℤ) (f : Laurent G) (v : G → ℤ) (e : G)
    (h : ∀ a, m ∣ f.coeff a) : m^2 ∣ act (f^2) v e := by
  rw [pow_two f, act_mul]
  apply Finset.dvd_sum
  intro a _
  simpa only [pow_two] using mul_dvd_mul (h a) (dvd_act_left m f v (e-a) h)

/-- Finite second-order Cartier congruence for a pole-two numerator. After
multiplying by `F²` the expression involves only two strided polynomials.
It holds for an arbitrary coefficient solution modulo p², before imposing
any support bound or using an inverse of F. -/
theorem select_pole_two (p : ℕ) (hp : p.Prime) (F H : Laurent G) (W : G → ℤ)
    (hW : ∀ e, (p : ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e : G) :
    (p : ℤ)^2 ∣ act (F^2) (select p W) e -
      (2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e) := by
  let D := dilate p F
  let P := F^p
  let L := (2*D-P)*F^(p-2)
  have hF : D^2 = L*F^2 + (D-P)^2 := by
    have hpow : F^(p-2)*F^2 = P := by
      rw [← pow_add, Nat.sub_add_cancel hp.two_le]
    rw [show L*F^2=(2*D-P)*P from calc
      L*F^2 = (2*D-P)*(F^(p-2)*F^2) := mul_assoc _ _ _
      _ = (2*D-P)*P := congrArg (fun Q => (2*D-P)*Q) hpow]
    ring
  have hl : (p : ℤ)^2 ∣ act (L*F^2) W (p • e) - (L*H).coeff (p • e) := by
    have hh := dvd_act_of_pointwise L (act (F^2) W - H.coeff) (p • e) ((p:ℤ)^2) hW
    rwa [act_sub_right, ← act_mul, act_coeff] at hh
  have herr := dvd_act_sq ((p:ℤ)) (D-P) W (p • e) (dvd_frobenius_coeff p hp F)
  have hh : (p : ℤ)^2 ∣ act (D^2) W (p • e) - (L*H).coeff (p • e) := by
    rw [hF, act_add, add_sub_right_comm]
    exact dvd_add hl herr
  have hL : L*H = 2*(D*(F^(p-2)*H)) - F^(2*p-2)*H := by
    have hpow : F^p*F^(p-2) = F^(2*p-2) := by
      rw [← pow_add, show p+(p-2)=2*p-2 by have := hp.two_le; omega]
    rw [← hpow]
    dsimp [L,P]
    ring
  have hselect : (L*H).coeff (p • e) =
      2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e := by
    rw [hL, coeff_sub, Finsupp.sub_apply]
    change (((2 : ℤ) : Laurent G)*(D*(F^(p-2)*H))).coeff (p • e) - _ = _
    rw [coeff_int_mul, ← act_coeff]
    change 2*select p (act (dilate p F) (F^(p-2)*H).coeff) e - _ = _
    rw [select_act]
    rfl
  rw [hselect] at hh
  change (p : ℤ)^2 ∣ select p (act ((dilate p F)^2) W) e - _ at hh
  rwa [← map_pow, select_act] at hh


open scoped Pointwise

/-- Support in the lattice cube of the given radius. -/
def InBox (f : Laurent XYZ) (r : ℕ) : Prop :=
  ∀ e, f.coeff e ≠ 0 → e.1.natAbs ≤ r ∧ e.2.1.natAbs ≤ r ∧ e.2.2.natAbs ≤ r

lemma InBox.mul {f g : Laurent XYZ} {r s : ℕ} (hf : InBox f r) (hg : InBox g s) :
    InBox (f*g) (r+s) := by
  intro e hne
  have h := support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hne)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 h
  obtain ⟨a₁, a₂, a₃⟩ := hf a (Finsupp.mem_support_iff.mp ha)
  obtain ⟨b₁, b₂, b₃⟩ := hg b (Finsupp.mem_support_iff.mp hb)
  exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add a₁ b₁),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₂ b₂),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₃ b₃)⟩

lemma InBox.pow {f : Laurent XYZ} (h : InBox f 1) (k : ℕ) : InBox (f^k) k := by
  induction k with
  | zero =>
    intro e hn
    by_cases hz : e = 0
    · subst e; simp
    · exfalso
      apply hn
      rw [pow_zero]
      change (single (0 : XYZ) 1 : Laurent XYZ).coeff e = 0
      simp [coeff_single, Ne.symm hz]
  | succ k ih => simpa only [pow_succ] using ih.mul h

lemma select_scalar_of_box {f : Laurent XYZ} {k p : ℕ} (hb : InBox f k) (hk : k < p) :
    select p f.coeff = (single (0 : XYZ) (f.coeff 0) : Laurent XYZ).coeff := by
  classical
  funext e
  by_cases he : e = 0
  · subst e; simp [select]
  · have hh : f.coeff (p • e) = 0 := by
      by_contra hn
      have h := hb (p • e) hn
      change (p • e.1).natAbs ≤ k ∧ (p • e.2.1).natAbs ≤ k ∧ (p • e.2.2).natAbs ≤ k at h
      simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
      have hvan : ∀ a : ℤ, p*a.natAbs ≤ k → a = 0 := by
        intro a ha
        by_contra hne
        have h₀ : 1 ≤ a.natAbs := by
          have h₀ : a.natAbs ≠ 0 := fun h₀ => hne (Int.natAbs_eq_zero.mp h₀)
          omega
        have h₁ := Nat.mul_le_mul_left p h₀
        omega
      exact he (Prod.ext (hvan _ h.1) (Prod.ext (hvan _ h.2.1) (hvan _ h.2.2)))
    rw [select, hh]
    simp [coeff_single, Ne.symm he]

/-- The form of the second-order Cartier congruence used by the finite
certificates: the smaller strided polynomial is a single constant. -/
theorem select_pole_two_box (p : ℕ) (hp : p.Prime) (F H : Laurent XYZ) (W : XYZ → ℤ)
    (hf : InBox F 1) (hh : InBox H 1)
    (hW : ∀ e, (p : ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e : XYZ) :
    (p : ℤ)^2 ∣ act (F^2) (select p W) e -
      (2*(F^(p-2)*H).coeff 0 * F.coeff e - select p (F^(2*p-2)*H).coeff e) := by
  have hb : InBox (F^(p-2)*H) (p-2+1) := (hf.pow _).mul hh
  have hs := select_scalar_of_box hb (show p-2+1 < p by have := hp.two_le; omega)
  have ht := select_pole_two p hp F H W hW e
  rw [hs, act_coeff, coeff_mul_single_apply, neg_zero, add_zero] at ht
  convert ht using 1
  ring

end A329105.CartierResidue

-- ===== CartierInverse =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]

/-- Coefficient functions bounded above for an integral weight. -/
def AtMost (w : G →+ ℤ) (b : ℤ) (v : G → ℤ) : Prop :=
  ∀ e, b < w e → v e = 0

lemma AtMost.mono {w : G →+ ℤ} {b c : ℤ} {v : G → ℤ}
    (h : AtMost w b v) (hbc : b ≤ c) : AtMost w c v :=
  fun e he => h e (hbc.trans_lt he)

lemma AtMost.sub {w : G →+ ℤ} {b : ℤ} {v v' : G → ℤ}
    (h : AtMost w b v) (h' : AtMost w b v') : AtMost w b (v-v') := by
  intro e he
  simp [h e he, h' e he]

lemma AtMost.act {w : G →+ ℤ} {a b : ℤ} {f : Laurent G} {v : G → ℤ}
    (hf : AtMost w a f.coeff) (hv : AtMost w b v) : AtMost w (a+b) (act f v) := by
  classical
  intro e he
  apply Finset.sum_eq_zero
  intro t ht
  have hta : w t ≤ a := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp ht) (hf t h)
  have het : b < w (e-t) := by rw [map_sub]; omega
  change f.coeff t * v (e-t) = 0
  rw [hv _ het, mul_zero]

lemma AtMost.single (w : G →+ ℤ) (t : G) (c : ℤ) :
    AtMost w (w t) (single t c : Laurent G).coeff := by
  classical
  intro e he
  have ht : t ≠ e := by intro h; rw [h] at he; exact (lt_irrefl _ he)
  simp only [coeff_single, Finsupp.single_apply, ht, if_false]

lemma AtMost.one (w : G →+ ℤ) : AtMost w 0 (1 : Laurent G).coeff := by
  change AtMost w 0 (AddMonoidAlgebra.single 0 1 : Laurent G).coeff
  simpa only [map_zero] using AtMost.single w 0 1

lemma AtMost.pow {w : G →+ ℤ} {a : ℤ} {f : Laurent G}
    (hf : AtMost w a f.coeff) (n : ℕ) : AtMost w ((n : ℤ)*a) (f^n).coeff := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using AtMost.one w
  | succ n ih =>
    have h := ih.act hf
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact fun e he => (act_coeff (f^n) f e).symm.trans (h e he)

lemma act_sum_left {ι : Type*} (s : Finset ι) (f : ι → Laurent G) (v : G → ℤ) (e : G) :
    act (∑ i ∈ s, f i) v e = ∑ i ∈ s, act (f i) v e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act]
  | @insert a s ha ih => simp [ha, ih]

/-- Geometric inversion at a negative-weight remainder. The coefficient uses
only terms that can reach its weight. -/
noncomputable def geomInverse (w : G →+ ℤ) (R : Laurent G) (b : ℤ)
    (v : G → ℤ) (e : G) : ℤ :=
  ∑ i ∈ Finset.range ((b-w e).toNat+1), act (R^i) v e

private lemma geom_term_vanish {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) {e : G} {i : ℕ}
    (hi : b - w e < i) : act (R^i) v e = 0 := by
  apply (hR.pow i).act hv
  omega

lemma geomInverse_truncate {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) {e : G} {n : ℕ}
    (hn : b - w e < n) :
    geomInverse w R b v e = act (∑ i ∈ Finset.range n, R^i) v e := by
  rw [act_sum_left, geomInverse]
  let m := (b-w e).toNat+1
  have hm : b-w e < m := by dsimp [m]; omega
  rcases le_total m n with h | h
  · apply Finset.sum_subset (Finset.range_subset_range.mpr h)
    intro i _ hi
    apply geom_term_vanish hR hv
    have hi' : m ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
    omega
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr h)
    intro i _ hi
    apply geom_term_vanish hR hv
    have hi' : n ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
    omega

lemma geomInverse_bound {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) :
    AtMost w b (geomInverse w R b v) := by
  intro e he
  rw [geomInverse_truncate hR hv (n := 1) (by omega)]
  simp [hv _ he]

/-- Convolution with `1-R` inverts the coefficientwise geometric expansion. -/
theorem act_geomInverse {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) :
    act (1-R) (geomInverse w R b v) = v := by
  classical
  funext e
  let n := (b-w e).toNat+1
  let S : Laurent G := ∑ i ∈ Finset.range n, R^i
  have hn : b-w e < n := by dsimp [n]; omega
  have h0 := (AtMost.one w).sub (hR.mono (by decide : (-1 : ℤ) ≤ 0))
  have htr : act (1-R) (geomInverse w R b v) e = act (1-R) (act S v) e := by
    change (1-R).coeff.sum (fun a c => c * geomInverse w R b v (e-a)) =
      (1-R).coeff.sum (fun a c => c * act S v (e-a))
    apply Finset.sum_congr rfl
    intro a ha
    change (1-R).coeff a * geomInverse w R b v (e-a) = (1-R).coeff a * act S v (e-a)
    congr 1
    have ha' : w a ≤ 0 := by
      by_contra! hh
      exact (Finsupp.mem_support_iff.mp ha) (h0 a hh)
    exact geomInverse_truncate hR hv (show b-w (e-a) < n by rw [map_sub]; omega)
  rw [htr, ← act_mul, mul_comm (1-R) S, show S*(1-R)=1-R^n from geom_sum_mul_neg R n,
    act_sub_left, act_one, geom_term_vanish hR hv hn, sub_zero]

lemma bounded_solution_unique {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v)
    (h0 : act (1-R) v = 0) : v = 0 := by
  have h : ∀ e, v e = act R v e := by
    intro e
    have he := congrFun h0 e
    rw [act_sub_left, act_one, Pi.zero_apply] at he
    omega
  have hn : ∀ n : ℕ, ∀ e, v e = act (R^n) v e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro e
      rw [pow_succ, act_mul, show act R v = v from (funext h).symm]
      exact ih e
  funext e
  let n := (b-w e).toNat+1
  rw [hn n e, geom_term_vanish hR hv (show b-w e < n by dsimp [n]; omega)]
  rfl

def Bounded (w : G →+ ℤ) (v : G → ℤ) : Prop := ∃ b, AtMost w b v

lemma Bounded.sub {w : G →+ ℤ} {v v' : G → ℤ}
    (hv : Bounded w v) (hv' : Bounded w v') : Bounded w (v-v') := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hv'
  exact ⟨max a b, (ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩

/-- A Laurent polynomial whose unique top-weight monomial has coefficient one. -/
structure MonicVertex (w : G →+ ℤ) (F : Laurent G) where
  u : G
  R : Laurent G
  lower : AtMost w (-1) R.coeff
  factor : F = single u 1 * (1-R)

noncomputable def MonicVertex.of_top (w : G →+ ℤ) (F : Laurent G) (u : G)
    (hu : F.coeff u = 1) (htop : ∀ e, w u ≤ w e → e ≠ u → F.coeff e = 0) :
    MonicVertex w F := by
  classical
  let R : Laurent G := 1 - single (-u) 1 * F
  refine ⟨u, R, ?_, ?_⟩
  · intro e he
    have hprod : (single (-u) 1 * F).coeff e = F.coeff (u+e) := by
      rw [coeff_single_mul_apply, neg_neg, one_mul]
    change (1 - single (-u) 1 * F).coeff e = 0
    rw [coeff_sub, Finsupp.sub_apply, hprod]
    change (single 0 1 : Laurent G).coeff e - _ = 0
    by_cases hz : e = 0
    · subst e; simp [hu]
    · rw [show F.coeff (u+e) = 0 from htop _ (by rw [map_add]; omega) (by simpa using hz)]
      simp [coeff_single, Ne.symm hz]
  · dsimp [R]
    rw [sub_sub_cancel, ← mul_assoc, single_mul_single, add_neg_cancel, one_mul]
    change F = 1*F
    rw [one_mul]

lemma Bounded.coeff (w : G →+ ℤ) (F : Laurent G) : Bounded w F.coeff := by
  classical
  refine ⟨(∑ e ∈ F.coeff.support, (w e).natAbs : ℕ), ?_⟩
  intro e he
  by_contra hn
  have h := Finset.single_le_sum (f := fun a => (w a).natAbs)
    (fun a _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
  omega

lemma Bounded.act {w : G →+ ℤ} {v : G → ℤ} (f : Laurent G) (hv : Bounded w v) :
    Bounded w (act f v) := by
  obtain ⟨a, ha⟩ := Bounded.coeff w f
  obtain ⟨b, hb⟩ := hv
  exact ⟨a+b, ha.act hb⟩

theorem MonicVertex.solve {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) :
    ∃ V, Bounded w V ∧ act F V = v := by
  let T : Laurent G := single (-hF.u) 1
  obtain ⟨b, hb⟩ := hv.act T
  refine ⟨geomInverse w hF.R b (act T v), ⟨b, geomInverse_bound hF.lower hb⟩, ?_⟩
  funext e
  calc
    act F (geomInverse w hF.R b (act T v)) e =
        act (single hF.u 1 * (1-hF.R)) (geomInverse w hF.R b (act T v)) e :=
      congrArg (fun Q => act Q (geomInverse w hF.R b (act T v)) e) hF.factor
    _ = v e := by
      rw [act_mul, act_geomInverse hF.lower hb, ← act_mul]
      simp [T, single_mul_single]

theorem MonicVertex.cancel_dvd {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (m : ℤ)
    (hd : ∀ e, m ∣ act F v e) : ∀ e, m ∣ v e := by
  let S := act (1-hF.R) v
  have hS : ∀ e, m ∣ S e := by
    intro e
    have h := hd (e+hF.u)
    have he := congrArg (fun Q => act Q v (e+hF.u)) hF.factor
    rw [act_mul, act_single, one_mul, add_sub_cancel_right] at he
    rw [he] at h
    exact h
  obtain ⟨a, ha⟩ := hv.act (1-hF.R)
  let V := geomInverse w hF.R a S
  have hV : Bounded w V := ⟨a, geomInverse_bound hF.lower ha⟩
  have hvV : Bounded w (v-V) := hv.sub hV
  have hV0 : act (1-hF.R) (v-V) = 0 := by
    funext e
    rw [act_sub_right, show act (1-hF.R) V = S from act_geomInverse hF.lower ha]
    exact sub_self _
  obtain ⟨b, hb⟩ := hvV
  have hv' : v = V := sub_eq_zero.mp (bounded_solution_unique hF.lower hb hV0)
  intro e
  rw [hv', show V e = geomInverse w hF.R a S e from rfl, geomInverse]
  exact Finset.dvd_sum fun n _ => dvd_act_of_pointwise (hF.R^n) S e m hS

theorem MonicVertex.solve_pow {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (k : ℕ) :
    ∃ V, Bounded w V ∧ act (F^k) V = v := by
  induction k with
  | zero => exact ⟨v, hv, by funext e; simp⟩
  | succ k ih =>
    obtain ⟨V, hV, hk⟩ := ih
    obtain ⟨Z,hZ,hz⟩ := hF.solve hV
    exact ⟨Z, hZ, by funext e; rw [pow_succ, act_mul, hz, hk]⟩

theorem MonicVertex.cancel_pow_dvd {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (m : ℤ) (k : ℕ)
    (hd : ∀ e, m ∣ act (F^k) v e) : ∀ e, m ∣ v e := by
  induction k with
  | zero => simpa only [pow_zero, act_one] using hd
  | succ k ih =>
    have h : ∀ e, m ∣ act F (act (F^k) v) e := by
      intro e
      rw [← act_mul, ← pow_succ']
      exact hd e
    exact ih (hF.cancel_dvd (hv.act _) m h)

end A329105.CartierResidue

-- ===== CartierLifting =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def pole {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    (k : ℕ) (H : Laurent G) : G → ℤ :=
  Classical.choose (hF.solve_pow (Bounded.coeff w H) k)

lemma pole_bounded {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    (k : ℕ) (H : Laurent G) : Bounded w (pole hF k H) :=
  (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).1

@[simp] lemma act_pole {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    (k : ℕ) (H : Laurent G) : act (F^k) (pole hF k H) = H.coeff :=
  (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).2

lemma act_pole_of_le {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    {k n : ℕ} (hkn : k ≤ n) (H : Laurent G) :
    act (F^n) (pole hF k H) = (F^(n-k)*H).coeff := by
  funext e
  have he : F^n = F^(n-k)*F^k := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [he, act_mul, act_pole, act_coeff]

lemma Bounded.select {w : G →+ ℤ} {v : G → ℤ} (h : Bounded w v) {p : ℕ} (hp : 0 < p) :
    Bounded w (select p v) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨max b 0, fun e he => hb _ ?_⟩
  rw [map_nsmul, nsmul_eq_mul]
  have he0 : 0 ≤ w e := (le_max_right b 0).trans he.le
  have hep : 1 ≤ (p:ℤ) := by exact_mod_cast hp
  exact ((le_max_left b 0).trans_lt he).trans_le (by
    simpa using mul_le_mul_of_nonneg_right hep he0)

lemma Bounded.sum {ι : Type*} (s : Finset ι) {w : G →+ ℤ} (f : ι → G → ℤ)
    (hf : ∀ i ∈ s, Bounded w (f i)) : Bounded w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [AtMost]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨b,hb⟩ := hf a (Finset.mem_insert_self _ _)
    obtain ⟨c,hc⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨max b c, fun e he => ?_⟩
    simp only [Pi.add_apply, hb e ((le_max_left b c).trans_lt he),
      hc e ((le_max_right b c).trans_lt he), zero_add]

lemma Bounded.const_mul {w : G →+ ℤ} {v : G → ℤ} (h : Bounded w v) (c : ℤ) :
    Bounded w (fun e => c * v e) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b, fun e he => by change c*v e = 0; rw [hb e he, mul_zero]⟩

lemma act_sum_right {ι : Type*} (s : Finset ι) (f : Laurent G) (v : ι → G → ℤ) (e : G) :
    act f (∑ i ∈ s, v i) e = ∑ i ∈ s, act f (v i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, act_add_right, ih]

lemma coeff_select_poly (p : ℕ) (hp : p ≠ 0) : Function.Injective (fun e : XYZ => p • e) := by
  intro a b hab
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  have hx : p • a₁ = p • b₁ := congrArg Prod.fst hab
  have hy : p • a₂ = p • b₂ := congrArg (fun e : XYZ => e.2.1) hab
  have hz : p • a₃ = p • b₃ := congrArg (fun e : XYZ => e.2.2) hab
  simp only [nsmul_eq_mul] at hx hy hz
  have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp
  exact Prod.ext (mul_left_cancel₀ hpn hx) (Prod.ext (mul_left_cancel₀ hpn hy) (mul_left_cancel₀ hpn hz))

noncomputable def stride (p : ℕ) (hp : p ≠ 0) (f : Laurent XYZ) : Laurent XYZ :=
  ofCoeff (Finsupp.comapDomain (fun e => p • e) f.coeff (coeff_select_poly p hp).injOn)

@[simp] lemma stride_coeff (p : ℕ) (hp : p ≠ 0) (f : Laurent XYZ) :
    (stride p hp f).coeff = select p f.coeff := rfl

lemma InBox.stride {p m : ℕ} (hp : 0 < p) (hm : 0 < m) {F : Laurent XYZ}
    (hb : InBox F (p*m-1)) : InBox (stride p hp.ne' F) (m-1) := by
  intro e he
  have hh := hb (p • e) he
  change (p • e.1).natAbs ≤ p*m-1 ∧ (p • e.2.1).natAbs ≤ p*m-1 ∧
    (p • e.2.2).natAbs ≤ p*m-1 at hh
  simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hh
  have bound : ∀ a : ℕ, p*a ≤ p*m-1 → a ≤ m-1 := by
    intro a ha
    by_contra! h
    have hl := Nat.mul_le_mul_left p (show m ≤ a by omega)
    have hp0 : 0 < p*m := Nat.mul_pos hp hm
    omega
  exact ⟨bound _ hh.1, bound _ hh.2.1, bound _ hh.2.2⟩

/-- The Frobenius correction is an integral Laurent polynomial. -/
noncomputable def correction (p : ℕ) (F : Laurent G) : Laurent G :=
  ofCoeff ((dilate p F - F^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp))

lemma correction_eq (p : ℕ) (hp : p.Prime) (F : Laurent G) :
    F^p = dilate p F - ((p:ℤ) : Laurent G)*correction p F := by
  ext e
  have hd := dvd_frobenius_coeff p hp F e
  have hh : (correction p F).coeff e = (dilate p F - F^p).coeff e / (p:ℤ) :=
    Finsupp.mapRange_apply (hf := by simp)
  simp only [coeff_sub, Finsupp.sub_apply, coeff_int_mul, hh] at hd ⊢
  rw [Int.mul_ediv_cancel' hd]
  ring

lemma select_sub (p : ℕ) (v v' : G → ℤ) (e : G) : select p (v-v') e =
    select p v e - select p v' e := rfl

/-- The sum of the choices of powers in a product of truncated geometric sums. -/
def shiftSum {l r : ℕ} (a : Fin l → Fin r) : ℕ := ∑ i, (a i).val

lemma shiftSum_le {l r : ℕ} (a : Fin l → Fin r) : shiftSum a ≤ l*(r-1) := by
  unfold shiftSum
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin l => r-1)
    (fun i _ => show (a i).val ≤ r-1 by have := (a i).isLt; omega)

lemma homogeneous_geom_pow {R : Type*} [CommRing R] (T D : R) (l r : ℕ) :
    (∑ i : Fin r, T^(i.val)*D^(r-1-i.val))^l =
      ∑ a : Fin l → Fin r, T^(shiftSum a)*D^(l*(r-1)-shiftSum a) := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, shiftSum]
  have hsum : (∑ i, (r-1-(a i).val)) = l*(r-1) - (∑ i, (a i).val) := by
    rw [Finset.sum_tsub_distrib]
    · simp
    · intro i _; have := (a i).isLt; omega
  rw [hsum]

lemma dvd_act_polynomial (m : ℤ) (R : Laurent G) (V : G → ℤ) (e : G)
    (h : (m : Laurent G) ∣ R) : m ∣ act R V e := by
  obtain ⟨Q,hQ⟩ := h
  rw [hQ, ← zsmul_eq_mul, act_zsmul_left]
  exact dvd_mul_right _ _

/-- A finite formula for the Cartier image of a pole at any positive pole order
and at any positive precision. The sum is over choices from truncated geometric
series; no division by factorials or coefficients takes place. -/
theorem pole_cartier_expansion {w : XYZ →+ ℤ} {F : Laurent XYZ} (hF : MonicVertex w F)
    (p : ℕ) (hp : p.Prime) (k l r : ℕ) (hkl : k ≤ p*l) (hr : 0 < r)
    (H : Laurent XYZ) (e : XYZ) :
    (p : ℤ)^r ∣ select p (pole hF k H) e -
      ∑ a : Fin l → Fin r, (p : ℤ)^(shiftSum a) *
        pole hF (l+shiftSum a)
          (stride p hp.ne_zero (correction p F ^ shiftSum a * (F^(p*l-k)*H))) e := by
  classical
  let D := dilate p F
  let E := correction p F
  let T : Laurent XYZ := ((p:ℤ):Laurent XYZ)*E
  let A := F^(p*l-k)*H
  let n := l*(r-1)
  let N := l+n
  let S : Laurent XYZ := ∑ i : Fin r, T^(i.val)*D^(r-1-i.val)
  let V := pole hF k H
  let term (a : Fin l → Fin r) : XYZ → ℤ :=
    fun e => (p : ℤ)^shiftSum a * pole hF (l+shiftSum a)
      (stride p hp.ne_zero (E^shiftSum a*A)) e
  let W : XYZ → ℤ := ∑ a, term a
  have hDN : N = r*l := by
    dsimp [N,n]
    rw [Nat.add_comm l, ← Nat.mul_succ, show (r-1).succ=r by omega, Nat.mul_comm]
  have hSt : (D-T)*S = D^r-T^r := by
    dsimp only [S]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => T^i*D^(r-1-i))]
    exact (Commute.all T D).mul_neg_geom_sum₂ r
  have hfd : ((↑((p:ℤ)^r)) : Laurent XYZ) ∣ D^N - (F^(p*l))*S^l := by
    rw [hDN, pow_mul D, pow_mul F p l, correction_eq p hp F, ← mul_pow, hSt]
    apply Dvd.dvd.trans _ ((Commute.all (D^r) (D^r-T^r)).sub_dvd_pow_sub_pow l)
    rw [sub_sub_cancel, show T^r = ((↑((p:ℤ)^r)) : Laurent XYZ)*E^r from by
      simp [T, mul_pow]]
    exact dvd_mul_right _ _
  have hnum : ∀ x, (p : ℤ)^r ∣ act (D^N) V x - (S^l*A).coeff x := by
    intro x
    have hh := dvd_act_polynomial _ _ V x hfd
    rw [act_sub_left, mul_comm (F^(p*l)) (S^l), act_mul, act_pole_of_le hF hkl H,
      act_coeff] at hh
    exact hh
  have hb : Bounded w (select p V - W) :=
    ((pole_bounded hF k H).select hp.pos).sub (Bounded.sum Finset.univ term (fun a _ =>
      (pole_bounded hF _ _).const_mul _))
  have hd : ∀ x, (p : ℤ)^r ∣ act (F^N) (select p V - W) x := by
    intro x
    have h := hnum (p • x)
    have hL : act (D^N) V (p • x) = act (F^N) (select p V) x := by
      change select p (act ((dilate p F)^N) V) x = _
      rw [← map_pow, select_act]
    have hR : (S^l*A).coeff (p • x) = act (F^N) W x := by
      change (S^l*A).coeff (p • x) = act (F^N) (∑ a, term a) x
      have hS : S^l = ∑ a : Fin l → Fin r, T^(shiftSum a)*D^(n-shiftSum a) :=
        homogeneous_geom_pow T D l r
      rw [hS, Finset.sum_mul, coeff_sum,
        Finsupp.finsetSum_apply, act_sum_right]
      apply Finset.sum_congr rfl
      intro a _
      let j := shiftSum a
      have hj : j ≤ n := shiftSum_le a
      have hjN : l+j ≤ N := by dsimp [N]; omega
      have heN : N-(l+j)=n-j := by dsimp [N]; omega
      have hrearrange : T^j*D^(n-j)*A =
          ((↑((p:ℤ)^j)) : Laurent XYZ)*(D^(n-j)*(E^j*A)) := by
        simp only [T, mul_pow, Int.cast_pow]
        ring
      change (T^j*D^(n-j)*A).coeff (p • x) =
        act (F^N) (fun y => (p:ℤ)^j*pole hF (l+j) (stride p hp.ne_zero (E^j*A)) y) x
      rw [hrearrange, coeff_int_mul, ← act_coeff, act_int_mul, act_pole_of_le hF hjN,
        heN, ← act_coeff, stride_coeff]
      congr 1
      change select p (act ((dilate p F)^(n-j)) (E^j*A).coeff) x = _
      rw [← map_pow, select_act]
    rwa [hL, hR, ← act_sub_right] at h
  have h := hF.cancel_pow_dvd hb ((p:ℤ)^r) N hd e
  simpa only [Pi.sub_apply, V, W, Finset.sum_apply, term, E, A] using h

end A329105.CartierResidue

-- ===== CartierWeights =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
open scoped BigOperators

variable {w : XYZ →+ ℤ} {F : Laurent XYZ}

lemma InBox.mono {f : Laurent XYZ} {a b : ℕ} (h : InBox f a) (hab : a ≤ b) : InBox f b := by
  intro e he
  obtain ⟨h₁,h₂,h₃⟩ := h e he
  exact ⟨h₁.trans hab,h₂.trans hab,h₃.trans hab⟩

lemma InBox.pow_support {f : Laurent XYZ} {a : ℕ} (h : InBox f a) (k : ℕ) :
    InBox (f^k) (k*a) := by
  induction k with
  | zero => simpa only [zero_mul, pow_zero] using InBox.pow (f := (0 : Laurent XYZ)) (by
      intro e he
      exact (he (by rfl)).elim) 0
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

lemma InBox.sub {f g : Laurent XYZ} {r : ℕ} (hf : InBox f r) (hg : InBox g r) :
    InBox (f-g) r := by
  intro e he
  by_cases h : f.coeff e = 0
  · apply hg
    intro h'
    apply he
    rw [coeff_sub, Finsupp.sub_apply, h, h', sub_zero]
  · exact hf e h

lemma InBox.dilate {f : Laurent XYZ} {p a : ℕ} (hp : p ≠ 0) (h : InBox f a) :
    InBox (dilate p f) (p*a) := by
  intro e he
  let E : XYZ ↪ XYZ := ⟨fun e => p • e, coeff_select_poly p hp⟩
  have he' : e ∈ (f.coeff.mapDomain E).support := Finsupp.mem_support_iff.mpr he
  rw [Finsupp.support_mapDomain_embedding] at he'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he'
  obtain ⟨h₁,h₂,h₃⟩ := h u (Finsupp.mem_support_iff.mp hu)
  change (p • u.1).natAbs ≤ p*a ∧ (p • u.2.1).natAbs ≤ p*a ∧ (p • u.2.2).natAbs ≤ p*a
  simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨Nat.mul_le_mul_left p h₁, Nat.mul_le_mul_left p h₂, Nat.mul_le_mul_left p h₃⟩

lemma InBox.correction {f : Laurent XYZ} {p : ℕ} (hp : p ≠ 0) (h : InBox f 1) :
    InBox (correction p f) p := by
  intro e he
  have hD : InBox (CartierResidue.dilate p f) p := by simpa only [mul_one] using h.dilate hp
  have hd := hD.sub (h.pow p)
  apply hd
  intro he'
  apply he
  change ((CartierResidue.dilate p f - f^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp) : XYZ →₀ ℤ) e = 0
  rw [Finsupp.mapRange_apply, he', Int.zero_ediv]

lemma lift_numerator_box {p k l j : ℕ} (hp : p.Prime) (hk : 0 < k) (hl : 0 < l)
    (hkl : k ≤ p*l) (hf : InBox F 1) {H : Laurent XYZ} (hH : InBox H (k-1)) :
    InBox (stride p hp.ne_zero (correction p F^j * (F^(p*l-k)*H))) (l+j-1) := by
  apply InBox.stride hp.pos (by omega)
  have hb := ((hf.correction hp.ne_zero).pow_support j).mul ((hf.pow (p*l-k)).mul hH)
  rw [Nat.mul_add]
  have he : j*p+(p*l-k+(k-1)) = p*l+p*j-1 := by
    rw [Nat.mul_comm j p]
    omega
  rwa [← he]

/-- A coarse pole weight sufficient for the integral Cartier filtration.
Using this weight avoids factorial denominators. -/
def poleWeight (k : ℕ) : ℕ := (k-1)/3

def firstPole (p k : ℕ) : ℕ := (k-1)/p+1

lemma firstPole_bound {p k : ℕ} (hp : 0 < p) (hk : 0 < k) : k ≤ p*firstPole p k := by
  have hd := Nat.mod_add_div (k-1) p
  have hm := Nat.mod_lt (k-1) hp
  unfold firstPole
  rw [Nat.mul_add, mul_one]
  omega

lemma firstPole_pos (p k : ℕ) : 0 < firstPole p k := Nat.succ_pos _

lemma firstPole_one_of_le {p k : ℕ} (hk : 0 < k) (h : k ≤ p) : firstPole p k = 1 := by
  unfold firstPole
  rw [Nat.div_eq_of_lt (by omega), zero_add]

lemma weight_large_pole {p k : ℕ} (hp : 3 ≤ p) (hl : 1 < firstPole p k) :
    poleWeight (firstPole p k) + 1 ≤ poleWeight k := by
  have h := Nat.div_mul_le_self (k-1) p
  have h' := Nat.mul_le_mul_left ((k-1)/p) hp
  unfold firstPole at hl ⊢
  unfold poleWeight
  omega

lemma weight_correction {p k j : ℕ} (hp : 3 ≤ p) (hk : 0 < k) (hj : 0 < j) :
    poleWeight (firstPole p k+j) + 1 ≤ j+poleWeight k := by
  have h := Nat.div_mul_le_self (k-1) p
  have h' := Nat.mul_le_mul_left ((k-1)/p) hp
  rcases Nat.eq_or_lt_of_le hk with h₁ | h₂
  · subst k
    simp [firstPole, poleWeight]
    omega
  · have hl : firstPole p k + 1 ≤ k := by unfold firstPole; omega
    unfold poleWeight
    omega

lemma weight_low_remainder {j : ℕ} (hj : 2 ≤ j) : poleWeight (1+j)+2 ≤ j := by
  unfold poleWeight
  omega

lemma pole_eq {hF : MonicVertex w F} {k : ℕ} {H : Laurent XYZ} {V : XYZ → ℤ}
    (hV : Bounded w V) (he : act (F^k) V = H.coeff) : V = pole hF k H := by
  have hb := hV.sub (pole_bounded hF k H)
  have hd : ∀ e, (0:ℤ) ∣ act (F^k) (V-pole hF k H) e := by
    intro e
    rw [act_sub_right, he, act_pole, sub_self]
  funext e
  exact sub_eq_zero.mp (zero_dvd_iff.mp (hF.cancel_pow_dvd hb 0 k hd e))

lemma pole_const_mul (hF : MonicVertex w F) (k : ℕ) (H : Laurent XYZ) (z : ℤ) :
    pole hF k ((z : Laurent XYZ)*H) = fun e => z * pole hF k H e := by
  symm
  apply pole_eq ((pole_bounded hF k H).const_mul z)
  funext e
  rw [act_int_mul, act_pole, coeff_int_mul]

lemma pole_over_one (hF : MonicVertex w F) : pole hF 2 F = pole hF 1 1 := by
  symm
  apply pole_eq (pole_bounded hF 1 1)
  simpa using act_pole_of_le hF (by decide : 1≤2) (1 : Laurent XYZ)

end A329105.CartierResidue

-- ===== CartierIterates =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
open scoped BigOperators
variable {w : XYZ →+ ℤ} {F : Laurent XYZ}

lemma pole_add (hF : MonicVertex w F) (k : ℕ) (H J : Laurent XYZ) :
    pole hF k (H+J) = pole hF k H + pole hF k J := by
  symm
  apply pole_eq
  · obtain ⟨a,ha⟩ := pole_bounded hF k H
    obtain ⟨b,hb⟩ := pole_bounded hF k J
    refine ⟨max a b, fun e he => ?_⟩
    simp only [Pi.add_apply, ha e ((le_max_left a b).trans_lt he),
      hb e ((le_max_right a b).trans_lt he), add_zero]
  · funext e
    rw [act_add_right, act_pole, act_pole, coeff_add, Finsupp.add_apply]

lemma InBox.zero_eq_cast {H : Laurent XYZ} (h : InBox H 0) :
    H = ((H.coeff 0 : ℤ) : Laurent XYZ) := by
  classical
  ext e
  change H.coeff e = (single (0 : XYZ) (H.coeff 0) : Laurent XYZ).coeff e
  by_cases he : e = 0
  · subst e; simp
  · rw [coeff_single, Finsupp.single_apply, if_neg (Ne.symm he)]
    by_contra hn
    obtain ⟨hx,hy,hz⟩ := h e hn
    exact he (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
      (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hy))
        (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz))))

lemma cube_first_term {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k ≤ p)
    (hf : InBox F 1) {H : Laurent XYZ} (hH : InBox H (k-1)) :
    stride p hp.ne_zero (F^(p-k)*H) =
      ((F^(p-k)*H).coeff 0 : Laurent XYZ) := by
  have hb := (hf.pow (p-k)).mul hH
  have hb' : InBox (F^(p-k)*H) (p*1-1) := by
    simpa only [mul_one, show p-k+(k-1)=p-1 by omega] using hb
  have hs := (InBox.stride hp.pos (by decide : 0<1) hb').zero_eq_cast
  simpa only [stride_coeff, select, smul_zero] using hs

lemma pow_dvd_mul_of_weighted (P : ℤ) {u v s t : ℕ} {x : ℤ}
    (huv : u ≤ v) (hst : t ≤ (v-u)+s) (h : P^s ∣ P^u*x) : P^t ∣ P^v*x := by
  apply (pow_dvd_pow P hst).trans
  have hh := mul_dvd_mul (dvd_refl (P^(v-u))) h
  rw [← pow_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel huv] at hh
  exact hh

lemma pole_iterate_expansion (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
    (k l r n : ℕ) (hkl : k ≤ p*l) (hr : 0<r) (H : Laurent XYZ) (e : XYZ) :
    (p : ℤ)^r ∣ select (p^(n+1)) (pole hF k H) e -
      ∑ a : Fin l → Fin r, (p : ℤ)^shiftSum a *
        select (p^n) (pole hF (l+shiftSum a)
          (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e := by
  simpa only [select, smul_smul, pow_succ' p n] using
    pole_cartier_expansion hF p hp k l r hkl hr H ((p^n) • e)

/-- A finite certificate on pole-two numerators implies the iterated Cartier
congruence for every prime-power precision. `S` can be a finite list of lifts or
an entire subspace. The correction need only land in `S` modulo `p`. -/
theorem iterates_of_pole_two_certificate (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
    (hp5 : 3 ≤ p) (hbox : InBox F 1) (S : Laurent XYZ → Prop)
    (hseed : S F) (hS : ∀ H, S H → InBox H 1)
    (hzero : ∀ H, S H → (p : ℤ) ∣ (F^(p-2)*H).coeff 0)
    (hstep : ∀ H, S H → ∃ J Q : Laurent XYZ, S J ∧ InBox Q 1 ∧
      stride p hp.ne_zero (correction p F*(F^(p-2)*H)) = J+((p:ℤ):Laurent XYZ)*Q)
    (n : ℕ) :
    (∀ H, S H → ∀ e, (p : ℤ)^n ∣ select (p^n) (pole hF 2 H) e) ∧
    (∀ k : ℕ, 0<k → ∀ H, InBox H (k-1) → ∀ e,
      (p : ℤ)^(n-1) ∣ (p : ℤ)^poleWeight k * select (p^n) (pole hF k H) e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro H hH e
      have hex := pole_iterate_expansion hF p hp 2 1 (n+1) n (by omega) (by omega) H e
      refine dvd_add hex (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
      let j := shiftSum a
      let K := stride p hp.ne_zero (correction p F^j * (F^(p*1-2)*H))
      have hK : InBox K (1+j-1) := lift_numerator_box hp (by decide) (by decide)
        (by omega) hbox (hS H hH)
      change (p:ℤ)^(n+1) ∣ (p:ℤ)^j*select (p^n) (pole hF (1+j) K) e
      by_cases hj : j=0
      · have hb := cube_first_term hp (by decide : 0<2) (by omega : 2≤p) hbox (hS H hH)
        obtain ⟨b,hb0⟩ := hzero H hH
        have hK0 : K = ((F^(p-2)*H).coeff 0 : Laurent XYZ) := by
          simpa only [K, hj, pow_zero, one_mul, mul_one] using hb
        rw [hj, pow_zero, one_mul, add_zero, hK0]
        rw [← mul_one ((F^(p-2)*H).coeff 0 : Laurent XYZ), pole_const_mul, ← pole_over_one hF]
        change (p:ℤ)^(n+1) ∣ (F^(p-2)*H).coeff 0 * select (p^n) (pole hF 2 F) e
        rw [hb0, mul_assoc, pow_succ']
        exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih.1 F hseed e) _)
      by_cases hj1 : j=1
      · obtain ⟨J,Q,hJ,hQ,hK1⟩ := hstep H hH
        have heK : K = J+((p:ℤ):Laurent XYZ)*Q := by
          simpa only [K, hj1, pow_one, mul_one] using hK1
        rw [hj1, pow_one, heK, pole_add, pole_const_mul]
        change (p:ℤ)^(n+1) ∣ (p:ℤ)*(select (p^n) (pole hF 2 J) e +
          (p:ℤ)*select (p^n) (pole hF 2 Q) e)
        rw [mul_add]
        apply dvd_add
        · rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) (ih.1 J hJ e)
        · rw [← mul_assoc, ← pow_two]
          apply pow_dvd_mul_of_weighted (u := poleWeight 2) (s := n-1)
          · decide
          · have : poleWeight 2 = 0 := rfl
            omega
          · exact ih.2 2 (by decide) Q hQ e
      · apply pow_dvd_mul_of_weighted (u := poleWeight (1+j)) (s := n-1)
        · have hh := weight_low_remainder (j := j) (by omega); omega
        · have hh := weight_low_remainder (j := j) (by omega); omega
        · exact ih.2 _ (by omega) K hK e
    · intro k hk H hH e
      by_cases hn : n=0
      · simp [hn]
      let l := firstPole p k
      have hl : 0<l := firstPole_pos p k
      have hkl : k≤p*l := firstPole_bound hp.pos hk
      have hex := pole_iterate_expansion hF p hp k l (n+1) n hkl (by omega) H e
      have hex' : (p:ℤ)^n ∣ (p:ℤ)^poleWeight k *
          (select (p^(n+1)) (pole hF k H) e -
            ∑ a : Fin l → Fin (n+1), (p:ℤ)^shiftSum a *
              select (p^n) (pole hF (l+shiftSum a)
                (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e) :=
        dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans hex) _
      rw [mul_sub, Finset.mul_sum] at hex'
      refine dvd_add hex' (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
      let j := shiftSum a
      let K := stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))
      have hK : InBox K (l+j-1) := lift_numerator_box hp hk hl hkl hbox hH
      change (p:ℤ)^n ∣ (p:ℤ)^poleWeight k * ((p:ℤ)^j * select (p^n) (pole hF (l+j) K) e)
      by_cases hj : j=0
      · by_cases hl1 : l=1
        · have hb := cube_first_term hp hk (by simpa only [hl1,mul_one] using hkl) hbox hH
          have heK : K = ((F^(p-k)*H).coeff 0 : Laurent XYZ) := by
            simpa only [K, hj, hl1, pow_zero, one_mul, mul_one] using hb
          rw [hj, hl1, add_zero, pow_zero, one_mul, heK,
            ← mul_one ((F^(p-k)*H).coeff 0 : Laurent XYZ), pole_const_mul, ← pole_over_one hF]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (ih.1 F hseed e) _) _
        · rw [← mul_assoc, ← pow_add]
          have hh := weight_large_pole hp5 (show 1 < firstPole p k by change 1<l; omega)
          apply pow_dvd_mul_of_weighted (u := poleWeight (l+j)) (s := n-1)
          · simpa only [hj, add_zero] using (Nat.le_of_succ_le hh)
          · simp only [hj, add_zero]; change poleWeight l + 1 ≤ poleWeight k at hh; omega
          · exact ih.2 _ (by omega) K hK e
      · rw [← mul_assoc, ← pow_add]
        have hh := weight_correction hp5 hk (show 0<j by omega)
        change poleWeight (l+j)+1≤j+poleWeight k at hh
        apply pow_dvd_mul_of_weighted (u := poleWeight (l+j)) (s := n-1)
        · omega
        · omega
        · exact ih.2 _ (by omega) K hK e


/-- At a prime where the first Cartier functional vanishes on the whole cube,
every pole-two numerator in that cube satisfies the Cartier condition at every
precision. Only the single mod-p functional remains as a hypothesis. -/
theorem cartier_of_cube_vanishing (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
    (hp5 : 3 ≤ p) (hbox : InBox F 1)
    (hzero : ∀ H, InBox H 1 → (p : ℤ) ∣ (F^(p-2)*H).coeff 0)
    (H : Laurent XYZ) (hH : InBox H 1) (r : ℕ) :
    CartierCondition p r (pole hF 2 H) := by
  apply (cartierCondition_iff_select ..).2
  intro s _ e
  have hstep : ∀ A, InBox A 1 → ∃ J Q : Laurent XYZ, InBox J 1 ∧ InBox Q 1 ∧
      stride p hp.ne_zero (correction p F*(F^(p-2)*A)) = J+((p:ℤ):Laurent XYZ)*Q := by
    intro A hA
    have hb := lift_numerator_box (F := F) (k := 2) (l := 1) (j := 1) hp
      (by decide) (by decide) (by omega) hbox hA
    refine ⟨stride p hp.ne_zero (correction p F*(F^(p-2)*A)),0,?_,?_,by rw [mul_zero,add_zero]⟩
    · simpa only [pow_one, mul_one] using hb
    · intro a ha; exact (ha (by rfl)).elim
  exact (iterates_of_pole_two_certificate hF p hp hp5 hbox (fun A => InBox A 1)
    hbox (fun _ h => h) hzero hstep s).1 H hH e


private lemma stride_dilate_mul (p : ℕ) (hp : p ≠ 0) (f g : Laurent XYZ) :
    stride p hp (dilate p f*g) = f*stride p hp g := by
  ext e
  simp only [stride_coeff, ← act_coeff]
  have h : (dilate p f*g).coeff = act (dilate p f) g.coeff :=
    funext fun a => (act_coeff (dilate p f) g a).symm
  rw [h, select_act]

lemma stride_const_mul (p : ℕ) (hp : p ≠ 0) (c : ℤ) (f : Laurent XYZ) :
    stride p hp ((c : Laurent XYZ)*f) = (c : Laurent XYZ)*stride p hp f := by
  ext e
  rw [coeff_int_mul]
  change (((c : Laurent XYZ)*f).coeff (p • e)) = c*f.coeff (p • e)
  exact coeff_int_mul _ _ _

/-- The first correction has an exact numerator identity; one can certify it
modulo p² without constructing the formal expansions. -/
theorem correction_balance (p : ℕ) (hp : p.Prime) (hbox : InBox F 1)
    (H : Laurent XYZ) (hH : InBox H 1) :
    ((p:ℤ):Laurent XYZ)*stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
      (((F^(p-2)*H).coeff 0 : ℤ) : Laurent XYZ)*F - stride p hp.ne_zero (F^(2*p-2)*H) := by
  have hP : F^p*(F^(p-2)*H) = F^(2*p-2)*H := by
    rw [← mul_assoc, ← pow_add, show p+(p-2)=2*p-2 by have := hp.two_le; omega]
  have heq : ((p:ℤ):Laurent XYZ)*(correction p F*(F^(p-2)*H)) =
      dilate p F*(F^(p-2)*H)-F^(2*p-2)*H := by
    rw [← hP, ← sub_mul, correction_eq p hp F, sub_sub_cancel, mul_assoc]
  have hs : ∀ A B : Laurent XYZ,
      stride p hp.ne_zero (A-B) = stride p hp.ne_zero A-stride p hp.ne_zero B := by
    intro A B
    ext e
    rfl
  rw [← stride_const_mul, heq, hs, stride_dilate_mul,
    cube_first_term hp (by decide : 0<2) hp.two_le hbox hH, mul_comm F]


lemma InBox.const_mul {H : Laurent XYZ} {r : ℕ} (h : InBox H r) (z : ℤ) :
    InBox ((z : Laurent XYZ)*H) r := by
  intro e he
  apply h
  intro hh
  exact he (by rw [coeff_int_mul, hh, mul_zero])

/-- Convert a modular numerator certificate, of the type generated by the
finite verifier, into the exact successor equation needed for all levels. -/
theorem correction_of_mod_square (p : ℕ) (hp : p.Prime) (hbox : InBox F 1)
    (H J : Laurent XYZ) (hH : InBox H 1) (hJ : InBox J 1) (b : ℤ)
    (hb : (F^(p-2)*H).coeff 0 = (p:ℤ)*b)
    (hN : ∀ e, (p:ℤ)^2 ∣
      (2*((((F^(p-2)*H).coeff 0 : ℤ) : Laurent XYZ)*F) -
        stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J).coeff e) :
    ∃ Q : Laurent XYZ, InBox Q 1 ∧
      stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
        (J-(b:Laurent XYZ)*F)+((p:ℤ):Laurent XYZ)*Q := by
  let K := stride p hp.ne_zero (correction p F*(F^(p-2)*H))
  let J' := J-(b:Laurent XYZ)*F
  let R := K-J'
  have hK : InBox K 1 := by
    have h := lift_numerator_box (F := F) (k := 2) (l := 1) (j := 1)
      hp (by decide) (by decide) (by simpa using hp.two_le) hbox hH
    simpa only [K, pow_one, mul_one] using h
  have hR : InBox R 1 := hK.sub (hJ.sub (hbox.const_mul b))
  have hd : ∀ e, (p:ℤ) ∣ R.coeff e := by
    intro e
    have heq : ((p:ℤ):Laurent XYZ)*R =
        2*((((F^(p-2)*H).coeff 0 : ℤ) : Laurent XYZ)*F) -
          stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J := by
      have h := correction_balance p hp hbox H hH
      change ((p:ℤ):Laurent XYZ)*K = _ at h
      dsimp only [R,J']
      rw [mul_sub, h, hb, Int.cast_mul, mul_sub]
      ring
    have h := hN e
    rw [← heq, coeff_int_mul, pow_two] at h
    have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_dvd_mul_iff_left hp0).mp h
  let Q : Laurent XYZ := ofCoeff (R.coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
  have hq : ∀ e, Q.coeff e = R.coeff e/(p:ℤ) :=
    fun _ => Finsupp.mapRange_apply (hf := by simp)
  refine ⟨Q, ?_, ?_⟩
  · intro e he
    apply hR
    intro hr
    exact he (by rw [hq, hr, Int.zero_ediv])
  · have hqeq : ((p:ℤ):Laurent XYZ)*Q = R := by
      ext e
      rw [coeff_int_mul, hq, Int.mul_ediv_cancel' (hd e)]
    rw [hqeq]
    change K = J'+R
    dsimp only [R]
    abel

end A329105.CartierResidue

-- ===== ACart =====
/-! Supersingular primes: the Cartier criterion of A329105 (`iterates_of_pole_two_certificate`) for
`F = G = L - 1`, `H = (B - A) G - A`, with the state set `S = {J ∈ cube : p ∣ CT(F^(p-2) J)}`.
The step condition reduces by linearity to 27 integer facts on the cube monomials,
`p ∣ b(ψ(e)) - λ b(e)` with `b(J) = CT(F^(p-2) J)`, `ψ(J) = stride_p(correction_p(F) F^(p-2) J)`, and
`p b(ψ(e)) = CT((dilate F^(p-1) F^(p-2) - dilate F^(p-2) F^(2p-2)) e)` is evaluated through the closed form of
the coefficients of `F^k`. -/

namespace A202750
open AddMonoidAlgebra Finset
open A329105.CartierResidue

/-! ## Closed-form coefficients of `L^t` and `F^k` -/

def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma chooseF_eq (n k : ℕ) : chooseF n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def cb (t : ℕ) (z : ℤ) : ℤ := if 0 ≤ z then (chooseF t z.toNat : ℤ) else 0

def cL (x : ℤ) (t : ℕ) (u : V) : ℤ :=
  ∑ j ∈ range (t + 1), (chooseF t j : ℤ) * x ^ j * (cb t (u.1 + j) * cb t (u.2.1 + j) * cb t (u.2.2 + j))

def cF (x : ℤ) (k : ℕ) (u : V) : ℤ :=
  ∑ t ∈ range (k + 1), (-1) ^ (k - t) * (chooseF k t : ℤ) * cL x t u

lemma sum1 (t : ℕ) (z : ℤ) :
    (∑ a ∈ range (t + 1), if (a : ℤ) = z then ((t.choose a : ℕ) : ℤ) else 0) = cb t z := by
  unfold cb
  split_ifs with hz
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, (Int.toNat_of_nonneg hz).symm⟩
    simp only [Nat.cast_inj, Int.toNat_natCast, chooseF_eq]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [Finset.mem_range, not_lt] at hn
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]; omega

lemma Pt_coeff (t : ℕ) (v : V) :
    (((single (1,0,0) 1 + 1) ^ t * (single (0,1,0) 1 + 1) ^ t * (single (0,0,1) 1 + 1) ^ t : L ℤ)).coeff v =
      cb t v.1 * cb t v.2.1 * cb t v.2.2 := by
  have hpt : ∀ a b c : ℕ, (if ((a : ℤ), (b : ℤ), (c : ℤ)) = v then
      ((t.choose a : ℕ) : ℤ) * ((t.choose b : ℕ) : ℤ) * ((t.choose c : ℕ) : ℤ) else 0) =
      ((if (a : ℤ) = v.1 then ((t.choose a : ℕ) : ℤ) else 0) * (if (b : ℤ) = v.2.1 then ((t.choose b : ℕ) : ℤ) else 0)) *
        (if (c : ℤ) = v.2.2 then ((t.choose c : ℕ) : ℤ) else 0) := by
    intro a b c
    obtain ⟨v1, v2, v3⟩ := v
    by_cases h1 : (a : ℤ) = v1 <;> by_cases h2 : (b : ℤ) = v2 <;> by_cases h3 : (c : ℤ) = v3 <;>
      simp [h1, h2, h3]
  rw [pow_binom, pow_binom, pow_binom]
  simp only [Finset.sum_mul, Finset.mul_sum, single_mul_single, nsmul_e1, nsmul_e2, nsmul_e3, one_pow, one_mul,
    Prod.mk_add_mk, add_zero, zero_add]
  change cfm v _ = _
  simp only [map_sum, cfm_single, hpt]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum1]

lemma coeff_L_pow (x : ℤ) (t : ℕ) (u : V) : ((toL (lL x) : L ℤ) ^ t).coeff u = cL x t u := by
  rw [L_eq, mul_pow, mul_pow, mul_pow, pow_binom (-1,-1,-1), Finset.mul_sum]
  change cfm u _ = _
  rw [map_sum]
  unfold cL
  apply Finset.sum_congr rfl
  intro j _
  change ((single (1,0,0) 1 + 1) ^ t * (single (0,1,0) 1 + 1) ^ t * (single (0,0,1) 1 + 1) ^ t *
    single (j • ((-1,-1,-1) : V)) (x ^ j * ((t.choose j : ℕ) : ℤ)) : L ℤ).coeff u = _
  rw [coeff_mul_single_apply, nsmul_m, Pt_coeff, chooseF_eq]
  obtain ⟨u1, u2, u3⟩ := u
  simp only [Prod.mk_add_mk, Prod.neg_mk, neg_neg]
  ring

lemma coeff_F_pow (x : ℤ) (k : ℕ) (u : V) : ((toL (lG x) : L ℤ) ^ k).coeff u = cF x k u := by
  have hG : (toL (lG x) : L ℤ) = toL (lL x) + (-1) := by rw [← G_eq]; ring
  rw [hG, add_pow]
  change cfm u _ = _
  rw [map_sum]
  unfold cF
  apply Finset.sum_congr rfl
  intro t _
  have e : (toL (lL x) : L ℤ) ^ t * (-1) ^ (k - t) * ((k.choose t : ℕ) : L ℤ) =
      (toL (lL x)) ^ t * ((((-1) ^ (k - t) * ((k.choose t : ℕ) : ℤ) : ℤ)) : L ℤ) := by
    push_cast; ring
  rw [e]
  change ((toL (lL x)) ^ t * ((((-1) ^ (k - t) * ((k.choose t : ℕ) : ℤ) : ℤ)) : L ℤ)).coeff u = _
  rw [intCast_def, coeff_mul_single_apply, neg_zero, add_zero, coeff_L_pow, chooseF_eq]
  push_cast
  ring

/-! ## Stride, dilation and the cube -/

lemma stride_add' (p : ℕ) (hp : p ≠ 0) (f g : Laurent XYZ) :
    stride p hp (f + g) = stride p hp f + stride p hp g := by
  ext e
  simp only [stride_coeff, select, coeff_add, Finsupp.add_apply]

lemma ct_mul_stride (p : ℕ) (hp : p ≠ 0) (f g : Laurent XYZ) :
    (f * stride p hp g).coeff 0 = (dilate p f * g).coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => rw [add_mul, coeff_add, Finsupp.add_apply, h1, h2, map_add, add_mul, coeff_add,
      Finsupp.add_apply]
  | single a c =>
    have hd : dilate p (single a c : Laurent XYZ) = single (p • a) c := by
      simp [dilate]
    rw [hd, coeff_single_mul_apply, coeff_single_mul_apply, stride_coeff]
    simp [select, smul_neg]

def cubeFin : Finset V := ({-1, 0, 1} : Finset ℤ) ×ˢ (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ))

lemma mem_cubeFin (e : V) : e ∈ cubeFin ↔ e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1 := by
  simp only [cubeFin, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma coeff_dil_mul (p : ℕ) (f g : Laurent XYZ) (m : V)
    (hg : ∀ w, w ∉ cubeFin → g.coeff (m - p • w) = 0) :
    (dilate p f * g).coeff m = ∑ w ∈ cubeFin, f.coeff w * g.coeff (m - p • w) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 =>
    rw [map_add, add_mul, coeff_add, Finsupp.add_apply, h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w _
    rw [coeff_add, Finsupp.add_apply, add_mul]
  | single a c =>
    have hd : dilate p (single a c : Laurent XYZ) = single (p • a) c := by
      simp [dilate]
    rw [hd, coeff_single_mul_apply]
    have hs : ∀ w, (single a c : Laurent XYZ).coeff w * g.coeff (m - p • w) =
        if a = w then c * g.coeff (m - p • a) else 0 := by
      intro w
      rw [coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · simp
    simp only [hs]
    rw [Finset.sum_ite_eq]
    rw [show -(p • a) + m = m - p • a by abel]
    split_ifs with ha
    · rfl
    · rw [hg a ha, mul_zero]

lemma inbox_decomp (H : Laurent XYZ) (hH : InBox H 1) :
    H = ∑ e ∈ cubeFin, single e (H.coeff e) := by
  apply ext'; intro m
  change cfm m H = cfm m (∑ e ∈ cubeFin, single e (H.coeff e))
  rw [map_sum]
  simp only [cfm_single]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · by_contra hne
    exact hm ((mem_cubeFin m).2 (hH m hne))

/-! ## The Cartier criterion for `G` -/

def vW : XYZ →+ ℤ := xExp + yExp + zExp

noncomputable def cubeVertex' (F : Laurent XYZ) (hF : InBox F 1)
    (hTop : F.coeff (1,1,1) = 1) : MonicVertex vW F :=
  MonicVertex.of_top vW F (1,1,1) hTop (by
    intro e he ht
    by_contra hn
    obtain ⟨hx,hy,hz⟩ := hF e hn
    change 3 ≤ e.1+e.2.1+e.2.2 at he
    have hx' : e.1 ≤ (e.1.natAbs : ℤ) := Int.le_natAbs
    have hy' : e.2.1 ≤ (e.2.1.natAbs : ℤ) := Int.le_natAbs
    have hz' : e.2.2 ≤ (e.2.2.natAbs : ℤ) := Int.le_natAbs
    exact ht (Prod.ext (by change e.1 = (1:ℤ); omega)
      (Prod.ext (by change e.2.1 = (1:ℤ); omega) (by change e.2.2 = (1:ℤ); omega))))

lemma inbox_of_list (l : List (V × ℤ)) (h : inBox (-1,-1,-1) (1,1,1) l = true) : InBox (toL l : Laurent XYZ) 1 := by
  intro e he
  have := Box.toL (R := ℤ) l h e (Finsupp.mem_support_iff.mpr he)
  simp only at this
  omega

/-- `b(ψ(J))`, additive in `J`. -/
noncomputable def bpsi (F : Laurent XYZ) (p : ℕ) (hp : p ≠ 0) : Laurent XYZ →+ ℤ where
  toFun J := (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * J))).coeff 0
  map_zero' := by
    have : stride p hp (0 : Laurent XYZ) = 0 := by ext e; simp [stride_coeff, select]
    simp [this]
  map_add' J K := by
    rw [mul_add, mul_add, stride_add', mul_add, coeff_add, Finsupp.add_apply]

noncomputable def bfun (F : Laurent XYZ) (p : ℕ) : Laurent XYZ →+ ℤ where
  toFun J := (F ^ (p - 2) * J).coeff 0
  map_zero' := by simp
  map_add' J K := by rw [mul_add, coeff_add, Finsupp.add_apply]

lemma single_eq_int_mul (e : V) (c : ℤ) : (single e c : Laurent XYZ) = (c : Laurent XYZ) * single e 1 := by
  rw [intCast_def, single_mul_single, zero_add, mul_one]
  simp

lemma bpsi_single (F : Laurent XYZ) (p : ℕ) (hp : p ≠ 0) (e : V) (c : ℤ) :
    bpsi F p hp (single e c) = c * bpsi F p hp (single e 1) := by
  change (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * single e c))).coeff 0 =
    c * (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * single e 1))).coeff 0
  rw [single_eq_int_mul e c]
  rw [show correction p F * (F ^ (p - 2) * ((c : Laurent XYZ) * single e 1)) =
      (c : Laurent XYZ) * (correction p F * (F ^ (p - 2) * single e 1)) by ring, stride_const_mul,
    show F ^ (p - 2) * ((c : Laurent XYZ) * stride p hp (correction p F * (F ^ (p - 2) * single e 1))) =
      (c : Laurent XYZ) * (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * single e 1))) by ring,
    coeff_int_mul]

lemma bfun_single (F : Laurent XYZ) (p : ℕ) (e : V) (c : ℤ) :
    bfun F p (single e c) = c * bfun F p (single e 1) := by
  change (F ^ (p - 2) * single e c).coeff 0 = c * (F ^ (p - 2) * single e 1).coeff 0
  rw [single_eq_int_mul e c, show F ^ (p - 2) * ((c : Laurent XYZ) * single e 1) =
    (c : Laurent XYZ) * (F ^ (p - 2) * single e 1) by ring, coeff_int_mul]

lemma two_le_natAbs_mul {p : ℕ} {w : ℤ} (h : 2 ≤ w.natAbs) : 2 * p ≤ ((p : ℤ) * w).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  calc 2 * p = p * 2 := by ring
    _ ≤ p * w.natAbs := Nat.mul_le_mul_left p h

lemma win_coord (p : ℕ) (hp : 1 ≤ p) (e w : ℤ) (hb : (-e - (p : ℤ) * w).natAbs ≤ 2 * p - 2) (he : e.natAbs ≤ 1) :
    w.natAbs ≤ 1 := by
  by_contra h
  push_neg at h
  have k := two_le_natAbs_mul (p := p) (w := w) (by omega)
  have t := Int.natAbs_add_le (-e - (p : ℤ) * w) e
  have e1 : (-e - (p : ℤ) * w) + e = -((p : ℤ) * w) := by ring
  rw [e1, Int.natAbs_neg] at t
  omega

set_option maxHeartbeats 2000000 in
/-- `p · b(ψ(e))` through the closed-form coefficients. -/
lemma bpsi_formula (x : ℤ) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hFb : InBox (toL (lG x) : Laurent XYZ) 1)
    (e : V) (he : e ∈ cubeFin) :
    (p : ℤ) * bpsi (toL (lG x)) p hp.ne_zero (single e 1) =
      (∑ w ∈ cubeFin, cF x (p - 1) w * cF x (p - 2) (-e - p • w)) -
      ∑ w ∈ cubeFin, cF x (p - 2) w * cF x (2 * p - 2) (-e - p • w) := by
  set F : Laurent XYZ := toL (lG x)
  have hcorr := correction_eq p hp F
  change (p : ℤ) * (F ^ (p - 2) * stride p hp.ne_zero (correction p F * (F ^ (p - 2) * single e 1))).coeff 0 = _
  rw [← coeff_int_mul, show ((p : ℤ) : Laurent XYZ) * (F ^ (p - 2) * stride p hp.ne_zero
      (correction p F * (F ^ (p - 2) * single e 1))) = F ^ (p - 2) * (((p : ℤ) : Laurent XYZ) *
      stride p hp.ne_zero (correction p F * (F ^ (p - 2) * single e 1))) by ring, ← stride_const_mul,
    ct_mul_stride]
  have hpc : ((p : ℤ) : Laurent XYZ) * (correction p F * (F ^ (p - 2) * single e 1)) =
      (dilate p F - F ^ p) * (F ^ (p - 2) * single e 1) := by
    rw [hcorr]; ring
  rw [hpc]
  have hpow : F ^ p * F ^ (p - 2) = F ^ (2 * p - 2) := by rw [← pow_add]; congr 1; omega
  have hdil : dilate p (F ^ (p - 2)) * dilate p F = dilate p (F ^ (p - 1)) := by
    rw [← map_mul, ← pow_succ]; congr 2; omega
  have hsplit : dilate p (F ^ (p - 2)) * ((dilate p F - F ^ p) * (F ^ (p - 2) * single e 1)) =
      (dilate p (F ^ (p - 1)) * F ^ (p - 2) - dilate p (F ^ (p - 2)) * F ^ (2 * p - 2)) * single e 1 := by
    rw [← hdil, ← hpow]; ring
  rw [hsplit, coeff_mul_single_apply, zero_add, coeff_sub, Finsupp.sub_apply]
  have win : ∀ (b : ℕ), b ≤ 2 * p - 2 → ∀ w, w ∉ cubeFin → (F ^ b).coeff (-e - p • w) = 0 := by
    intro b hb w hw
    by_contra hne
    have hbx := (hFb.pow b) _ hne
    rw [mem_cubeFin] at hw he
    apply hw
    obtain ⟨e1, e2, e3⟩ := e
    obtain ⟨w1, w2, w3⟩ := w
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
      nsmul_eq_mul, Prod.neg_mk, Prod.smul_mk, Prod.mk_sub_mk] at hbx he ⊢
    exact ⟨win_coord p (by omega) e1 w1 (by omega) he.1, win_coord p (by omega) e2 w2 (by omega) he.2.1,
      win_coord p (by omega) e3 w3 (by omega) he.2.2⟩
  rw [coeff_dil_mul p _ _ _ (win (p - 2) (by omega)), coeff_dil_mul p _ _ _ (win (2 * p - 2) le_rfl)]
  simp only [F, coeff_F_pow, mul_one]

lemma bfun_formula (x : ℤ) (p : ℕ) (e : V) :
    bfun (toL (lG x)) p (single e 1) = cF x (p - 2) (-e) := by
  change (((toL (lG x)) ^ (p - 2) * single e (1 : ℤ)) : L ℤ).coeff 0 = _
  rw [coeff_mul_single_apply, zero_add, coeff_F_pow, mul_one]

set_option maxHeartbeats 2000000 in
/-- The Cartier criterion for one row at one supersingular prime. -/
theorem cartier_row (x A B : ℤ) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (lam : ℤ)
    (hbG : inBox (-1,-1,-1) (1,1,1) (lG x) = true) (hTop1 : cF x 1 (1,1,1) = 1)
    (hbH : inBox (-1,-1,-1) (1,1,1) (lH x A B) = true)
    (hseed : (p : ℤ) ∣ cF x (p - 1) 0)
    (hHz : (p : ℤ) ∣ (B - A) * cF x (p - 1) 0 - A * cF x (p - 2) 0)
    (hcube : ∀ e ∈ cubeFin, (p : ℤ) ^ 2 ∣ (∑ w ∈ cubeFin, cF x (p - 1) w * cF x (p - 2) (-e - p • w)) -
      (∑ w ∈ cubeFin, cF x (p - 2) w * cF x (2 * p - 2) (-e - p • w)) - p * lam * cF x (p - 2) (-e)) :
    ∀ s m : ℕ, p ^ s ∣ m + 2 → (p : ℤ) ^ s ∣ ct (toL (lG x) ^ m * toL (lH x A B) : L ℤ) := by
  set F : Laurent XYZ := toL (lG x) with hFdef
  have hFb : InBox F 1 := inbox_of_list (lG x) hbG
  have hTop : F.coeff (1,1,1) = 1 := by
    have := coeff_F_pow x 1 (1,1,1)
    rw [pow_one] at this
    rw [this, hTop1]
  have hp0 := hp.ne_zero
  let hF := cubeVertex' F hFb hTop
  set S : Laurent XYZ → Prop := fun J => InBox J 1 ∧ (p : ℤ) ∣ bfun F p J with hS
  have hlin : ∀ J, InBox J 1 → (p : ℤ) ∣ bpsi F p hp0 J - lam * bfun F p J := by
    intro J hJ
    rw [inbox_decomp J hJ, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro e he
    rw [bpsi_single, bfun_single]
    have h1 := hcube e he
    have h2 := bpsi_formula x p hp hp3 hFb e he
    rw [← bfun_formula x p e] at h1
    rw [← h2] at h1
    have h3 : (p : ℤ) ∣ bpsi F p hp0 (single e 1) - lam * bfun F p (single e 1) := by
      have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
      obtain ⟨q, hq⟩ := h1
      refine ⟨q, ?_⟩
      have : (p : ℤ) * (bpsi F p hp0 (single e 1) - lam * bfun F p (single e 1)) = (p : ℤ) * ((p : ℤ) * q) := by
        rw [show (p : ℤ) * ((p : ℤ) * q) = (p : ℤ) ^ 2 * q by ring, ← hq]; ring
      have := mul_left_cancel₀ hp' this
      linarith
    obtain ⟨q, hq⟩ := h3
    exact ⟨J.coeff e * q, by rw [show J.coeff e * bpsi F p hp0 (single e 1) - lam * (J.coeff e *
      bfun F p (single e 1)) = J.coeff e * (bpsi F p hp0 (single e 1) - lam * bfun F p (single e 1)) by ring, hq]; ring⟩
  have hstep : ∀ H, S H → ∃ J Q : Laurent XYZ, S J ∧ InBox Q 1 ∧
      stride p hp0 (correction p F * (F ^ (p - 2) * H)) = J + ((p : ℤ) : Laurent XYZ) * Q := by
    intro H ⟨hHb, hHd⟩
    have hb := lift_numerator_box (F := F) (k := 2) (l := 1) (j := 1) hp
      (by decide) (by decide) (by omega) hFb (by simpa using hHb)
    refine ⟨stride p hp0 (correction p F * (F ^ (p - 2) * H)), 0, ⟨?_, ?_⟩, ?_, by rw [mul_zero, add_zero]⟩
    · simpa only [pow_one, mul_one] using hb
    · have h1 := hlin H hHb
      have h2 : (p : ℤ) ∣ bpsi F p hp0 H := by
        have := dvd_add h1 (Dvd.dvd.mul_left hHd lam)
        simpa using this
      exact h2
    · intro a ha; exact (ha (by rfl)).elim
  have hH : S (toL (lH x A B)) := by
    refine ⟨inbox_of_list _ hbH, ?_⟩
    change (p : ℤ) ∣ (F ^ (p - 2) * toL (lH x A B)).coeff 0
    have e : F ^ (p - 2) * toL (lH x A B) =
        ((B - A : ℤ) : Laurent XYZ) * F ^ (p - 1) + ((-A : ℤ) : Laurent XYZ) * F ^ (p - 2) := by
      rw [H_eq, show p - 1 = p - 2 + 1 by omega, pow_succ]; ring
    rw [e, coeff_add, Finsupp.add_apply, coeff_int_mul, coeff_int_mul, coeff_F_pow, coeff_F_pow]
    obtain ⟨q, hq⟩ := hHz
    exact ⟨q, by rw [← hq]; ring⟩
  have hseedF : S F := by
    refine ⟨hFb, ?_⟩
    change (p : ℤ) ∣ (F ^ (p - 2) * F).coeff 0
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, coeff_F_pow]
    exact hseed
  intro s m hs
  have hw : CartierCondition p s (pole hF 2 (toL (lH x A B))) := by
    apply (cartierCondition_iff_select ..).2
    intro s' _ e
    exact (iterates_of_pole_two_certificate hF p hp hp3 hFb S hseedF (fun _ h => h.1) (fun _ h => h.2)
      hstep s').1 _ hH e
  exact dvd_const_of_cartier p s m hp hs F (toL (lH x A B)) (pole hF 2 (toL (lH x A B))) hw
    (fun e => by rw [act_pole, sub_self]; exact dvd_zero _)

end A202750

-- ===== ARow_x196 =====
/-! Row x = 196: the certificate (corner (6,0,0), D = 2^3 5^3, corner coefficient -2^4 7^3) for all primes except
2, 5, 7, and the Cartier criterion at the supersingular prime 5 (λ = 1). -/

namespace A202750

set_option maxRecDepth 100000 in
theorem cart_x196_5 : ∀ s m : ℕ, 5 ^ s ∣ m + 2 →
    (5 : ℤ) ^ s ∣ ct (toL (lG 196) ^ m * toL (lH 196 120 109) : L ℤ) :=
  cartier_row 196 120 109 5 (by norm_num) (by norm_num) 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Row x = 196 at every prime not dividing x. -/
theorem row_x196 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 196 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((120 * k + 109 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 196 k := by
  intro p n r hp hpx _ hn
  by_cases h5 : p = 5
  · subst h5
    exact local_of_ctdiv 196 120 109 5 hp (fun s m hs => cart_x196_5 s m hs) n r hn
  · have hbad : ¬ p ∣ cD_x196.natAbs * (-5488 : ℤ).natAbs := by
      intro h
      have h1 : p ∣ (196 * 5) ^ 10 := h.trans (by decide +kernel)
      have h2 := hp.dvd_of_dvd_pow h1
      rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact hpx (by exact_mod_cast h3)
      · exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h3)
    exact local_of_ctdiv 196 120 109 p hp (fun s m hs => ctdiv_x196 p s m hp hbad hs) n r hn

end A202750

theorem OMA.solution : OMA.R_oeis_a202750_R1_H4_R1.H1 := by
  unfold OMA.R_oeis_a202750_R1_H4_R1.H1
  exact A202750.row_x196
