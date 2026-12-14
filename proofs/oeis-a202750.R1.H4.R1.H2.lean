import OMAReductions.R_oeis_a202750_R1_H4_R1

-- Step oeis-a202750.R1.H4.R1.H2. Credit: @MK-Henry

/-! Rows x = xm324 of step R1.H4.R1.H2 at the primes not dividing x.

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

-- ===== AData_xm324 =====
/-! Row x = -324 (A = 34, B = 31): certificate data generated by gen/gen_row.py from cert_xm324.json.
`D = 1` ({}), corner (12, 0, 0) with weight (1, -1, 0) and coefficient 2125764; lists encoded as natural
numbers (`dec`, 80 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def decE7w_xm324 (e : ℕ) : V × ℤ :=
  ((((e % 128 : ℕ) : ℤ) - 64, (((e / 128) % 128 : ℕ) : ℤ) - 64, (((e / 16384) % 128 : ℕ) : ℤ) - 64),
    if (e / 2097152) % 2 = 0 then (((e / 2097152) / 2 : ℕ) : ℤ) else -((((e / 2097152) / 2 : ℕ) : ℤ) + 1))

def dec7w_xm324 (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE7w_xm324 (N % 2 ^ w) :: dec7w_xm324 w k (N / 2 ^ w)

def cD_xm324 : ℤ := 1

def lr_xm324 : List (V × ℤ) := dec7w_xm324 80 165 115114305717165883014121704194923521909036886250873893206355091442383444408398986760658341726603939662148593738579886150097009766491436080288842872773057563584871923512816049137570641423198687608071955033331862856661500275646970908905712034695378354726934700726199987597932231358742515107088270636295961506376149078785032300250158864738824829810215970928438532063663179884279776599957531502480137800950817861279254358992559222979883085176136667526868602891670414906574491892936589675463242774739949446829753995600399718653480670300845365522311120838700365834335107270064432097569513427538803426940262467949758393299000274177957780761720246534224535601285533891817254870356332860773131458932472127958866741527848550215887169273155905450357134394060300489392598913853735605565032755043560196948948415573386008628761542714425480409390133974580648247889240528830725743345103074090177892417466857568993859113946168187135570322797274990794220253515873658573285760280155111446537715360240983589184765694393701055927592552108285153685888754364434768768237206289437689210130289120461280994220124282582816947112034392366641776990545960670898877815126142548699077990644949940498559971300984083625689620777908194605026718195413310428691498504060680789836566106377213904297870441877167256071616319142141642067726550540164212185233057578313321175553917790978438269880726111734842991296976536967447771318039964807680142478113113635360400428187351208765846945870091868658791120444699861131825102723452533720420039296260434040864748293150899318595985154122917486654472592160739927510457369849437530954075032226134417773455324742383626993015520130837577620445401040621949135612163146051514608150080332324835612754956334963547461668011947173604304793841881819696636552705562932554823412005314280315014600798510316537345715645164965214922246090871767207872988301315534814413140982937929071064379141681708489427118769253672202482668116799210876141134650392621160592125415986790908760213594429238318818011151623567354392682176163428679246353120188650921407787772631672589887034313277972572817144403463185368897246886724088380361666098282803998008680247749361258732461090661423599655512205235773776843549959781291790792050628399424686854228525104304813025586805905266889502350729881880052799781275774557598917848185578639285523703181824852361963430924146377171224947366260321106990876789829593786476116261629883627497157715546846881928339886620565857321636786225977507672519791341055776060265913323344959617714731631622237399911458624043604200651240501594999156251695391144998691527688530267671220720445145175841100379491795223876599096138152445112849013996555980818302867124709776784730352572254310210538803061708473210642479831696879302012508891609507067597326703944019369803243925348930327648222885097786235639763726649619802059764326744996968132656077144507244222017642404503840445175201368983830218665137683728664886161665741482410412546021644613768826981073626459921656462176863684722986337379481593252621725735882294816706690825505875487208961926709442130249666249779749638679118202365371808336816049817586653565804619715606581967742743204250971796511187824259694938729820458623435575021240419088554981421445867819611415210879672089607240650841949236263356216069206602938570160360622408384183263429871911354571314107804486713359401492374609855758000535116939171445049749286830132771326592369323634008601255748343789158053760226350686309626856773716152399832355664621276726219043894082334728237583748113995978349623372985227260437366190818599880164887122711633745579142381561355801705990681797077872004658467770463632446093574891990700748353116276056588629182767429576042837041090723207596520514718641151744142694835342494947584782640036659489737521360873599341845426691712507425263879758280980561455933460126243744182875573764632852752926400386763170043834770381854821149618768625685049121770100832705294484890308039513426983602723054506913021510198742579854782756224156835892

def lh_xm324 : List (V × ℤ) := lmul [((12,0,0), 1)] (((0,0,0), 2125764) :: lr_xm324)

def lR1_xm324 : List (V × ℤ) := dec7w_xm324 80 564 86814631615668024437101951224963637292096821017313356422922972867121095214577454343753645552226035138041272027783415571178825446165361660043517934055188369804433464700201229007459989456485800266370080487623918104073532302357409970458685411248143983799921144389930393190687442714633266167287690789280264820912686146306999101483997304079227919699719304241239156075300791531999667782288537292216908237909277955774896567916985407832420919433652318936956390837879968201808934386778304690400984346641077760054646497174509034950950410566477721806735479432426000313309916815686004235345742820177646254816212699718611547924481278418473441609765812233704069006908686918493888268927027414990386094381210724019825404063493465271240905977036404086475544941595394257696938841723064074723503945449420130029368028822777736449800626644704802301132104399515189588773106974599610019387840276195168520948310157446899860050206513633714458842797002595355611635558197780607316969784146736301030219629519008494094255715866530169184887791928076705644712637721523016257809041635659513946951253485030053544955601749277918799359940693199760926714045227698188744451443491842690132032392482927508660803809055240602459601538967744119134754888321443249541141024986546434625615702961924129059185275696558645590283048338203078055149811462156277476366768872788992018467278888447859080524980507068283925701645465244536278779324680376035383010295444126582696503874443336054545088555611926729359457412417598548193170675504866771984456094981743025302259835742240297563903497603469197890638924295237881954890720867032308084928836544899279105979161684895953732478993323728206405159792625261280875809463683472314852158234061321281435046911729954631137217794068857343951337696730093483465086235601368149924238012483583484338383901122321427788715434493959923910930000486464266675161637296778706667722276642514812532513357781016826675260664945743788392571465549224308093239295942187501181654235656557511182032182538285787789930293242170112495138586311165492858958196801435975930997855224110501197562767318085709021387006097341901051555556177529889495418439817310435671733438464097273408675833850619439839190904917581271725461309057671296645623873328171075470064700289324419057527664219650537034280356247399360081367484120289830262297699121142238690022552733009353379033707015768035697181090459633561625991268470602434605854585913658298552488994170512824556648772849847626177530136285506104753048995642111071873436106096273478888084012280585135832375607921725311319707545933527078779431520256646662120665204648201530455947284344747497386775693536978539846320487762883172095776934979190979651991180392076329652569853259501426342884534198871782633843876951151476381135918610590126438336414631869827640910083141446977181126356123971977039141328979426258462812187609540569573610768174930868442903579978488068550903831949994984829579229232255481761380607139865703633444009787874763554926684790030956564751542635685474751683754113356700317443726917432805147176573214881575999003156054421334331491920986516224813889476691171906789622094473920790388127385346730719042867997422943015432924039015517134110324027629460732244613166340691486494155198603489989480343733091985067627717479894821905071224110858125007337565934254524370162494866498341050518218281296103207231441273855886592397137080212584804458788342230726872868740988060135822841778635050767093336133979601825002898173917021012246681830025004465034887782280228013626251289644876795000068176517677025260381232496667421052422574312002733667423473698666831855599215490117398323278521587646650357351201972082114442571980251818006686493437116688896768815085502808416466084058928581833591432027251100112571007801679650199265587009009112895896173826293125783277907778178309540009865396561274590373379638351697327866993086293383695535900253750185700571817690642529991399277298989211221357932088518067846687106462294447758102747528850976052212828769932900168388934515945947789818497330071096355939004713766595816307253606435848265474980515098663412845758477049988102120302274500232546583814622381068105527275931770431261872350308865487490649959796356557718495358744390156536348785826435208667663574464254515489875361296380447899775875763369529627995743091409204757879240579818669567133936781655208281182332095612635784116931987299690766905276889639029514988692727881539089644823410636291409662244075246079902467449743946034533256163880696823437888923277567390629535525705746428473472538942165744619320041681106627598589631640277073163825423684654378467690498194022997119344959938131734579224791048481799598563602978337505958244962642971151916718939829728184694219106158760062370546290238671451183181897908859489174526076497246817787440956968478373192141648661867813736351533566471789632933183627490847323463180025302223625700383111007700483022398466237433593705521328540310642163192549150550995348473897100580936729656249856765773051216699030981972784408916834997677054239137629412433499534393979144758195504127792026036813101213997815223686465740497093210467938561768177653644577720075537198428919569247378025518564080412809974750432045592985847014909550855322324337536027099758768697949504708055901786678845776181632782404143088522084253737760604107670773092950568748891948505155576701070956997489067463854411335108705025885527395390393970762602347171043593853773147339339538249917442002195324418242836310863575758415530250080665186499631909140119823243152041286066614242507692984225288235418848164216315654959723184951427686456940918950001717288091686881877098261921556094594528131224124716245956626039576335897365296981918594343014727791202562505687742206516181527679485318377037880652394810559609732711974903231844078229606587276874825144978436703225046971009562892645654476396562127595320614201720043040853674725285869162471043814675504673165157024834122641369992387483043097286960696433759032887047081517367437119441856419091366022830907090708247778059681948292364120739485882267928834558396672615213175932512809316987402026789425045278544506892876701192975136687269321766595534510873863186627060648589929633260704870976176199242658386946880918776551272183736606306453818338742851274306687238791477110130240015040408646078362497066227365610981744162257418056079156264021181078920261777855768663313490263506606473504508341050058127406506720527308921192926463368958008528647628980828681536472081681316279600551115075229038016209927051125905254804274971389092903944632187276787502906930714579401157915625824673221725284535001578434784305381696445129089457826912083188237329288298511482560788296889188557374861614710123034979422269628138211014923538595133303009983567065479201070691680993001422379106947248992466820263832521864020419683713107260022992986683350109673967431283220992141821835271714809373043456622733248421090215522384551333898096286641371440581334713978192097925967642686008215540129596529132414754367148294418186452850173752481144768027735205240504983379799930380021796371298251528273634016172402325776532862896241356752069474981146632298876542046712866113018759270624848542370156979361812245464270860896552453274972577068446713706614083476428586227848180433354166135623172214907667716323778980655847740705055962991615961142286717819577965596920947985108107168053076822257947435980241287501093872176460291591619537235819951036373729191965954493563717384514277600228356691914437235837085238958941808640891406478719745210479171370321525993280798959122067194622763359539742310444280341833225927770941805430689262748985443295179305219382562549482460778451594420985012678778307494481467741969969744562136464326673455744456185135855865924663064848417448749671210985430725442260094482932782144396323077205244386070635654330279184126664654682589653012993765549788896088497313927700944368634004175729210133580598724034732402832990086285527491038985174555380932625779603817784337473235891124239890806580073592072849926676408023972437774998496153950293245552719770373922457349610893615295511811033523391199407575651503269297242287240828846016126081640693464571461354052483088210309153040938682290261339763551721301228274661453365318426853910750063411163900144614712251421368062278795073454621961585338966470655350296971592397450732538941940215161043000296958115830106950723413999755786927606686185644030378922325887108211455375321037135484870471919375808751675971605967628787318759441960576155385314363557885812242209938378862092648481310645633281243068480972774154537271940804146901307099629446000023309072303273033458053506298152932153881292685447670160735409875803159218210654801182596073020059137383977750371885978150437790946468812872897545996368837345274075213671479647045055949726851353345524743518682742540596287715543147244230641670725396443859790905516800161775268809218120867240101712331829926546639616582548498375197248119246223900093767262560092189557329220337693775416806905237149853279742192777542347198657226377473449570328250120794299301288051360871653914595223619740485478485580244224742806807696321207732803326731552677388707162834483797866167576210214317273913522365294145462473708540043139734871067229451624621811159404655294728799608439584649492350279955286054163059713020577418302210353656545484006538805388284059395296516949700800057789706665295097519071710429069099006822067617466139780682510251130205211438538808439564752151483004347859030672517428192142787970531413833562558890881395134428570637752070949426367554465528869309181330282568282016331695582131030452897619956577625853977035561866025517252133024602180295063038205940815989627078860044015545943917882673229113232149855244777948307832884851389654619785094186792797181598365991218519972108561240631913648463072168887802048983897196128162260317935917022481121535463548860271069413778172298096579862480233999027292872360450067616606502527456421240656530269033074922033643447864351984210624481866048684399990255192249537660314468781785944340134433785625911472744411807447539025082209699265533392851813690604203097797687420348511443908459964387260626232726304983769244910716939831158340137013123216278872769355989382477305734358677614631396246815941949679774915229444943247106354210760933904110749939498447152902078895287918237587174634766032528244615687896027596090288458410801123211497802717479772710425402643605965734733357349240433005555272863326044445145586475503111079999161807890865254776711179008245771704895206733436612693857140524018798134927695087450671564872495376788444902558531856981024970251775214412338105183531536451476322422668692278191114447500635964882535609109649268328651004839973082994244788494904503799419684210037998775372365627731567279318508159485394020884551320928737105598204656956387337466535406499777933121549468390624678154397438569879988956589520789459708611523367349796874671941757146378229394812020614141853585707308930903244069205502879581567393787534492529534721237594620017813452974697931293491578959925593522277336145680638854278538904983640464753642462090471026348035138095196845784957206749585624756440370371360907099257049273432315291526251989468210499941206290241229195617528963724817477741632274080325074478545277527875846664237589847343805373366201458377600497479629268668549318266193807200532760387780148933872038113597679824284385202821389119350904078843257131841815864225465625202861302698865769913638003427595232103424188846007886694117100398601947917195521372965538963964008040160931520001371942742819681760883359922322310684251631192502275920687547961824700326055251829040654637869170564949567605534329439530248697828550610489268554991817325328141534675092075508956368398597692104086439805117302351155737977751278372673157545439937537971726648018630488337820681149136887963008452748362560382633045828174707037391499734576524133039713752340197679657809879226949445224284957874350205971835278363118708537518792342095645521989152938712331981620897480432799340945291952214237063379512188144411979359918067158739708922964649660659890114776132494204771428318088239699275534448213475816058796619569931678857386995633286031802823110003836650875998962857373829309749409785254792924239514411811146560010596986108303968208902309777121870882742348877552027845736464468131473326962432498828596413371319339805312603438091391599965387703172959251514561266090781588596790578741323205842649687472586178973607714274169853906606591172297191882222148370677649367814703816669697255213791829807072524646613321994419149429177774903829609144173790632648179713639542721654505333109855248756103598138840668704742483067104443654035381104590239949873452648441046878879199283190765479710512607694982565387287586633860481453162226852164797324798293041365393930588310775769484214244319431128383046245590559872272464339465642285784355684780752919938313918777241005077634437250451296700949373634541393288745544690444771944641475169588508902602145238894178000426686627860046078681559573689924803519839029535245998263364558825353511872367403425828089329490738370748340625121579350981027056378404191121551197868666982235723888410877332508097627428546769276457937522410704736896259164036846547475714049216513187533768574506709982393704189994242084471929984490442670485180456182584800698806074651706752554841494521252015158260651195265403327802603242291867316179567268197448083903834184483256437492432111773911119687031554768943016891669955535579487817882183455130418476409105703711523019770990030036054446888639574309256168267326407077001499085085480747018061430748143783265400318103519714976373669218705580799691881629599596814166432900401497323553098547661833606520895

def lR2_xm324 : List (V × ℤ) := dec7w_xm324 80 549 5212755844425389733845594465183685447853493378028104570664119078811747725950015577728796904547102765349986108489298057612560904319815848254732304634271160808185890170347549710872095024060456191519919155579145566784638373858124726921967345456250960182796874226555257699825365821869753342617820603036134862855677241097326335559046861976838697662154921889415525460267962924527417989720664159684454812395160789243304039742023587099180870377146727123510035174338694474406794900897225319298371946614663681714298471418725177297174821000110127061760109619038705769215839069297285523924766673453466223195127583503885860260389140707154331502543160198222546096888542138508213370168675386115964700301936148441011657390452241902164807064921401376219335746858018381348350712234638579608027735096356449892729074242860488410209288186409301352626870268779143613825653060841790307874979751493851050854018462323393547627175171372856158071604911048851733869669796548189467757535141484472733783711601227023231307357756169019140116581246150459000732186065688266369855449556728237524910351079421458978693839689440805038481800396669112522717082088831073403102278466680124544952013970425845514759193334538950873660950048955499040781440099513321588638113931041400062532793244834823114042642653466767334068407937593888823012980715754805321591331877358441282471130829903526702928900340290928514796345540891492090043025067689585411525725796982340380920876085766705726590951821073442040135706187237135406669336255466732609720947101114296822443043706066115036772113395318055479353679526709790420101819283972354778808024193428609865229241499734263102649840216133914193849173590388689081721363454622258371576798675462116911050371343634239051202788082840003334382710831132737512882598750398553299992748312604698640631966175874051424049203685547793048540973304717168328254720320317783653955103691853826873109207911962532015372384718767205963263131050013436953009636083220242706292027175011348534451240991082471254660117383510498012470768740396978404973725467539430984132981663151923084844954727630661182444751074896525449263153312857099786733608858980443665449013043377572287069587308262642365704274425392766714534580429335289184911500561966809574592547925666866447345588389025323277466354544699874572996516188531750747562688572811420305506669503034194127821974474881834718661819749081935500381206332843088438399405460438228662862673966469861242394342573883614881111250816719686167640756592594400172282593212328977588088316843905537687900496947309971149809627763976038769073945050871303219367216038249465228094957620149939837314261039266873914655462951531173787270892862993237277450993304971878748542751330376005762316497015351669696950725392104049591240976671883952194998070136288266622372724397063994456798388639923817356401149824048840622188692619899776946595854037828932636602535563481330271668605243762687124343996240622619606593801865101657515264772031025042813094751850851106409487004163085582865412023141727162634153697869973087297333673375665869625876320219198911233978391152137723929013923588509149846190762290874997362737295611184475853477086765066500887892684025068035898327501007262386916403394361066098055401263957470857294427822791295911344993060705323498094116483568433439599305360448954852321328931129251228083348469233236201308224026562296840248018892400521992284380811307773426683245162803241471812071532577226007452482387527448414395479699681401182534744753303528095164131974502963786530156852594544243675397648850764512556285172438984634064665805866630510421720355624593866242550401804015543071977899020306687162236915575836107257291586723806893520037282576118095598661833852962812711828137770393793479837037257452791562525492935086280214603235018931341722838564803603359684532542158486041387254432243187754689301431742457122470560286813449840975246402140079148801002407768311242369765375713474460738489761336520979764845166100571189903735460495369657309387589586071972269657105787972111976348727476110218647670632310014405838079063832542571615136240564847738743104219472765805972303936595042455934668845897375586780645401547138555181278861904971615036446552372750160655622480280755034441103597976646317196633454055911148038971769332219812823275720919997360190462149933230155700415300951955141289278096685011519495373298004775169221463892926143857179289698844658060188691747181656479947641058766245774272611413743303063409616142801120464832100238701938094765085757694294140578327707611102325793651961530630391504262981106766368871434015565406079910781842281834896952193431904469258314429358894063564063332283624639088686811581794679409281076707219470769661431443816891104428737230773323237054915181867062484580705778584127080102747674233203841336358373817892719877812667462182185681139840746175634228491795249463451455877696169909349539620968387633323385435146312228911278597961223225090456864319983724062854793584654929865235995650129828650442565302820581026669890664463222110239831091670160808818053861762132830013981340649526085750824543809480595455673348197434826559020165600214986934856774004692152532046851158453333635105279429815447661444679308117654873686310468056706052189872645139838491863455068994791688717126636728259789528254958316947685182609697424533997385909540457461590196813953244725447969691596804320410287225177765903581597046679794479944473312164256616309427442669689138397332008545150509215225883842581954171042689582965447014068899159049398171234685166941444024077516483845875447477446899317835946998312707897629654957799454638548056133918569283342316254358423849024854429603125436862255485382140412141277105926172950973507907572209042962103092754466279343250807801632260355740518717282448605418616083362656631026295240543640379061108545168956968602150512535203911450465309523919434634342121272809953149287969527410203134283573300502166946335634802204625648198099353138354204533861777383105425904082119815968489971775471042425038561729244185812875564689881914120910938260595669015936781946091359416135402724455625343099383833924203384967109166590560485004236255963063179738589355682874303841981195794011358979762442120424916485236355172719877635344526565289610315680926129755907470382715327041193177454037394247437683889095867495175949694103726091055817102123537146235894247061680834768635214276550371396998765650101556099125534879251471030274462821954851672808860286956442065646216869607032158944635773231766818161083626115336160364100693091385297898144336596650227268158739719657551816185513593362046329740602624188906506560319279034948460166972722176266746716775480214811327859162305965114794888012316367124385301587079719941703312634430378000944458584411690441106694950654846332540827435030378544664295882241650034555870102239654637887147943189778480428895992972623699339997545463362317977718605482852283735771573467036064219314751677787569753744783939713106355616192308083262611897082229938527739576620092570604025355703588403995484251724929706989954931143652142033693801059215723611951093233289204146260677659781893468351051600422304484491293714920670054472287820792311418830888111379596556153329638042240067594902991140205771087896175937212388410167745491418121001415017358225043219225178513542538728859276640233936581598950111684629658598938698211482633795317224960660851106268317011846732678998501405725225152565575998724690994626446772340738696448757721584608721278774185627000387186770062870397041590616043277447957055647375836376827521915015173516540176213722156342726718925787056904318620698003923759691880312785166206474747752860486683103656766577514945933528252045574928191556659028424470964111204083318987508110980016763221613344250818038931123471281054017603320378530862438366302753836848343287633212997925603586234554578644449095734711782439043062219630998342792238062879609433804181966080022830047632618847403197357286693021270599145227422484510506688967617496934483382534877999104490403041448923825623005873187050451245471261606292349267583111016301558752365602290355237494756740823675188757560604251073957958275129970546349371215006179138072120097751040261210897645798959630778035928908595929090883669986786608975771186578787995843628495320522993275836664399586957812427570832676843177802943111500635414403640670120722543896478980798221344273269383037759944374170461646304643545007558192931453616675966996736906959860616061727611729970667303728619525626291778015266425327174676996731961563262189360395295421708927591092308340677522699236869072706552487048477751498620255032905805003821149519857664825881466426661470036669942263994490331064693495303588874384910278034426864562820646536032828267527988044428846261858241376252576503831579763335499475256415042657817355168205951994445470212445285485969744057859269955754873467240203368849809442866516634716990748685026332658926699503733078318598912223890823524105557158961643339532914159703837286958577918957709582867726059777296741378656615778107169519747470840282351820062157801369210735928060860445903024368697108493720104448946417985419919942102496670870571216019889332242673807009075523059372666629524608726206357999520212482156041905093669719007447397508020964309849868910764972489833280029946330352513420788318015673975857833290820718935421494774672695923004699499692062298146740324552900416325028432832871854181244171622879772756913835447006533059682977383658545099661594522663238963508293367067460557275873962456225635841971204713426578666288571842916116387235931599902765839433789430214132347617214070517636243438573452417768382613444254298807673720328434209847270094254985247002247637583833644292683307450571368772032663730761211277188249411637695384025188022237732901155775950586014684317568449270173157192915938573244079568531600229175237919985241468892272972858478866926068350907390382550877418051647183301457494609205211753568971703449483534212564328997082652154901946359714132898014666768895842783278137901753899562825814812768791741457178677927325521465217840706548102845317918064079756636088558945403762340775832312468462582287672257822662005486603673463282464231235136961270454158244543372129291679112222556103737426956027425331284998628652930722139741323573521463856750967787954950850234406525514436915359401374442793083376761922378490124246861563987226344257183251579400752134959524987727071396094337901204423414910539812268576516688254228229897287664416653992462403691587467007059108551190650099025074098300462969866871813551567003498830844904552563957124706470994753983913990827008649266243500605870729195919724067383661245807415889272109009853966534345782079733464280584499771773048932099157256716901881725932328559809453821940308397453210420767897959684904835492094274349662449263664040068492713060253308721435917169567843827897805702097442969028154113161872212918516306778570743419012681948078150190286713913385948749027211769162739996623648120509179967250189354644151026845079201627228438527921800746489856339410021543409984503288258762773881475382075747048417979902949497191515293616457198233608191001933527711763129476731531742713095119171333058171554739063698139104180778108819166145402489040883633757811383725157766951494384910159208111867510157796580373410406710843641835867413596155978203468331596461704787293401551372565760419183492334226818500834170202147949246820402215154095097667957965305865289966103662142345589284941860797915285977161671288806554190517854478633199517302116006369346090655545418764954590521550487966048175553584918318340013013476512532423116634699461015019969326354890421915842032750264877059702556173759870492988321953541834980249606536400677726287992583256630853407003468822920945036706583254157084668610200301056341720827386984115364375324150772971819536353282312941598446051629149607184198733245577796280164560909123133718450532794648836650284642253871780536408217308518148851608058549784595317679027418078662674118395048370096352792954069919879044380088732269188849261431984183681635391676692087680338309927695786887795150397291702009238092315876300798297464437132399951582237609852120531508868772279831213832680189594986042022967570149388094373916406447970070807750933584545303867804977448238297890781552611513524780314435131809805145576618934648474372209938291852749113237148680209010938107305833762946432461292112649149884451085084652710484240390007334569926460927399815950571341712665056082961508620606508951336556471309441050438316772380841510304382345535030930363363125155618933058563494676688513555775915242744378519050213404520336178677421349518867878179789922721350789974846375081767226732221442586989600489665428770964243026831132462336136148661648173604764941831469780439422634531643420913612611873499496707790601117512147363284421223188796852893989762241300624869540702133354557618107305873697642371313106357126048602304059543658615739139732836998764941963781345301464738608831077852693271873849217735629622941234423098461875475481404985150727805120138141968640649345412828988607142763915433934673426062500888346666846398782449565762657102718207071098064789405722057987434134008249378521313873742923990765338275574584155106344281399147645940595894288591322246212828037524900998891522053198421249961509913014307555301615850733451502281196453564577543902715840

def lR3_xm324 : List (V × ℤ) := dec7w_xm324 80 615 2826579572192324947591886409738531862204348348400850428630996131038170137022752869830509015520103572182407073961494083830251402997848015780190041012435855255947469544530737898162029286071901811147466471881871998012157801136278274765387673479932760420309673340167387915033390256860891408514732699096157057768221082128372318898979215873203258852196745634030460963049714198275503132621840760872306844362897316737165183513942289623253421004033825827040241042172033307601744832887737308242907267361767450973699315440411591635633418682806756967802318436929217911238608934592897429241146113878599225090956173670471277592741985108176917184791007987308591082078880522251574143638363143504812101036862803373333959373927924681339050112794033496786250224065374444032821029929979570954908051807447879163073683592602071676828822049931238451150426639370225301616517799019222896958546607260644071160584799203329676222187965514418638283734979240698742119534619985737890500687802189513205370990347068568463686433550815802202315245886602030651341629307770802309081441441960403249932899065211519133909177123714065677593192540043004921917726972775735381411277521830524079376502484512311140408580052193362686964614664508683019590710407424807966093464220624146086600420170698757100702353226046193381844336735704890442322886086363817812402255602891160005409388051193752336253945482974602253932205840537475067629754800426499978390675785065283995271415799887786789199475933457459786066371347804692659684528174670978734855257919642602791162561117685043275961937606988428233739558806844772208808922865268297446983759411864453865708260343759271085645440971575682232898749328031795895060913177978982311441235386855642788198002359433708207035895169293480638983967710036634465229066420771256179660744204489319341644822733021315633497412833218891133763574304309145745607549532212479108642561112586807656076715220399913362803365580329548595339795546150879919625257779093524377503792989360092184566493791521574056312801718620019459096457166584278707107671088036483624007135559214193849696895582301046352455215433145016936436966875490415311845870608146021346989448884997681218197856935959536461930793672256688956109772895283361116925251556207739425560715464759750079844852674857531465878851559733455516252086272249558121435188188042459126243868345930682832849400363158623781118675803526848726272348498022348675272381808416487705927820033971895796917972856479155557909447650678527856283725622117343592210847272844978483544367614093767006292900626594862277929936089829041590496066361747907159559221100914274941949235848053424085757605494215121429808668698407889981685865163712409841535140579730006961500840253035477004448816426871877073136303714726026561129468834697623468961285254682856558219366923844219160151291112652344747099001938629929039027293655289441667179266461796318270748980595426026093248988605033800774084686986743574244711946008864263200917933892313456486356243616647163729406940207475981655748359550812102234068898934186416678050675670469393901959429812782089211596693780446737248900746408228080050234635900051088618343079611818623994853112865364406044193040151279512258232419992985472322676380496540447788832619586423945013916322701505282553535515113728201948042572614968576614346065960432612787174043603914919474004441534725998826707773703172529379057415473284449160097996089789030426464055806513056004967144308324303616826824840000728075505743875692014433752699753450356120340781015720648700021062947574084873398252461747695773514410323126979086370394309712470163714162648853740628197326360963752862217916948699031355987606540247890397821829187373974215247966081008642324561414632807981425245833715699702657535920826334275149759733102956496362745124633629752237492117056330872046621781270516965947092390367463399612453110879264468567724585142978585253742762564640102945637506482595805008513725466699052698207778371107452941917561870586926904949696071067674723684658329072036734895933726285364162791031883239612818184113974632880453041628087210043137041057629327649741865083185789019892113620767815377995744130067218707028676502648475473565662210659877374463419216516526670576836039189967476902886146452766229657614209817969632837032497366272974213645900018169600323629553006291025428522104823609206112515163809964614275745839980685227932871566083458507650650132503062894754276078059770855490219747804635149299540928804113864048690741350038403732149190605543271985699362035605152785467723917625937371135287447170174351422363315324787112987031499453897702660370414667813207270586515242041166530240228646036213650136507810846535961277627064802717664265764205105942196265451786638462409024087418803528192509938745974725711457501144986467778915863568430484101902383622532675300308917885194855893469790526472311208455309965591256607274672876514534199989239674404953174834320921222767778976402095792089337944624129836594420085130285177226164919810142928827988437872708150538987240868929009218397532602820263518054877284900162531713300659204070574526196563495125229023423176835719120441891626318433902337906313978957279095590758562284290733673599582071632470904830314876834242528936135033140805079793308602622648282805749504817447437971808174102331038583828924660849786562042445308828500370300364347260668126864678499451796662579699971963882283557216399263768735253285851098306863995865711035318891351665093053437240394078972343912716690580481606706714478053661393951732065615315835390837611107820410200977522301272540501091179538689862207728619715135004720132473451887262077942259996019141637899678072609069920379435663854621738856164022473393112800558043575602410787721132915549047105064586886172159727878039264927385693066017992831354710663207674504199891411514115111879402028546809457432073765892292033962637135006536813868522342435433546990514698776277774698983069166179619289763057119434150849051832265485448547321518939157595564073948800101464313120556892810450686340360468497272607560989904196939175957109052577229763009517751570960868844238411436573706694941936196369893669818637551757235710458540273059895504192499798452675948723699366696641278772041758918475428607296738035815359963908102551184806995749223780934237817354040398450269643782779220540037610950397725949913032082041033010775714493427014155490504308367944652212139510659745815705769359960421597450259442698947099242680996046258369773730670532505195416061739239575321973403374408339421802282822989096255496213455507379531852326925049251448956335168673015146195795623237225036056490538284674539711353237781677439579610567925644310581234781812669702762583150699348279348306701745652477184817940153792381987819538980993150989421057601429627996256112943820557522852722541698968926620138894686516388089587074339613916512624899367404284635561689299466278195780428067576634639404549019662109243748550051817467299488351405719348357213446403600727552393700947060640061698604133749067563933479768092528663375658650122365335560133460418584121270549047447387064902093545670638488529453574691692444022521042679133446228658734535668251258273485939799559064629385898042486390339213551686766462700298421351784635250036995872666171007104497182395189343621824887712725249963201423600408615278041958398788399621964701833640181248020341892499805289938895444250233788138176802229762785701864285291428081367730335389892845730862651911845691248590555115272110465862760059479880690637349424492105549512650889504776498363167342094183779060083316322167436244933160402122625555642235232109154259517008085478933207814221607484620549781793047467927320310600442384358355934201949193237609885650379982586187093107425354748346728971113131824125195612547943056029161375504437969380948494410515640798097534841869071108704584583133881953610698052278008734124051789418903700822169043290231009563217502922525546881815085797326172692513893409291638942730103065056894136585381021261665480182577819898113033792969142751801616008657684449670013685417668911371779683294712943573543132805356661186680376952575172150763047972088803336172025013425260888506893394691974378897595178495041249846882512696147027997413800371474546424234241564206424338977261820405120336333439295290018983364590291029840618560939768348576802557993721132083453907075196929038167517730275192809486589940748522442794894877689079567863797843386874600228001570652108760761251031828809353604114926488770379332125024066348437386100180939986877776798660494309677252681940285207614408933081620065034298203476647535079806603259370540259897634762627823272625133067317371782746675814576983780178022149693727634732353748692143224242838144986744288709001751306828314217306180083197605576319968162294725784559179858519668588167638477420016029099586585738512555597659115989325068279260793040702751378889256872649490758917447406652249952019789305191931089071456492629380351951180613817412470482268883036211934641364622232273582055488458642878990972929063861640130542091935575558302965821099996728916635549044225570302584683962010905688408448800942123648285706340327380238777656689191584176368245025558401696778900931548716656969465258202888609947733741983584746362655173553636310696556804907797156017631306966935018625153705029504392290296881979612722391972790612741819795495903346869081317915034209512843769185854845303122501700176751655085393152321296753489044497177559847802852629323378071229026982077361930768825250671414645782552040561581964860478498209188029651605855585938432834238788385794829606056754962175305521698604483707512761818290042688630320640240810595579642440450033024104452414016250030354247779011847444026299083727617832790503561320911994162273145299941181442706458111641215206602633751567933686978089125773734392686571007836806230120375856097629432027662648161743333604948794378950454574734545737515432311715715929423605574948618698506354416276605913467437212791845597341936528248161542815553002556733255055696668248518145228275653845258492068249793264119611908939045991251310289027376474738263471799790823090781667444373980898623128957464534057626397153219951995564480166373339497219418837262335117175760978695313350386220274382607107967485808611078547061521145345562665838357109680809306759946984470978219397932330997680295645251802837563960703297876691115646134945895561908458100964731551600591672851283840856780014417429071936622994968457783290804089195638397180554468271320305713594330216484542246839441365552338121822347604304551042362622761474826253800093750812086325127763066684818142678056335205536738729600501007316349737227052634185562708476216367900795125825770959345641480961015500986111055265530254297190869621754103505752039183922376159732745908125478108097208554863471166117504055122703918897112041540538361892426683608677657493126330799729520082301448645453513705817812804789989855529908571084803689057939520921008157793277562390693152650347072243203413889042383803606988464183066154803814746942458061806816410460478251054487127146893409203411980135168917870260309176242112738841826544642483765619123664634398083098978522594213856333450969305602751397548134600151373024150301626990676697188908236263128626526559597185164523874211659085315698384044645606644682512692772936607698014613282643691887446316413928402191314756231094717410451823228068382506206707236476019884006461625589436855587886090605982759010993416323940327736615150472344828691399930690662246635628790390868805774884378821302985571703889231006209029685597934085018336423063107570707222504576211405799651278955083748348775695650975217739799949313777174596252041741987692489575876070316266172923345373475649169251887939141125430136606560922473043802749247796914115927314653914773798134025355571062943180586225070388140381994518181613244129199684882775216930883167345415257930915817608528818330690317442944469163391272750892795060436488841618389174259049327698301482907143219459014406021125417879986717119914954598364047869982000375709324816117779432238960501168982954783668648299845871316057717356726179075410028532112497836591539594577901686347266700779001805991235658732887976097947395131083482338000018701168241642364640990878976328369768697391906358507189374867197382129228655423451213936584273506321223646179499129061754756760911142779729506884386820365857712647961836373674485529937780393399670439241032184211851272251729049821328177318205352998074843150590579619494950573991234431910901950206091666245953277292735363284804736390114989760566028485950446359319961831165881700766129001232759533278430372147779811130465339787468241831940807233694537514939595592881155348407836864183193911879025722377504158403143722859095940015763326763798705134794033926519467857919481115594848562932775860046331466476396247721595596578599754609692185354194033714672890287972017412607235665631531737262986819235906067734796978705683860866599171803663866908993130395268211582332512966008133246219106925316127129827486525917160566870194240607720364651326050678447773484369538006374899378883521092334433762335131045853972606087799959017609023844720974510964831599168158399144688768617950767377560476244026595180795001099452136700464882021415467269813760882921878332397557350922499884841604060733021642908853031042633538806833911213405718487850084214420474507006379640985403487918318654714248849827345181239949211092189231698587929873457909209781807718116924274859422019293814748301332222999539781283358414704569097855342976244355991180443583005643251655440742649534099821426646300301512054867769404635368090659553933408595461618133216925190889608783726398184715572005788091080560658248817258489001030011472910542026468873299002157466659711222933159404265413881592893262670410796037717214104426413259656244472912622620374816352910032057253967042762852666324620162085378707384138984584612903949261867846650690375500152438460737091163343079707679258546967308542970479273706373856412311305422756880855624850561107072767687427469782423750986533693687485248021307856303236135012598696790374451298654712659013879552470501330821135815839551517962384323803201983135722489233231130809854871986207095989047446866570898829558632860718877481855880421259794700582275323950941096389828586202468182380224200592352564601705555558085085161471261808997811426993301260420309046618027059216601747821588384800421803700579626354523754230530067663536606041918957356117584738880893646533500906534708781999980702716585842440540108791034965776871186406539288768772703584810506779389815480305934820653381276654227022599314336902911307712178915965518159231973197699786440341031765887649302369132518264340166600184438272903838587138809969041152596622993368842822778149648620176629788816018311326931371563892199339229393680948615560892578821173278223973241316290546427795768273689252908665881027439281266994983607362214432357393174579488122324491798930305681152894099820803582320575

set_option maxRecDepth 100000 in
theorem identZ_xm324 : single 0 cD_xm324 * toL (lH (-324) 34 31) * toL lh_xm324 ^ 2 =
      (toL (lG (-324)) * toL lh_xm324 * th px (toL lR1_xm324) - toL lR1_xm324 * th px (toL (lG (-324)) * toL lh_xm324)) +
      (toL (lG (-324)) * toL lh_xm324 * th py (toL lR2_xm324) - toL lR2_xm324 * th py (toL (lG (-324)) * toL lh_xm324)) +
      (toL (lG (-324)) * toL lh_xm324 * th pz (toL lR3_xm324) - toL lR3_xm324 * th pz (toL (lG (-324)) * toL lh_xm324)) :=
  ident_of_kron cD_xm324 (lH (-324) 34 31) lh_xm324 (lG (-324)) lR1_xm324 lR2_xm324 lR3_xm324 (-1,-1,-1) (13,13,1) 43 43
    (2 ^ 137) (by norm_num) 1893 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_xm324 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_xm324.natAbs * (2125764 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG (-324)) ^ m * toL (lH (-324) 34 31) : L ℤ) :=
  ctdiv_of (lG (-324)) (lH (-324) 34 31) cD_xm324 (2125764) (12,0,0) (1,-1,0) 1 13 lh_xm324 lr_xm324 lR1_xm324 lR2_xm324 lR3_xm324
    identZ_xm324 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = -324 at every prime not dividing x (every prime of `D c = 2125764` divides x). -/
theorem row_xm324 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -324 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((34 * k + 31 : ℕ) : ℤ) * OMA.S_oeis_a202750.row (-324) k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_xm324.natAbs * (2125764 : ℤ).natAbs :=
    not_dvd_bad (-324) p (cD_xm324.natAbs * (2125764 : ℤ).natAbs) 12 hp hpx (by decide +kernel)
  exact local_of_ctdiv (-324) 34 31 p hp (fun s m hs => ctdiv_xm324 p s m hp hbad hs) n r hn

end A202750

theorem OMA.solution : OMA.R_oeis_a202750_R1_H4_R1.H2 := by
  unfold OMA.R_oeis_a202750_R1_H4_R1.H2
  exact A202750.row_xm324
