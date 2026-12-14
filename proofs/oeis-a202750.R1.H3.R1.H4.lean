import OMAReductions.R_oeis_a202750_R1_H3_R1

-- Step oeis-a202750.R1.H3.R1.H4. Credit: @MK-Henry

/-! Rows x = xm9 of step R1.H3.R1.H4 at the primes not dividing x.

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

-- ===== AData_xm9 =====
/-! Row x = -9 (A = 5, B = 4): certificate data generated by gen/gen_row.py from cert_xm9.json.
`D = 1` ({}), corner (6, 6, 0) with weight (1, 1, 0) and coefficient 1; lists encoded as natural
numbers (`dec`, 32 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def cD_xm9 : ℤ := 1

def lr_xm9 : List (V × ℤ) := dec 32 32 25125956016658448639490955556646095912507479285750636984429792203380448390588971908166217708245538270525351371194002119217751147480010685242767150568855189608397012424459775613239779000205927168965981000327454145832412770206143440476413870423274640300864958898775408791625619576544233611856128136142989572

def lh_xm9 : List (V × ℤ) := lmul [((6,6,0), 1)] (((0,0,0), 1) :: lr_xm9)

def lR1_xm9 : List (V × ℤ) := dec 32 140 426948647209531237198870451461731801903656424037653353629292730141899664351657162517101557095347416059073771363625107738495093064734806160438759701277657560889980140871265566754948268710175144027512199500370088826862689561834050679199809823896396884473227330003608965872459895000862424591662157811363409736762701822735753018584290964836870717030214656028553288762806341287541552515053144905911457805527610012491934732070148470171746821680584596937104969540732349567413749267442618706956178788544668162297551748234301272654336406371067492294254288663794728351590234877062282112691595274690259746231803352938395526880113097377529634129579871257901705065747849676546154035339249785277577643356617468521436508359329364862199686198069349792586082566574726375419111081257523523788238885845985518754109899434594905852809659279536647155481791267472888407416589599925746193549988054082048076178317700147689999499404635085677966421514253232692679998926978302566183280528394930867978402628446346695774305848121963638427203968118509836965639147421311002164576946437262224840338421926273165078045847789905378553247248881078938079670991342739579180735110916380353653517463645016367473553042559673209130197600658660612654635444549421871202192425625623263109104592034212189894384298216218445533333621387196053783545344810280645947983593117313468968119250789801

def lR2_xm9 : List (V × ℤ) := dec 32 143 431060785854857138250465530711354125900751471908374389392617099893501845146407544409001424807071892344712100193334967833577152804405558433975258420493362889407127935481668915096898421862442521744076357422051355426644625281822523494128788099443876223557045934250461389853999318104115026637138129522410230436374418715430407402103436360659756548387033350544970348973419768459480883717547032823676600351445207807407396733246273756119094483694659403554448211135739855037676209270918389138427420877520000674318995991355924562442290482475709763110394680088890947447382586717070739426200578233632239062485142820521663398000361937147277859413463680473667462407859219141819339046875760754723479325069386011830102776126226616429006310541444156685944473878332199175218046433388965431790330244837104506469905654636147587432603234889787083739908307198762674259269526482363428436504328484151887909031809940630278578406703467984269725927975704781533624766653412074956695151683889256093188098213108678575339112861555306208228803931931071271699521897290122587430528971027915121270305938721582480402509236942638576010329355309978944840693306091226896570155799072700733873933283841707657111278339772533145437014849647015409106752209814511639235869871537969496381059009599615231005422635714892791206838596514668266644166579567716543892404564354391103883882850624893677473294435670220939109377449

def lR3_xm9 : List (V × ℤ) := dec 32 119 1158809303567737274030516148931853697502902737293177370623989886605812616517838509772869941412051245506037715826045714537696159213747305192657890269495099815237850650915252337087924601214706609626373621804138150859796145265042096715103000530834571665447356738042209080928867246656022799392755721763367733830112444193385201568462164807079716836727649431482106583817211339456156785987080052642632485657574236106235852303095046422165311173634745114155369447026066494470549660334934073423321784027784333387369682067012767753848787666597459109115843718430453638535653298390908420285357972847942529885785432586541832119844063785818639985943038539932042850914751193420921687300978887146198409305847955154466505879316421120119521706948302173801871552124338220772149651315593015430119538662098448853124742178092846298637548766687757999298757873754547095338228357657144862239223565616006607352608425036741436627331150655840753437747956803834880191675083027272452900822674944726421293535740528087792083026118144084267340486872822398799583681829418189052631129081516815044415484171397197091327115455943418974752867464306332569503479267478698036273828177193

set_option maxRecDepth 100000 in
theorem identZ_xm9 : single 0 cD_xm9 * toL (lH (-9) 5 4) * toL lh_xm9 ^ 2 =
      (toL (lG (-9)) * toL lh_xm9 * th px (toL lR1_xm9) - toL lR1_xm9 * th px (toL (lG (-9)) * toL lh_xm9)) +
      (toL (lG (-9)) * toL lh_xm9 * th py (toL lR2_xm9) - toL lR2_xm9 * th py (toL (lG (-9)) * toL lh_xm9)) +
      (toL (lG (-9)) * toL lh_xm9 * th pz (toL lR3_xm9) - toL lR3_xm9 * th pz (toL (lG (-9)) * toL lh_xm9)) :=
  ident_of_kron cD_xm9 (lH (-9) 5 4) lh_xm9 (lG (-9)) lR1_xm9 lR2_xm9 lR3_xm9 (-1,-1,-1) (7,7,1) 25 25
    (2 ^ 42) (by norm_num) 651 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_xm9 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_xm9.natAbs * (1 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG (-9)) ^ m * toL (lH (-9) 5 4) : L ℤ) :=
  ctdiv_of (lG (-9)) (lH (-9) 5 4) cD_xm9 1 (6,6,0) (1,1,0) 2 13 lh_xm9 lr_xm9 lR1_xm9 lR2_xm9 lR3_xm9
    identZ_xm9 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = -9 at every prime not dividing x (every prime of `D c = 1` divides x). -/
theorem row_xm9 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -9 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((5 * k + 4 : ℕ) : ℤ) * OMA.S_oeis_a202750.row (-9) k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_xm9.natAbs * (1 : ℤ).natAbs :=
    not_dvd_bad (-9) p (cD_xm9.natAbs * (1 : ℤ).natAbs) 0 hp hpx (by decide +kernel)
  exact local_of_ctdiv (-9) 5 4 p hp (fun s m hs => ctdiv_xm9 p s m hp hbad hs) n r hn

/-- Row x = -9 at every prime (`D c = 1`). -/
theorem rowall_xm9 : ∀ p n r : ℕ, p.Prime → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((5 * k + 4 : ℕ) : ℤ) * OMA.S_oeis_a202750.row (-9) k := by
  intro p n r hp hn
  exact local_of_ctdiv (-9) 5 4 p hp (fun s m hs => ctdiv_xm9 p s m hp (by simpa [cD_xm9] using hp.one_lt.ne') hs) n r hn

end A202750

-- ===== A2 =====
/-! The extra factor 2 for a row with an odd certificate (D = 1, corner coefficient 1).

* Over ℤ the certificate gives `CT(G^m H) = (m + 2) X_m` with an explicit integer `X_m`
  (`cert_main_X`, truncated inverse `ginv` of `h` at the corner).
* Over `F2 = ZMod 2`, `X_m ≡ CT(G^m W g)` with `W = Σ θ_i(G) R_i`. Frobenius `f^2 = dil f` and
  `CT(dil f · Q) = CT(f · stride2 Q)` give `CT(G^(2m'+ρ) P g) = CT(G^m' stride2(G^ρ P h) g)` up to terms of
  negative weight. If a finite family `Bs` contains `W` in its span, is closed under `P ↦ stride2(G^ρ P h)`
  (ρ = 0, 1) up to spans, and `CT(B g) = 0` for its members, then `CT(G^m W g) = 0` for all `m`
  (`closure`), so `X_m` is even and `2^(s+1) ∣ CT(G^m H)` whenever `2^s ∣ m + 2`.
* `term_dvd2`: the binomial reduction with the extra factor (`α_J` is even because `S_k(x)` is even for odd
  `x`, `k ≥ 1`, and `B` is even). -/

namespace A202750
open AddMonoidAlgebra Polynomial Finset

abbrev F2 := ZMod 2

/-- One data entry with 7-bit exponent fields: (x+64) + 128 (y+64) + 16384 (z+64), then the zigzag coefficient. -/
def decE7 (e : ℕ) : V × ℤ :=
  ((((e % 128 : ℕ) : ℤ) - 64, (((e / 128) % 128 : ℕ) : ℤ) - 64, (((e / 16384) % 128 : ℕ) : ℤ) - 64),
    if (e / 2097152) % 2 = 0 then (((e / 2097152) / 2 : ℕ) : ℤ) else -((((e / 2097152) / 2 : ℕ) : ℤ) + 1))

def dec7 (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE7 (N % 2 ^ w) :: dec7 w k (N / 2 ^ w)

/-- `G^ρ` as a list, for `ρ = 0, 1`. -/
def lGr (x : ℤ) (ρ : ℕ) : List (V × ℤ) := if ρ = 0 then [((0,0,0),1)] else lG x

section General
variable {R : Type*} [CommRing R]

/-- Truncated inverse of `single v 1 * (single 0 c + r)`, `ci` the inverse of `c`. -/
noncomputable def ginv (v : V) (ci : R) (r : L R) (M : ℕ) : L R :=
  single (-v) ci * ∑ k ∈ Finset.range M, (-(single 0 ci * r)) ^ k

lemma ginv_mul (v : V) (c ci : R) (hc : c * ci = 1) (r : L R) (M : ℕ) :
    single v 1 * (single 0 c + r) * ginv v ci r M = 1 - (-(single 0 ci * r)) ^ M := by
  have h1 : single v (1 : R) * single (-v) ci = single 0 ci := by
    rw [single_mul_single, one_mul, add_neg_cancel]
  have h2 : (single 0 c + r) * single 0 ci = 1 - (-(single 0 ci * r)) := by
    rw [add_mul, single_mul_single, add_zero, hc, ← one_def]; ring
  have h3 : (1 - (-(single 0 ci * r))) * ∑ k ∈ Finset.range M, (-(single 0 ci * r)) ^ k =
      1 - (-(single 0 ci * r)) ^ M := mul_neg_geom_sum _ M
  unfold ginv
  linear_combination ((single 0 c + r) * ∑ k ∈ Finset.range M, (-(single 0 ci * r)) ^ k) * h1 +
    (∑ k ∈ Finset.range M, (-(single 0 ci * r)) ^ k) * h2 + h3

lemma ginv_e_w (φ : V →+ ℤ) (ci : R) (r : L R) (hr : WtB φ (-1) r) : WtB φ (-1) (-(single 0 ci * r)) := by
  have := (WtB.single (φ := φ) (A := 0) (0 : V) ci (by simp)).mul hr
  simpa using this.neg

lemma ginv_w (φ : V →+ ℤ) (v : V) (ci : R) (r : L R) (hr : WtB φ (-1) r) (M : ℕ) :
    WtB φ (-(φ v)) (ginv v ci r M) := by
  have he := ginv_e_w φ ci r hr
  have hpow : ∀ k : ℕ, WtB φ 0 ((-(single 0 ci * r)) ^ k) := fun k => (he.pow k).mono (by
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith)
  have h1 := WtB.single (φ := φ) (R := R) (-v) ci (le_refl _)
  have h2 := WtB.sum (φ := φ) (A := 0) (Finset.range M) (fun k => (-(single 0 ci * r)) ^ k) (fun k _ => hpow k)
  unfold ginv
  refine (h1.mul h2).mono ?_
  rw [map_neg]; linarith

lemma ginv_E_w (φ : V →+ ℤ) (ci : R) (r : L R) (hr : WtB φ (-1) r) (M : ℕ) :
    WtB φ (-(M : ℤ)) ((-(single 0 ci * r)) ^ M) :=
  ((ginv_e_w φ ci r hr).pow M).mono (by linarith)

/-- `cert_main` with an explicit value and a free truncation order `M`. -/
theorem cert_main_X (φ : V →+ ℤ) (G H h r R1 R2 R3 : L R) (c ci : R) (v : V) (K KR : ℤ)
    (hid : H * h ^ 2 = (G * h * th px R1 - R1 * th px (G * h)) + (G * h * th py R2 - R2 * th py (G * h))
      + (G * h * th pz R3 - R3 * th pz (G * h)))
    (hh : h = single v 1 * (single 0 c + r)) (hv : 0 ≤ φ v) (hc : c * ci = 1)
    (hr : WtB φ (-1) r) (hG : WtB φ K G) (hH : WtB φ K H)
    (hR1 : WtB φ KR R1) (hR2 : WtB φ KR R2) (hR3 : WtB φ KR R3) (hK : 0 ≤ K) (hKR : 0 ≤ KR) (n M : ℕ)
    (hM : (n : ℤ) * K + K + KR + 1 ≤ M) :
    ct (G ^ n * H) = ((n+2 : ℕ) : R) *
      -(ct ((1 - (-(single 0 ci * r)) ^ M) * (G ^ n * th px G * R1 * ginv v ci r M)) +
        ct ((1 - (-(single 0 ci * r)) ^ M) * (G ^ n * th py G * R2 * ginv v ci r M)) +
        ct ((1 - (-(single 0 ci * r)) ^ M) * (G ^ n * th pz G * R3 * ginv v ci r M))) := by
  set E : L R := (-(single 0 ci * r)) ^ M with hEdef
  set g : L R := ginv v ci r M with hg
  have hhg : h * g = 1 - E := by rw [hh, hg, hEdef]; exact ginv_mul v c ci hc r M
  have hg_w : WtB φ 0 g := (ginv_w φ v ci r hr M).mono (by linarith)
  have hE_w : WtB φ (-(M : ℤ)) E := ginv_E_w φ ci r hr M
  have hGn : ∀ k : ℕ, WtB φ (k * K) (G ^ k) := fun k => hG.pow k
  have hn1 : ((n + 1 : ℕ) : ℤ) * K = (n : ℤ) * K + K := by push_cast; ring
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
  have v1 : ct (G ^ n * H * E) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + -(M : ℤ))
    · exact ((hGn n).mul hH).mul hE_w
    · linarith
  have v2 : ct (G ^ n * H * (E * (1 - E))) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + (-(M : ℤ) + 0))
    · exact ((hGn n).mul hH).mul (hE_w.mul ((WtB.one (φ := φ)).sub (hE_w.mono (by linarith))))
    · linarith
  have vW : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 →
      ct ((1 - E) * th δ (G ^ (n+1) * R0 * g)) = 0 := by
    intro δ R0 hR0
    rw [sub_mul, one_mul, map_sub, ct_th, zero_sub, neg_eq_zero, ct_apply]
    apply ct_eq_zero (φ := φ) (A := -(M : ℤ) + (((n+1 : ℕ) : ℤ) * K + KR + 0))
    · exact hE_w.mul ((((hGn (n+1)).mul hR0).mul hg_w).th δ)
    · linarith [hn1]
  have vE : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 → ct (G ^ (n+1) * R0 * g * th δ E) = 0 := by
    intro δ R0 hR0
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := ((n+1 : ℕ) : ℤ) * K + KR + 0 + -(M : ℤ))
    · exact (((hGn (n+1)).mul hR0).mul hg_w).mul (hE_w.th δ)
    · linarith [hn1]
  have hsq : G ^ n * H * (1 - E) ^ 2 = G ^ n * H - G ^ n * H * E - G ^ n * H * (E * (1 - E)) := by ring
  have hct := congrArg ct key
  rw [hsq] at hct
  simp only [map_add, map_sub, ct_natCast_mul, v1, v2, vW px R1 hR1, vW py R2 hR2, vW pz R3 hR3,
    vE px R1 hR1, vE py R2 hR2, vE pz R3 hR3] at hct
  linear_combination hct

/-- Cartier operator for `p = 2`: the coefficient at `e` is the coefficient at `2 e`. -/
lemma two_smul_inj : Function.Injective (fun e : V => (2 : ℕ) • e) := by
  intro a b hab
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases b with ⟨b₁, b₂, b₃⟩
  simp only [Prod.smul_mk, Prod.mk.injEq, nsmul_eq_mul, Nat.cast_ofNat] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  simp only [Prod.mk.injEq]
  omega

noncomputable def stride2 : L R →+ L R where
  toFun f := ofCoeff (Finsupp.comapDomain (fun e : V => (2 : ℕ) • e) f.coeff two_smul_inj.injOn)
  map_zero' := by apply ext'; intro m; rfl
  map_add' f g := by apply ext'; intro m; rfl

lemma stride2_coeff (f : L R) (e : V) : (stride2 f).coeff e = f.coeff ((2 : ℕ) • e) := rfl

/-- Halving the exponents of a list, keeping only the even ones. -/
def strideL (l : List (V × ℤ)) : List (V × ℤ) :=
  l.filterMap (fun t => if t.1.1 % 2 = 0 ∧ t.1.2.1 % 2 = 0 ∧ t.1.2.2 % 2 = 0 then
    some ((t.1.1 / 2, t.1.2.1 / 2, t.1.2.2 / 2), t.2) else none)

lemma stride2_single (m : V) (c : ℤ) : stride2 (single m (c : R) : L R) =
    if m.1 % 2 = 0 ∧ m.2.1 % 2 = 0 ∧ m.2.2 % 2 = 0 then single (m.1 / 2, m.2.1 / 2, m.2.2 / 2) (c : R)
    else 0 := by
  apply ext'; intro e
  rw [stride2_coeff, coeff_sgl]
  obtain ⟨m1, m2, m3⟩ := m
  obtain ⟨e1, e2, e3⟩ := e
  by_cases hev : m1 % 2 = 0 ∧ m2 % 2 = 0 ∧ m3 % 2 = 0
  · rw [if_pos hev, coeff_sgl]
    simp only [Prod.smul_mk, nsmul_eq_mul, Nat.cast_ofNat, Prod.mk.injEq]
    by_cases hq : m1 = 2 * e1 ∧ m2 = 2 * e2 ∧ m3 = 2 * e3
    · rw [if_pos hq, if_pos (by omega)]
    · rw [if_neg hq, if_neg (by omega)]
  · rw [if_neg hev]
    simp only [Prod.smul_mk, nsmul_eq_mul, Nat.cast_ofNat, Prod.mk.injEq]
    rw [if_neg (by omega)]
    simp

lemma stride2_toL (l : List (V × ℤ)) : stride2 (toL l : L R) = toL (strideL l) := by
  induction l with
  | nil => simp [toL_nil, strideL]
  | cons t l ih =>
    rw [toL_cons, map_add, ih, stride2_single]
    simp only [strideL, List.filterMap_cons]
    split_ifs with h
    · rw [toL_cons]
    · rw [zero_add]

/-- Dilation `e ↦ 2 e` of exponents (a ring hom). -/
noncomputable def dil : L R →+* L R := AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom 2)

lemma dil_single (a : V) (c : R) : dil (single a c) = single ((2 : ℕ) • a) c := by
  simp [dil]

lemma ct_dil_mul (f Q : L R) : ct (dil f * Q) = ct (f * stride2 Q) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => rw [map_add, add_mul, add_mul, map_add, map_add, h1, h2]
  | single a c =>
    rw [dil_single, ct_apply, ct_apply, coeff_single_mul_apply, coeff_single_mul_apply, stride2_coeff]
    congr 2
    simp [smul_neg]

lemma ct_toL (l : List (V × ℤ)) : ct (toL l : L R) =
    ((l.map (fun t => if t.1 = (0,0,0) then t.2 else 0)).sum : ℤ) := by
  induction l with
  | nil => simp [toL_nil, ct_apply]
  | cons t l ih =>
    rw [toL_cons, map_add, ih, List.map_cons, List.sum_cons, ct_apply, coeff_sgl]
    by_cases h : t.1 = (0,0,0)
    · rw [if_pos (by rw [h]; rfl), if_pos h]; push_cast; ring
    · rw [if_neg (fun h' => h (by rw [h']; rfl)), if_neg h]; push_cast; ring

lemma toL_flatten (Ss : List (List (V × ℤ))) : (toL Ss.flatten : L R) = (Ss.map toL).sum := by
  induction Ss with
  | nil => simp [toL_nil]
  | cons s Ss ih => rw [List.flatten_cons, toL_append, ih, List.map_cons, List.sum_cons]

lemma ct_mul_sum (X : L R) (S : List (L R)) (h : ∀ b ∈ S, ct (X * b) = 0) : ct (X * S.sum) = 0 := by
  induction S with
  | nil => simp [ct_apply]
  | cons b S ih =>
    rw [List.sum_cons, mul_add, map_add, h b (List.mem_cons_self ..), ih (fun c hc => h c (List.mem_cons_of_mem _ hc)),
      add_zero]

lemma ginv_w_gen (φ : V →+ ℤ) (v : V) (ci : R) (r : L R) (hr : WtB φ 0 r) (M : ℕ) :
    WtB φ (-(φ v)) (ginv v ci r M) := by
  have he : WtB φ 0 (-(single 0 ci * r)) := by
    have := (WtB.single (φ := φ) (A := 0) (0 : V) ci (by simp)).mul hr
    simpa using this.neg
  have hpow : ∀ k : ℕ, WtB φ 0 ((-(single 0 ci * r)) ^ k) := fun k => (he.pow k).mono (by simp)
  have h1 := WtB.single (φ := φ) (R := R) (-v) ci (le_refl _)
  have h2 := WtB.sum (φ := φ) (A := 0) (Finset.range M) (fun k => (-(single 0 ci * r)) ^ k) (fun k _ => hpow k)
  unfold ginv
  refine (h1.mul h2).mono ?_
  rw [map_neg]; linarith

end General

/-! ## Over `F2` -/

lemma two_eq_zero_F2 : (2 : L F2) = 0 := by
  have h : ((2 : ℕ) : L F2) = single 0 ((2 : ℕ) : F2) := natCast_def 2
  rw [show ((2 : ℕ) : F2) = 0 by decide, single_zero] at h
  exact_mod_cast h

lemma frob2 (f : L F2) : f ^ 2 = dil f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, ← hf, ← hg]
    have : (f + g) ^ 2 = f ^ 2 + g ^ 2 + 2 * (f * g) := by ring
    rw [this, two_eq_zero_F2, zero_mul, add_zero]
  | single a c =>
    rw [single_pow, dil_single]
    have : c ^ 2 = c := by fin_cases c <;> rfl
    rw [this]

/-- The finite closure criterion over `F2`. -/
theorem closure (φ : V →+ ℤ) (G r : L F2) (v : V) (K KB : ℤ) (Bs : List (L F2))
    (hr : WtB φ (-1) r) (hv : 0 ≤ φ v) (hG : WtB φ K G) (hK : 0 ≤ K)
    (hB : ∀ b ∈ Bs, WtB φ KB b)
    (hstep : ∀ b ∈ Bs, ∀ ρ : ℕ, ρ < 2 → ∃ S : List (L F2), (∀ c ∈ S, c ∈ Bs) ∧
      stride2 (G ^ ρ * b * (single v 1 * (single 0 1 + r))) = S.sum)
    (hbase : ∀ b ∈ Bs, ∀ M : ℕ, KB + 1 ≤ M → ct (b * ginv v 1 r M) = 0) :
    ∀ m : ℕ, ∀ b ∈ Bs, ∀ M : ℕ, (m : ℤ) * K + KB + 1 ≤ M → ct (G ^ m * b * ginv v 1 r M) = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b hb M hM
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, one_mul]
      exact hbase b hb M (by simpa using hM)
    · set h : L F2 := single v 1 * (single 0 1 + r) with hh
      set g : L F2 := ginv v 1 r M with hg
      set E : L F2 := (-(single 0 (1 : F2) * r)) ^ M with hE
      have hhg : h * g = 1 - E := ginv_mul v 1 1 (one_mul 1) r M
      obtain ⟨S, hS, hst⟩ := hstep b hb (m % 2) (Nat.mod_lt _ (by norm_num))
      have hm' : m / 2 < m := Nat.div_lt_self hm (by norm_num)
      have hpow : G ^ m = (G ^ (m / 2)) ^ 2 * G ^ (m % 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have eq1 : G ^ m * b * g = dil (G ^ (m / 2) * g) * (G ^ (m % 2) * b * h) + G ^ m * b * g * E := by
        rw [← frob2, hpow]
        linear_combination (-((G ^ (m / 2)) ^ 2 * G ^ (m % 2) * b * g)) * hhg
      rw [eq1, map_add, ct_dil_mul, hst]
      have hz1 : ct (G ^ (m / 2) * g * S.sum) = 0 := by
        apply ct_mul_sum
        intro c hc
        have hK2 : ((m / 2 : ℕ) : ℤ) * K ≤ (m : ℤ) * K :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self m 2) hK
        have := ih (m / 2) hm' c (hS c hc) M (by linarith)
        rw [show G ^ (m / 2) * g * c = G ^ (m / 2) * c * g by ring]
        exact this
      have hz2 : ct (G ^ m * b * g * E) = 0 := by
        rw [ct_apply]
        apply ct_eq_zero (φ := φ) (A := (m : ℤ) * K + KB + -(φ v) + -(M : ℤ))
        · exact (((hG.pow m).mul (hB b hb)).mul (ginv_w φ v 1 r hr M)).mul (ginv_E_w φ 1 r hr M)
        · linarith
      rw [hz1, hz2, add_zero]

/-- The base case from a mod-2 truncated inverse `gl` with `h gl = 1 - E`, `E` of weight `≤ -Mg`. -/
theorem base_of_gl (φ : V →+ ℤ) (b gl Eg r : L F2) (v : V) (KB : ℤ) (Mg : ℕ)
    (hr : WtB φ (-1) r) (hv : 0 ≤ φ v) (hB : WtB φ KB b) (hgl : WtB φ (-(φ v)) gl)
    (hgE : single v 1 * (single 0 1 + r) * gl = 1 - Eg) (hEw : WtB φ (-(Mg : ℤ)) Eg) (hMg : KB + 1 ≤ Mg)
    (hct : ct (b * gl) = 0) : ∀ M : ℕ, KB + 1 ≤ M → ct (b * ginv v 1 r M) = 0 := by
  intro M hM
  set h : L F2 := single v 1 * (single 0 1 + r)
  set g : L F2 := ginv v 1 r M
  set E : L F2 := (-(single 0 (1 : F2) * r)) ^ M
  have hhg : h * g = 1 - E := ginv_mul v 1 1 (one_mul 1) r M
  have e1 : b * g = b * gl - b * gl * E + b * g * Eg := by
    linear_combination (b * gl) * hhg - (b * g) * hgE
  rw [e1, map_add, map_sub, hct]
  have z1 : ct (b * gl * E) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := KB + -(φ v) + -(M : ℤ))
    · exact ((hB.mul hgl).mul (ginv_E_w φ 1 r hr M))
    · linarith
  have z2 : ct (b * g * Eg) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := KB + -(φ v) + -(Mg : ℤ))
    · exact ((hB.mul (ginv_w φ v 1 r hr M)).mul hEw)
    · linarith
  rw [z1, z2]; simp

/-- The base case from a truncated inverse `gl` whose error splits into three parts: small weight, small
x-exponent, small y-exponent (`r` has only nonpositive x- and y-exponents). -/
theorem base_of_gl3 (φ : V →+ ℤ) (b gl E1 E2 E3 r : L F2) (v : V) (KB bx by' a1 a2 : ℤ) (Mg : ℕ)
    (hr : WtB φ (-1) r) (hv : 0 ≤ φ v) (hB : WtB φ KB b) (hgl : WtB φ (-(φ v)) gl)
    (hrx : WtB px 0 r) (hry : WtB py 0 r) (hBx : WtB px bx b) (hBy : WtB py by' b)
    (hgE : single v 1 * (single 0 1 + r) * gl = 1 - (E1 + E2 + E3))
    (hE1 : WtB px (-a1) E1) (hE2 : WtB py (-a2) E2) (hE3 : WtB φ (-(Mg : ℤ)) E3)
    (ha1 : bx - v.1 < a1) (ha2 : by' - v.2.1 < a2) (hMg : KB + 1 ≤ Mg)
    (hct : ct (b * gl) = 0) : ∀ M : ℕ, KB + 1 ≤ M → ct (b * ginv v 1 r M) = 0 := by
  intro M hM
  set h : L F2 := single v 1 * (single 0 1 + r)
  set g : L F2 := ginv v 1 r M
  set E : L F2 := (-(single 0 (1 : F2) * r)) ^ M
  have hhg : h * g = 1 - E := ginv_mul v 1 1 (one_mul 1) r M
  have e1 : b * g = b * gl - b * gl * E + (b * g * E1 + b * g * E2 + b * g * E3) := by
    linear_combination (b * gl) * hhg - (b * g) * hgE
  rw [e1, map_add, map_sub, hct, map_add, map_add]
  have z1 : ct (b * gl * E) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := KB + -(φ v) + -(M : ℤ))
    · exact ((hB.mul hgl).mul (ginv_E_w φ 1 r hr M))
    · linarith
  have z2 : ct (b * g * E1) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := px) (A := bx + -(px v) + -a1)
    · exact ((hBx.mul (ginv_w_gen px v 1 r hrx M)).mul hE1)
    · show bx + -v.1 + -a1 < 0; linarith
  have z3 : ct (b * g * E2) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := py) (A := by' + -(py v) + -a2)
    · exact ((hBy.mul (ginv_w_gen py v 1 r hry M)).mul hE2)
    · show by' + -v.2.1 + -a2 < 0; linarith
  have z4 : ct (b * g * E3) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := KB + -(φ v) + -(Mg : ℤ))
    · exact ((hB.mul (ginv_w φ v 1 r hr M)).mul hE3)
    · linarith
  rw [z1, z2, z3, z4]; simp

/-- Equality of two integer lists modulo 2, certified by `l1 = l2 + 2 Q` through a Kronecker substitution. -/
theorem mod2_of_kron (l1 l2 Q : List (V × ℤ)) (lo hi : V) (d1 d2 : ℤ) (T : ℕ) (hT : (T : ℚ) ≠ 0) (S : ℤ)
    (hd1 : hi.1 - lo.1 < d1) (hd2 : hi.2.1 - lo.2.1 < d2)
    (hbox : (inBox lo hi l1 && inBox lo hi (l2 ++ lmul [((0,0,0),2)] Q)) = true)
    (hpos : (kpos d1 d2 S l1 && kpos d1 d2 S (l2 ++ lmul [((0,0,0),2)] Q)) = true)
    (hbd : labs l1 + labs (l2 ++ lmul [((0,0,0),2)] Q) < T)
    (hk : kv T d1 d2 S l1 = kv T d1 d2 S (l2 ++ lmul [((0,0,0),2)] Q)) :
    (toL l1 : L F2) = toL l2 := by
  simp only [Bool.and_eq_true] at hbox hpos
  set l2' := l2 ++ lmul [((0,0,0),2)] Q with hl2'
  have hZ : (toL l1 : L ℤ) = toL l2' := by
    rw [← sub_eq_zero]
    apply eq_zero_of_ev T hT d1 d2
    · intro a ha b hb hab
      have bP := (Box.toL (R := ℤ) l1 hbox.1).sub (Box.toL l2' hbox.2)
      exact kexp_inj d1 d2 lo hi a b hd1 hd2 (bP a ha) (bP b hb) hab
    · intro m
      have := abs_coeff_le (toL l1 - toL l2' : L ℤ) m
      have h2 := (l1_sub (toL l1 : L ℤ) (toL l2')).trans (add_le_add (l1_toL l1) (l1_toL l2'))
      linarith
    · have e1 := ev_toL T hT d1 d2 S l1 hpos.1
      have e2 := ev_toL T hT d1 d2 S l2' hpos.2
      have hTS : ((T : ℚ) ^ S) ≠ 0 := zpow_ne_zero _ hT
      have : ev T hT d1 d2 (toL l1 - toL l2') * (T : ℚ) ^ S = 0 := by
        rw [map_sub, sub_mul, e1, e2, hk, sub_self]
      exact (mul_eq_zero.mp this).resolve_right hTS
  have hF := congrArg (mapRingHom V (Int.castRingHom F2)) hZ
  rw [map_toL, map_toL, hl2', toL_append, toL_lmul, toL_cons, toL_nil, add_zero] at hF
  rw [hF]
  have : (single ((0,0,0) : V) ((2 : ℤ) : F2) : L F2) = 0 := by
    rw [show ((2 : ℤ) : F2) = 0 by decide, single_zero]
  rw [this, zero_mul, add_zero]

/-! ## The binomial reduction with the extra factor 2 -/

lemma term_dvd2 (r n i : ℕ) (hn : 2 ^ r ∣ n) (hi : i < n) (a b : ℤ) (ha : 2 ∣ a)
    (hB : ∀ s : ℕ, 2 ^ s ∣ i + 1 → (2 : ℤ) ^ (s + 1) ∣ b) :
    (2 : ℤ) ^ (r + 1) ∣ (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * a - b) := by
  obtain ⟨e, t, hpt, hjt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i + 1) (by omega) 2 (by norm_num)
  have hjn : (i + 1) * n.choose (i+1) = n * (n - 1).choose i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, Nat.add_one_mul_choose_eq m i]
    ring
  have h1 : 2 ^ r ∣ (i + 1) * n.choose (i+1) := by rw [hjn]; exact Dvd.dvd.mul_right hn _
  have h2 : 2 ^ r ∣ 2 ^ e * n.choose (i+1) := by
    have hc : Nat.Coprime (2 ^ r) t :=
      Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hpt)
    have h3 : 2 ^ r ∣ (2 ^ e * n.choose (i+1)) * t := by
      have : (2 ^ e * n.choose (i+1)) * t = (2 ^ e * t) * n.choose (i+1) := by ring
      rw [this, ← hjt]; exact h1
    exact (Nat.Coprime.dvd_mul_right hc).mp h3
  have hBe := hB e (by rw [hjt]; exact Dvd.intro _ rfl)
  obtain ⟨a', rfl⟩ := ha
  have h1' : (2 : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * (i + 1 : ℕ) := by
    have := Int.natCast_dvd_natCast.mpr h1
    push_cast at this ⊢
    rw [mul_comm]; exact this
  have h2' : (2 : ℤ) ^ r ∣ (2 : ℤ) ^ e * (n.choose (i+1) : ℤ) := by
    have := Int.natCast_dvd_natCast.mpr h2
    push_cast at this; exact this
  obtain ⟨q1, hq1⟩ := h1'
  obtain ⟨q2, hq2⟩ := h2'
  obtain ⟨q3, hq3⟩ := hBe
  refine ⟨q1 * a' - q2 * q3, ?_⟩
  rw [hq3, pow_succ]
  linear_combination (2 * a') * hq1 - (2 * q3) * hq2

/-- `S_k(x)` is even for odd `x` and `k ≥ 1`. -/
lemma row_even (x : ℤ) (hx : Odd x) (k : ℕ) : 2 ∣ OMA.S_oeis_a202750.row x (k + 1) := by
  unfold OMA.S_oeis_a202750.row
  have hsum : ∑ j ∈ Finset.range (k + 1 + 1), (((k + 1).choose j : ℕ) : ℤ) = 2 ^ (k + 1) := by
    have := Nat.sum_range_choose (k + 1)
    exact_mod_cast this
  have h2 : (2 : ℤ) ∣ ∑ j ∈ Finset.range (k + 1 + 1), (((k + 1).choose j : ℕ) : ℤ) := by
    rw [hsum, pow_succ]; exact Dvd.intro_left _ rfl
  have hd : (2 : ℤ) ∣ ∑ j ∈ Finset.range (k + 1 + 1),
      ((((k + 1).choose j : ℕ) : ℤ) ^ 4 * x ^ j - (((k + 1).choose j : ℕ) : ℤ)) := by
    apply Finset.dvd_sum
    intro j _
    set c : ℤ := (((k + 1).choose j : ℕ) : ℤ)
    have hxj : Even (x ^ j - 1) := (hx.pow).sub_odd odd_one
    obtain ⟨u, hu⟩ := hxj
    have hc : 2 ∣ c ^ 4 - c := by
      rcases Int.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨8 * t ^ 4 - t, by rw [ht]; ring⟩
      · exact ⟨8 * t ^ 4 + 16 * t ^ 3 + 12 * t ^ 2 + 3 * t, by rw [ht]; ring⟩
    obtain ⟨q, hq⟩ := hc
    exact ⟨c ^ 4 * u + q, by linear_combination c ^ 4 * hu + hq⟩
  have := dvd_add hd h2
  rw [← Finset.sum_add_distrib] at this
  simpa using this

/-- `α_J = c_(J-1) + c_(J-2)` is even for odd `x`. -/
lemma alpha_even (x : ℤ) (hx : Odd x) (i : ℕ) : 2 ∣ ψ x (X ^ (i + 1)) + ψ x (X ^ i) := by
  have hp : (X : ℤ[X]) ^ (i + 1) + X ^ i = ∑ t ∈ Finset.range (i + 1),
      C (((-1 : ℤ) ^ (i - t)) * (i.choose t : ℤ)) * (X + 1) ^ (t + 1) := by
    have e : (X : ℤ[X]) ^ (i + 1) + X ^ i = ((X + 1) + (-1)) ^ i * (X + 1) := by ring
    rw [e, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [← ψ_add, hp, ψ_sum]
  apply Finset.dvd_sum
  intro t _
  rw [ψ_C_mul, ψ_L]
  exact Dvd.dvd.mul_left (row_even x hx t) _

/-- The local statement at 2 with the extra factor, from `2^(s+1) ∣ β_J` for `2^s ∣ J`. -/
theorem local2_of_ctdiv (x : ℤ) (A B : ℕ) (hx : Odd x) (hB : 2 ∣ B)
    (hct : ∀ s m : ℕ, 2 ^ s ∣ m + 2 → (2 : ℤ) ^ (s + 1) ∣ ct (toL (lG x) ^ m * toL (lH x A B) : L ℤ)) :
    ∀ n r : ℕ, 2 ^ r ∣ n → (2 : ℤ) ^ (r + 1) ∣ ∑ k ∈ Finset.range n,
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
  · have h0 : (2 : ℤ) ^ r ∣ (n : ℤ) := by exact_mod_cast hn
    have hB' : (2 : ℤ) ∣ (B : ℤ) := by exact_mod_cast hB
    rw [Nat.zero_add, Nat.choose_one_right]
    have : (n : ℤ) * (((A : ℤ) * ((0 : ℕ) : ℤ) + B) * ψ x (X ^ 0) + (A : ℤ) * ((0 : ℕ) : ℤ) * ψ x (X ^ (0 - 1))) =
        ((n : ℤ) * B) * ψ x (X ^ 0) := by push_cast; ring
    rw [this, pow_succ]
    exact Dvd.dvd.mul_right (mul_dvd_mul h0 hB') _
  · have hB2 : ∀ s : ℕ, 2 ^ s ∣ (i + 1) + 1 →
        (2 : ℤ) ^ (s + 1) ∣ -(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i)) := by
      intro s hs
      have h := hct s i hs
      have e : (toL (lG x) : L ℤ) ^ i * toL (lH x A B) =
          (((B : ℤ) - A : ℤ) : L ℤ) * toL (lG x) ^ (i+1) + ((-(A : ℤ) : ℤ) : L ℤ) * toL (lG x) ^ i := by
        rw [H_eq]; ring
      rw [e, map_add, ct_intCast_mul, ct_intCast_mul] at h
      rw [hcm, hcm, dvd_neg]; exact h
    have ha : (2 : ℤ) ∣ (A : ℤ) * (ψ x (X ^ (i+1)) + ψ x (X ^ i)) :=
      Dvd.dvd.mul_left (alpha_even x hx i) _
    have := term_dvd2 r n (i+1) hn hi' ((A : ℤ) * (ψ x (X ^ (i+1)) + ψ x (X ^ i)))
      (-(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i))) ha hB2
    rw [show i + 1 - 1 = i by omega]
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by rw [← hq]; push_cast; ring⟩

end A202750

-- ===== A2Row =====
/-! The extra factor 2 for one row, from an odd certificate and finite closure data. -/

namespace A202750
open AddMonoidAlgebra Polynomial

/-- Constant term of a list. -/
def ctlist (l : List (V × ℤ)) : ℤ := (l.map (fun t => if t.1 = (0,0,0) then t.2 else 0)).sum

lemma h_eq_lh {R : Type*} [CommRing R] (lh lr : List (V × ℤ)) (v : V)
    (hlh : lh = lmul [(v, 1)] (((0,0,0), 1) :: lr)) :
    (toL lh : L R) = single v 1 * (single 0 1 + toL lr) := by
  rw [hlh, toL_lmul, toL_cons, toL_cons, toL_nil, add_zero]
  simp
  rfl

set_option maxHeartbeats 2000000 in
/-- A closure step `stride2(G^ρ B h)` assembled from smaller mod-2 checks: `G^ρ B ≡ P`, `h ≡ h1 + h2 + h3`,
`stride2(P h_k) ≡ Y_k`, `Y1 + Y2 + Y3 ≡ C`. -/
lemma step_chain3 (lg lb lh P h1 h2 h3 Y1 Y2 Y3 C : List (V × ℤ))
    (hA : (toL (lmul lg lb) : L F2) = toL P) (hH : (toL lh : L F2) = toL (List.flatten [h1, h2, h3]))
    (hB1 : (toL (strideL (lmul P h1)) : L F2) = toL Y1) (hB2 : (toL (strideL (lmul P h2)) : L F2) = toL Y2)
    (hB3 : (toL (strideL (lmul P h3)) : L F2) = toL Y3)
    (hC : (toL (List.flatten [Y1, Y2, Y3]) : L F2) = toL C) :
    (toL (strideL (lmul (lmul lg lb) lh)) : L F2) = toL C := by
  rw [← stride2_toL, toL_lmul, hA, hH, ← hC]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, toL_append, mul_add, map_add]
  rw [← toL_lmul, ← toL_lmul, ← toL_lmul, stride2_toL, stride2_toL, stride2_toL, hB1, hB2, hB3]

lemma wtb_list {R : Type*} [CommRing R] (φ : V →+ ℤ) (l : List (V × ℤ)) (A : ℤ)
    (h : ∀ t ∈ l, φ t.1 ≤ A) : WtB φ A (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    rw [toL_cons]
    exact (WtB.single t.1 _ (h t (List.mem_cons_self ..))).add (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem two_adic_row (x : ℤ) (A B : ℕ) (hx : Odd x) (hB : 2 ∣ B)
    (cD : ℤ) (hcD : cD = 1) (lh lr lR1 lR2 lR3 : List (V × ℤ)) (v w : V) (K KR KB : ℤ)
    (hid : single 0 cD * toL (lH x A B) * toL lh ^ 2 =
      (toL (lG x) * toL lh * th px (toL lR1) - toL lR1 * th px (toL (lG x) * toL lh)) +
      (toL (lG x) * toL lh * th py (toL lR2) - toL lR2 * th py (toL (lG x) * toL lh)) +
      (toL (lG x) * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL (lG x) * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), 1) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hGw : (lG x).all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : (lH x A B).all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (lBs : List (List (V × ℤ)))
    (hBw : lBs.all (fun lb => lb.all (fun t => decide (wtf w t.1 ≤ KB))) = true) (hKB : 0 ≤ KB)
    (hstep : ∀ lb ∈ lBs, ∀ ρ : ℕ, ρ < 2 → ∃ Ss : List (List (V × ℤ)), (∀ c ∈ Ss, c ∈ lBs) ∧
      (toL (strideL (lmul (lmul (lGr x ρ) lb) lh)) : L F2) = toL Ss.flatten)
    (hW : ∃ Ss : List (List (V × ℤ)), (∀ c ∈ Ss, c ∈ lBs) ∧
      (toL (lmul (thl px (lG x)) lR1 ++ lmul (thl py (lG x)) lR2 ++ lmul (thl pz (lG x)) lR3) : L F2) =
        toL Ss.flatten)
    (lgl lE1 lE2 lE3 : List (V × ℤ)) (Mg : ℕ) (bx by' a1 a2 : ℤ)
    (hgc : (toL (lmul lh lgl) : L F2) = toL (((0,0,0),1) :: lmul [((0,0,0),-1)] (lE1 ++ lE2 ++ lE3)))
    (hglw : lgl.all (fun t => decide (wtf w t.1 ≤ -(wtf w v))) = true)
    (hE1w : lE1.all (fun t => decide (t.1.1 ≤ -a1)) = true)
    (hE2w : lE2.all (fun t => decide (t.1.2.1 ≤ -a2)) = true)
    (hE3w : lE3.all (fun t => decide (wtf w t.1 ≤ -(Mg : ℤ))) = true)
    (hrxy : lr.all (fun t => decide (t.1.1 ≤ 0 ∧ t.1.2.1 ≤ 0)) = true)
    (hBxy : lBs.all (fun lb => lb.all (fun t => decide (t.1.1 ≤ bx ∧ t.1.2.1 ≤ by'))) = true)
    (ha1 : bx - v.1 < a1) (ha2 : by' - v.2.1 < a2) (hMg : KB + 1 ≤ Mg)
    (hct : lBs.all (fun lb => ctlist (lmul lb lgl) % 2 == 0) = true) :
    ∀ n r : ℕ, 2 ^ r ∣ n → (2 : ℤ) ^ (r + 1) ∣ ∑ k ∈ Finset.range n,
      ((A * k + B : ℕ) : ℤ) * OMA.S_oeis_a202750.row x k := by
  apply local2_of_ctdiv x A B hx hB
  intro s m hs
  simp only [Bool.and_eq_true] at hRw
  obtain ⟨⟨r1, r2⟩, r3⟩ := hRw
  have hv' : 0 ≤ wt w v := by rw [wt_apply]; exact hv
  -- the certificate over ℤ with explicit value
  have hid' := hid
  rw [hcD, ← one_def, one_mul] at hid'
  set M : ℕ := ((m : ℤ) * K + K + KR + KB + 1).toNat with hMdef
  have hmK : 0 ≤ (m : ℤ) * K := mul_nonneg (Int.natCast_nonneg m) hK
  have hMz : (M : ℤ) = (m : ℤ) * K + K + KR + KB + 1 := by
    rw [hMdef, Int.toNat_of_nonneg (by linarith)]
  have hX := cert_main_X (wt w) (toL (lG x)) (toL (lH x A B)) (toL lh) (toL lr) (toL lR1) (toL lR2) (toL lR3)
    (1 : ℤ) 1 v K KR hid' (h_eq_lh lh lr v hlh) hv' (one_mul 1) (WtB.of_all w lr (-1) hrw)
    (WtB.of_all w _ K hGw) (WtB.of_all w _ K hHw) (WtB.of_all w _ KR r1) (WtB.of_all w _ KR r2)
    (WtB.of_all w _ KR r3) hK hKR m M (by rw [hMz]; linarith)
  set X : ℤ := -(ct ((1 - (-(single 0 (1 : ℤ) * toL lr)) ^ M) *
        (toL (lG x) ^ m * th px (toL (lG x)) * toL lR1 * ginv v 1 (toL lr) M)) +
      ct ((1 - (-(single 0 (1 : ℤ) * toL lr)) ^ M) *
        (toL (lG x) ^ m * th py (toL (lG x)) * toL lR2 * ginv v 1 (toL lr) M)) +
      ct ((1 - (-(single 0 (1 : ℤ) * toL lr)) ^ M) *
        (toL (lG x) ^ m * th pz (toL (lG x)) * toL lR3 * ginv v 1 (toL lr) M))) with hXdef
  -- X is even: reduce modulo 2
  have hX2 : (X : F2) = 0 := by
    have hctm : ∀ f : L ℤ, ((ct f : ℤ) : F2) = ct (mapRingHom V (Int.castRingHom F2) f) := fun f => by
      rw [ct_apply, ct_apply, coeff_mapRingHom]; rfl
    have hg : mapRingHom V (Int.castRingHom F2) (ginv v 1 (toL lr) M) = ginv v 1 (toL lr) M := by
      unfold ginv
      simp only [map_mul, map_sum, map_pow, map_neg, mapRingHom_single, map_one, map_toL]
    have hE : mapRingHom V (Int.castRingHom F2) ((-(single 0 (1 : ℤ) * toL lr)) ^ M) = (-(single 0 (1 : F2) * toL lr)) ^ M := by
      simp only [map_pow, map_neg, map_mul, mapRingHom_single, map_one, map_toL]
    rw [hXdef]
    push_cast
    rw [hctm, hctm, hctm]
    simp only [map_mul, map_sub, map_one, map_pow, map_th, map_toL, hg, hE]
    -- now over F2
    set Gf : L F2 := toL (lG x)
    set gf : L F2 := ginv v 1 (toL lr) M
    set Ef : L F2 := (-(single 0 (1 : F2) * toL lr)) ^ M
    have hrF : WtB (wt w) (-1) (toL lr : L F2) := WtB.of_all w lr (-1) hrw
    have hGF : WtB (wt w) K Gf := WtB.of_all w _ K hGw
    have hEF : WtB (wt w) (-(M : ℤ)) Ef := ginv_E_w (wt w) 1 _ hrF M
    have hgF : WtB (wt w) 0 gf := (ginv_w (wt w) v 1 _ hrF M).mono (by linarith)
    have zE : ∀ (δ : V →+ ℤ) (Rl : List (V × ℤ)), Rl.all (fun t => decide (wtf w t.1 ≤ KR)) = true →
        ct ((1 - Ef) * (Gf ^ m * th δ Gf * toL Rl * gf)) = ct (Gf ^ m * th δ Gf * toL Rl * gf) := by
      intro δ Rl hRl
      rw [sub_mul, one_mul, map_sub]
      have : ct (Ef * (Gf ^ m * th δ Gf * toL Rl * gf)) = 0 := by
        rw [ct_apply]
        apply ct_eq_zero (φ := wt w) (A := -(M : ℤ) + ((m : ℤ) * K + K + KR + 0))
        · exact hEF.mul ((((hGF.pow m).mul (hGF.th δ)).mul (WtB.of_all w Rl KR hRl)).mul hgF)
        · rw [hMz]; linarith
      rw [this, sub_zero]
    rw [zE px lR1 r1, zE py lR2 r2, zE pz lR3 r3]
    -- the closure
    set Bs : List (L F2) := lBs.map toL with hBs
    have hhF : (toL lh : L F2) = single v 1 * (single 0 1 + toL lr) := h_eq_lh lh lr v hlh
    have hBwF : ∀ b ∈ Bs, WtB (wt w) KB b := by
      intro b hb
      obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hb
      exact WtB.of_all w lb KB (List.all_eq_true.mp hBw lb hlb)
    have hstepF : ∀ b ∈ Bs, ∀ ρ : ℕ, ρ < 2 → ∃ S : List (L F2), (∀ c ∈ S, c ∈ Bs) ∧
        stride2 (Gf ^ ρ * b * (single v 1 * (single 0 1 + toL lr))) = S.sum := by
      intro b hb ρ hρ
      obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hb
      obtain ⟨Ss, hSs, hst⟩ := hstep lb hlb ρ hρ
      refine ⟨Ss.map toL, fun c hc => ?_, ?_⟩
      · obtain ⟨lc, hlc, rfl⟩ := List.mem_map.mp hc
        exact List.mem_map.mpr ⟨lc, hSs lc hlc, rfl⟩
      · have hGr : Gf ^ ρ = toL (lGr x ρ) := by
          rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
          · simp [lGr, toL_cons, toL_nil, one_def]
            rfl
          · simp [lGr, Gf]
        rw [hGr, ← hhF, ← toL_lmul, ← toL_lmul, stride2_toL, hst, toL_flatten]
    have hbaseF : ∀ b ∈ Bs, ∀ M' : ℕ, KB + 1 ≤ M' → ct (b * ginv v 1 (toL lr) M') = 0 := by
      intro b hb
      obtain ⟨lb, hlb', rfl⟩ := List.mem_map.mp hb
      have hlb := List.all_eq_true.mp hBxy lb hlb'
      apply base_of_gl3 (wt w) (toL lb) (toL lgl) (toL lE1) (toL lE2) (toL lE3) (toL lr) v KB bx by' a1 a2 Mg
        hrF hv' (WtB.of_all w lb KB (List.all_eq_true.mp hBw lb hlb'))
      · have := WtB.of_all (R := F2) w lgl _ hglw
        rwa [wt_apply]
      · exact wtb_list px lr 0 (fun t ht => (decide_eq_true_iff.mp (List.all_eq_true.mp hrxy t ht)).1)
      · exact wtb_list py lr 0 (fun t ht => (decide_eq_true_iff.mp (List.all_eq_true.mp hrxy t ht)).2)
      · exact wtb_list px lb bx (fun t ht => (decide_eq_true_iff.mp (List.all_eq_true.mp hlb t ht)).1)
      · exact wtb_list py lb by' (fun t ht => (decide_eq_true_iff.mp (List.all_eq_true.mp hlb t ht)).2)
      · rw [← hhF, ← toL_lmul, hgc, toL_cons, toL_lmul, toL_cons, toL_nil, add_zero, toL_append, toL_append]
        simp only [Prod.mk_zero_zero, Int.cast_one, Int.cast_neg, single_neg, neg_mul, ← one_def, one_mul]
        ring
      · exact wtb_list px lE1 (-a1) (fun t ht => decide_eq_true_iff.mp (List.all_eq_true.mp hE1w t ht))
      · exact wtb_list py lE2 (-a2) (fun t ht => decide_eq_true_iff.mp (List.all_eq_true.mp hE2w t ht))
      · exact WtB.of_all w lE3 _ hE3w
      · exact ha1
      · exact ha2
      · exact hMg
      · rw [← toL_lmul, ct_toL]
        have h1 := List.all_eq_true.mp hct lb hlb'
        simp only [beq_iff_eq] at h1
        have h2 : (2 : ℤ) ∣ ctlist (lmul lb lgl) := Int.dvd_of_emod_eq_zero h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    have hcl := closure (wt w) Gf (toL lr) v K KB Bs hrF hv' hGF hK hBwF hstepF hbaseF
    obtain ⟨Ss, hSs, hWS⟩ := hW
    have hWF : th px Gf * toL lR1 + th py Gf * toL lR2 + th pz Gf * toL lR3 = (Ss.map toL).sum := by
      rw [← toL_flatten, ← hWS, toL_append, toL_append, toL_lmul, toL_lmul, toL_lmul, th_toL, th_toL, th_toL]
    have hsum : ct (Gf ^ m * th px Gf * toL lR1 * gf) + ct (Gf ^ m * th py Gf * toL lR2 * gf) +
        ct (Gf ^ m * th pz Gf * toL lR3 * gf) = ct ((Gf ^ m * gf) * (Ss.map toL).sum) := by
      have e : Gf ^ m * th px Gf * toL lR1 * gf + Gf ^ m * th py Gf * toL lR2 * gf +
          Gf ^ m * th pz Gf * toL lR3 * gf =
          (Gf ^ m * gf) * (th px Gf * toL lR1 + th py Gf * toL lR2 + th pz Gf * toL lR3) := by ring
      rw [← map_add, ← map_add, e, hWF]
    rw [hsum, ct_mul_sum]
    · simp
    · intro c hc
      obtain ⟨lc, hlc, rfl⟩ := List.mem_map.mp hc
      have := hcl m (toL lc) (List.mem_map.mpr ⟨lc, hSs lc hlc, rfl⟩) M (by rw [hMz]; linarith)
      rw [show Gf ^ m * gf * toL lc = Gf ^ m * toL lc * gf by ring]
      exact this
  have h2X : (2 : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X 2).mp hX2
  have hs' : (2 : ℤ) ^ s ∣ ((m + 2 : ℕ) : ℤ) := by exact_mod_cast hs
  rw [hX, pow_succ]
  exact mul_dvd_mul hs' h2X

end A202750

-- ===== A2Data_xm9 =====
/-! Row x = -9: data for the extra factor 2 (generated by gen/gen_two.py from cert_xm9.json).
Closure basis of dimension 10 (`lB_xm9`), weight w = (1, 1, 0), KB = 15, Mg = 16. -/

namespace A202750
open AddMonoidAlgebra
def lB_xm9_0 : List (V × ℤ) := dec7 24 228 542557307076075519123457450278207303138283476784764874815077321109314656694517368530725742399147995578426639756363209686538877310099555985012476614492759887596836542819834255731752259327115970604658584983323711724327364845505418117593705910247202526665369609274213107716165495129765083338336688614663046380729438959874905326368285373583236084334962044545617352440685980640084570961933231227216563358833538025683052053518775910212602028584068837974672358680673823965149236059527271488359756986941162413368938182413691444249004756168089843370042247192701614638855746543666358720344449320460863059124583205550855148173674356560901781800595830423718727050878398406815016670126902452279943442862402386913986074888396399341299061300453638430285949249268949945088360270440518800140184563000229519067548141702375262774999793482621154235674864336300001254695294427744482988605774372387389813567371099334469300922341979600794243570008527852337805690122307009401021995351263520890292677107008785188884689473752900386469069752419836039552287996178457035331193414301070598222403072257588944212168579465796625666995312469194053557358062720317145545757624809601368507663594350655002877276229908987064536083636705081654761951306438143228045587736939122681207018152788116382394137898053355579382935170842660204308691038857202852728749990726245570371882485383454147822413401367767263351935674076881826606652759470248072506887198593161333822191379962136542923382813073706156710965586320015522617638618765752943453041208244829693408137101732654744123741330918854967122424050641061515149235434205981215505840647184681411897776406026641658616385838609963636282526506942
def lB_xm9_1 : List (V × ℤ) := dec7 24 80 29822351874699124747271081168264556371960472906441756665772389212328578347696927322869113218350335157057453776770863977186649477049382954798620855255797007265139261864355627421508580722083347689193988353776885802607105325563366022356928547347720472470717939013932328070745373595710719052744720536634281167133308273083066992521153136447157663525230505363842905845031707014464120867466285651244760717046375744979627058312066529773561059171802416511089507570661632129439032308748340427658014587769251581144529733117177682795804466016495881600607426483725426849651323398917282849087
def lB_xm9_2 : List (V × ℤ) := dec7 24 86 665076828882586011394250744982181282273523622088769076571984791265335941072002181487668659782377141983307958389830169273369404079257094093031783103771615003585273436858300314256984142004919393385599812124316275663655483987740463976715994641122428386367491780329185759017581348787459323637490867816940399506819380931831029726741280611598342767304978115764317791054593929845032401105671162260595392571639436430504494659590240029632792205144519275747034394841047615619680843787310818311605456222702008906080304860757536837962671894680790602679873679120983115564865113479574482007066746514807455341859989224065649675514929599
def lB_xm9_3 : List (V × ℤ) := dec7 24 84 2362770140886237989058731279369202441303509280392075904182856495074835559958711907546742530565505924421487877594829692911950723926933859038110449369326874432401038081183038929625322634438496016932249450731703992256346256724570339909467105566224535708110749861631025660179523294994720405927733891003865970261870883340849745961572398120946649639248058116697433692907192414740126911904550382587858489003903872427719723834325287251963524994562590264944878229665219183575900642776234324588056963799633885063614089028962508629256958126106945716575222097747854160994751799869686850374182928424995933554243336659391
def lB_xm9_4 : List (V × ℤ) := dec7 24 68 59965731925153742097167009550771270385219091144529740448760666647033987294045341595871449418167694161778741137937414499026466678373793801769414501072484550414127830149951088810245105985189376210823407644031214483374713847442270683722148913554492581792577899192713704233165589680586389567036746534699905122828525966716907069550640853632911061096147280479068442144546445412573032908665032257150782525416614487860581425579792536231851535398867735565343091334485230762808790376378046803828793791
def lB_xm9_5 : List (V × ℤ) := dec7 24 82 8394245799387924439325314833727995425162437756199821182233070065458478910233099713522132656463028296477771693538196567954761704135614825166591166331304095717178900351728166259002391418833721679026038619285794753494421993888053979984567472607953057589118133515739126112096814805837731716906926460957900471172104422409523848773570242795820490389137388948834522672148547931932771747450950051554939296232789522959521697780824420332275918087251328673044603830013702962301828173818066189559689915430793730951627152925430863108061172693791839336512621718679494829393500227815449666599027680981541311
def lB_xm9_6 : List (V × ℤ) := dec7 24 80 29822351874699124747271081168264556371960472902282915664940499430322863288020476463116973552478799724052059984370984159629644332310262471684665529783037508986559335015124771815285922660775963948165230598804279336443666663390764215309886340690176414295467805418510403604782085774945357714224521420105753664373314788704483681766266481961350348448433259907923249189503838855934339691255388592762002086734766025801874296576596353814228561531028656744458100338285171227551976698786357500266017839155919423404305040979886086897337874451948374599021229920218149744417237767924107698623
def lB_xm9_7 : List (V × ℤ) := dec7 24 78 105950277439245343015525268868744590989054447413463601229884066107400019932648695365781995944967863445951238704860457304974927068406369582310265950003994875872407405107883514899879270259764505406934432818321988630802075825188240825955162229765711586687071724880552023460183487764283022645827176972622749263651896836356168509835168693583379833638522446910476395853911544944709045703145776715957122617818618721811125243659247268466874732929560258700235946737930447402530849841610471132744281711643724880409867633524476748241474913295351906674932740384909886808383935
def lB_xm9_8 : List (V × ℤ) := dec7 24 84 2362770140886237989058731279369202441303509280389501705827776960496946237080501126263281561725174536031849844597140414758056569463802901854709744304897509261046399216105170066956330402391814602682127299524206558252596193698308621665800198034155444747521507694874768861123477609381269961329168111866177844149443277633092279901844736487465388458668045535496356859825868976095416087969891596495246771777953518826630797381931779189205060264930728814123924117700566830768397491102611174839660553902192282196254162629851210685125497026764741609569892666988716304287850437291186559887749103396286664638217849921983
def lB_xm9_9 : List (V × ℤ) := dec7 24 80 29822351874699124747271081168264556371960472902315406614117576985987324916561871610055948204169492559608110985601470971171723097576610668448516670832419270769726132247580853826227406442995194046854774506873620972596276958560734586097391566094677565703752363402374937008372100002193089803364418994027208027614170577324120023309882393541968066850195517194020121065992858900561326087466449284952706330054246057425719783434176269189215724108990289089792656447782790843031435080100321083235661174223333238621424412137249565608927182953362700875335325680245231520580685597297169392063
def lgl_xm9 : List (V × ℤ) := dec7 24 4 24794135009577764465289468984
def lE1_xm9 : List (V × ℤ) := dec7 24 21 16392318223486514490284605795543603847914567408590561399899759677902357831524242430442404152964338482866496882748463013619079542845868290189818030202424
def lE2_xm9 : List (V × ℤ) := dec7 24 4 24795976732580111552357604799
def lE3_xm9 : List (V × ℤ) := []
def lhc_xm9_0 : List (V × ℤ) := dec7 24 8 1964876030127331250058927774971015535319910125961890243136
def lhc_xm9_1 : List (V × ℤ) := dec7 24 8 1964924294754592571734400947632652178705963484107691270851
def lhc_xm9_2 : List (V × ℤ) := dec7 24 7 117121513696090760834277941043567696784880867222340
def lP_xm9_0_0 : List (V × ℤ) := dec7 24 228 542557307076075519123457450278207303138283476784764874815077321109314656694517368530725742399147995578426639756363209686538877310099555985012476614492759887596836542819834255731752259327115970604658584983323711724327364845505418117593705910247202526665369609274213107716165495129765083338336688614663046380729438959874905326368285373583236084334962044545617352440685980640084570961933231227216563358833538025683052053518775910212602028584068837974672358680673823965149236059527271488359756986941162413368938182413691444249004756168089843370042247192701614638855746543666358720344449320460863059124583205550855148173674356560901781800595830423718727050878398406815016670126902452279943442862402386913986074888396399341299061300453638430285949249268949945088360270440518800140184563000229519067548141702375262774999793482621154235674864336300001254695294427744482988605774372387389813567371099334469300922341979600794243570008527852337805690122307009401021995351263520890292677107008785188884689473752900386469069752419836039552287996178457035331193414301070598222403072257588944212168579465796625666995312469194053557358062720317145545757624809601368507663594350655002877276229908987064536083636705081654761951306438143228045587736939122681207018152788116382394137898053355579382935170842660204308691038857202852728749990726245570371882485383454147822413401367767263351935674076881826606652759470248072506887198593161333822191379962136542923382813073706156710965586320015522617638618765752943453041208244829693408137101732654744123741330918854967122424050641061515149235434205981215505840647184681411897776406026641658616385838609963636282526506942
def lY_xm9_0_0_0 : List (V × ℤ) := dec7 24 52 1521894821100186885693252877194724624796068779585020219986366519923080884553831823996742105872737363848545734658107352973339560059741603016502527960643499515445309582002919846153315324889342134098047411782563433368004576366821467611734778093624110326849041191755588411337956248648073032345676593038703032256914714730528884731505483030478774342265385769625625592124187830378815
def lY_xm9_0_0_1 : List (V × ℤ) := dec7 24 64 756873801433652359465416807014069017859971798752834409838410546547295206905949202089814760072189974100037925410688641823953911725290618842581973598491623366296604087241422494098135910585733536056486135488984098959506842299844620021365503940731328747817623758134387633441380614495297215478809873884815972982233891331893322644209658427425769857000774839004887500479787316018643939296902863303676474622819483341865494840613422167290263423473272522264235129724461249
def lY_xm9_0_0_2 : List (V × ℤ) := dec7 24 54 428375471871648180414106281543469595517256586827199671544526352348674126933355127317672656619472458196159924987350411132444826301800499983999977577111489662310332098323065777987216499915876055309232504643296301604013576271483353529478151642372551842198794256505610719942188749739131024978271983365036694007123604422448728369462934949374037189743124760989279344624635785905961700661369233857
def lP_xm9_0_1 : List (V × ℤ) := dec7 24 376 9870635247697373703926111541960561733642835914838855055990541825487405916433883829533541970091306638289882295312774004779528769289660558364648691898818281251887336473221832801163316369727417393369786442376208935898147988396817347304001084439448500622041318313599430789502375506530029478058728505512626357144111519333845098062786857792652068293835300295720691733815381337992946267514979260524705725141416018782186695489785347015062258781950525599899385041436799586546882023907829621410134096998392755040302822252382183577096041057533454168780932716326518575674468780930146762075674365115946855092158204882571493449798101338432381148062765447251605031759531943562124928962731797125925064936078418199099163640405743444618058889296911293897480191137311364802443309949781364214182304608986297545234849078993836862103121623453749696714436736595146127922335050971123907591266693117307573013679111447443056564030453036074896497828491513907660746075718905407851577035733759406418753444666161312545235462173113438234846256793806539494598444734467253864929894976165626164637276016890291027891982051703403201022985881980543773994645346544640053159263046979788569292416994079969914755580119827936227525884021700931359767748695372039079809993351624534492754268996636166096554260312271092395469630872763554464853474910671881388199620115447586498377681463038381444891374391770971073388132121888851255470306345178379652556064583440505782362734375556401333171336486613119163973707977175958928158004028530737998325033007843984804775616621134409735628631980367692589117787779664764565223922607431970839781281524481143504052053953094373681092205293096542921182626221260716004495758234278131703157689567246370013313289789501401874604983992354799366565210560181328815904883847284018285136994496555572409112194839821883123658227560889150960852285724981335114003583876950505998714654124508174057385157791011970640376192122272447863389927777147036136677884757156267704922801137390461398903045528210284438435039752241581022597643945536185087166532236493291557741865211840941389964532421674189444905678603839720970419501171760983442024281359364009119261251046964239618595492033022315536172221195352827243653595939785536106054522143977320274411341633998153254141771561214556434965082827133073777461967167821367193612638590370000680001360227974359127681850452244095096412499412146565754696155672279630947124106277716512653799308727489047311758165885811676871277511926029095074581765990289229469552978280019808956972207666655540615446192138840817319453586684206029032800253156939026414703205991754047012056003875068287787525413337630312331554668765792561641602461240821010338860788414063572647425323639491369310247587562713361450329464100539555645
def lY_xm9_0_1_0 : List (V × ℤ) := dec7 24 66 213041035631442971667726768663260285838465462808440967520902229112008862361550660474649571045952926727698543567134100996597237908215648949013953607262595971257668239891093654837180405343234242195439322463673847522117107850489703040704232973233115976031390650488618944796097075452787589531107988209176724414566580126840454932476447414982813883776367189412302015522442094657957175674916065452004276230222213377184167160869696903681932365997030191310209310551728946534795587871167
def lY_xm9_0_1_1 : List (V × ℤ) := dec7 24 66 213035859524611067582998851124610757960229101149116815963885824761143380916969593382273838786377059603260413125011309979193923642247479617592634770717781963556459162898500359632657251893320133973518711181695657620744837479764118070200329873126059020595572850181448630210792985388696635903518384496826565778868684004410995783530678072551075101132171775299806179750901023334066844029544878786261246699221327422271176293373616786106262678633748588936051351799940302120787073032640
def lY_xm9_0_1_2 : List (V × ℤ) := dec7 24 88 187202484920522843281515499495234254281646308298242548876757951019374833081363207973988761179305261324378236181559646153679750746747275580765790969762669699985472432148992034620519857770618218431601615093632340239749317874024767733809086898342833429813236943937440099954319292612930624658081046337393265736073021222843954952424433987508256511205208123704862044729553048099610450846227316682275939774853168100871091649136523702660093350163666701540056832218425574574275466260841612083789529869898972098098284801492524581467424746189965166982219764977472603266183588385133813361051778773880817724355245306926458397682261790904289401495745
def lP_xm9_1_0 : List (V × ℤ) := dec7 24 80 29822351874699124747271081168264556371960472906441756665772389212328578347696927322869113218350335157057453776770863977186649477049382954798620855255797007265139261864355627421508580722083347689193988353776885802607105325563366022356928547347720472470717939013932328070745373595710719052744720536634281167133308273083066992521153136447157663525230505363842905845031707014464120867466285651244760717046375744979627058312066529773561059171802416511089507570661632129439032308748340427658014587769251581144529733117177682795804466016495881600607426483725426849651323398917282849087
def lY_xm9_1_0_0 : List (V × ℤ) := dec7 24 12 155677370995819712980917916197699126114790937426098659770231589112967503810318755177025
def lY_xm9_1_0_1 : List (V × ℤ) := dec7 24 16 12334332662482902711158674365576601427217003668197614761991901557472034649936961128282406946286813086995258633364033
def lY_xm9_1_0_2 : List (V × ℤ) := dec7 24 14 43820352369006125407131938024672322145742704981668782027055070176933676676169896446323974273110122818
def lP_xm9_1_1 : List (V × ℤ) := dec7 24 198 98366844245351830366903692884632692666825476894859004925604813910824944881705103807521003309595707355066524555576116628957804743199503550242536651848244919948461386307381024488106903819299646641899739790725621278870316620955398386441758490478412526839776691742263713590460623562237340154851211873179363101638802737311554540209590173752336843840470877138097457105578846282809739447633173556888932942174965046620461585252467228760419100607093017946200742267467212945528796312801734167749467243545259253775546094510282110180611352111650547715878431441410523924670261946376210592638521623005285297423083939179514196000015447045975224894802528135358307507875528171697242956023909013572084735680887695762301014524415191253638409600431918733917909009843455971584000886029352539934312019143855934190501213891143993913490703464406433147367240917696795274174332802523084343888698525828808106091584114592359988684779282302198328828279681805139397780090429200051610936655468665634121735483386863074668560924525646200431350379318143447678679119973847516291159355202464906554047707431507060428157042407795724351639118851801853275714361523710728473215523729412341762673188426302211415226999188201290149002539083087138004815176123554338055413124137424492355271684380630580075761032752073455897732258585650421004780060404468100724457610153990014884100428421431116209560737919267644288382459327733585245222166802146017672653451630706569006963204286
def lY_xm9_1_1_0 : List (V × ℤ) := dec7 24 62 2688955397075530781644317030000028411408451210749023349457225515491379219585137314813234905544538250603622855170530561440682701173608522835723007882873751507734823196594467825115777296459006964797308548546386497224584075970558616059976107106968015813075886425039633631262284638465218875347908321612064531213646322270265910440043933762958287778492160319024867898549593747881037750768838528247961297395296711472850765022795386767304877112724657529279
def lY_xm9_1_1_1 : List (V × ℤ) := dec7 24 72 4750973852447893252652873817982236592553480627781085003609493307388543355564224406331375703235096745633641124541253018631694440071390284245737152591129281130794929505249969639615233669413229860331117600033763930687613653398603949281807370247818358438460357576562106152572656181712767751773775182082235190477099142782690108643943698881430578646266774381197805845946827046151668562381825760082843308525594255728435546371175518501127890175234107749628463816773084850649126139764298179235508907057847938306403536853632295105
def lY_xm9_1_1_2 : List (V × ℤ) := dec7 24 50 5406858600242343422008468274222460044597000731863500996434115642417926850322856899941763811168793363944137748191906543853266848082143388398338836671085421039527157908854429657468728120290351162978490086291261098782682740436771989988918874764443662705707174116481356893415884515774493481893065773168588666672643800354249897490127648935235795798810005843800482369
def lP_xm9_2_0 : List (V × ℤ) := dec7 24 86 665076828882586011394250744982181282273523622088769076571984791265335941072002181487668659782377141983307958389830169273369404079257094093031783103771615003585273436858300314256984142004919393385599812124316275663655483987740463976715994641122428386367491780329185759017581348787459323637490867816940399506819380931831029726741280611598342767304978115764317791054593929845032401105671162260595392571639436430504494659590240029632792205144519275747034394841047615619680843787310818311605456222702008906080304860757536837962671894680790602679873679120983115564865113479574482007066746514807455341859989224065649675514929599
def lY_xm9_2_0_0 : List (V × ℤ) := dec7 24 12 155677370995819712980917916203976180333833553093659123920223287565022846919949390193217
def lY_xm9_2_0_1 : List (V × ℤ) := dec7 24 12 155677370995819713021252520699157350649690086948663443207590471866683250348622485660225
def lY_xm9_2_0_2 : List (V × ℤ) := dec7 24 14 43817148388388089340687564381832593635043996179154163085311888389764644947950560568415711178177651010
def lP_xm9_2_1 : List (V × ℤ) := dec7 24 184 702717411491965677467313306334397266388486602586032120683159255026672822060615836640615234417653954756062892151598180950535792682644193574800046539786456235798857700724373118692816915903032365840985046080395425153787526648550439267589300120125713936346191890362067619013843466633059166806068863494627427726202560573224637423774714915902797812007580678088488723912773936850282895688720288944334504591155427363586474702844010344606076788049333063678152062690854406593098369941473221446624117838700280045643688193220439708210143841915019516508989629740709255700526320868882373979550320876406228881364527997892979959830208012563455247873432285621245149271350531824193011369952803457334076958670792170114210622166797057055056751036459436147249544094405917685648453646020880275360139100132030551054290958358603913107434843392586907524528874311489570876558163185946646535055137736207541922427243857929146849742274582483208152855413113915169364127389026616225159855658895531974836393517016954437560240028788216438596765624071202131414673182026633089820990529465813822122750115718539042772112289691303009746485293391799065051363447501451871386634524307369795209517580679821529418652921326080856403080788029836462120540201718683897240535743830127470214704213592600839681334332708005491046824802859489078056270904629497932557212011543372094
def lY_xm9_2_1_0 : List (V × ℤ) := dec7 24 60 9523147123552553094891500188692668646657889684786639040125818244414860885593107645287036373782185555730180792231905617846804834489352481245618472235952749532530206407905451224580301234866326457616394396291546816572030006205166325045627436733407657818926189009927049970306949894148182145348152496028651271413436912785315142392694572638689198071954126937672773640511227320980282013862759447596907974764447035136312350576569108181017023
def lY_xm9_2_1_1 : List (V × ℤ) := dec7 24 82 8394244206036413003440569887622031242173314867551515385055178918635492533083094994227152619792043487234764612050748716427587381804680666044672890600940803181008485867840448497964239837117587514635316661101764802425377138732295183792517325331497915584773127413352303722053870369658836215275957657127435026106470374974112574990838733424211188092923724579990413678568642496880370205894065349389173999629234134531775558608197000438774195713334176840169863748011870312440790805670706946678546016224541626237820271775037124420100271226249075499845153638347170078434000354007827214848152482551423169
def lY_xm9_2_1_2 : List (V × ℤ) := dec7 24 64 756892334325021565451268859040711923637290624605019247305062523570072121762225340501976328941067112493270096788938681806617367890137868515532654535480827626168320876350004484113376676871357998506147188731031324523438414867583900200852937239737461162339088895102855105159980286597869635029538781665156725056187790298262780520037832757465859684729405541113723253284718368587734525364439857764671247928066773115346053504756084988541802311190592696556348513549541953
def lP_xm9_3_0 : List (V × ℤ) := dec7 24 84 2362770140886237989058731279369202441303509280392075904182856495074835559958711907546742530565505924421487877594829692911950723926933859038110449369326874432401038081183038929625322634438496016932249450731703992256346256724570339909467105566224535708110749861631025660179523294994720405927733891003865970261870883340849745961572398120946649639248058116697433692907192414740126911904550382587858489003903872427719723834325287251963524994562590264944878229665219183575900642776234324588056963799633885063614089028962508629256958126106945716575222097747854160994751799869686850374182928424995933554243336659391
def lY_xm9_3_0_0 : List (V × ℤ) := dec7 24 16 12334032049050225616315283800154962067120670424524393412722314031356880591270567128150731816774343884937678285709889
def lY_xm9_3_0_1 : List (V × ℤ) := dec7 24 18 3471721383754896957996766851669961068406625819622414882748648234927533353925713374768862654346352330000490164114580355441235075649
def lY_xm9_3_0_2 : List (V × ℤ) := dec7 24 10 553050060155173551781983925778864730961659589943758644786303291205099842
def lP_xm9_3_1 : List (V × ℤ) := dec7 24 212 13769788887696859943151258957351880046957027976078266112331597030633498289584629632441443261964768318607447893758504994736736007657863758341120473459788621535733571981022443581774186478070518777761493632817552257220861123900594648175459733256268624488739205099736137540533671033134957506622495836359547540325263059578628448729531536803843655208602336254630878757488961270139435113320080707687754204497173345726208944288296419115192916842719412432518253294756698943806050620610923785150475241630552252765249625645858719534003150512676751980014346733334624222828944585531675953675390962479240467514922931386706466611916309889795350640844005955618375983702899247381519900069890133420822783597317950597947990656887160282865026171147842200378097567549734122954912060719659656490981601686525209995066148379392583181626035697303730900055774942151949662731743044519729178017194386676998546765739819798760208689429340121076362450131922986525699288228302026364848058127531664196619409248881387825962756146934431809925329340674426830743048199100954539062798336778868142105246788101562777009384765222945462791601787750812653760343094276006010895280488728491487675805257501027928980452525281066477028717468481227980938651336980166942221526129824251238173576496627369544131770882486102275221215414840089375498995667227713413688439795951480545428218037978374973206181435742402948570991367939284360155722931792914673761024932330048775340672422126015744465305248434217026662558344070429691900949382331306307802836043562274856636011405485469305119038
def lY_xm9_3_1_0 : List (V × ℤ) := dec7 24 60 9553088622631654087537713262461892527921134311464105923230264651126682664213533475005447497164211867106018741500327420112826570509396774498093977165406062434278017394949486290441278588177036865684795039628117990461046134643099045452646552117041543087139911285560418841179272660510849070210345604648423546456295140166769164582752770463873155044393386145676444965437046698605958184910037609299889164672601803353446092835519095387447743
def lY_xm9_3_1_1 : List (V × ℤ) := dec7 24 68 59965720542774445523593022321356926759568464940918796096131197572007055860881890094754772692303758083016033998502656548605203022879888082521455845953574902340012949375507084534782823249068859547413438001738378643163781187453813093394388825778204172212847232707925980112585824135251352181687454352326561951323867953912390854687905030560622612230108018796771712274142313178444250334509919409902924293046907575109565111789960237656036760004576630928010183703488021213212408464686858286486511809
def lY_xm9_3_1_2 : List (V × ℤ) := dec7 24 58 33939401502571613528249009959006484043378473561315323293869848644712291445673496294085144227463150953012038546786213026703242940701325959197423062659787379599176598342821952061177001208837652544128713616743037483713872547967080636648081061123748896737175347571976801653107122211935725969952440966031988663501513600825232348391259049460051273835121232246435060918119205154361221816091435429369970805057537833273459204673
def lP_xm9_4_0 : List (V × ℤ) := dec7 24 68 59965731925153742097167009550771270385219091144529740448760666647033987294045341595871449418167694161778741137937414499026466678373793801769414501072484550414127830149951088810245105985189376210823407644031214483374713847442270683722148913554492581792577899192713704233165589680586389567036746534699905122828525966716907069550640853632911061096147280479068442144546445412573032908665032257150782525416614487860581425579792536231851535398867735565343091334485230762808790376378046803828793791
def lY_xm9_4_0_0 : List (V × ℤ) := dec7 24 12 155677370995819712980917916197699126114790937426098659770231589112967503810318755177025
def lY_xm9_4_0_1 : List (V × ℤ) := dec7 24 16 12334332662482902711158674365576601427217003668197614761991901557472034649936961128282406946286813086995258633364033
def lY_xm9_4_0_2 : List (V × ℤ) := dec7 24 14 43820352369006125407131938024672322145742704981668782027055070176933676676169896446323974273110122818
def lP_xm9_4_1 : List (V × ℤ) := dec7 24 206 617458688717009306550425630168336886630878555641283113469814891171142588877405442661225588834892724013390493914899175803318056154123595868617622088937840226308678261582158699907909101470888473469656944743928007155977349073864028583903492851088980039905588907288451226477135900784713307254309108388219328050236185391020643852740006172446149851888361020778555256716723709420111335174082656810282558770224343491433823284626834541900791364198505539880186813959723671750750001360374570586550906723465427514466089430034880743216042586885401923111011454204669458674482749061059838081567575864607622898943410083464851667950182802650462090583872820429754994961621375254151111507775762960202953863036180912291578489026268456014081146937786663546566514834752049921460301378079361077042949613493339564609166946582757021605574260502842331955771735387105025956499417292637650162870715603831603142335625225578456734120284102035937397571372216342501824411465704301396326040306653638398402083113312912955871597938232947202975698172630778476131533660827574402943121895822773437400640099847509952111293662983799650579748639157403570892571241408124322556560492727297084179329491110995721364570498782944546992487634153546544581614450406163830000693437027765958239409161099928043188504447713153954429762166070250909539291240040977172045965723478523851209703436791074153470297618863638444584919717544550657583457244548657091397191663418946547346123002316818963065871496087617838178611091947828656210078080147774
def lY_xm9_4_1_0 : List (V × ℤ) := dec7 24 70 16878846589360195522366983273532335784854592070066824779563331183583346528520248516599752749853553156126841703716030270169554613194381989632202069293739857014961230072968928102380530406808069734932910355953878292988565891409627896291087071739976758505644236772985179628452239743421508535423365622130875356805719239412892495913618523942094719880334786382002708744367142123731162178310829925925383462949330772805045896441603803965543389093200484768023265612146319646953278673154109770010356946756274324758975
def lY_xm9_4_1_1 : List (V × ℤ) := dec7 24 64 756873801433652359465416807014069017859971798752834409838410546547295206905949202089814759998237163540082395942347813852475055157212617492685186873279164127337685330253256642606604249831675228422884909156387691589307703679273794968133614116301927721172026925544588403710075237122510823701028947249276300315779027766682048559318486975166850638020422895769541831114040384038234494485263897994757564413283092003836353684403516236892716300836769288410738503122411713
def lY_xm9_4_1_2 : List (V × ℤ) := dec7 24 52 1521895398581023714307414286194378389599736276126387543099427012997953611141330111698780340089127287689075170830192030884765689693747712913506022922010022468681821324024695172956705945581700466802355762662937646382622275312361359976363435887946344614916215672924888206476633745135112510252638483015228796381862548980592800172455817090440402325565349949164262269825388844671553
def lP_xm9_5_0 : List (V × ℤ) := dec7 24 82 8394245799387924439325314833727995425162437756199821182233070065458478910233099713522132656463028296477771693538196567954761704135614825166591166331304095717178900351728166259002391418833721679026038619285794753494421993888053979984567472607953057589118133515739126112096814805837731716906926460957900471172104422409523848773570242795820490389137388948834522672148547931932771747450950051554939296232789522959521697780824420332275918087251328673044603830013702962301828173818066189559689915430793730951627152925430863108061172693791839336512621718679494829393500227815449666599027680981541311
def lY_xm9_5_0_0 : List (V × ℤ) := dec7 24 16 12334032049050225616315283800154962067120670424524393412722314031356880591270567128150731816774343884937678285709889
def lY_xm9_5_0_1 : List (V × ℤ) := dec7 24 18 3471721383754896957996766851669961068406625819622414882748648234927533353925713374768862654346352330000490164114580355441235075649
def lY_xm9_5_0_2 : List (V × ℤ) := dec7 24 10 553050060155173551781983925778864730961659589943758644786303291205099842
def lP_xm9_5_1 : List (V × ℤ) := dec7 24 212 13769788887696859943151258957351880046957027976078266112331597030633498289584629632441443261964768318607752851342706744705751554052067356750311257781900959866547400654472576441494169106628890895197834963439921156710919855581253967445158166073174138558963337808903612832163211488075486461942584658598791350232425053795733104911834363414926655166170124748887097358239218264096056463039245253087416123718879724986758971892561002385382491897623317582566641912003722260628414522483889030564856732343945299181408794427029336602615326878273895451850706254827090302331692164546978787616255586157613948391263181253668648992394532825722332982064272435989740490023567223218259614008138610711179611135907429200865928614463774658292970619503050947325195247699274194011479084018297239261207705813458554197399158796184720691442039294229233905495388079865291410712660583667111745291684655978716542096535320519261088038788070686787734113342439185980865796149381401645769592473626543715118713220064864745971713428893917855592515684378923868740731625294192803140193934715485073927161171630063302364469238999699105918808008802905024727392693610943122124593999167019626686949540009178044492669586231020155030758904591328454500077354957846029128576294109626166593321440943668573980766496875217102823775789278351190560970886648407265003009732322127096519043433484292103442887428109052346789220320518196300129956421358787659933518897811640381879335557611886630164271312211638501621977933868008783582050411604544594062468929534718498975754494449425333592382
def lY_xm9_5_1_0 : List (V × ℤ) := dec7 24 56 120576930193741223614265755684697291961486366274577752123194071606020165863297803410140599146087770709729394466267394935653992608092707890069068559383678746903071517827466952664568496652263102739960728121500807353124282320647530890135864027479681875213725400755299976456940346953343952099979069684607992357783017128446467871000301968949173437743179260375168131819859169711917564738347489648763106803835327
def lY_xm9_5_1_1 : List (V × ℤ) := dec7 24 62 2688955907479070928422319777745276133842266825811984211605969173843161026503698004183514882726733127427244319715901934994648182603516475736828353370442422109761751708939881661024198155342010722816049835677084807297545620081351469519230964171728015806473908016351107271560474507457096316379079143715864191078192900865655289040199302515458291906173738829270817475546095539314960852170438860932802527069613001623681350962418516343872895245068255879361
def lY_xm9_5_1_2 : List (V × ℤ) := dec7 24 58 33939401502571613528249009959006484043378473561352299696945827212137532442998281202524382384590186714349383778747269618179403181556871426129457701544670330880255894348193110676171948851951887089472831730660176381198062307766499669740738118225050800747474084891537896627811858963174309774979964821860035984071512488829449996002290060639804628136629456906019129120792469913651814816569201763068960068940435461616077627969
def lP_xm9_6_0 : List (V × ℤ) := dec7 24 80 29822351874699124747271081168264556371960472902282915664940499430322863288020476463116973552478799724052059984370984159629644332310262471684665529783037508986559335015124771815285922660775963948165230598804279336443666663390764215309886340690176414295467805418510403604782085774945357714224521420105753664373314788704483681766266481961350348448433259907923249189503838855934339691255388592762002086734766025801874296576596353814228561531028656744458100338285171227551976698786357500266017839155919423404305040979886086897337874451948374599021229920218149744417237767924107698623
def lY_xm9_6_0_0 : List (V × ℤ) := dec7 24 12 155677370995819712980917916197699126114790937426098659770231589112967503810318755177025
def lY_xm9_6_0_1 : List (V × ℤ) := dec7 24 16 12334332662482902711158674365576601427217003668197614761991901557472034649936961128282406946286813086995258633364033
def lY_xm9_6_0_2 : List (V × ℤ) := dec7 24 14 43820352369006125407131938024672322145742704981668782027055070176933676676169896446323974273110122818
def lP_xm9_6_1 : List (V × ℤ) := dec7 24 204 2193653929499139488791661385989815210816113320082660868130428224173807155059298575356854131837195729640906767092920388005207082589315434163181306294605897718008441263579981957138841610726559847815603840065140714654406049441006365234950991960998419478995692597014058614362622186740454480595738016438906188534865237379529719084358993396340595183815366044044101182531959145698769712981493251534942634930227259925142294409926355892431984711263372889892728696026579818290974682879538116046468889529896636325044723030884054252336289727990608257231137697792507636066124787652053465886065375077843624910159165791967480738640913291656452626774917525602854932393127776073985309536494153826829303484547974934762314164163348804379970943214561221974067644767431730543892455320380234696446930415172599747385075017995234216338722598872051930113557432623275140391481205598509862569369762426262064750729932157853152993444309223484477050783000079371558014954163563853687176774783648242094068779560137409059402384993387278610769255716299653927862742000852166443377497589005496619707138628078913564012975562879610794423788511831926798238248093571520853509482411653737677521260190051564552186542308253164177503229125315439282110050316159479870053292598948044962200879858886186097304011426994473638840270384403193670711559596318356905688079435724834842376950017739345138381755278961264459816166102883927103987826978660650959024366860483297651379024076005873430155232253352325607143875825506427198
def lY_xm9_6_1_0 : List (V × ℤ) := dec7 24 50 5406856547639517877606821530027684734806406761639041634795321647655690788842448600257001096591074058355963371771883584050158805854259871718810975931811339167845592372103633724586263010184090374107902254033409340629035945659605476969544874391184199836661511092159854556487169632450171061822856201186935824137583026451067047366309296312074456041259570162889122239
def lY_xm9_6_1_1 : List (V × ℤ) := dec7 24 60 9553090434192309489071418858491128865190471322719589194626512003492141738916025432301335127541672734976260151024617914148560635489988260369179124554065212882937437177061651024100391883279919340970398063627673971142737106393680953000914525040921265454151669325705404358253336337554866317978850083191624185553273199872428960108138156529902081443786581465725244277968895197888543058747383778904909583562017174041202907538599714967511233
def lY_xm9_6_1_2 : List (V × ℤ) := dec7 24 52 1521895398581023714307414286194378389599736276126387530350456950152648485814143476104157823550225567700019089899205295483008696777523599604844537180041999656750620561381321316208392177261323658739890726446560074574175019110179101804264847824842511611423446611325123280106014275142648376659815532018057328807381092079600362567356507948129184127912465615443357704178066175025729
def lP_xm9_7_0 : List (V × ℤ) := dec7 24 78 105950277439245343015525268868744590989054447413463601229884066107400019932648695365781995944967863445951238704860457304974927068406369582310265950003994875872407405107883514899879270259764505406934432818321988630802075825188240825955162229765711586687071724880552023460183487764283022645827176972622749263651896836356168509835168693583379833638522446910476395853911544944709045703145776715957122617818618721811125243659247268466874732929560258700235946737930447402530849841610471132744281711643724880409867633524476748241474913295351906674932740384909886808383935
def lY_xm9_7_0_0 : List (V × ℤ) := dec7 24 16 12334032049050225616315283800154962067120670424524393412722314031356880591270567128150731816774343884937678285709889
def lY_xm9_7_0_1 : List (V × ℤ) := dec7 24 18 3471721383754896957996766851669961068406625819622414882748648234927533353925713374768862654346352330000490164114580355441235075649
def lY_xm9_7_0_2 : List (V × ℤ) := dec7 24 10 553050060155173551781983925778864730961659589943758644786303291205099842
def lP_xm9_7_1 : List (V × ℤ) := dec7 24 216 1090955071781557987601666762519915441303673517497485284502550910589087013650575862226838865001965969703305326768299861627860554328132395915606550976435375774390395889778637963071971092657290073437265102582231069083625439934683867821276201480944102838260307937368961146853550907287768339218719696517631166742968628389353888093834745086902720591374249882954142000689360081380071639158087482365553952295485314667712638104241857876296158073972375872705041983852120760891977786321634840012147075181440822222970357434861262460925030784091784115134316880216577480228004308209499836146645904912378577604067871785630081993913803366683454172421225536454065917153167589542520917987989822311134023753607700878384179399009660561467614569919005500284514237852683837440723228693240080426452545255616049076685749424213654877448029180913322479995238987003149201309233191052029408315178013138568306630275575870582355139610575940096997792190420331600445449367041593817321858507548152766629745186384726754345652800478912174774567434620631926431884728113165892082538976129099904541048767310567046535193761115083173768028944704288968684616592708866049039502983860039467114071288913299019249821161134536545667855049766524390898906118800790786149863445859234399854312438994027096046109803831954289360963994131247621018008953392170623608424426650900866420644860052704697771984444301980619204923412472152474330257465428202684771518886895225668042394829653500993037597714845302133872537957718032858658602918379511601143593687030137121808065708784102531178383558885338727955799788351365438
def lY_xm9_7_1_0 : List (V × ℤ) := dec7 24 56 120576930216092087822208158969682490720842618661172964677950516512418676268686280388566454306004242008337254224613404223559949497429806520235653713433126898103806409526421548464051106880572909976225783771009582557604526885689685441330497166252880115869553559368886931021407945790569318853936989877766833486843311529872961969903156166186429441861767623045385448930069798970322019740920906990427877338505663
def lY_xm9_7_1_1 : List (V × ℤ) := dec7 24 62 2688955907479070928422319777745276133842266825811984211605969173843161026503698004183514882726733119597186400635037740882727141198568002676866302465883759350396100506995879968971832113212386697375708276176206627161418605816993217598074744605525557980513884043516684136612064113191130668792353290359325908090357005684186489371083115023120369891778256923132341105908585831999500148504780413267392740849775867857160418641783018622885734074571650228417
def lY_xm9_7_1_2 : List (V × ℤ) := dec7 24 52 1521895398581023714307414286194378389599736276336963608905470838114240573634381917845542426871343963141840063708980732002952687982471507385016294744594200717409482108676043825714031378672585774673748070515196621001989377738562461533905530376238070962059373836317284736699544777058901380096550381686198654700679464474522781270681954907962509888136768694120544124640370692710977
def lP_xm9_8_0 : List (V × ℤ) := dec7 24 84 2362770140886237989058731279369202441303509280389501705827776960496946237080501126263281561725174536031849844597140414758056569463802901854709744304897509261046399216105170066956330402391814602682127299524206558252596193698308621665800198034155444747521507694874768861123477609381269961329168111866177844149443277633092279901844736487465388458668045535496356859825868976095416087969891596495246771777953518826630797381931779189205060264930728814123924117700566830768397491102611174839660553902192282196254162629851210685125497026764741609569892666988716304287850437291186559887749103396286664638217849921983
def lY_xm9_8_0_0 : List (V × ℤ) := dec7 24 12 155677370995819712980917916197699126114790937426098659770231589112967503810318755177025
def lY_xm9_8_0_1 : List (V × ℤ) := dec7 24 16 12334332662482902711158674365576601427217003668197614761991901557472034649936961128282406946286813086995258633364033
def lY_xm9_8_0_2 : List (V × ℤ) := dec7 24 14 43820352369006125407131938024672322145742704981668782027055070176933676676169896446323974273110122818
def lP_xm9_8_1 : List (V × ℤ) := dec7 24 214 3875851006475123439548961679150506545367965989248252201458025860564358615258754036243398643611672046181359710997063502236564697002087380462461563079356591666103635507460625848809691430028348209491734344315710928103082403949249334210468763891349114628288400991330402534085160860830242070523679954534465937816715825163973631461951983642687410907906208781582539752742834521857789373648015969260336221136706181737477335994830263623825931508755386118486455085368418099944867591738421254610955739763213479520825900784562933487521597508745592511477145462532230426832268464578551050156507875136731360684057937005689852202477647531915375949545864721503903634526010247292089452280766501922203337629571791822644648976681423545474706950031711122944505118617449118457418670600654441478735006338184565826481585303036031868559511819711699458276515458443266360869950833836757053282695678904460938156738713806773907409782533564869876836581111470151314795499583070867398928746189370633193464315384534127668069320065419739615908847830108375660459415884841546711970267100087922850588293895762602260424518528304727281367581801710223831203600049987817609318986119328227237622538481961782252009003932891205722330769739867470670212565663324537077909412196301756107019353719166210985103909932498063106099339325764889202544895209507948723023795101946213633827303736618419245662060224201502936566584306487512323907415158532317625989170229198686945757254647574061288449425990738621677396423446172598925975419428221972773117994334690908257280408212256993732514031044479918398
def lY_xm9_8_1_0 : List (V × ℤ) := dec7 24 56 120576930193915841083432169301818402987529923609446005404883091206138814727596456024116376612044798607052431455355097137373672322540403286036588513100982398713632094782929202582623468424857345778871701066738228363700682335282851207473130219962679966648142934867435405565561927337843052114223552203073213824419912791397747618662173420499947069973116700050836689112590454962215172770582757547669704296882623
def lY_xm9_8_1_1 : List (V × ℤ) := dec7 24 66 213041035631442971704505219752536954869869365370927014055735062825672286595881708474403996917912217463128616983282192949552824900203298746478199886473997277581609106980068540258916160488976294354244949700269923890828375919587687437056411838857323341334054762041264991991076891117380333162395717627779191581865546802850967607374451347028554913988895973950401056616686336085939992698444768575238441641592884974794947817258730031373054021137771645236640682158203647716131079184577
def lY_xm9_8_1_2 : List (V × ℤ) := dec7 24 54 428375471871648180414106281543469595517256586768394486118968410636129526044423025709349320401188495889637318277216185349340133173414906954873744628885564152642427553419450560937259016804674846796118719485582888392970612467391036360076314031188544365537907706344352489358882272542291867303777363917046128480094213118806612116000626708795359923033524225219407079768360721398354205789075268161
def lP_xm9_9_0 : List (V × ℤ) := dec7 24 80 29822351874699124747271081168264556371960472902315406614117576985987324916561871610055948204169492559608110985601470971171723097576610668448516670832419270769726132247580853826227406442995194046854774506873620972596276958560734586097391566094677565703752363402374937008372100002193089803364418994027208027614170577324120023309882393541968066850195517194020121065992858900561326087466449284952706330054246057425719783434176269189215724108990289089792656447782790843031435080100321083235661174223333238621424412137249565608927182953362700875335325680245231520580685597297169392063
def lY_xm9_9_0_0 : List (V × ℤ) := dec7 24 16 12334032049050225616315283800154962067120670424524393412722314031356880591270567128150731816774343884937678285709889
def lY_xm9_9_0_1 : List (V × ℤ) := dec7 24 18 3471721383754896957996766851669961068406625819622414882748648234927533353925713374768862654346352330000490164114580355441235075649
def lY_xm9_9_0_2 : List (V × ℤ) := dec7 24 10 553050060155173551781983925778864730961659589943758644786303291205099842
def lP_xm9_9_1 : List (V × ℤ) := dec7 24 200 27687805193061132628105038510235668707831607945004519043011417785444532135390478963152505452798777884743218161755143332980031168115761060773920728777086224497383633773343011899457336391151848795741105796371406751170344870875577137603137588658005227160720918686467908839917348891467385552312356650222591778878789462837225025360953369936659068499403603236752049569772884284894019060923930703731045786641448924724791465311340925519641252810613740370637591606321873297630278472525594922283925296801548816645061487412666223647965524083467879946506918596909268406243575299096870132110737231210910706715210309331661350089574495265296007092425789192401028014760052441613278030500274820591180765928702663406271179366677767825892390109873372981634733490893262356668954458012258947693895655669260360705656116036709166978529558045002936791311930568473954640435205267663576088029273494471504173340179387868549274991004914744918281429204066224938140566774767511270749477995090888970336825336340329255311609295210151059933320850222305403856950327061298697903909148678612414863065631511599430118969736316563772236831492603275913396224588809149459658440484293119147158674957623974122840745134938196970689959285409927931449128355355697446767293298640849967099987215054664994457693496397816636965676540704467822974483416814512470736566793048708964245257149360094660815102568373669276141127604258738282615158467931597789859109292038242307072681419196116784020169022
def lY_xm9_9_1_0 : List (V × ℤ) := dec7 24 60 9553088622631654087537713262461892527921134311464105923230264651126964771781209633299653245469092310096486077241866747155577199638239613070687034101617613232547505355104789078759825875958742196307852547501530018640410619596470891818586578008902596286474420486150354629854107410069947441864890562911818700565475952476745908278405358482164343976019608282216904461979780362000797012037660387206186927927157038986637955040049150802518463
def lY_xm9_9_1_1 : List (V × ℤ) := dec7 24 60 9553090434192309489071418858491128865190471322719589194626512003492141738916025432301335068269783077096605191218959115769275059452266674890741193332080685573434980495340720740315442047014805624566143810444106029038013798825129943645940317219776474968893912017271418716437380178875869723962263682556921327661662594140026515525118031187681568131696725036044808541689421722037385925119018281004638874080500483228437619753933078214467777
def lY_xm9_9_1_2 : List (V × ℤ) := dec7 24 52 1521895398581023714307414286194378389599736276335305516996237265938253052961370716152041413738668884811522698592038544644052976999175402616150169713386522414469738816399952477877281651654676133129963953089437147276312809435910054193011522335325664940033618972766207565442243518000339426136265522956669365258855809559557075551515972684348281087564879619874037231046842783883841
def lQ_hh_xm9 : List (V × ℤ) := dec7 31 32 347604397215553902946506810090421678384385365070103503066682853763638883338144464335906257922872887030009673082169495888584197260686620831704545363765597166776982086289712069532320313418148190183732788545937661654428764255050524059449939635681460754125922262035713761394416839893431082154833486400

set_option maxRecDepth 100000 in
theorem hh_xm9 : (toL (lh_xm9) : L F2) = toL (List.flatten [lhc_xm9_0, lhc_xm9_1, lhc_xm9_2]) :=
  mod2_of_kron _ _ lQ_hh_xm9 (0,0,0) (6,6,0) 7 7 (2 ^ 15) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_0_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_0_0 : (toL (lmul (lGr (-9) 0) lB_xm9_0) : L F2) = toL (lP_xm9_0_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_0_0 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 10) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_0_0_0 : List (V × ℤ) := dec7 26 74 118918375866579242187225140590272364933749726064983419247945255104313487945552761179966493379777712115388522754528689372779913391491248875508034260192621228759352917020146466130517838799368383041124745200684270871328580751624684184739672234700120003390162911612171439379158121949460724377382597228362201318375910207438097319169019635234016030387962155475158059009183238572878260711674324071338641627314655971873012173142095758405133163702180003970188120499721875159553191042136566519248939991625645834685014339891641778281344134542937061795702609699841660971748018504336153764287

set_option maxRecDepth 100000 in
theorem sb_xm9_0_0_0 : (toL (strideL (lmul lP_xm9_0_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_0_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_0_0_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_0_0_1 : List (V × ℤ) := dec7 25 77 477145932089743911179999728809682965956672561668065479631582090878880196806333063361551199952868772599914606113500440213887314227041870340621015778877009301485914318589746151271917050832042358572835984801851795339861991850799384595696421819694702598501769024462607865725106246414859864326643133321437616530935248451201446698721678138048752177732798645517764888599242236995891361840450258388800156017345340185356376575525225123511763750886194088719626837892078361459309787848448783480395256956555567445888152676229935621890200645827620912360990487903917031557107760570701112664129

set_option maxRecDepth 100000 in
theorem sb_xm9_0_0_1 : (toL (strideL (lmul lP_xm9_0_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_0_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_0_0_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_0_0_2 : List (V × ℤ) := dec7 25 71 334311994406978782360487108310314329079183007148366726917644254911741903368727513004931879734280973932960650594230710277548108776912862770828978210112274119966675009162593120155464087650029625839808703060441963181226585433678633383030039461907010626106728197482360520721381677286782426037096319072445077669581481259813746687351478248543796432896988510558770414853504384218260190729102071467989505447723612010210557312966573098836360088251906085027720079243791385784046284240691959456118408031287666397119002905279005869489452596846786

set_option maxRecDepth 100000 in
theorem sb_xm9_0_0_2 : (toL (strideL (lmul lP_xm9_0_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_0_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_0_0_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 62 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_0_0 : List (V × ℤ) := dec7 24 45 4067568712444549728742745325191939794408685898101881383344748498853571190454791310176860168096928987866250928602869887547071774844306931773667328551797992208786219393026023544372116813193578674044915472984691509332475267392600926521413700391726313941599085182573121772805029311726570015205602950225665742477044009821065437377

set_option maxRecDepth 100000 in
theorem sc_xm9_0_0 : (toL (List.flatten [lY_xm9_0_0_0, lY_xm9_0_0_1, lY_xm9_0_0_2]) : L F2) = toL (List.flatten [lB_xm9_1]) :=
  mod2_of_kron _ _ lQ_sc_xm9_0_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_0_1 : List (V × ℤ) := dec7 29 708 55255398483184077479224376298125094996439051379465412445895060478666285388736819321399662103619500653387011631441936019973421137702542869611488266034267825533961224585881619851516259315385241950590548592825798617806366599674113612750509980503549447479499978463047582648213443042132087332390382400347347173297657349988994512135106036339065413123857054891721477816895324101927605080586557398856479625487915883821355979177583608821616957135451064997624819149992316802843095568048858797669287997416814166477583284666075675032745262749618018414263659999928430195272528638344779608141322687984214858270510568179324607916082641169142670021152839098009115983744306949952796321025276258653431647805786406694289868156773110788324691082938609600698363304619463788270714744910992705515001226267518375882163661612855878714037123251899201719496742914397801175907762952424990221080362524049801611369685455696586577019318836467678574381263153155526040599522266239383876374913394566331159841957663923707605499765798908751974529776617081985924984538414305528821775637727967648197707847184994311720179243278618664041434868584884424397608256907060950734034458228536147897256120409133199830351145613030373247611475432066663695463849747973308143600722831877372668601742668130714547142648043732386234601892602768443879370652407161847982256721677387122546939854599907422758713873583751711749118999843542572537671543002495178897880967525681984980180651083618582824720192163254491930448431823344977864342741423674099788145342655859002326056560079293353371879766526617197645886538742470675786155687907007205016372546391250898247578789970454312092032022376096234363565499534631975142683362936220631999013025183926833519372604843365849718315367261332995482182658859613746722196860353250792130545491568864123934579053363252415372397464246673273660685566997126172665773627287620419109732309868657089436705854946041456305446916920947575275929594500294407347002230410623763637084201739553459013208401398934125144746616273256576713339919805224587224998376915745279491824416902656589650249379944371529949927790216257608833681746742328306950615120017221357685220743209351703159374443861505506090078496428793979554655865003852075710825103053536774947398600368839928802729282306442194843882105451644526684057440045156798439525935345407108949186224507107335231100445489586942220573720679944907093356629840384136479009294784336479210452658993485803640706484748089164983919059022475587153015582171705420700706332002647382634260349470950470114220299693197863241419525946591321730764631927675302751875175072253950767652001860357500200622763627044869730413018532384380753741156252141916166213078531966388880145088433865795583933809933124142065250236710184473794182140361173911789700146329835637724673582794865615164642348816145729655373151510694269805249770494318704988098368548117558691072614039446033750565357194565385796937159693004300010167486224323656550254419456417473332524977479792828296317674845680922377054799799024813879199568633620469495516232834647653965293075912715191470405242678779970917506182464999498780820131557702864931286314036606245264237551747964838720192201296336146299321847072024578238802480897503744710688206988838888869674569866884520510381183784276425961705259539867620583774345379917314154419896085798779327849872760696904972933539961853926826894537175730479426457131976823872642821375164326427042661590487538748410601671945787144239669571947459591402597148964993755807264845159839386643292434955535931118032045111072124251751393669746833178586916708325117596583660618884099448545409817067136717849210951440626447625250649314821800770211752528592616885617694449654294360396799970965410582520538974875692239404657347550632431573690614934557739988192382763459966973839707871131994216041847848303786485619931989337480363095654568408774493946417571209219499612919250510290798994292298371042116511515538160205060515562214827615121629366753513503770910486607670225812290019411472679773700828795850123032983820901419603859115523919365777293998437767596170364256260958759598189710805980841735952136236534314528672597106584312106246897856248817853134783915070580576558513773877266489403646636773287014893700560762393182166919919156023733492039885365425568767714120862278756040582010146000016261148767976501437643691621572319683070275557598924422795752701018089865025597848548701370223711633412430354373929459138584416260743306688262306093097526051628454021162393691186002090545690639218329944562888268033646470552252669374813380057899711179981191635387001123257118962425671521672583102048042914784401308552807936576912856501656158637655813962159610022185391850460068912411485807795156816667825958764880138764579733958814352721470581917760930152437582898228013201392092765949046192788213462589260245283698987771050206538012072124642495226329402308509506189206225329319959550599691233174177207838233832160832959825147221653427105107989180573106701089936166452495476602700941345005030333187073171473865720935085417302845856422267682415108359454169653393647371236604854711929193688581041484231170736661883792036776249345028896356610514735562491430079971866484861004186748221188437927523578129180194958258017263244800826835744574709872257212928367452932481236683081033761035274207241295640553676806526565311859283711854839302178046047491637617134218443877003481410936743431073904636857827066595920898581629117664078310633358359402797670909214353035098210217474161156008683096672888477450634299370386102513478492475902794831280462408584325440285708961684606536979707335686717806482639932142962641350629616992008123190152833966759440960057127597763591601942979866940158180740266386414264396649795706415172905050967447271542362739684531174292792313884559750473899627348782136280850029944158786147431492514989395789904028041190680864905637100946441455110367090147256850475730072605995399457395548908314817683361420154721845293435777803919175052286759166240880805355181291972790604156502928902350580045928568891588771021680230133338280689058423059077501005454980428972088544153350476358520754677102648676997530420058617734676344333896935875700465177306797984439000790840486173671756818896180854689186373241364285

set_option maxRecDepth 100000 in
theorem sa_xm9_0_1 : (toL (lmul (lGr (-9) 1) lB_xm9_0) : L F2) = toL (lP_xm9_0_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_0_1 (-3,-3,-3) (9,9,3) 13 13 (2 ^ 17) (by norm_num) 544 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_0_1_0 : List (V × ℤ) := dec7 26 84 221004221741991784376787997931044147949608840053818379304544655408411956647966066154524364353475330119881583291746308082639487716480544016992995431763453541819061239956561716940234836489533445210379837077641130995579701325324155298608470276068109902763956122288861889615565580222135748055126732489708736836928816127835104801845587635581506664253627187046029143943299853552920399778197556013711138161979875025663149358663833155450730824413193157540381985409273542373117688811300501765556368070444834246579403953913026742774647570984278242126933956856321565656452503192456048302703940141374083282521775432793539835233860010461737645118117680383342420975149759

set_option maxRecDepth 100000 in
theorem sb_xm9_0_1_0 : (toL (strideL (lmul lP_xm9_0_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_0_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_0_1_0 (-1,0,-1) (6,7,1) 8 8 (2 ^ 11) (by norm_num) 55 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_0_1_1 : List (V × ℤ) := dec7 25 85 766781209910800055730476686743701497679789998622673727783734864099850753742063174155341217771516377155657061279763379421379413765801383184040060084835088988419410834073397349982710833617237238596625082449142269237586871879695628771296718403742668675440707231492792134099519124162918042207135365566799100359263257826675760665303853599468588079096760283693271011455923769773740809444161569706125889154629056628454804059923667035233960162636032398771612739539220814681253630282335121731417750708969655358670227697754693417926383053137917457526171536956284731898751839113104251798498391925186472397435594353743088130166794630369841420031746369

set_option maxRecDepth 100000 in
theorem sb_xm9_0_1_1 : (toL (strideL (lmul lP_xm9_0_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_0_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_0_1_1 (0,0,-1) (6,7,1) 7 8 (2 ^ 11) (by norm_num) 54 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_0_1_2 : List (V × ℤ) := dec7 25 72 11217649083113349878157764162675077053713068828939828720655674789294427693603950057823960581126133070849949834486144878019474950893544797875661722572150449768065107862829711138901804448806670130967734101175646499321903022168997287796178385312597504834183611623323677186187355876389628057429309957877808007214671847203105776485402121224060660164854953069796425141888147458615434931048801055839897653128190426383685712620892703986758037726321859909607233091300739762568066694380873246818306283347687701213839451467739128086522148249293556801730

set_option maxRecDepth 100000 in
theorem sb_xm9_0_1_2 : (toL (strideL (lmul lP_xm9_0_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_0_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_0_1_2 (0,-1,-1) (7,7,1) 8 9 (2 ^ 11) (by norm_num) 77 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_0_1 : List (V × ℤ) := dec7 24 67 3574235472309780656129634519729386842788294075582250416818577665313371699565786243620186545787958871555076457979251299400778649063200832915209319228354496844767123179111567446761411995406099357835928236650617960578483578581003513583459658955699396550072342441810019582523274210978417848297673308010309894847074499102618479376547166942236366898681852901567300580120617585045436011511649340401448036789610126890635227552981394882746798578885439531253834177202774376141901527179563360704

set_option maxRecDepth 100000 in
theorem sc_xm9_0_1 : (toL (List.flatten [lY_xm9_0_1_0, lY_xm9_0_1_1, lY_xm9_0_1_2]) : L F2) = toL (List.flatten [lB_xm9_2]) :=
  mod2_of_kron _ _ lQ_sc_xm9_0_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 87 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_1_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_1_0 : (toL (lmul (lGr (-9) 0) lB_xm9_1) : L F2) = toL (lP_xm9_1_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_1_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_1_0_0 : List (V × ℤ) := dec7 25 17 13561408991672122233576253633071879915447721619615441753478762483959885123198160534538683524997048824853879690909867530303578688

set_option maxRecDepth 100000 in
theorem sb_xm9_1_0_0 : (toL (strideL (lmul lP_xm9_1_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_1_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_1_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_1_0_1 : List (V × ℤ) := dec7 25 15 12044953100629098654588568249681430896398196163217756771462217019217284285502153216750008560680020314418670739778

set_option maxRecDepth 100000 in
theorem sb_xm9_1_0_1 : (toL (strideL (lmul lP_xm9_1_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_1_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_1_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_1_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293275348591890276062574837128978985119458782880340825906771738456906695505018776256154131475046109028802

set_option maxRecDepth 100000 in
theorem sb_xm9_1_0_2 : (toL (strideL (lmul lP_xm9_1_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_1_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_1_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_1_0 : List (V × ℤ) := dec7 24 21 16395140284344208082219135753858803449748615348472294629681896265954669478205471825987615406282986501754150009454696254628427542367316376140673616716353

set_option maxRecDepth 100000 in
theorem sc_xm9_1_0 : (toL (List.flatten [lY_xm9_1_0_0, lY_xm9_1_0_1, lY_xm9_1_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_1_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_1_1 : List (V × ℤ) := dec7 28 321 8921581976469323755702618684352131283073616157758194471899930789362223048450014481336972239036680689025103504082510825233257494581954117504497497911972649190600995871650333188122020566493178467131276629575753053627974288173398608378811676855732443345696617837535877374293817145080726677460668887087011200181356120113599192199755945238524142224243814565470750956429224665753835972785250274223431581135213920447138177443945504095327008885957478652797691936992168198541331166076129990246277141176138938101924616960882542458285015078739825624908120477899243257282798909478886348338970650588277331554943049686124291999629668436146980051794500798145331061123248186996912153189672131344511601626681584705934166361917064397647870731583334314524755248639136889485751444323812685688352211937531528083465559009604601651481107660904685016778601033067872240362743850025115309037811031653757789896333915227928204787598853488374880895948854689595400362431634860003999477730882312094625644544215863573717606695186358267565985189101430851090092002335014581723852277454610731423365046085442113638182943586638412789744708918466398682866764513187778026870709421573687303917409641291925182014558505274765829990066385472186905079780976710730957883034138709984261688254524150292411497019453593581789423201431566494994539772516647584846798499291953450744222414857419958359989659417266336861113700698344230293841243859729533175376198988638473223974235136611372472751576156268461890933227760533049761676672218996628880729442526582739023342658759857213281677236549062560220404567398680991304278888862331857935759235278387806460156047609992402178975400361547053552345501024606165767765008626481523754455428920193915894065669216883130796432686322131535246405818697640795289986394973361388405120402848449373058410965938902183030675717943347199513792715302001383810449268162216815216010164951679716289450726241839519905047351761225291453188870155228719439984520421928681099336738835766160482728048647036990534952603992333097068546733924293666618827769812652484322656592531588659417917352817422866590271743266086867185206117156880827212080550779316028853335852004657307957705473968552569460414340609041267329002281809390546495829688280049576112904306210175284449734866269951988054478634428339224231762112826244967572736030014761580830291140026535625996836317732949250822251399292527996382972831071438692893540114257300957267462412813329912237213671620887433917801072956662970258427388515571250240916789544763287737172600889076684036246049387821600914623984604979868106841220186706935362880340790245166165910548668933142073056748124599757456541586790029245113094406754632809872384495188445758239391914188336962703483162840800046403788990

set_option maxRecDepth 100000 in
theorem sa_xm9_1_1 : (toL (lmul (lGr (-9) 1) lB_xm9_1) : L F2) = toL (lP_xm9_1_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_1_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_1_1_0 : List (V × ℤ) := dec7 25 68 8849161450671145057215904094734790111402049181998169886725692783447885308199232506230201567191918936785547045599055030790092099040146072656380215041823720932896435584310597657926536804650797330077230118467451965772966843559089477940346515793538867452196243531272911442133973697886145986012354345281082391263104917552980085710887177756815467311048551812824236452930985457932962066402720692776934351576755100203814522831121900370090765136658688294877395645981410276682865682000405521974644914581305350325426725439

set_option maxRecDepth 100000 in
theorem sb_xm9_1_1_0 : (toL (strideL (lmul lP_xm9_1_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_1_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_1_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_1_1_1 : List (V × ℤ) := dec7 25 66 7859635724839545579044845872082987790286281677251549827442979372530227150018072524683778186175385055444936487088684119517680755859831019651864347563489113890567630529996701862009403516175114601447776363764769300111697418010704307637222819795808554301334740906410633712104989311664123775239773155969820525741787067667739997139848151860659538930092636215723354052183803480485586399356277831292776675415203352902824160738478767568060113201107004354134187019979245678696753884858468481211468725870785

set_option maxRecDepth 100000 in
theorem sb_xm9_1_1_1 : (toL (strideL (lmul lP_xm9_1_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_1_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_1_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_1_1_2 : List (V × ℤ) := dec7 25 68 8849164810156450278799276609148628005581503918335038537669275407230586736019435817840976435459576631064170150436338193523279136872088710402539995108282510362791306157380775692038111746599841365794934588016862537152912736770724212844795106197999377521695897893294655252722148246318790211770640561635289909380445316759399960424199333613700093077259533786959108971678745038663312972384472726294896951683181151373048909805636360883584124928838648054200075606307872210543482710176687724400562267496064758104108032322

set_option maxRecDepth 100000 in
theorem sb_xm9_1_1_2 : (toL (strideL (lmul lP_xm9_1_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_1_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_1_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 59 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_1_1 : List (V × ℤ) := dec7 24 50 5389911286008142863632100741261241481986744838962314162896382319840786575559988479594864582501868292424065772085690290129389660863427628150133302033155254042473553669387853712236518366808838887500003560695091873211568586861098931896838380970692100101491143091261394518134027684253168812710466547119146481225360210501552894602200144614620093271376634443153285441

set_option maxRecDepth 100000 in
theorem sc_xm9_1_1 : (toL (List.flatten [lY_xm9_1_1_0, lY_xm9_1_1_1, lY_xm9_1_1_2]) : L F2) = toL (List.flatten [lB_xm9_3]) :=
  mod2_of_kron _ _ lQ_sc_xm9_1_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_2_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_2_0 : (toL (lmul (lGr (-9) 0) lB_xm9_2) : L F2) = toL (lP_xm9_2_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_2_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 87 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_2_0_0 : List (V × ℤ) := dec7 25 14 645654825552842520477595514338858859169082644171181755661973726533264279132939784559825759330885876851264

set_option maxRecDepth 100000 in
theorem sb_xm9_2_0_0 : (toL (strideL (lmul lP_xm9_2_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_2_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_2_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_2_0_1 : List (V × ℤ) := dec7 25 19 15269163805751917606192357250454007627931329696444714439300602337786778912242783591704750671068430575553535085993913142608297714306501980463809

set_option maxRecDepth 100000 in
theorem sb_xm9_2_0_1 : (toL (strideL (lmul lP_xm9_2_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_2_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_2_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_2_0_2 : List (V × ℤ) := dec7 25 15 12045248675272060273749829966714619933507951512004634379107552578445743223332938893898408183111752457968579256770

set_option maxRecDepth 100000 in
theorem sb_xm9_2_0_2 : (toL (strideL (lmul lP_xm9_2_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_2_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_2_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_2_0 : List (V × ℤ) := dec7 24 19 58245819547074797322054684772106879638289731790966990636854574990510052140285403567391234788911311818766616204219830942382534946924274241

set_option maxRecDepth 100000 in
theorem sc_xm9_2_0 : (toL (List.flatten [lY_xm9_2_0_0, lY_xm9_2_0_1, lY_xm9_2_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_2_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_2_1 : List (V × ℤ) := dec7 28 333 1248909487627496654116800580059654241832768868483766924315744212506247397722837036283429373894058241202059189629026184889593280107519073244235030072792608361556090110839828238027569023382873277300607404123497887857832239299522671020659271636448888480395945465075591001465559323248887459818210683271282920056095339077974534883197611366750323489459854203985494571743565179740937574161921283857511474015305258517570576039025047824119207602217209858137863822778295845087975973149944164603956892343854410974581583043082588442383820891667161040614627218190890562648979344120171251464023648083343571937658598601895377805621073402278454659048706869911854735880629881197188474487938547745645707791623763228118293237596978168494283041882333655528568243656881125667033513117706472650377447338617117084192232681495418535013818479315010727776763066743550895187370584620330946696724740467349489238185914624936093386392970670702842979706856186078195808680746807089483940280746678375559103556680225813346973618571893123379054375764074564060051141851940353573345808268035732382578735232767341337395977460660254871817334544545716159454960062248636530455927706139135925136740999559257954661624943242583571291174070942762553320075551166388361125871773260511475414900121275547270403112967985209551344807173843681212844420042549631712749014393753957568727487224679209309918248562114712296110027236012623173329831155238834245369026034560764830095302991181246442480595892342065943650466375062534045727686603493198347608685438273484668994728944187161219128957024089665912548666476062492882631556922487752854947410366452837507025600196900108539413825246715818891622107448878402725224508683749262040276759189642450280759183375171298099512055166682396166889258883120864482924671840574897923546481427223171633879788471522474738584024068474172462034119277010498100759462148462549471560518832996334741277338252694450792613840548943817604799959332289323723098173957949235827632450293261083265031427073636926265144673602709726623789243801747771724617242100587230451918956782855077022856902730436944581277284097703574579538693143244396052861341603844684126396360982227624459062924505147703511010876779044608945124786869348416607273044694828438423522915093932332792601443329822913452087037810031371609726595092671580678627157046262314482557286715784622937756533561434959582252252531965154964270352571993746056800537777267523930454508226132046321587609898929272647334453304966787281672586884040118709928420316536855761072084165844106597393068399353209651686347410943630886331190448555983764653451742655658389491663015507905934177185505370225685967106126393515461176146729907384456923779083833952347241192197359658345450747793240091227319844243147601665677889518798111739623134489395263573740825192547550572724491014866920986735877332753424702

set_option maxRecDepth 100000 in
theorem sa_xm9_2_1 : (toL (lmul (lGr (-9) 1) lB_xm9_2) : L F2) = toL (lP_xm9_2_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_2_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 262 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_2_1_0 : List (V × ℤ) := dec7 25 76 14220399697897298877031977022554566563972520141703830835310084556290519438106043880093042541120550090528111386837090371206324919481336887148434246712581171703743078143690529883459538094973482588859258819713526073515955989152239887520684430744037398788401626122381970022900644709687789757999506803417378098151306891547402803366718595959765789603413107697483643741604045348075599462699718572670472783737654622117871516199016078985524309520985549575192369958056679721844789273702587443350779964120652665373724056964924424006137117783008410016039618588758567226671692096987456

set_option maxRecDepth 100000 in
theorem sb_xm9_2_1_0 : (toL (strideL (lmul lP_xm9_2_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_2_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_2_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 54 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_2_1_1 : List (V × ℤ) := dec7 25 77 477145932089743911179999728809682965956672561668065479631582091802321385736851550720436562743441636605422369273195399269082067700238393208981248213551482845216057103603312152196668295719922669791467743474571421080884300100506032590405764600211069570275777989017510559612844694573961733002999325915118869548854538584702818121025596110706316073782806329265159021916542818646485743698573104868938879766366056608947042707986779024991033034303363913981477667724601399130201605717131435466979322490353977873955975824638734697782035756434883904091071628226380072569199860792597008081345

set_option maxRecDepth 100000 in
theorem sb_xm9_2_1_1 : (toL (strideL (lmul lP_xm9_2_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_2_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_2_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 67 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_2_1_2 : List (V × ℤ) := dec7 25 80 18026067078801821910463040776330717290589406314422567685514968120171329053691884717709428297126692453494646893125713572749736624834887912052470392418213261322021967340842105906750474670276050589958629613789229628163410160898122336378374913603308676961435429939227549635527553861482344366874884369563572310554344679521065227645699645613473404704089325664559182582418204424114630889990392580218184338938783705475970650942593714600398495889344070408240701022292967273278028694056005149345448293209365841558616842488441976235885616549341453881146235335684969270632438228253876734395147812470367020488057154

set_option maxRecDepth 100000 in
theorem sb_xm9_2_1_2 : (toL (strideL (lmul lP_xm9_2_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_2_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_2_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 11) (by norm_num) 60 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_2_1 : List (V × ℤ) := dec7 24 60 9553090435949292874371958095286604225264029878223406268392494189559877118516179712219660659729451462225524683391699834173835293706509717478171754185709220968931988901537350737234306117874016266084789128435608288136324548591331205234235544711355276462989746055129300222090327812993846972492479237976960186493183741892097217231254128492338423070407204599779479821871792109931143005899010944462140108628659872965947069599907007570108993

set_option maxRecDepth 100000 in
theorem sc_xm9_2_1 : (toL (List.flatten [lY_xm9_2_1_0, lY_xm9_2_1_1, lY_xm9_2_1_2]) : L F2) = toL (List.flatten [lB_xm9_2]) :=
  mod2_of_kron _ _ lQ_sc_xm9_2_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 87 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_3_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_3_0 : (toL (lmul (lGr (-9) 0) lB_xm9_3) : L F2) = toL (lP_xm9_3_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_3_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_3_0_0 : List (V × ℤ) := dec7 25 16 404161473181572183153419691463366835200502600790138653375484066751780009106256928156096740931742942760796253066577846848

set_option maxRecDepth 100000 in
theorem sb_xm9_3_0_0 : (toL (strideL (lmul lP_xm9_3_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_3_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_3_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_3_0_1 : List (V × ℤ) := dec7 25 15 12045246381773367388142988159330628270187482633605657505273298924063012379141772347718178049134815663152939671874

set_option maxRecDepth 100000 in
theorem sb_xm9_3_0_1 : (toL (strideL (lmul lP_xm9_3_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_3_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_3_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_3_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293301527249002777373827565227204354298600154520305237314456585534641435254906091886845090911966691598786

set_option maxRecDepth 100000 in
theorem sb_xm9_3_0_2 : (toL (strideL (lmul lP_xm9_3_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_3_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_3_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_3_0 : List (V × ℤ) := dec7 24 22 275058105996379642207528918787707556413073566226538989746219501788820906445012663922115701258174861336692753660930755767964578252273840939133319270064089735745

set_option maxRecDepth 100000 in
theorem sc_xm9_3_0 : (toL (List.flatten [lY_xm9_3_0_0, lY_xm9_3_0_1, lY_xm9_3_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_3_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_3_1 : List (V × ℤ) := dec7 29 312 5142941848312927216678875592270121892692275909689439648766009205272118121934812933628091227702646691276243770785896226682164547658164833325114623574791769790690445392650440991083373092699604536167582817989476868649842472228576638386018507948740732853285388989877428016218163723677984138473283985922231903610211432630299981908640577174197439808218923491478359952736649128021689112698744303213703166172636751085494354326886690602199583218542138453731826349129669253089028078511039541768964682882948858344653866032778101599037424119141858030604003090602803750144457775873166299865556723161393727039460243459195413977601084329086758624756984224095870734920637162764622443452594298175816551045973972845984193993592986657742657565845780115775945733896281884838760764333440884563848356680262635449761241824068405824143833114176351107312477965153028171658258521085313609299619318623490752689453288941024274076567322153919135897607996673848047465059171670582994648088622435787079423475862437197494207980577602916716298716282218919984231516966102190191309078405148724239324964433609301053926839533009492453024283457868543647976483454345219396982636865529629871559269083568738956323825842120894360357453817559771119980842057602579174992279491435843176036331367676720172904335654489260710275143658053499803188599409923798927540106458497565702980353879253575291776583833074245059716450021993036932603624760525592591123912926292743869764589908420295956113016155658421399985128219667149762995934501248956768553695740745829107890801588217299361157355154294760678170985746520799947726153372015740541870063955209903521387993060256328854560425876458183368843596476550351398991707307452188143942292660816007734063537812515761972115763222770472304601121834547806742898441483844708093548073693038136258545787856218643958264160142965986415346534029281400805905434196659992382046356787789272160501435788670269276376187559311088879448580831770485253622418476601210092544542469689957137761364539466362776419104174940310535245732021505574034275052349917454496441509767758679492082806601198475828267751248270998719102206033968181459879423443806268650867874457486739468197364479670817645759878255763466636273514333078720300504625416457309718915694582212655308544642284871924326057842245545228318265090144039703430138693704652403963799173376088039223332317021433260446694645262214383560290021500383088130604023253871448061154088339732187892443183395593413446300030781645706758960151095188448321454967936203746131340046457788086112637095703613743463517092918988062358180267437012219613779323476359437754494295200725810127704016027035762497765446235857659470182021366502441692215236707680024149289548309113265053930492582584767092303472559604112382992702

set_option maxRecDepth 100000 in
theorem sa_xm9_3_1 : (toL (lmul (lGr (-9) 1) lB_xm9_3) : L F2) = toL (lP_xm9_3_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_3_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_3_1_0 : List (V × ℤ) := dec7 25 68 8821855555744269951838517726436035875265092200389585679924539603897153437524453584915596152327398414908412101729900466255798990463220822330321557053886895403991722250149430457948161782860428421963167134593262541315219152910636866677414871387401494930932724902787045212768523188449273095552248282196024997703871744635113191471888374123478518049521740523302502325550730270111664833092744485037342079039399513100437010472112988989202023158814158993433329595538117480698356718512698810365314068446472574998101893695

set_option maxRecDepth 100000 in
theorem sb_xm9_3_1_0 : (toL (strideL (lmul lP_xm9_3_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_3_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_3_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_3_1_1 : List (V × ℤ) := dec7 25 70 9963271944168084814465782862886649480066726986719787284718653215868438768849495797459687582791256152462341523785788237619363087349628924831110974457782602395433104518650748411992057813451365994662664035801644703978280797458580078620612451313551261371994990228379738392345379063146467340305564400145165155263445149308314719744122325413373354170504255337812353381652713723988577031684062598957822054705798124056442318852137308022583442722317743650073517756954687743613443680570253812492532695432429560239852774916612388654424385

set_option maxRecDepth 100000 in
theorem sb_xm9_3_1_1 : (toL (strideL (lmul lP_xm9_3_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_3_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_3_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_3_1_2 : List (V × ℤ) := dec7 25 65 234235442183933100700142997043962746984369501202470024852755518527403206049634780555202806493523767042744028779345071473513220345024495560904145809779885222251649762513184451397273718781636399585290774701830618018852033959097313161458817947695766908028929943284631183648522479170981253360493444611630184821421227527499163208218643526252351273945323999248683042837729742782529001286741040660993702152727697384578750800876436692531629207088801215356861008627643557757391716426530271743959362

set_option maxRecDepth 100000 in
theorem sb_xm9_3_1_2 : (toL (strideL (lmul lP_xm9_3_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_3_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_3_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 61 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_3_1 : List (V × ℤ) := dec7 24 59 569394727321538816631240396745968425624696805167752123387250650196515455973885586919134314135449363995044213307399696734162715654554728989551746411323001955799181694787439371548394249556025307870930170704143465109260468599261609066423657524101982845926188828184698831127951243717393689643656014378075583551350997718504268110682476529844712998900845994415278878456427087097989460297731192649883688738379040351637084146081194177

set_option maxRecDepth 100000 in
theorem sc_xm9_3_1 : (toL (List.flatten [lY_xm9_3_1_0, lY_xm9_3_1_1, lY_xm9_3_1_2]) : L F2) = toL (List.flatten [lB_xm9_4]) :=
  mod2_of_kron _ _ lQ_sc_xm9_3_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_4_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_4_0 : (toL (lmul (lGr (-9) 0) lB_xm9_4) : L F2) = toL (lP_xm9_4_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_4_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_4_0_0 : List (V × ℤ) := dec7 25 17 13561408991672122233576253633071879915447721619615441753478762483959885123198160534538683524997048824853879690909867530303578688

set_option maxRecDepth 100000 in
theorem sb_xm9_4_0_0 : (toL (strideL (lmul lP_xm9_4_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_4_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_4_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_4_0_1 : List (V × ℤ) := dec7 25 15 12044953100629098654588568249681430896398196163217756771462217019217284285502153216750008560680020314418670739778

set_option maxRecDepth 100000 in
theorem sb_xm9_4_0_1 : (toL (strideL (lmul lP_xm9_4_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_4_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_4_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_4_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293275348591890276062574837128978985119458782880340825906771738456906695505018776256154131475046109028802

set_option maxRecDepth 100000 in
theorem sb_xm9_4_0_2 : (toL (strideL (lmul lP_xm9_4_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_4_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_4_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_4_0 : List (V × ℤ) := dec7 24 21 16395140284344208082219135753858803449748615348472294629681896265954669478205471825987615406282986501754150009454696254628427542367316376140673616716353

set_option maxRecDepth 100000 in
theorem sc_xm9_4_0 : (toL (List.flatten [lY_xm9_4_0_0, lY_xm9_4_0_1, lY_xm9_4_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_4_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_4_1 : List (V × ℤ) := dec7 28 295 6318369602217053775243323013959036011833781650941772744611275631570499368346533757465884067041237589239579233748950834354574261745242391738693945754537309223012112016302836396816757743005519975705394684658315923961994733963489862051634382759451932566175449706167896308788012324490063929582766897173835818288405718087905939839180179976555818256384623990779239640227474894975802163060820412253556717028741415195107310949972339655325517205999551896016539773952782668165023793594565941655118213951886488271983172568076257259368386839529366331598628380856373752663555571131828505835317006727010891512230806874561884737024746360856603739727308980913058978393816922156274526363833389044285156935983319484997102548694343664875077396434707135117050686533591929868009277965927023414478692982654096185845514638622587690336166660722084544635987601138030048481521845837157205939659984531153667031364645757770977588728936077442027130563546043985832053961291575930213893740611178244757943773204933926672135939837211995818807453850390420212876406226830440750895469950976973971189752644156354501893519924005932191499955810703091057066367742444122261888174549499612834198173895872302901309865239418776648135310411039401781776546180244702619924606052114757310508949903514373957265708344732375575083853492857503789191385347157904931393547067980729028934444543535902556684499903827224826041941264808373086365019821749451182166216997592561444948631081847477796600039572303640612049724594089355253891410923587741152083713876320874261545701601411666534056444293625781526570280343773111158979453877193130171973822414834424361908541608971538647257912378369312370340887975138083076877316558606690270035097239883050312022211695704413190542731824822831825610178482115106635382073406872962989960673930219669537347069966372229754770506252029851159562673938308782354982102908919050445156624313910481309061447715126818023294420968239064190667396554641189890536522212718213239242860192012189849763058361706080540141522755730065780416013633645712584140793046898953803671404705787459040344648147147331611760280876961654131448744793618128457945749776947199654135315747084723499253927292195907867630983832062119396094360585299712886165556752581777025176368543396212369170007049625851100932306534567342633454061794873336117055585361269188028451316876953033388495081064623592690109396979462454641996940010923104236724449234317198368415560305876135258517200384208558131226036381395546405029238116920395342189200252745882247486

set_option maxRecDepth 100000 in
theorem sa_xm9_4_1 : (toL (lmul (lGr (-9) 1) lB_xm9_4) : L F2) = toL (lP_xm9_4_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_4_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_4_1_0 : List (V × ℤ) := dec7 25 66 7859634232928365322493306250648350640554839314314683504920017221914899618766465160990566345923112805333504797469131271810216532540491203864343180141462445685106009535258275090287516987230788644936822163256791150423742486273034507376358907792368464139104807254225936491378053656824726698703489981117803075567248361318634117640896407014010416604201707493237218180361297717514513516938126045075282111813667495031022258983826095362934722571292871344264491473601050164160443898076638989004545966744127

set_option maxRecDepth 100000 in
theorem sb_xm9_4_1_0 : (toL (strideL (lmul lP_xm9_4_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_4_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_4_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_4_1_1 : List (V × ℤ) := dec7 25 69 296928642516377115680747713532645984890065401396745064399202263253503823574165606135269435892064357398544285381791405976900114163300819008792963851399904377077189485799705047138097400311162032108013866430476161240568841183068983814913104188348541010948728627258917229898438965444899974178959908493658296127291878329063867702231427933102923269035217160089969465266623943391482684355373418142533469449081721338738198434267768673076626820258536268616298340959847484442728314335753696774436001825911085065363646124584345921

set_option maxRecDepth 100000 in
theorem sb_xm9_4_1_1 : (toL (strideL (lmul lP_xm9_4_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_4_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_4_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_4_1_2 : List (V × ℤ) := dec7 25 69 296928698879187520241351368630868216306580193684859590533311980396311500439830383221256033666600202057362162776911659637028390966631287250991077024556225373135384354133164650774286565103178998016290369887957094823743141732734497390169368072116365493880269360013536577065279326850436110908336682658153297857248241374612368131078546205626407657755951413964354964915993939626875215689197488648430211234407109646450577509662950055045522711614213942804231338287108293370295876683458009079033475103374957478451148958655832386

set_option maxRecDepth 100000 in
theorem sb_xm9_4_1_2 : (toL (strideL (lmul lP_xm9_4_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_4_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_4_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 61 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_4_1 : List (V × ℤ) := dec7 24 52 1521895109700653482295275429545239465700182754821659866487656031657906492357753370646190157312000933497013110781063779627510661004434709265937779917389005306600274307080051226432382987025060894889777485547277924036655463807867338365110913863837920821669691604448790069101532335482789929196129137603195685446509110619966333303038794990907349800686155944970738594347682639110465

set_option maxRecDepth 100000 in
theorem sc_xm9_4_1 : (toL (List.flatten [lY_xm9_4_1_0, lY_xm9_4_1_1, lY_xm9_4_1_2]) : L F2) = toL (List.flatten [lB_xm9_5]) :=
  mod2_of_kron _ _ lQ_sc_xm9_4_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_5_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_5_0 : (toL (lmul (lGr (-9) 0) lB_xm9_5) : L F2) = toL (lP_xm9_5_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_5_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_5_0_0 : List (V × ℤ) := dec7 25 16 404161473181572183153419691463366835200502600790138653375484066751780009106256928156096740931742942760796253066577846848

set_option maxRecDepth 100000 in
theorem sb_xm9_5_0_0 : (toL (strideL (lmul lP_xm9_5_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_5_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_5_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_5_0_1 : List (V × ℤ) := dec7 25 15 12045246381773367388142988159330628270187482633605657505273298924063012379141772347718178049134815663152939671874

set_option maxRecDepth 100000 in
theorem sb_xm9_5_0_1 : (toL (strideL (lmul lP_xm9_5_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_5_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_5_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_5_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293301527249002777373827565227204354298600154520305237314456585534641435254906091886845090911966691598786

set_option maxRecDepth 100000 in
theorem sb_xm9_5_0_2 : (toL (strideL (lmul lP_xm9_5_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_5_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_5_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_5_0 : List (V × ℤ) := dec7 24 22 275058105996379642207528918787707556413073566226538989746219501788820906445012663922115701258174861336692753660930755767964578252273840939133319270064089735745

set_option maxRecDepth 100000 in
theorem sc_xm9_5_0 : (toL (List.flatten [lY_xm9_5_0_0, lY_xm9_5_0_1, lY_xm9_5_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_5_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_5_1 : List (V × ℤ) := dec7 29 310 17843163919703972144638599834736293242202622952618517520763405079066787676122753857204515536265469596383859716136514255799452373841944946453328252822074365741834415537605644116322335364954416476958538541032975515363048190968116260862639001760240762666504216853285176819941068973600941646838523291949006679646581962037612489815624361182435272791562230519752311385298493074017140402521754313507227927373781160938319011685583219867395376936656815504568671114673398142991141972856627427525352312863986187188994335210622685812657301445329288474750829381116881622317624414158281883834707212772742841031939995312290493135415055838220597427543721444423577239654203250995087997849174345315683890938215587616348219180061230965261993080843551212969490221471823991019086219392054199662691163484858846019198568490329692802636612603547450095103978964697874263201034571523152784632069417903827589918943107534372676028403407275294395963496029721383532060761827494502352375111045851306406023121299646473831626523953353035370668408440060180454663710992633598826273691101258988759375617481151820362805246839176113204913218633861387587808353741497014510037468475043550988041583690420643140028307254343252691804732368885125658096660905849637110602044886872516699024693852418107103148870975108285753231750799784736996090058941935495594731495181054870950896845402692525059294800520235176818983411825305390780591176142826587471499741564298260464816377791325472612304632479594841890523321369659026858904149178218720374623387438850126810017445721082936650231524599171187077612780080626302837319054970713478737775586171669471444574841047738372632281138620927184267456417537658366332955545184871529592194168757165486491325303087312548718724008184021107975665846985851770626800582744097133948991023590031805938057111630542537285188613718636405102884035257255065493753861828259921409305492596999051081299148811503477654834334725533457993158998639675535227110073316711161681731813895940239698701024619572098097554411245732488311526403078188887080580260528656182527888758919471638914149117585462885511398516145911399866299495306004520108537776922686495356495104800263414013178068681692905287831779794198331770938035447191176341842785589401424600959424677470824957990411576556945349167426872975277891265961162834760123621481794083407110749918531590760213449419253915173050583790065625154327152888633387176599191400936036478575388696483336145984497435715936146953561188344831170750590548160821685364134179255565483849447857498482997578732132469293180893882552137393216207362805548019192958957418262996999805643292065096447054324135735144832942187839810355689868880463653325279391924082361158041748240517542293882512066363489838707019587902

set_option maxRecDepth 100000 in
theorem sa_xm9_5_1 : (toL (lmul (lGr (-9) 1) lB_xm9_5) : L F2) = toL (lP_xm9_5_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_5_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_5_1_0 : List (V × ℤ) := dec7 25 70 9932526348391558514617281327096964487658787369690282819501680598644083794828190719525833288801786732782880344931589892872856850975846723878897770177774368808990541233858562789737002774810483177165040340708014890742435498669575875153073178490221729143864432285135840338341929387260489684362899398953279407849287406537077159603570897852861189870769398749478784012685149024603865314594495910076457466527759366095496875532988572804741347156293287043764142683764877770334844894966814357153047127857039410421563111264207993729720895

set_option maxRecDepth 100000 in
theorem sb_xm9_5_1_0 : (toL (strideL (lmul lP_xm9_5_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_5_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_5_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_5_1_1 : List (V × ℤ) := dec7 25 70 9963271944168084814465782862886649480066726986719787284718658132905643144138462532516631198455699278771388504515317874763243737814074829698298232276323828873815537609396158075609549866939873877934512020795287970489857251976244067993096633418658056357888241626496584959485003431832847459686724802492387521515584547828569418942746353771841970895059895483272877794431489612885921866172810453884130853178476980450790283448265784585732381746341844073646768749182076957661566226948089186126664215548278562834502921777932335617941825

set_option maxRecDepth 100000 in
theorem sb_xm9_5_1_1 : (toL (strideL (lmul lP_xm9_5_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_5_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_5_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_5_1_2 : List (V × ℤ) := dec7 25 64 6980760162589940449599712998985133975278422272278965259717238696985999326520395631086604895738875641300899962641888324031589917269757209915280468467782898542168379250131294152679396757253411098488349737446710018171404698926814879405148822878223727440336694247082964511206945953298591028636186224484778753181420022591762131161939048428953169325478099757591125947945275536499683211731192963173826591066815561589557132251224300088340129363863425045237226755488461919415911757005185346

set_option maxRecDepth 100000 in
theorem sb_xm9_5_1_2 : (toL (strideL (lmul lP_xm9_5_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_5_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_5_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 59 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_5_1 : List (V × ℤ) := dec7 24 48 19209016862238217344551179801427565862890368211556242006466024531418879427238538794074022873219016154307108217745346190496267643058528355809409186820881891257966483401584498535370323176859422472755994261035674424933357055793482072457866574663411616098328050868787197535614846350699242975607207082128591540672602433528997380218837840276897410310337

set_option maxRecDepth 100000 in
theorem sc_xm9_5_1 : (toL (List.flatten [lY_xm9_5_1_0, lY_xm9_5_1_1, lY_xm9_5_1_2]) : L F2) = toL (List.flatten [lB_xm9_6]) :=
  mod2_of_kron _ _ lQ_sc_xm9_5_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_6_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_6_0 : (toL (lmul (lGr (-9) 0) lB_xm9_6) : L F2) = toL (lP_xm9_6_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_6_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_6_0_0 : List (V × ℤ) := dec7 25 17 13561408991672122233576253633071879915447721619615441753478762483959885123198160534538683524997048824853879690909867530303578688

set_option maxRecDepth 100000 in
theorem sb_xm9_6_0_0 : (toL (strideL (lmul lP_xm9_6_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_6_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_6_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_6_0_1 : List (V × ℤ) := dec7 25 15 12044953100629098654588568249681430896398196163217756771462217019217284285502153216750008560680020314418670739778

set_option maxRecDepth 100000 in
theorem sb_xm9_6_0_1 : (toL (strideL (lmul lP_xm9_6_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_6_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_6_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_6_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293275348591890276062574837128978985119458782880340825906771738456906695505018776256154131475046109028802

set_option maxRecDepth 100000 in
theorem sb_xm9_6_0_2 : (toL (strideL (lmul lP_xm9_6_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_6_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_6_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_6_0 : List (V × ℤ) := dec7 24 21 16395140284344208082219135753858803449748615348472294629681896265954669478205471825987615406282986501754150009454696254628427542367316376140673616716353

set_option maxRecDepth 100000 in
theorem sc_xm9_6_0 : (toL (List.flatten [lY_xm9_6_0_0, lY_xm9_6_0_1, lY_xm9_6_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_6_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_6_1 : List (V × ℤ) := dec7 28 302 634576780718257921330404580303370510223608326327753520382120989234502767662583246297618063792637339911174803717480806443410568428516273966142967188944107821183383443043759063848513713554776658352839447274632331053352056825396858637809508380705873308070227911910764246576875905831456352908064451026089795202820822553643332186293143732384081716553544238488793667828245524151005586580098304027381036252742795220646884999487795722950445141483879485440544394049270576365591614149501809105026101214508836847970862643934753757282025887726276160021260244579617721453146792289765379004157811622291755872689387533781729518764478899073267708957729666134201388266851458074767175216728290322055063157289473474813131833569834002321897838164058937146832111175120403909125599474985059871832730274794912117259937184567127713573103653164252058614024670051534737013741148585899308405687512780603162641350601897702302646899514573868652316508776383475403910223195542400320140021819991538447257061785869631703324798911068780377928058622578832002066167752214039372876777699287446542334346097467195134012223535794207014291448976121070480859820275114278262406001553948388724840086621511793954589384507450323863286177318295279600248833930504339961635885787463655667506535590849128401774444469390316592239997503411166059262455346772204638423770973348192832555350796028881970511952271742834250215889363870532675474706615150761291418664547506295399170775149739054268351287991870752067677268555890869903180267426913575334058462760693739862821499502133689570699342417856808613232839135926547713856373147819337004058186269786994462628652392580297003781914361727183464429372933679582572657852255158562946095862650468029067732532896409103600767780967721506572889584722517639117116341759073620791840839321984285495317858035465616571651339272613384627870020359968805008032041003592124687510550628570757556861900331399263000888346833365741056381832121599627084543286299351387964071270246088346694408356992067587668724208317085270962107885517002338144481881107881766318756775378184029435611976669794475839845161038055047589962083792585055503593105250025438874886342831815209265628560846358669773330782854446295166526319600681390873857812587390984865867814609272805174555344576707145638109669275430578017136620455713923966325786391232471586471413548291275200612724059632721821594643734186485578585666707312542057853235080038220087861014802382427101802086464864727631786734661467483184738136466002383995267357758316714387044684970465060220687842774021814563775694668231376293969502526

set_option maxRecDepth 100000 in
theorem sa_xm9_6_1 : (toL (lmul (lGr (-9) 1) lB_xm9_6) : L F2) = toL (lP_xm9_6_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_6_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_6_1_0 : List (V × ℤ) := dec7 25 68 8849161450671151314744725289501691665355665267313952348117452100382625403922479358144513195992961764630628574737710851013750938046408963890336469440957090837311434213620292420077081900162202155417350042119386333996227575923670047394157473028660545708065166370060761768293457194317028007670884495908458389696075441076313783378959643640668927889339668044250216604698689419815585522947134469824773827356307649349475867974144749954193938324080640720513792440435823691041522081657868120929878173397858312476601360959

set_option maxRecDepth 100000 in
theorem sb_xm9_6_1_0 : (toL (strideL (lmul lP_xm9_6_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_6_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_6_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 10) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_6_1_1 : List (V × ℤ) := dec7 25 66 7859635724839545579044845872082987790286281677251549827442979372530343202340030921775065929994927870781062837090333309376722897431410477810740075205075372636860992316538244211141233861125874835926192636701405245092870167398173522996998051853564986096556262984653747648171972484614518955810528175365850754275483311195697362888015915160428513495473455336075423750718155199733230772704048770549965615215429178520041153965890647626960784582904464911406117486300784753375702917152904267630049055744321

set_option maxRecDepth 100000 in
theorem sb_xm9_6_1_1 : (toL (strideL (lmul lP_xm9_6_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_6_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_6_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 10) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_6_1_2 : List (V × ℤ) := dec7 25 68 8849164810156450278799276609148628005581503918335038537669279791563350540278173341035066616081087463256797846427161943242540303311465938739301541128184958186631386449145392465292306605571459549781280122148778345802182280547810351118698682946449933468866027125783138066832437963338392480692145406049820729273449439446095505071161057935985853689512468458387962498398173687988432234860767511741795216516489053186469933132176236530888334890092151392928399471671961112832248170658859914492140871714696151882078888386

set_option maxRecDepth 100000 in
theorem sb_xm9_6_1_2 : (toL (strideL (lmul lP_xm9_6_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_6_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_6_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 61 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_6_1 : List (V × ℤ) := dec7 24 42 858662407146108580383103312864767824977805163279543825564096782252154720738109219091332099554362744087944897547613949823106080940558778226448817437981798236040048578289232512843421382066621132674372590672999752346085260771469598480854837657325549481842939172095899003607367277450535066217691723322089793

set_option maxRecDepth 100000 in
theorem sc_xm9_6_1 : (toL (List.flatten [lY_xm9_6_1_0, lY_xm9_6_1_1, lY_xm9_6_1_2]) : L F2) = toL (List.flatten [lB_xm9_7]) :=
  mod2_of_kron _ _ lQ_sc_xm9_6_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_7_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_7_0 : (toL (lmul (lGr (-9) 0) lB_xm9_7) : L F2) = toL (lP_xm9_7_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_7_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_7_0_0 : List (V × ℤ) := dec7 25 16 404161473181572183153419691463366835200502600790138653375484066751780009106256928156096740931742942760796253066577846848

set_option maxRecDepth 100000 in
theorem sb_xm9_7_0_0 : (toL (strideL (lmul lP_xm9_7_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_7_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_7_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_7_0_1 : List (V × ℤ) := dec7 25 15 12045246381773367388142988159330628270187482633605657505273298924063012379141772347718178049134815663152939671874

set_option maxRecDepth 100000 in
theorem sb_xm9_7_0_1 : (toL (strideL (lmul lP_xm9_7_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_7_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_7_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_7_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293301527249002777373827565227204354298600154520305237314456585534641435254906091886845090911966691598786

set_option maxRecDepth 100000 in
theorem sb_xm9_7_0_2 : (toL (strideL (lmul lP_xm9_7_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_7_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_7_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_7_0 : List (V × ℤ) := dec7 24 22 275058105996379642207528918787707556413073566226538989746219501788820906445012663922115701258174861336692753660930755767964578252273840939133319270064089735745

set_option maxRecDepth 100000 in
theorem sc_xm9_7_0 : (toL (List.flatten [lY_xm9_7_0_0, lY_xm9_7_0_1, lY_xm9_7_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_7_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_7_1 : List (V × ℤ) := dec7 28 307 884470943481356903435301646668200542247339667582857577096333162341158940288010668700187047349214337813461453621984509669519263762067113794343791435792568714230272655308594438379926089391758076032289177910901184211068371294007887959057059262902446848238217808277998778170661384022917925158470058438792027914173250649805179708555376487022892870900368882432569256095630501627725847060782565567405422128559049399443864735589805156194629906408657959863744302031495900951996840409140018768269502311855905402654242631342606954595560358083761923619092744175642707834573147313705815716370905208108095664124620743274508828150589480106579610316961334322392560503030705402624135683999283590119512759785988998489697317926771779311883475294824182371281035852562222484579665994130188566770189191209573674403927226708140187315498728979450057378981288341164010743309167253422435190412262037247573738474867549570619350011765824438639478728367664398344449912621849398283645854450557001631727504054614000147054620518734682685943222027562797282221803072489159595569308551237846248978916367758826564446591884001981343700311669147746135352566749024982144724532351981187379899892644225852368607357682185947342203922651352863321493176793831406689160119444471854089881211946780244493102337548523602600778409253794359117370610798056669270936327209023891552384867532046771022544647522631930880788008614993520556420007188100055105469395191736497735094380729403753908799359332615689977637518595351488284570305346140272928371865418334305126522688466786756631432130985916145086458121420407011825819251398919112049087762761972968080292490894194893630310167801306528091689582515747828491157895205551658801035063483701633148090950438849643315762847205368237336787856351205703083428084024624357985941568128111707779129410603861621225838928576796079136514633299983278550872170757185818174229392796546421678801335977046317946259622144118303779068249271092541848233619336886480032974307706380626086477457995782382833396450769479640828714644853576469521876026815876870885493640241088193644268075389900499439186038593868791315672097387731273493172246801241153478887920093492581703961523321903331772185411326869817609317325543957425789280208827642566008212616077166528827035533584683144790401126917684864024049458356684724215350447182229589338047991012641555346927918119850307034893140410329291655360265124131876525576013200245037555747044023453849031739091461877353971088176711996311552214462167868945811515611667450360824274613419716590142680771966939723710664688563830188248802291731021574646777861918967996476847338841678142

set_option maxRecDepth 100000 in
theorem sa_xm9_7_1 : (toL (lmul (lGr (-9) 1) lB_xm9_7) : L F2) = toL (lP_xm9_7_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_7_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_7_1_0 : List (V × ℤ) := dec7 25 71 333280279945312859552746572314944852307561619998731455927737415532927138215714811456102057411245056496898827669969883242156673428512338918197159357847258633716622854278934027697402886293249077960824163128058013318930725898555723691253325791743256558891978562333803711998701734917628068992058614432268534352138807083125242538300856760466110157797129415174508723415649644705502045450186001194656435836005501983230191761772700327389473355984012703234257769423855341327698586789078153251531402058349130085444969839577660021516404731683391

set_option maxRecDepth 100000 in
theorem sb_xm9_7_1_0 : (toL (strideL (lmul lP_xm9_7_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_7_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_7_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_7_1_1 : List (V × ℤ) := dec7 25 70 9963271944168084814465782862886649480066726986719787284718653215868438768853880130223491837634709600957376631034978739604392441423435067235022494729952905743235368538858945853392568409943369176583315380552210338998043339002624367306942018211764214626397129044872027626857014892805085963514441413388468590152312571725152693642472566343985721961027425972275523461390581846062410953894288902308088445243578451703985395435680146793179015253998050837106562666487742538086158476426235859823182727029073161938908396056551932669468993

set_option maxRecDepth 100000 in
theorem sb_xm9_7_1_1 : (toL (strideL (lmul lP_xm9_7_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_7_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_7_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_7_1_2 : List (V × ℤ) := dec7 25 69 296928698879187520241351368630868216306580193684864645324989367224814443496618843636387090492107415450046516785337048905056626748916279337721911692402112775351778024219947890891616216768129203262658312887007738254739384995453440850259087871119351963176831557800808278292773986596232042484836436182841596514136963370067939061545543993945223113142931735536284533675737675159130042451621991354964315044977024277631720669702544143161564085502205190705852345059021002011033525696472001869655448801122880387061711024535101762

set_option maxRecDepth 100000 in
theorem sb_xm9_7_1_2 : (toL (strideL (lmul lP_xm9_7_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_7_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_7_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 59 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_7_1 : List (V × ℤ) := dec7 24 43 14451258118781867329254223512838759251297884733300861929763479985204312903487207648287314862474304919705595113826439689878686209362115370549868450895927317099164787644936020699887375161400140131053288930997185264939943195502223889059992783598792136111535451918080420393897337843011887702470453372587647309963457

set_option maxRecDepth 100000 in
theorem sc_xm9_7_1 : (toL (List.flatten [lY_xm9_7_1_0, lY_xm9_7_1_1, lY_xm9_7_1_2]) : L F2) = toL (List.flatten [lB_xm9_8]) :=
  mod2_of_kron _ _ lQ_sc_xm9_7_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_8_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_8_0 : (toL (lmul (lGr (-9) 0) lB_xm9_8) : L F2) = toL (lP_xm9_8_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_8_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_8_0_0 : List (V × ℤ) := dec7 25 17 13561408991672122233576253633071879915447721619615441753478762483959885123198160534538683524997048824853879690909867530303578688

set_option maxRecDepth 100000 in
theorem sb_xm9_8_0_0 : (toL (strideL (lmul lP_xm9_8_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_8_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_8_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_8_0_1 : List (V × ℤ) := dec7 25 15 12044953100629098654588568249681430896398196163217756771462217019217284285502153216750008560680020314418670739778

set_option maxRecDepth 100000 in
theorem sb_xm9_8_0_1 : (toL (strideL (lmul lP_xm9_8_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_8_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_8_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_8_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293275348591890276062574837128978985119458782880340825906771738456906695505018776256154131475046109028802

set_option maxRecDepth 100000 in
theorem sb_xm9_8_0_2 : (toL (strideL (lmul lP_xm9_8_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_8_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_8_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_8_0 : List (V × ℤ) := dec7 24 21 16395140284344208082219135753858803449748615348472294629681896265954669478205471825987615406282986501754150009454696254628427542367316376140673616716353

set_option maxRecDepth 100000 in
theorem sc_xm9_8_0 : (toL (List.flatten [lY_xm9_8_0_0, lY_xm9_8_0_1, lY_xm9_8_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_8_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_8_1 : List (V × ℤ) := dec7 29 319 66115111323725535103001354809321103206425107081676957869765054919567592196293884207204484749564261915170079914083975303413730985227585040512073988102924039398901145864990907648273618926727096192179317423010444922007960702738444760707180209208107847198571765389911429665131064004537077993076381944437683524046091972162410756337527424784762327623619338668982900647771281118321048426491459399421628891214099809947486718323064781540704994606087000612253152545198942938073191199413896271340454064738339092604612876563976736406833536989401259132837730204601007244511234908851088741628969633569538981357340361054925582908811889966573941949380426692004024988338146319075378226751193622853248172218140198105227063753155629066014804419069570525995585673631427584462018263184585803066428692756716681025831025210350840849906968151168789506719433257312798108604110604361660937040590484918805426852887630250871272517161134192525029871385434760902165017927339355148753521541714539373853780999455328223669505227224655189424602327614424301347448618179849144137631033911494822488900476343384237155905702470348397319723947220279472208515723578055173953654541213297820554630931422860699697440399233096873838287333464240072738031887790093165129697444898428688384703359550936777400198593333893042052929267335597595391041312724555351138285124504372539928114787097742840025583493408976767039645382075690827596736500585810091365707113236665226242148472091566659716882755395998527706406180378317369062084235454848477235587078432515504547523210813495289283111732791821239636987683040656167905747793254235344766099164763519568362397140403538787354148968579298758391471895370892316731293945676180100689449340804027090581417073076980139612261216695491010211560696010003999916914889718654934204513735244363496813725775264752450981777005707452600877044467723243111390026530669254387757620992686802111335200575765342534365913427947613309745139154160002944087688655103133080713980270345275201449067847151225238379799399351754447822339855492520255332776107684051534769609544789137916666172854931795301746005123152884151121849792479130747384842823388630269246673056540934688413183359435751096795923672708568981099981940013696953136546407131849710578957749213457971718629251036945007708998205019313231048298225179802681459306934035215154025205999973967824340557887955181958451261240285301014079507637808447715503968303468322953799019570744239822816374712244889866495067510361374634685012769558650005318995549098116450349649963126459424845236525727614287603808376033935984985315135841857653734323926583127664017260901045592001642306930540928849417539766829768255650021571404732905959490345023641862042195520332288488172862547731244930920152173196868175805590868253632122440829988855126053873009439215822764780932668825918

set_option maxRecDepth 100000 in
theorem sa_xm9_8_1 : (toL (lmul (lGr (-9) 1) lB_xm9_8) : L F2) = toL (lP_xm9_8_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_8_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_8_1_0 : List (V × ℤ) := dec7 25 71 334311867489212578191200334729392505462814947046773667047460143578898229290717081250803265394275590010970304361622309080347696392411685363070447462931811053718794339623228766563819762987078192149221013928815418246968885816258244045718378922953908347310165118954556588374103034450448983461796125755513854292664589237507383406432396413280099907705314106497013612389753778873955401055033779069228648125512614799758862187409533362026033422923379305103506823715552128195686671221127954796350852319268072430259165088985603886939222293094975

set_option maxRecDepth 100000 in
theorem sb_xm9_8_1_0 : (toL (strideL (lmul lP_xm9_8_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_8_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_8_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_8_1_1 : List (V × ℤ) := dec7 25 71 334311930948095798477224727399495403686734346138454005499556688463433913295673790691021114895400166143483203620670697880419694840627714708349379438223632372310673785382056670815983922371506638536029045800646039848128274282529799232518292062754085080432721795029644103140652391089903579062964501866087508476314632374083162874939925647210851111944613902309411698112969772240737422899515152718243830081086041598132527535034217373833808666195670797283033810601955517299336825151826914582593520119118813562474821940394580398042819765215553

set_option maxRecDepth 100000 in
theorem sb_xm9_8_1_1 : (toL (strideL (lmul lP_xm9_8_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_8_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_8_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_8_1_2 : List (V × ℤ) := dec7 25 70 9963273835390173863187048086831400665020436261567160723751363089173915181426136931410638724222312987072282284543449594306353014359381001064520835585868641746218505990577701065723983169675539246052056769183647689691898238576752873393172913149816984525255904025621488929719279969796063763861810940115126221660122281871799096790914182075599773592786350669651349427158340016749659720699447640911924305714671867357367771899999433007955239149751028370456671319733016344783909253775458640027448390073789478889974464033853072103956802

set_option maxRecDepth 100000 in
theorem sb_xm9_8_1_2 : (toL (strideL (lmul lP_xm9_8_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_8_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_8_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 61 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_8_1 : List (V × ℤ) := dec7 24 48 19148811556883026050012879725753533203384967525037679679774973182883742842851350575039724776559895577251889619449667963477060876372325613421863841009222246415475286257164101248106778180940427602564151779177169329221647365963902742508077085517901797309291347351147429940112851669727520394445262450907232242986499615614852439974371655584572291146049

set_option maxRecDepth 100000 in
theorem sc_xm9_8_1 : (toL (List.flatten [lY_xm9_8_1_0, lY_xm9_8_1_1, lY_xm9_8_1_2]) : L F2) = toL (List.flatten [lB_xm9_9]) :=
  mod2_of_kron _ _ lQ_sc_xm9_8_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_9_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_xm9_9_0 : (toL (lmul (lGr (-9) 0) lB_xm9_9) : L F2) = toL (lP_xm9_9_0) :=
  mod2_of_kron _ _ lQ_sa_xm9_9_0 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 9) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_9_0_0 : List (V × ℤ) := dec7 25 16 404161473181572183153419691463366835200502600790138653375484066751780009106256928156096740931742942760796253066577846848

set_option maxRecDepth 100000 in
theorem sb_xm9_9_0_0 : (toL (strideL (lmul lP_xm9_9_0 lhc_xm9_0)) : L F2) = toL (lY_xm9_9_0_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_9_0_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_9_0_1 : List (V × ℤ) := dec7 25 15 12045246381773367388142988159330628270187482633605657505273298924063012379141772347718178049134815663152939671874

set_option maxRecDepth 100000 in
theorem sb_xm9_9_0_1 : (toL (strideL (lmul lP_xm9_9_0 lhc_xm9_1)) : L F2) = toL (lY_xm9_9_0_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_9_0_1 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_9_0_2 : List (V × ℤ) := dec7 25 17 13561744361385043186763293301527249002777373827565227204354298600154520305237314456585534641435254906091886845090911966691598786

set_option maxRecDepth 100000 in
theorem sb_xm9_9_0_2 : (toL (strideL (lmul lP_xm9_9_0 lhc_xm9_2)) : L F2) = toL (lY_xm9_9_0_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_9_0_2 (0,0,0) (6,6,0) 7 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_9_0 : List (V × ℤ) := dec7 24 22 275058105996379642207528918787707556413073566226538989746219501788820906445012663922115701258174861336692753660930755767964578252273840939133319270064089735745

set_option maxRecDepth 100000 in
theorem sc_xm9_9_0 : (toL (List.flatten [lY_xm9_9_0_0, lY_xm9_9_0_1, lY_xm9_9_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_xm9_9_0 (0,0,0) (5,6,0) 6 7 (2 ^ 8) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_xm9_9_1 : List (V × ℤ) := dec7 29 309 33235482721969433398244157125682184923817632631619492415038636435613617961306772065643206486659210331383620660244314554128943731832294261214166772306030887178770586439864054702147204273999501378586958502856612171428263347986792902161630578804225155257936845213712855026510839644948326358739058800281310911864371527018018003110465108640732379424600992108562520502207510712791936666208364549462926857723024220547824656022376102640008551485504092703506826591605231703241773452457231739025117506357415610743335513029346153101479588084203289135778817690001115107780076518464893782945784544347483343847566464010920221092114977887046095688240248060293791821939949531408297838124997909040357610957570789376367963878565819430697495958574448806632601015107116112110004484910965891916433215782161845727761742094185721050041263350234925674661594979621138996244801684139045766154920297977951543806805659203501899253380126054724412573845247148632259416108318684148257400607678972043907527828671612476441254637792475277967850196817530291228815739963198670162728610250047301932536394385244319743657332102513186386195464455310663853452381952620693993681097289848427692096045694679023052168915663326945923822968975765825814297320566010981153307299109003738734435578119584799808846263639512086976562777038605451493137895978486669962338902585036507771713675808327724362999263122017241450426852657110522731438924125266066186847254579476369580915699626362382276110974975645962837998330330844381628807541287780212964705686636454499300104756374345514815430329691422251766793033327425162611777776394290783894250529010203020290674963357148649811476944842259136757173284099648828519314122649369582594344224083090850570076843187728067699094598268382368599351306390857390629570974534674066455983807792092016194960031531894949566003463167919931589090926078668156944590990281046768529768465278284441308395578283560056155568719225981568998683477448559089855607798741345458343257583374685711953446375114520611044155550411666474897551994696211141671053005268997735470637419841803063804537189090362751135105908269557309823517259063036164653228326133076557641587863394223729150748675215048508001773237675088114321224476358155685584166364635236440106639583818663273761335937987397007671002793515334189349566076980754543584972186347601420106912682766559925320798485994016690460529243306771977460270104574316668882318458455891053790540318821134356273055166288354625100945789896457965034149341288899834308008184661012663877322169422903633339894537293567378715559672523878717234426987861461109847738276079992682622666506585867012856872367547156446571987323105478083497556141044011876682903821585867116667323419848698116086168782633935166

set_option maxRecDepth 100000 in
theorem sa_xm9_9_1 : (toL (lmul (lGr (-9) 1) lB_xm9_9) : L F2) = toL (lP_xm9_9_1) :=
  mod2_of_kron _ _ lQ_sa_xm9_9_1 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 15) (by norm_num) 261 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_9_1_0 : List (V × ℤ) := dec7 25 67 262911783329971729273751906348348733045610553037809903218259571353029113884713707164116914371214050046466532975210808585152747528615229245616134660987225309730989519001469113282635746714490464090005478295610285472467297604377399729768903327001375322577775399598423065698170238290406635825900752074305976379408972196115677479204323176955325253052418973659373289626992584256178103010510848613273565593800503217290921305631737362805854582851306467207383619223444076765009951420120171392502934913281409688127

set_option maxRecDepth 100000 in
theorem sb_xm9_9_1_0 : (toL (strideL (lmul lP_xm9_9_1 lhc_xm9_0)) : L F2) = toL (lY_xm9_9_1_0) :=
  mod2_of_kron _ _ lQ_sb_xm9_9_1_0 (-1,0,-1) (5,7,1) 7 8 (2 ^ 11) (by norm_num) 53 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_9_1_1 : List (V × ℤ) := dec7 25 70 9963271944168084814465782862886649480066726986719787284718658132905789683275171156060378304736316278763037752327228940056962230139172397155440806962637457698293986379955123592718740053596617646817639641410194223272300028509637336739632896835655041949177177560241515663923314269646837414374006445082508076474710809753636993470577524334425883648428344516554903106652243047235671751942393524578125367788797728889137091784935612961145172804007696479556405536799695747565925800014769010738402983107646267328703890195734069840453953

set_option maxRecDepth 100000 in
theorem sb_xm9_9_1_1 : (toL (strideL (lmul lP_xm9_9_1 lhc_xm9_1)) : L F2) = toL (lY_xm9_9_1_1) :=
  mod2_of_kron _ _ lQ_sb_xm9_9_1_1 (0,-1,-1) (6,7,1) 7 9 (2 ^ 11) (by norm_num) 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_xm9_9_1_2 : List (V × ℤ) := dec7 25 63 208042864876685751962653189867291866996241279610364593868570465076045873303180169333917054218741345627033929597169318572261584567674779795894125702780659753943798274822728610263897261566120164148831144341230468103068655945743461067026262713859266612111171087088102917551695437548925991152126297409363010018338832699703144601858082443865034201232422637058754845665948570241115874900331071491826672952203959267455288852112465975905776935177699254930034328513374217821077102914

set_option maxRecDepth 100000 in
theorem sb_xm9_9_1_2 : (toL (strideL (lmul lP_xm9_9_1 lhc_xm9_2)) : L F2) = toL (lY_xm9_9_1_2) :=
  mod2_of_kron _ _ lQ_sb_xm9_9_1_2 (0,0,-1) (7,7,1) 8 8 (2 ^ 10) (by norm_num) 59 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_xm9_9_1 : List (V × ℤ) := dec7 24 52 1521858133297577486781564260254866416318116782604632447606026047523242007793465382105851014979813492719747471100966776244040808772662227269782546987600639743261511205645158637725248793629757128836695644665120489394462412182872274473871110894697538051509247939607388465248783755038705585300688300245751733039020660860272165367872855923584446001031759679646173033653885121585345

set_option maxRecDepth 100000 in
theorem sc_xm9_9_1 : (toL (List.flatten [lY_xm9_9_1_0, lY_xm9_9_1_1, lY_xm9_9_1_2]) : L F2) = toL (List.flatten [lB_xm9_4]) :=
  mod2_of_kron _ _ lQ_sc_xm9_9_1 (-1,-1,-1) (7,7,1) 9 9 (2 ^ 10) (by norm_num) 86 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_wc_xm9 : List (V × ℤ) := dec7 41 428 432121163849796456555104503274400854108153079594256483729467413424588017589083167202393638191303946958757042763867705263112561960826365039017478586209160807014061911307432761610575451752519935608775686282235414129519404898557279254059190549030637810799393896740328423718139247578569009141020007659134317054291643914949555930880223685939894304452733606554144038169563986970594358990395418569044913943253686163371838525861860714911562036809732409813840907165884707148886542854374375566357427804765522508194516118911369062135731113437765227700719260450574719284029766444987977897553556543835269867113535622507783388678239784339308350992841217499157732154357704784997759810237646962756362753187382707256156248284037090453425206830339168211582739845944640655506816953709380690018776323486597987071607782965522211295458610374974345013249427737792299858113238824456909246209927282907230551566815473371763362098237767761308222737166828884324877170816615875052507868940255400943027821378408338276184630363654179491510678325977919981845967776060366065594169178310859934792870617103472682543590958430573009745284469162158466540428623267479839891251781339654018707168084266933996195668035235448744821406466366659432663208260677853427368167814331618285293025093557620102006190568728427940960675480801757393043760157251478620081701120732709918104345252737535131889421738021084840319777462533755235876498593956360771946020078554569897995633070055740403826179912086156607433546656824694897073229863749789869210214088048369592291226254964371380011369790410246272951889303469610021682439921418437077482965071184228784795457385627277231674649938554452503372636849977921427833126592720170740643408901905372355943452538059962440247875475129756797828086305360574414707005570602365813885909322573634747238729918265494635379972834801107220062916939236528386859778465688255614634022970096014267008461053524917478226769369794542613412639231944794241968643625715576915641011685564506893437851099045929040964796464652681396526379667655813613085482387575194538824055833242113898798148200005224213445165756590432602161072810086017053182296028642245909275518905125002405797121183816101647097601985596566121793980966883704564478266221465282336363012429119880460264689231980284834032811983447327929940526573002039529778289989191095064870726088194129089165224618112436812158839884703580382309677351708052927893423945892811565447103836072325258523619966491566186663447399837064797785020931739792697396040961090564171814731388915813421713565257405435822200791078308555665936481600272875719401653454566765705555483545065272919482273072418133460475147811038981028982383176010933060931539847084561589027232893714343507379953782214226352776340958961752970766069034358638328400958048439046839282931319204646106698017275155790222100919147308955963329730823364020953253919189996993234866247707406631207209718220438217292003056678659090937104842932951945011021110332773700529316583206212703512019345607436126372107151552172564939800321025828465713186233737394548576330937620627696499729171750691705191882399874793501652244654834001348053316612485168472948890760812095816604765603498285168213282294246082563227355136432692602144442336230653650835301370891056466108868839545579424655628489122382962679507713007014210298527593652557185653857964283310462262876095342744151032448477026826979922939345183190800078033182114480844783295606660497883271782195703899216123834539713258560058374914881588395828905599182006698016057642177859254481129881137179147617092810977393752374090443003720515500992424162077228977944599697099061641139534471151950198923463545401990383364189223421201737547442245055337781940767644897636914002846925059325000545624346071210483410467522996674700151386207770186015322152281665056105752810918525297235025691315928040017309895951473647148332541096094100593222053340723632576770889979885737083585385652534275094534464442271699949836351466231149708468219802057983650143553114003381271793652855099199292313755676489260083945031186252270536217365555673439194496015884397440375429782316927830950974723824663782572951752836726143774036528037049206442070684682447726247397123382499691605653231390642789488796986426101334434371342522138637472354542681691904037717652666213853013995958444974536862896942866440360139382500708852265470413712079618621019933050581432865727176039165661237752843730326247402064238220846891551464932042179085168395153522210453055496996903299436767171245316202059819784183734055883950768709165080293060733156976839715639317767858048897582053441801818349417013569038932119131667345882819251421868903454675893700797628096189698485894772384352266291778414821864931074957139568760918783673669326637251157797539855395772119627221479199956643662538310327471894067836336539598289297792891773769441267866780269585160554274722213406572180541036214765105883915007549721888945517281109622750007233707190135306405449040660909042017531730251770210691817939576119555407288770033973847607617059686166681745819417260170205891496472305117910505920089910146253356044423763953075632440402998419523158519996325325536427494720615838432579142909494486836235577109209481491743822681711347065872506440115042167841850344989857462446485641445806340006878978945251208621735389893677610458450195315473975746731838

set_option maxRecDepth 100000 in
theorem wc_xm9 : (toL ((lmul (thl px (lG (-9))) lR1_xm9 ++ lmul (thl py (lG (-9))) lR2_xm9 ++ lmul (thl pz (lG (-9))) lR3_xm9)) : L F2) = toL (List.flatten [lB_xm9_0]) :=
  mod2_of_kron _ _ lQ_wc_xm9 (-2,-2,-2) (8,8,2) 11 11 (2 ^ 27) (by norm_num) 266 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_gc_xm9 : List (V × ℤ) := dec7 32 56 1431419092539271998939164676235133183586703308894811501727638472537505416781752789952686778021360047540903912965101368783924769352776818771919849624942611856676299610575529419672925262673650425238370192865904436306107554236041260081578132517640415907067221272761515219014431447154420719265709773526596003140055893259241232199241719393819644984611954321305960811787304112859470779527452147057300449431098517085614943410850429813305070383985183608448462329898097095568107583970069979236295485622668929991029484112920141676796839455500541496

set_option maxRecDepth 100000 in
theorem gc_xm9 : (toL (lmul lh_xm9 lgl_xm9) : L F2) = toL ((((0,0,0),1) :: lmul [((0,0,0),-1)] (lE1_xm9 ++ lE2_xm9 ++ lE3_xm9))) :=
  mod2_of_kron _ _ lQ_gc_xm9 (-8,-8,0) (0,0,0) 9 9 (2 ^ 16) (by norm_num) 76 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem st_xm9_0_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_0) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_1]) :=
  step_chain3 _ _ _ lP_xm9_0_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_0_0_0 lY_xm9_0_0_1
    lY_xm9_0_0_2 _ sa_xm9_0_0 hh_xm9 sb_xm9_0_0_0 sb_xm9_0_0_1 sb_xm9_0_0_2 sc_xm9_0_0
theorem st_xm9_0_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_0) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_2]) :=
  step_chain3 _ _ _ lP_xm9_0_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_0_1_0 lY_xm9_0_1_1
    lY_xm9_0_1_2 _ sa_xm9_0_1 hh_xm9 sb_xm9_0_1_0 sb_xm9_0_1_1 sb_xm9_0_1_2 sc_xm9_0_1
theorem st_xm9_1_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_1) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_1_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_1_0_0 lY_xm9_1_0_1
    lY_xm9_1_0_2 _ sa_xm9_1_0 hh_xm9 sb_xm9_1_0_0 sb_xm9_1_0_1 sb_xm9_1_0_2 sc_xm9_1_0
theorem st_xm9_1_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_1) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_3]) :=
  step_chain3 _ _ _ lP_xm9_1_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_1_1_0 lY_xm9_1_1_1
    lY_xm9_1_1_2 _ sa_xm9_1_1 hh_xm9 sb_xm9_1_1_0 sb_xm9_1_1_1 sb_xm9_1_1_2 sc_xm9_1_1
theorem st_xm9_2_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_2) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_2_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_2_0_0 lY_xm9_2_0_1
    lY_xm9_2_0_2 _ sa_xm9_2_0 hh_xm9 sb_xm9_2_0_0 sb_xm9_2_0_1 sb_xm9_2_0_2 sc_xm9_2_0
theorem st_xm9_2_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_2) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_2]) :=
  step_chain3 _ _ _ lP_xm9_2_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_2_1_0 lY_xm9_2_1_1
    lY_xm9_2_1_2 _ sa_xm9_2_1 hh_xm9 sb_xm9_2_1_0 sb_xm9_2_1_1 sb_xm9_2_1_2 sc_xm9_2_1
theorem st_xm9_3_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_3) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_3_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_3_0_0 lY_xm9_3_0_1
    lY_xm9_3_0_2 _ sa_xm9_3_0 hh_xm9 sb_xm9_3_0_0 sb_xm9_3_0_1 sb_xm9_3_0_2 sc_xm9_3_0
theorem st_xm9_3_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_3) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_4]) :=
  step_chain3 _ _ _ lP_xm9_3_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_3_1_0 lY_xm9_3_1_1
    lY_xm9_3_1_2 _ sa_xm9_3_1 hh_xm9 sb_xm9_3_1_0 sb_xm9_3_1_1 sb_xm9_3_1_2 sc_xm9_3_1
theorem st_xm9_4_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_4) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_4_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_4_0_0 lY_xm9_4_0_1
    lY_xm9_4_0_2 _ sa_xm9_4_0 hh_xm9 sb_xm9_4_0_0 sb_xm9_4_0_1 sb_xm9_4_0_2 sc_xm9_4_0
theorem st_xm9_4_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_4) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_5]) :=
  step_chain3 _ _ _ lP_xm9_4_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_4_1_0 lY_xm9_4_1_1
    lY_xm9_4_1_2 _ sa_xm9_4_1 hh_xm9 sb_xm9_4_1_0 sb_xm9_4_1_1 sb_xm9_4_1_2 sc_xm9_4_1
theorem st_xm9_5_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_5) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_5_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_5_0_0 lY_xm9_5_0_1
    lY_xm9_5_0_2 _ sa_xm9_5_0 hh_xm9 sb_xm9_5_0_0 sb_xm9_5_0_1 sb_xm9_5_0_2 sc_xm9_5_0
theorem st_xm9_5_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_5) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_6]) :=
  step_chain3 _ _ _ lP_xm9_5_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_5_1_0 lY_xm9_5_1_1
    lY_xm9_5_1_2 _ sa_xm9_5_1 hh_xm9 sb_xm9_5_1_0 sb_xm9_5_1_1 sb_xm9_5_1_2 sc_xm9_5_1
theorem st_xm9_6_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_6) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_6_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_6_0_0 lY_xm9_6_0_1
    lY_xm9_6_0_2 _ sa_xm9_6_0 hh_xm9 sb_xm9_6_0_0 sb_xm9_6_0_1 sb_xm9_6_0_2 sc_xm9_6_0
theorem st_xm9_6_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_6) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_7]) :=
  step_chain3 _ _ _ lP_xm9_6_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_6_1_0 lY_xm9_6_1_1
    lY_xm9_6_1_2 _ sa_xm9_6_1 hh_xm9 sb_xm9_6_1_0 sb_xm9_6_1_1 sb_xm9_6_1_2 sc_xm9_6_1
theorem st_xm9_7_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_7) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_7_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_7_0_0 lY_xm9_7_0_1
    lY_xm9_7_0_2 _ sa_xm9_7_0 hh_xm9 sb_xm9_7_0_0 sb_xm9_7_0_1 sb_xm9_7_0_2 sc_xm9_7_0
theorem st_xm9_7_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_7) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_8]) :=
  step_chain3 _ _ _ lP_xm9_7_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_7_1_0 lY_xm9_7_1_1
    lY_xm9_7_1_2 _ sa_xm9_7_1 hh_xm9 sb_xm9_7_1_0 sb_xm9_7_1_1 sb_xm9_7_1_2 sc_xm9_7_1
theorem st_xm9_8_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_8) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_8_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_8_0_0 lY_xm9_8_0_1
    lY_xm9_8_0_2 _ sa_xm9_8_0 hh_xm9 sb_xm9_8_0_0 sb_xm9_8_0_1 sb_xm9_8_0_2 sc_xm9_8_0
theorem st_xm9_8_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_8) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_9]) :=
  step_chain3 _ _ _ lP_xm9_8_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_8_1_0 lY_xm9_8_1_1
    lY_xm9_8_1_2 _ sa_xm9_8_1 hh_xm9 sb_xm9_8_1_0 sb_xm9_8_1_1 sb_xm9_8_1_2 sc_xm9_8_1
theorem st_xm9_9_0 : (toL (strideL (lmul (lmul (lGr (-9) 0) lB_xm9_9) lh_xm9)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_xm9_9_0 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_9_0_0 lY_xm9_9_0_1
    lY_xm9_9_0_2 _ sa_xm9_9_0 hh_xm9 sb_xm9_9_0_0 sb_xm9_9_0_1 sb_xm9_9_0_2 sc_xm9_9_0
theorem st_xm9_9_1 : (toL (strideL (lmul (lmul (lGr (-9) 1) lB_xm9_9) lh_xm9)) : L F2) =
    toL (List.flatten [lB_xm9_4]) :=
  step_chain3 _ _ _ lP_xm9_9_1 lhc_xm9_0 lhc_xm9_1 lhc_xm9_2 lY_xm9_9_1_0 lY_xm9_9_1_1
    lY_xm9_9_1_2 _ sa_xm9_9_1 hh_xm9 sb_xm9_9_1_0 sb_xm9_9_1_1 sb_xm9_9_1_2 sc_xm9_9_1
def lBs_xm9 : List (List (V × ℤ)) := [lB_xm9_0, lB_xm9_1, lB_xm9_2, lB_xm9_3, lB_xm9_4, lB_xm9_5, lB_xm9_6, lB_xm9_7, lB_xm9_8, lB_xm9_9]

set_option maxRecDepth 200000 in
/-- Row x = -9 at the prime 2, with the extra factor 2. -/
theorem two_xm9 : ∀ n r : ℕ, 2 ^ r ∣ n → (2 : ℤ) ^ (r + 1) ∣ ∑ k ∈ Finset.range n,
    ((5 * k + 4 : ℕ) : ℤ) * OMA.S_oeis_a202750.row (-9) k :=
  two_adic_row (-9) 5 4 ⟨-5, by norm_num⟩ (by decide) cD_xm9 rfl lh_xm9 lr_xm9 lR1_xm9 lR2_xm9 lR3_xm9
    (6,6,0) (1,1,0) 2 13 15 identZ_xm9 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) lBs_xm9 (by decide +kernel) (by norm_num)
  (by
    intro lb hlb ρ hρ
    simp only [lBs_xm9, List.mem_cons, List.mem_nil_iff, or_false] at hlb
    rcases hlb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[lB_xm9_1], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_0_0⟩
      · exact ⟨[lB_xm9_2], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_0_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_1_0⟩
      · exact ⟨[lB_xm9_3], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_1_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_2_0⟩
      · exact ⟨[lB_xm9_2], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_2_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_3_0⟩
      · exact ⟨[lB_xm9_4], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_3_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_4_0⟩
      · exact ⟨[lB_xm9_5], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_4_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_5_0⟩
      · exact ⟨[lB_xm9_6], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_5_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_6_0⟩
      · exact ⟨[lB_xm9_7], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_6_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_7_0⟩
      · exact ⟨[lB_xm9_8], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_7_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_8_0⟩
      · exact ⟨[lB_xm9_9], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_8_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_xm9_9_0⟩
      · exact ⟨[lB_xm9_4], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], st_xm9_9_1⟩)
    ⟨[lB_xm9_0], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_xm9, List.mem_cons, eq_self_iff_true, true_or, or_true], wc_xm9⟩
    lgl_xm9 lE1_xm9 lE2_xm9 lE3_xm9 16 8 8 3 3 gc_xm9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)

end A202750

theorem OMA.solution : OMA.R_oeis_a202750_R1_H3_R1.H4 := by
  unfold OMA.R_oeis_a202750_R1_H3_R1.H4
  exact fun n r _ hn => A202750.two_xm9 n r hn
