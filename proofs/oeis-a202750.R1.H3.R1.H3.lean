import OMAReductions.R_oeis_a202750_R1_H3_R1

-- Step oeis-a202750.R1.H3.R1.H3. Credit: @MK-Henry

/-! Rows x = x1 of step R1.H3.R1.H3 at the primes not dividing x.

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

-- ===== AData_x1 =====
/-! Row x = 1 (A = 3, B = 2): certificate data generated by gen/gen_row.py from cert_x1.json.
`D = 1` ({}), corner (4, 4, 0) with weight (1, 1, 0) and coefficient 1; lists encoded as natural
numbers (`dec`, 25 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def cD_x1 : ℤ := 1

def lr_x1 : List (V × ℤ) := dec 25 11 78351443216317586533464931221474799107187187798526687020968623338470621755517126

def lh_x1 : List (V × ℤ) := lmul [((4,4,0), 1)] (((0,0,0), 1) :: lr_x1)

def lR1_x1 : List (V × ℤ) := dec 25 61 1560647136044278946447883841566324306242858980245021373309562966283772123125685758211712831311312247761878171654862062050717985357207351139819759094615577017070821100575206516973920763674405005846059765187451617120102232281210026024233051126124501050235639156833375976750918332445184001927287579267872722424187242214102148222386656130462621682504328984967991043545286203065975178810277108164191404400982018525657145409068626870934846196440779569421491217705

def lR2_x1 : List (V × ℤ) := dec 25 41 1519120637087462600037231747678385701110797819182088622915940243979615864244861947476905658767464469300766153377156103088902597691854930858175203793419263773792148294684707656565370751216608563875847151325760726755582321936722088485042766527670651442389973424079686126388093926225655704528846040011863237929

def lR3_x1 : List (V × ℤ) := dec 25 46 34703191346722051098841969255785002146729336003957411468102465294415804330371666633808565166052144585311165476557818169957547835214974928578287833497891255414555093630252821351755595312923330843085761581301432430703113110901447730321577321369262758096684105743822357775972698163801208087683223713261956012706132779914737135321004897274019554601

set_option maxRecDepth 100000 in
theorem identZ_x1 : single 0 cD_x1 * toL (lH 1 3 2) * toL lh_x1 ^ 2 =
      (toL (lG 1) * toL lh_x1 * th px (toL lR1_x1) - toL lR1_x1 * th px (toL (lG 1) * toL lh_x1)) +
      (toL (lG 1) * toL lh_x1 * th py (toL lR2_x1) - toL lR2_x1 * th py (toL (lG 1) * toL lh_x1)) +
      (toL (lG 1) * toL lh_x1 * th pz (toL lR3_x1) - toL lR3_x1 * th pz (toL (lG 1) * toL lh_x1)) :=
  ident_of_kron cD_x1 (lH 1 3 2) lh_x1 (lG 1) lR1_x1 lR2_x1 lR3_x1 (-1,-1,-1) (5,4,1) 19 16
    (2 ^ 23) (by norm_num) 324 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_x1 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_x1.natAbs * (1 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG 1) ^ m * toL (lH 1 3 2) : L ℤ) :=
  ctdiv_of (lG 1) (lH 1 3 2) cD_x1 1 (4,4,0) (1,1,0) 2 9 lh_x1 lr_x1 lR1_x1 lR2_x1 lR3_x1
    identZ_x1 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = 1 at every prime not dividing x (every prime of `D c = 1` divides x). -/
theorem row_x1 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 1 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((3 * k + 2 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 1 k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_x1.natAbs * (1 : ℤ).natAbs :=
    not_dvd_bad 1 p (cD_x1.natAbs * (1 : ℤ).natAbs) 0 hp hpx (by decide +kernel)
  exact local_of_ctdiv 1 3 2 p hp (fun s m hs => ctdiv_x1 p s m hp hbad hs) n r hn

/-- Row x = 1 at every prime (`D c = 1`). -/
theorem rowall_x1 : ∀ p n r : ℕ, p.Prime → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((3 * k + 2 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 1 k := by
  intro p n r hp hn
  exact local_of_ctdiv 1 3 2 p hp (fun s m hs => ctdiv_x1 p s m hp (by simpa [cD_x1] using hp.one_lt.ne') hs) n r hn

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

-- ===== A2Data_x1 =====
/-! Row x = 1: data for the extra factor 2 (generated by gen/gen_two.py from cert_x1.json).
Closure basis of dimension 6 (`lB_x1`), weight w = (1, 1, 0), KB = 11, Mg = 12. -/

namespace A202750
open AddMonoidAlgebra
def lB_x1_0 : List (V × ℤ) := dec7 24 106 2082558023034468975130713879684267621825651945381381342168530584707689923361165973710929208353025013171760329856998511508680545345117293092907838764740840723577355758692665362578952929865628059142696317921362140321282348827902258479996933336165257219331041654650761919495314933229550481195965513907197448679595528710991855824583551250438265719370561297570720129071933762694011895952452605551900218582696650579502442203470319643811682594699080969518366506130493032358300995633788255411444118651825007402205645737688003409350370613811085946406912413513272188670820458355473877741295223577117335743803486011708308144278477829745046555001932391367623630763486695462726435722237869032330688584734518263120240169768408679630193062067088136062365100283274539483505414364990
def lB_x1_1 : List (V × ℤ) := dec7 24 40 3060023655842564412736561093263235451951060375049034747630465571008787026449799695341941229295306495388581645266595864584909690118109000706737369114163185171477924019186948824558880085538653575677533528448511453854985656053488002221443543611206039279834115451558960287720430842646465879999
def lB_x1_2 : List (V × ℤ) := dec7 24 46 68242465929779115044719922646294961655027339834050508417269612138785151046686381371473660590577400975663881072907113284844522830759447056445756799326448668656587703013523428508912518017106602503317905323477554716487571485792346704424650361973047535283705487149595828735386551533539360980680439313634659631455651824437181629045137343
def lB_x1_3 : List (V × ℤ) := dec7 24 38 10871387899564994984077376803324581018554299216735027569422078283199038489411187223181922593919839493492561626277855895924590057404909657203206291505790787579869508087907273286581034101572050550656443326652561365001038968664356523282820112273035300599986601680328233397002175
def lB_x1_4 : List (V × ℤ) := dec7 24 36 38622928498330804046920323469736690279867372120219067814417876731505992335437739394887446606236682453728257769352675433545326430577157086733090937862628214812482059710338866066557621616549738580802061189739516161344999532211054860234636397247738075133732986815
def lB_x1_5 : List (V × ℤ) := dec7 24 40 3060023655842564412736561093263235451951060375479121653313482063246613017169510258811336564705721948353049838631792292531666143641008006112003915381051974527471463077949289536338875933829248630201726085207615410281085963617850277090930570768963519346924354216950361050956493274995470901183
def lgl_x1 : List (V × ℤ) := dec7 24 2 88090791124412
def lE1_x1 : List (V × ℤ) := dec7 24 2 88090791124412
def lE2_x1 : List (V × ℤ) := dec7 24 5 416007457574674972271130610915876286
def lE3_x1 : List (V × ℤ) := []
def lhc_x1_0 : List (V × ℤ) := dec7 24 3 1478100063150941413440
def lhc_x1_1 : List (V × ℤ) := dec7 24 3 1478136373425101349186
def lhc_x1_2 : List (V × ℤ) := dec7 24 3 1478208712498427732292
def lP_x1_0_0 : List (V × ℤ) := dec7 24 106 2082558023034468975130713879684267621825651945381381342168530584707689923361165973710929208353025013171760329856998511508680545345117293092907838764740840723577355758692665362578952929865628059142696317921362140321282348827902258479996933336165257219331041654650761919495314933229550481195965513907197448679595528710991855824583551250438265719370561297570720129071933762694011895952452605551900218582696650579502442203470319643811682594699080969518366506130493032358300995633788255411444118651825007402205645737688003409350370613811085946406912413513272188670820458355473877741295223577117335743803486011708308144278477829745046555001932391367623630763486695462726435722237869032330688584734518263120240169768408679630193062067088136062365100283274539483505414364990
def lY_x1_0_0_0 : List (V × ℤ) := dec7 24 30 1731869602709787343115210938358875352591275641588459561736781492550813564592710597255100038833669080445768686345010181456886883609783721104490318306690073714297199110972409497154418781212415295889040522556629410914239
def lY_x1_0_0_1 : List (V × ℤ) := dec7 24 26 21859267564314953542380091706017428962135014436854678502915407265435027011963755005157922778538781217587988140859091999719082989579272228581453260095370800473357090136624001131054229364800
def lY_x1_0_0_2 : List (V × ℤ) := dec7 24 26 21859802847834642049350287256850603476289811584468889784069570084551799777865696102728496565526668106010220621320168677198409474969344656771262335856472595069822123680204476417844895031361
def lP_x1_0_1 : List (V × ℤ) := dec7 24 232 43118034185617040763565496704392558955104306751800727502795109803488267475063785992407743390495482739135672619494083338202225986982953243763457197225426317041032930145955876237594289248069506196353622639598670831714953959964981102477169367772818085061793193876366503915565408873340532491842925810566769936163137637050406981106511340843861325785214157346616382010157946204313205467927946759238984951943303120701329612391443493775389437407895542318074893157951168289377098582109274534125119008380800719281215118711479028814371649662148079176582231795727525934797013576277727402669784308262703032727057658960456522570545583176082466637885468893482605528402454583770754319700519767058311433932529141818928663011672941117725417592880622742028287909142027518599228931037009687701742003598796986431452699010227140237211560821583268855908289781482015964912923391111888242196554760731505554119937660910261065473291312872015798661814407698875846384252652129580212599222437270656292501537604123911588850666564401615114586900822391335144205407576361345210728540235717426665054162350384510681376777551404335352246690115930015977102836846703454814990021314486247597257200627068510602006326714786646598676581830692557168375309149778433575602634982780605840003336855149048796465265292214992865549782469631271438678958611145399777983271286830186497145766472240325648288514470069183597323994441224218609448273172166271340535426498634631596703525879282076482475879512437374053284010261078466005342224747580155172951694629224831544469417451817121238472865227467667959449866651586888980441315378875542550593628055664189635197063479712454780533035361644094641326232887480111914791835660448623992509
def lY_x1_0_1_0 : List (V × ℤ) := dec7 24 32 487477956088630451751784398218423835397976420675286865028841520956002374255096758625252629234606050318827618926452129967662123025015435940820660601355234624270395562446331375031229899074401533056449008700911025792153914004921638847
def lY_x1_0_1_1 : List (V × ℤ) := dec7 24 38 10871387899564994984077376803324587660522196610265907391897021111154025645512019151157770075162866367292283549318693334351563614587551968437052277701582235784235167027065185213763874059076928042493411276956985274366919643054640938922351195985034650279383805776821751005568960
def lY_x1_0_1_2 : List (V × ℤ) := dec7 24 28 6153136999556856836895594109860851689545424682405255723383306082372649563552690559915844076314187149713391351123928068555445785913384536015308116979290796424844928424442182365478596153364806140561449153
def lP_x1_1_0 : List (V × ℤ) := dec7 24 40 3060023655842564412736561093263235451951060375049034747630465571008787026449799695341941229295306495388581645266595864584909690118109000706737369114163185171477924019186948824558880085538653575677533528448511453854985656053488002221443543611206039279834115451558960287720430842646465879999
def lY_x1_1_0_0 : List (V × ℤ) := dec7 24 4 24799013214445332474937483329
def lY_x1_1_0_1 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009
def lY_x1_1_0_2 : List (V × ℤ) := dec7 24 4 24799622399757932933329985730
def lP_x1_1_1 : List (V × ℤ) := dec7 24 114 13072428580433120295675995953426546903671311176992196303914457762783382058524683916791871519021646526387407672904050737270297670261991015064454284401635502707446049674133194534818317232129004312031677697548971345620740965790798816023902515635000469795742894621644706913492415843917010147902257119457326351348286612013362902188065772335108935370936115191987277886872658853299752522350766785527088832579852897928621343111751800685579987676360134761763660332028751667292868537103319871789305775992820829448662660845945587796428751083472901117272926786704043329966687066785756606521690535026946273519721440861527521647380871493635521706508016077763385377152341953598699194203676746360301679505453122175665585445258415675581183099826970104379745910291019077063396298531053563163998409368675865600057967443508064978838171163811646
def lY_x1_1_1_0 : List (V × ℤ) := dec7 24 30 1731869602709787343115210938358944400526321218306829416282813688722924247115406001445644986499696589255382821770776323706416495011653980564542683157512316567419425561990010294720430760618321404300598486537085851279295
def lY_x1_1_1_1 : List (V × ℤ) := dec7 24 26 21859267560294350777566899588908546523899122898892792310609065702444205388194820929546087138915644335448531612907301394543676582085889647158386259436699713350353169419339377867469001596992
def lY_x1_1_1_2 : List (V × ℤ) := dec7 24 24 77661620593384277986183005484301856840154029216068589517573487523598762944034464006654531674324259757928585929811976041504974924449874205811744574891310630895809782235537473
def lP_x1_2_0 : List (V × ℤ) := dec7 24 46 68242465929779115044719922646294961655027339834050508417269612138785151046686381371473660590577400975663881072907113284844522830759447056445756799326448668656587703013523428508912518017106602503317905323477554716487571485792346704424650361973047535283705487149595828735386551533539360980680439313634659631455651824437181629045137343
def lY_x1_2_0_0 : List (V × ℤ) := dec7 24 6 6980471808156648839816793943446074235560001
def lY_x1_2_0_1 : List (V × ℤ) := dec7 24 6 6980473137394865058301469856610016272851009
def lY_x1_2_0_2 : List (V × ℤ) := dec7 24 6 6980473137394865058910655169210474665353410
def lP_x1_2_1 : List (V × ℤ) := dec7 24 98 331778670095524587575808795427316455197136789087535842113746409100981770491148681792328486732962273283464264287005475433894558751827524579797988929432229296251328870542482561460800909124984507438911917334884500345462686062741826950098762900008461880412405734136531915460889806710115077838733725181766358699079769829196154908918797553764312174253125130095687047611599005431364615933262444552549523198977453729987166278979639351410119298459349638064874648011762077665826488381535782838024972899317089658506885698581270717900316200919157954374281159556237584685408048842115651658490043501335956140801168142290650567874227453120109009383542919550847809692067485033915829054206112568064176692681269504329424805694
def lY_x1_2_1_0 : List (V × ℤ) := dec7 24 42 861278067955631332518247199113748192101107153787906730911636368975772265653123902181900000836793379153477689180761305157932715112211125214970482014486622026587842030283574435892072110824391295586107305231083360390862112467438747196468624436872882362268563582971541775085162945970740339841760309292294079
def lY_x1_2_1_1 : List (V × ℤ) := dec7 24 32 487489800862379521037104274213892987422729487474174191260796186361185553557711005613182737593786007771144560441256576225989379614474452855412809573057799494243065917206979120023826588735700813856796296221662231886746755082117701696
def lY_x1_2_1_2 : List (V × ℤ) := dec7 24 28 6153136999556856835833318060910738474272095716402861468486075408017029187166567973291201219095739441640296380441174419649001658812933080106668674624109350782034952088542078170506836903475285977289711681
def lP_x1_3_0 : List (V × ℤ) := dec7 24 38 10871387899564994984077376803324581018554299216735027569422078283199038489411187223181922593919839493492561626277855895924590057404909657203206291505790787579869508087907273286581034101572050550656443326652561365001038968664356523282820112273035300599986601680328233397002175
def lY_x1_3_0_0 : List (V × ℤ) := dec7 24 4 24799013214445332474937483329
def lY_x1_3_0_1 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009
def lY_x1_3_0_2 : List (V × ℤ) := dec7 24 4 24799622399757932933329985730
def lP_x1_3_1 : List (V × ℤ) := dec7 24 108 586187971032216956365245870137488719310488094182268399031940068315143475732466943491939625679046113126596491483170531361318529285958658892400147147166330684716774392733639594913502597752357572653184465874493916589809907113742625868721357560913145788558199375527478957967324064058679467236555247818108163000603730684449664899947209071670754818317493152758948477914522557135797645782402418980483469299424483783249782021430614632964185275869289508023528078001797300079596271577184587977015757476519566801426934687219398854371187829048094555171267606812792599982537015773122586865176780049730669413001787011828021240631851789037593023751179557788605025754030740377827476465064107755672189959061601613173029992893531251041625953399851212052906432412460019901393089805931638347237678910
def lY_x1_3_1_0 : List (V × ℤ) := dec7 24 30 1731869602709787343115210938359012386189465081561305974427077895468776704996670459816375214515489633794754014561927064439689816629944201519415976436853437922812080924759006910834020854395432652810954414630532495187903
def lY_x1_3_1_1 : List (V × ℤ) := dec7 24 22 275902745521313596948121020402180509431735637490272555833836799576330872222089532720102100012244976392443357911071612795705938285670547069289790432966387703872
def lY_x1_3_1_2 : List (V × ℤ) := dec7 24 26 21859802847834642049350287256850603476289811587541289225184804133575682639479785590891605493482152925630090355377456746433577611653764100503351483037302289091579491161367681164427173830721
def lP_x1_4_0 : List (V × ℤ) := dec7 24 36 38622928498330804046920323469736690279867372120219067814417876731505992335437739394887446606236682453728257769352675433545326430577157086733090937862628214812482059710338866066557621616549738580802061189739516161344999532211054860234636397247738075133732986815
def lY_x1_4_0_0 : List (V × ℤ) := dec7 24 4 24799013214445332474937483329
def lY_x1_4_0_1 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009
def lY_x1_4_0_2 : List (V × ℤ) := dec7 24 4 24799622399757932933329985730
def lP_x1_4_1 : List (V × ℤ) := dec7 24 106 2082558023034468975130713879684267621820794482316909718143683194745816157906436741223149023932770864738448101013397420979124402507512566387526737339298041815026969115902603926855154779061340002564698312254383578236764445972654265787802393344981051927529364998584163338914474356905153649460156295670821239537924245938442352775045543473643035159665964142298781817547302639017415581631532387666008535294067526530393687326613871674149640445534483467732862116248874228872026844906530438537745813074002821504308930798084341488165476980113986388023159750379178547777932933862911302310096737236578371306774112449502494537973035082296793771773668750824606832480051235867368027331684093376674521741389162031995073267914412079495023362466204343977436293899276497139480946270014
def lY_x1_4_1_0 : List (V × ℤ) := dec7 24 28 6152836827445850584848624501287206052031795456838356115410308668404928348704049036619187785126777930189581953430936889300622708446948917659788073331163968952058951165658421968066400960460537801168920511
def lY_x1_4_1_1 : List (V × ℤ) := dec7 24 20 977154875642386955834854898245305370782342885890854072449586158419212520693922983292688059981575058556129740817353629042585975216243347567943744
def lY_x1_4_1_2 : List (V × ℤ) := dec7 24 28 6152987497493787575440238301438207189878613749700622582335390296837334612694024689802118805696688726102965746919783269526397798725886014811419126749743563516994845571417512535932492978231961644228943937
def lP_x1_5_0 : List (V × ℤ) := dec7 24 40 3060023655842564412736561093263235451951060375479121653313482063246613017169510258811336564705721948353049838631792292531666143641008006112003915381051974527471463077949289536338875933829248630201726085207615410281085963617850277090930570768963519346924354216950361050956493274995470901183
def lY_x1_5_0_0 : List (V × ℤ) := dec7 24 4 24799013214445332474937483329
def lY_x1_5_0_1 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009
def lY_x1_5_0_2 : List (V × ℤ) := dec7 24 4 24799622399757932933329985730
def lP_x1_5_1 : List (V × ℤ) := dec7 24 102 26285577715620031207385050188416079295749028129301716995987138489980182055459504980466419325174196503289753221633944163303465760939369634947247114656832086852961211288237164568707868537769103122697678610846186555146195003370091796316995163597926534738311479169341769321789758559403728056111969283545844436517144337609138979081881234945177778519257566385777397318154657603186621195403477342195836278859364939266265270164210095173795586968901251222250540247092251559807450076285362175077730602113549929771627520504231167813689174256821057819421478017317501145940236090902760019868598147002527578585712503667395130068102596504557242758740253932141868585794703135695980340660277090227721650339503461374838054488307174403850826782769331298110
def lY_x1_5_1_0 : List (V × ℤ) := dec7 24 30 1731869602709787343115210938359012386189465081561305974427077895468776704996670459816375214515489633794754014561927064439689816629944201519415976436853437922812080924759006910834020854395432652810954414630532495187903
def lY_x1_5_1_1 : List (V × ℤ) := dec7 24 22 275902745521313596948121020402180509431735637490272555833836799576330872222089532720102100012244976392443357911071612795705938285670547069289790432966387703872
def lY_x1_5_1_2 : List (V × ℤ) := dec7 24 26 21859802847834642049350287256850603476289811587541289225184804133575682639479785590891605493482152925630090355377456746433577611653764100503351483037302289091579491161367681164427173830721
def lQ_hh_x1 : List (V × ℤ) := dec7 25 10 170083406845381632308043430118527097087809586818093100225211520053165432896

set_option maxRecDepth 100000 in
theorem hh_x1 : (toL (lh_x1) : L F2) = toL (List.flatten [lhc_x1_0, lhc_x1_1, lhc_x1_2]) :=
  mod2_of_kron _ _ lQ_hh_x1 (0,0,0) (4,4,0) 5 5 (2 ^ 7) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_0_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_x1_0_0 : (toL (lmul (lGr 1 0) lB_x1_0) : L F2) = toL (lP_x1_0_0) :=
  mod2_of_kron _ _ lQ_sa_x1_0_0 (-2,-2,-2) (6,5,2) 9 8 (2 ^ 9) (by norm_num) 162 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_0_0_0 : List (V × ℤ) := dec7 24 8 1970862340822442968712946350361977386792895250104732082240

set_option maxRecDepth 100000 in
theorem sb_x1_0_0_0 : (toL (strideL (lmul lP_x1_0_0 lhc_x1_0)) : L F2) = toL (lY_x1_0_0_0) :=
  mod2_of_kron _ _ lQ_sb_x1_0_0_0 (-1,-1,-1) (4,3,1) 6 5 (2 ^ 8) (by norm_num) 36 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_0_0_1 : List (V × ℤ) := dec7 24 9 33066392944463389189777814035881873750196328706214667665292648513

set_option maxRecDepth 100000 in
theorem sb_x1_0_0_1 : (toL (strideL (lmul lP_x1_0_0 lhc_x1_1)) : L F2) = toL (lY_x1_0_0_1) :=
  mod2_of_kron _ _ lQ_sb_x1_0_0_1 (0,0,-1) (4,3,1) 5 4 (2 ^ 8) (by norm_num) 19 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_0_0_2 : List (V × ℤ) := dec7 24 10 554762016666497045611814901770846493260598864199179859349692263403888833

set_option maxRecDepth 100000 in
theorem sb_x1_0_0_2 : (toL (strideL (lmul lP_x1_0_0 lhc_x1_2)) : L F2) = toL (lY_x1_0_0_2) :=
  mod2_of_kron _ _ lQ_sb_x1_0_0_2 (0,0,-1) (5,4,1) 6 5 (2 ^ 8) (by norm_num) 28 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_0_0 : List (V × ℤ) := dec7 24 21 16445085139329076594702204487869991567643681931999035007434742129810646657083002445852261152378619923764621434198494058359449040924396074810987917615168

set_option maxRecDepth 100000 in
theorem sc_x1_0_0 : (toL (List.flatten [lY_x1_0_0_0, lY_x1_0_0_1, lY_x1_0_0_2]) : L F2) = toL (List.flatten [lB_x1_1]) :=
  mod2_of_kron _ _ lQ_sc_x1_0_0 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 9) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_0_1 : List (V × ℤ) := dec7 26 336 4961638552132191943307220672149564244168051944728582533914867107373772322190498914717415410550938607241957385292067849034750502621081452762200868060031274202085785611690824810678555204090513635130157361765412568990474086206329202023361324065120496457498637099994198829236057197530379855547038074540794699246733171724972645044242287411990090920634950853454968021824791200630861084340947139554331680968484162461058062095203022629023525916928569275329451328514247591885718872729518461829132047050214229628167035499052292691736104398518054064951913835902729662014223736962567367805853530770234615794331038852999634199978607794555469770642738201784046022843610261496410550852718080630364649953750539104635216585173695752870069159446494743982613859858655292183827298733918155142615519504125488872879112049980186729461414555805085501899501491404104561662629894873326416161276261926435296887231418413671427283917112116835173473641702388528596326993894888972337608407550696675837678639944174233958602188175312741373465865914412940433478732264167549641989933193933627268279774595236591479951086711619314559056994402145473733442789648362241401747260348461390546200785704518104105833989716720769959968838679436477903325577786076318987117298439225586573863395277839432983968192821724612083245132743921555079667219855290109077945337087795634697967645296134607235007866421810501407795756947870709250508859349303786063292530984528375339857866762033249310504019450842366439621343804148952316462024412513379091320626710973837721010306010233648709961621567611304086590938918905612164346318924444115641599878584335903826686962434783279759260611673404323747633049888221234900789511275040579671235674665182529881409065329568928003013809947842424322487571607820829441610333685568093840716607115780725483286295325815194516447499713800591385328746469049749060820338198237175704789261667966776631150213434878301177448985936711680623013255651593699979323950729952605648212825601323798543515407017883156015213208795955753821176372600493878336405270882966010838898637572978050695523046100617926547550902127894493571390312009095905392390018584717983055243308916167618850720474693133603591626385871954847206718983674608937636362907404268980199290914343768385143271684241602238452325069227141723924134329202000005549335903117677408773824458019534705697085412657476416179448718237782825947948021624411922122307550823812221430703756818755084870586955773062098184530258415573776576721760824823191983989515922311824787919824734847086337996554136921554246450242727296910252724942301726734675474230591913075640487191633654002177527240861792117202719719531501291822781

set_option maxRecDepth 100000 in
theorem sa_x1_0_1 : (toL (lmul (lGr 1 1) lB_x1_0) : L F2) = toL (lP_x1_0_1) :=
  mod2_of_kron _ _ lQ_sa_x1_0_1 (-3,-3,-3) (7,6,3) 11 10 (2 ^ 13) (by norm_num) 364 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_0_1_0 : List (V × ℤ) := dec7 24 22 275902693147060748837297660737089293122291808171469886386116083922347219725020749310177818122333534832752462775384761793772582054801412647175605914831246319552

set_option maxRecDepth 100000 in
theorem sb_x1_0_1_0 : (toL (strideL (lmul lP_x1_0_1 lhc_x1_0)) : L F2) = toL (lY_x1_0_1_0) :=
  mod2_of_kron _ _ lQ_sb_x1_0_1_0 (-1,-1,-1) (4,3,1) 6 5 (2 ^ 9) (by norm_num) 37 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_0_1_1 : List (V × ℤ) := dec7 24 19 58423270407329299134931044064500329735793692824769135823209825646702963583267635564933344817700999773731465774323443359276434765768548416

set_option maxRecDepth 100000 in
theorem sb_x1_0_1_1 : (toL (strideL (lmul lP_x1_0_1 lhc_x1_1)) : L F2) = toL (lY_x1_0_1_1) :=
  mod2_of_kron _ _ lQ_sb_x1_0_1_1 (0,-1,-1) (5,4,1) 6 6 (2 ^ 9) (by norm_num) 42 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_0_1_2 : List (V × ℤ) := dec7 24 24 77661605851342677332884278066982080285022397312418244104896003022559424985941219400829261488670995382107980507436345956414305116486117439589570055984578754841827056475430977

set_option maxRecDepth 100000 in
theorem sb_x1_0_1_2 : (toL (strideL (lmul lP_x1_0_1 lhc_x1_2)) : L F2) = toL (lY_x1_0_1_2) :=
  mod2_of_kron _ _ lQ_sb_x1_0_1_2 (0,0,-1) (5,5,1) 6 6 (2 ^ 9) (by norm_num) 35 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_0_1 : List (V × ℤ) := dec7 24 26 21859802847834642049350287256850616831723888259768843689546931453463498863591077125358933494453054625652073397648310989974707550850409437074098483025550865350202091324689482484910161649856

set_option maxRecDepth 100000 in
theorem sc_x1_0_1 : (toL (List.flatten [lY_x1_0_1_0, lY_x1_0_1_1, lY_x1_0_1_2]) : L F2) = toL (List.flatten [lB_x1_2]) :=
  mod2_of_kron _ _ lQ_sc_x1_0_1 (-1,-1,-1) (5,5,1) 7 7 (2 ^ 9) (by norm_num) 57 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_1_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_x1_1_0 : (toL (lmul (lGr 1 0) lB_x1_1) : L F2) = toL (lP_x1_1_0) :=
  mod2_of_kron _ _ lQ_sa_x1_1_0 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 8) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_1_0_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_1_0_0 : (toL (strideL (lmul lP_x1_1_0 lhc_x1_0)) : L F2) = toL (lY_x1_1_0_0) :=
  mod2_of_kron _ _ lQ_sb_x1_1_0_0 (0,0,0) (3,2,0) 4 3 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_1_0_1 : List (V × ℤ) := dec7 24 1 5251396

set_option maxRecDepth 100000 in
theorem sb_x1_1_0_1 : (toL (strideL (lmul lP_x1_1_0 lhc_x1_1)) : L F2) = toL (lY_x1_1_0_1) :=
  mod2_of_kron _ _ lQ_sb_x1_1_0_1 (0,0,0) (4,3,0) 5 4 (2 ^ 6) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_1_0_2 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_1_0_2 : (toL (strideL (lmul lP_x1_1_0 lhc_x1_2)) : L F2) = toL (lY_x1_1_0_2) :=
  mod2_of_kron _ _ lQ_sb_x1_1_0_2 (0,0,0) (4,3,0) 5 4 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_1_0 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009

set_option maxRecDepth 100000 in
theorem sc_x1_1_0 : (toL (List.flatten [lY_x1_1_0_0, lY_x1_1_0_1, lY_x1_1_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_x1_1_0 (0,0,0) (4,3,0) 5 4 (2 ^ 7) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_1_1 : List (V × ℤ) := dec7 26 142 1984374153814531317734356141682724036072547589300143217992222345468791375909962797520235510388687671005560640978881104198791757572763868203033239103443319711177569653296790929348364170868572145236577368152748746145546498729512240661277747264745219947231603341787001591490142231995274102098471186220765289276908896551976431377958718704191165776731180685689196315660659687421087404577004069161081111589594316903150773025885944701186967894462391440948166169788271200748124056257637688681395054670035942335053998569782774412534008830262995893238867536284014035941023444039014744019531704563329780920220870342266644595753807704146226067735501839255705977487533592460465909741272652334017204217947140936962706575896278464396115391220102035660693718558987300440200494088975598422512901425371569620631035996096770755708576200951413987208462942134770279203743509125528612354681726476305784978735220963500939811404776108060825850368451306576255743242789131973338103250516494310536224272954554191246990452893989566451934947540825705328294646683501156996176255343494748966245035529832738381659019630940568048511552343498686

set_option maxRecDepth 100000 in
theorem sa_x1_1_1 : (toL (lmul (lGr 1 1) lB_x1_1) : L F2) = toL (lP_x1_1_1) :=
  mod2_of_kron _ _ lQ_sa_x1_1_1 (-2,-2,-2) (6,5,2) 9 8 (2 ^ 12) (by norm_num) 163 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_1_1_0 : List (V × ℤ) := dec7 24 12 155665928912995657658904958641276964670210543837462837457080309193995216640440634695744

set_option maxRecDepth 100000 in
theorem sb_x1_1_1_0 : (toL (strideL (lmul lP_x1_1_1 lhc_x1_0)) : L F2) = toL (lY_x1_1_1_0) :=
  mod2_of_kron _ _ lQ_sb_x1_1_1_0 (-1,-1,-1) (4,3,1) 6 5 (2 ^ 8) (by norm_num) 36 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_1_1_1 : List (V × ℤ) := dec7 24 13 2619789553960704434036094786537060022320703842916826832164827407046232665246029852811241447489

set_option maxRecDepth 100000 in
theorem sb_x1_1_1_1 : (toL (strideL (lmul lP_x1_1_1 lhc_x1_1)) : L F2) = toL (lY_x1_1_1_1) :=
  mod2_of_kron _ _ lQ_sb_x1_1_1_1 (0,0,-1) (4,3,1) 5 4 (2 ^ 8) (by norm_num) 19 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_1_1_2 : List (V × ℤ) := dec7 24 15 735147540988861917583460231882279333440780230866189519065520453850843931098506207482422155217055682200068289

set_option maxRecDepth 100000 in
theorem sb_x1_1_1_2 : (toL (strideL (lmul lP_x1_1_1 lhc_x1_2)) : L F2) = toL (lY_x1_1_1_2) :=
  mod2_of_kron _ _ lQ_sb_x1_1_1_2 (0,0,-1) (5,4,1) 6 5 (2 ^ 8) (by norm_num) 28 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_1_1 : List (V × ℤ) := dec7 24 21 16445085139352893646019922934460157372688856926872828600599063637617949290598893502108897443804436581220850002684721654725658745691938134644460532801600

set_option maxRecDepth 100000 in
theorem sc_x1_1_1 : (toL (List.flatten [lY_x1_1_1_0, lY_x1_1_1_1, lY_x1_1_1_2]) : L F2) = toL (List.flatten [lB_x1_3]) :=
  mod2_of_kron _ _ lQ_sc_x1_1_1 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 9) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_2_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_x1_2_0 : (toL (lmul (lGr 1 0) lB_x1_2) : L F2) = toL (lP_x1_2_0) :=
  mod2_of_kron _ _ lQ_sa_x1_2_0 (-1,-1,-1) (5,5,1) 7 7 (2 ^ 8) (by norm_num) 57 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_2_0_0 : List (V × ℤ) := dec7 24 2 88103793467714

set_option maxRecDepth 100000 in
theorem sb_x1_2_0_0 : (toL (strideL (lmul lP_x1_2_0 lhc_x1_0)) : L F2) = toL (lY_x1_2_0_0) :=
  mod2_of_kron _ _ lQ_sb_x1_2_0_0 (0,0,0) (3,3,0) 4 4 (2 ^ 6) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_2_0_1 : List (V × ℤ) := dec7 24 3 1478172402224267796674

set_option maxRecDepth 100000 in
theorem sb_x1_2_0_1 : (toL (strideL (lmul lP_x1_2_0 lhc_x1_1)) : L F2) = toL (lY_x1_2_0_1) :=
  mod2_of_kron _ _ lQ_sb_x1_2_0_1 (0,0,0) (4,3,0) 5 4 (2 ^ 6) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_2_0_2 : List (V × ℤ) := dec7 24 2 88108105212356

set_option maxRecDepth 100000 in
theorem sb_x1_2_0_2 : (toL (strideL (lmul lP_x1_2_0 lhc_x1_2)) : L F2) = toL (lY_x1_2_0_2) :=
  mod2_of_kron _ _ lQ_sb_x1_2_0_2 (0,0,0) (4,4,0) 5 5 (2 ^ 6) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_2_0 : List (V × ℤ) := dec7 24 9 32964352378605426606381578396629024306574521826420514682865459265

set_option maxRecDepth 100000 in
theorem sc_x1_2_0 : (toL (List.flatten [lY_x1_2_0_0, lY_x1_2_0_1, lY_x1_2_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_x1_2_0 (0,0,0) (4,3,0) 5 4 (2 ^ 7) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_2_1 : List (V × ℤ) := dec7 26 155 1111149891148649666335252536477163612631718041256142773793921988836405476145694282565732522236839286631958833897587760248888966006227875254345769903366253198698306229072396058332120720677390793365722034821754231804546576282140644962775342413855749141936128593030673390539239020658022849472088124885061824945825239631956466376510222377450068882190287632738685186733142797695943806132721403759562753524361576549129279811790001408324612976099960784403874419020244951805807195933817326071386939386201071571781793448360522476229637308950986282906130801442838244603788397202818293578008242077666742832206298227381327517740032719024969476863184511839118443353697860576759125366830543791160000431833563088381021898830141180886935800757272375784452599156884161473576260517600726986945243505879422092976682937106254315139307501730872584124730826421213403807217153595858428466934707926748371897795672568236980729400194119463479904086720105154777269126270688818838740438941274024245011696242659775318798807562888803374613981011811828544033386783224479522092294858417605268137713711518922006573184305789456503454333291511421482330546623270611908740147286555783954849000918207630210250248342028108308385444446347494473688145726

set_option maxRecDepth 100000 in
theorem sa_x1_2_1 : (toL (lmul (lGr 1 1) lB_x1_2) : L F2) = toL (lP_x1_2_1) :=
  mod2_of_kron _ _ lQ_sa_x1_2_1 (-2,-2,-2) (6,6,2) 9 9 (2 ^ 12) (by norm_num) 182 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_2_1_0 : List (V × ℤ) := dec7 24 15 737423121646914566724546648028012179899560925883690524682858450589236675450600094256590920805469711733088320

set_option maxRecDepth 100000 in
theorem sb_x1_2_1_0 : (toL (strideL (lmul lP_x1_2_1 lhc_x1_0)) : L F2) = toL (lY_x1_2_1_0) :=
  mod2_of_kron _ _ lQ_sb_x1_2_1_0 (-1,-1,-1) (4,3,1) 6 5 (2 ^ 9) (by norm_num) 37 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_2_1_1 : List (V × ℤ) := dec7 24 11 9278640319775256757371689528646060748577123654046340212800292668349263356354626

set_option maxRecDepth 100000 in
theorem sb_x1_2_1_1 : (toL (strideL (lmul lP_x1_2_1 lhc_x1_1)) : L F2) = toL (lY_x1_2_1_1) :=
  mod2_of_kron _ _ lQ_sb_x1_2_1_1 (0,0,-1) (4,4,1) 5 5 (2 ^ 8) (by norm_num) 25 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_2_1_2 : List (V × ℤ) := dec7 24 22 275909501799931000171934433795335565833499840121608128811949432022407947284045999340655558634456598541952980204401888660718423268275151253029562703669659427009

set_option maxRecDepth 100000 in
theorem sb_x1_2_1_2 : (toL (strideL (lmul lP_x1_2_1 lhc_x1_2)) : L F2) = toL (lY_x1_2_1_2) :=
  mod2_of_kron _ _ lQ_sb_x1_2_1_2 (0,0,-1) (5,5,1) 6 6 (2 ^ 9) (by norm_num) 35 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_2_1 : List (V × ℤ) := dec7 24 28 6152986330631707966515804389822267889306227941941275171409408829437516185108214397695956003581426948942780140507999867436205800870533889082715824881503208044996133554217501911706333183171043278625710144

set_option maxRecDepth 100000 in
theorem sc_x1_2_1 : (toL (List.flatten [lY_x1_2_1_0, lY_x1_2_1_1, lY_x1_2_1_2]) : L F2) = toL (List.flatten [lB_x1_2]) :=
  mod2_of_kron _ _ lQ_sc_x1_2_1 (-1,-1,-1) (5,5,1) 7 7 (2 ^ 9) (by norm_num) 57 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_3_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_x1_3_0 : (toL (lmul (lGr 1 0) lB_x1_3) : L F2) = toL (lP_x1_3_0) :=
  mod2_of_kron _ _ lQ_sa_x1_3_0 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 8) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_3_0_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_3_0_0 : (toL (strideL (lmul lP_x1_3_0 lhc_x1_0)) : L F2) = toL (lY_x1_3_0_0) :=
  mod2_of_kron _ _ lQ_sb_x1_3_0_0 (0,0,0) (3,2,0) 4 3 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_3_0_1 : List (V × ℤ) := dec7 24 1 5251396

set_option maxRecDepth 100000 in
theorem sb_x1_3_0_1 : (toL (strideL (lmul lP_x1_3_0 lhc_x1_1)) : L F2) = toL (lY_x1_3_0_1) :=
  mod2_of_kron _ _ lQ_sb_x1_3_0_1 (0,0,0) (4,3,0) 5 4 (2 ^ 6) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_3_0_2 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_3_0_2 : (toL (strideL (lmul lP_x1_3_0 lhc_x1_2)) : L F2) = toL (lY_x1_3_0_2) :=
  mod2_of_kron _ _ lQ_sb_x1_3_0_2 (0,0,0) (4,3,0) 5 4 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_3_0 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009

set_option maxRecDepth 100000 in
theorem sc_x1_3_0 : (toL (List.flatten [lY_x1_3_0_0, lY_x1_3_0_1, lY_x1_3_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_x1_3_0 (0,0,0) (4,3,0) 5 4 (2 ^ 7) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_3_1 : List (V × ℤ) := dec7 26 136 21724222299891883411561247793852008738436550695097100752044612114341434314205447493282821414171293002652917750406280173963014422628210855324797945283453510321155894692593074399934797201630856002663389112297561043135981466561058880261683047905294090285322812218092594188235321127351492123927049054235810245314592489677520487265522694904937072306007539577754893135145574857535297543953842325723414056015795683080880258037488656072185322187269909761957926445340478201948059419324834569208952639215133737229644703107441025516607849740201403019126692718594226365623032646591237127301083385101901530456205523709212100941866233182805803174523014482456337029856044296177437237176552459790652295981346090890166135140384678785935881622584861680684946011822163055971395309970948994008304774874426465594053822501554011558183638816041828162394761064936035043052942347381226041254123950038767283622913987038422589898449588639916008156723502790584068213616370140241617942530764521970256873452067133559298668191744787797152025201971950770975499352998716395253974543761015821033406

set_option maxRecDepth 100000 in
theorem sa_x1_3_1 : (toL (lmul (lGr 1 1) lB_x1_3) : L F2) = toL (lP_x1_3_1) :=
  mod2_of_kron _ _ lQ_sa_x1_3_1 (-2,-2,-2) (6,5,2) 9 8 (2 ^ 12) (by norm_num) 163 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_3_1_0 : List (V × ℤ) := dec7 24 12 156151596107330225767033994356731964561664219955670038522959080557022420923820603859008

set_option maxRecDepth 100000 in
theorem sb_x1_3_1_0 : (toL (strideL (lmul lP_x1_3_1 lhc_x1_0)) : L F2) = toL (lY_x1_3_1_0) :=
  mod2_of_kron _ _ lQ_sb_x1_3_1_0 (-1,-1,-1) (4,3,1) 6 5 (2 ^ 8) (by norm_num) 36 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_3_1_1 : List (V × ℤ) := dec7 24 12 156151625750106837394004749449322394511071105397741339552617760888816249025594037100609

set_option maxRecDepth 100000 in
theorem sb_x1_3_1_1 : (toL (strideL (lmul lP_x1_3_1 lhc_x1_1)) : L F2) = toL (lY_x1_3_1_1) :=
  mod2_of_kron _ _ lQ_sb_x1_3_1_1 (0,0,-1) (4,3,1) 5 4 (2 ^ 8) (by norm_num) 19 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_3_1_2 : List (V × ℤ) := dec7 24 14 43954911208505629460614257208917420959683231994563278905465299158348607319374692023061964811211366593

set_option maxRecDepth 100000 in
theorem sb_x1_3_1_2 : (toL (strideL (lmul lP_x1_3_1 lhc_x1_2)) : L F2) = toL (lY_x1_3_1_2) :=
  mod2_of_kron _ _ lQ_sb_x1_3_1_2 (0,0,-1) (5,4,1) 6 5 (2 ^ 8) (by norm_num) 28 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_3_1 : List (V × ℤ) := dec7 24 21 16445085139352893647439540648590356673740520683232899819712477764646026564569592069306305917641839611218587852350234558281652780432412021423045656715328

set_option maxRecDepth 100000 in
theorem sc_x1_3_1 : (toL (List.flatten [lY_x1_3_1_0, lY_x1_3_1_1, lY_x1_3_1_2]) : L F2) = toL (List.flatten [lB_x1_4]) :=
  mod2_of_kron _ _ lQ_sc_x1_3_1 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 9) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_4_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_x1_4_0 : (toL (lmul (lGr 1 0) lB_x1_4) : L F2) = toL (lP_x1_4_0) :=
  mod2_of_kron _ _ lQ_sa_x1_4_0 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 8) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_4_0_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_4_0_0 : (toL (strideL (lmul lP_x1_4_0 lhc_x1_0)) : L F2) = toL (lY_x1_4_0_0) :=
  mod2_of_kron _ _ lQ_sb_x1_4_0_0 (0,0,0) (3,2,0) 4 3 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_4_0_1 : List (V × ℤ) := dec7 24 1 5251396

set_option maxRecDepth 100000 in
theorem sb_x1_4_0_1 : (toL (strideL (lmul lP_x1_4_0 lhc_x1_1)) : L F2) = toL (lY_x1_4_0_1) :=
  mod2_of_kron _ _ lQ_sb_x1_4_0_1 (0,0,0) (4,3,0) 5 4 (2 ^ 6) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_4_0_2 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_4_0_2 : (toL (strideL (lmul lP_x1_4_0 lhc_x1_2)) : L F2) = toL (lY_x1_4_0_2) :=
  mod2_of_kron _ _ lQ_sb_x1_4_0_2 (0,0,0) (4,3,0) 5 4 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_4_0 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009

set_option maxRecDepth 100000 in
theorem sc_x1_4_0 : (toL (List.flatten [lY_x1_4_0_0, lY_x1_4_0_1, lY_x1_4_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_x1_4_0 (0,0,0) (4,3,0) 5 4 (2 ^ 7) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_4_1 : List (V × ℤ) := dec7 26 132 1071086854294700133866470795915303376337556378251977016499870414730949224811322661610688992619688649126863128192747047417115013878229849712012788662621319094424232117314659048524665163300071862876788321460027461734126767297854636314092013798298097217824693196943167891053736061292388591423023673398794106702576716302697166316316875244360518379431455660846955136396383368766594058392993628976499777572762228795800320833493871140120589760255737981568811850162679011309707307103558258670864162106822315793100720978325663381969753288660470173657736560642478820258375609276903892467263915387081765334970044869304991677717783858488213647754009846513358342149077139192965526231442843893790662060152848260570319066858384898761228509657182595117768714976250988300542759157751677445250973077735361315070308491677109044759564834847233778592276223411270341920356706044759290653210145581415331040330306973272872283422269640519448162942448327977105089868141856870646650940381672428853409526837751095231315566859063404606523391877347045836164423614

set_option maxRecDepth 100000 in
theorem sa_x1_4_1 : (toL (lmul (lGr 1 1) lB_x1_4) : L F2) = toL (lP_x1_4_1) :=
  mod2_of_kron _ _ lQ_sa_x1_4_1 (-2,-2,-2) (6,5,2) 9 8 (2 ^ 12) (by norm_num) 163 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_4_1_0 : List (V × ℤ) := dec7 24 13 2611640913213973355605502814595770152084278986328058639090783132727304275300673399351367688256

set_option maxRecDepth 100000 in
theorem sb_x1_4_1_0 : (toL (strideL (lmul lP_x1_4_1 lhc_x1_0)) : L F2) = toL (lY_x1_4_1_0) :=
  mod2_of_kron _ _ lQ_sb_x1_4_1_0 (-1,-1,-1) (4,3,1) 6 5 (2 ^ 8) (by norm_num) 36 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_4_1_1 : List (V × ℤ) := dec7 24 14 43953843223008497672928629372439446462577615972886615545575623668604960699088438690165984302017273921

set_option maxRecDepth 100000 in
theorem sb_x1_4_1_1 : (toL (strideL (lmul lP_x1_4_1 lhc_x1_1)) : L F2) = toL (lY_x1_4_1_1) :=
  mod2_of_kron _ _ lQ_sb_x1_4_1_1 (0,0,-1) (4,3,1) 5 4 (2 ^ 8) (by norm_num) 19 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_4_1_2 : List (V × ℤ) := dec7 24 13 2611768724807681670027151568128968980320721836340375610047819089643990717596351815549935673537

set_option maxRecDepth 100000 in
theorem sb_x1_4_1_2 : (toL (strideL (lmul lP_x1_4_1 lhc_x1_2)) : L F2) = toL (lY_x1_4_1_2) :=
  mod2_of_kron _ _ lQ_sb_x1_4_1_2 (0,0,-1) (5,4,1) 6 5 (2 ^ 8) (by norm_num) 28 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_4_1 : List (V × ℤ) := dec7 24 18 3482382233358494476227675644828174908702089127986564165363101641402215771907600029177088817769415135127117529360588596323697041472

set_option maxRecDepth 100000 in
theorem sc_x1_4_1 : (toL (List.flatten [lY_x1_4_1_0, lY_x1_4_1_1, lY_x1_4_1_2]) : L F2) = toL (List.flatten [lB_x1_5]) :=
  mod2_of_kron _ _ lQ_sc_x1_4_1 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 9) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_5_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sa_x1_5_0 : (toL (lmul (lGr 1 0) lB_x1_5) : L F2) = toL (lP_x1_5_0) :=
  mod2_of_kron _ _ lQ_sa_x1_5_0 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 8) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_5_0_0 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_5_0_0 : (toL (strideL (lmul lP_x1_5_0 lhc_x1_0)) : L F2) = toL (lY_x1_5_0_0) :=
  mod2_of_kron _ _ lQ_sb_x1_5_0_0 (0,0,0) (3,2,0) 4 3 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_5_0_1 : List (V × ℤ) := dec7 24 1 5251396

set_option maxRecDepth 100000 in
theorem sb_x1_5_0_1 : (toL (strideL (lmul lP_x1_5_0 lhc_x1_1)) : L F2) = toL (lY_x1_5_0_1) :=
  mod2_of_kron _ _ lQ_sb_x1_5_0_1 (0,0,0) (4,3,0) 5 4 (2 ^ 6) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_5_0_2 : List (V × ℤ) := []

set_option maxRecDepth 100000 in
theorem sb_x1_5_0_2 : (toL (strideL (lmul lP_x1_5_0 lhc_x1_2)) : L F2) = toL (lY_x1_5_0_2) :=
  mod2_of_kron _ _ lQ_sb_x1_5_0_2 (0,0,0) (4,3,0) 5 4 (2 ^ 5) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_5_0 : List (V × ℤ) := dec7 24 8 1964828513780411657378672678881510659798337321344410067009

set_option maxRecDepth 100000 in
theorem sc_x1_5_0 : (toL (List.flatten [lY_x1_5_0_0, lY_x1_5_0_1, lY_x1_5_0_2]) : L F2) = toL (List.flatten []) :=
  mod2_of_kron _ _ lQ_sc_x1_5_0 (0,0,0) (4,3,0) 5 4 (2 ^ 7) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sa_x1_5_1 : List (V × ℤ) := dec7 26 140 440619575007190915124501127505035399616894495733486362796731926723968360018233257016733544742680050616464137027286420623326119713731781699391925239047975077520824900855652829161312001311441977759871831884214360560496920302707874425982626054824214640524331911940565567299129408292027719939929657651253543506292739391119787672596034468037946717641253748160472637482716784674541847604167377656876770236341594434119037097974374708820191143047436464065365319213419488196427518509722559506246246872212464104115790837079739370276646139929640140976417575521376673302651712571795937934687884810148841529905494118779052887672223552111316667565277049552651867218841731716589034438109192463808086986642278215092286191882279976731206671970224191237266637563732935433217082856936888896092669117029437485816517638432477901625865298164796157576790845303135800407225722916541802184241144708050676180951530881938624750722078342490838925057646758454315097883159902799570964592812130756514938358378684405409175630115936730900495347365649453973834268569100165562082012929797925995259352960783215674157943972909014974

set_option maxRecDepth 100000 in
theorem sa_x1_5_1 : (toL (lmul (lGr 1 1) lB_x1_5) : L F2) = toL (lP_x1_5_1) :=
  mod2_of_kron _ _ lQ_sa_x1_5_1 (-2,-2,-2) (6,5,2) 9 8 (2 ^ 12) (by norm_num) 163 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_5_1_0 : List (V × ℤ) := dec7 24 12 156151596107330225767033994356731964561664219955670038522959080557022420923820603859008

set_option maxRecDepth 100000 in
theorem sb_x1_5_1_0 : (toL (strideL (lmul lP_x1_5_1 lhc_x1_0)) : L F2) = toL (lY_x1_5_1_0) :=
  mod2_of_kron _ _ lQ_sb_x1_5_1_0 (-1,-1,-1) (4,3,1) 6 5 (2 ^ 8) (by norm_num) 36 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_5_1_1 : List (V × ℤ) := dec7 24 13 2611641410544798316204716298286463634419860865715642898901851170205660623318884652384917643329

set_option maxRecDepth 100000 in
theorem sb_x1_5_1_1 : (toL (strideL (lmul lP_x1_5_1 lhc_x1_1)) : L F2) = toL (lY_x1_5_1_1) :=
  mod2_of_kron _ _ lQ_sb_x1_5_1_1 (0,0,-1) (4,3,1) 5 4 (2 ^ 8) (by norm_num) 19 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sb_x1_5_1_2 : List (V × ℤ) := dec7 24 14 43954911208505629460614257208917420959683231994563278905465299158348607319374692023061964811211366593

set_option maxRecDepth 100000 in
theorem sb_x1_5_1_2 : (toL (strideL (lmul lP_x1_5_1 lhc_x1_2)) : L F2) = toL (lY_x1_5_1_2) :=
  mod2_of_kron _ _ lQ_sb_x1_5_1_2 (0,0,-1) (5,4,1) 6 5 (2 ^ 8) (by norm_num) 28 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_sc_x1_5_1 : List (V × ℤ) := dec7 24 21 16445085139352893647439540648590356673740520683232899819712477764646026564569592069306305917641839611218587852350234558281652780432412021423045656715328

set_option maxRecDepth 100000 in
theorem sc_x1_5_1 : (toL (List.flatten [lY_x1_5_1_0, lY_x1_5_1_1, lY_x1_5_1_2]) : L F2) = toL (List.flatten [lB_x1_4]) :=
  mod2_of_kron _ _ lQ_sc_x1_5_1 (-1,-1,-1) (5,4,1) 7 6 (2 ^ 9) (by norm_num) 49 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_wc_x1 : List (V × ℤ) := dec7 31 191 3716299927189782622964187255063549373765711019181542880061554531913943468316891947959883146122421147928032048469929374617892408136872152703101715206085095801752014770390128152649361964554341927194668243662239761719009760757630094087294717378213727606502644194167098392420368566239357180587712778583061872783903864339215327954153555174565470854554089963085861015567228385406446193699806017184817124139266572395504169725534974335337085843924856505753219298990060431211243557503348020528088411960564403869147020818728347927820069684150745291575080655859391692462511950301536399143127152121477457229227670730314777968854809017615589946545731505937581203779683235157552325391853541610295892283140623681188610839573069868602795530847929413776170557013747667949084165846996644977324885702344125097926947410061570325966960629896535803672549349167280205903317367464751258510655857153899118902233939202345952121624707471848447408601641046111007572401731916767758999001836798248740974833147348642343258627801454800119993480990052987703114654377919323693541935781676288573245179902653594794687679688779087347488264984673868186525045557112090799552530197824192755697297073555340126919405768034147955980281282622888882147690867799188883823658382048284327705744204721582222448353456673768698287661300765194986099340395143157863709389963115170195452897286207563360206620639615918306597365731829558020164958116454646802747755403151530794122755279886425034619181619290146040721517192546423212759911250940821851553063089891037766006478023955034849003739729756281650270780602123543850928579310967161740287290633211665876581084214957582082910622268532200054876435517895133519937677911274044231883138053623789778176783471983076835913304736290887624241566643418675997018486773906163096621364968959221566

set_option maxRecDepth 100000 in
theorem wc_x1 : (toL ((lmul (thl px (lG 1)) lR1_x1 ++ lmul (thl py (lG 1)) lR2_x1 ++ lmul (thl pz (lG 1)) lR3_x1)) : L F2) = toL (List.flatten [lB_x1_0]) :=
  mod2_of_kron _ _ lQ_wc_x1 (-2,-2,-2) (6,5,2) 9 8 (2 ^ 16) (by norm_num) 164 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lQ_gc_x1 : List (V × ℤ) := dec7 26 10 87064925833941744546376289504113185048474509760609773175864716507230992604605

set_option maxRecDepth 100000 in
theorem gc_x1 : (toL (lmul lh_x1 lgl_x1) : L F2) = toL ((((0,0,0),1) :: lmul [((0,0,0),-1)] (lE1_x1 ++ lE2_x1 ++ lE3_x1))) :=
  mod2_of_kron _ _ lQ_gc_x1 (-4,-5,0) (0,0,0) 5 6 (2 ^ 8) (by norm_num) 29 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem st_x1_0_0 : (toL (strideL (lmul (lmul (lGr 1 0) lB_x1_0) lh_x1)) : L F2) =
    toL (List.flatten [lB_x1_1]) :=
  step_chain3 _ _ _ lP_x1_0_0 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_0_0_0 lY_x1_0_0_1
    lY_x1_0_0_2 _ sa_x1_0_0 hh_x1 sb_x1_0_0_0 sb_x1_0_0_1 sb_x1_0_0_2 sc_x1_0_0
theorem st_x1_0_1 : (toL (strideL (lmul (lmul (lGr 1 1) lB_x1_0) lh_x1)) : L F2) =
    toL (List.flatten [lB_x1_2]) :=
  step_chain3 _ _ _ lP_x1_0_1 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_0_1_0 lY_x1_0_1_1
    lY_x1_0_1_2 _ sa_x1_0_1 hh_x1 sb_x1_0_1_0 sb_x1_0_1_1 sb_x1_0_1_2 sc_x1_0_1
theorem st_x1_1_0 : (toL (strideL (lmul (lmul (lGr 1 0) lB_x1_1) lh_x1)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_x1_1_0 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_1_0_0 lY_x1_1_0_1
    lY_x1_1_0_2 _ sa_x1_1_0 hh_x1 sb_x1_1_0_0 sb_x1_1_0_1 sb_x1_1_0_2 sc_x1_1_0
theorem st_x1_1_1 : (toL (strideL (lmul (lmul (lGr 1 1) lB_x1_1) lh_x1)) : L F2) =
    toL (List.flatten [lB_x1_3]) :=
  step_chain3 _ _ _ lP_x1_1_1 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_1_1_0 lY_x1_1_1_1
    lY_x1_1_1_2 _ sa_x1_1_1 hh_x1 sb_x1_1_1_0 sb_x1_1_1_1 sb_x1_1_1_2 sc_x1_1_1
theorem st_x1_2_0 : (toL (strideL (lmul (lmul (lGr 1 0) lB_x1_2) lh_x1)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_x1_2_0 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_2_0_0 lY_x1_2_0_1
    lY_x1_2_0_2 _ sa_x1_2_0 hh_x1 sb_x1_2_0_0 sb_x1_2_0_1 sb_x1_2_0_2 sc_x1_2_0
theorem st_x1_2_1 : (toL (strideL (lmul (lmul (lGr 1 1) lB_x1_2) lh_x1)) : L F2) =
    toL (List.flatten [lB_x1_2]) :=
  step_chain3 _ _ _ lP_x1_2_1 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_2_1_0 lY_x1_2_1_1
    lY_x1_2_1_2 _ sa_x1_2_1 hh_x1 sb_x1_2_1_0 sb_x1_2_1_1 sb_x1_2_1_2 sc_x1_2_1
theorem st_x1_3_0 : (toL (strideL (lmul (lmul (lGr 1 0) lB_x1_3) lh_x1)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_x1_3_0 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_3_0_0 lY_x1_3_0_1
    lY_x1_3_0_2 _ sa_x1_3_0 hh_x1 sb_x1_3_0_0 sb_x1_3_0_1 sb_x1_3_0_2 sc_x1_3_0
theorem st_x1_3_1 : (toL (strideL (lmul (lmul (lGr 1 1) lB_x1_3) lh_x1)) : L F2) =
    toL (List.flatten [lB_x1_4]) :=
  step_chain3 _ _ _ lP_x1_3_1 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_3_1_0 lY_x1_3_1_1
    lY_x1_3_1_2 _ sa_x1_3_1 hh_x1 sb_x1_3_1_0 sb_x1_3_1_1 sb_x1_3_1_2 sc_x1_3_1
theorem st_x1_4_0 : (toL (strideL (lmul (lmul (lGr 1 0) lB_x1_4) lh_x1)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_x1_4_0 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_4_0_0 lY_x1_4_0_1
    lY_x1_4_0_2 _ sa_x1_4_0 hh_x1 sb_x1_4_0_0 sb_x1_4_0_1 sb_x1_4_0_2 sc_x1_4_0
theorem st_x1_4_1 : (toL (strideL (lmul (lmul (lGr 1 1) lB_x1_4) lh_x1)) : L F2) =
    toL (List.flatten [lB_x1_5]) :=
  step_chain3 _ _ _ lP_x1_4_1 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_4_1_0 lY_x1_4_1_1
    lY_x1_4_1_2 _ sa_x1_4_1 hh_x1 sb_x1_4_1_0 sb_x1_4_1_1 sb_x1_4_1_2 sc_x1_4_1
theorem st_x1_5_0 : (toL (strideL (lmul (lmul (lGr 1 0) lB_x1_5) lh_x1)) : L F2) =
    toL (List.flatten []) :=
  step_chain3 _ _ _ lP_x1_5_0 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_5_0_0 lY_x1_5_0_1
    lY_x1_5_0_2 _ sa_x1_5_0 hh_x1 sb_x1_5_0_0 sb_x1_5_0_1 sb_x1_5_0_2 sc_x1_5_0
theorem st_x1_5_1 : (toL (strideL (lmul (lmul (lGr 1 1) lB_x1_5) lh_x1)) : L F2) =
    toL (List.flatten [lB_x1_4]) :=
  step_chain3 _ _ _ lP_x1_5_1 lhc_x1_0 lhc_x1_1 lhc_x1_2 lY_x1_5_1_0 lY_x1_5_1_1
    lY_x1_5_1_2 _ sa_x1_5_1 hh_x1 sb_x1_5_1_0 sb_x1_5_1_1 sb_x1_5_1_2 sc_x1_5_1
def lBs_x1 : List (List (V × ℤ)) := [lB_x1_0, lB_x1_1, lB_x1_2, lB_x1_3, lB_x1_4, lB_x1_5]

set_option maxRecDepth 200000 in
/-- Row x = 1 at the prime 2, with the extra factor 2. -/
theorem two_x1 : ∀ n r : ℕ, 2 ^ r ∣ n → (2 : ℤ) ^ (r + 1) ∣ ∑ k ∈ Finset.range n,
    ((3 * k + 2 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 1 k :=
  two_adic_row 1 3 2 ⟨0, by norm_num⟩ (by decide) cD_x1 rfl lh_x1 lr_x1 lR1_x1 lR2_x1 lR3_x1
    (4,4,0) (1,1,0) 2 9 11 identZ_x1 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) lBs_x1 (by decide +kernel) (by norm_num)
  (by
    intro lb hlb ρ hρ
    simp only [lBs_x1, List.mem_cons, List.mem_nil_iff, or_false] at hlb
    rcases hlb with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[lB_x1_1], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], st_x1_0_0⟩
      · exact ⟨[lB_x1_2], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], st_x1_0_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_x1_1_0⟩
      · exact ⟨[lB_x1_3], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], st_x1_1_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_x1_2_0⟩
      · exact ⟨[lB_x1_2], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], st_x1_2_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_x1_3_0⟩
      · exact ⟨[lB_x1_4], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], st_x1_3_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_x1_4_0⟩
      · exact ⟨[lB_x1_5], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], st_x1_4_1⟩
    · rcases (show ρ = 0 ∨ ρ = 1 by omega) with rfl | rfl
      · exact ⟨[], by intro c hc; simp at hc, st_x1_5_0⟩
      · exact ⟨[lB_x1_4], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], st_x1_5_1⟩)
    ⟨[lB_x1_0], by intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl <;> simp only [lBs_x1, List.mem_cons, eq_self_iff_true, true_or, or_true], wc_x1⟩
    lgl_x1 lE1_x1 lE2_x1 lE3_x1 12 6 5 3 2 gc_x1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)

end A202750

theorem OMA.solution : OMA.R_oeis_a202750_R1_H3_R1.H3 := by
  unfold OMA.R_oeis_a202750_R1_H3_R1.H3
  exact fun n r _ hn => A202750.two_x1 n r hn
