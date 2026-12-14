import OMAReductions.R_oeis_a202750_R1_H4_R1

-- Step oeis-a202750.R1.H4.R1.H3. Credit: @MK-Henry

/-! Rows x = x1296 of step R1.H4.R1.H3 at the primes not dividing x.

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

-- ===== AData_x1296 =====
/-! Row x = 1296 (A = 130, B = 121): certificate data generated by gen/gen_row.py from cert_x1296.json.
`D = 1` ({}), corner (12, 0, 0) with weight (1, -1, 0) and coefficient -514147280633856; lists encoded as natural
numbers (`dec`, 116 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def decE7w_x1296 (e : ℕ) : V × ℤ :=
  ((((e % 128 : ℕ) : ℤ) - 64, (((e / 128) % 128 : ℕ) : ℤ) - 64, (((e / 16384) % 128 : ℕ) : ℤ) - 64),
    if (e / 2097152) % 2 = 0 then (((e / 2097152) / 2 : ℕ) : ℤ) else -((((e / 2097152) / 2 : ℕ) : ℤ) + 1))

def dec7w_x1296 (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE7w_x1296 (N % 2 ^ w) :: dec7w_x1296 w k (N / 2 ^ w)

def cD_x1296 : ℤ := 1

def lr_x1296 : List (V × ℤ) := dec7w_x1296 116 165 4806480953118783803699040818578552420237359693975907936398090372715883536035242251719873365955624753762783402739051754798836383158265065648439777628903004156873468761164176529773288740369456495136988117962100953044792998037549691942422626105785606017839538046200497523773244149190847657135785235463154797303283971653104547651933401454728313125761778006461564727576101640479145236709212445233614624764926126598975259008395368847240517180371394638245338380935413373608450165203495975729054393052752693080839520447501887410066114524635705399967385469212641503990099434558491648623638871277525706493624064377543419669884726256815530427741984089900095405365120570248838960601627696404617948334839376809336683673645100856774812764899038584413883899470515319446411173397346148395437699907268873060045657691375296914707120428778495606603307484825711394807287761790065062298490478156443104015331680828965847219032615427362018109130416786781958090723173699705531080361648302478365030643227517724433008298845817165009208241601014632885543369882202094422710383135172338862251731716327413487931625147229949134092290655805423919002453834942874645430103166066816743229670084747481581175303182089597564323243547580551996804168903827564584328697718039362207724415873170573647806283851331672154488235608228268831501097379722727589147636009943841015950475068684738752913992224823349643137677251387708810435947313014801699301505402635869839643501802409058082764296468075603551416208123193302592485993980451559052650401203595439635376852834630938397937326473496334177139027061225833661163424776637173418437457593348095630850844909635487889382053105908106401870410096384004825797544928931994619011413602195154802667682813412042337036202008493318288064853752141360793439738416747476415000231703259094211506946542271621967621584535206996049254284422370889325775378676111297576058148214614648880918965982928016666802171099841591890907987730341247399531253505951670127933261420452880481616630151979525927059098897050476941766059981311535101031909548849478863705101190665234361664713566988751683022943164346225928773028297142540396435066096502725766447713132649930064100440127003331164346728445865217292542321022074534704625629324018439175073802097295398674745349101609625293436277346350076462424221236043358067623953646852404283490989047328328076972895157647319550482064267493134646810309104190995049341092531754283087579756303240430471654931424290427025407311412330856403078587730762442437336981783768934205795117271606972653220357145836942497973188532808865623706527349881640409986866868779918344382433040535393011006887341026669276290083791948517241560608407008901160686028085103456456976095413676417488751604703972018808448603691293263828373873224318074483802714211211531350126672947240456690955905353385118698594488042658719422308164069618822198236332918347446339121378664116718226544074880656666278758918288116716270810672774925875128717512175883969813131385170247389163033580247301104274286581607458524643946158795617301094819319038139268385954003758549313526292570351741540014111639412924375204262864215833255046518448828860751044164788031581516948020432436992623493383581788833551943411286738869063082862608256178521761374168141182943582402769794488328357801785255126233383428532322514706531646892596901693170974248051983493755953745993331086089499376224120124833731313705850426462203858774751064283304933883767163950755365966310578759501449716016558553651395818973550144377838237154458272327397248938917507003030299515815262995523657625260346653579651899039717691538148846016911369837269495240212300641259914038930898340807122154631350233454460438914122207822846034526173569867939302613539238085868171498194827836864768369516059232811596058427045756711010967538617823615499382269088031293642216555642540333675041335131407432295076715535724249715396422583074358679172094938714903769847067882610526009486169559122972490021005392778345415269555137822731199701664719112382329941098934390306219730797623994021508544820222658217829401228818379822251509241702574092610379899897304475133805392762909440424394774486671023792535144402601922176385627997584734191174043290799554595265751063846363905485877642031377928416315774128368849552054792849353411001426853662082591713602671556655517299438576494022646408532939792198999434618399310859375385071771946825145688103085289022337128012102603930828838029429581664119185010725526359006542358276349385475372818896342213437875661361043759774629757768280654344579141643087300649808154732071134075438220713489343546977828341449427890211844721100064046266847580951966366934684892295250411820706332906945163741959953235570974151604488259390504526663575906175573240196118140062291429668103337748604097810115783302257518233259353706911017960694055084993127979318989336136761134511094293900592377306688445202308038172563663499408527018787346210562546202518694014305962602886444527459746509500035447823265389950764778128964019515682805936215090502047034983514723302449659862437833230407890936399361863526282296470823535548064139543118940610626103296911745684816609156473316015044084553363076738419093271790409787824285036609340479056858082122803112008263476661121246842303796908817505736872819778843329525140536271910829875024560374382742685099720900428177829866605648445013178072237908816869118811964028518396186345505961782924591831390379111394619289006804344127104293211310284721554331733127946191292285853465408226505757116073003576858530805851985762993513311793864027150372408942025513289058592958957961349461742319703603206410787488871297128525285349552353638943673827799292353819754628558068710344777119778132803951220410366776159217857455371045302140176101191259565037010666084175450491365652616734927968316948206176506486836

def lh_x1296 : List (V × ℤ) := lmul [((12,0,0), 1)] (((0,0,0), -514147280633856) :: lr_x1296)

def lR1_x1296 : List (V × ℤ) := dec7w_x1296 116 604 101256818131744505334868351544950360159540147922926397269987091137003383379389121965323238293615085010156671872640100241716505464529366337319774992937906527500548177519944199106515141307542473674244555785842584649795522523881278176567504004992194637827941489464284455038138908605696454883928083276842092604302499595100275650157626752562477375716342843885387201902317182712109255915818807918601244455583646015980943553462920519550830768996061661711008750624764105713499977000014185311223156252775341934002438049629795496206220595081351612932421904303135229414847485520520456313186940098458194393611923233515958811490844356593882937231370897327820115205622768002721570023319829475466656985540547650799272422608388401534913208087955328838557125611990992523500660732379265564891165248523317563927402338054210727965232568746555252083229934716373467150840785809746283828067249936864748491239941400885747765235136043322082323773705875717855997956885525704747298059588727129958409222561205223925681914819828438811320098129525517872274089634909322602267924999716353186952481830214064401424400167381858894479845606552710195108215041335570094823263596342201287713141420494991265385173049250582254246263580133351250467693756942041115563232303776880340626625068714058306504614325740335827501700183635391637238912312580343145740122847023965844336185706012370844635632948600497768306920856353308549796392957345761835071464504960148636069291730795364145689120805741331405034512962271110320340147752596837292387862874786035194790392878688230646716166404646557752776777456335799295982744345419969742082722424923958584162826456061435886505303809832221981926428348158348884799570337085848093889181440569894227024812499354029750226855531333819401856372320535703389891225770238573647412238683804824809117533547704051768187940870537315330317432007357218210297128555377418772534918911301828671324923932397836570048585765461146435163750928169355788871349492765247458091774230316243622656089171633547191160300655432873558189519688867922296364191526445991063699772346967521642530878268693050034645153652453918558457908921729642725637457435106557360011605231714305416416965049673771944468549032373538761997674981985576403474693031807548529966181395777153373979448220692277314273189024926219375787057258264701281583814246118057259605014227286422848648662051811313016308171450162837707322527375283261190574902077749062543799766434265213761061105660942518045488801804179968266387544385712809326904424908656601970165359576336625470986156457820947773533507474419601694415803576983733865633200724775423670358257310952506834755100570472754666724576449365916809498425322365415042415577418334530796105628814164323125577853041111737604672478331859685045164117174193383828252682852847854909235141128033622499126474854430132380861439772428355371414763787712044911073470296849193279854318984862364549955808778562148982993504040910010159347530414308634611651714314146933892093097410992869664613723698425856516371264219831957887781467780640968317842927335160025762598190581495601614406947165757564094286114353252686836655994116584105325488793283769234211931253691893689752614540185934173675419742730977588951721783353486449570429113024771871545397880483463656465066145521565630774323409946819272778869541228816435958206692191794444457121449027620760417659989183884062783597862465487516921634992046736573937543758018234658476826739116751973325213805222336124330467458744126003058588257277569037505030929449809500047829250232669169148331615430972431974657560154025644392225068565805212923671271332001488424447096123002853033345091570016718342355756271495133233187209510101939423613321513854785218392206255787558019778193847289086645426860813944076755495456745090547200770970341542576171063844126772325760392997644147535445105951365003813425229014748541874499577629088688332636378330303358725882419799556580455124844707779623775403130529350110315351871936824236821969022061141687725635047591265791000698196636665582813421985813635715967998440665422858215446602261439648982782394409072799905304984373145149096368490580976086181729555268379714417648172846737914539686444880271794592209012985672174277454489790810296738530393980644220466087189398355222461315252485504726942792884285562650547172005050120828143878869234228120967403273593436177113806016175969469798770964838272038169447075300273533285201244228358356618072986065389175776125340421836289343979835574392534849707769674149931833271264871739464438371868744579973579478895656167857332327820763907804678350641052524679706201912061443502139216839189065941327426994140837995291586326512485010324042557454966526002905277161089371401354748481281274210824493823334332246341779531627241637398701777629091411882712165954883722000180147054115076440221437024817491990376079775819092038895445525685584541858083703393520603966016752640178376411030531677676914389373075951157119289005494810062912836749600077351092803095830097681533552504940712478226564719337224747583670557525618051738671765995492636904208449560892805233482919551721787404949880692903613087673936487468144531056204531289291913640978974688948520942589168713209175884066922400988839784629787802514415065219021251694461431167347113651013358690535538386794743798427206284456495562301269485712203696714616723759108104915237040224258603084810514658049716833990775730202606821260003115064057749315639567008474861283164144273038823878487664024673009594316603076005726099359172136793709138237789797116126506173198364257871025301247863603419831670435336639382329515355153277483592366149306129409263076304342203133242871768117166334353068951351518468848040994152670742562587000437441608401155849789732360436776640839786321895002513918223737596104791709875888098635864283341310520232796241829821599902836799498561243280756285445301559046986747586225871862036138638705110134325962893155884200915182268393262609510130349426697467174121758578512294897703671850746301195175272577057786121478120330957421073395664784738597557360608693440860279877794831295996419737799586101499403795940242712851199249368649677684188232619314112249711434242637063553286493301560665021705244852850750899015583970315534849086903467482208366704075963751672568891569609365096970502380257899015137279557226306636091467394118339450574261760554980248784674524982465139592444161674676295112392191634739957106183514648637718619063652861864790768643164597048259258083713118709056031646767956038607721956849653346745714203354143450686184786496747965820810536055102717920914268876436920260051876464988794520056158557780551809650789096977107142336011731560707358882573354877167901541420486783475983541828128332270016047727539648954714076116119207963242732292538127223470294370524667495797579447571904208219671001381611900883645243936538734296257545028839127249333230661038295221234646794593032718085740848400749484560213516227456777639809117966108261969363108226305474600784367799563387782248585027359065510531910726537165185358355417350242616346846748588633524311843522135950528635603368904855518960655247812328241479934320803747330042269223069596360848287961949152235134291732803532493057209471188451076142382225523722450211496279703955273681878406880390304732379241604999594089088444515417329464062026383937029041511667110116825798266385047127324754386778194329538179449846266005327257597861913644180688872401585494445730756034319741685229643345255965941584175272884364836174670463712627821427664788642089890232550531968697494340398819022247314904968039137578339504092810937546555784989014766558792553593971268742338913258178897554856229765915706771024504103321592319524756497269208002303851194156419739253784156676754811991027737526753338132504687501271204360870913118591541681921889073662524574250312582872271367870590129864528171973212960486786179947088977512606047913072497894045018270319895779185309843982545311026090696669600159366779228246358079482553385778807962855500878167476068581882165489415864610160051075459850329952036619973375716957737069802070862089199171562385602266551091702285441590030954232045645274736152533116689813856054699247466627331557143022289161444856122409515209179730123430461524096065416397229490238933369025355229036610794178584521136803411524470593822651289097581976752351185450572622470548845186272382707961475501378751442781655265401342779670594215789732285974902609905679314966617909646529645915224441294443598542910666231668144027330680345091752676634268803060579727479910063532984962151119930295460877813447826499976430527043820486458406923200172311248148247266240811361109949085770696498528762802338014456503835902772677798921772569475960274050870646858878920279904133204198110411785002944544721113787413383241438228921943083317130441894577443300982092574513213251453778399664169691754520384679312944264130638806429921689979671337074717952152462131418750685362185636502248810626346618781572184750913164146560726230790309588596280838003659969622279852259629054495765153124155101144957924997229199890620589747458285427633415161509516785142764985649091571589059498017682699937104077820935646478896829489744897661625971689431757358546002123178510642414228719891150538853929627097922006307448607597341437040381290866287835616616885293515809610542194215075189152263631982552187792320822115053350680871267992000390436661149904604201494966279980965291655045349467412221781734155374932428315998805667152587156996462654604779732096650773168007672731344671946675081739549509685731608536240025994134200287467756572750378772342018208569599253581655214195939299050820036015153704048841512515016370941246785421934037422273755325076888426833814690663274296617553251666754527064989124906966431564565695918266901468962293382470970544586225911496763778279663899580935720115225681430823815647699525304964876239126667165585709312099408073125716830444358261812000303319332676787598094434678390034833469849337545627311857539561473419829430620261117580545990657503470565115817578639106176412285883908687549512286214380311460633919700621349829799176602244764030466493463879074396341465283646607335460455535991524255802028317807295457150691922777336320990961296421010658344766742956512235214233524242965178250375110346000816024719488033413867511904324323947766350196158286454798633834490442307209788724620104455700251896347687370245648033306929589847667696801480750993711641035222962875718000469721616017342319757085135325999913411386003065710987207091510323343874642103702475685346048014507927789420709663581002476282021079736382905822576337554567649042996368787514481412237762625158748273031843357741674549196336592420082552382242136133158575846127974545406107316361226424176734491625939178409596213176217428110797824521128035644468110059236412497783816238111157405676467695410560967741541147410801653343003535457940515328244172950062779549279811181817460173133908405149844633816711674013686520543540791629010768845843547239481912073415361827563842817979752760568782271960117754268081151390743038356904859282187190413222866063227231889242775484452301691947226828667257684548096846013353469449672590231282472934930102211650897179121391427124601797456260864564014367474526240539246369499891435684236639775854046649660943215125828330493665166050034186694359684312194362147917449311557771152757054599010064318083216046884345953333983642307444965350338362898622944810683931025630808968058341073719117366996953191033020229249481183179726435166122911003506408429815047050038466901428743644715363359799920321414815012916884045194037800809744905089995901144819297669661648654410120292462692569359335867355247227252922414093718208171406639580225963575700935810702286965075203564478370913887775699962422522783654308991697466160272310214918159140863980330734533974997871908549030921619039122931873860838630274921782630069305156285222453700143765856117457777633125419876812249492535510242643022802025813219227222340866729589752101293958058077386794112267563545476845654887108879782427082179855093715046345967012743749219057241495557026046610112814020327076817906733208394058836011912705309713162884882870713909273656949453923990703239266189526761281893166703336746277468441372793352620004643381958255234131001109488730423106438520210205025655104553315706623504814171175237329841795902511503243371085575418071950602717829409488651737188918777792328186456445907687071500411571554727823769250651984258892844929262148071912724743193368945668061408828508316447147927986518989796237138023814190489502206551152754841279846973433821603474394776195621485361298927565887067492444939931351733213778416630487854662749186742953139045785602637745125075058962272552167115300454419146040767552032592499625113433168665972751662400870785594223608090299951203298315992418708585177412079396104030942339501754202914842882574207451526716291301967393476921767432935779322343034763345182057979958193280417641979712545937303098283123955820760411261225564115403868294503806762307143057886546173465368668920794180383107613086856457114231944341220690045503906278246180140217886959593214192128633559218689199059624044511872610495879217533302815658367184445750893011679430425969814025904144980450821411379611287619716979186082982102723678959080681928286459929206342280301859086231375900547878669445764365288022299608126111042337197561873327170156160289752386814376292327281305463388274636269058248808502427421390086450571984236977499795272320192119333967507077484336759192360078474052686482388544284190052591949676415801951397402642371048008496962318329459993009074090675712794780013418948899775667506193549496622546635580639151362966250402984300224946567797712880522250314863531820173503578065106066257418978436899595304410060581252804063123010759131106156361539595860226568147544480402888995796178649191613506328212423643533005091997126948934648391264622700592261336843624556635429936420881522131210205876202705485809874582550270567775931151276421204114064092474755622722127122513035510327113678998129795902300843532915569238171204985830782948267047255635851254365047341345334639161092223724380808113885595243225717351608274323145595282581125698760445320413286985306839061458708731010862767871797262331866161553421567432502397259188693360975891374650607551979065226181289371895837048146209154391570546220296151052239359423944778745207752754095822998822518562473666997325974330546681800816696081933947103683598020898945197943538521138127328343060625351911152793378263053500569010609197496587930352280531610015728740763828651088232091835678765086255110841439141519420357498507773228255586181499264308259302136003153037760425311081135755433738138245817594762919666524729279407879688111672692142136718184552539577038784558673037396811133131584437015506833633741364775668228168611856374158341214765196186722196788712249379765810112300933749790977157387071139275802106232380166684606672287622203967839566104946571541770061971523160146643875614951703113138558893432760536955171300840604976602000769214841581959423272447539808232348917251298472017615017004468247405201802017777191379396102314787751540867671965451353620983856712247438325327762426087110205179899133141360821446238861881615534674547425082693661574618064151952702437906944671584752750955227597952343772498300803552377876604152788059084926382009805831559036226497524692072733058218959117939816521406301586030703645917974967166936027176027512011735432744389018779692388732670718102651064593640059624946092474423992344945436629261981355424867119269794003269950729379764043300062066859374587926417383931111764807918646040812588340866915130877958833541689014719315081822107904232955083180403320195219909537246790332422991670333819678325202116476929516698867312015715950629255046270512588836156957300520199462221906486458840605400282828795490545197723651468372077380621947913411688756754093964607919983597667236646661854295673035497976327536555629874477283464661449518965411008022105841278387890221017685567614530867485728162018842650535547535881155319343475499542513448915761322209323411030393748625457471005608789976928159753407836674714529983728631087982005603909493043481373396628025469876208564654805906262007378183453854472757562693604863848832223449440959126034002099070657362525245168662782861791768905803358865858998036629588641168590587534349309511708962286704374525105729949225976691460767037856262001221728219037216039067261505410045810064602728235221738378253849508513547746785747362026827648320639959663368459085957885093548128491815246510497866226099781785422252359967527982710829471790282845201734923634987085619613589359993430498472342408049743026155280979103082290510601059336369960484408128385680430390462050758734656612372050603338671242950287551095764949376823067966943081304167794114212542341862488780756411028894436990815958737991421521772177922451017368086425839742126943032694765641293865165927433261655885288618805117370381787327398660737797981260059783909059716512983576410151494220674885952048854573041452930444778676728403459117226842470809196657552662457916549683876919646931366422648513888998819505019726030550704932698334817715797929682514471653414559388098102712577866458777739155948341056502316377645358327630302950676177699245486219927673964689968388666107608344607673649004106791729427557826075706722022480107776813366508589819183387425446332230803756999310922923734096113121879157460309551504381000919910708903573778029587865970938468355145667290034702467516688350591689255760943930361446559728027979999741437723516280501569036846917414565144162572448213924809795820388225506336762928145802721215648230222871612707266097137587473434920456299938570546994300542653143202761082994207419971300388941669801780478096362524246354365723200642784057444918387288235297975812625949509193309928932684940688134970335967068109997359213783807339562713092807183675679115568633381718000380496537695057884850290879616273448539044066147144368887980554101145515532293784121068845815230566094670321084923933770478396603709888587668945673567219271207212826152714157177915937927026204186771863297741605397456797649928444815356368374504988947329057212137133252276441666093349567644209613689027347381340344717141454593912882838122195988260062225003371650800328444344325758667554292866114429026494609086949753997395808224575069328177652013076544427660802104779185625713692686694299613017714664017634032909251903127020889559170114779585541572000313563717894313991947877257710906466423943073993025893815481592608037865632869602570919339763788616412469254335997920280126370944045297087978972961384611582753125591565678540125988119614912898266027190987701097949493804301291857464083085577389120202816925738526187738487421714986034252151941662892286857120959818150193228870340831646881949103929050452246428921640277817421359580620943062663159243609947891917020952785661466725012433333125560010182234648952286244235746000317460604285937515982479922466271321124254201685398040369768756508638003369591280201416997876770472292724837766707708133895892437682572121881655994335632443036053615151253884388161513362233389614652620085765229244305651497108803460942090030503194193176308559948577349112146955760775849033931571782568372409002978889774895731695586474530775864725901703845962393380679658747201446892082500818154928686170213145413931726650688442590007260239870974723087784663028011533752501717939960876597813001552361735426845709457745916933529525157288190469295500324655408778305341022878247560736913613559163949662334621704475218924070726992520053332025995016269535213646502690993182741639702263037699087770249491323130728295105707099023037968966103654028342094281233126432819868331554266528451188554130983478827479642170415005364716382473857116329015472686526229858697765891296698556581159465043986760117831172901978672420245355029622745763443971638680159997436886322905787295423732685813573029673945379582804081528076398458090628572957914509277165407299389623639729213357012848854382707039832593113078055965122688787383583619326894144540997419206012883119569623010845841769429137805220293085608136012732066727147288226611621642429696478022803171671054921782787345774732274265831351498214962986096430540380388621470782530841159639621153387347446941226798086579749868261083656895229327843746802842294476216373673161671710293912403503137252326618313653772456085035370634833292605396920361757222911788601677500008002114406226303470144587549949661188191302333756457030308668613462830552597049568325700298436507507439274571652894970147031791416093299604723067693183315329348355068351197773719121073241880647290948897779950352530146472909154123571443972058492359076653387942021421018051170757693903647874098942054409571121716417209274097469247541302879121427813857120737715216841602867641153659706372549265690051785315104613078865810179015430100129380407330245143516873201393998487313482755059220308757694910521079998003498534961299347508110159123331684837816238470026360563261068124803201175985008727664676492297062146028798725826197710489750915698275833793717278401928667246933823292424340048162305452840676614099078936555281518758949908716559082448424663480777653684192465179638439581888939821112071544607528149390866767807

def lR2_x1296 : List (V × ℤ) := dec7w_x1296 116 604 2154400386075672492161439434476054957459942708893033634912117497481842518688639546207691969782955612431566072997233756543601355696153884304491043084053710783752169273873047126673052150791658893598291787488486420610286242567263621806459987153720274111360012921536857791563644441169607292314719436995259921755776897632260508672178802022030429636655812718183050087873816203189887975268305681501968431556300014612734023059568978928711242308387202624223449744773599182136143121912465064000774629094953432016544437875486707532331450214676927189278262343191807191716595277536167869932591657423397763514135045753585115292778679667797044922645548960010763060611415832855487273185808671748744039772675723022498310632523756353677408593890736976640915684694963195760257901152083294925188085233077441604227007131351178400437858822254925959617778168675523548082589193827817956384803500187894822141901223944148045121243893846595070355738228808552516300158532607931410866664984485086974417866455691892779769703167147865186381318001376127593058350466986676127292561708212527203807513397072712593319498624865597886517003693391494192893561375491221794745529380086921346642097046181982039503986921965075422370682161357799098864371167552443141803264341917823931951200745933125209234194596175163669876237138104756526994179037656314510250326838664132033659765729228588701935408055933714776173153765282261210486781419789913738387864560927266394601712036231160144558288800464442815072115067880668978917084586352263227791916066667237970630017570195030849071024174717240493725275559448066175828094967173037835977386996491334082211539779736119436633578941875305584675076170419745572928363688771273084858347017555141495525573656163811503639466237930705160485895292135172065789639518936252613949584931130986798090018144253263949617828608911306281842577512338162826431804935688036430345689776643346781512105401992465908086045087933742275348086165834732084587234859782714396848707958553430570136153064483124360482267353936440051447860626638776501069884284297984920591285671289865264128948774682884114912690181769205030240719298472502093926501491913476243742218274837214761605905407449538917179358778988953882494374409950676139303652649389050352874813826095316331998688787506746707905947043391801453971267805489547677763478679920490183722090219636295744588820217836489287356823114290736240130906305397972357962325211921111483583622323847908158006961514991742066085503434838265915702807148748524697038932287602111863262713804071910745091325825075702014292639624844768117720733128037781911182338170756081593929801843238401681499930708514995005489822722818595773622751340961816101131648928607309831489028762875576454984727563925426210197905201298604065785744555567518422449597831387669111718343728779019399237584409280054316696110733185403270789530504613328095415981490376210009657837463568601087094641718087757826269901472788634687323895274811258002119630465578865252566562950481339110120042743409553224562086467053317615475455623148278107629499394229778327969098048851550968394167458314910935963780423739588655263742286765008731173411151493850754800373896682048619152037198041127571275384018300894777331818269794704356422272283557318024040431723922087637127255219265444414338244690300575035613079642448704290232065161954904568267475993997110442957451801049012156838206921775715248095999602456869649194279272045739121061363837258651134394971159435436239411066054554711156552468341954368673902510144333917376605356188197132153209453799966868305079039457958836065047302034601625595223227450336044066147562156779095215629706943737844515417211391057347574148721115960292306075545021009598902975733130926827811461409898488820001287310177985623389709396588151460114846544660946593592425042184564827869438866811586374739358926813396506871552861824395850960133179829392330955516796447520219190954874905481424643080710388477372031513508005890327950581167402060549048156158505007486206877337879965260524515651662263218323876331293906429539058195965806959530183296253227876768493206277807682166664859225712802952302099409356260162142022330793251764412239791783884914182538719145882676852987290213626006318983703282268147742296188144809171804253731455826007733626909880683671389565892546121302540706332893996416209185517047194031913866305951290386673704830499293222196673732194591292819727818103896874471875001047886802949569825747730402605846798755918309383177519743951008096694063839203071839954531874381215054087760463856555477371287999872792291229708189448064919621061451736380050065224414523475177386498151121124766044792466194554314632605342985120061498325939104437736930237496287354413926355654231243442657435846750555460589962943578063752100797232118899538478862529376707706146876132757446610507811492384165043071905556887609336333611776501579407883185092818415857046923086107760294834698338953473698602010801031938112619793152417715752061891166949197334008551803288841399015095620478061935181436714533426337696944658007428894615325639435702602830760041431978818728127780030733984546064306804824315724482746578734410624002806062860986506108354586549143708400415522508542649036495835065217992234156959772917922527794432989330835988454406071961783385304280259004928141622346717870076625759950542521804822557349320328986320439980996472657877082272072920864469167839213262664646100723428578203780733862383989710459969168884011294301138902266788490269501044884029192675608116290296912430865588307370334388741232270520852466894613703346909304189106356199276652663711535300641207418769794942578473672608546161215905563806611376680570228845685604969686604738895163605663952131970565411991718903562089867591588108805882605045314045858472728456649594121306876815291084343493432354627135005142751069705910870033739849579680096479940029923200048203827532847197518546844969455173567125676013018913118873839771937564927926450752539002661922190730913685209048608492153924590040491707432485135908996252256213128853749332728064147700010275344551939336146084722990973868704417674861995612573771760093924793702323196898438082793959873323312865053274903316834830943621461943006774293020518867074098944296507757659683059590877195483040334914933315724087192070451628899982392274346500411872434512622035081595071749887271439667175551546814419750037662010634218802005945762951115366994841723428829494354656777452135979067881083427662800853499092222157076685199611115437561027736228794209307841218417750722212644053979784951728028437719451932499629393671002232319074007180063199359574019209421013350780086105285999293191472815184841698866919842246407534638445572577337089338849187265358167690196235455621721412418925179457491809299114395715208727736367370095160302130488562046129238487466179393122410114225973566961502460142036974307383835228289725083036034501778570985992174723400243640095854694456856916260342810574810958567638975910279359820412804972181372217685141532959765064751987939918434228272983015680191536937417542820790183122678297407383308971782426713176182710114172990937568463715413192363006785576940415619678139217820682241362374161715928918144101338562148326345157877347203381681865370156200216526136222048095100585476013916974638659541376200161878067005497808991561099830405468329999656474937549001078959431163280074237897114198895529929042589596728593106803585176180263236951930184673339018812501850664172015948113937138815350293785811610112213165199819266423389528006355216966358240151121258933130390227138817887944259966424312510745929662433290548386399142384390523472662678690139354429502842010618250077252464155385114012240098675741771452780675887089308087632860632607331399448277005840668716762905314914115849665295851887651396087268439968904729368779471030586041393539072079428908335265545156356692263923842481984784195953032273382510086745437032672509308827801283171805693208060064637524687616528722580478958570678845816924379972783990330251310465181982108779767505863005533972875185023382148249655739360516858255367112961069764820925543760838470533793440188718778001062284366551744004745330373600406929721223547591731260770935974645013173059186407927805614029518925496448809037792965102863015745114910778176043076853533128967804089924702681025544103560324147039580203548190595216563416362917375138591043985940134511044527621091283647861339760212215990751354640649973000135186500401773021080782605580291828675859176616121016172358797262153781882954939863113599087516116204713122190067677309232115044747447949702725269834254145185539455858506084058104762060103447417619705726072674221306859413529452983714403473078918021769856436485866183193904180461967367633391337897573032007477276763396888808434199196270265822804215110608475645112188635830258391444357497950806546659621025695002970575305553763518481302150362071531568217830220493548644398651094544388552549888595523138503774198691016498934576020310295910188629249617345358963253158966893663598597003660870767862433744897184063826490229783186928770153873404556886396903311834915994294813554089294046342888951761506229371897480602927086391063818430211645547042509885870109645642079202831566262151624329910311515527788590149113593192956301419636094564746077404328877992014250973981549520498432069704909355873888845085349253145607361723732732028779388197758955238701983106841204852864764733271222786987950495940980146310056982982743546525020455674455007656823923953970005234954309509284170992133067063600516808750655428012472056365865993239408326069655362333496411219760882786197451176008775860241956705397430246784728554595801779986869667003554239519171411111938727102469063228682156172294663781661054075650095905859521988782915270158659592969919286661337741678283472016015970339471480442839522546281870115985751390846975819780655911242172971175354438867752360148018941549562972539036905424646328726645346309371199723996919316888726293905244971826675163166071653492802324232190028976721857743512437280212711105928043058308900378360084003603792019077996795189140048302878123618155078328510272877229479610540166159253243850463807371809351014843073347102668949507755118410936841836385834068250730181893999728947047279836607055422522791374414580895633055236457921345931716243918319710859887042295979721043211399924261455282376570531684567314560410098150242279935128319614177186658493223567872510501682156231834128737173811951691279776934229011459577024275919016760210214556756233765680661886192699943911605083103842412029137919793593965646186571386114262326733553201715467057642488851572576740000078389065407232202733370471495547333987232013466551942177237379619400282299648243236267702443722563769320978256318402461727673275428527938432182612397366323821505523882515603820015714578292992226775632137252968644103550952107434337738978939721882535588288958067321913552068278738350357174364166593398225153570861026798513758989983640070140495992464960002164997083560257832710902027178766883790812906428760205524555139581493689360962775703373608376523568307383463607229445011183192362774855549569839832308779662005609793820251546680125511945001288971996982285694633711027917268472203897118611667173886014413796617352183040996571362287479872582444438399301651669018779309127708307128467704242537440163983368778573708567555462630831145462509789871128921051370824806511159978975976737082920719927597868591385475585515776689285065290102907654876839841668848122778318730132878213667704738148141596070638436166368126913901723886109316963899557984920794242419425754302130047250565714551318907843960596462829039159214440619810322856963685819464680228101020173626749963394029468049650980385953869061064761534916498333560443609566102793061431200562889444439031254322443861873148817112361100721414816232078530041489376996918895023664772435278610771138007030634918300229169210359608016494654972014114773485197940385209020328447318889168548406541747635325852737291179083162767840848049444003337069916184285731107406872351033783028915197753797780310092734406413592895576026136550062976990948286223965060633978612074874285735524153355115120737676660147855078846618826161257862820027081976467526141147964665013269539578238194170222527318921129798656914807909856725361796189492811306494183265416128043359064232127458153409551179737676247863486537172431223983929704453299228270854316350132065181098914121957962009644737548515633524192098035709090654410854151985733357912681534874690001970587694878009475441753205178670558523202253660286914333385019894106262989626101171273605700706477956689482818212271939699506462852961288277786617341135787261169326866261758149164862293429119908181243389373470718402774926824492152415198673066407989903113644137834073923064083752665387644729457275567578292360890829497103529779074018599513259136476127245948713202235416761282069722068187890823836849810626988291877862047508901822385533272439942589135838989204080729645147949577195883629821418745385312155948881939285471689882820749267974966554679941035514522613735812916346415719984965059672299860271690657301074780863044666381206489452325830991316962362918467579793034720735926866345846358703321418881160291365651438820781604437845382832697855833875272892723800875307338808971178775388065732198907919502829397241153278530642199314547619729551290493856168746322480604868114527312101218518422651452744251011247230638046700745488034081837410921871906019078543564273643075101536081971947034787241293725190158770926133332516806176250092133462503227968706846904146912510598816611915427519099609352205651405217784078581398350997438044675080037950492621025756123574129962879430181658206720859149575994891430134968947795352453194545557724169958283614028913514814341879309659815129228013627410897032784276919832142450930745172914267712439364876241763039750572169786892749199765013820244205924281593974969565925996131450017757388557945428585655158974929458464084095035362921678463765933126889259602060324639383679531283747706131231755612484364015099367740009494352576171041497685282642396669200637705480550134575335325527815116767420757941567245033025306408449317241640012988635784209798232270725295299103499548146550541468815505858821532173251690168865231765303814757921089147354368299238629230265326663016421755651467168636896477088693835569067586816472135734189541592692278729844293100440315175981883190609262399407109868495123523999113132634047890740898970144185249332016209660112009179146561251909890654440382249131580879815052825521523932870571012931075003664588523382725671989959231406450128244429005937939472819788903698923140106445644868617372229939614575052125014140737175689692289391833373362319909341299747444106961765067334954908135677522860465234924235890654404840425056935701778334329588061955293462663912551121938028668315877194856147809020213061107762351129505104098191097035079057041564731937540746000912916217034427040341901466077223004542744409842474531450518028969851004169083284259829007297446122742635617191283024758812221228953676249581130477986343583823909752292513107895952010506644807965601762776102960317774306727696153642220806588371339132398602346837980024656613051483767838807325481188784089810767033672633153105571620196721342224300551413070437399485318903109411459986980400299111271618610238151054911882826449767537477199817679203364970040559735599541679561306881527883297870077443712119936214309361119854442858588129477941678264677558737502002868647924566284080708596070927135594038422367821053652458765752713172353914151099814902275920530715219869242763340400121876238042433670775193608758587741884472639536499845593718620684556331908489913750360117862176641060813945678448250835523188919247957922009630412998926756923247439037994776494068829066201020528799704373278017406870194254974700903698122576401796205168765728362731878747075158907484124601449745001303815288279083690647352854953711492647508354471711210208095628863769342690786581101699985274394495420088823416617204244794780224852668698764287838002588763675377557268853934720748034573568933626186967065780540770912405767668693092058713917898533632088781238901528456592868789714779658446103732938376678462288346279999545567531404934785556852744285806300230492878256104940992585546856193483222980114208311762284859855672526790163849823581310078279802938058208754885534397933684450042520465152146252730365575584202165660596226608800423660276894887008423721307600000059271913655653620735853335557741697246967740343771191610262194855767649497907833977734256442972599072932424927932485899874154079743276353361851048342374026081120839470622635256202573374709210732711181589926470238788384339967956815357490989268468290684168017324544711684408656164444173743350100733988807641320837149975402142063614087246721614830422176154879733621889863364486923609548152539531441983515227073871670022104253003374531643117520282978318617036863618979089700355963946039899156177624757442392033217528012434975431238040082837040024777568661481540669396394470654943404876547917949985003976363885587872845699044121771679019364899917250420198356892116660891733240284068716531282808277692121141474916892646985970513103115298556262156366684915774366329724954170107710402619484511625595000979101186448624420978907027141387808075326717381270835057193163339672356199487718923485715284763840922052155971067445166691162340388324014473074419003353992012055283225580078659667893237993019711730713475656490415570410020779980438303846806738093623169478965520750528729054590623703874797406170615490048283731335856520706598395037039944052948182097695751434725251751698605987825984244067330827325544736749219299158202905739846737823975760495990491116077335241445258730664183871866651857030362690676938214484911875967994394454317502262226194960469216813270451121342505704291095287214097953880186485775154374919757060125692922571498707551305018295117018141381985632087089953724802857824786298387594354949838623990469611195534741696983154920686379834845448658002953677860401820304623029510272806825443301591652218116814989653854270831800312194827965471191123639795820473531666988815248564113346428932342198646369538496842478869818388231044999563090650009869077456982285267599839713186126705643654210774871980530918274510456213626401479828542656326997991810222040403891180624611149811946930964907272396876327934523390736826656784778333209337879803912243769748368970312051788075377911514413340432346706970929568186997042068358178819472051553707069728634041868960692953991088680408668215106576394811692973905088660367363834095094951450502617530192341953216848927479606960460378418519009275418757135728749916194204607382853657804758357766373330047539534684396018792307650455777641923512814558864932553774634946921044748244679845527799994729505625212301069545341477428055514895944386051393070518091624508504630207504813064968566319798538954420311262581710933562173271660571519026377559421456104143493666972093634046576676615592709724136031120507363841326236944404113746821026475102898769894892503003392467577820623451552388039556623233421376838780442022907522613045954231455394892517480996682493482423688479607510928377819447846723080431057477315680326923154808851318763946555857836613654399522566276337805753479963730781270391653160877691934958078268626998920537798509326589127149840763998813124076661240356420221703304247834014338374091652441933701116988339672440423274722269960665405160145646643977569129878104091594773589091669552800097959559397415921755295596841728033658256262807133373457807078359458239184277805606438906841578703476147097235543940559065350183096446702745026564114853360444209740171970346083097062678817592317165625375419866587733284985438696757468701686936071982800271909290549903251963352198589966999593220864262071073185764257223404181765690477479140648878605813651980356492341778669804724136021325005722181175441850611010893062191786115847079135232227149993631096272792398168529576483288480821763285179451339460774352435521976905451826339242117197035522961559858433931730599133108062907607424019487340180644047245278771958407003299976405865287980588359927875994769303525453790273423677463828538171717657599688223899465555031895374266896082174263316863844197327915122175082049139254386444449191176478404719155423109901552087414543973941947153463702080510231556766266804767234810591733303569324754815575617878887220963218048648065537927695739375381498986353530778993832647365584329719331767316990497335728900995608484576133155375329356735644546850406181180465184306718825516184558560928753934829964746514498252021134094309397665613522400736549448054665135872637963932900090622224329398869219993625935561272323049816583778025792291388575162331744721402176911136504935236210920615973870096294403792414346514008685828752524954580055458396761861979715571773420831198670582401071597350348840243450121573622587811050582292616075775259600335685745413007373347510843430064303074525476718316964670265018472641094648794957542398517926858204452693138899085858016340107641192011813384068710281959499569626836296449729354288393510384904459189461877900466060220545029881103699120543272042165086567568883704926286546107758226399393150962293051096059677990969279

def lR3_x1296 : List (V × ℤ) := dec7w_x1296 116 615 285809040210899061728631335466863900159656660648047478860245579870992488318822964249529942618593390839942424949147306728458501206291171808365087343725280862006592784167821999302172045781086585131699852631742119370002113479936828189542316455664433851616417740489162731940682497870484953380290326957331677178221057944186137567641439893566811563528256914298215350295093602995994763257495447162806365599019266939553325317592472855258747304207063072698941689296412817620176186417562521568091224624831863681705008610650636962720515304284128018377048155240903229614382830155298312741917210200718453188065895278663373928730758049316349767293594501275653395261967523325109908384255058502311851935699461525031170075771704237748707988449463600681376309473087014724827411463650167692467194277203202889577000115174090754700681705863555434566299854682741744510077659064150442981972172718344129295788558457847641992282109297817806240241027403530965038685891088008676321366481976575592755465857464901696757322120216303719969234802099973981050914435638634821831732137633985890653013703249686686022762865978774301678520220062917292556766766347473806732986198219991905703596400516408769590088870144052316489453283161579452998795324387414296846097538062007875229476149928475497114047971008614365877758264879959441805915358834037547672942787531772497079518367577004554353021302789523666752761212108743123049810936307826778546373344705902824084678478628332467415568142777958129407126798369116444857224533005895998266628034044906481911013396929686174243942535849334931095645689486298014442471940734826671613424436346995414949582305331776449181644664680161566303713968696869918124797084569222503960121826083164431546802718557967294397686867837691122201015829025719426994213700612466865332920353713278721996736920380703251760097999731256291100866630778325232432444131946574150469693404252234146025324994720145884219266222850873942234358746945405938259913925549831302643122250260214606270575663401730304650514395713506656583835472276817448504693677478829347755195025399241502363978912139863772550633848713176719421447917031512957240251662056398135439957407357930092737839773713933472749557584591864518948232515053248413365838628349923121125810098714073965709738975439690920767604948537207401628971282709199953066334583473535105274345350649804240095737514836472527987602589198418736038423344380143456871864619318913269838014070215217239656964224494779281320072852812401001485283574874259527724196331925810798125735530386620173625103943979524348491846260471875206482023918301062264642238480289161213120430704744132733880293881656303813384902017251940054676804207734212260316781694304280512615442858948431587337979510368315213084433625863777310183649771310491319591080365381636618079529090974777169976149989472263162029525843249183288679945929316545571072286854664349852413021301718568838621678830675090575020676564485723609273921052252100482983907705794295617491380852812225431112479176674095310299008504364991834938887564347633234136829696639790636168845424581640796497078785102423381759292722410642922666255739492510095580718553368815263877553276930312557538894268638231261926944896275996121232200831137420207196786046381365398776497029948302071494795560469538085449991666241170530504495046277691003390337026936091583593939966384751572277522707983999434460787010657687047385355015472373387255169214700552449516571537944535033230468119040291615295217664795085593849625557902625642608367410503066941879170667330328986783108412911526427189013876517244971403381196196011986757053343066647431468147016329123727358531264351226328292934466164168780098358103810246577302507685352265788647825002209412206727273752345318691338093981282566914283855324715266643157520442553897421836437994499743471625269039220213608949279016941774436415166677554566142228785153394544893230771699474649165772088832052268307374780662548315820623587307779498178102580208945129121820898676361221353159475766327866384641474446819871733018868128087107584373026699750342817735132124616333322406766060136518215750692863570659269975611690695594419495169018584000690668746495158292104623707713986563714212311171927686402820937136541148113259647847046910649636041790401607789648079484563940911886759256878887144819190829474091214213587326529947420276280001483551932530479270116085612932157939004139930051322016024192458455243072166097649469033712323242006136598580369506017001106400299880961183316983758807939052504573813160328631210226343018833723589154672480520954909265985917829511925918501068127730008759905142937985462092869321906188619317594344414081606302904787699108801942595135719616024731883227056663262026987895589932341036989554735727999493156174030311207094271077067322324884390224158663235118121047683871121402014064240420200902247366750453745117605344878653298234612266548763284951059422826525071550586939733146832019483118022568886194928537495087614610870194108054666349624723648878093388783317571631277550706486059373313376865107701317440490157236799450088930513972048484402286598392025091282361797413559237217788690367737156747887615968567525566733684337879427168760584175361581014482504711575144856939488548605949736536559884426193281094926197099471730792754732662333617755954536768080430528459181552754709754372643073004135207982784663297886941621752175006519412052996120893991316324992295513207093881796064794104591981923494367719263932609860978198434391478092242261102312682022161761973228392835439917558287715645905000427123004355936105423444497336420736559609546603702914374163192732988066835645625850026500329181568229333102040638002651290371979433837891271023278134082112438230978623204510082626470067772867325646853203584160341732764914928360090010626818496214608862202365347647722638743462226783431491472077140423477510133527460423390355228187342560923131770805623484019105800531596227453382642525485410862483148121371170010647814338196515313085820465230543423119448660119511496893412415305658093724818715399981586693965229240683892675647512888039760151130838706663590122531250584493103164656005080860552834889756721275724097798970940840673108309042582106245388474017032369405522834858305542171859126059391511042516948983163621665182263655833723233268656370095887596566901739687790185681566416305005461756264025692409819243585494403093958397211080085676349359583340437478336561974795275168871342306239474836480737310191585125820079458279873269795649708092087645698342059331449923947518920362793014187056264887283004046486455830552677312062545461905932135265014100150304078820191291154835429179257233822876898633394102397274009027589893468578040420235105291857116987623485727129486529392016245130288342944428820554827763517840528863129951985098823508491896729806737508161180893322407002660171954119590907303366579218518232241449212589103993223616855026279622143596241556450406726966004543064931192603083011868238446660853202254690751478691823750621873817908799795048003608829422301499833071148268293387289279490557031413256187189948981950780466119956149345720921267572404710679310329171204350937743617843303962881508253955152324248360017198591150301400840928244298359438581620593600378558263443590290818117953422005686170542349033194916917774883231607477754150959915141270176432071553553279164051648450909961402617389014102743472995550647350492660489365069021412934173147456532835823615832854934394228624476744090355077650157956864354473108527104009167977404056354544769650512835129756077090219780041944324110397127825055709616284019427704358820200840506866638310258265609054695138908942336576922863630106745428115502611478539733368316059147489556016996039184151863882642398662733273561472020461144573924082148216848903962452305161225881252223799324478021105398485517051800328269860663502947129873302169111685339892806927885007199633515035567571248695432224386314984149309251388365324977784242159177161118989073587778670341603368094904069245110547370754734067991049762897970812211984473143862211314890119627691033031675300191114888296798341991135996344045333657864068384114228925230907154556697892678873471518413452247345696399826700214144903629390184010244242576563282502074939797574526161046285489062066893083890543876781383148009977396850164783346472402802121983756743945673317878131982463613974288721720106384260294992375909423481674786392352174544319116861046719403283225555570010363724586176121295960015796188160138481447910335962349037974486196226780034921415986172464150541070922341460618282329292037815000857080905577169160414105720222991161890707177611394916787673315874809738407475315780776494784281054114509586229567863845192676585786354529022769157378945016982151649717737578708203611877704303065411451447730018408290685640734080002132820328483548283312340121205082693146134895720228295871747459120453844572298035476881344231097018208612175582505134795833023888424446508235572049410849244280148630780855921434876134912773855994030314524644840260197178554490956602893777941188123944425074916685786939021583665917947371135015731374498601866245628666992086796078488344345324997501533304068648189076600239248521422464676561284234507589677521572109242808427108858328546127124183734021770705101306284361765355775987403145103307866631340095975949715886915421497671671204232312927990975740292136307767625124365016344693926491556330485050497533916934425114495781087938008358719569554670756510762853896526167564740899014037207640490659805426369328061302351779578626127028193802895437186716666717532594440594024661241200374873838995683889129685692080434718720743212482582885469168140266704739595390340786373192498788761945707815139979535794920354576701953664061781564974594807939978316059021362420429954624889965049234859088937986613733447887563304075979399813113991449037317197278570808808607423806308749657170499276713475459905897759750953587807835254919215264158072904862401911902566282290274624089564476355633319085304532339290512901491234111758306173153480807812156889364883381194676012885847974203535107264662566197822407661176536525870598957442766052969768655060794740168757504417793931874757417518871948950894387738778803867615838885140255694527964416585903965751191522669020979505024993888697340693998886560355375447863141375039566011968358835300601820195008080324155450452251783702743558408955019673426580364002029344811161885220838966312712576542574544068167294196491671868142474507887938919940413343058092351776424915543262351128163655985378551654141902853242268773728428078700701888897446962152300946632698173002211904048978501229525454765405054038498612684613859081051755677471677460857479271569324399765262167908398745951855267699971699645992577366063257673826034997460619352853727619885685652114488423645066530874713798603548290094336705722976895505470824816061427067039126177909730441205777355250915932785134034171155685027999913710273297379646948726593403802926446941113187678913818232539152236793423361999778302494966832701693519006525301554055774044586401717533863614540698737709249722908271313522220660406038368246107792974236896669845557964046236835908416365872050371686080408340532434825471139171536354781912410443118805386750459874770730432699778075117861633223260674701818169138006459133817368320298492812236262791446840508544457688546903176769147448290994384355974526936971192560734320091070402462306289094188927771675613126418804309377225588997780340514237579853991088100547238793892344022142614906624365824520718287661080969955310689045889003953251496592297892927359616264747142370382607028471389777927734826193552421407401036274911174106437631322579860108606588146421863139113589709527284072369005505344698540004271687160861574228259823749402588550224961693119719095043661069812054730914000700592473730986072478338754975948462552051735229461321107057105129782343314687913514414672837732842332246113476833598676864380731328194420399197203314011269794302533650999461738821639422252487500061190178037511340876266452190685772367358252892296497669910865056950812278194467877711903038244820196688811973357200345986453128481003180768732267884871927446497737857991232515014838988313567819738872592320781586601679866693706794985418227071223362848880335736339114738046440946103649895010748700689386520824408844525116409759282809569166800015209652803876884332820424413096565205137676502085904592000900028079190071996329179439755155358185971424027050501543772713303850158602416686774964997962506052490980198796828482449923126966829181409847508542782534970002786750228740472587457390797859680929571897022433757293533495806587558146389252620681019995298016282338275460699247895637683858277211739626873510280861556836788871138004823611058925837604018157001139442580656949612717426861472845803143969023581798362184715650462316304914841798135700178489137365991375828280750864286412816938077951651338559409569919546067099975619948771837819590977895451644527780110776632089154042890559196106901928918803061666105348859976328693920062712562774606242550047428581224417723670284265736988190593384874009357277470486526078332450616276652300616663122601393055778648755144757596926303682777806257785960048859662278279075008962292274056130441331855957145510171247503398837592967310470838634104315628271915691125944617859489655061948078576252874075613608450070041465440697612856884134444683931108574072534274021934640552622578098110452216730739818606319829071068339035745742793084178795160900419944961210446378827856519281400334585098500847746203943927717611388739689419716343532578711895385600195430414037847948195997386267670335610143035731220463464318382918064086526750584959908130885963150376525093990616183010966866723192772975143376563469009883921221664946899989442781765190777362676858190352561407331989641953376857808432790236447364380669000049485527910325728222386384030149765637497337240618693642351392653566494970986891056685167806282497523272750548605965931479906789862889323903142026725651505711845920486086315347071799177175030055575907124855896499160346592066154414163499530707850780883320094957421173733404018016589530171975938901916134177412445264332665001360951018406771313313160750172672711950910337843351416774314500956360553230416424426343427999508660997117252706299582215002043437197573561048297332524558109300149508825078070159296170242157312988678096165954592556511009383368293304846645257532157499414943249294308934779285300943439048357036001910378873098770210431143330329816714742522752791941833837985788003665806627469110795294600288868015887014889771592407823602375615005633899828628883739122179360774836065907570222108055868975136240663437812068839917980140474720769673778000633034754780931363584260532234072710657230308726067184138120038009294436887802277834864150695671938431919711335910231185380059919779041843697568340402391699136483792007274301002683424668962065717412282441799656189374347420577578079613200604919719636465393582716273280036776503554901349856847017218313849905612758992956914310226176954543653591155682558958567731153040232146722204468684336534543033682676287533745649905758183517489242130640788347324942582429464894302933342717319224767080318898198088703598577265516925144570444078959130920426363735766057914374759587639373016620478309830704812341515456555339979809885576725679997094281660856370729821054537637630642723533082698136929529628219711822590065675153829436707419396044584436636662552052088533409382448292400054275446045375682846683903723360474764727572060333804744832396849264473830741936457213579566097212699991600597682151134069579296452844663238288113794677480311957962835508100514603414686772357646437416949234467759329299141028059653591716483765386218036640793385572708128975361290477131254276080111935060857873730458781881948017658148864446352401682861268081360899997348837162212055626920345979791835946340653126605844028814332684530566023540382724414974606201683492586289049661013385614037511747778904665224499356000193425014656185505269515261930229671686680117864494405834838698786719845004097737489497684996118747132216448258739439093876181910181315130851004904454171923184913432031614786879928724437114580447417778661142710926791068285162767582665748894922052063068652623505920515738237736319363497065083540739957976943370968804222716240835195406620399450438547433972091313940637887299963989638808550127646572364485995291477912524181179914599613081115261863804781522408393287670115903981182487573554814998360593894765883813026264747457788344762835861293250302971284371693118112580357109043622978810323008145560711691954991306646120434407254378373425195397033923859750095304260238019818987634935367853923339414290958077852640734798276885459808416029592538493871078755166640373181511379750875122399139616983544336875677084853055183102522189534360508787310532556827878660037530579037488201119780170777876173999640951337240541178170379554461372894839474096756271519978540075774326517203310442368544507395939858605299921236590255822100549773654036636853718904367036357178169024436097880180662160704189701680534131940526328917948285640315546270677857933352418149676349864657778676286375067336280496240733746219288618598239589338925321504279439695122575800341629042319386473824298722786878928988306331986619702456217127447292137049852631570760335353251064183529051063963326773239417618951395694280070130865321824056831228859223200212523525563203659641237485593183777556612654755818515021082477559827228872227988235700105610994083327429963918144186334058904223514776148686408669384578922497903031840433308596243607958884830062110620585765875545883187733686113181627682161903433347606267728940589079998902808631808182424216454333491607575519625347161052675377119166104448098525829181802369943408239635692065508291094863079846007419849407808664362382965472608859496925724414742805402788910532470077284883635809560392733971032486184378204243028012639019454374783339415484318309637615775356107659954108008676698281081792374360134763814784095523487597749785932027246829818352476771184567446120473779712022458414811724817020981802652968725386009556949855611373107229160880563086096863360335476995331863437665043082363515790925446119175037209703921274217723359370768019628278449428181167370168639364736566238405844285503347374733175970897782442232151376989633676137091366864675995483486701251501439651208465042748489668531638510594273051160357089415171558953980187632427769148164906503470510974162424176674600184119062576126753083260732475285433691886456925737375849513373418484356583904436593393385903347052488569389840733615392111654939711701640034290114540704730150658296186285457975343339153401024459724831861373728247731496985167517641924418000800104038809867605100542777590272554870644352343399660684701254818587192030588415435583232076356907996601270743510330948984167964351521975375270140108267782132574010604202439328808087120017835913769319993161437362204868439873875940381495985054105493587305757874353412964262840227361537615891125623743390886832248571030258175969961133349624299763353988649532616440433144258239569224226265527957818524881062859889300974441305319657821230105747188935606279326187099086032174978414476538159017495957557105439222997979247366793453658638873463815579185252175936533660340028829576454656187273615365025911278603956713583198637424114865680015000200850345257323847308476223210367008530802112467448814529371468234880077765349115581699180489722698575525920198006460076610147800789721932823130514103845536187123809947199808303411002670843555617648446778877749852115953424012366208538023086718345073294915364337862742226935971382874485868018550922776401021219687098804566822409982225003679210007592713879273758412071790671261247151083346532353275844525059057568528601352820464421549813082758321149281474751935429883352824593807654199207873542235582867438600559301634307948081018779137346717851276997824799127890679618553790513097138824572246744342037869202216652344555429956992650732874072595504625476316407390174217630645957974287219265260907460296133528532173305285586113213368713761168866806058555039677294641934044924648358011909705405456304765455775891306570016419248666803009035960895685189079987180181587311208793302212686246506462095179056098878711443826008913666051260456241310836470390248914923823537544021262029408238635482456624819879822433911099150770071015600010233608873441263856915763965461898016579611336127294208357501635497044340965425615980175446554035177837985800821388314585949048106486857094292358848927996540844129945118778300468547685018930037959894146320230832605095504454192445424820389415750734695471334651814023474227160442607193483693809706223302971110624630472551806483890867613760378158267541332277177806807814925034576974851955400657956168511514606667553433628057635689185870219787820585989620892246029332869685248180405901971509609521123158656630411579654190777727078409090912986771920013038966503413697569812877476994108887801194026752490969431173002757010914537157062899758008797740872780925265172793444244288712151003922066403058194414028471673993477494800341775749444905667759166445382120476988771675987727223123045486414780598202556212369733163211455061754805918799266410563524514821937920746110519853828184064515663834914639565573832793735820858567700628999288988494658820782891924438834621998278667570227768823943096276598173213293941296886440055434299376907257787769684441281092517975754754734489671567796921265458400252330018454790853039595599810701031293914916679741084897075687658235978490742422739978112951339602121786982537457117662174113798938294517489599

set_option maxRecDepth 100000 in
theorem identZ_x1296 : single 0 cD_x1296 * toL (lH 1296 130 121) * toL lh_x1296 ^ 2 =
      (toL (lG 1296) * toL lh_x1296 * th px (toL lR1_x1296) - toL lR1_x1296 * th px (toL (lG 1296) * toL lh_x1296)) +
      (toL (lG 1296) * toL lh_x1296 * th py (toL lR2_x1296) - toL lR2_x1296 * th py (toL (lG 1296) * toL lh_x1296)) +
      (toL (lG 1296) * toL lh_x1296 * th pz (toL lR3_x1296) - toL lR3_x1296 * th pz (toL (lG 1296) * toL lh_x1296)) :=
  ident_of_kron cD_x1296 (lH 1296 130 121) lh_x1296 (lG 1296) lR1_x1296 lR2_x1296 lR3_x1296 (-1,-1,-1) (13,13,1) 43 43
    (2 ^ 207) (by norm_num) 1893 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_x1296 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_x1296.natAbs * (-514147280633856 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG 1296) ^ m * toL (lH 1296 130 121) : L ℤ) :=
  ctdiv_of (lG 1296) (lH 1296 130 121) cD_x1296 (-514147280633856) (12,0,0) (1,-1,0) 1 13 lh_x1296 lr_x1296 lR1_x1296 lR2_x1296 lR3_x1296
    identZ_x1296 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = 1296 at every prime not dividing x (every prime of `D c = 514147280633856` divides x). -/
theorem row_x1296 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 1296 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((130 * k + 121 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 1296 k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_x1296.natAbs * (-514147280633856 : ℤ).natAbs :=
    not_dvd_bad 1296 p (cD_x1296.natAbs * (-514147280633856 : ℤ).natAbs) 22 hp hpx (by decide +kernel)
  exact local_of_ctdiv 1296 130 121 p hp (fun s m hs => ctdiv_x1296 p s m hp hbad hs) n r hn

end A202750

theorem OMA.solution : OMA.R_oeis_a202750_R1_H4_R1.H3 := by
  unfold OMA.R_oeis_a202750_R1_H4_R1.H3
  exact A202750.row_x1296
