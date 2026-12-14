import OMAReductions.R_oeis_a337332_R1

-- Step oeis-a337332.R1.H1. Credit: @MK-Henry

/-! Divisibility of S(n) = sum_{k<n} (-1)^k (4k+1) 48^(n-1-k) a(k) at every prime power dividing n.

Method (localised Laurent certificate, no power series, no number field):
* L = 8(1+t)(1+V)^2/V - (1+t)^2(1+U)^2/(tU), G = L - 48, H = -3G - 192. Then (-1)^k a(k) = CT(L^k), and
  S(n) = sum_J C(n,J) 48^(n-J) (4 J (c_(J-1) + 48 c_(J-2)) + CT(G^(J-2) H)), c_j = CT(G^j), so p^r | n follows from
  p^s | CT(G^(J-2) H) for all J with p^s | J (term_dvd).
* A pole factor h in t, U (the norm of the plane curves carrying the two extra Neron-Severi classes of the CM fibre)
  and Laurent polynomials R_1, R_2, R_3 satisfy D H h^2 = sum_i (G h theta_i R_i - R_i theta_i (G h)) with D = 1,
  theta_i = x_i d/dx_i. The identity is checked by the kernel through a Kronecker substitution (one integer
  identity, plus support and coefficient bounds that make it injective).
* Over ZMod (p^s) the truncated inverse of h at the corner (coefficient 1) gives CT(G^m H) = (m + 2) X for every
  prime p; error terms have negative weight.
-/

-- ===== ACore =====
/-! Laurent polynomials in three variables over a commutative ring, Euler operators, support bounds,
the l1 norm, list data and the Kronecker evaluation. -/

namespace A337332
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

end A337332

-- ===== ACert =====
/-! The localised certificate argument over an arbitrary commutative ring, without power series:
the inverse of the pole factor `h` is truncated at a corner, the error has very negative weight.
General weight `wt w` (a linear form), corner monomial `v`, weight bounds `K` for `G`, `H` and `KR` for the
`R_i`. -/

namespace A337332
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

end A337332

-- ===== AIdent =====
/-! From an integer identity of Kronecker values (checked by the kernel) to the certificate identity
in the Laurent ring. All lists lie in one box `[lo, hi]`; the difference of the two sides then lies in
`[3 lo, 3 hi]`, where `m ↦ m.1 + d1 m.2.1 + d1 d2 m.2.2` is injective as soon as `3 (hi - lo) < d`. -/

namespace A337332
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

end A337332

-- ===== AFinal =====
/-! The certificate over `ZMod (p^s)` for every prime `p` not dividing `D·c` (`c` the corner coefficient). -/

namespace A337332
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

end A337332

-- ===== ACt =====
/-! From the sum `S(n) = Σ_{k<n} (-1)^k (4k+1) 48^(n-1-k) a(k)` to constant terms:
`L = 8(1+t)(1+V)^2/V - (1+t)^2(1+U)^2/(tU)`, `G = L - 48`, `H = -3 G - 192`;
`(-1)^k a(k) = CT(L^k)`, `S(n) = Σ_J C(n, J) 48^(n-J) (J·4·α_J + β_J)` with `β_J = CT(G^(J-2) H)`. -/

namespace A337332
open AddMonoidAlgebra Polynomial Finset

def lt1 : List (V × ℤ) := [((0,0,0),1),((1,0,0),1)]
def lU1 : List (V × ℤ) := [((0,0,0),1),((0,1,0),1)]
def lV1 : List (V × ℤ) := [((0,0,0),1),((0,0,1),1)]

/-- `L` as a list. -/
def lL : List (V × ℤ) :=
  lmul [((0,0,0),8)] (lmul lt1 (lmul (lmul lV1 lV1) [((0,0,-1),1)])) ++
  lmul [((0,0,0),-1)] (lmul (lmul lt1 lt1) (lmul (lmul lU1 lU1) [((-1,-1,0),1)]))

/-- `G = L - 48`. -/
def lG : List (V × ℤ) := lL ++ [((0,0,0),-48)]

/-- `H = -3 G - 192`. -/
def lH : List (V × ℤ) := lmul [((0,0,0), -3)] lG ++ [((0,0,0), -192)]

/-- The coefficient at `m` as an additive map. -/
noncomputable def cfm (m : V) : L ℤ →+ ℤ where
  toFun f := f.coeff m
  map_zero' := rfl
  map_add' _ _ := rfl

lemma toL_two (e : V) (a : ℤ) : (toL [((0,0,0),1),(e,a)] : L ℤ) = single e a + 1 := by
  rw [toL_cons, toL_cons, toL_nil, one_def]
  simp only [Int.cast_id, Prod.mk_zero_zero, add_zero]
  rw [add_comm]

lemma single_zero_eq (c : ℤ) : (single ((0,0,0) : V) c : L ℤ) = (c : L ℤ) := by
  rw [intCast_def]; simp [Prod.mk_zero_zero]

lemma toL_one (e : V) (a : ℤ) : (toL [(e,a)] : L ℤ) = single e a := by
  rw [toL_cons, toL_nil, add_zero]; simp

lemma pow_binom (e : V) (a : ℤ) (k : ℕ) :
    (single e a + 1 : L ℤ) ^ k = ∑ u ∈ range (k + 1), single (u • e) (a ^ u * (k.choose u : ℤ)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro u _
  rw [one_pow, mul_one, single_pow, natCast_def, single_mul_single, add_zero]

/-- `L = 8 E1 E3^2 y3^(-1) - E1^2 E2^2 x^(-1) y^(-1)`. -/
lemma L_eq : (toL lL : L ℤ) = (8 : L ℤ) * ((single (1,0,0) 1 + 1) * ((single (0,0,1) 1 + 1) ^ 2 * single (0,0,-1) 1)) -
    (single (1,0,0) 1 + 1) ^ 2 * (single (0,1,0) 1 + 1) ^ 2 * single (-1,-1,0) 1 := by
  have h1 : (toL lt1 : L ℤ) = single (1,0,0) 1 + 1 := toL_two _ _
  have h2 : (toL lU1 : L ℤ) = single (0,1,0) 1 + 1 := toL_two _ _
  have h3 : (toL lV1 : L ℤ) = single (0,0,1) 1 + 1 := toL_two _ _
  rw [lL, toL_append, toL_lmul, toL_lmul, toL_lmul, toL_lmul, toL_lmul, toL_lmul, toL_lmul, toL_lmul, toL_lmul,
    toL_one, toL_one, toL_one, toL_one, h1, h2, h3]
  simp only [single_zero_eq]
  push_cast
  ring

lemma G_eq : (toL lG : L ℤ) + 48 = toL lL := by
  rw [lG, toL_append, toL_one, single_zero_eq]
  push_cast
  ring

lemma H_eq : (toL lH : L ℤ) = (-3 : L ℤ) * toL lG + (-192 : L ℤ) := by
  rw [lH, toL_append, toL_lmul, toL_one, toL_one, single_zero_eq, single_zero_eq]
  push_cast
  ring

lemma cfm_single (m m' : V) (r : ℤ) : cfm m (single m' r) = if m' = m then r else 0 := coeff_sgl m' m r

lemma nsmul_e1 (u : ℕ) : u • ((1,0,0) : V) = ((u : ℤ), 0, 0) := by simp [Prod.smul_mk]
lemma nsmul_e2 (u : ℕ) : u • ((0,1,0) : V) = (0, (u : ℤ), 0) := by simp [Prod.smul_mk]
lemma nsmul_e3 (u : ℕ) : u • ((0,0,1) : V) = (0, 0, (u : ℤ)) := by simp [Prod.smul_mk]

/-- Coefficient of a product of three binomial expansions. -/
lemma coeff_triple (a b c i j l : ℕ) (hi : i ≤ a) (hj : j ≤ b) (hl : l ≤ c) :
    (((single (1,0,0) (1:ℤ) + 1) ^ a * (single (0,1,0) (1:ℤ) + 1) ^ b * (single (0,0,1) (1:ℤ) + 1) ^ c :
      L ℤ)).coeff ((i : ℤ), (j : ℤ), (l : ℤ)) = (a.choose i : ℤ) * (b.choose j : ℤ) * (c.choose l : ℤ) := by
  rw [pow_binom, pow_binom, pow_binom, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hc : ∀ f : L ℤ, f.coeff ((i:ℤ),(j:ℤ),(l:ℤ)) = cfm ((i:ℤ),(j:ℤ),(l:ℤ)) f := fun f => rfl
  rw [hc]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, single_mul_single, nsmul_e1, nsmul_e2, nsmul_e3, cfm_single]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single j]
      · simp only [Prod.mk_add_mk, add_zero, zero_add, if_true]
        ring
      · intro w _ hw
        rw [if_neg]
        intro h
        apply hw
        simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
        tauto
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      intro h
      apply hv
      simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
      tauto
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) h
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
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h

/-- `ct (f * x^(-i) y^(-j) z^(-l)) = coeff f (i,j,l)`. -/
lemma ct_shift (f : L ℤ) (i j l : ℤ) : ct (f * single (-i, -j, -l) (1:ℤ)) = f.coeff (i, j, l) := by
  rw [ct_apply, coeff_mul_single_apply]
  simp

lemma ct_intCast_mul (a : ℤ) (f : L ℤ) : ct ((a : L ℤ) * f) = a * ct f := by
  rw [ct_apply, ct_apply, intCast_def, coeff_single_mul_apply]
  simp

/-- `CT` of one mixed term. -/
lemma ct_term (i j : ℕ) :
    ct (((single (1,0,0) (1:ℤ) + 1) ^ (2 * i + j) * (single (0,1,0) (1:ℤ) + 1) ^ (2 * i) *
      (single (0,0,1) (1:ℤ) + 1) ^ (2 * j)) * single (-(i : ℤ), -(i : ℤ), -(j : ℤ)) 1 : L ℤ) =
    ((2 * i + j).choose i : ℤ) * ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) := by
  rw [ct_shift]
  exact coeff_triple _ _ _ i i j (by omega) (by omega) (by omega)

lemma term_eq (m j : ℕ) :
    ((single (1,0,0) (1:ℤ) + 1) ^ 2 * (single (0,1,0) (1:ℤ) + 1) ^ 2 * single (-1,-1,0) (1:ℤ) : L ℤ) ^ m *
    ((8 : L ℤ) * ((single (1,0,0) (1:ℤ) + 1) * ((single (0,0,1) (1:ℤ) + 1) ^ 2 * single (0,0,-1) (1:ℤ))) : L ℤ) ^ j =
    ((8 ^ j : ℤ) : L ℤ) * (((single (1,0,0) (1:ℤ) + 1) ^ (2 * m + j) * (single (0,1,0) (1:ℤ) + 1) ^ (2 * m) *
      (single (0,0,1) (1:ℤ) + 1) ^ (2 * j)) * single (-(m : ℤ), -(m : ℤ), -(j : ℤ)) 1) := by
  have s1 : (single (-1,-1,0) (1:ℤ) : L ℤ) ^ m * single (0,0,-1) (1:ℤ) ^ j = single (-(m : ℤ), -(m : ℤ), -(j : ℤ)) 1 := by
    rw [single_pow, single_pow, single_mul_single]
    simp [Prod.smul_mk]
  rw [← s1]
  push_cast
  generalize (single (1,0,0) (1:ℤ) + 1 : L ℤ) = E1
  generalize (single (0,1,0) (1:ℤ) + 1 : L ℤ) = E2
  generalize (single (0,0,1) (1:ℤ) + 1 : L ℤ) = E3
  generalize (single (-1,-1,0) (1:ℤ) : L ℤ) = s12
  generalize (single (0,0,-1) (1:ℤ) : L ℤ) = s3
  ring

lemma aux_neg {R : Type*} [CommRing R] (P Q Y c ch : R) (m j : ℕ) (h : P ^ m * Q ^ j = c * Y) :
    (-P) ^ m * Q ^ j * ch = (-1) ^ m * ch * c * Y := by
  calc (-P) ^ m * Q ^ j * ch = (-1) ^ m * (P ^ m * Q ^ j) * ch := by rw [neg_pow]; ring
    _ = (-1) ^ m * ch * c * Y := by rw [h]; ring

/-- `CT(L^k) = (-1)^k a(k)`. -/
theorem ct_L_pow (k : ℕ) : ct ((toL lL : L ℤ) ^ k) = (-1 : ℤ) ^ k * OMA.S_oeis_a337332.a k := by
  have hL : (toL lL : L ℤ) = -((single (1,0,0) (1:ℤ) + 1) ^ 2 * (single (0,1,0) (1:ℤ) + 1) ^ 2 * single (-1,-1,0) (1:ℤ) : L ℤ) +
      ((8 : L ℤ) * ((single (1,0,0) (1:ℤ) + 1) * ((single (0,0,1) (1:ℤ) + 1) ^ 2 * single (0,0,-1) (1:ℤ))) : L ℤ) := by
    rw [L_eq]; ring
  rw [hL, add_pow, map_sum]
  unfold OMA.S_oeis_a337332.a
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
  have e1 : m + j - m = j := by omega
  have e2 : 2 * (m + j) - 2 * m = 2 * j := by omega
  have e3 : m + j + m = 2 * m + j := by omega
  rw [e1, e2, e3]
  rw [aux_neg _ _ _ _ (((m + j).choose m : ℕ) : L ℤ) m j (term_eq m j)]
  have h3 : ((-1 : L ℤ) ^ m * (((m + j).choose m : ℕ) : L ℤ) * ((8 ^ j : ℤ) : L ℤ)) =
      ((((-1) ^ m * (((m + j).choose m : ℕ) : ℤ) * 8 ^ j : ℤ)) : L ℤ) := by push_cast; ring
  rw [h3, ct_intCast_mul, ct_term]
  push_cast
  rw [pow_add, show ((-8 : ℤ)) ^ j = (-1) ^ j * 8 ^ j by rw [← mul_pow]; norm_num]
  have hj : ((-1 : ℤ) ^ j) * ((-1 : ℤ) ^ j) = 1 := by rw [← mul_pow]; norm_num
  generalize ((-1 : ℤ) ^ j) = sj at hj ⊢
  linear_combination (-((((m + j).choose m : ℕ) : ℤ) * (((2 * m + j).choose m : ℕ) : ℤ) * (((2 * m).choose m : ℕ) : ℤ) *
    (((2 * j).choose j : ℕ) : ℤ) * (-1) ^ m * 8 ^ j)) * hj

/-! The binomial reduction -/

noncomputable def Sp (n : ℕ) : ℤ[X] := ∑ k ∈ range n, (X + C (48 : ℤ)) ^ k * C ((48 : ℤ) ^ (n - 1 - k))

noncomputable def Qp (n : ℕ) : ℤ[X] := ∑ i ∈ range n, C ((n.choose (i+1) : ℤ) * (48 : ℤ) ^ (n - 1 - i)) * X ^ i

noncomputable def Fp (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range n, C (((4 * k + 1 : ℕ) : ℤ)) * ((X + C (48 : ℤ)) ^ k * C ((48 : ℤ) ^ (n - 1 - k)))

lemma Sp_eq_Qp (n : ℕ) : Sp n = Qp n := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  have h1 : X * Sp n = (X + C 48) ^ n - C (48 ^ n) := by
    have := geom_sum₂_mul (X + C (48 : ℤ) : ℤ[X]) (C 48) n
    rw [add_sub_cancel_right, ← C_pow] at this
    rw [Sp, mul_comm X, ← this]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← C_pow]
  have h2 : X * Qp n = (X + C 48) ^ n - C (48 ^ n) := by
    rw [add_pow, Finset.sum_range_succ', Qp, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
    rw [← C_pow, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    have : n - (i + 1) = n - 1 - i := by omega
    rw [this, ← C_pow]
    simp only [map_mul, map_natCast, map_pow]
    ring
  rw [h1, h2]

lemma Fp_eq (n : ℕ) : Fp n = C 4 * (X + C 48) * derivative (Sp n) + C 1 * Sp n := by
  rw [Fp, Sp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hd : derivative ((X + C (48 : ℤ) : ℤ[X]) ^ k * C ((48 : ℤ) ^ (n - 1 - k))) =
      C (k : ℤ) * (X + C 48) ^ (k - 1) * C ((48 : ℤ) ^ (n - 1 - k)) := by
    rw [derivative_mul, derivative_C, mul_zero, add_zero, derivative_X_add_C_pow]
  rw [hd]
  have hk : (X + C 48) * (C (k : ℤ) * (X + C 48) ^ (k - 1) * C ((48 : ℤ) ^ (n - 1 - k))) =
      C (k : ℤ) * (X + C 48 : ℤ[X]) ^ k * C ((48 : ℤ) ^ (n - 1 - k)) := by
    rcases k with _ | k
    · simp
    · rw [show k + 1 - 1 = k by omega, pow_succ]; ring
  have hc : C (((4 * k + 1 : ℕ) : ℤ)) = C 4 * C (k : ℤ) + C 1 := by
    push_cast; simp only [map_add, map_mul, map_one, map_ofNat]
  rw [hc]
  linear_combination (-C (4 : ℤ)) * hk

lemma Fp_formula (n : ℕ) : Fp n = ∑ i ∈ range n, C ((n.choose (i+1) : ℤ) * (48 : ℤ) ^ (n - 1 - i)) *
    (C (4 * (i : ℤ) + 1) * X ^ i + C (4 * (i : ℤ) * 48) * X ^ (i - 1)) := by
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
  have hk2 : C (48 : ℤ) * (C (i : ℤ) * X ^ (i - 1)) = C (48 * (i : ℤ)) * X ^ (i - 1) := by
    simp only [map_mul]; ring
  have e1 : C (4 * (i : ℤ) + 1) = C 4 * C (i : ℤ) + C 1 := by simp only [map_add, map_mul, map_ofNat, map_one]
  have e2 : C (4 * (i : ℤ) * 48) = C 4 * C (48 * (i : ℤ)) := by simp only [map_mul]; ring
  rw [e1, e2]
  linear_combination (C 4 * C ((n.choose (i+1) : ℤ) * (48 : ℤ) ^ (n - 1 - i))) * hk +
    (C 4 * C ((n.choose (i+1) : ℤ) * (48 : ℤ) ^ (n - 1 - i))) * hk2

/-- `ψ(f) = CT(f(G))`. -/
noncomputable def ψ (f : ℤ[X]) : ℤ := ct (aeval (toL lG : L ℤ) f)

lemma ψ_C_mul (a : ℤ) (f : ℤ[X]) : ψ (C a * f) = a * ψ f := by
  rw [ψ, ψ, map_mul, aeval_C, eq_intCast, ct_intCast_mul]

lemma ψ_sum (s : Finset ℕ) (f : ℕ → ℤ[X]) : ψ (∑ i ∈ s, f i) = ∑ i ∈ s, ψ (f i) := by
  rw [ψ, map_sum, map_sum]; rfl

lemma ψ_add (f g : ℤ[X]) : ψ (f + g) = ψ f + ψ g := by
  rw [ψ, ψ, ψ, map_add, map_add]

lemma ψ_mul_C (a : ℤ) (f : ℤ[X]) : ψ (f * C a) = a * ψ f := by rw [mul_comm, ψ_C_mul]

lemma ψ_L (k : ℕ) : ψ ((X + C 48) ^ k) = (-1 : ℤ) ^ k * OMA.S_oeis_a337332.a k := by
  rw [ψ, map_pow, map_add, aeval_X, aeval_C, eq_intCast]
  have : (toL lG : L ℤ) + ((48 : ℤ) : L ℤ) = toL lL := by rw [← G_eq]; push_cast; rfl
  rw [this, ct_L_pow]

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
theorem local_of_ctdiv (p : ℕ) (hp : p.Prime)
    (hct : ∀ s m : ℕ, p ^ s ∣ m + 2 → (p : ℤ) ^ s ∣ ct (toL lG ^ m * toL lH : L ℤ)) :
    ∀ n r : ℕ, p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
      (-1 : ℤ) ^ k * (4 * k + 1) * 48 ^ (n - 1 - k) * OMA.S_oeis_a337332.a k := by
  intro n r hn
  have hsum : ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (4 * k + 1) * 48 ^ (n - 1 - k) * OMA.S_oeis_a337332.a k =
      ψ (Fp n) := by
    rw [Fp, ψ_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ψ_C_mul, ψ_mul_C, ψ_L]
    push_cast
    ring
  rw [hsum, Fp_formula, ψ_sum]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [ψ_C_mul, ψ_add, ψ_C_mul, ψ_C_mul]
  have hcm : ∀ m, ψ (X ^ m) = ct ((toL lG : L ℤ) ^ m) := fun m => by rw [ψ, map_pow, aeval_X]
  rw [mul_comm ((n.choose (i+1) : ℤ)) ((48 : ℤ) ^ (n - 1 - i)), mul_assoc]
  apply Dvd.dvd.mul_left
  rcases i with _ | i
  · have h0 : (p : ℤ) ^ r ∣ (n : ℤ) := by exact_mod_cast hn
    have h1 : ψ 1 = 1 := by rw [ψ, map_one]; simp [ct_apply, one_def, coeff_sgl]
    simp [h1]
    exact h0
  · have hB : ∀ s : ℕ, p ^ s ∣ (i + 1) + 1 →
        (p : ℤ) ^ s ∣ (3 * ψ (X ^ (i+1)) + 192 * ψ (X ^ i)) := by
      intro s hs
      have h := hct s i hs
      have e : (toL lG : L ℤ) ^ i * toL lH =
          ((-3 : ℤ) : L ℤ) * toL lG ^ (i+1) + ((-192 : ℤ) : L ℤ) * toL lG ^ i := by
        rw [H_eq]; push_cast; ring
      rw [e, map_add, ct_intCast_mul, ct_intCast_mul] at h
      rw [hcm, hcm]
      have : (3 * ct ((toL lG : L ℤ) ^ (i+1)) + 192 * ct ((toL lG : L ℤ) ^ i)) =
          -((-3) * ct ((toL lG : L ℤ) ^ (i+1)) + (-192) * ct ((toL lG : L ℤ) ^ i)) := by ring
      rw [this, dvd_neg]; exact h
    have := term_dvd p r n (i+1) hp hn hi' (4 * (ψ (X ^ (i+1)) + 48 * ψ (X ^ i)))
      (3 * ψ (X ^ (i+1)) + 192 * ψ (X ^ i)) hB
    obtain ⟨q, hq⟩ := this
    refine ⟨q, ?_⟩
    rw [← hq]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- One data entry: bits 0..14 exponent (x+10) + 32 (y+10) + 1024 (z+10), then the zigzag coefficient. -/
def decE (e : ℕ) : V × ℤ :=
  ((((e % 32 : ℕ) : ℤ) - 10, (((e / 32) % 32 : ℕ) : ℤ) - 10, (((e / 1024) % 32 : ℕ) : ℤ) - 10),
    if (e / 32768) % 2 = 0 then (((e / 32768) / 2 : ℕ) : ℤ) else -((((e / 32768) / 2 : ℕ) : ℤ) + 1))

/-- `k` entries of `w` bits each, lowest first. -/
def dec (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE (N % 2 ^ w) :: dec w k (N / 2 ^ w)



end A337332

-- ===== AData_g2 =====
/-! A337332 part 2: certificate data generated by gen/gen_row337.py from cert_a337332.json.
`D = 1` ({}), corner (0, 0, 0) with weight (-1, -1, 0) and coefficient 1; lists encoded as natural
numbers (`dec`, 372 bits per entry). -/

namespace A337332
open AddMonoidAlgebra

def cD_g2 : ℤ := 1

def lr_g2 : List (V × ℤ) := dec 372 63 4090019605554218400666894705963030668025261143793714314379108790401596346761794389991112437566448169552922412556104167763582574361321146864388923125577524573147858248941543385970470280091627633993266118313738957788980871705634797852181165146969286743686718945577776311099946708919390104807606095473910107844837345633571436337844527263094142356565757565756675351999133219296758538275760899799884217685727037574501029808118760337358718623794108980708020156429818060776063111702971009901991437850290707529896134318089067762498868455722257323881677412755377999294364212884060339697318786017455997903519646370428793038273849759090306944985914713659092299119619626295538573489708470872511338656080033503445505364261484193725065867537486374713963094517192594235817439947334990313505994232031889247901906597029486231152432997229151388258108824374275988558626241694729325656878993556747835618770290495979640538357367590082263248878109853250343365420891352449285144499453525767359527606219366821935817416261845721505221415198781510048073341000952532244964438615785037074748036952616947286647558131782638305698367392702491048645568035022960527327031956453578172322065352716544508845481851857754872690724118260723730492785423732612805424185856782989782817974900711672547083000291528162166865320487875839549220849452437090594948929728964602328316861464655160095962656427441822831085033765158442310077493471845351419286126006023956390652853088607993381585884627024354927909617585517977687854225649668151897386469292557998622888058548806564373553391531513640662603086411900186569101057746956124735906073096497836687958668009960305587499695135187715323631176157534922939413893041469501629303252274058249739910695732924577972493292274361458228474013394086268179120223538189408123483758716718617396457224904129129457563725905254007542732634018781129987600522482912187165112429388282363965732902820349699595365834423126139216245036587093863923372241373290531245988624614118816980199706547984801636112275711292142506102295443396388027437528288621045555865379958760854817944306471996115279332767901452004836027790196221143121854042552129406498790932325549928837249176265319564800798814937660456552503087187517541720027340280037859636521361852192306854372577101650839381213383525192147628031139003974286598353802211264438747206610945578570135218443490299145064183529953017904184348430620315350985088891948988174193570734524682244532352283061135597274016205379637584097511308082694864953312655716878516551973314688878113206749418951052434576537236229941620109592190187641207790027388623486450507154377807111028439774845918341995634458852493511543011318143933135587974478531411140848545395849742673484031445665741840142788935395904406869945006924549500495955080791850029543304850442969788458448051735992095477663317401011505260029615680206552853697188915372645874124062180922655725069514040748866964512900779423770202036102585917876356748272091967675823062037891648330208800484056399954889540618997520852252329822215230053326300924659821217132065066061644756253126195286590252363559794926422523804097834263323619692585512107457519307287097437555894316846278709886296674244588145089062235075309993043162805560684482783404626407118669995317620023009840974304950918668451460960579024243510362504099315175457210971508619735102416803967126436071262654572318212134036158273627773618771334701319355916313418435832150522990783172035931776489420855712274317232798025817818049611251446179947344760409876609156796839758781547059831921523916502702955203077882729865500069205920149946344838066982487854136500133936941311947238546100071769696840948904247478070331455601798212348615527731628552525561968245462741895783232505479843997349194797161331906727701509943354877931815194301790567466360980605992579999475344305241134403268810150660856130237831486655661847134562450425102012107207370820054236539849810804320018014623592439352955276623674534728145187960960866141350956251479740416962569146399593196732459375241220126733106141138508786495644214364864920363270976262569664818406455841302422418197014787350630583077991241856149488655488181920624064633044778103500478051563088145362072689067126795160081913652165422933375160535774996551286889243821178669466972923375503152771340349054958829053500474972883156660520553601962916385620091743459897444421047222965719878161600817176996839437936607137924048125930130372724468060810156025491852299421119013314846578633933394129996496443847104628557879845296939458980066133035977045928614913336281194537790856630397206850770774795295312497010854698901929226645337522383117823845497963616771624838694171203785315329094864687199503912212133513199014496308935584131577001379107289958642859907973990669510546247367596776560832819847230401671824334264410182280530859963969251637923490428092453873294940381148816834045369886150956631308481180793582510746400799236537099238152817798481773101327680779434610982420237653815105918120327895485755008643397773835409587296299280515322273420268029959166069579132808392453875098350782318649691146618634300736969400918441551980719749013734999082232544288362638726674291184191371713367651809466508029999700382654200468685006553377656715590872082283301596161648464747283475337518339836738735347886371718035162978562999831886886068326182142770329213627438003651874274845928541813629576074913944230756234371438245513505820384295633342499503072013254372149488824136938460856611623928772755045139628810801379665318034353427665338829658943354886712115533468659428104858767019374920109507207437987077440330324802049986476572317298927117814719292227529270699648630215202003157230679980406327962437951133721749899905521711328046368109511258335100622601248763363766458820784337022234860626176324966759925904628004084637410326951420023452863994703457481657528201301238036055306602048119385471257879968011739651853801907192672305261809264664157692487953010399491362097619452159589706477269804084381699890737562699391104815615743153461803271341155857234675209696032850604566204404889061711127923353388956316640185673384567289525846057204055558930564286392615565224064244323638743493465342899133304538027672009847220407910138256306718665731740103048248820217209161355263525798711442506316324676857202244253625754467900746471181360611330306987602639046187856958389615424586427089593288160214306715936914134250297521363976591236722433822544188560904333805085116358526253788983540758304790542224648400174739106469650372439809709647922288548106698502124856636914561545703111763798317814707302350872622831799002958059844381336553482640068150273364746319091932999018488906235104258691383558929080890706086821401637211217160038854870483476550304257642458810607154555059010262941684410603761644361682951760913732730262339519140879122948743026938302709364122281572360551523557097478979459065436671623557227573493518749697166212061433099515797050343353555477654258882497053589850742932999379973665272932871692815507042890521562094133553514

def lh_g2 : List (V × ℤ) := lmul [((0,0,0), 1)] (((0,0,0), 1) :: lr_g2)

def lR1_g2 : List (V × ℤ) := dec 372 315 1053435375973601897327231319491550884699351056509540462181309321899136254302017196158563867081225182744323492872593604640157498680587887561295710048334574282548894858447079995933611772404955317197898871807574599646499272036971111325025856323294425380200926066375286306148792289705617430655586299398261467207745432428854657872245578938783707929317397571857990146977397873999329678904282573703049131050219697998857775098207945537879901386045192480415848713666450362441128279404435911203108942763840314207619123865050602175383714811653268815293312331405814966685238700608772927258544950068576032643395983615915093420894501344264831640573635472185596024083775551183733471572928299303470616402635025644413008495996501590318470198864580555818799426289759559356574971012638655328828064707441228435443098361046991445992774830039216166281945949471895334548018811235558491273260681487010349155627135030528062158672932614819473437926232233509109393247389477568697640088779775157926501820506129005898699409019767251064306487705016294674634396451045265888352694326728027852614933587992556205837780817191452579528124499882908279596078166245301387181031078578884524823644078471472834366401925034862529615361805383565292439807432426412684081543263619625020176879508158947564171749920331493717732385954537182018509543027464758033826531569350820576003589667542579405952932160292719315308769510426378489459119174798062940629142432204431143498258066179817192600467900230205177458401793536033417651518590544295553091380790910294386569075178214640343876866747590437469711123760195236197733678182832070049937549471011457182332498117892422972624320751037327761045822111743767276881150195078534272531815965619222888369110876411747870508667336995715187574728087154253467358018332995970637555340094455467687619009286704100128446627821344998111987086244377895875301247390596759158419064560013936606072968956174749433852751353779772352412235501684914922229806412722037996163268516877628145752328670045873798536187545168299348312576558815126238359155758942717186757137885003301347689750050549947816637983439229530445703618482278818250076018089720083625754660686351294558177079630038458999744857740675742120458369487352120493931245515687323490330567497500544633722083684973069996145900230096584613454869184854583622751364456761917569574344047960605905279200815221882795593942241982321720831743053744166251401515308842567428585450683685610057156765672074529003760574800429562428584771654093551136447403964096114252994035473917427125682690588932379993947754307082354764689779706811318124002342157187758068186950789408226418422182470180087447945091036385239751613983627071364198120756809628125420096174619567002245525312615772189281738079590563810150405192948265975034689477982654362437733595090923776878520261497600343761203270505334552269248498238231022126985206265254221224466509176688742599559334897145856247290477014841478684521503818316935737287877157061770209540288984356535653339880580568571209249095030533258261777468496809956403949509712635847893511951953306579831586691858075705668429456499285351874631121961430975753089659966033578904164775749109726841464972462848675097319454438847170886532654911440146926638368681901816195045028301114689446546202760799364465556248549630099401492645388212204596008602754938783152309030120634692097495407701849218702486771443600854691454902611906489135223075102905656045216735068817737505238639925805803705994824212618465454464646761794218802373209745069479228037613202747828011494875807027448556008087406692026652871298424247724424336704280190109196733437268237012464755898932558292023301981362825480900611004097747444271209626425592580756312053870297488906275994144441228182086077441743712084386341431861199887867563506755747166476415900598141493603225298480680282832157144053502393899294674832341937804241503607795843580339965366375750399116426307540792556988174572676196861127362465942665754423452833149550089285709191934421772839286692259224587852489208155742504945806511766575380037984550017169289347902669238675293923624590418450495137484462767774511172709677642958394729446979946706795810430282281967409619505423739783865204683913317815671295336902711478017568875840155167898359121540818654598945275316398429696671224987817496639747947664565981691877504092766508073514975205807335609870856467087856981399908321673881511467822160626293533146656059085164560207164727292725665696817305354796906177591260843768002553717875593166250865870502067815072636700867234830198386458166259622567169573153844436675197920563363308592247379064239643117183572352087948698575319789167317072316216866030543470359735998643510160868493946320951116022107261376709148251778398361147502213192526524891241738460926385183897263963238375471558985568707556854852386878325458437523073153401170099372131272807566361030383855266282186988091610681511174421972492659147100949146294780113629000175566445911726794095391151453045685070405457997625859637778112780802461457268457310972788147743696725738298786490393060367464078755003772669424020329625552811236790468789622266195084669185039322910714963697994754110224970331024034825136945772033003594063341326853761039126161383263252461567896949515601493628030884808519502467720726851384324256091013581497556786677905652761266001461565794915904502872464500389474020547637513084607756265745501760049570351140971006226605669168126466148968742447554285086483831037149544140525651273047621673107809851516682145871415290002364148752442706838391148968071264284823406092303267436637251103174577082274021992906535598253438729984871553737161107647201836810779054373201247255516431667755352403600121203977338699055512630662086159472566905675976316552832411939757488428414384163550785359527114139472341512523561208556080394572191002080513978423310604133575651880380842286608448098890965682267238042533283729621830694658041332807968558855536837290209998540140400884569059871997875685480766651903640238094407180978465927800953154846944297870130958364493819949389911990731765063407772129307652297531060794231291814994789484894995005690956476351921474412972875202433766957550741143485968421385700698228276009971050369098246534763237033475639968658216522966063666907373067786435065378280039530088405335453438053696751704700214090557880676397117510760870211881065203265976859880201630313351885444151726701511556430517211007901679346176102982975054874116441772778372558307458052749101862134226784769403840773377376586375051236618412926666291705335912843941727477530541932732357984188444941278928680955704172196660750828211523373338667347713464994177648391419217293355138468597129461063988431390130328608893066560252855681983730950280360999126947124621787805807565823138254535019318203671719569464252984094049809849193987814953998978792879202390599481380669109619677163109390521124734382701194082561364311463474041421743453436151809070649683956219984938662335113948697355026210730946463573302835038773721254886827199285457505667920228232007237409701886011184577049385823352593239446321686200683466471058648050643786674869329996873699235673790198220494485474763175109185316774104588490106960361810981580364158220072780988823983107351957051970998618559713294686365122668762577184790451663369680929063032784156634730067422584645220596970336380442028434200890002929234158459192384810467378931736647070623655663975778884513998339034019159574783223736035932427289895705159324569629784737163293260275557085369742836504332760165721616116792564673944454048292612620304897204227233428183329332194395203292466869916085449291105448722600478919665006690653387484817740425846263500963332643440370444966575335839518388996832947738693504200478239439603135642793496912550467979987237780607609145825318976305346531533469987967324700099533574252007163527534631392423857821220611527885383578396021150467753367040306974689227018187853894386315495124880517873554661370553581588608713044791829870648518910218682014370949253493067243008587969921543855520182314660326791260813784236254983881561441084307792609695934964180070705443417550674450383488749211751976952682139240000132439186794030306881468687750502839152448521703345508598180432800358825489608610621544670203001706952627677700421293642607507338839929909233597667012226912820432026878057784830840561631281508943212457242551513056721808650445623116830005539582731002163588851916197638505612513590321339360314542651576822460531536846593672415278986531164953041220077093312429226222103125755733708085846794666325744570238709343934467540360335551065689604887582260040041089259818408910758893765667807717526558874444027664951343104291358796858178610011333630886315143201129507762665881878963781145611850866722588448183889997105389865096035861194216331701839674880948487825583328864715002131302039149793792760498980078875952430729161073514114660222713661926478418663413958250982156033410124311251808579577678373492271140398713422440436682190407765918505143155965382554817950260645506207280805131438773990844282062244384128591679517654428226949640333406351622612297954607606262765627630750617382516808385889140226414618761968836041635741905005224529813296357105359685837358053468024027064556758970641127742388780751111205209859441476937195933877562378356854148167564732620190357725550080146155578607406760090681506929485914428138315872775963690441557445892096479687210609257483132510451829318106391052803318767288388295079863763240412054684487462062902418944235156571555341307717317199394227766367264406117806722898703977351966513163982602051030358845032077748591988899798418752886752087486767615889695776348224711787886035532607158101698671488727865351923607548492818666886819795243663400139921909081163661272997591364018046962486908044865632933231864233715198226603420599304530330738424103731574369000239472902764943452033039331758785933982330158010157768600902589837316759570505514849771867752846372128943670929113041936109562937578409708382813515436369147158211308007549062784810754249746366795620817020962267080101369713392383099116140549784042003846763838697164624910291859046534496573372433480027149765198672301187359309335078577847252753536968450729633637731737543644330518816699751324010118466915329166437207440702836129013419350124424215908779024681400162361815487333229535019656986687642256500766405383159554765323272656263471568510670991807314051932716295935932663713825956407367600118972035018232922703090630697746001708864494237551571396268930326164588156456751722322892411659126663381829049751923927294199746059607253608549232369869925558576428606229798960868185060310602207332580630858205517912125151776268194691246295704187896123392504564516281243287252580737453367359744902854852854706450985722303661775841176733989732235284242462522935265411808524203567620408475939707718028983991122415662376925650590459095261306812177459932604531477005285950148126179485242179597980269327451115775175338516992089282028640528469708536962285234012167572479317730016597507862461005158189849115455210284226120690859825094730154076131647293066587992380443053311433361795948158755502398045654413283075378597695194975854756704558798528422340985127590030339924642579718530490281643459209664085939470040341556320614437050907489828740402280277638901226230190837473956833278385604736934719633314960346132963864836117168366511388673319600139825534458485447996272454085937704297237667631540660968908704813451472248111679825465892360204034321890270453593372461602979245550123768299878911957237523532707456420256497603191426518157732012229722187332880858974126345241042387986739135053417262652522756258489311988884996990698024463950623045585985004576057527688535196214798363278888324252333119844675524359934477701832160634911660860347977221250208997984167601348668645845153507028391634639357788513419058825389277880878709655039519238512894579046293841045727492723164101848485690959303928813984005805458834167160115974159402428529216369780094178121080662123435236656796524542843053162616087063414545299971435726990587245158295282067881980828049750836417232520451437209709599502790765798851353459923006479927571528667284188691691362901872850220044440222255783869392141808435959568228265167925308840386401119400207952540040746047943512827097422327388495568446130733041311435222527236205747310066138266257346996466488635322393863574011264359497300678477035950004614692753323252957092694016360712076281881774891502643905824096908401057595043514019220049423047694063254262002423525912678642139377970745292881043145409964797768121473578711990885526016932173135576777385251559871666308442272741386902151075762404319556665128092237513933809837205505998881397981788974968225495595020666704596221388624151062459487136965154574316304210709090914515760379493993404729074453019826290539393756162982657039584409937811211272943688695386510918452706849297008382274747729958385341074090061532807855108870707593896255579919894705250609113543292163761560101145340886838647385247171585341673155662640465097453661088516917134998624718678029695036053588052129500248715299215589606477529902971733241276382721050181114501626778487067172117107155330051403111284595165131288328213134503511656603171029351380780554181150896564189201945980412107579973643185611346544398928833351110402326555225519936694165048995668311328917325113701026850229461572550893947489423558210175095609949809914451645052713739237669033382529825085730712584481799677411926373684609900816881451941957463364928060484809343130665157196233907711855697543943436687703341798026332399366639396813974005503895707407382556264232610959750083034934160482727982648810031252982493658770554814651566987989727897419648409123478808234139894421700769625939339006490352522477255757213578443162379641891871811332624704406156134041502014211241202597342542192212964969502033744173750147218239750488671688895603566596704918227034441119305133721363030305701374310220694921601225674069655492841579131581584448810177322973619243278154714070751123436278029348191064360223807005132484764254175073646289544756089017950711489674860926355180717252882387574904380805825248709611634070336097881334093182327236123748243705549859496820399572664542203995095816541211127362425887030094625776429778795995887328852465862031693486869199489257870978291048644815488202528816282531726761262620577070633630976875177366322825263061376779433404975575948603325370625078746898872818129440530413656308905731630277347102484660834652788036826944282297887794145533102817737913640544948137663297026149889409095192563867651262077547902769112880450001466801092942277802631325726576008412787411472231190548411348310111392165526192830402785349273251683884581219830080586676499906239713338897769782816712543036560567990104330189056297415493172493865418387967468607448880067908920081833707985364202991188136740129170804662716649737986867591675954065183727399803178177519422643773365482691814256753420860644254984434997729922086205451515062514288398477389183510082138323925712807199776607089969820859777417144977185353189912970288342415235361482704683217850397109312947919520272582959113965019496569017184056619547706031608157376716383990844994847932402032362453707744297648108588667787587205252837370618032861040760221649231721559750163852516281325177253923708545272222487655538039073087429787495986788349310856587205123042119610709748026728191889793684462311962169608202765443214074445924926688082614550605290455266315150412411620681239933965005326079082539010798255048762119563296164673311905667693431216878454138460844702311583566990502687280420432552721828273607368295848695611688382547899203906269371675751512633405863469845958874824306030963872465566232289834570508782803869974122991603874678856242129398651925433964584472213886133131464546053031476843569970391098456720780489022869852806850953059994620794104304324399338581896595617813359851206447973795660103914052762463443241772145076982176428829695761824400933295074633873333935389503084522904311847494444327724505122188366132527519041929462967367082180208143216208489142853490974372168562392350315512661574936779316369698498366581252337105106655828749101413155799747371583904704946420404657481627916491883010767649377203941881980676218109059912113120443795141162328348063009607549207591706190174779050179481501720682150820132774028407536069174390220689941108259133981545426665539657454050902678734750466876294888713787962526040461101239667551363328753531251123012910514730510919364056027211928719519291350778027673106340057892434714267676301138134671557745113260965215265707763529035498174501563255068560422243228621498357728576944021621475558557253567438363329944467550639281642951436759356829621625080930716561126000240792150433802555373905071814017939728544313147079977955688989359149481198187736784185947274153076143057831114732094297621644195692874566695959588498616419082058373906697837762235561663326066798533149566019246285286018470748434215363756094454353067364162411469447459642577953253238069255308863198680056801107378847528588403705493417767560656445403898280664969246105140334171564089893054973921723810620996447352583507860957797069173831930579047241526331183434021164515408125941364958927094171433662766566376839691408605583023947401225622338710524842362520814876464150922296392433153741269581537968793088755226534651502354221559145401777429313587337592767926699851952384786878369703153556579953498592627596510636948842457345752012208325858084834934617030300120626558995930875901893087626246212239510128103340502368834449656421135975943109527836067188659575763427369032039050826863131591035426820356782928228490626441056081806665745158540309247831488020538411996881690774225053999508635328250181376423352636213907073668190637660803762113598338214935855185404612545930689302159216747327956198618476211287199269077757010220128379484374838132547096529159573498286538334956542926179566476551319607971131211116185932019733060980873273853972913617358798997865307615345135312538504347159918884673005722333399330219604994991372973654966893357442155024759292049545169822324827153995557564349643432723708825870563499510849711907789744601944702278233759146856567465943201092616454924268364831339880337137742829673701001205623755501363425280808328675014299280338406407005184833264367912806981210456332911704220414231174437025507559057598983556500474342323624524957625962564542939398746858455331581274953344283468356775346317318944295553793614607304861805417177591231433094271009037080757414925373815688512812891407641794517095775490476614028176583689841481170334306579511629215586462334344446391676527328814369507471808292723094163620692851367494355472703894871568025085214415109491659731735326651443782695319992534133678753386720803401491880377488773705138459215435483876852690872533551715752512060903988230766656182681394196225604890399806906460046309065854665855572507169223954560133661959085511950469962135787599349180997836743669271028705602926531207272485797972265599689770351167880783459315325480640914937842376515311627223158337042393878292205338965816158024757599621672009405838066144399314777601001865778089805134202559345193556363704854435930300545965061555982255900275857404413611777052510970842963340234891969743103693427952973127445855837664138058315290508110728291577064155108897322944253642203575813999976311705932972741670569759657223388235063216660330659754755122126946578149277830643121716261014370582357662364366331966993041738363234992224296117750770192337203396555108047111203300045455746047203443936384587341578541129166709060899210407021510869027899363684546344901582215249345586797836535263377939662038358902786835290949893566696490574439431798736245086808495059091226569506203371451900516556275804551148843618212241103138721085583217742634722662113066438996250109132559105181539548828051335802343720230584278094447681404623275454361404849426050881376470083362109875176350529594409483277394355687983786605517304332302225155187671071402934603538618334058427108946614849741195480353058624528362175220829423234762820902319669057437904248280877482133204436431206823401621997637011967916862718768193267331312210913516567783510499305186392697115853280888971478203275609607345504136424974773915024921138024157578639519259048391247390576581952366189578228386434164631259634801388351387171444782679775420959379461842806524270420073313503466640271332937542949347747921123118031232790723891281671448290523895368547126386176743250751825648076970225248847241890415618319197536433253022632544270971659292052442493745963102183716559531597385378116076172240608410711841720603682546864836116141772461191425902455823522289765574994504506648906389197481050735734597347155656906093305820167885391753201961233081023133894676394479826487921204784591165845171777807597274608744416986309406532141579904770641292137999205383301954377059355983410825304420166720687316101611233062758838357317479317078789548301350106631887975655202401504952371744482930375078417513072933139379597597199787370890823773359161093173533950365081644284883418664970963815344847716159929473989726288543885463308433706305313352661949970517483060413625536053247309802604869043902015448901981413260341006094840913969879371803283109903815054621194007881850706086908015815612688905849616090341207974242056828832901212834626415812360874930897338663287538846154374849071227921605989640961446543564677784067310427073737884345177998972804499013375072184062910686748860322245237306475251186524482780036952023307318427098526946170824028112467390192803138224797685990516007733535465628058222148692915063222142101522877062327970748030468101679768667662436598027388113179658576506768682971833534423423642145701905421907941555279167549681770608350877969221693810243228063875646365545568502875810319284473825983906339554244492618471821539088923437705666764880065420902520987053134765053768868660780623555617755170697719440699954652458646292692987282021769675376070331221373642851998616732754996368624549526501727101711317214983269942969706935744728571212986887017047350287881223292049283946700308464435796556595527529154580044163430267095207150439471564167350515442941173556820444710346493390829990882014401438458818124050287054859418377867907496372623900333357186818032149608270660473667718787008066494330241192454846068932825909474837127463356365041498084327133849665970601621949422052813214658142757907952075635439828990389757276056302232597398902067487039975029523432243084507549581508304583502173785837991915561819716439886899607851351321524318552567787281042503012439844057807032536010996930639341343965307864112381538396082622275650714642410157610812513179515358536138203286736933924155353874698300814672018913133235097458059036877300769169382039921598697263150564338249319791929105862617980650487842127952726314052846349861676445747557138980636700099346690163306204685112751160984646946392320730013921375570848155072547860498477943104329621560172023015890649585812222755803596063214637633667835349143303622262329423234364058332065983019976413605260876692777793163557379405758930264171351287804986877032140251434052857431431278413668641861702598182355342659915014791443726967266352072812239414038299575628944249181577180204163357645207299220735219393158582334634536703885956134767906503869657528943359613931786555360184631406275611498374898800702861645896205533085715523895352416443839814295175876600019684952507119931377188427048414520620328784904876814520084074564331859485233368689265754365460954767818654381902101564765015977445687541417146919253204523041333591724345297286615602215998825419917571705538241145963224979030576697164504936667745939761804073048964302992125910706841521902901761657330890452514757220116479104916685532015291023738840361956443237740811363445376638755767675423847520382987625038172546525373562468771655983307216199623734057774939824811558761569337143479935979221338866547840807752275865141262294362907203392369677288929754502032609522273002234592681572648377818941915522836797992018891881538611897406798697299610740785264545182968719102927289017111347897028791302438817569891937441095692602477557522119989989911089861426049595562901643239643374423406583717054409158262036242081676169806473297961296956545327589345438060397505296381395829246100668593667674856772019074271315044100787399186689468426936771555696991197387540875160141558218845102217925048559183895319850868590653801329169322383936179822543703288514697257921434710166169878574757866883536925293747368418732114710880549042021728876747210383681483987011478329689597308203500771755918166588576493817926818051490167384920528626153994968635001834974066793188406022472301660662924639435336998373263660593600248704714200806730110857909973977241038922978141781943408570342276154519522751799475444984688403828456770301085619808296489873802131189049498550044505845545982088671909044081518285740947451147807682413579928322841090848461251222863961658367175776813255886966847546100355880547663333091722872381506167527211036756169294791565961023912315553068683217984362397904304841399161757133323636761310586073089827693730243798147454640785814722458446559589290623590491033523659262178194382284326455499884160733762974490998474851682040808430806302268552546404313735956185072687834716303298667183508364759356107998560511462730690783387025005887190673610505025505825945919776879506640050027928106730416512490166410849390066122146064614255345687425797087295918610648934158937413786895791844642633976106367653655847301069596488975014937688543441531937284616737323380810498774208667600667230505231356742878130776396229362754744710168974921569603251781480052429246531182292557709815918263940939040294682300638182541967459085362257248881947438834243933499221322883600645578408884439701812152649982316873669460525792443519882395287467986328898854810973254595888087196776634597751780794296887603928939629079061136028724002117230621083694207836857295931534542285270890233377506870380087836567119181410152685272947171294097843763624812267239262872925451126140254879505970465387677184605871890408043352740207293133855617362947533460507563669417418631253528574151507641640822859211549959626226095414629263978199166976714673733453887789718640034821544346506146931487317349756084447825008138310303674793607947761906181926496410601701789973649528291592173513706707195346658755705677201821922208957040496389382333371899823603710298894455049918113687132659185397896640494157785704116949936762909800829685459880481878045003565126961086545312757951893191090787791266041820890289629204173713029382559073177693372864215857087264506167124197800406586658369571682422999190391354980645157454063093016122375808726082314733097802308241668990888125963254445386416232144353455707349743297133481078037977128555854197700606869660920580130577727359939164174208816101089646234528424961627741661112793024558656671012883535058505384751470199611219560236042890172863057297386688727586465720030679995659380213702379139374861166228207526034242299360286929819643309138574757780035912058080867117586477128919975609117469404726563293908065920474726390654323200408516840024358144952968770416986774521979591278286275960374849543966340256821384162839873767602658761117653597778357778452553064134355986049922473697131215099523308343759774036991101072854035005433698474227645172275214101813718872186042070576773479370218438712562874856492844339971789567318717808013848310435526221054932352948337225309785788983778543980992231678727745521199683951640476110020872910188403204081706621530974121433325665543963949480992602683074786874419433720017501168439173456648620954522125219309690464646369729078650859535223161543295979928172890444551591766606475679453952195326525292277320259609668639991475592168630841553556372669737165575677052333773871645991405103854785700283260574155849360559907971629824793850698061194091008418716390279360085419215489190601011551040807661652471915551267846521027843736914284562578169099652168737924345735687519584779842079319869119767171154887727284946937656832145493989896483850898996070730519637825950601294057249999614507231256732313185148348526352489333863287459152234832074378610937538369285794038763468390930174185261306183527799840996268985616687277041025179427650078250229127742998949962030770195061259176982889159381090648606100259407134224458723489794781928783837914849774829424977272274233406579122389148417999123552372997873486469042625493950575314919916960007807003024404973592303872304888028401361504619726827242378462569883280227288408248498598072743109671378389191208081915851251529746464018417169960582531223909393578546454084016291810139263365362505257575675132450702627022698929611814663251110507097096606874196082891713281224743594724153909699566035516757489778172907244962019442038758349132374923707943165378221406067474164955764657319701280621661169200016859685404680909003148851410993643324260161825272359885048849514933122467931327376171711301236708430133830256310449437463367898150907218509569550878863432430399690388073858428531921368333959251765263812834305319840406374176037131570501516203361121955690075977183306063540810389616443585880511627885630227877252713335368671146833590325910349217799103096153665931896813160191453918021161584736283209287233249617455693436579719891573529041915611442066673972516768455249344544227141939286400355370376988658778635779286272001731902954928515788285256578396442814453483273202095755252313966382955663069189792118561478560888080259070443765134556768798413731583255715678705666973325318778212121605767221862956721668046757175695859888737544911640203049870213294673210333444882289908928355345024928591988383732225546137840266389517706244284494528056771999224595522287647688046024738397597434028935871761131402256803598121643883548594214296876254773247589229907983477562107163093221946989133999293945850289570479251451460217844524750457323320189031914066599320643478843314663005817862789230928964173736823686943879735136603586354027316009927840623215581867385429059441082223780008048670631046249451914373399632151111344128997969379856508174400883552908623245815758229187679784677300896249262862327868505545323043293061961488544911434985236807349936342426754813212385108266647988853883594223449972066282671226385317286549280758014916189999547591069852714180270850014548916838563215275222466239879396836830639686970360104847176823360676636211598637881880605250459910945244067951855789968891068939191646546125707399445431495435273556682911321914269552851507722534186934183049552956043022673790532873094149708414130508110383738687316461349681654553148738030652085928868312300942029344450054853890479799564063901594697275890802523492576931026704858417671582266626070639500125331271926311596260875750883181573207409650365418697812121468387336214335202331984752033080589165739757094142105657225491013251365780386151620212913865937233514667668152596984431879094796298667434293185869131653286685190283083553379832007599796287864886910230504692526238276772578250010126127415747174210876662020760416867685640551147958675407713785689953419301031807149166563792980913110904869153088354624756574967985098117286529896473439726322092248311412408012029995116444973282327045338255365614027276266344800418198924885315165902981980845901832224860610412789700238033974759663187150766320787442033095035357494529023170241177769330842840666506783650669494474232529847511998938409022992023385011476825323396103914342623399472248031243760362335050701178733119929844659332683407379445094904997885435443853829372396359398262444399128632636832888560810078144401425053289449844507196531563736582537476306090189091436514628102683594326225347677059516059589573892779144382274978927146552722104675100656833336302480255634720130023724078371419053894776530179974420235875257454332025479855962771643552818823587614701588989188418894815088550389605292046081088649873846703302786347408782156817947294898516982176322247094886792734057794524629255912063900747763786343856690927603453094284762932531345416799295629936108057388914403612769626746310319049781399280323302372343386135934806426191083284687135413582943799055726474825923612514607504969950179644874965600643069237304133758442306535034920311727941985575026116418460927879034426861316402272711225528366731263438088383143310264103810982513125215581981210685883375691390711213827198003334524459604624740534319100603655267487514373077423901658270075812967911560442135890724759896388704891891806039213055709586329231660803295302524180447809303692623709231562616929118183633557044603538288313039809245836141545432806720330627676021081000522484737383515596784552271804192159327424680693425618290019651190406738150014594776878370005975441014705440440665881528599640344950107675869427523309293876127858802448831339964567147125731235402449376737462404642748563369765206061367951507770688123578218131446631632195572684943393663323020984496625330996938626083822176724162850921586495731391363546976067349498718790236030239586169994109440530588997043736980079754574552863454931453344733983266297110881791641529726821647181488906418840879616410614177449977517305866994788751550799845073272680678372090441673872984693487819398693955725388947129909479327494708503619506506340068965236750276173036854162931302784203777142657603969022326527608422130311243174425859208657154656560559910640514931999717125064907962821777099525809902044309914969811208007293448463779450538340707699207709025686272083210316361092074769864280355888724504849844702137286176002253092037953102676653699163116007239629495614592037039175638793383902162326925602664900426724099617886367699915177812446245950542889117874970019100114066432458527219540674800709919572774137513989891452823347679741075154961700424750915455989904547491301518451454567730285894102781985537283853091727221121953838683286623282817140982000788559187865900044663391569458168461110795436812321930155499616030438666174819325312655415522342637726898485661501842936668813914035789697678087877623302781589596267891531279506296612110562737130000479288250578242575640858795053353443442041504533380274637662101954075565110683262152880363019119023157089121195502553811032584215896996293647877823630750633650643344463572738174578864767436462015536683193047725608236137755246400030999350875625100085976608908303891149191806119533103815118776211553974310637878132956054613239157988147934179698441084023993609697761996063682755377068996033743250190210394203455487140572033385503434660527528446490254781215061088212228111731731476117611322451133531203846973593214611409259902225373042332275806050622407309291654695369926725285588161852768466268036299291486811133903334473269232064071158252541555444895491221514536072880945405255976956308131055235264506995568306179983838878954008335103778474449130973627443798802068164741821812239185689035977908777925774918534595967707766647194866104391467529737294974778444469648325998585865139470408122906362038492416407479637765135187315251431471582219799934615775732537773913614731046778618260752140178115813597759203356772672746456819109418834227709034486764024043377930439571062315353930159565995881715412132215248179801883641077753262934484366687819102506659282611694836299769819852019939391293862582978198391804358878973528340217257649872551401226538051139618184808876984942167066776004277439381620528166467591658732516345841668675248250137857956341102618835708471163648037777187625055335505856346664610767140916692002089

def lR2_g2 : List (V × ℤ) := dec 372 293 247242646989349243056899614239501403771210824962712459100295796727717224713470212202193344294692845712305182723736358228752416035874716965245510464743719065718161102981650910267107156399136647217518871483565857440496547514985631505560798643959455806260658040488291673532704498519308559465654018858229030778523965115081867305870623394351283232579222555322530867318880753174687986722725094928514677096592433579650961467816941493166638246117593226015262080021232400192634815711427688670004158461975102090890489213369233441398032634438222822978845843659893267667070067684317956748761732530147703000487385412032629101583248863110919701585074838702929680537321732961325430114934814938982545770217819983849346860926504541514008254134912058372629496652428577765514390088375499276224082224982644756555603090549839583247595960024036201547538147203587327582680961466607517023205280733334281401114616933173300235404324919032291971610727890956213453770295000846326178707953733780037599272484257359061749444965586266017876123013429898745944975408862004888986694227464209611574240017223284347374432378426632908155218280067765920330486554896604489071886756921531735191537201437210660397990872355017060404056867028967799004336925397927157459836671109762836068531898893545393685561574252009912501104139553296597107684352802148848616399905837611274150192413758266902975009110403645674353500029429352557176160673939889160523677045511175673586041755707751855349963347212003914689756958006647924363655680085221173505344992038112111285081976679155674529861530700645427198716319303481660236908059222315512597658823743531591703376303909682294686880188924706081056169235395010562729030944102973836856499748622791582398121085376101649629910773894302792347111167283490711384324893080383996881404602721330428524606481943117253375001813791750704352376819699490866086458780269598319472854747569807846184820035958596248864684081205951985541027352492511417647298318302171338441386575773950733700338408776519931987361122033243523666686135012126015907874396316996837947719389290458348463185239315375511550292243315155135048042768757918016121571593053741705066393486405767049782389991334843533485293948666122363250786397544873721820961705385852507672640100460765603781609154184348346216816151458280205695415163908825674812811094314483225754686335518915294500087262123139365183173995412244054346246888603822627929002768895881144233051917063604803393711625844057634475165652860192055083077199227475780029373321179671557883063374274712803326214781735459548850701365926398051592904054362981006550428680525174839807662993100310817726246593006167520853051453314423148320076617104704689460718127058798338321147913752185196956669685071312972566585391719544389950414107150170452721873564439552866535809141957852912746289140768675872132875237275895289030423322042062699784449042527725403557793475155115664624984722422048016966519814651166353967338410182954430688077461652674851030017488497242961067180195146261764091235829989116436861086917615867986979156130154150424976156324857508700121980882365780424366869594200978031624261696741950787556224882550032925898491414181454434040860861151188790053019978121174436838099591863387367587228731331373855660553643744519187423840364250821019231163808568486686513530961553445103568311804471273571594454140166161742363647208511765031451754891771481121335607508315964705244216410900086440075830068055448826146769696243139600020178752570137862502813590485165227533010595881618100404256414066811619855717200973742057793844055078505866419460147487673501990312812614075414509088108857190013625372659272925485947396219470748915308582400549181857552399804876560954774041937863952845953485255931546231701638037266009103205774612923530725121393931851338076784202152888082057532662820201878475913569134085515919190775038051726330905152647637766480406047391642228337141847835666472503092837363353919967316416897086878597657181302533830948037370069838188197029240467749931461843916973621524819922812429077695135526527097914455495553846303965246216231351770542840398111849983934329007317409974476852529468964060471692465683390529936730001952716979999620096214372743745582000599689016303146063419495876092596446943644629710923107669642922951255187198230460033628196300390849924043865190720583584337606406289653609549085844088746272657673007533450263787662309787418911397031784819048094065263985921740669305669837466359634724454486410830442319288275859502248876468908530459937047346162723957186013987628184547922312871653081405355919035522655868120610455322083139176862505508085689349371231589875722939152093860401152144711109577730420392769983518875840591698100563410383989000980198012145440901579362580623144865650093543350695988180245944695599870341305206335682720056231927339413952339264812627658071532324264153006573554255051039044714561769561611615690038835872011582000797811117657794281569538251583258383490986838345774520497509467815937130234046903923713431981223003000417339286148672454010703490036991745364973346918866411743177374200073171075481252674267844918535422835069055955617043764345902178100042483230927743949096889928749965028273552129956550234614931616841463216390155519334311924804587863474360131944446641446727588029429174510206526614389170639439889349310950220345534206509032217056392668552419939541830938452237464616958736419006692201497456282088729345914593245244214767058645866670011266901262504307170303045345439574937409999447125783651896913945013303517620682070766302227856993483561874240950584718902399308512107049147365727628746023190213284308309788337003386994443779728830878727550220229337385713859383302714522531253402836719213014214262189400021221615269221231908483482799254737363367326185170359309049194691893297607525040565252188607764227378610302423003789565774730513813952489303272224942443659000866911301326019839437019491466867568889762566081183557074176186182767388343615901816988733902014540596645337928765726822661563413556205532023617186581286383358783036026842196412949638239658450655898783232113717752791083455993758227576434867584709195427998783967567580827938833781293020749299450276026811262869497863596538065289547504496716489807668800619833083788221112896394188838713101258332479286782112673993370085853200471062595616078038830032624422586568244562042506753857908655383095450980476699955218174349522084618749262695440666991136454581721372601185795324449828905472495342664911635665941715938570288738234061646978233439752537380149497732526638795092615762828700889437866010709769638520827279007932251307916078580742589072279059067296792269806038911409461322498962707790552698074576678875178645857027582611816578786694925806958295270092081084926125369061117992642225747902688894378219643009268050060022963115527091394526541365690478551304300156145447155232572616298227380900277157301701679692869600762625227649893937004736610836776835325137413241321418080793250281547642998305532011219940957271569202896015957577992628523150032225080481314929594131518739326349359368635846745586129715945781972928479013153460865522319973408975477498444279828702306584625712784940048476184240605464318586426406173834048384779257573531587393372384995835439938003245894750092486175315456496392219857616484245531677090187603254255646181995282477935438808819239822574371506059483640651304076383158652090396462920714887852477835306076556241178593334368629369266202729557995087395401580156875562063931799944579138966845940660715804353990971314941500081470207668033914041967312819624936603354680219438231510890221891940117143667511934136390589635574817712465433459223890905157715511223438586313109625958610550722650926364901054913720024389716595028287897664833836275386526806187348198930841269319276659942393186553261446791354298025801383167724758609203775338645300700787803958685939659939816861440509044798428425977799330228586277992089064997452830071171533672432197232371368111062415021639703859555826474754992438664550431611343210345635386343566243988902092939079234297247833138864345997814898976603522106114932632413943144016304957726260166553058828607384509913518956611232411032634085152304650604791624662492226412129300159196806047301285376584340728394182324766916804483046492831237303633151748571525538143303407331855524764633817481650687382226506121366602157662988491618448766930826114725879714960175888946717438198801554235913943971972811212489148423485740752899550257866137606930936339087967383758300034573013854477430464123474884852193711745058360504903538198416951119671730656025060736744713446285199827602780606247451955653152969613571934956380648190070048699898562941812707531773364258745530918964273417534376555775621078116563729106315850676346930401170689053175603335947137408457575987432929943050310762324087932024764863198268433264623514976512233721508927908594926143450468399701406131793246711452864900769498710777555572624799183094683760240732227408204479311425351707083630240335275984990506456451001675568870544954229728074261747910882565743208748182360882909781572585818232700902307138403910061249864188482343249990974420175535452312052660647017317985571745792685072598055205919284886647709536929840914570623830709409813867232349779535321018335066273909020522917053647640116436436606091830282209426502874489169557759673760902268850824259741385123832569170506012224074826611428492667796742264949966593302519991811138367012383659752126587059478388878082686948197418726676579457576250376655741049120822202051159997540473448838862444219575486934006520521793431096495719883342083472863722021686554933257237074585682778832164807915378809979973224534675710468831307717667146943892115606554864900720257413118358326037278973387091569282106966598110176651025615486845284879412289189830689105246662365005618126322356433131211479207131424763568165765138092822616792892348452014046906288316113106585368115580695480262683964504008718678590015960671588924598104258396032490775435301827314380022905847439792496440087579400043316664269527954088331126540941685942948994907477604524279180413822669930939910832913190667092657488439666183549555069519304282718403348598253082238994695548762357307159926808839465130731758886183568001788662673488305276695113872531803102638234994640715981694368661698763871097807869559377452590929301676600135017055187628999318794306721374669108752189260734362169441245303505715977158582036519991800834535515087542312594674061394675623846199494290471950636581851881240030886811101571243139776614966032513665446330802893818363697776913817290446207176449094519917113073726139111863929701216950917331434566786133473777577627551049042067237622552866160992072127006682735683956791042316541591220059316810160293534572739177732646638801049306986412129147550730472299271257704572399068808813777288964320198451104070426279836393164649141283867480817263943768591654596644932234402267451993751871068249314963076665029039643421471625812467515459359152416816991854068020306524763928582954319127409291821088207009747496461573230487477071867852485735427127425269329133708360059248291339708184162256490517746285244218005416910807836432799294989367344249145950673687620958971542219177518899466486301989557940345735204534343869370981605896504730009125651234712694818466771725981035419357040924469779525260007788338040192495339207586575747780570461299228699903158989145883831281692164128436913902368699778383939789844066915743533686762380609723765001392855011420718816423693768573069521441393936494041395546375140683741822227580841541081417923409650849926468905119927951096530391202661635828499860243019557972763271878342454825037010084006046409605394727108360054649809179740356045629146149178988167547076033205878241099436462626358714636374413526435153013706518737711660648649287643265963401657256754350042744955349137856884239938230620524786134143208278155853342491222969240907701819635454089416663974300121060220221805340446471640173704595531545869828777758419029742454771212841636429463002261482396424166495662493318902737678755871485378208648706242115859051261023058824826557274329100277920888486011078989433730652082062102871780863660186249975407579390644791283880337448310244851268167668344096905635920339336859048286474713514094497533947593278947114448788056281381053795284263586213386312301474663004644204875185181336959946537644915640143289098751024588395787954780267738344320015024979797947054016908884694859167513643883358281209179764033323550058906271557648001470309616715424179313829732871307844372637276747469473868322776422106854161116198985151386346448138723593242940846244259449078421010036185561292013561666811591959929270500697697872011060856844169979115093360452210877302911225088035847062850546285098522452645152445146019163436132303921079373666082494516529636814181564565025317446506482856104714175178769634956517224923890847716894651716241064361050785053870853109228582086805360111743982815324215859315453698111317245476184783157873264679247244161066163525402056958262849522545229641295186318047960156084332710194290498435540451972210550770120059844180742667587563689234755021170277190084585118115311008950483785663548319147260142634115916529911915117862296247925135627827166707170458489324488097239713766743892131291479030982812931151955231108456733498458500251968582975752138095362779297360058853202354698914312192864330261913451504220526667451669742036796631754985137809608506076636324582978920383830417024330714566499781235910989768477257820508674551457205377771116595391571268324589253533052711150672346790770188596010538659776132815627477910480520414322887899243058376744658403623705570163518456835137786914606669077272341298739805942021517645064370782843481086006198024798866064804054484540419722389784287340689486991604322646544259950121847158958356078866392106926864682839425596702951995172167107582622378001504149590456977023000158556700076887258074764022856366331444387124638429300204021461865829256072162391968899814972296418973435821601911539305287317706105866343282764979221771636816080320246338761527270927341050733063819821516689226700828808573914593810405693209357945543576763554206600064732589736255310659229016260854752974328501983788174522602854132403026905636504595031653265220268216676025352623599854573985302457354626240291336165321614636396853415174686904853302399407320082634566913229108651241438372326696913826421354419858384820889289156803505385301598576590789839164364492594257862777216465079656942188840137159313524273511077249342223352083340528358545507542375867916223150285861507864138828588783409629117412298712472188120677296617879790448201264148972539357274600889293713991736823572462971750079649330544440004887002539972490654028398978545336837736266150763711644226571877529461253238408622011141926393034706282706621331971384079897097338772596124710607535918166187183334619578610137271989824697632040284845065387937088481525221616667348344969656956731140394580714637899404364311830293671515231842092559108954535491518802175645438444336402187967825839620892729944818899622690612794688723814470830933580091866285323815393518611757155479620209363683300443298733771575825653602691502016426054939742478834016974312719546604938059062345890564338229094039005479208741512966099022627445158377757890236680481334016711557575334019520935585242513399190558179872744029129629604369479603792997724511839294139250801826940424085252463721192964942265124874782474965925908513147212533320004038732851738684434838030092483420399206088759544840820126596672417325368707075779675702653471356118328384285431112773770967608102421189657958884179623477323153038265262171845851481228406659849057550791860751488271264916181485294629132641504785920385006027323528505888036470926158147335477635473664598091150897417944044918819141764458269985056091966736569371339297096328210098127526094648175863368654462653253535782666363800227605553710040080125004499443677257822660762824230113361940468809886719336506177510998817903589990007523960360915214127522463835019320007611191585693124501201299361659885028689697580318972814677970772417298889893738575773752978163776524800785546061603863723899078023476620899711956054337417534103071798512678074562046687584897240109729386381304316560741163580751298781832893398706599918730243708469367511492159231029467100001202639702454385167456808113568016503726020994382285204997771182632952085381283846685230516883110158276763989852923193779322882712546433548671642576083681028814931790986141166436545295446177890306688881049886137667217174497498432440719790837862033572538543972155034346879370984830861548872443384243281989898983147826012989287418151184099107214482396455477075976899412860095728207948924571426075397319817418975849847589358165276010131004168167357526618363051393725050881588209794328173182943424725209403317700626064405638919978119370419178056269689653935661128259930139985073882377831682514246902716018810821543979415856707996060781103618048845672068925101018352128210364033647137966578847687236196519995442105027307437391566284318115888702560108691022388933461344171460371169215117138996785588943045549508862578075282457621713352527396614108771489840142656093638012370123627022487362561329090388466848179605496961401166450786717276143118271071352360407955139166476450998051255598257869527517236070255466526231821333607218865510465036719601560063912909849312338581086324819010852447101756032385302615086872589830592486330808564318517014513481868479299295799983819939522207407198540377375039353991632367040583060277633366963302800664032641622932713820417184698331186910873103516868739947356880318553390215446405594916604661339248283907631578490228502413451838581876686716714140425049737631642823330675561702939744380659533185859137314210587363644781194303750667152738533434750242912411019507540377540310875326550661592013825005553132475124244618461518821333685740346191537951493026484006007903886959324568229767063480151999607297706466004290285130798794085317360556642670976837431670350345066609796962575481378244659248983774094918671747222635686711118295337984049901484594880547006941014062970617671511580811836351617398188514889374077251852643773556157402232729121175395597602833572215388098113626346642769869954789209302456213384947381315979460911431342269738557637560585578482001042658608324636556625356857978901053929218905025645266885727904510950756295273637466434714620062721478930028034106473486279819468848637492404141107053782517009110224311440782595680292592718128420272325380465232332646431363644135055074917725135535107353460870654956544291118253899068033362185006544834251454985383867602652776856697174523613678874258624740354331510865614578841545474840013271126167576469463002895252449625471238034447866071140977750030321232780268722334242752749548356351716294850748335302324635803511913437561505015339970779320934213461787104526066653887563265520965400658560719632044199867000827408724868438057304573976097046152123354251081845253461893913841215239241920585904050256006137950274413483756820527018597119412036963048782516761801323467202927240200335000300357338790156738547251138869897212000823229747868144940705907136153205674164534385273425630969902684626449129119452399818710606374408325019010725302566562897450484150366646080210639825666651815069307614669474805446984619909905360654081233271591335413459534509942929669945902782428269039574879104629897492950210652998132550095682870934213397242876780245047845855683050062921518998078839806803773299577243737199984997551812578257008283726288426628164102527882334163249763316857274714616298610043025271161920163603121414717258289407531878647617115191326620345602914056786088357913825381491502226013479234659529548251785404572346843124900481915408257587858998529006467368995998407752134238489932136347880778875803221707880895748011732295050868304506075899581024857923155844859865908732797442351251313797832119495648689278008824109466214859552006029104863846567087639961817881378141385638206228451918556364149563373349080542336104036199936764328787246889996881124043779142117751778354657417245326814512266073640589408729622984009517885290451878852106385290618742357246770871022967225853041783798875591697799972586138169782382530214144653848990100034050343899728551085747190739109760064913790522161001611005779200217079101261783022618162496373367408730791712365840675092585295104006757271729199294543896989604861885717464723974357820054516577889179385283402193176637890310646629737458313512560700894545723706651378823373964861918653524137891836507244446792486494810462557767642880697605451323274495595633839938277055976976780608156528319161082083533148301101723117779344904624492323350230846571578848783217720280550095352293462492636982490960908868335505415665338574512971589526948100383700414553428809832646147307394976509712553644193387075420048853723157891226817835049180903687109565239016883329059292131605930526383835452600085750911108358177531545433566073400476520275856527148718971231514656416346577083887743565510621190839126108272384969462913444529572727740946307579321928007782128628326143332972683739178786630803692017396101596835414356710559312653999104453238163089687847382898600082698970345308309633035435893757684625864102116016558838148753964092131248767416603210101404393292259429479792321600526476819027098828930638980313634546257575539969606429733859972703042126299952176016959208413899526389430906056665294652820001211836247864537408480115611481873147156816429022535944485069502214826033967728737377781389263405495996679765052633267516825369755581617934561505466642392246299764972098822269414422698892712938019942422030158330742004034206992019868893875839788533252417727547941508933788869722385759875506857673582969469555741943559017806458673402952387912865591440244031850756014141922319261041507183195054992755590476369915623371354542961532794271323961960847470090222236252771063123053690342134434962782405812905830503451256864929564588768705086989963040504361389542178162575044866220842017016751621869549948377035746097259555415267027796605964023066889512020370074203751142152593609049974428526038050032595937505226749232351361953228698680853473849985811923381248237845203484881906970541655556420615438476893937694804745023717649045626410623546297771869144417088953489746839215576896150456896762076617842002289579134787163176644120029682567658942818292396228327306232113961914844608649326649452958472149417128648113740339041193611091317815851390968275120909122518618366095803658686311150463003317536645604596110525765502713372383092065607265046152745735444041934579189898703683615206264832113082818705979998962853212563815677465914848485622535007200095777121798078955314381037806215387391491046938270322394260553704053304150479430319710034373255646398712543712475123678246810548283056933370588360493032933559074378934336701316096032162609693348161663594320442878005878647188836824666096703867924228184776098942105238598906630348470392501884441561968172420019593466501329702130381082407619132754463876856654114388510460206333579376702111027303950447499111930736186955588223422663697304365052174533767356616424074505873506342744117404149034553647852618141931029811508118643041536522518545135710077621845798492843912882301323938942581927465165717015579939988595530814617879787251800948664757227842431741089430616908099026290859040923792513983999118475663712981496977611122362519301215944894271684030760340704249843688012038892628191023921737133742755611485746685307221219990260347835135741925013253671869414775433919817416621103704079998432637116315631133212716228118186209157169105273153015532800360434018844657865903974326909567291022212780265413742973271592428557220129803055812588091571202499323299277868046498512655854779776969211490164065700642337732716226652281449423085228621845387636645442293947831746963964359394213626544410590101514365036916834796695627399346457315145082197341962157011130155137910753811410284645313377762037882245718864236945840557943251245326813855908138812250958652009798732987615068112353695015421916458826285814638542287540453568052213567345385630577158661357082707148318260075585745742430438735415309659259830099084278801042916537864948350465200996811035275581165627013711434907138229025487726930374615669400949868906135280003111820550186583303749810474536475985682935922152882939618377211052350440090230721415622498598963627885347922609086314841059948565761851301251108775987453133948133452962906886466936279310235342259059511173594401307855306281482656228469438060267637062389730882878707601777165462240928830978816260965034331220504269223743495026616856724502427275642398664776605243252945493636896254811907489966511352989193087115626545110742599218582337604195034444205019995409596264164136851183529347091483176857243022319376545886510610050696243545633776444469429766103480095535728447164694279902478115923666017576183488591435385012595178702661656455028382694507263119784037840158169017854034171041264123013922593764983478496026573161984010956610148916715262174708104690744265550490706573135136729672543090489331186952529557830957433114224983080030731357401690458772455623482801785219681935926686773768725521622321299513048828906664665450494220894859692335042548128680173391324854674703216876121714247496290296239516675501962650247476769514213656935333507169290387851677729235097095740492300812493481444159014612690053082947063913195033601322752571500018116940988044893510342239717066839475398873448342079445714346734188761850991372664929964073095942211156321365689161082648922489841850268861252886287066159098668196907165914794397165194715745913542941023810513281256350159408517513572005248853542371147553236890797373172919836273064181483642732410779585304334083015943559714506038244302531667144363873664464295215894298083400027517353321997295396849621485993935178641072678221412716541068529200060071260715091156115453197526731732634642309759517736167676158286519113349014510737921251659009558637106759096349348691944752544517915874928630389136541658495132261860373026468494713481263114598790706160960915452939501885117878942636319297994897452785339181934804986855946903274234619317925749136680752515924319609937771796538835054653336275942713308499669611302562476793539243487413230916674437864366915624327768931804012568179901243737687074234775729172065975962625768439584961667968265119768283788086707643360258621981537780510141479482833738871059740072798457826816781727750130406030550518504663228721212539509816715134868964219756563741433560001312172059005193916136926954304053227642382900278789618090824104644505595056909209926134626470917725137186320561916151782406471534145287176440575794821529696402113775608843992492622657828054756567903353595721102534755234084078237157948107870562861596011966634951154428329281905905295314444355835834963546257581999923848555962887937404515839140536768295907194975912785056912266071506674737427699240902732276734819472447584457332518736128599643103908978587579116219856274409661435132114441907283581757064651531137836729024388137264903659870856911549212711915372690519485325928195974656494208243774679904619910145702733594198892194068958071199215002972582849669368176048125109582009359141223752942719941979455893699550984883666713273486379895895962448333539418303418143324250275757529909363765301662085596604782045663064957173092781455398922030033292973913027022002556021370175335700266024356436735645054646165962943695236559840834410037977914596587559654120079055278550205757217718875700123030278565515710963109142560240029224968354418257855311542992773366262406945832221197212079039004590777830223798098772263806828997622193276470588802738855665237873008050693638929390329512937360057013716557900969459769021519490867809934975927175497703473939600070668706935527712403574150726463397009034810633064879327934469880330917515712662170479517324929772696882884518703232348426914812988157241645520570868647341330963293428962775743754234363257028045214993687258395806740867018590900015995884907033047507589939046809229394148802459595730330769248096302752347113155922604226757729713082478953186216398695352063545355454886791304177250868096126744271473728041814728551997091537707810662383945642777785718465511889648112144631000409587896616893620818491712207156189607396719902181177968726184932827176828140885002578487825231013568574282382592457554110261970224275162529347573594987908336611435647744523203704452467245434456986093709403084599797672025006935515969347935604626261547147174278714792953622446614194520670579390219944263715179413154049623735024092622954495101950716482595807205259019399851575282990338837006069985095561797662824262229783553332297938628891666182044850292810484994254592970677627027323362617291109591442496740679570425412786994052800740100375241427638234066654364729262453888759170700027605238157255243348641125624006315781943908570308810788045792624728267049998786945671621880193627253708269581858323310715969183292209614128404579685409320706846494437622440564917169507850445429123811821133452640951325880987962099488702969724815581800151680665382776105581265767262423576899404339066892876735907037515359026698437788480221421588199884789089577639849980876957573049567450711587992781169789982308159911397917504659584912265024533085905762698332131499114184647851345056559070212958814179411070989454668705052785774367111128927989655168664106199098496547170424201576969207847107544838652619381460142631076629512910071495502861110286773015706239280659638472860142781907121076729473055077916806709962568515049450773783457820610556265422818683710178262637607509345343810840106309487864122559563395377457651764737343415454605698109663318407271132348277707148514544048222312366393718868391456089730340134292626345137887698253632371646941985099079152187370030884740777462121767293412957127937722573483589611404429849834009384610838717942977914787843014531813449695948766396786015696393925799761539045114141705280619277543692480136242894501831356468983069004171467486261808849668329058935589173795735270325547892706441089942355455634160594364102762207356871113862013132280163093442369581751178062910348268459364475493862596573670470146762675302234296661618675985918991981195475624265256747005010270964932375290140100531176692047417263811416068605862268533675163280478173492561560540021679445658123586540496454997296374152085676431429112664316647976121671002775731514095212563559181449281478075307654200492938087652695033990138109049239061775007492930804549210882420042511683927617661032373073589062075486389867480664864308796728487867084893622809877370603921521836856152693429485952772714244646067694372812599895577659608566796055140458173890664851211602677721517281314273874946873278212973037417432626353679202390715565091370252207860338512953390622046873788284189572740629038748069581605303726493921168827744390658558596513464417219447166332890817589159802000053317815480832027621867473544603083179765378651647838063719552060639892064816639677014339694904631175845842799332967689565741433856543689804317214745232659711289994270379336807313133799896685604581216813854150363698440524709254190822606263501253704707938140605056727436967196461814819644523542498545614019113653646224076115533540396207820839453590189319007700583864302549734450478737145183130667449230083663136594759157232758124918110832876299660220672046601136688723922643950805125858189766700870491211937831745378623103494982247622241871664262774873488760301259467008462619423030783095995451875748692796142071676434725981899328537292213107320427089704200143911684342473118790516415000506766773322933237790000044614777301215342481840560014346497153472793330778775338670008298772852859776932789073556847457616197941945370357530557027924270287156831480241072066176984705728893084377446930873364961703861263290981417595095140023428243508776701437745865352526761464158138648261028382919815092191600578276624845787520074170407796329723350503839499758304083292745902604843519237011292643217300898436272499063165411361880204983760730790747622795060094115996900361591132817855085887375604808974842510991895309731444215803063308640878565552369291225672613303139226437870763154721555965898918671202942939892225268782883268390559494991223670710479613072334146144642439983567921511721108263679861500835978128689448262659195642267199382162031350313087555728144024998374077794297071453245640075599733904833681287968468961403581996273043148280381728639486281441007067567254994002283561037542154109080180622540557981568215459335142548406381605227090112974917246671940205295478399506368121511152125547342198033467899292203275754757675966630499279563409563826662960562351143968303329793080280435387708960265294480241005003978997869429615348308191541327726836778641387812557209167624450880319515464574584775891153171090499275192231237568203812731709799858553913292195097571641598800666779244313638941291713904357134349869252756221551985056210863988168676273482555071021293089763125708694825

def lR3_g2 : List (V × ℤ) := dec 372 199 21828844584485216324503694171692492288486931222556057245703165648464717888353179982731120042045052848958948441352000420627799697811078060269651483492876224722305532771909086886065118310810972487727044078083537358003719328178084533003289850935738646848400294692969597529298073535061065261181502056070570141896675966211160882536427087337357796389182017399374261053796431562015166569624438798483501068276233082664313642201357667784887060495173288404872799288106504967170190835269756596000361741014858463490051215485746650180522632853200291621678699275621737633641667990154183601408878809784289979281005627670958907367283705566264397707330761933285023838954780605405442957862956196499824016246528063168588303105294012948572526905765968995554656983403752525754455276000122772483319181497811447747074405427328891429396677076096334132232474956110907446481476413953908344772409294205988109165171843239967237899287209682559561894328245534533311480571279034100948959346400322238279716234185302241297370201351791692933971938255166049873586777645376756205248029239642129611439368850173362049019218985042733556208164229446192502799401092696070884225396348525377404399020352522955030259898174946668933000034785278510714329129897601966327124837427046722165655743363267929918798001984028978582121173463970113441500828480587128000928757081842500701660089968637551730664335522800284514146154127261043859454402039636750117114790205516504894091823373883626215906892359582351270096698019768011170537153847687676672961240278755154508394720921287618786159381181963669834186079961475775184764408818579892742689661029467783721493794675633347916750640461735941838415154628417756766693739891090343885505963150588924327588762466208775702626610687799300932845310508345815826997819590795353930093317083585309999813400717720093632281384898887921841991379141945129553216583544592192017927210281446814919633032295280973726853975370943755229710601020533770478679638406242249039163920454774181764262263417334126826272712651952007663653595849320477386050975261674651908253824173100246891390641519672444655497680159287038022783191056113616213953036792913638831381213459326275105454835281570691042948126891682748049714080978417792822886528053880436127034961531784100871194823534787343641798730858341761372857077219447394529927472439698912159456832373653612262674266591445448678998714855083037929938572802787494010610103821542324396364337012256880382443181381061123091871117636400720588109941530071343635415382555591880318908334680451793905747268327530345399374128697833072629423517468385209478252667061323443565954094678896543156163443444528484733563622333843439365485463321012621934324598911758874868959410486139502667342469855261126461179206784568021354576433769494300812296767236569221825805499382652112165378609808315781438320816574361122371507149448126040968735113091860306998348136170713315997519547850799942974229475019878712420876128498644293000492143749290624859077114932134413644349488243581452596787238162151039755845362931774280602613432669026897961930152140946395645707844690788198322712733697191390371530011209464047875305030171860939227574160188689466065634152630952617757901442075065803785159594421332721953383718595420850868580701868488824829908589951978144658294448500029482515279527196284456634178367929036423479827801227379912190159653277600512310204977737878559536413920803814525275429271059156696350896475043838732747388222588417900992311447915519738987350811670614787502252064253813961319408530305237986557351317974893020618913444967618498600664837686036596624616492425642940851534369670252572966846278647846407940069171314167030532641329720255673067407326553168365139452431954112966164290595807654197241895263905045546711779493546503205708249288885620390055095381668634773216075232426802758796997640509739926601860716828095305065552887831744026688039699644995134670890512455514169004830078183001646206931788101009262415612080873504536348750691579052505471956067147743833196504774712228664175182342874999733523615694832224222328198878766464408103133774466903829516898447469789931072066362176303379676723181661205154865482642318323926740189227991611011200282185760973468419776972607947984018590426818342019455111771903194241687368272450055140244403756362247228006622289703829979873808186545351529972440526114817690244758449621505593858526411056964082265738628818441724428373755447142687389578042452620304199152193042901781286575836383074137295589980470807806119588387415825756295958802029988792961834577115745003596306292070395283461904710936178638214146202417197635637737781406210124754428648558231843020209573302316603953894998374585625294225809286944709031058996496909799551909693732411390407973628433457637170290390720588544786463664482272118311096456669907756326870629858373528544119398854320543201665924365821008769519372940373541731099191651267152165913062016576020906349022923164517920664137159221632227807441920060463035678874777910346539378697641023384501274979936490526722925682615082643643641883965807537678140237518574280015020268953188175505244832024361656219143919097860414190091883493817322876899912262512468871717078423333931597752176948014989390050496566397287511813034761058105239063426290478205003599034465390047805834140280948506237267892422215768955690349847162268292809359731196269156824689172146491489493943880877704285509043433294008492249235675626413055778004504000122088958234774947545931957646007241888316104348064078721926333496833743770951098706728023780595992853301669240365000720815059536379094841561872200586453389248232512154575047190072960024185170061044527358452127200200420120423326278467426625207332432158913872141767675681344799260138141492799044016857413877390474459980363292219552324793362077994219699509574237895805738463288231649630017969976671296856192804143604071145137436133511943587915790841996232643425964372618682307283729544983604820014235984868395265226886026988772578309251561468237483569687327155749231589803738172474289654389865946082742060482341149940266569662725554462301722934023114883918565068571379321048341699146242337136110970815874096608642043830439015583568889426512050293921905663892281208397199642958746644050794968077214726677543033809277044743515262622772548675675126997651288412091934196939932892370788517279465209195920552309243736853673303466959513815572101829663732266113785430633973533205491183560343036234037410729126718995713431486425652787921376474918369904881410576642471106534465309019916105633771570934243342537167047158729918020406577792818878416307597012055823590079617364935965226662262125950201167160732618745053548228750608636176721760101743543574994327448503337730324201076522249325834466608934435820458521435437771110629306516281484646423841164644168717068664919014876405043367951668082423569424141637779854540409031516212117052095047936422335535687131744143863237835499300004899621552532477629101308152284337477834682431603711196954385809456274140808397902337846873063893409998983350163272925633116302275148832231548300923614771358285248254176569635936230474478434152418325785836898689001354340442456685839341239458838870706343889066184670961738643004114098716678373903609428909209682666847573828344703633944445259863001706784725018018557229100725247108774655462499565135298980542191963377436528750823576440213243063829599767105950390661835724768662968045314921248654750227512254516134708402578746782317298864207422254336851995323674322946923899840549363854577296237190844600170312590939929280017722979377202429783589016616739680635781377062439982628585982803497344689524813243666630751806666087653326935604944529834331007789943450645408304260254707980668915157038399319227428061126308018014839552046390504896855551322089547733295438611443731188540936905298094755924525619744327254107261447870293744517224948762629046903860889174662961222369185990677221026319112349293469270796043210949415829879566586658753599051339043958750456132391003715924059759225540274323099656555274665617828365136294025291538226899888531244076172403145506410147284238041516404091370482299095460588466699037760064822668991896327612631084934280817638113230127835842785350023489349641443424333950915744612279800314792682077692820323319926909095213932228469296336057192057649039465488165589751551683073486220423729272734223923077232871994357063775740459898855289580743528707431703526313703088293294988578827467836467878503238854805618392555931572881336249460005570935922819086098692371420721721198614654261877693618250476016466397215518885802548410548536225844674027156588108638668010104064148096858967621110958785258107084824552402317517783832924400144073119102123157239725401179966349857432648344764947271199671998543706826815406601311724504761572391270265471968146230426073364842577356487744459285042329176066565310042058828253595249604471455492803054708734555342175600204163434020661764323828972805256273234422091672225510521686505680145259395744964707816491058269632737579271503319787312612114912308428872760621938645234001846588200331712825513755674194909723779573766990523632029604532256335511003420585702212409273673936561530049104915858234917592763138443610104089377946165926876354084465600266342487472064576707092335249373597977637283999389960465118099574235875400984468778424943111736501576813546729964128637748505919617415747277905380721627926869768132470414926065776068191356499561936433849922324100103808395480092070787780569573479253522499550404569357303007221326097518213864810019866333761978602485198063843706406041453833591111555545955389943150720511964194560366822355323367030020820910344302490293447593910141503149164987345270408581352628045629430318793074537432491049894092108107088175772939468283563105338613663711300215801826884627116038461173351328460797010782097442376963285509870481186507169726142513535550820493306582135043030183342096186711847961714046714724147581262350679528074406284413793930038619951087834440850241469655890771548782843525490591308725542269983645364362844935044505917642586963411592284714561542629815719619717128287116474747204715904601932477540266076738555895327675404475155712146317110677411129147911889824522474376876401265372359030151561859774519740736840892469637538549768254319991787813415836556715545370821750364602566106377013957180920762120228058331329759706612966218450342784557308627993881566584782779039119869526613476632399362143377906389426224131758396264436194586952734347564047963146038703413308756868715421154190491676144941388982003301352971034772276307352406311149747460343960715228952360503734250990840990617561500748525636756702108126586117094164505208314654083933740121832776957069019525369600810084920591060421414709174368720415865681445425167395990513735601369777571317157911925992499247418095085428940083413507608601902909256565793763236631360578384170303479185821852308954424755970070546922497557224519955634616461461563175397900454038047903565592129281558254828607669639055751011352036117229403510158417723478876579813480794576241625912089301054036019356457859267559250603004932104490278639719448244373416367132017749927704449738367443547201652951265259726931958235627413402253393716285408649696581650700265041634598913130067055709589507389572565797149165852273019466084896876834006083161876554818454511169609882400788573092538413485021695539340443878068046304704976310822204226571154290022982575969969912872801239854010432929443898031246192473199302328831658172897269638356990009350070444388391135339294735060192660885286079840272646476226383204579125810994701868179240277140438565433606616263902441786870240666983385843340530756808287804897859919002400554923461728459138088330936826702082511658451848011276581732187557328334919823092146748287706694294774943834581431788551145696514684153333963428230596832269152507530815654803538503068018843510583899875759519087958609793735803524070907739083394253081922396838731253939669816453644414042358619165044476070717692621425281558424591532890144298530912997192030474728435610436008061797773654087297599855627154327536698620234909386280091891823524685114533817186978205327916150320285739318578688388342101669859968457717067740341446066948826678860798930285675799042801879272087610915481745143417632327095740941605529614538165127887919974051988202100225024020180309624063219329543780865914220972462057606258389324120632176910230367560096582100890286444406612319847316148199599880779355651062336210754286008132735829874395898630165276025311496551971300876711755492690140936564976972518595244558702420554126022247601534690811140076769217150303102540322787390782042491891406246566204438391990835509331883313901717361380379783662920003823863037602403389758805515229789231831218408142806123413752749794982180766716947643980731901441776767641133181677224025161837729080695911524769461483466243676731063518824693872589245321299163515239307981481408403910725684691733471709212411406990580116070262732876165620075705734275460867523005756155592300140857971904152846006598680803439559675673999722530718640618698020893675870496792821343542890748297116690437494156437937428201804171016829500761404789897495998706560808652895493779440954251584204725500310682999536814246585379246238710298636648343122164707129990886732808639615826735592284688321261826905187698378666064822241252018588543144493535379614528989856423380020230794529082401285001847618785514470716986030772518973597204673816771642276465590276370119488547243028401329625205131516756166127861956257830772695010232354934825551829362159452166089053678546129727870359079761304363432863869198646848138698306060899847974256217805270325635020231866551334430922953560327982919358788627797170593900971574585890581697962477356158793290007063372340678455671826540334676153728549183030972022946850387548405571896493206099927138464914758328598876361634661130168061891853230246382537546211313584920541709975743377894413367555731680493061548096901129060877495411663052934056658107057838871606994599977339749704502302230882859879483957275288267799092658200694394903947364693750209372497528684577643158581499881204862659446060263132581067353132835520425776823246872215539162893341981048112251547825813946932995054561413927264131127246123892901398602008292138114964542805509876993449195910189161409776376063868738332877588749108991432101155555270053054686248269096122012753223014017981520303529617247249570455043451461070918979357037589421180684084210270951869707202918351676659234415970627513130440620371231711379537924454854248415201237950395565422269345723422860661102897386302000831515703056204324790721874672555482582081070079403079082014415657973424698097308560203191877453903127147859270508265688753682446918371372659686290971240676232714531552208877690042242210519557427285609985268088324251284873068079448451738623298921173721019953936913565401827727430991328622756597850902894872366338512078272951650252728408372091595859398803376942068916345552050448556287691167112184845101505122779822443167701502749267103947860949426072751109238039873183236396716212933955059565859917703469009606209312064835839636061589806667504609524910135289621821060783027851953206766451484863886055321356416113873111092446010244548898640176026864179962278948286034393391601774220239542981042930999224515738111445397687656770137673811838631985565874382218227545330182013742335131728897120183198588544665545902863748936927895988250540342573297740111520813864846201085192960737675999963305538838618255535707888459942023582615536890618398583380708283538467460409186715746962968942697159739978334095392931712755064721652822229782903242963162536790789759483689706113340654538874854280437757549033517585424197371471863841442726977097649744769657160011741062541670151178388364083919913786330175807735553281452814792121597562075554424400444560177568554357967327074141746362269611985113581176034302442355873097611814157992058162585123900199474563971534020697737313687582791671350044431187421789418058550154144820392982752284265420301124835961876505666011083520479295592270989884466588564670158735716489741550329617603152671906947795562620935390700915851288390508641995530627740346493997870655006211825438874895563375319927795959027748718270175656725802213711251860077925756039954733574567802789424434719784371237686189613947729650240922720356012845622973840001305945271325205724922991935826772908731456906529157580213924042243196497281569483485052618092998549043094785736483280631113548857178461431241016452725201787234300048506921834540609089566039315129058597553515443203848914933586057882314884436558078414316684721603639035361308968848155807334047232127959382827985444276041216105216977626434631541359544662673132731287695647153677133597780014847261576653459128607731962020948740446259904009819065443577028626337761412525632423697199673424220407928695211213507856863401289174921834871953779958222110634022568675266755026987121191917135295663515659964377168238853888036603323749763442913383857890820291424077447972674735796504554349594765452898790669073886401067725321853912842965336264036874686782356623711383097921801507455629203336603953393198605932903939103831617268225179797494076549639020293293297129322532513880644697788349036557038720565443597005241269732542070192631809584004323242868460906586527334217446305380709060594693764330549763437677412826302316873787488090920096172701965622677363930324574458048222701214597295804386461240927261953573890889744419664424711349555961160703836079807017860718410621549533099315817546635758358900197584998622329512544353849742416405979360157038102096202716856827557039554266249575121396572495061270108058672159745468541707782951129304542697701198923039287654131103203194158078047587470797607259465259526563845570569206118401053921074014345162193615077585594140212626886220208688079897477891411250156606777606752629492217662163960848375327489637689692895085901318127611729384895579597071948285596942632921914710148432667728992910679218537012036870480477034536909105733466311280331488096704163657743007217263064911489287993917550024701133639698738788376326102098131672855036905724947191703890547367778211743589198246734984546726435458510089183741146373521800307392214043692115539546081222873650509410047821545317026960259466745297161728772113186912180346805892952177579590965958586930657617887180305716296848893503481949264260192632653734688312643562117212764878930526069404803644075535918337646237983409464412609474122305835401011485539436368256578034657298968699718643120969814561450224897984732737216445441835030750082583639030405374929016381767308283753853915092002006322824707475071628581948163208972308797943605533409208658013958459705526282983429489318587537833611614711102316586472808861192980248834023669989054400841648809921371313619432639892552838262978992586992872785283190009233965782667735016025450141101361779831478002125588204316478305027907035499702290610453862212434755875660390102960755657487621642903792554195363254218099006757955176538061874832622076915139985104034284988681273465029025225836278938115087408655036671179132987734203403914170836031752980007287861994270910017167475664555472833848762396092802090479702766386094697627520260288420304478889993432094792636239416283864495875429138778767828109615593567246655252088085401089364160603625813129891001981297678012229045063395941979055282983838172000801933912072670479171146226713123693194414411607118920613164362311904538269487440350334658785379841709621301969189443450010995048832358003086858776486696940587569626407588021653897799238599641574413381740534675255205168496845042493163716044431011770290793296834071768395828040710566740203861630191023397462801767757519826493675480402366944877648420968456348907871440869038768866460331484426935504852498218815157907556244001896815466089807260319296092475336331322829117196043089590587921622427692595104129816608959850292634349681729975957106175739058349748618101460542512896649348720052778631449529648847532230880271656732624010681297836400687085303100143019307614209298244244243024204926671887279586969204512522615317898491274159823606060415386497458823734217523644822230392346205489154335497309273181952383022442712305278204857273008136772710954353693467162215324229398259604789583548288755903696178113499960304047337528410193855808761253385302127054463258316762024841021725230186676092600883080633802906385198459544896929278751768224457134855242734599178930964929989251783666635214294705468112224881408439306689386667716502470921512105213477925909468993151446680007122798694491181780540881676667331638335460174134878626738525186948204627345989212084695714936423150372827758747822737956762003668174499655004465971195928265920150353395214216668822415767219592790678557037244143806121749417029967428786940662257387839276440983908202482279427863130578489020584045115478832512011635241570595702930728669937985786444199677616402401680883862866367051255839623523591124239209458284109701625462238482791555485816939319816002056004213960129236572251605949344038766942567147532754038353522384330874281308962197975439464265684085557774744997151660870610347826508506161763942462797706734487304431908908461488946999252824516954886186951951498008073467281147732073647188566217450487958571741638624371962876139393689764557871310586971583551005678222108917497474380014420564741724790313608736984534933714290877935979899341204110888504944863896705904048141962285418561467020830074017471176024588829390465320185964899700609005315890662859576705257151410440035809465530474433526886312555480088024829538436684114214251470027323701592214756447049731060337044147708944471759892658800755336674028852732514397404838587975857118159396859920508042816940478770135801920715291219120103163915475853503809075078898033510636110124867734853701284503908272828774345563998138097692450423160499840233013853794462970293005554972360784907143911799353751314106514225760117561690764671460642385059594919670186648367448288577758445370140227025238942495673180177810413226154281373964858973906448225606599288526375170272902594670867475717681980915398100445105038758850106028942954499169841910075296622118801694731077388284144897308278649107073028263414701954218284346077352836615283600356440466887368055545654999424394253987832847393846160121780521849577923202966141797884199973990851147547079667451541573168488596341067925417141136286316299125602114745876112144027066278586665

set_option maxRecDepth 100000 in
theorem identZ_g2 : single 0 cD_g2 * toL lH * toL lh_g2 ^ 2 =
      (toL lG * toL lh_g2 * th px (toL lR1_g2) - toL lR1_g2 * th px (toL lG * toL lh_g2)) +
      (toL lG * toL lh_g2 * th py (toL lR2_g2) - toL lR2_g2 * th py (toL lG * toL lh_g2)) +
      (toL lG * toL lh_g2 * th pz (toL lR3_g2) - toL lR3_g2 * th pz (toL lG * toL lh_g2)) :=
  ident_of_kron cD_g2 lH lh_g2 lG lR1_g2 lR2_g2 lR3_g2 (-1,-1,-1) (13,5,1) 43 19
    (2 ^ 388) (by norm_num) 861 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_g2 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_g2.natAbs * (1 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL lG ^ m * toL lH : L ℤ) :=
  ctdiv_of lG lH cD_g2 (1) (0,0,0) (-1,-1,0) 2 2 lh_g2 lr_g2 lR1_g2 lR2_g2 lR3_g2
    identZ_g2 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- The sum of Conjecture 2 at every prime power dividing n (`D c = 1`, so every prime is allowed). -/
theorem rowall_g2 : ∀ p n r : ℕ, p.Prime → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (4 * k + 1) * 48 ^ (n - 1 - k) * OMA.S_oeis_a337332.a k := by
  intro p n r hp _ hn
  exact local_of_ctdiv p hp (fun s m hs => ctdiv_g2 p s m hp (by simpa [cD_g2] using hp.one_lt.ne') hs) n r hn

end A337332

theorem OMA.solution : OMA.R_oeis_a337332_R1.H1 := by
  unfold OMA.R_oeis_a337332_R1.H1
  exact A337332.rowall_g2
