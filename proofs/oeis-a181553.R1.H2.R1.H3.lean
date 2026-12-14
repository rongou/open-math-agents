import OMAReductions.R_oeis_a181553_R1_H2_R1

-- Step oeis-a181553.R1.H2.R1.H3 (all primes other than 2 and 7). Credit: @MK-Henry

/-! Laurent polynomials in two variables `x, w` over a commutative ring (finitely supported functions on
`ℤ × ℤ`), Euler operators, weight bounds, list data, the l1 norm, Kronecker evaluation, and a small reflected
expression language whose identities are checked by one integer computation. -/

namespace A181553H3
open AddMonoidAlgebra

abbrev V := ℤ × ℤ
abbrev L (R : Type*) [CommRing R] := AddMonoidAlgebra R V

section Basic
variable {R : Type*} [CommRing R]

lemma ext' {f g : L R} (h : ∀ m, f.coeff m = g.coeff m) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

lemma coeff_sgl (m n : V) (r : R) : (single m r : L R).coeff n = if m = n then r else 0 := by
  rw [coeff_single, Finsupp.single_apply]

/-- The Euler operator: multiply the coefficient of `m` by `φ m`. -/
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

lemma th_pow (φ : V →+ ℤ) (f : L R) (k : ℕ) :
    th φ (f ^ (k+1)) = ((k+1 : ℕ) : L R) * f ^ k * th φ f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, th_mul, ih]
    push_cast
    ring

lemma th_ct (φ : V →+ ℤ) (f : L R) : (th φ f).coeff 0 = 0 := by
  rw [th_coeff, map_zero]; simp

lemma th_zero_single (φ : V →+ ℤ) (r : R) : th φ (single 0 r : L R) = 0 := by
  rw [th_single, map_zero]; simp

lemma th_one (φ : V →+ ℤ) : th φ (1 : L R) = 0 := by
  rw [one_def, th_zero_single]

end Basic

/-! Weight bounds -/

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

/-- Euler operator on lists (computable). -/
def thl (f : V → ℤ) (l : List (V × ℤ)) : List (V × ℤ) := l.map (fun t => (t.1, f t.1 * t.2))

lemma th_toL (φ : V →+ ℤ) (l : List (V × ℤ)) : th φ (toL l : L R) = toL (thl φ l) := by
  induction l with
  | nil => simp [toL_nil, thl]
  | cons t l ih =>
    rw [toL_cons, map_add, ih, th_single]
    simp [thl, toL_cons]

/-- Every monomial lies in the box `[a, b]`. -/
def Box (a b : V) (f : L R) : Prop := ∀ m ∈ f.coeff.support,
  a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2 ≤ m.2 ∧ m.2 ≤ b.2

lemma Box.mono {a b a' b' : V} {f : L R} (h : Box a b f) (h1 : a'.1 ≤ a.1) (h2 : b.1 ≤ b'.1)
    (h3 : a'.2 ≤ a.2) (h4 : b.2 ≤ b'.2) : Box a' b' f := by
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

lemma Box.single {a b : V} (m : V) (r : R) (h : a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2 ≤ m.2 ∧ m.2 ≤ b.2) :
    Box a b (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma Box.one : Box (0 : V) 0 (1 : L R) := by
  rw [one_def]; exact Box.single _ _ (by simp)

lemma Box.pow {a b : V} {f : L R} (hf : Box a b f) (k : ℕ) : Box (k • a) (k • b) (f ^ k) := by
  induction k with
  | zero => simpa using (Box.one (R := R))
  | succ k ih =>
    rw [pow_succ, succ_nsmul, succ_nsmul]
    exact ih.mul hf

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

lemma l1_one : l1 (1 : L ℤ) = 1 := by rw [one_def, l1_single]; rfl

lemma l1_pow (f : L ℤ) (k : ℕ) : l1 (f ^ k) ≤ l1 f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, l1_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul _ _).trans (mul_le_mul_of_nonneg_right ih (l1_nonneg f))

/-- Sum of absolute values of a list. -/
def labs (l : List (V × ℤ)) : ℤ := l.foldr (fun t acc => |t.2| + acc) 0

lemma labs_nonneg (l : List (V × ℤ)) : 0 ≤ labs l := by
  induction l with
  | nil => simp [labs]
  | cons t l ih =>
    simp only [labs, List.foldr_cons] at ih ⊢
    exact add_nonneg (abs_nonneg _) ih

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

/-! Kronecker evaluation `x ↦ T`, `w ↦ T^d1`. -/

section Kron

def kexp (d1 : ℤ) (m : V) : ℤ := m.1 + d1 * m.2

def kexpHom (d1 : ℤ) : V →+ ℤ where
  toFun := kexp d1
  map_zero' := by simp [kexp]
  map_add' a b := by simp only [kexp, Prod.fst_add, Prod.snd_add]; ring

noncomputable def kmon (T : ℚ) (hT : T ≠ 0) (d1 : ℤ) : Multiplicative V →* ℚ where
  toFun m := T ^ (kexp d1 (Multiplicative.toAdd m))
  map_one' := by
    show T ^ kexp d1 (Multiplicative.toAdd 1) = 1
    simp [kexp]
  map_mul' a b := by
    show T ^ kexp d1 (Multiplicative.toAdd (a * b)) =
      T ^ kexp d1 (Multiplicative.toAdd a) * T ^ kexp d1 (Multiplicative.toAdd b)
    rw [toAdd_mul, ← zpow_add₀ hT]
    congr 1
    exact (kexpHom d1).map_add _ _

noncomputable def ev (T : ℚ) (hT : T ≠ 0) (d1 : ℤ) : L ℤ →+* ℚ :=
  (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1)).toRingHom

lemma ev_single (T : ℚ) (hT : T ≠ 0) (d1 : ℤ) (m : V) (c : ℤ) :
    ev T hT d1 (single m c) = c * T ^ (kexp d1 m) := by
  simp [ev, kmon]

theorem eq_zero_of_ev (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 : ℤ) (P : L ℤ)
    (hinj : ∀ a ∈ P.coeff.support, ∀ b ∈ P.coeff.support, kexp d1 a = kexp d1 b → a = b)
    (hbd : ∀ m, |P.coeff m| < T) (h : ev T hT d1 P = 0) : P = 0 := by
  classical
  by_contra hP
  have hne : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hP (AddMonoidAlgebra.ext h0)
  obtain ⟨m0, hm0, hmin⟩ := P.coeff.support.exists_min_image (kexp d1) hne
  set e0 := kexp d1 m0
  set N : ℤ := ∑ m ∈ P.coeff.support, P.coeff m * ((T ^ (kexp d1 m - e0).toNat : ℕ) : ℤ) with hN
  have hev : ev T hT d1 P = ∑ m ∈ P.coeff.support, (P.coeff m : ℚ) * (T : ℚ) ^ (kexp d1 m) := by
    rw [show ev T hT d1 P = (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1)) P from rfl,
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
  have hsplit : N = P.coeff m0 + ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 m - e0).toNat : ℕ) : ℤ) := by
    rw [hN, ← Finset.add_sum_erase _ _ hm0]
    simp [e0]
  have hdvd : (T : ℤ) ∣ ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 m - e0).toNat : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hne' : m ≠ m0 := Finset.ne_of_mem_erase hm
    have hlt : e0 < kexp d1 m := by
      rcases (hmin m hm').lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (hinj m hm' m0 hm0 h1.symm) hne'
    have hpos : 0 < (kexp d1 m - e0).toNat := by omega
    apply Dvd.dvd.mul_left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hk, pow_succ]
    push_cast
    exact Dvd.intro_left _ rfl
  have hd0 : (T : ℤ) ∣ P.coeff m0 := by
    have : P.coeff m0 = N - ∑ m ∈ P.coeff.support.erase m0,
        P.coeff m * ((T ^ (kexp d1 m - e0).toNat : ℕ) : ℤ) := by rw [hsplit]; ring
    rw [this, hN0, zero_sub]
    exact (dvd_neg).mpr hdvd
  have hz : P.coeff m0 = 0 := Int.eq_zero_of_abs_lt_dvd hd0 (hbd m0)
  exact (Finsupp.mem_support_iff.mp hm0) hz

/-- Injectivity of the Kronecker exponent on a box of width `< d1` in `x`. -/
lemma kexp_inj (d1 : ℤ) (lo hi a b : V) (hd1 : hi.1 - lo.1 < d1)
    (ha : lo.1 ≤ a.1 ∧ a.1 ≤ hi.1 ∧ lo.2 ≤ a.2 ∧ a.2 ≤ hi.2)
    (hb : lo.1 ≤ b.1 ∧ b.1 ≤ hi.1 ∧ lo.2 ≤ b.2 ∧ b.2 ≤ hi.2)
    (h : kexp d1 a = kexp d1 b) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [kexp] at h
  dsimp only at ha hb
  have hd1p : 0 < d1 := by omega
  have e0 : (a1 - b1) + d1 * (a2 - b2) = 0 := by linear_combination h
  have h1 : a1 - b1 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := d1)
    · exact ⟨-(a2 - b2), by linear_combination e0⟩
    · rw [abs_lt]; constructor <;> omega
  have e1 : d1 * (a2 - b2) = 0 := by linear_combination e0 - h1
  have h2 : a2 - b2 = 0 := (mul_eq_zero.mp e1).resolve_left hd1p.ne'
  have : a1 = b1 := by linarith
  have : a2 = b2 := by linarith
  subst_vars; rfl

/-- Shift making all Kronecker exponents of a list nonnegative. -/
def lsh (d1 : ℤ) (l : List (V × ℤ)) : ℕ := l.foldr (fun t acc => max acc (-(kexp d1 t.1)).toNat) 0

lemma lsh_spec (d1 : ℤ) (l : List (V × ℤ)) : ∀ t ∈ l, 0 ≤ kexp d1 t.1 + (lsh d1 l : ℤ) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    intro t ht
    have e : (lsh d1 (s :: l) : ℤ) = max (lsh d1 l : ℤ) ((-(kexp d1 s.1)).toNat : ℤ) := by
      simp only [lsh, List.foldr_cons, Nat.cast_max]
    rw [e]
    rcases List.mem_cons.mp ht with h | h
    · subst h
      have h2 : -(kexp d1 t.1) ≤ ((-(kexp d1 t.1)).toNat : ℤ) := Int.self_le_toNat _
      omega
    · have h1 := ih t h
      omega

/-- Integer value of a list: `Σ c · T^(kexp m + S)`. -/
def kvl (T : ℕ) (d1 : ℤ) (S : ℕ) (l : List (V × ℤ)) : ℤ :=
  l.foldr (fun t acc => t.2 * ((T ^ (kexp d1 t.1 + S).toNat : ℕ) : ℤ) + acc) 0

lemma ev_toL (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 : ℤ) (S : ℕ) (l : List (V × ℤ))
    (h : ∀ t ∈ l, 0 ≤ kexp d1 t.1 + (S : ℤ)) :
    ev T hT d1 (toL l) * (T : ℚ) ^ S = kvl T d1 S l := by
  induction l with
  | nil => simp [toL_nil, kvl]
  | cons t l ih =>
    rw [toL_cons, map_add, add_mul, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), ev_single]
    simp only [kvl, List.foldr_cons]
    push_cast
    have h0 := h t List.mem_cons_self
    rw [mul_assoc, ← zpow_natCast (T : ℚ) S, ← zpow_add₀ hT, ← zpow_natCast, Int.toNat_of_nonneg h0]

end Kron

/-! Reflected expressions -/

inductive Ex
  | c (z : ℤ)
  | leaf (l : List (V × ℤ))
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | pw (a : Ex) (k : ℕ)

namespace Ex

noncomputable def den (R : Type*) [CommRing R] : Ex → L R
  | c z => single 0 (z : R)
  | leaf l => toL l
  | add a b => den R a + den R b
  | sub a b => den R a - den R b
  | mul a b => den R a * den R b
  | pw a k => den R a ^ k

lemma den_map {R S : Type*} [CommRing R] [CommRing S] (F : R →+* S) (e : Ex) :
    mapRingHom V F (den R e) = den S e := by
  induction e with
  | c z => simp [den, mapRingHom_single]
  | leaf l => exact map_toL F l
  | add a b ha hb => rw [den, den, map_add, ha, hb]
  | sub a b ha hb => rw [den, den, map_sub, ha, hb]
  | mul a b ha hb => rw [den, den, map_mul, ha, hb]
  | pw a k ha => rw [den, den, map_pow, ha]

/-- Euler operator pushed through by Leibniz. -/
def thE (f : V → ℤ) : Ex → Ex
  | c _ => c 0
  | leaf l => leaf (thl f l)
  | add a b => add (thE f a) (thE f b)
  | sub a b => sub (thE f a) (thE f b)
  | mul a b => add (mul (thE f a) b) (mul a (thE f b))
  | pw _ 0 => c 0
  | pw a (k+1) => mul (mul (c (k+1)) (pw a k)) (thE f a)

lemma den_thE {R : Type*} [CommRing R] (φ : V →+ ℤ) (e : Ex) :
    den R (thE φ e) = th φ (den R e) := by
  induction e with
  | c z => simp [thE, den, th_zero_single]
  | leaf l => exact (th_toL φ l).symm
  | add a b ha hb => rw [thE, den, den, ha, hb, map_add]
  | sub a b ha hb => rw [thE, den, den, ha, hb, map_sub]
  | mul a b ha hb => rw [thE, den, den, den, den, ha, hb, th_mul]
  | pw a k ha =>
    cases k with
    | zero => simp [thE, den, th_one]
    | succ k =>
      simp only [thE, den]
      rw [ha, th_pow, natCast_def]
      congr 3
      simp

/-- Box of a list (contains 0). -/
def lbox : List (V × ℤ) → V × V
  | [] => ((0, 0), (0, 0))
  | t :: l => ((min t.1.1 (lbox l).1.1, min t.1.2 (lbox l).1.2),
      (max t.1.1 (lbox l).2.1, max t.1.2 (lbox l).2.2))

lemma box_toL {R : Type*} [CommRing R] (l : List (V × ℤ)) :
    Box (lbox l).1 (lbox l).2 (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    rw [toL_cons]
    apply Box.add
    · apply Box.single
      simp only [lbox]
      omega
    · apply Box.mono ih <;> simp only [lbox] <;> omega

def box : Ex → V × V
  | c _ => ((0, 0), (0, 0))
  | leaf l => lbox l
  | add a b => ((min (box a).1.1 (box b).1.1, min (box a).1.2 (box b).1.2),
      (max (box a).2.1 (box b).2.1, max (box a).2.2 (box b).2.2))
  | sub a b => ((min (box a).1.1 (box b).1.1, min (box a).1.2 (box b).1.2),
      (max (box a).2.1 (box b).2.1, max (box a).2.2 (box b).2.2))
  | mul a b => ((box a).1 + (box b).1, (box a).2 + (box b).2)
  | pw a k => (k • (box a).1, k • (box a).2)

lemma box_den {R : Type*} [CommRing R] (e : Ex) : Box (box e).1 (box e).2 (den R e) := by
  induction e with
  | c z => exact Box.single _ _ (by simp [box])
  | leaf l => exact box_toL l
  | add a b ha hb =>
    apply Box.add
    · apply Box.mono ha <;> simp only [box] <;> omega
    · apply Box.mono hb <;> simp only [box] <;> omega
  | sub a b ha hb =>
    apply Box.sub
    · apply Box.mono ha <;> simp only [box] <;> omega
    · apply Box.mono hb <;> simp only [box] <;> omega
  | mul a b ha hb => exact ha.mul hb
  | pw a k ha => exact ha.pow k

/-- l1 bound. -/
def lb : Ex → ℤ
  | c z => |z|
  | leaf l => labs l
  | add a b => lb a + lb b
  | sub a b => lb a + lb b
  | mul a b => lb a * lb b
  | pw a k => lb a ^ k

lemma l1_den (e : Ex) : l1 (den ℤ e) ≤ lb e := by
  induction e with
  | c z => simp [den, lb, l1_single]
  | leaf l => exact l1_toL l
  | add a b ha hb => exact (l1_add _ _).trans (add_le_add ha hb)
  | sub a b ha hb => exact (l1_sub _ _).trans (add_le_add ha hb)
  | mul a b ha hb =>
    exact (l1_mul _ _).trans (mul_le_mul ha hb (l1_nonneg _) ((l1_nonneg _).trans ha))
  | pw a k ha =>
    exact (l1_pow _ _).trans (pow_le_pow_left₀ (l1_nonneg _) ha k)

/-- Shift of the Kronecker value. -/
def sh (d1 : ℤ) : Ex → ℕ
  | c _ => 0
  | leaf l => lsh d1 l
  | add a b => max (sh d1 a) (sh d1 b)
  | sub a b => max (sh d1 a) (sh d1 b)
  | mul a b => sh d1 a + sh d1 b
  | pw a k => k * sh d1 a

/-- Kronecker value, scaled by `T^(sh e)`. -/
def kv (T : ℕ) (d1 : ℤ) : Ex → ℤ
  | c z => z
  | leaf l => kvl T d1 (lsh d1 l) l
  | add a b => kv T d1 a * ((T ^ (max (sh d1 a) (sh d1 b) - sh d1 a) : ℕ) : ℤ) +
      kv T d1 b * ((T ^ (max (sh d1 a) (sh d1 b) - sh d1 b) : ℕ) : ℤ)
  | sub a b => kv T d1 a * ((T ^ (max (sh d1 a) (sh d1 b) - sh d1 a) : ℕ) : ℤ) -
      kv T d1 b * ((T ^ (max (sh d1 a) (sh d1 b) - sh d1 b) : ℕ) : ℤ)
  | mul a b => kv T d1 a * kv T d1 b
  | pw a k => kv T d1 a ^ k

lemma ev_den (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 : ℤ) (e : Ex) :
    ev T hT d1 (den ℤ e) * (T : ℚ) ^ (sh d1 e) = kv T d1 e := by
  have key : ∀ (x : ℚ) (s t : ℕ), s ≤ t → x * (T : ℚ) ^ t = (x * (T : ℚ) ^ s) * (T : ℚ) ^ (t - s) :=
    fun x s t hst => by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hst]
  induction e with
  | c z => simp [den, sh, kv, ev_single, kexp]
  | leaf l => exact ev_toL T hT d1 _ l (lsh_spec d1 l)
  | add a b ha hb =>
    rw [den, map_add, add_mul, sh, kv, key _ (sh d1 a) _ (le_max_left _ _),
      key (ev T hT d1 (den ℤ b)) (sh d1 b) _ (le_max_right _ _), ha, hb]
    push_cast; ring
  | sub a b ha hb =>
    rw [den, map_sub, sub_mul, sh, kv, key _ (sh d1 a) _ (le_max_left _ _),
      key (ev T hT d1 (den ℤ b)) (sh d1 b) _ (le_max_right _ _), ha, hb]
    push_cast; ring
  | mul a b ha hb =>
    rw [den, map_mul, sh, kv, pow_add, Int.cast_mul, ← ha, ← hb]
    ring
  | pw a k ha =>
    rw [den, map_pow, sh, kv, Int.cast_pow, ← ha, mul_pow, ← pow_mul, mul_comm (sh d1 a) k]

/-- An expression vanishes if its Kronecker value does (box of width `< d1` in `x`, l1 bound `< T`). -/
theorem eq_zero (e : Ex) (T : ℕ) (d1 : ℤ) (hT0 : 0 < T)
    (hw : (box e).2.1 - (box e).1.1 < d1) (hbd : lb e < T) (hk : kv T d1 e = 0) : den ℤ e = 0 := by
  have hT : (T : ℚ) ≠ 0 := by exact_mod_cast hT0.ne'
  apply eq_zero_of_ev T hT d1 (den ℤ e)
  · intro a ha b hb hab
    exact kexp_inj d1 (box e).1 (box e).2 a b hw (box_den e a ha) (box_den e b hb) hab
  · intro m
    exact lt_of_le_of_lt ((abs_coeff_le _ m).trans (l1_den e)) hbd
  · have h1 := ev_den T hT d1 e
    rw [hk, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ hT)

/-- Weight bound for the weight `(1,1)`. -/
def lwb (l : List (V × ℤ)) : ℤ := l.foldr (fun t acc => max acc (t.1.1 + t.1.2)) 0

def wb : Ex → ℤ
  | c _ => 0
  | leaf l => lwb l
  | add a b => max (wb a) (wb b)
  | sub a b => max (wb a) (wb b)
  | mul a b => wb a + wb b
  | pw a k => k * wb a

end Ex

/-- The weight `m ↦ m.1 + m.2`. -/
def w11 : V →+ ℤ where
  toFun m := m.1 + m.2
  map_zero' := rfl
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; ring

def px : V →+ ℤ where
  toFun m := m.1
  map_zero' := rfl
  map_add' _ _ := rfl

def py : V →+ ℤ where
  toFun m := m.2
  map_zero' := rfl
  map_add' _ _ := rfl

namespace Ex

lemma lwb_nonneg (l : List (V × ℤ)) : 0 ≤ lwb l := by
  induction l with
  | nil => simp [lwb]
  | cons t l ih => simp only [lwb, List.foldr_cons] at ih ⊢; exact le_trans ih (le_max_left _ _)

lemma wtb_toL {R : Type*} [CommRing R] (l : List (V × ℤ)) : WtB w11 (lwb l) (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    rw [toL_cons]
    apply WtB.add
    · apply WtB.single
      simp only [lwb, List.foldr_cons, w11, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact le_max_right _ _
    · apply ih.mono
      simp only [lwb, List.foldr_cons]
      exact le_max_left _ _

lemma wb_nonneg (e : Ex) : 0 ≤ wb e := by
  induction e with
  | c z => simp [wb]
  | leaf l => exact lwb_nonneg l
  | add a b ha hb => exact le_trans ha (le_max_left _ _)
  | sub a b ha hb => exact le_trans ha (le_max_left _ _)
  | mul a b ha hb => simp only [wb]; omega
  | pw a k ha => simp only [wb]; exact mul_nonneg (Int.natCast_nonneg k) ha

lemma wtb_den {R : Type*} [CommRing R] (e : Ex) : WtB w11 (wb e) (den R e) := by
  induction e with
  | c z => exact WtB.single _ _ (by simp [wb])
  | leaf l => exact wtb_toL l
  | add a b ha hb => exact (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))
  | sub a b ha hb => exact (ha.mono (le_max_left _ _)).sub (hb.mono (le_max_right _ _))
  | mul a b ha hb => exact ha.mul hb
  | pw a k ha => exact ha.pow k

end Ex

end A181553H3

/-! The caret lemma with a truncated inverse of the pole factor `h` (corner coefficient 1), over any
commutative ring. From the identities
  (K1) h θ₁r₁ - r₁ θ₁h + h θ₂r₂ - r₂ θ₂h = 12 E - 3 F h²,
  (K2) h (r₁ θ₁N + r₂ θ₂N) = (8 N - 2 s) E - 40 F N h²
one gets, with `g = x^(-v) Σ_{k<M} (-r)^k` and `Q(n) = CT[E g² N^(n-1)]`, `Z(n) = CT[F N^n]`:
  12 Q(1) = 3 Z(0),   (8m+20) Q(m+2) = 2(m+1) s Q(m+1) + (40m+43) Z(m+1). -/

namespace A181553H3
open AddMonoidAlgebra

section Caret
variable {K : Type*} [CommRing K]

noncomputable def ct : L K →+ K where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ct_apply (f : L K) : ct f = f.coeff 0 := rfl

lemma ct_natCast_mul (k : ℕ) (f : L K) : ct ((k : L K) * f) = (k : K) * ct f := by
  rw [ct_apply, ct_apply, natCast_def, coeff_single_mul_apply]
  simp

lemma ct_single0_mul (c : K) (f : L K) : ct (single 0 c * f) = c * ct f := by
  rw [ct_apply, ct_apply, coeff_single_mul_apply]
  simp

lemma ct_th (δ : V →+ ℤ) (f : L K) : ct (th δ f) = 0 := th_ct δ f

lemma piece (δ : V →+ ℤ) (N h g r Er : L K) (m : ℕ) (hE : h * g = 1 - Er) :
    N ^ m * g ^ 2 * (N * (h * th δ r - r * th δ h) + ((m+1 : ℕ) : L K) * (h * (r * th δ N))) =
      (1 - Er) * th δ (r * g * N ^ (m+1)) + N ^ (m+1) * r * g * th δ Er := by
  have hthE : th δ h * g + h * th δ g = - th δ Er := by
    rw [← th_mul, hE, map_sub, th_one, zero_sub]
  have e1 : th δ (r * g * N ^ (m+1)) = th δ r * g * N ^ (m+1) + r * th δ g * N ^ (m+1) +
      r * g * (((m+1 : ℕ) : L K) * N ^ m * th δ N) := by
    rw [th_mul, th_mul, th_pow]
    ring
  rw [e1]
  linear_combination (th δ r * g * N ^ (m+1) + r * th δ g * N ^ (m+1) +
      r * g * (((m+1 : ℕ) : L K) * N ^ m * th δ N)) * hE - (N ^ (m+1) * r * g) * hthE

lemma piece0 (δ : V →+ ℤ) (h g r Er : L K) (hE : h * g = 1 - Er) :
    g ^ 2 * (h * th δ r - r * th δ h) = (1 - Er) * th δ (r * g) + r * g * th δ Er := by
  have hthE : th δ h * g + h * th δ g = - th δ Er := by
    rw [← th_mul, hE, map_sub, th_one, zero_sub]
  rw [th_mul]
  linear_combination (th δ r * g + r * th δ g) * hE - (r * g) * hthE

/-- The common setting: identities, corner form of `h`, weights. -/
structure Caret (N F E h r r1 r2 g : L K) (v : V) (s : K) (KR : ℤ) (M : ℕ) : Prop where
  K1 : h * th px r1 - r1 * th px h + (h * th py r2 - r2 * th py h) = 12 * E - 3 * F * h ^ 2
  K2 : h * (r1 * th px N + r2 * th py N) = (8 * N - 2 * single 0 s) * E - 40 * F * N * h ^ 2
  hh : h = single v 1 * (1 + r)
  hg : g = single (-v) 1 * ∑ k ∈ Finset.range M, (-r) ^ k
  hv : 0 ≤ w11 v
  hr : WtB w11 (-1) r
  hN : WtB w11 3 N
  hF : WtB w11 1 F
  hR1 : WtB w11 KR r1
  hR2 : WtB w11 KR r2
  hKR : 1 ≤ KR

variable {N F E h r r1 r2 g : L K} {v : V} {s : K} {KR : ℤ} {M : ℕ}

lemma Caret.hhg (C : Caret N F E h r r1 r2 g v s KR M) : h * g = 1 - (-r) ^ M := by
  have h1 : single v (1 : K) * single (-v) 1 = 1 := by
    rw [single_mul_single, one_mul, add_neg_cancel, one_def]
  have h3 : (1 - (-r)) * ∑ k ∈ Finset.range M, (-r) ^ k = 1 - (-r) ^ M := mul_neg_geom_sum (-r) M
  rw [C.hh, C.hg]
  linear_combination ((1 + r) * ∑ k ∈ Finset.range M, (-r) ^ k) * h1 + h3

lemma Caret.g_w (C : Caret N F E h r r1 r2 g v s KR M) : WtB w11 0 g := by
  have he : WtB w11 (-1) (-r) := C.hr.neg
  have hpow : ∀ k : ℕ, WtB w11 0 ((-r) ^ k) := fun k => (he.pow k).mono (by
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith)
  have h1 := WtB.single (φ := w11) (R := K) (-v) 1 (le_refl _)
  have h2 := WtB.sum (φ := w11) (A := 0) (Finset.range M) (fun k => (-r) ^ k) (fun k _ => hpow k)
  rw [C.hg]
  refine (h1.mul h2).mono ?_
  have := C.hv
  rw [map_neg]; linarith

lemma Caret.E_w (C : Caret N F E h r r1 r2 g v s KR M) : WtB w11 (-(M : ℤ)) ((-r) ^ M) :=
  (C.hr.neg.pow M).mono (by linarith)

theorem Caret.zero (C : Caret N F E h r r1 r2 g v s KR M) (hM : KR < M) :
    12 * ct (E * g ^ 2) = 3 * ct F := by
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have hKR := C.hKR
  have hhg := C.hhg
  set Er := (-r) ^ M with hEr
  have q1 := piece0 px h g r1 Er hhg
  have q2 := piece0 py h g r2 Er hhg
  have key : ((12 : ℕ) : L K) * (E * g ^ 2) - ((3 : ℕ) : L K) * F =
      ((1 - Er) * th px (r1 * g) + r1 * g * th px Er) + ((1 - Er) * th py (r2 * g) + r2 * g * th py Er)
        + ((3 : ℕ) : L K) * (F * (Er * Er - Er - Er)) := by
    linear_combination (norm := (push_cast; ring1)) q1 + q2 - g ^ 2 * C.K1 +
      3 * F * (h * g + 1 - Er) * hhg
  have hEw := C.E_w
  have hgw := C.g_w
  have vW : ∀ (δ : V →+ ℤ) (R0 : L K), WtB w11 KR R0 → ct ((1 - Er) * th δ (R0 * g)) = 0 := by
    intro δ R0 hR0
    rw [sub_mul, one_mul, map_sub, ct_th, zero_sub, neg_eq_zero, ct_apply]
    apply ct_eq_zero (hEw.mul ((hR0.mul hgw).th δ))
    linarith
  have vE : ∀ (δ : V →+ ℤ) (R0 : L K), WtB w11 KR R0 → ct (R0 * g * th δ Er) = 0 := by
    intro δ R0 hR0
    rw [ct_apply]
    apply ct_eq_zero ((hR0.mul hgw).mul (hEw.th δ))
    linarith
  have vF : ct (F * (Er * Er - Er - Er)) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (C.hF.mul (((hEw.mul hEw).mono (by linarith)).sub hEw |>.sub hEw))
    linarith
  have hct := congrArg ct key
  simp only [map_add, map_sub, ct_natCast_mul, vW px r1 C.hR1, vW py r2 C.hR2, vE px r1 C.hR1,
    vE py r2 C.hR2, vF] at hct
  push_cast at hct
  linear_combination hct

theorem Caret.succ (C : Caret N F E h r r1 r2 g v s KR M) (m : ℕ) (hM : KR + 3 * ((m : ℤ) + 1) < M) :
    ((8 * m + 20 : ℕ) : K) * ct (E * g ^ 2 * N ^ (m+1)) =
      ((2 * (m+1) : ℕ) : K) * s * ct (E * g ^ 2 * N ^ m) + ((40 * m + 43 : ℕ) : K) * ct (F * N ^ (m+1)) := by
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have hKR := C.hKR
  have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hhg := C.hhg
  set Er := (-r) ^ M with hEr
  have p1 := piece px N h g r1 Er m hhg
  have p2 := piece py N h g r2 Er m hhg
  have key : ((8 * m + 20 : ℕ) : L K) * (E * g ^ 2 * N ^ (m+1)) -
      ((2 * (m+1) : ℕ) : L K) * (single 0 s * (E * g ^ 2 * N ^ m)) -
      ((40 * m + 43 : ℕ) : L K) * (F * N ^ (m+1)) =
      ((1 - Er) * th px (r1 * g * N ^ (m+1)) + N ^ (m+1) * r1 * g * th px Er) +
      ((1 - Er) * th py (r2 * g * N ^ (m+1)) + N ^ (m+1) * r2 * g * th py Er) +
      ((40 * m + 43 : ℕ) : L K) * (F * N ^ (m+1) * (Er * Er - Er - Er)) := by
    linear_combination (norm := (push_cast; ring1)) p1 + p2 - (N ^ (m+1) * g ^ 2) * C.K1 -
      (((m+1 : ℕ) : L K) * N ^ m * g ^ 2) * C.K2 +
      ((40 * m + 43 : ℕ) : L K) * F * N ^ (m+1) * (h * g + 1 - Er) * hhg
  have hEw := C.E_w
  have hgw := C.g_w
  have hNp : WtB w11 (((m+1 : ℕ) : ℤ) * 3) (N ^ (m+1)) := C.hN.pow (m+1)
  have hm3 : (((m+1 : ℕ) : ℤ) * 3) = 3 * ((m : ℤ) + 1) := by push_cast; ring
  have vW : ∀ (δ : V →+ ℤ) (R0 : L K), WtB w11 KR R0 →
      ct ((1 - Er) * th δ (R0 * g * N ^ (m+1))) = 0 := by
    intro δ R0 hR0
    rw [sub_mul, one_mul, map_sub, ct_th, zero_sub, neg_eq_zero, ct_apply]
    apply ct_eq_zero (hEw.mul (((hR0.mul hgw).mul hNp).th δ))
    rw [hm3]; linarith
  have vE : ∀ (δ : V →+ ℤ) (R0 : L K), WtB w11 KR R0 → ct (N ^ (m+1) * R0 * g * th δ Er) = 0 := by
    intro δ R0 hR0
    rw [ct_apply]
    apply ct_eq_zero (((hNp.mul hR0).mul hgw).mul (hEw.th δ))
    rw [hm3]; linarith
  have vF : ct (F * N ^ (m+1) * (Er * Er - Er - Er)) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero ((C.hF.mul hNp).mul (((hEw.mul hEw).mono (by linarith)).sub hEw |>.sub hEw))
    have := C.hKR
    rw [hm3]; linarith
  have hct := congrArg ct key
  simp only [map_add, map_sub, ct_natCast_mul, ct_single0_mul, vW px r1 C.hR1, vW py r2 C.hR2,
    vE px r1 C.hR1, vE py r2 C.hR2, vF] at hct
  linear_combination hct

end Caret

end A181553H3

/-! The constant term `CT[(4 - b) N^n] = a(n) (4 C(4n,2n) - C(4n+2,2n+1))` for `N = a b²`,
`a = x + 98 + 1/x`, `b = w + 2 + 1/w`, by embedding polynomials in `x` and in `w`. -/

namespace A181553H3
open AddMonoidAlgebra Polynomial Finset

def lax : List (V × ℤ) := [((1, 0), 1), ((0, 0), 98), ((-1, 0), 1)]
def lbw : List (V × ℤ) := [((0, 1), 1), ((0, 0), 2), ((0, -1), 1)]

/-- `x ↦ X` and `w ↦ X`. -/
noncomputable def phx : ℤ[X] →+* L ℤ := eval₂RingHom (Int.castRingHom (L ℤ)) (single (1, 0) 1)
noncomputable def phw : ℤ[X] →+* L ℤ := eval₂RingHom (Int.castRingHom (L ℤ)) (single (0, 1) 1)

lemma phx_monomial (n : ℕ) (a : ℤ) : phx (monomial n a) = single ((n : ℤ), 0) a := by
  rw [phx, coe_eval₂RingHom, eval₂_monomial, single_pow, eq_intCast, intCast_def, single_mul_single]
  simp [Prod.smul_mk]

lemma phw_monomial (n : ℕ) (a : ℤ) : phw (monomial n a) = single (0, (n : ℤ)) a := by
  rw [phw, coe_eval₂RingHom, eval₂_monomial, single_pow, eq_intCast, intCast_def, single_mul_single]
  simp [Prod.smul_mk]

lemma coeff_ph_mul (P Q : ℤ[X]) (i j : ℕ) :
    (phx P * phw Q).coeff ((i : ℤ), (j : ℤ)) = P.coeff i * Q.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add, add_mul]
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add, mul_add]
    | monomial m b =>
      rw [phx_monomial, phw_monomial, single_mul_single, coeff_sgl, Polynomial.coeff_monomial,
        Polynomial.coeff_monomial]
      by_cases hn : n = i <;> by_cases hm : m = j <;> simp [hn, hm]

lemma ax_eq : (toL lax : L ℤ) = single (-1, 0) 1 * phx (X ^ 2 + C 98 * X + 1) := by
  have e1 : (X ^ 2 + C 98 * X + 1 : ℤ[X]) = monomial 2 1 + monomial 1 98 + monomial 0 1 := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_1]
    ring
  rw [e1, map_add, map_add, phx_monomial, phx_monomial, phx_monomial]
  simp [lax, toL_cons, toL_nil, mul_add, single_mul_single]
  ring

lemma bw_eq : (toL lbw : L ℤ) = single (0, -1) 1 * phw ((X + 1) ^ 2) := by
  have e1 : ((X + 1) ^ 2 : ℤ[X]) = monomial 2 1 + monomial 1 2 + monomial 0 1 := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_1,
      show (C (2 : ℤ) : ℤ[X]) = 2 from map_ofNat C 2]
    ring
  rw [e1, map_add, map_add, phw_monomial, phw_monomial, phw_monomial]
  simp [lbw, toL_cons, toL_nil, mul_add, single_mul_single]
  ring

lemma single_pow' (m : V) (k : ℕ) : (single m (1 : ℤ) : L ℤ) ^ k = single (k • m) 1 := by
  rw [single_pow, one_pow]

/-- The central coefficient of `(X² + 98 X + 1)^n` is `a(n)`. -/
lemma coeff_Pa (n : ℕ) : ((X ^ 2 + C 98 * X + 1 : ℤ[X]) ^ n).coeff n = (OMA.S_oeis_a181553.a n : ℤ) := by
  have e : (X ^ 2 + C 98 * X + 1 : ℤ[X]) = expand ℤ 2 (X + 1) + C 98 * X := by
    rw [map_add, expand_X, map_one]; ring
  rw [e, add_pow, finset_sum_coeff]
  have hterm : ∀ m ∈ range (n + 1), ((expand ℤ 2 (X + 1)) ^ m * (C 98 * X) ^ (n - m) *
      (n.choose m : ℤ[X])).coeff n =
      if 2 ∣ m then ((m.choose (m / 2) : ℤ) * 98 ^ (n - m) * (n.choose m : ℤ)) else 0 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have e2 : (expand ℤ 2 (X + 1)) ^ m * (C 98 * X) ^ (n - m) * (n.choose m : ℤ[X]) =
        C ((98 : ℤ) ^ (n - m) * (n.choose m : ℤ)) * ((expand ℤ 2 (X + 1)) ^ m * X ^ (n - m)) := by
      rw [← map_natCast C, mul_pow, ← C_pow, C_mul]; ring
    rw [e2, coeff_C_mul, coeff_mul_X_pow', if_pos (Nat.sub_le n m), show n - (n - m) = m by omega,
      ← map_pow, coeff_expand two_pos, coeff_X_add_one_pow]
    split_ifs <;> ring
  rw [sum_congr rfl hterm, ← sum_filter]
  have himg : (range (n + 1)).filter (fun m => 2 ∣ m) = (range (n / 2 + 1)).image (fun k => 2 * k) := by
    ext m
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨m / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himg, sum_image (fun a _ b _ h => by omega)]
  unfold OMA.S_oeis_a181553.a
  push_cast
  apply sum_congr rfl
  intro k hk
  rw [show 2 * k / 2 = k by omega]
  ring

lemma axbw (n k : ℕ) : (toL lax : L ℤ) ^ n * toL lbw ^ k =
    single (-(n : ℤ), -(k : ℤ)) 1 * (phx ((X ^ 2 + C 98 * X + 1) ^ n) * phw ((X + 1) ^ (2 * k))) := by
  rw [ax_eq, bw_eq, mul_pow, mul_pow, single_pow', single_pow', ← map_pow, ← map_pow, ← pow_mul]
  have e1 : n • ((-1, 0) : V) = (-(n : ℤ), 0) := by simp [Prod.smul_mk]
  have e2 : k • ((0, -1) : V) = (0, -(k : ℤ)) := by simp [Prod.smul_mk]
  have e3 : (single (-(n : ℤ), -(k : ℤ)) (1 : ℤ) : L ℤ) = single (-(n : ℤ), 0) 1 * single (0, -(k : ℤ)) 1 := by
    rw [single_mul_single]; simp
  rw [e1, e2, e3]
  ring

lemma ct_axbw (n k : ℕ) :
    ct ((toL lax : L ℤ) ^ n * toL lbw ^ k) = (OMA.S_oeis_a181553.a n : ℤ) * ((2 * k).choose k : ℤ) := by
  rw [axbw, ct_apply, coeff_single_mul_apply, one_mul]
  have e : -((-(n : ℤ), -(k : ℤ)) : V) + 0 = ((n : ℤ), (k : ℤ)) := by simp
  rw [e, coeff_ph_mul, coeff_Pa, coeff_X_add_one_pow]

/-- `CT[(4 - b) a^n b^(2n)]` over ℤ. -/
theorem ct_F2N (n : ℕ) :
    ct ((single 0 4 - toL lbw) * ((toL lax : L ℤ) * toL lbw ^ 2) ^ n) =
      (OMA.S_oeis_a181553.a n : ℤ) * (4 * ((4 * n).choose (2 * n) : ℤ) - ((4 * n + 2).choose (2 * n + 1) : ℤ)) := by
  have e : (single 0 4 - toL lbw) * ((toL lax : L ℤ) * toL lbw ^ 2) ^ n =
      single 0 4 * (toL lax ^ n * toL lbw ^ (2 * n)) - toL lax ^ n * toL lbw ^ (2 * n + 1) := by
    rw [mul_pow, ← pow_mul, pow_succ]
    ring
  rw [e, map_sub, ct_single0_mul, ct_axbw, ct_axbw, show 2 * (2 * n) = 4 * n by ring,
    show 2 * (2 * n + 1) = 4 * n + 2 by ring]
  ring

end A181553H3

/-! Data of the caret certificate (A181553): the pole factors, the numerators A, B (times 14) and
Enum/12 (times 56) as polynomials in `a = x + 98 + 1/x`, `b = w + 2 + 1/w`, the corner remainder of `h`,
and the two certificate identities, checked by Kronecker substitution. -/

namespace A181553H3
open AddMonoidAlgebra

/-- (a-96)(a-100) -/
def lDa : List ((ℕ × ℕ) × ℤ) :=
  [((2, 0), 1), ((1, 0), -196), ((0, 0), 9600)]

/-- b(b-4) -/
def lDb : List ((ℕ × ℕ) × ℤ) :=
  [((0, 2), 1), ((0, 1), -4)]

/-- pole curve of the section P -/
def lFP : List ((ℕ × ℕ) × ℤ) :=
  [((3, 1), 1), ((2, 1), -200), ((1, 1), 10000), ((1, 0), 10752), ((0, 1), 9216), ((0, 0), -1075200)]

/-- pole curve of the section R -/
def lFR : List ((ℕ × ℕ) × ℤ) :=
  [((6, 1), 1), ((5, 1), -776), ((4, 1), 249616), ((4, 0), -21504), ((3, 1), -42550272), ((3, 0),
  10407936), ((2, 1), 4055851008), ((2, 0), -1866203136), ((1, 1), -205095960576), ((1, 0),
  146852020224), ((0, 1), 4299816960000), ((0, 0), -4280706662400)]

/-- 14 A -/
def lA : List ((ℕ × ℕ) × ℤ) :=
  [((12, 6), -80080), ((12, 5), -360094), ((12, 4), 1399608), ((12, 3), 3136), ((11, 6), 93854096),
  ((11, 5), 380153816), ((11, 4), -1389071712), ((11, 3), 1063323520), ((11, 2), -1464813056), ((10,
  6), -49306548160), ((10, 5), -171774439360), ((10, 4), 571138794240), ((10, 3), -1263628896768),
  ((10, 2), 1716707514368), ((9, 6), 15287240327680), ((9, 5), 42365352110848), ((9, 4),
  -114685204085760), ((9, 3), 664005428875264), ((9, 2), -913328424042496), ((9, 1), 15742117085184),
  ((8, 6), -3097619776821248), ((8, 5), -5791976378521088), ((8, 4), 6522661248079872), ((8, 3),
  -204116947387351040), ((8, 2), 287180936245346304), ((8, 1), -10829639995883520), ((7, 6),
  428625075004346368), ((7, 5), 301558114014558208), ((7, 4), 2261424117305450496), ((7, 3),
  40856070528209879040), ((7, 2), -58366519678543462400), ((7, 1), 2365346064384393216), ((7, 0),
  338640298856939520), ((6, 6), -41013518213930926080), ((6, 5), 35631131346886262784), ((6, 4),
  -644783769374946754560), ((6, 3), -5604926510999423025152), ((6, 2), 7881357673213879386112), ((6,
  1), 82676269320115322880), ((6, 0), -264139433108412825600), ((5, 6), 2678532010301521133568), ((5,
  5), -8399473018051565715456), ((5, 4), 83367961580082727747584), ((5, 3), 540152518149315927998464),
  ((5, 2), -695463591203087042215936), ((5, 1), -138607699676064387170304), ((5, 0),
  87791820198063856680960), ((4, 6), -114115000911438928674816), ((4, 5), 774036473886725256511488),
  ((4, 4), -6299339231044893105192960), ((4, 3), -36870618492684488222441472), ((4, 2),
  36712813460446661729845248), ((4, 1), 30083734612280033358643200), ((4, 0),
  -16122637537354981992038400), ((3, 6), 2851203289211806911823872), ((3, 5),
  -39666002175290874953465856), ((3, 4), 274886746843769138401247232), ((3, 3),
  1772687338429692480294223872), ((3, 2), -768390741492207851289968640), ((3, 1),
  -3362706306566223206302089216), ((3, 0), 1767431101026472713277931520), ((2, 6),
  -30981515169993176855347200), ((2, 5), 1105170567420732303275458560), ((2, 4),
  -5527401918402531464891596800), ((2, 3), -58494822291193732860670377984), ((2, 2),
  -27720608441783970974624907264), ((2, 1), 215686038146711779843988520960), ((2, 0),
  -115694593144619522070675456000), ((1, 6), -30461393544243314688000000), ((1, 5),
  -12752224990406152757968896000), ((1, 4), -18511195230532123918073856000), ((1, 3),
  1226982253031702429029525094400), ((1, 2), 2059591432134373340934360268800), ((1, 1),
  -7558184194301015513955827712000), ((1, 0), 4188509543023915539470745600000), ((0, 5),
  -15929506011904884080640000000), ((0, 4), 1969878112334406642932121600000), ((0, 3),
  -12690651392154331178965401600000), ((0, 2), -37217015964485709994383114240000), ((0, 1),
  112711287176944050616506777600000), ((0, 0), -64715168905090540524011520000000)]

/-- 14 B -/
def lB : List ((ℕ × ℕ) × ℤ) :=
  [((11, 8), 20020), ((11, 6), 30030), ((11, 5), -1401568), ((11, 4), 672), ((10, 8), -22155945),
  ((10, 7), 2030), ((10, 6), -75075224), ((10, 5), 1550995936), ((10, 4), -63394688), ((10, 3),
  2929626112), ((9, 8), 10922333408), ((9, 7), -217457408), ((9, 6), 61322760128), ((9, 5),
  -764866610816), ((9, 4), 82688951296), ((9, 3), -3146346993664), ((8, 8), -3154372514272), ((8, 7),
  135073237824), ((8, 6), -26091605207808), ((8, 5), 221432267449344), ((8, 4), -41437374476288), ((8,
  3), 1496065716289536), ((8, 2), -31484234170368), ((7, 8), 590212637782272), ((7, 7),
  -27713900993024), ((7, 6), 6775753341490688), ((7, 5), -41612738352640000), ((7, 4),
  10745529122693120), ((7, 3), -412752569123012608), ((7, 2), 18572279936974848), ((6, 8),
  -74631268046393600), ((6, 7), 32904642113024), ((6, 6), -1149656447785957376), ((6, 5),
  5271096474272620544), ((6, 4), -1541996853762555904), ((6, 3), 72711890693659033600), ((6, 2),
  -3388437120744947712), ((6, 1), -677280597713879040), ((5, 8), 6442511914112643072), ((5, 7),
  963542587587354624), ((5, 6), 130649229001597648896), ((5, 5), -447679274809536315392), ((5, 4),
  106390992692326694912), ((5, 3), -8465861391835807088640), ((5, 2), -124212104137726230528), ((5,
  1), 461905367640865505280), ((4, 8), -373447772788250050560), ((4, 7), -188566335509274427392), ((4,
  6), -9878721719945746710528), ((4, 5), 23866615018636674859008), ((4, 4), 1180826920935625850880),
  ((4, 3), 649238985783795832061952), ((4, 2), 140954136017808283140096), ((4, 1),
  -130319623489713749360640), ((3, 8), 13820101440162537406464), ((3, 7), 18014102201638368313344),
  ((3, 6), 476091757993108715864064), ((3, 5), -608717237509452069863424), ((3, 4),
  -862079266738651011219456), ((3, 3), -31371985147714198189375488), ((3, 2),
  -23562837665387701264711680), ((3, 1), 19475534100194276168171520), ((2, 8),
  -290929088177846888693760), ((2, 7), -955232875008054339305472), ((2, 6),
  -13084856033846171749318656), ((2, 5), -8004267019689724326445056), ((2, 4),
  71355514461157432309579776), ((2, 3), 844752815352062441403973632), ((2, 2),
  1917757272881500085230239744), ((2, 1), -1626626090235191774171627520), ((1, 8),
  2530983027188409827328000), ((1, 7), 26632859678091456911769600), ((1, 6),
  145559273684142750412308480), ((1, 5), 982874292697542616726634496), ((1, 4),
  -2685319809091559142130188288), ((1, 3), -8239315007492487737574948864), ((1, 2),
  -79889166870694017129995304960), ((1, 1), 72021841042465056991739904000), ((0, 8),
  2539780933020549120000000), ((0, 7), -298844257362828381388800000), ((0, 6),
  462384899172187389296640000), ((0, 5), -19758891719346876535799808000), ((0, 4),
  40524967711517357279438438400), ((0, 3), -60802723683221556145265049600), ((0, 2),
  1366940531989679028679213056000), ((0, 1), -1321268031812265202365235200000)]

/-- 56 Enum/12 -/
def lE : List ((ℕ × ℕ) × ℤ) :=
  [((22, 11), 20020), ((22, 10), -120120), ((22, 9), 10003), ((22, 8), -100016), ((22, 7), 2802576),
  ((21, 11), -45619385), ((21, 10), 276333498), ((21, 9), -21491344), ((21, 8), 135006816), ((21, 7),
  -6202947072), ((20, 11), 49215655188), ((20, 10), -301602595176), ((20, 9), 24249614992), ((20, 8),
  -37445926016), ((20, 7), 6480211263232), ((20, 6), -60252143616), ((19, 11), -33418802272128), ((19,
  10), 207527060047488), ((19, 9), -18285929752320), ((19, 8), -54222366744576), ((19, 7),
  -4243102116900864), ((19, 6), 104191994167296), ((18, 11), 16016065605380352), ((18, 10),
  -100895133058355712), ((18, 9), 9828967031041536), ((18, 8), 67571577176408064), ((18, 7),
  1950128756496506880), ((18, 6), -81768253435674624), ((18, 5), -972057319833600), ((17, 11),
  -5757765914316393984), ((17, 10), 36815634482504616960), ((17, 9), -3838251243218952192), ((17, 8),
  -40681199606435069952), ((17, 7), -667692750572336971776), ((17, 6), 37978898286092746752), ((17,
  5), 1956984044138790912), ((16, 11), 1610802341861491759104), ((16, 10), -10453121142787991580672),
  ((16, 9), 1084797039692670640128), ((16, 8), 16447418285427916603392), ((16, 7),
  176417980780460572016640), ((16, 6), -11271488740585176563712), ((16, 5), -1798374534398179540992),
  ((16, 4), 13930123570081431552), ((15, 11), -359037610082346813603840), ((15, 10),
  2362756286927611792490496), ((15, 9), -212587798993551881797632), ((15, 8),
  -4925799485824007407140864), ((15, 7), -36776228899885428391280640), ((15, 6),
  2062512427408884278231040), ((15, 5), 1003526532373256400273408), ((15, 4),
  -18628501352441777750016), ((14, 11), 64742112141891965272522752), ((14, 10),
  -431337624372689820933292032), ((14, 9), 23760266851925071413313536), ((14, 8),
  1144447369589406015849234432), ((14, 7), 6135384601214513423714353152), ((14, 6),
  -152328496187530413097353216), ((14, 5), -380797678926632178702876672), ((14, 4),
  10898952590559353109479424), ((14, 3), 149803631724746621583360), ((13, 11),
  -9535267108701081491636027392), ((13, 10), 64138560079036947485841555456), ((13, 9),
  732389098405487290757414912), ((13, 8), -211632021972819229433776832512), ((13, 7),
  -827153301640678136779326357504), ((13, 6), -33301771580258529774560870400), ((13, 5),
  104084307555286506037183512576), ((13, 4), -3538636604853144817156227072), ((13, 3),
  -214119324278571171116482560), ((12, 11), 1152945000462735624099111108608), ((12, 10),
  -7796917566303217482802018123776), ((12, 9), -971512793452461665591669817344), ((12, 8),
  31608300405276185120114013634560), ((12, 7), 90873589390671586638528371490816), ((12, 6),
  13588456997229108303826299912192), ((12, 5), -21140061432096191136816710025216), ((12, 4),
  627824454503986069579380031488), ((12, 3), 140196225476799538252480512000), ((11, 11),
  -114604316172100816468910083670016), ((11, 10), 774306583705821261381760991625216), ((11, 9),
  237983294785605825517410672705536), ((11, 8), -3841283261121549704382535658635264), ((11, 7),
  -8232394071857877573187685532565504), ((11, 6), -2515527481338800736244668794142720), ((11, 5),
  3238216707500563228544775443447808), ((11, 4), -26337190563402413989652015874048), ((11, 3),
  -55596191206498548929944218501120), ((10, 11), 9343829260862857875306259370999808), ((10, 10),
  -62477622923933677833249443152920576), ((10, 9), -37294201314814813557237147437629440), ((10, 8),
  380443154244135081512964601638027264), ((10, 7), 629402313116859481347090928839426048), ((10, 6),
  302859005120396367449985277979787264), ((10, 5), -374971187022864668766027697222582272), ((10, 4),
  -16464143520728470965012291511123968), ((10, 3), 14865266135630607517623054803927040), ((9, 11),
  -621030698302502313772524950840672256), ((9, 10), 4049606162957366860993242403933519872), ((9, 9),
  4289951597394692305637869422536294400), ((9, 8), -30578768582146759487740748114392252416), ((9, 7),
  -42418338859638220894572951042086928384), ((9, 6), -24780842352092938236196694712932892672), ((9,
  5), 32515831490962960175272447019487068160), ((9, 4), 4943294356270864800809322298208157696), ((9,
  3), -2820067430243209443607966426154926080), ((8, 11), 33288185535264526098839428540435267584), ((8,
  10), -206621067973523674487026614443396038656), ((8, 9), -377203639650174290866811347983881207808),
  ((8, 8), 1972483065123587313983739186270607245312), ((8, 7),
  2668571989750478037954289166882936193024), ((8, 6), 1273822576223483556182740826086805864448), ((8,
  5), -2068813102936970936077901491872360038400), ((8, 4), -764442545901650437318556016035688873984),
  ((8, 3), 388205335849197667540825158023884308480), ((7, 11),
  -1414877216201477333414100139625957818368), ((7, 10), 8001821051446403881315411244838731907072),
  ((7, 9), 25613691325856185438536589765651659227136), ((7, 8),
  -99928763807948666179559365634745327157248), ((7, 7), -161114787965414508812077383847122479087616),
  ((7, 6), -23455548908795778352500756035775341002752), ((7, 5),
  94997693393345230812587243203036320890880), ((7, 4), 75586231326715190709492078187147029381120),
  ((7, 3), -38835567576704442609817907885185947402240), ((6, 11),
  46467012873354217137693419126845429776384), ((6, 10), -218288494451951819640829293581801084682240),
  ((6, 9), -1334755791847624142342882900369513348333568), ((6, 8),
  3815525937368379162470778149241717786673152), ((6, 7), 8954932990530689355511389161288134186500096),
  ((6, 6), -2017443565974917899988743789307258613006336), ((6, 5),
  -3485978631538287521577967286758072865783808), ((6, 4),
  -4773235215448258745189234858925574179520512), ((6, 3),
  2759842588228769240211158487028208888709120), ((5, 11),
  -1131993058727363696811328176839397847597056), ((5, 10),
  3371791764558146432627087241383717684379648), ((5, 9),
  52249931180851470898684170926976506114605056), ((5, 8),
  -100185946464355323231638700802582764834521088), ((5, 7),
  -421217747884043398617265656121011515902918656), ((5, 6),
  189807018300031171280720895311039860152729600), ((5, 5),
  169204810933272278632359709725875821803995136), ((5, 4),
  156054324714063463255319312923456549756600320), ((5, 3),
  -129848097707432956832490400770513382146048000), ((4, 11),
  19084284400613062616154688189595727943434240), ((4, 10),
  7518728242079741914614778526654521550045184), ((4, 9),
  -1472710838829520467083750076038738258524372992), ((4, 8),
  1306858348274818896748837882634114355261603840), ((4, 7),
  15433900811918173316149930524782758941973020672), ((4, 6),
  -6946980538630523417917200793532989035484545024), ((4, 5),
  -12323825680736623386151361368127766441932881920), ((4, 4),
  1919570804265335424954726395555738365722624000), ((4, 3),
  3137215511514882053789655812831818285056000000), ((3, 11),
  -193787151593608847407976910733632922976256000), ((3, 10),
  -1639133864591938476144758486903109441709670400), ((3, 9),
  27475505958004622632123112019578736606393139200), ((3, 8),
  16860902685976044580991911805716904518719897600), ((3, 7),
  -407889839253470215443704749506181047452172288000), ((3, 6),
  66906130473099733009267644533357422703542272000), ((3, 5),
  734843477502567742789707400052896590572027904000), ((3, 4),
  -475858997399826927425114099063730598418841600000), ((3, 3),
  34114098054881530833337968867347005440000000000), ((2, 11),
  778060654423659175849549308731786998579200000), ((2, 10),
  33141044888217242615765455166528139401625600000), ((2, 9),
  -274469751469459469914779590683720410149683200000), ((2, 8),
  -1152416794542468278254349657135962568030945280000), ((2, 7),
  7063224422842889937921367164206376876465192960000), ((2, 6),
  4035445499698286321237456215967544554595287040000), ((2, 5),
  -27752675123593122081011405736661197904674816000000), ((2, 4),
  23299698606419768368062938706240845213859840000000), ((2, 3),
  -5280919543125993904922483494838505308160000000000), ((1, 11),
  1945402173585917736748733024893403136000000000), ((1, 10),
  -230524452148884106337021694680510591139840000000), ((1, 9),
  231760622942180606129487558638689478246400000000), ((1, 8),
  22022692736777108040088973768678856732966912000000), ((1, 7),
  -67514289701573589019764401649427137460961280000000), ((1, 6),
  -156418504708096002828660261124292805207785472000000), ((1, 5),
  593366502789975499436611054754438760376565760000000), ((1, 4),
  -553031327948722934777689467832847780806656000000000), ((1, 3),
  161593605204526815891632828283307740364800000000000), ((0, 11),
  966184188389399889958027363614720000000000000), ((0, 10),
  -237028599247635978337347530741356953600000000000), ((0, 9),
  15872950719419884645997423952466953633792000000000), ((0, 8),
  -161950059341386950553707739900459761008640000000000), ((0, 7),
  225717527938197055674804739014633287004979200000000), ((0, 6),
  1802645840296399325480221868397055093977907200000000), ((0, 5),
  -5537856134476737817971767520589860713791488000000000), ((0, 4),
  5479428863752360823866537918946675471155200000000000), ((0, 3),
  -1823626892590271276519994300375886725120000000000000)]

set_option maxHeartbeats 4000000 in
/-- h = x^12 w^5 (1 + r): the list of r. -/
def lr : List (V × ℤ) :=
  [((-24, -10), 1), ((-24, -9), 4), ((-24, -8), 3), ((-24, -7), -8), ((-24, -6), -14), ((-24, -4),
  14), ((-24, -3), 8), ((-24, -2), -3), ((-24, -1), -4), ((-24, 0), -1), ((-23, -10), -94), ((-23,
  -9), -376), ((-23, -8), -282), ((-23, -7), 752), ((-23, -6), 1316), ((-23, -4), -1316), ((-23, -3),
  -752), ((-23, -2), 282), ((-23, -1), 376), ((-23, 0), 94), ((-22, -10), -4618), ((-22, -9), -29224),
  ((-22, -8), -35358), ((-22, -7), 58448), ((-22, -6), 129164), ((-22, -4), -129164), ((-22, -3),
  -58448), ((-22, -2), 35358), ((-22, -1), 29224), ((-22, 0), 4618), ((-21, -10), 941066), ((-21, -9),
  1678376), ((-21, -8), -1348578), ((-21, -7), -3356752), ((-21, -6), -659596), ((-21, -4), 659596),
  ((-21, -3), 3356752), ((-21, -2), 1348578), ((-21, -1), -1678376), ((-21, 0), -941066), ((-20, -10),
  -35168212), ((-20, -9), 156684464), ((-20, -8), 257998980), ((-20, -7), -313368928), ((-20, -6),
  -598155880), ((-20, -4), 598155880), ((-20, -3), 313368928), ((-20, -2), -257998980), ((-20, -1),
  -156684464), ((-20, 0), 35168212), ((-19, -10), 1209299918), ((-19, -9), -5053070536), ((-19, -8),
  5581194090), ((-19, -7), 10106141072), ((-19, -6), -22790081860), ((-19, -4), 22790081860), ((-19,
  -3), -10106141072), ((-19, -2), -5581194090), ((-19, -1), 5053070536), ((-19, 0), -1209299918),
  ((-18, -10), -8197424750), ((-18, -9), 118422009928), ((-18, -8), -253491752778), ((-18, -7),
  -236844019856), ((-18, -6), 801462382084), ((-18, -4), -801462382084), ((-18, -3), 236844019856),
  ((-18, -2), 253491752778), ((-18, -1), -118422009928), ((-18, 0), 8197424750), ((-17, -10),
  100735466646), ((-17, -9), -287198993832), ((-17, -8), -164791839294), ((-17, -7), 574397987664),
  ((-17, -6), -9301815348), ((-17, -4), 9301815348), ((-17, -3), -574397987664), ((-17, -2),
  164791839294), ((-17, -1), 287198993832), ((-17, 0), -100735466646), ((-16, -10), -59267432283),
  ((-16, -9), 68327498388), ((-16, -8), 2560595853807), ((-16, -7), -136654996776), ((-16, -6),
  -7385450400006), ((-16, -4), 7385450400006), ((-16, -3), 136654996776), ((-16, -2), -2560595853807),
  ((-16, -1), -68327498388), ((-16, 0), 59267432283), ((-15, -10), 207763850964), ((-15, -9),
  2593851222864), ((-15, -8), -721807903620), ((-15, -7), -5187702445728), ((-15, -6), 1126604456040),
  ((-15, -4), -1126604456040), ((-15, -3), 5187702445728), ((-15, -2), 721807903620), ((-15, -1),
  -2593851222864), ((-15, 0), -207763850964), ((-14, -10), 143267834748), ((-14, -9), -492547618320),
  ((-14, -8), -4361748268428), ((-14, -7), 985095236640), ((-14, -6), 12368905631544), ((-14, -4),
  -12368905631544), ((-14, -3), -985095236640), ((-14, -2), 4361748268428), ((-14, -1), 492547618320),
  ((-14, 0), -143267834748), ((-13, -10), -1135442454108), ((-13, -9), -6310202306928), ((-13, -8),
  2950326689004), ((-13, -7), 12620404613856), ((-13, -6), -3173767796472), ((-13, -4),
  3173767796472), ((-13, -3), -12620404613856), ((-13, -2), -2950326689004), ((-13, -1),
  6310202306928), ((-13, 0), 1135442454108), ((-11, -10), 1135442454108), ((-11, -9), 6310202306928),
  ((-11, -8), -2950326689004), ((-11, -7), -12620404613856), ((-11, -6), 3173767796472), ((-11, -4),
  -3173767796472), ((-11, -3), 12620404613856), ((-11, -2), 2950326689004), ((-11, -1),
  -6310202306928), ((-11, 0), -1135442454108), ((-10, -10), -143267834748), ((-10, -9), 492547618320),
  ((-10, -8), 4361748268428), ((-10, -7), -985095236640), ((-10, -6), -12368905631544), ((-10, -4),
  12368905631544), ((-10, -3), 985095236640), ((-10, -2), -4361748268428), ((-10, -1), -492547618320),
  ((-10, 0), 143267834748), ((-9, -10), -207763850964), ((-9, -9), -2593851222864), ((-9, -8),
  721807903620), ((-9, -7), 5187702445728), ((-9, -6), -1126604456040), ((-9, -4), 1126604456040),
  ((-9, -3), -5187702445728), ((-9, -2), -721807903620), ((-9, -1), 2593851222864), ((-9, 0),
  207763850964), ((-8, -10), 59267432283), ((-8, -9), -68327498388), ((-8, -8), -2560595853807), ((-8,
  -7), 136654996776), ((-8, -6), 7385450400006), ((-8, -4), -7385450400006), ((-8, -3),
  -136654996776), ((-8, -2), 2560595853807), ((-8, -1), 68327498388), ((-8, 0), -59267432283), ((-7,
  -10), -100735466646), ((-7, -9), 287198993832), ((-7, -8), 164791839294), ((-7, -7), -574397987664),
  ((-7, -6), 9301815348), ((-7, -4), -9301815348), ((-7, -3), 574397987664), ((-7, -2),
  -164791839294), ((-7, -1), -287198993832), ((-7, 0), 100735466646), ((-6, -10), 8197424750), ((-6,
  -9), -118422009928), ((-6, -8), 253491752778), ((-6, -7), 236844019856), ((-6, -6), -801462382084),
  ((-6, -4), 801462382084), ((-6, -3), -236844019856), ((-6, -2), -253491752778), ((-6, -1),
  118422009928), ((-6, 0), -8197424750), ((-5, -10), -1209299918), ((-5, -9), 5053070536), ((-5, -8),
  -5581194090), ((-5, -7), -10106141072), ((-5, -6), 22790081860), ((-5, -4), -22790081860), ((-5,
  -3), 10106141072), ((-5, -2), 5581194090), ((-5, -1), -5053070536), ((-5, 0), 1209299918), ((-4,
  -10), 35168212), ((-4, -9), -156684464), ((-4, -8), -257998980), ((-4, -7), 313368928), ((-4, -6),
  598155880), ((-4, -4), -598155880), ((-4, -3), -313368928), ((-4, -2), 257998980), ((-4, -1),
  156684464), ((-4, 0), -35168212), ((-3, -10), -941066), ((-3, -9), -1678376), ((-3, -8), 1348578),
  ((-3, -7), 3356752), ((-3, -6), 659596), ((-3, -4), -659596), ((-3, -3), -3356752), ((-3, -2),
  -1348578), ((-3, -1), 1678376), ((-3, 0), 941066), ((-2, -10), 4618), ((-2, -9), 29224), ((-2, -8),
  35358), ((-2, -7), -58448), ((-2, -6), -129164), ((-2, -4), 129164), ((-2, -3), 58448), ((-2, -2),
  -35358), ((-2, -1), -29224), ((-2, 0), -4618), ((-1, -10), 94), ((-1, -9), 376), ((-1, -8), 282),
  ((-1, -7), -752), ((-1, -6), -1316), ((-1, -4), 1316), ((-1, -3), 752), ((-1, -2), -282), ((-1, -1),
  -376), ((-1, 0), -94), ((0, -10), -1), ((0, -9), -4), ((0, -8), -3), ((0, -7), 8), ((0, -6), 14),
  ((0, -4), -14), ((0, -3), -8), ((0, -2), 3), ((0, -1), 4)]

def eax : Ex := .leaf lax
def ebw : Ex := .leaf lbw
def eu1 : Ex := .leaf [((1, 0), 1), ((-1, 0), -1)]
def eu2 : Ex := .leaf [((0, 1), 1), ((0, -1), -1)]

/-- A polynomial in `a`, `b` as an expression. -/
def polyE (l : List ((ℕ × ℕ) × ℤ)) : Ex :=
  l.foldr (fun t acc => .add (.mul (.c t.2) (.mul (.pw eax t.1.1) (.pw ebw t.1.2))) acc) (.c 0)

/-- `N = a b²`. -/
def eN : Ex := .mul eax (.pw ebw 2)
/-- `56 F = 28 (4 - b)`. -/
def eF : Ex := .mul (.c 28) (.sub (.c 4) ebw)
/-- `h = Δ (x - 1/x) (w - 1/w)`. -/
def eh : Ex := .mul (.mul (.mul (polyE lDa) (polyE lDb)) (.mul (polyE lFP) (polyE lFR))) (.mul eu1 eu2)
/-- `56 R h = 4 (14 A) (w - 1/w)`. -/
def er1 : Ex := .mul (.c 4) (.mul (polyE lA) eu2)
/-- `56 S h = 4 (14 B) (x - 1/x)`. -/
def er2 : Ex := .mul (.c 4) (.mul (polyE lB) eu1)
/-- `56 E Δ² (x - 1/x)² (w - 1/w)²`. -/
def eE : Ex := .mul (polyE lE) (.mul (.pw eu1 2) (.pw eu2 2))

/-- (K1) minus its right side. -/
def eK1 : Ex := .sub (.add (.sub (.mul eh (Ex.thE px er1)) (.mul er1 (Ex.thE px eh)))
    (.sub (.mul eh (Ex.thE py er2)) (.mul er2 (Ex.thE py eh))))
  (.sub (.mul (.c 12) eE) (.mul (.mul (.c 3) eF) (.pw eh 2)))

/-- (K2) minus its right side. -/
def eK2 : Ex := .sub (.mul eh (.add (.mul er1 (Ex.thE px eN)) (.mul er2 (Ex.thE py eN))))
  (.sub (.mul (.sub (.mul (.c 8) eN) (.mul (.c 2) (.c 12544))) eE)
    (.mul (.mul (.mul (.c 40) eF) eN) (.pw eh 2)))

/-- `h - x^12 w^5 (1 + r)`. -/
def eH : Ex := .sub eh (.mul (.leaf [((12, 5), 1)]) (.add (.c 1) (.leaf lr)))

theorem K1Z : Ex.den ℤ eK1 = 0 :=
  Ex.eq_zero eK1 (2 ^ 240) 64 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem K2Z : Ex.den ℤ eK2 = 0 :=
  Ex.eq_zero eK2 (2 ^ 240) 64 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem HZ : Ex.den ℤ eH = 0 :=
  Ex.eq_zero eH (2 ^ 240) 64 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wN : Ex.wb eN = 3 := by decide +kernel
theorem wF : Ex.wb eF = 1 := by decide +kernel
theorem wr1 : Ex.wb er1 ≤ 20 := by decide +kernel
theorem wr2 : Ex.wb er2 ≤ 20 := by decide +kernel
theorem wlr : lr.all (fun t => decide (t.1.1 + t.1.2 ≤ -1)) = true := by decide +kernel

end A181553H3

/-! Assembly: `2n(2n+1)C(2n,n) ∣ 56 S(n)` for `n ≥ 1`, hence the primes other than 2 and 7. -/

namespace A181553H3
open AddMonoidAlgebra Finset OMA.S_oeis_a181553

/-- S(n) as in the statement. -/
def Sx (n : ℕ) : ℕ := ∑ j ∈ range n, (40 * j + 3) * a j * c j * 112 ^ (2 * (n - 1 - j))

lemma Sx_succ (m : ℕ) : Sx (m + 1) = 112 ^ 2 * Sx m + (40 * m + 3) * a m * c m := by
  unfold Sx
  rw [sum_range_succ, mul_sum]
  have : ∑ j ∈ range m, (40 * j + 3) * a j * c j * 112 ^ (2 * (m + 1 - 1 - j))
      = ∑ j ∈ range m, 112 ^ 2 * ((40 * j + 3) * a j * c j * 112 ^ (2 * (m - 1 - j))) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have : 2 * (m + 1 - 1 - j) = 2 * (m - 1 - j) + 2 := by omega
    rw [this, pow_add]; ring
  rw [this]
  have h0 : 2 * (m + 1 - 1 - m) = 0 := by omega
  rw [h0]; simp

/-- d(n+1) = 4 (2n+1)(2n+3) C(2n,n). -/
lemma d_succ (m : ℕ) :
    2 * (m + 1) * (2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1)
      = 4 * ((2 * m + 1) * (2 * m + 3)) * (2 * m).choose m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have e : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [e]
  calc 2 * (m + 1) * (2 * m + 2 + 1) * (2 * m + 2).choose (m + 1)
      = 2 * (2 * m + 3) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) := by rw [e]; ring
    _ = 2 * (2 * m + 3) * (2 * (2 * m + 1) * (2 * m).choose m) := by
        rw [show m + 1 = Nat.succ m from rfl] at h ⊢; rw [h]
    _ = _ := by ring

/-- `(2n+1) (4 C(4n,2n) - C(4n+2,2n+1)) = 2 C(4n,2n)`. -/
lemma binom_rel (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℤ) * (4 * ((4 * n).choose (2 * n) : ℤ) - ((4 * n + 2).choose (2 * n + 1) : ℤ)) =
      2 * ((4 * n).choose (2 * n) : ℤ) := by
  have h := Nat.succ_mul_centralBinom_succ (2 * n)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (2 * n).succ = 4 * n + 2 by omega, show 2 * (2 * n) = 4 * n by ring] at h
  have h' : ((2 * n + 1 : ℕ) : ℤ) * ((4 * n + 2).choose (2 * n + 1) : ℤ) =
      2 * (4 * n + 1) * ((4 * n).choose (2 * n) : ℤ) := by exact_mod_cast h
  push_cast at h' ⊢
  linear_combination -h'

lemma s0 (z : ℤ) : (single (0 : V) ((z : ℤ) : ℤ) : L ℤ) = (z : L ℤ) := (intCast_def z).symm

lemma wtb_of_all (l : List (V × ℤ)) (A : ℤ) (h : l.all (fun t => decide (t.1.1 + t.1.2 ≤ A)) = true) :
    WtB w11 A (toL l : L ℤ) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    exact (WtB.single t.1 _ h.1).add (ih h.2)

theorem caretZ (M : ℕ) : Caret (Ex.den ℤ eN) (Ex.den ℤ eF) (Ex.den ℤ eE) (Ex.den ℤ eh) (toL lr)
    (Ex.den ℤ er1) (Ex.den ℤ er2) (single (-((12, 5) : V)) 1 * ∑ k ∈ range M, (-(toL lr : L ℤ)) ^ k)
    (12, 5) 12544 20 M where
  K1 := by
    have h := K1Z
    simp only [eK1, Ex.den, Ex.den_thE, s0] at h
    push_cast at h
    linear_combination h
  K2 := by
    have h := K2Z
    simp only [eK2, Ex.den, Ex.den_thE, s0] at h
    rw [show (single (0 : V) (12544 : ℤ) : L ℤ) = ((12544 : ℤ) : L ℤ) from (intCast_def _).symm]
    push_cast at h ⊢
    linear_combination h
  hh := by
    have h := HZ
    simp only [eH, Ex.den, s0, toL_cons, toL_nil, add_zero] at h
    push_cast at h
    linear_combination h
  hg := rfl
  hv := by simp [w11]
  hr := wtb_of_all lr (-1) wlr
  hN := by have := Ex.wtb_den (R := ℤ) eN; rwa [wN] at this
  hF := by have := Ex.wtb_den (R := ℤ) eF; rwa [wF] at this
  hR1 := (Ex.wtb_den (R := ℤ) er1).mono wr1
  hR2 := (Ex.wtb_den (R := ℤ) er2).mono wr2
  hKR := by norm_num

/-- `CT[56 F N^n] = 28 a(n) (4 C(4n,2n) - C(4n+2,2n+1))`. -/
lemma ctF (n : ℕ) : ct (Ex.den ℤ eF * Ex.den ℤ eN ^ n) =
    28 * ((a n : ℤ) * (4 * ((4 * n).choose (2 * n) : ℤ) - ((4 * n + 2).choose (2 * n + 1) : ℤ))) := by
  rw [← ct_F2N n]
  simp only [eF, eN, eax, ebw, Ex.den, Int.cast_id]
  rw [mul_assoc, ct_single0_mul]

/-- The main divisibility, for `n ≥ 1`. -/
theorem dvd56 (n : ℕ) (hn : 1 ≤ n) : 2 * n * (2 * n + 1) * (2 * n).choose n ∣ 56 * Sx n := by
  set M := 3 * n + 30 with hM
  have C := caretZ M
  set g : L ℤ := single (-((12, 5) : V)) 1 * ∑ k ∈ range M, (-(toL lr : L ℤ)) ^ k with hg
  set Q : ℕ → ℤ := fun m => ct (Ex.den ℤ eE * g ^ 2 * Ex.den ℤ eN ^ m) with hQ
  have base : 12 * Q 0 = 3 * ct (Ex.den ℤ eF) := by
    have := C.zero (by push_cast; omega)
    simpa [hQ] using this
  have hF0 : ct (Ex.den ℤ eF) = 56 := by
    have := ctF 0
    simp only [pow_zero, mul_one] at this
    rw [this]
    simp [OMA.S_oeis_a181553.a]
  have hQ0 : Q 0 = 14 := by omega
  have key : ∀ m, m + 1 ≤ n →
      ((2 * (m + 1) * (2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1) : ℕ) : ℤ) * Q m =
        56 * (Sx (m + 1) : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hQ0]
      simp [Sx, OMA.S_oeis_a181553.a, OMA.S_oeis_a181553.c]
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hrec := C.succ m (by push_cast; omega)
      have hZ := ctF (m + 1)
      have hb := binom_rel (m + 1)
      have hd := d_succ (m + 1)
      have hS := Sx_succ (m + 1)
      simp only [hQ] at ih' ⊢
      rw [hd, hS]
      rw [hZ] at hrec
      push_cast at hrec ih' hb ⊢
      -- d(m+2) Q(m+1) = (2m+3) C(2m+2,m+1) (8m+20) Q(m+1)/... via the recursion
      have hc : (c (m + 1) : ℤ) = ((4 * (m + 1)).choose (2 * (m + 1)) : ℤ) * ((2 * (m + 1)).choose (m + 1) : ℤ) := by
        simp [OMA.S_oeis_a181553.c]
      rw [hc]
      linear_combination ((2 * ((m : ℤ) + 1) + 1) * ((2 * (m + 1)).choose (m + 1) : ℤ)) * hrec +
        12544 * ih' + (40 * ((m : ℤ) + 1) + 3) * ((2 * (m + 1)).choose (m + 1) : ℤ) * 28 * (a (m + 1) : ℤ) * hb
  have := key (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at this
  have h2 : ((2 * n * (2 * n + 1) * (2 * n).choose n : ℕ) : ℤ) ∣ ((56 * Sx n : ℕ) : ℤ) := by
    push_cast
    rw [← this]
    push_cast
    exact Dvd.intro _ rfl
  exact Int.natCast_dvd_natCast.mp h2

end A181553H3

theorem OMA.solution : OMA.R_oeis_a181553_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a181553_R1_H2_R1.H3
  intro p n k hp hp2 hp7 hn hk
  have h56 := (hk.trans (A181553H3.dvd56 n (by omega)))
  have hcop : Nat.Coprime (p ^ k) 56 := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have : p ∣ 2 ^ 3 * 7 := by norm_num; exact hd
    rcases (Nat.Prime.dvd_mul hp).mp this with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
  exact hcop.dvd_of_dvd_mul_left h56
