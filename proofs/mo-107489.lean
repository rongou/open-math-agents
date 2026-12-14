import OMAStatements.S_mo_107489

/-
Crux. For every algebraically closed field K, natural numbers e and d, homogeneous
ideal J in Q = K[X₀,X₁,X₂], and nonzero homogeneous g in Q of degree d, suppose
dim_K(Qₙ/Jₙ) = e for every sufficiently large natural number n.
There exist homogeneous linear forms z,x,y in Q and a natural number k such that
X_i^k belongs to J+(z) for every i in Fin 3. In Q/(g), the image of x is a
nonzerodivisor, and for every v in Q/(g), if x divides y*v then x divides v,
where x and y denote their images. There exist families l,r indexed by Fin e,
all homogeneous linear forms. For every i, l_i is prime, its image in Q/(g)
is a nonzerodivisor, and l_i does not divide r_i. For distinct i,j, l_i does
not divide l_j. For each p that is either the product of all l_i or the product
replacing just l_i by r_i for some i, there is a natural number m such that
z^m*p lies in J.
-/


open MvPolynomial
open scoped BigOperators

namespace OMA
universe u

private abbrev principalQuotient {K : Type u} [Field K] {σ : Type*}
    (f : MvPolynomial σ K) := MvPolynomial σ K ⧸ Ideal.span {f}

private noncomputable abbrev quotientMap {K : Type u} [Field K] {σ : Type*}
    (f : MvPolynomial σ K) : MvPolynomial σ K →+* principalQuotient f :=
  Ideal.Quotient.mk (Ideal.span {f})

private def shiftDegree {K : Type u} [Field K] {σ : Type*}
    {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} (k : ℕ)
    (s : I →ₗ[MvPolynomial σ K] principalQuotient f) : Prop :=
  ∀ n (p : I), p.val.IsHomogeneous n →
    (n < k → s p = 0) ∧
      (k ≤ n → ∃ w : MvPolynomial σ K, w.IsHomogeneous (n - k) ∧ quotientMap f w = s p)

private theorem component_mul_add {K : Type u} [Field K] {σ : Type*}
    {a b : ℕ} {x y : MvPolynomial σ K} (hx : x.IsHomogeneous a) :
    homogeneousComponent (a + b) (x * y) = x * homogeneousComponent b y := by
  classical
  conv_lhs => arg 2; rhs; rw [← sum_homogeneousComponent y]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single b]
  · exact homogeneousComponent_of_mem
      (hx.mul (homogeneousComponent_isHomogeneous b y) :
        x * homogeneousComponent b y ∈ homogeneousSubmodule σ K (a + b)) |>.trans
          (if_pos rfl)
  · intro i _ hi
    rw [homogeneousComponent_of_mem
      (hx.mul (homogeneousComponent_isHomogeneous i y) :
        x * homogeneousComponent i y ∈ homogeneousSubmodule σ K (a + i)),
      if_neg (by omega)]
  · intro hb
    have hlt : y.totalDegree < b := by simpa [Finset.mem_range] using hb
    rw [homogeneousComponent_eq_zero b y hlt, mul_zero, map_zero]

private theorem component_mul_eq_zero {K : Type u} [Field K] {σ : Type*}
    {a n : ℕ} {x y : MvPolynomial σ K} (hx : x.IsHomogeneous a) (hn : n < a) :
    homogeneousComponent n (x * y) = 0 := by
  classical
  conv_lhs => arg 2; rhs; rw [← sum_homogeneousComponent y]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h : x * homogeneousComponent i y ∈ homogeneousSubmodule σ K (a + i) :=
    hx.mul (homogeneousComponent_isHomogeneous i y)
  rw [homogeneousComponent_of_mem h, if_neg (by omega)]

private theorem component_mul_quotient_zero {K : Type u} [Field K] {σ : Type*}
    {d : ℕ} {f w : MvPolynomial σ K} (hf : f.IsHomogeneous d)
    (hw : quotientMap f w = 0) (n : ℕ) :
    quotientMap f (homogeneousComponent n w) = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hw)
  by_cases hn : n < d
  · rw [component_mul_eq_zero hf hn, map_zero]
  · have hdn : d + (n - d) = n := by omega
    have hc := component_mul_add (b := n - d) (y := z) hf
    rw [hdn] at hc
    rw [hc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

private theorem quotient_cancel {K : Type u} [Field K] {σ : Type*}
    {f h : MvPolynomial σ K}
    (hreg : quotientMap f h ∈ nonZeroDivisors (principalQuotient f))
    {x y : principalQuotient f}
    (hxy : quotientMap f h * x = quotientMap f h * y) : x = y := by
  apply sub_eq_zero.mp
  exact (mem_nonZeroDivisors_iff_left.mp hreg) (x - y) (by rw [mul_sub, hxy, sub_self])

private theorem divide_homogeneous_value {K : Type u} [Field K] {σ : Type*}
    {f h w : MvPolynomial σ K} {d a n : ℕ}
    (hf : f.IsHomogeneous d) (hh : h.IsHomogeneous a) (hw : w.IsHomogeneous n)
    (hreg : quotientMap f h ∈ nonZeroDivisors (principalQuotient f))
    {x : principalQuotient f} (hx : quotientMap f w = quotientMap f h * x) :
    (n < a → x = 0) ∧ (a ≤ n → ∃ v : MvPolynomial σ K,
      v.IsHomogeneous (n - a) ∧ quotientMap f v = x) := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {f}) x
  have heq : quotientMap f (w - h * z) = 0 := by
    rw [map_sub, map_mul, hx, hz, sub_self]
  have hc := component_mul_quotient_zero hf heq n
  rw [map_sub, homogeneousComponent_of_mem (hw : w ∈ homogeneousSubmodule σ K n),
    if_pos rfl] at hc
  constructor
  · intro hn
    rw [component_mul_eq_zero hh hn, sub_zero] at hc
    apply quotient_cancel hreg
    rw [mul_zero, ← hx, hc]
  · intro hn
    have han : a + (n - a) = n := by omega
    have hc' := component_mul_add (b := n - a) (y := z) hh
    rw [han] at hc'
    rw [hc', map_sub, map_mul, sub_eq_zero] at hc
    exact ⟨_, homogeneousComponent_isHomogeneous _ _, quotient_cancel hreg (hc.symm.trans hx)⟩

private theorem divide_homogeneous_map {K : Type u} [Field K] {σ : Type*}
    {I : Ideal (MvPolynomial σ K)} {f h : MvPolynomial σ K} {d k : ℕ}
    (hf : f.IsHomogeneous d) (hh : h.IsHomogeneous 1)
    (hreg : quotientMap f h ∈ nonZeroDivisors (principalQuotient f))
    {s : I →ₗ[MvPolynomial σ K] principalQuotient f} (hs : shiftDegree k s)
    (hdiv : ∀ p, quotientMap f h ∣ s p) :
    ∃ t : I →ₗ[MvPolynomial σ K] principalQuotient f,
      shiftDegree (k+1) t ∧ ∀ p, s p = quotientMap f h * t p := by
  classical
  choose v hv using hdiv
  let t : I →ₗ[MvPolynomial σ K] principalQuotient f :=
    { toFun := v
      map_add' := fun p q => quotient_cancel hreg (by rw [← hv, mul_add, ← hv, ← hv, map_add])
      map_smul' := fun a p => quotient_cancel hreg (by
        change quotientMap f h * v (a • p) = quotientMap f h * (quotientMap f a * v p)
        rw [← hv, map_smul]
        change quotientMap f a * s p = _
        rw [hv p]
        ac_rfl) }
  have htv (p : I) : quotientMap f h * t p = s p := (hv p).symm
  refine ⟨t, ?_, hv⟩
  intro n p hp
  have hval (hn : k ≤ n) := (hs n p hp).2 hn
  constructor
  · intro hn
    by_cases hnk : n < k
    · apply quotient_cancel hreg
      rw [mul_zero]
      exact (hv p).symm.trans ((hs n p hp).1 hnk)
    · obtain ⟨w, hw, hwq⟩ := hval (by omega)
      exact (divide_homogeneous_value hf hh hw hreg (hwq.trans (htv p).symm)).1 (by omega)
  · intro hn
    obtain ⟨w, hw, hwq⟩ := hval (by omega)
    obtain ⟨v, hv, hvq⟩ :=
      (divide_homogeneous_value hf hh hw hreg (hwq.trans (htv p).symm)).2 (by omega)
    exact ⟨v, (show n - k - 1 = n - (k + 1) by omega) ▸ hv, hvq⟩

private theorem map_eq_of_homogeneous {K : Type u} [Field K] {σ : Type*}
    {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K}
    (hI : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I)
    {s t : I →ₗ[MvPolynomial σ K] principalQuotient f}
    (hst : ∀ n (p : I), p.val.IsHomogeneous n → s p = t p) : s = t := by
  classical
  ext p
  let v (i : ℕ) : I := ⟨homogeneousComponent i p.val, hI p.val p.property i⟩
  have hv : ∑ i ∈ Finset.range (p.val.totalDegree + 1), v i = p := by
    apply Subtype.ext
    change (I.subtype (∑ i ∈ Finset.range (p.val.totalDegree + 1), v i)) = p.val
    rw [map_sum]
    exact sum_homogeneousComponent p.val
  rw [← hv, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => hst i (v i) (homogeneousComponent_isHomogeneous i p.val))

private theorem positive_shift_eq_zero {K : Type u} [Field K] {σ : Type*}
    {I : Ideal (MvPolynomial σ K)} {f h : MvPolynomial σ K}
    (hI : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I)
    (advance : ∀ k > 0, ∀ s : I →ₗ[MvPolynomial σ K] principalQuotient f,
      shiftDegree k s → ∃ t : I →ₗ[MvPolynomial σ K] principalQuotient f,
        shiftDegree (k+1) t ∧ ∀ p, s p = quotientMap f h * t p)
    {k : ℕ} (hk : 0 < k) {s : I →ₗ[MvPolynomial σ K] principalQuotient f}
    (hs : shiftDegree k s) : s = 0 := by
  have hiter (j : ℕ) : ∃ t : I →ₗ[MvPolynomial σ K] principalQuotient f,
      shiftDegree (k+j) t ∧ ∀ p, s p = quotientMap f h ^ j * t p := by
    induction j with
    | zero => exact ⟨s, hs, by simp⟩
    | succ j ih =>
      obtain ⟨t, ht, hst⟩ := ih
      obtain ⟨v, hv, htv⟩ := advance (k+j) (by omega) t ht
      refine ⟨v, hv, fun p => ?_⟩
      rw [hst p, htv p, pow_succ, mul_assoc]
  apply map_eq_of_homogeneous hI
  intro n p hp
  obtain ⟨t, ht, hst⟩ := hiter (n+1)
  rw [hst p, (ht n p hp).1 (by omega), mul_zero, LinearMap.zero_apply]

private theorem prime_product_dvd {R : Type*} [CommMonoidWithZero R]
    [IsCancelMulZero R] [DecompositionMonoid R]
    {ι : Type*} {s : Finset ι} {l : ι → R} {w : R}
    (hp : ∀ i ∈ s, Prime (l i))
    (hd : (↑s : Set ι).Pairwise (fun i j => ¬ l i ∣ l j))
    (hw : ∀ i ∈ s, l i ∣ w) : (∏ i ∈ s, l i) ∣ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    apply IsRelPrime.mul_dvd
    · apply IsRelPrime.symm
      refine IsRelPrime.prod_left fun j hj => ?_
      apply IsRelPrime.symm
      exact (hp i (Finset.mem_insert_self i s)).irreducible.isRelPrime_iff_not_dvd.mpr
        (hd (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (fun hij => hi (hij.symm ▸ hj)))
    · exact hw i (Finset.mem_insert_self i s)
    · exact ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
        (hd.mono fun j hj => Finset.mem_insert_of_mem hj)
        (fun j hj => hw j (Finset.mem_insert_of_mem hj))

private theorem constant_multiplier {K : Type u} [Field K] {σ : Type*}
    {p w : MvPolynomial σ K} {e m : ℕ}
    (hp : p ≠ 0) (hpd : p.totalDegree = e) (hwd : w.IsHomogeneous m)
    (hme : m ≤ e) (hdiv : p ∣ w) :
    ∃ a : K, w = C a * p ∧ (m < e → a = 0) := by
  obtain ⟨v, hv⟩ := hdiv
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw], fun _ => rfl⟩
  have hnv : v ≠ 0 := by
    intro hz
    exact hw (by simp [hv, hz])
  have heq := hwd.totalDegree hw
  rw [hv, totalDegree_mul_of_isDomain hp hnv, hpd] at heq
  have hvd : v.totalDegree = 0 := by omega
  have hvc : C (v.coeff 0) = v := by
    ext j
    classical
    by_cases hj : j = 0
    · simp [hj]
    · have hj' : j ∉ v.support := by
        intro h
        exact hj (Finsupp.ext fun i => by
          simpa using (totalDegree_eq_zero_iff σ v).mp hvd j h i)
      simp [coeff_C, Ne.symm hj, notMem_support_iff.mp hj']
  exact ⟨v.coeff 0, by rw [hvc, hv, mul_comm], fun h => by omega⟩

private theorem quotient_injective_below_degree {K : Type u} [Field K] {σ : Type*}
    {g p q : MvPolynomial σ K} (hg : g ≠ 0)
    (hp : p.totalDegree < g.totalDegree) (hq : q.totalDegree < g.totalDegree)
    (h : Ideal.Quotient.mk (Ideal.span {g}) p = Ideal.Quotient.mk (Ideal.span {g}) q) :
    p = q := by
  by_contra hne
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hvn : v ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (by simp [hv, hz]))
  have hlt := lt_of_le_of_lt (totalDegree_sub p q) (max_lt hp hq)
  rw [hv, totalDegree_mul_of_isDomain hg hvn] at hlt
  omega

private theorem plane_factor_switch {K : Type u} [Field K] {σ : Type*}
    {J : Ideal (MvPolynomial σ K)} {g : MvPolynomial σ K} {e m : ℕ}
    (s : J →ₗ[MvPolynomial σ K] (MvPolynomial σ K ⧸ Ideal.span {g}))
    (hg : g ≠ 0) (hd : e + 1 < g.totalDegree) (hme : m ≤ e)
    (l r : Fin e → MvPolynomial σ K)
    (hl : ∀ i, (l i).IsHomogeneous 1 ∧ Prime (l i))
    (hr : ∀ i, (r i).IsHomogeneous 1 ∧ ¬ l i ∣ r i)
    (hpairs : ∀ i j, i ≠ j → ¬ l i ∣ l j)
    (hreg : ∀ i, Ideal.Quotient.mk (Ideal.span {g}) (l i) ∈
      nonZeroDivisors (MvPolynomial σ K ⧸ Ideal.span {g}))
    (hp : (∏ i, l i) ∈ J)
    (hq : ∀ i, (r i * ∏ j ∈ Finset.univ.erase i, l j) ∈ J)
    (hs : ∀ p : J, p.val.IsHomogeneous e →
      ∃ w : MvPolynomial σ K, w.IsHomogeneous m ∧
        Ideal.Quotient.mk (Ideal.span {g}) w = s p) :
    ∃ a : K, (m < e → a = 0) ∧ ∀ p : J,
      s p = Ideal.Quotient.mk (Ideal.span {g}) (C a) *
        Ideal.Quotient.mk (Ideal.span {g}) p.val := by
  classical
  let π := Ideal.Quotient.mk (Ideal.span {g})
  let p : J := ⟨∏ i, l i, hp⟩
  have hpHom : p.val.IsHomogeneous e := by
    simpa [p] using IsHomogeneous.prod Finset.univ l (fun _ => 1) (fun i _ => (hl i).1)
  obtain ⟨w, hw, hsw⟩ := hs p hpHom
  have hcancel : ∀ t : Finset (Fin e), π (∏ i ∈ t, l i) ∈ nonZeroDivisors _ := by
    intro t
    rw [map_prod]
    exact Submonoid.prod_mem _ (fun i _ => hreg i)
  have hpDiv : p.val ∣ w := by
    apply prime_product_dvd (fun i _ => (hl i).2) (fun i _ j _ hij => hpairs i j hij)
    intro i _
    let z := ∏ j ∈ Finset.univ.erase i, l j
    let q : J := ⟨r i * z, hq i⟩
    have hpz : l i * z = p.val := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    have hqHom : q.val.IsHomogeneous e := by
      have ht := (hr i).1.mul (IsHomogeneous.prod (Finset.univ.erase i) l
        (fun _ => 1) (fun j _ => (hl j).1))
      have hc : 1 + (e - 1) = e := by have := i.isLt; omega
      simpa [q, z, hc] using ht
    obtain ⟨v, hv, hsv⟩ := hs q hqHom
    have hsrel : π (l i) * s q = π (r i) * s p := by
      change l i • s q = r i • s p
      rw [← map_smul, ← map_smul]
      congr 1
      apply Subtype.ext
      change l i * (r i * z) = r i * p.val
      rw [← hpz]
      ac_rfl
    have hprod : l i * v = r i * w := by
      apply quotient_injective_below_degree hg
      · exact lt_of_le_of_lt (((hl i).1.mul hv).totalDegree_le.trans
          (by omega)) hd
      · exact lt_of_le_of_lt (((hr i).1.mul hw).totalDegree_le.trans
          (by omega)) hd
      · change π (l i * v) = π (r i * w)
        rw [map_mul, map_mul, hsv, hsw]
        exact hsrel
    rcases (hl i).2.dvd_mul.mp (hprod ▸ dvd_mul_right (l i) v) with h | h
    · exact ((hr i).2 h).elim
    · exact h
  have hpn : p.val ≠ 0 := by
    change (∏ i ∈ Finset.univ, l i) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hl i).2.ne_zero)
  obtain ⟨a, ha, haz⟩ := constant_multiplier hpn (hpHom.totalDegree hpn) hw hme hpDiv
  refine ⟨a, haz, fun q => ?_⟩
  have hval : π p.val * s q = π q.val * s p := by
    change p.val • s q = q.val • s p
    rw [← map_smul, ← map_smul]
    congr 1
    apply Subtype.ext
    exact mul_comm _ _
  rw [← hsw, ha, map_mul] at hval
  have hz : π p.val * (s q - π (C a) * π q.val) = 0 := by
    rw [mul_sub, hval]
    ring
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp (hcancel Finset.univ)) _ hz)


private theorem reduce_section {K : Type u} [Field K] {σ τ : Type*}
    {I : Ideal (MvPolynomial σ K)} {f h : MvPolynomial σ K}
    (ρ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (hρ : Function.Surjective ρ)
    (hker : ∀ p, ρ p = 0 ↔ h ∣ p)
    (hcomp : ∀ n p, ρ (homogeneousComponent n p) = homogeneousComponent n (ρ p))
    (hI : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I)
    (hregularI : ∀ p, h * p ∈ I → p ∈ I)
    {k : ℕ} {s : I →ₗ[MvPolynomial σ K] principalQuotient f} (hs : shiftDegree k s) :
    ∃ (r : principalQuotient f →+* principalQuotient (ρ f))
      (t : Ideal.map ρ.toRingHom I →ₗ[MvPolynomial τ K] principalQuotient (ρ f)),
      (∀ p, r (quotientMap f p) = quotientMap (ρ f) (ρ p)) ∧
      (∀ x, r x = 0 ↔ quotientMap f h ∣ x) ∧
      shiftDegree k t ∧
      (∀ (p : I) (q : Ideal.map ρ.toRingHom I), ρ p.val = q.val → r (s p) = t q) := by
  classical
  let J := Ideal.map ρ.toRingHom I
  let g := ρ f
  let r : principalQuotient f →+* principalQuotient g :=
    Ideal.Quotient.lift (Ideal.span {f}) ((quotientMap g).comp ρ.toRingHom)
      (fun p hp => by
        obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hp
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr ⟨ρ v, ρ.map_mul f v⟩))
  have hr (p : MvPolynomial σ K) : r (quotientMap f p) = quotientMap g (ρ p) := rfl
  have hrker (x : principalQuotient f) : r x = 0 ↔ quotientMap f h ∣ x := by
    constructor
    · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {f}) x
      rw [hr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hρ a
      have hdiff : ρ (p - f * b) = 0 := by rw [map_sub, map_mul, ha, hb, sub_self]
      obtain ⟨c, hc⟩ := (hker _).mp hdiff
      refine ⟨quotientMap f c, ?_⟩
      have he := congrArg (quotientMap f) hc
      have hfq : quotientMap f f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton f))
      simpa [map_sub, map_mul, hfq] using he
    · rintro ⟨c, rfl⟩
      rw [map_mul, hr, (hker _).mpr dvd_rfl, map_zero, zero_mul]
  have hlift (q : J) : ∃ p : I, ρ p.val = q.val := by
    obtain ⟨p, hp, hq⟩ := (Ideal.mem_map_iff_of_surjective _ hρ).mp q.property
    exact ⟨⟨p, hp⟩, hq⟩
  choose v hv using hlift
  have hsame (p q : I) (he : ρ p.val = ρ q.val) : r (s p) = r (s q) := by
    have hz : ρ (p.val - q.val) = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨b, hb⟩ := (hker _).mp hz
    have hbI : b ∈ I := hregularI b (hb ▸ I.sub_mem p.property q.property)
    have hb' : p - q = h • (⟨b, hbI⟩ : I) := Subtype.ext hb
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, hb', map_smul]
    change r (quotientMap f h * s ⟨b, hbI⟩) = 0
    rw [map_mul, hr, (hker _).mpr dvd_rfl, map_zero, zero_mul]
  have hcompat (p : I) (q : J) (h : ρ p.val = q.val) :
      r (s p) = r (s (v q)) := hsame p (v q) (h.trans (hv q).symm)
  let t : J →ₗ[MvPolynomial τ K] principalQuotient g :=
    { toFun := fun q => r (s (v q))
      map_add' := fun p q => by
        have h : ρ (v p + v q : I).val = (p + q : J).val := by
          change ρ ((v p).val + (v q).val) = p.val + q.val
          rw [map_add, hv, hv]
        rw [← hcompat _ _ h, map_add, map_add]
      map_smul' := fun a q => by
        obtain ⟨b, hb⟩ := hρ a
        have h : ρ (b • v q : I).val = (a • q : J).val := by
          change ρ (b * (v q).val) = a * q.val
          rw [map_mul, hb, hv]
        rw [← hcompat _ _ h, map_smul]
        change r (quotientMap f b * s (v q)) = quotientMap g a * r (s (v q))
        rw [map_mul, hr, hb] }
  refine ⟨r, t, hr, hrker, ?_, hcompat⟩
  intro n q hq
  let p : I := ⟨homogeneousComponent n (v q).val, hI _ (v q).property n⟩
  have hp : ρ p.val = q.val := by
    change ρ (homogeneousComponent n (v q).val) = q.val
    rw [hcomp, hv, homogeneousComponent_of_mem (hq : q.val ∈ homogeneousSubmodule τ K n),
      if_pos rfl]
  have hsp : r (s p) = t q := hcompat p q hp
  have hpH : p.val.IsHomogeneous n := homogeneousComponent_isHomogeneous _ _
  constructor
  · intro hn
    rw [← hsp, (hs n p hpH).1 hn, map_zero]
  · intro hn
    obtain ⟨w, hw, hwq⟩ := (hs n p hpH).2 hn
    refine ⟨ρ w, ?_, ?_⟩
    · have hc := hcomp (n - k) w
      rw [homogeneousComponent_of_mem
        (hw : w ∈ homogeneousSubmodule σ K (n - k)), if_pos rfl] at hc
      exact hc ▸ homogeneousComponent_isHomogeneous _ _
    · rw [← hr, hwq, hsp]

private theorem extend_section {K : Type u} [Field K] {σ : Type*}
    {J L : Ideal (MvPolynomial σ K)} (hJL : J ≤ L)
    {g a b : MvPolynomial σ K} {d N k : ℕ}
    (hg : g.IsHomogeneous d) (ha : a.IsHomogeneous N)
    (haL : ∀ p ∈ L, a * p ∈ J) (hbL : ∀ p ∈ L, b * p ∈ J)
    (hreg : quotientMap g a ∈ nonZeroDivisors (principalQuotient g))
    (hdiv : ∀ x, quotientMap g a ∣ quotientMap g b * x → quotientMap g a ∣ x)
    {s : J →ₗ[MvPolynomial σ K] principalQuotient g} (hs : shiftDegree k s) :
    ∃ t : L →ₗ[MvPolynomial σ K] principalQuotient g,
      shiftDegree k t ∧ ∀ p : J, t ⟨p.val, hJL p.property⟩ = s p := by
  classical
  let ap (p : L) : J := ⟨a * p.val, haL p.val p.property⟩
  let bp (p : L) : J := ⟨b * p.val, hbL p.val p.property⟩
  have hcross (p : L) : quotientMap g b * s (ap p) = quotientMap g a * s (bp p) := by
    change b • s (ap p) = a • s (bp p)
    rw [← map_smul, ← map_smul]
    congr 1
    apply Subtype.ext
    change b * (a * p.val) = a * (b * p.val)
    ac_rfl
  have hpre (p : L) : quotientMap g a ∣ s (ap p) := hdiv _ ⟨s (bp p), hcross p⟩
  choose v hv using hpre
  let t : L →ₗ[MvPolynomial σ K] principalQuotient g :=
    { toFun := v
      map_add' := fun p q => quotient_cancel hreg (by
        have hap : ap (p + q) = ap p + ap q := Subtype.ext (mul_add a p.val q.val)
        rw [← hv, mul_add, ← hv, ← hv, hap, map_add])
      map_smul' := fun c p => quotient_cancel hreg (by
        have hap : ap (c • p) = c • ap p := by
          apply Subtype.ext
          change a * (c * p.val) = c * (a * p.val)
          ac_rfl
        change quotientMap g a * v (c • p) = quotientMap g a * (quotientMap g c * v p)
        rw [← hv, hap, map_smul]
        change quotientMap g c * s (ap p) = _
        rw [hv p]
        ac_rfl) }
  refine ⟨t, ?_, fun p => ?_⟩
  · intro n p hp
    have hap : (ap p).val.IsHomogeneous (N+n) := ha.mul hp
    have ht : s (ap p) = quotientMap g a * t p := hv p
    constructor
    · intro hn
      by_cases hnk : N + n < k
      · apply quotient_cancel hreg
        rw [mul_zero, ← ht, (hs (N+n) (ap p) hap).1 hnk]
      · obtain ⟨w, hw, hws⟩ := (hs (N+n) (ap p) hap).2 (by omega)
        exact (divide_homogeneous_value hg ha hw hreg (hws.trans ht)).1 (by omega)
    · intro hn
      obtain ⟨w, hw, hws⟩ := (hs (N+n) (ap p) hap).2 (by omega)
      obtain ⟨z, hz, hzt⟩ :=
        (divide_homogeneous_value hg ha hw hreg (hws.trans ht)).2 (by omega)
      have he : N + n - k - N = n - k := by omega
      exact ⟨z, he ▸ hz, hzt⟩
  · apply quotient_cancel hreg
    change quotientMap g a * v ⟨p.val, hJL p.property⟩ = quotientMap g a * s p
    rw [← hv]
    exact s.map_smul a p

open S_mo_107489

private theorem homogeneous_substitution {K : Type u} [Field K] {σ τ : Type*}
    (ρ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (hρ : ∀ i : σ, (ρ (X i)).IsHomogeneous 1) {n : ℕ} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous n) : (ρ p).IsHomogeneous n := by
  classical
  have heq : p = ∑ v ∈ p.support, monomial v (p.coeff v) := p.as_sum
  rw [heq, map_sum]
  apply IsHomogeneous.sum
  intro v hv
  rw [monomial_eq, map_mul]
  have hC : ρ (C (p.coeff v)) = algebraMap K (MvPolynomial τ K) (p.coeff v) :=
    ρ.commutes _
  rw [hC]
  have hc : (algebraMap K (MvPolynomial τ K) (p.coeff v)).IsHomogeneous 0 := by
    rw [algebraMap_eq]
    apply isHomogeneous_C
  have ht : (ρ (v.prod fun i j => X i ^ j)).IsHomogeneous n := by
    rw [Finsupp.prod, map_prod]
    have hvn := hp (mem_support_iff.mp hv)
    have hvn' : (v.sum fun _ j => j) = n := by
      simpa [Finsupp.weight, Finsupp.linearCombination_apply] using hvn
    rw [← hvn']
    exact IsHomogeneous.prod v.support (fun i => ρ (X i ^ v i)) v
      (fun i _ => by simpa [map_pow] using (hρ i).pow (v i))
  simpa using hc.mul ht

private theorem homogeneous_substitution_component {K : Type u} [Field K] {σ τ : Type*}
    (ρ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (hρ : ∀ i : σ, (ρ (X i)).IsHomogeneous 1) (n : ℕ) (p : MvPolynomial σ K) :
    ρ (homogeneousComponent n p) = homogeneousComponent n (ρ p) := by
  classical
  conv_rhs => arg 2; arg 2; rw [← sum_homogeneousComponent p]
  rw [map_sum, map_sum]
  by_cases hn : n < p.totalDegree + 1
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · rw [homogeneousComponent_of_mem
        (homogeneous_substitution ρ hρ (homogeneousComponent_isHomogeneous n p) :
          ρ (homogeneousComponent n p) ∈ homogeneousSubmodule τ K n), if_pos rfl]
    · intro i _ hin
      rw [homogeneousComponent_of_mem
        (homogeneous_substitution ρ hρ (homogeneousComponent_isHomogeneous i p) :
          ρ (homogeneousComponent i p) ∈ homogeneousSubmodule τ K i),
        if_neg (Ne.symm hin)]
  · rw [homogeneousComponent_eq_zero n p (by omega), map_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [homogeneousComponent_of_mem
      (homogeneous_substitution ρ hρ (homogeneousComponent_isHomogeneous i p) :
        ρ (homogeneousComponent i p) ∈ homogeneousSubmodule τ K i), if_neg (by omega)]

private noncomputable def planeValue {K : Type u} [Field K] (t : K) :
    MvPolynomial (Fin 3) K :=
  C t * X 0 + C (t ^ 2) * X 1 + C (t ^ 3) * X 2

private noncomputable def planeLinear {K : Type u} [Field K] (t : K) : Coord K :=
  X 0 - rename Fin.succ (planeValue t)

private noncomputable def planeRestrict {K : Type u} [Field K] (t : K) :
    Coord K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval (Fin.cases (planeValue t) X)

private theorem planeValue_homogeneous {K : Type u} [Field K] (t : K) :
    (planeValue t).IsHomogeneous 1 := by
  have hm (c : K) (i : Fin 3) : (C c * X i : MvPolynomial (Fin 3) K).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 3) c).mul (isHomogeneous_X K i)
  exact ((hm t 0).add (hm (t^2) 1)).add (hm (t^3) 2)

private theorem planeRestrict_surjective {K : Type u} [Field K] (t : K) :
    Function.Surjective (planeRestrict t) := by
  have hid : (planeRestrict t).comp (rename Fin.succ) = AlgHom.id K _ := by
    ext i
    simp [planeRestrict]
  intro p
  exact ⟨rename Fin.succ p, DFunLike.congr_fun hid p⟩

private theorem planeRestrict_eval {K : Type u} [Field K] (t : K) (p : Coord K) :
    planeRestrict t p = Polynomial.eval (planeValue t) (finSuccEquiv K 3 p) := by
  let E := (Polynomial.aeval (R := MvPolynomial (Fin 3) K) (planeValue t)).restrictScalars K
  have he : planeRestrict t = E.comp (finSuccEquiv K 3).toAlgHom := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [planeRestrict, E, Polynomial.aeval_def, finSuccEquiv_X_zero]
    · simp [planeRestrict, E, Polynomial.aeval_def, finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he p

private theorem planeLinear_as_polynomial {K : Type u} [Field K] (t : K) :
    finSuccEquiv K 3 (planeLinear t) = Polynomial.X - Polynomial.C (planeValue t) := by
  have he : (finSuccEquiv K 3).toAlgHom.comp (rename Fin.succ) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (Polynomial (MvPolynomial (Fin 3) K)) := by
    ext i
    simp [finSuccEquiv_X_succ]
  have he' : finSuccEquiv K 3 (rename Fin.succ (planeValue t)) =
      Polynomial.C (planeValue t) := by
    simpa using DFunLike.congr_fun he (planeValue t)
  rw [planeLinear, map_sub, finSuccEquiv_X_zero, he']

private theorem planeRestrict_kernel {K : Type u} [Field K] (t : K) (p : Coord K) :
    planeRestrict t p = 0 ↔ planeLinear t ∣ p := by
  rw [planeRestrict_eval, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot,
    ← planeLinear_as_polynomial t]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(finSuccEquiv K 3).symm q, (finSuccEquiv K 3).injective ?_⟩
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hq
  · rintro ⟨q, rfl⟩
    exact ⟨finSuccEquiv K 3 q, map_mul _ _ _⟩

private theorem planeLinear_homogeneous {K : Type u} [Field K] (t : K) :
    (planeLinear t).IsHomogeneous 1 := by
  apply (isHomogeneous_X K 0).sub
  apply homogeneous_substitution (rename Fin.succ) _ (planeValue_homogeneous t)
  intro i
  simpa using isHomogeneous_X K i.succ

private theorem planeRestrict_component {K : Type u} [Field K] (t : K) (n : ℕ)
    (p : Coord K) :
    planeRestrict t (homogeneousComponent n p) = homogeneousComponent n (planeRestrict t p) := by
  apply homogeneous_substitution_component
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [planeRestrict] using planeValue_homogeneous t
  · simpa [planeRestrict] using (isHomogeneous_X K j)

private theorem prime_regular_of_not_dvd {K : Type u} [Field K] {σ : Type*}
    {h f : MvPolynomial σ K}
    (hh : Prime h) (hnd : ¬ h ∣ f) :
    quotientMap f h ∈ nonZeroDivisors (principalQuotient f) := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {f}) y
  change quotientMap f h * quotientMap f v = 0 at hy
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
  obtain ⟨w, hw⟩ := hy
  have hw' : h ∣ f * w := hw ▸ dvd_mul_right h v
  obtain ⟨z, hz⟩ := (hh.dvd_mul.mp hw').resolve_left hnd
  rw [hz, ← mul_assoc, mul_comm f h, mul_assoc] at hw
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ⟨z, mul_left_cancel₀ hh.ne_zero hw⟩)

private theorem planeLinear_prime {K : Type u} [Field K] (t : K) : Prime (planeLinear t) := by
  have hp := Polynomial.prime_X_sub_C (planeValue t)
  rw [← planeLinear_as_polynomial t] at hp
  exact (MulEquiv.prime_iff (finSuccEquiv K 3).toRingEquiv.toMulEquiv).mp hp

private theorem planeValue_injective {K : Type u} [Field K] :
    Function.Injective (planeValue (K := K)) := by
  intro t s h
  have hv := congrArg (eval (fun i : Fin 3 => if i = 0 then 1 else 0)) h
  simpa [planeValue] using hv

private theorem finite_plane_surface_exception {K : Type u} [Field K] {f : Coord K}
    (hf : f ≠ 0) : {t : K | planeRestrict t f = 0}.Finite := by
  let p := finSuccEquiv K 3 f
  have hpn : p ≠ 0 := by
    intro hp
    exact hf ((finSuccEquiv K 3).injective (hp.trans (map_zero _).symm))
  have hfin := (Polynomial.finite_setOf_isRoot hpn).preimage planeValue_injective.injOn
  exact hfin.subset (fun t ht => Polynomial.IsRoot.def.mpr ((planeRestrict_eval t f).symm.trans ht))

private theorem prime_has_missing_variable {K : Type u} [Field K] {P : Ideal (Coord K)}
    [P.IsPrime] (hP : ringKrullDim (Coord K ⧸ P) = 2) : ∃ i : Fin 4, X i ∉ P := by
  by_contra h
  push_neg at h
  let φ := Ideal.Quotient.mkₐ K P
  let α := Algebra.ofId K (Coord K ⧸ P)
  let ε : Coord K →ₐ[K] K := aeval (fun _ => 0)
  have he : φ = α.comp ε := by
    ext i
    have hx : φ (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
    simpa [ε, α] using hx
  have hsur : Function.Surjective α := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := P) x
    exact ⟨ε p, (DFunLike.congr_fun he p).symm⟩
  have hinj : Function.Injective α := (algebraMap K (Coord K ⧸ P)).injective
  have hdim := ringKrullDim_eq_of_ringEquiv (AlgEquiv.ofBijective α ⟨hinj, hsur⟩).toRingEquiv
  rw [ringKrullDim_eq_zero_of_field, hP] at hdim
  norm_num at hdim

private theorem finite_plane_prime_exception {K : Type u} [Field K] (P : Ideal (Coord K))
    [P.IsPrime] (hP : ringKrullDim (Coord K ⧸ P) = 2) :
    {t : K | planeLinear t ∈ P}.Finite := by
  let π := Ideal.Quotient.mk P
  let q : Polynomial (Coord K ⧸ P) :=
    Polynomial.C (π (X 0)) - Polynomial.C (π (X 1)) * Polynomial.X -
    Polynomial.C (π (X 2)) * Polynomial.X ^ 2 -
    Polynomial.C (π (X 3)) * Polynomial.X ^ 3
  obtain ⟨i, hi⟩ := prime_has_missing_variable hP
  have hqn : q ≠ 0 := by
    intro hz
    apply hi
    apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
    change π (X i) = 0
    have hc (k : ℕ) := congrArg (fun r : Polynomial (Coord K ⧸ P) => r.coeff k) hz
    fin_cases i
    · simpa [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc 0
    · simpa [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc 1
    · simpa [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc 2
    · simpa [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc 3
  let α := algebraMap K (Coord K ⧸ P)
  refine ((Polynomial.finite_setOf_isRoot hqn).preimage α.injective.injOn).subset ?_
  intro t ht
  change Polynomial.eval (α t) q = 0
  have hc (c : K) : π (C c) = α c := Ideal.Quotient.mk_algebraMap K P c
  have ht' : π (planeLinear t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  simp [planeLinear, planeValue, map_sub, map_add, map_mul, hc] at ht'
  simpa [q, map_pow, mul_comm, sub_sub, add_assoc] using ht'

private theorem choose_plane {K : Type u} [Field K] [IsAlgClosed K]
    {e : ℕ} {b : ℤ} (curve : Curve K e b) {f : Coord K} (hf : f ≠ 0) :
    ∃ t : K, planeRestrict t f ≠ 0 ∧
      (∀ p, planeLinear t * p ∈ curve.val → p ∈ curve.val) := by
  classical
  let I := curve.val
  let bad := ⋃ P ∈ I.minimalPrimes, {t : K | planeLinear t ∈ P}
  have hbad : bad.Finite := (I.finite_minimalPrimes_of_isNoetherianRing).biUnion (fun P hP => by
    letI : P.IsPrime := hP.1.1
    exact finite_plane_prime_exception P (curve.property.2.2.2.1 P hP))
  obtain ⟨t, _, ht⟩ := (Set.infinite_univ (α := K)).exists_notMem_finite
    (hbad.union (finite_plane_surface_exception hf))
  refine ⟨t, fun h => ht (Or.inr h), fun p hp => ?_⟩
  have hrad : sInf I.minimalPrimes = I :=
    I.sInf_minimalPrimes.trans curve.property.2.1.radical
  have hpm : ∀ P ∈ I.minimalPrimes, p ∈ P := by
    intro P hP
    have hm : planeLinear t * p ∈ P := hP.1.2 hp
    rcases hP.1.1.mem_or_mem hm with h | h
    · exact (ht (Or.inl (Set.mem_iUnion₂.mpr ⟨P, hP, h⟩))).elim
    · exact h
  change p ∈ I
  rw [← hrad]
  exact Submodule.mem_sInf.mpr hpm

private noncomputable abbrev gradedIdealPart {K : Type u} [Field K] {σ : Type*}
    (P : Ideal (MvPolynomial σ K)) (n : ℕ) :
    Submodule K (homogeneousSubmodule σ K n) :=
  (P.restrictScalars K).comap (homogeneousSubmodule σ K n).subtype

set_option maxHeartbeats 1000000 in
private theorem hyperplane_hilbert_difference {K : Type u} [Field K]
    {σ τ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ K)}
    {h : MvPolynomial σ K} (hh : h.IsHomogeneous 1)
    (ρ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (hρ : Function.Surjective ρ)
    (hker : ∀ p, ρ p = 0 ↔ h ∣ p)
    (hcomp : ∀ n p, ρ (homogeneousComponent n p) = homogeneousComponent n (ρ p))
    (hI : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I)
    (hregular : ∀ p, h * p ∈ I → p ∈ I) (n : ℕ) :
    Module.finrank K ((homogeneousSubmodule τ K (n+1)) ⧸
      gradedIdealPart (Ideal.map ρ.toRingHom I) (n+1)) +
    Module.finrank K ((homogeneousSubmodule σ K n) ⧸ gradedIdealPart I n) =
    Module.finrank K ((homogeneousSubmodule σ K (n+1)) ⧸ gradedIdealPart I (n+1)) := by
  classical
  let J := Ideal.map ρ.toRingHom I
  let U := homogeneousSubmodule σ K n
  let V := homogeneousSubmodule σ K (n+1)
  let W := homogeneousSubmodule τ K (n+1)
  let iU := gradedIdealPart I n
  let iV := gradedIdealPart I (n+1)
  let jW := gradedIdealPart J (n+1)
  let M₀ : U →ₗ[K] V :=
    { toFun := fun p => ⟨h * p.val, by
        change (h * p.val).IsHomogeneous (n+1)
        simpa [Nat.add_comm] using hh.mul p.property⟩
      map_add' := fun x y => Subtype.ext (mul_add h x.val y.val)
      map_smul' := fun c x => Subtype.ext (by
        change h * (c • x.val) = c • (h * x.val)
        rw [Algebra.smul_def, Algebra.smul_def]
        ac_rfl) }
  have rV (p : V) : ρ p.val ∈ W := by
    have hc := hcomp (n+1) p.val
    rw [homogeneousComponent_of_mem p.property, if_pos rfl] at hc
    change (ρ p.val).IsHomogeneous (n+1)
    rw [hc]
    exact homogeneousComponent_isHomogeneous _ _
  let R₀ : V →ₗ[K] W :=
    { toFun := fun p => ⟨ρ p.val, rV p⟩
      map_add' := fun x y => Subtype.ext (map_add ρ x.val y.val)
      map_smul' := fun c x => Subtype.ext (ρ.toLinearMap.map_smul c x.val) }
  let M : (U ⧸ iU) →ₗ[K] (V ⧸ iV) := iU.mapQ iV M₀ (fun p hp => I.mul_mem_left h hp)
  let R : (V ⧸ iV) →ₗ[K] (W ⧸ jW) :=
    iV.mapQ jW R₀ (fun p hp => Ideal.mem_map_of_mem ρ.toRingHom hp)
  have hMap (u : U) : M (Submodule.Quotient.mk u) = Submodule.Quotient.mk (M₀ u) := rfl
  have hRes (v : V) : R (Submodule.Quotient.mk v) = Submodule.Quotient.mk (R₀ v) := rfl
  have hR : Function.Surjective R := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective jW q
    obtain ⟨p, hp⟩ := hρ w.val
    let v : V := ⟨homogeneousComponent (n+1) p, homogeneousComponent_mem _ _⟩
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    rw [hRes]
    congr 1
    apply Subtype.ext
    change ρ (homogeneousComponent (n+1) p) = w.val
    rw [hcomp, hp, homogeneousComponent_of_mem w.property, if_pos rfl]
  have hM : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective iU x
    rw [LinearMap.mem_ker, hMap, Submodule.Quotient.mk_eq_zero iV] at hx
    exact (Submodule.Quotient.mk_eq_zero iU).mpr (hregular u.val hx)
  have hexact : M.range = R.ker := by
    ext x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective iV x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective iU y
      rw [← hy, hMap, LinearMap.mem_ker, hRes,
        Submodule.Quotient.mk_eq_zero jW]
      change ρ (h * u.val) ∈ J
      rw [map_mul, (hker _).mpr dvd_rfl, zero_mul]
      exact J.zero_mem
    · rw [LinearMap.mem_ker, hRes, Submodule.Quotient.mk_eq_zero jW]
      intro hx
      have hρv : ρ v.val ∈ J := hx
      obtain ⟨w, hwI, hw⟩ := (Ideal.mem_map_iff_of_surjective _ hρ).mp hρv
      change ρ w = ρ v.val at hw
      let w₀ : V := ⟨homogeneousComponent (n+1) w, homogeneousComponent_mem _ _⟩
      have hw₀ : ρ w₀.val = ρ v.val := by
        change ρ (homogeneousComponent (n+1) w) = ρ v.val
        rw [hcomp, hw, ← hcomp, homogeneousComponent_of_mem v.property, if_pos rfl]
      have hdiff : ρ (v.val - w₀.val) = 0 := by rw [map_sub, hw₀, sub_self]
      obtain ⟨z, hz⟩ := (hker _).mp hdiff
      let u : U := ⟨homogeneousComponent n z, homogeneousComponent_mem _ _⟩
      have hu : h * u.val = v.val - w₀.val := by
        have he := component_mul_add (b := n) (y := z) hh
        rw [Nat.add_comm 1 n, ← hz] at he
        exact he.symm.trans (homogeneousComponent_of_mem (V.sub_mem v.property w₀.property) |>.trans
          (if_pos rfl))
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      rw [hMap]
      apply sub_eq_zero.mp
      change iV.mkQ (M₀ u) - iV.mkQ v = 0
      rw [← map_sub]
      change Submodule.Quotient.mk (M₀ u - v) = 0
      rw [Submodule.Quotient.mk_eq_zero iV]
      change h * u.val - v.val ∈ I
      rw [hu, sub_sub_cancel_left]
      exact I.neg_mem (hI w hwI (n+1))
  letI : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg σ K (n+1))
  have hdim := R.finrank_range_add_finrank_ker
  rw [← hexact, M.finrank_range_of_inj hM, LinearMap.range_eq_top.mpr hR,
    finrank_top] at hdim
  exact hdim

private theorem plane_eventual_hilbert {K : Type u} [Field K] {e : ℕ} {b : ℤ}
    (curve : Curve K e b) {t : K}
    (hregular : ∀ p, planeLinear t * p ∈ curve.val → p ∈ curve.val) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Module.finrank K ((homogeneousSubmodule (Fin 3) K n) ⧸
          gradedIdealPart (Ideal.map (planeRestrict t).toRingHom curve.val) n) = e := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp curve.property.2.2.2.2.2
  apply Filter.eventually_atTop.mpr
  refine ⟨N+1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    have hdim := hyperplane_hilbert_difference (planeLinear_homogeneous t)
      (planeRestrict t) (planeRestrict_surjective t) (planeRestrict_kernel t)
      (planeRestrict_component t) curve.property.2.2.1 hregular m
    have hz := congrArg (fun x : ℕ => (x : ℤ)) hdim
    have hm : N ≤ m := by omega
    push_cast at hz
    change _ + (Module.finrank K ((Forms K m) ⧸ idealPart curve.val m) : ℤ) =
      (Module.finrank K ((Forms K (m+1)) ⧸ idealPart curve.val (m+1)) : ℤ) at hz
    rw [hN m hm, hN (m+1) (by omega)] at hz
    push_cast at hz
    rw [mul_add, mul_one] at hz
    omega

private def lineSaturation {K : Type u} [Field K] {σ : Type*}
    (J : Ideal (MvPolynomial σ K)) (z : MvPolynomial σ K) :
    Ideal (MvPolynomial σ K) where
  carrier := {p | ∃ n : ℕ, z ^ n * p ∈ J}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m+n, ?_⟩
    rw [mul_add]
    apply J.add_mem
    · simpa [pow_add, mul_left_comm, mul_assoc] using J.mul_mem_left (z ^ n) hm
    · simpa [pow_add, mul_assoc] using J.mul_mem_left (z ^ m) hn
  smul_mem' := by
    rintro c p ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simpa [smul_eq_mul, mul_left_comm] using J.mul_mem_left c hn

private theorem saturation_contains {K : Type u} [Field K] {σ : Type*}
    (J : Ideal (MvPolynomial σ K)) (z : MvPolynomial σ K) :
    J ≤ lineSaturation J z :=
  fun _ hp => ⟨0, by simpa using hp⟩

private theorem high_homogeneous_saturation {K : Type u} [Field K] {σ : Type*}
    {J : Ideal (MvPolynomial σ K)} {z : MvPolynomial σ K} {N : ℕ}
    (hz : z.IsHomogeneous 1)
    (hhigh : ∀ n ≥ N, ∀ p : MvPolynomial σ K, p.IsHomogeneous n → z * p ∈ J → p ∈ J)
    {n : ℕ} (hn : N ≤ n) {p : MvPolynomial σ K} (hp : p.IsHomogeneous n)
    (hmem : p ∈ lineSaturation J z) : p ∈ J := by
  obtain ⟨k, hk⟩ := hmem
  induction k generalizing p n with
  | zero => simpa using hk
  | succ k ih =>
    apply hhigh n hn p hp
    apply ih (n := 1+n) (by omega) (hz.mul hp)
    simpa [pow_succ, mul_assoc] using hk

private theorem saturation_homogeneous {K : Type u} [Field K] {σ : Type*}
    {J : Ideal (MvPolynomial σ K)} {z : MvPolynomial σ K} (hz : z.IsHomogeneous 1)
    (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) :
    ∀ p ∈ lineSaturation J z, ∀ n, homogeneousComponent n p ∈ lineSaturation J z := by
  intro p hp n
  obtain ⟨k, hk⟩ := hp
  refine ⟨k, ?_⟩
  have hza : (z ^ k).IsHomogeneous k := by simpa using hz.pow k
  rw [← component_mul_add hza]
  exact hJ _ hk _

private theorem high_homogeneous_multiples_in_ideal {K : Type u} [Field K] {σ : Type*}
    {J : Ideal (MvPolynomial σ K)} {z w : MvPolynomial σ K} {N n : ℕ}
    (hz : z.IsHomogeneous 1) (hw : w.IsHomogeneous n) (hn : N ≤ n)
    (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J)
    (hhigh : ∀ n ≥ N, ∀ p : MvPolynomial σ K, p.IsHomogeneous n → z * p ∈ J → p ∈ J)
    (p : MvPolynomial σ K) (hp : p ∈ lineSaturation J z) : w * p ∈ J := by
  have hwcomp : w * p = ∑ i ∈ Finset.range (p.totalDegree + 1),
      w * homogeneousComponent i p := by
    rw [← Finset.mul_sum, sum_homogeneousComponent]
  rw [hwcomp]
  apply J.sum_mem
  intro i _
  exact high_homogeneous_saturation hz hhigh (by omega)
    (hw.mul (homogeneousComponent_isHomogeneous i p))
    ((lineSaturation J z).mul_mem_left w (saturation_homogeneous hz hJ p hp i))

private theorem regular_pair_powers {R : Type*} [CommRing R] {x y : R}
    (hx : x ∈ nonZeroDivisors R) (hxy : ∀ v : R, x ∣ y * v → x ∣ v)
    (m n : ℕ) (v : R) (hv : x ^ m ∣ y ^ n * v) : x ^ m ∣ v := by
  have hsingle (k : ℕ) (a : R) (ha : x ^ k ∣ y * a) : x ^ k ∣ a := by
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      obtain ⟨b, hb⟩ := ha
      have hxya : x ∣ y * a := by
        rw [hb, pow_succ, mul_comm (x ^ k) x, mul_assoc]
        exact dvd_mul_right _ _
      obtain ⟨c, hc⟩ := hxy a hxya
      have he : x * (y * c) = x * (x ^ k * b) := by
        rw [hc, pow_succ] at hb
        calc
          x * (y * c) = y * (x * c) := by ac_rfl
          _ = x ^ k * x * b := hb
          _ = x * (x ^ k * b) := by ac_rfl
      have hv' : y * c = x ^ k * b := by
        apply sub_eq_zero.mp
        apply (mem_nonZeroDivisors_iff_left.mp hx)
        rw [mul_sub, he, sub_self]
      obtain ⟨d, hd⟩ := ih c ⟨b, hv'⟩
      exact ⟨d, by rw [hc, hd, pow_succ]; ac_rfl⟩
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    apply ih
    apply hsingle
    simpa [pow_succ, mul_left_comm, mul_assoc] using hv

private theorem stable_mul_injective {K : Type u} [Field K] {σ : Type*} [Finite σ]
    {J : Ideal (MvPolynomial σ K)} {z : MvPolynomial σ K} {n : ℕ}
    (hz : z.IsHomogeneous 1) (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J)
    (hcover : ∀ p : MvPolynomial σ K, p.IsHomogeneous (n+1) → p ∈ J ⊔ Ideal.span {z})
    (hdim : Module.finrank K ((homogeneousSubmodule σ K n) ⧸ gradedIdealPart J n) =
      Module.finrank K ((homogeneousSubmodule σ K (n+1)) ⧸ gradedIdealPart J (n+1)))
    (p : MvPolynomial σ K) (hp : p.IsHomogeneous n) (hzp : z * p ∈ J) : p ∈ J := by
  classical
  let U := homogeneousSubmodule σ K n
  let V := homogeneousSubmodule σ K (n+1)
  let jU := gradedIdealPart J n
  let jV := gradedIdealPart J (n+1)
  let M₀ : U →ₗ[K] V :=
    { toFun := fun q => ⟨z * q.val, by
        change (z * q.val).IsHomogeneous (n+1)
        simpa [Nat.add_comm] using hz.mul q.property⟩
      map_add' := fun x y => Subtype.ext (mul_add z x.val y.val)
      map_smul' := fun c x => Subtype.ext (by
        change z * (c • x.val) = c • (z * x.val)
        rw [Algebra.smul_def, Algebra.smul_def]
        ac_rfl) }
  let M : (U ⧸ jU) →ₗ[K] (V ⧸ jV) := jU.mapQ jV M₀ (fun q hq => J.mul_mem_left z hq)
  have hMap (u : U) : M (Submodule.Quotient.mk u) = Submodule.Quotient.mk (M₀ u) := rfl
  have hsur : Function.Surjective M := by
    intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective jV q
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hcover v.val v.property)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
    let u : U := ⟨homogeneousComponent n c, homogeneousComponent_mem _ _⟩
    have hab' : homogeneousComponent (n+1) a + z * u.val = v.val := by
      have he := congrArg (homogeneousComponent (n+1)) hab
      have hzc := component_mul_add (b := n) (y := c) hz
      rw [Nat.add_comm 1 n] at hzc
      rw [map_add, hc, hzc, homogeneousComponent_of_mem v.property, if_pos rfl] at he
      exact he
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    rw [hMap]
    apply sub_eq_zero.mp
    change jV.mkQ (M₀ u) - jV.mkQ v = 0
    rw [← map_sub]
    change Submodule.Quotient.mk (M₀ u - v) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change z * u.val - v.val ∈ J
    rw [← hab', sub_add_cancel_right]
    exact J.neg_mem (hJ _ ha _)
  letI : Module.Finite K U := Module.Finite.of_fg (homogeneousSubmodule_fg σ K n)
  have hker := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hker
  have hker0 : Module.finrank K M.ker = 0 := by
    change Module.finrank K (U ⧸ jU) = Module.finrank K (V ⧸ jV) at hdim
    omega
  have hinj : Function.Injective M := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp hker0)
  have hzp' : (Submodule.Quotient.mk (M₀ ⟨p, hp⟩) : V ⧸ jV) = 0 :=
    (Submodule.Quotient.mk_eq_zero jV).mpr hzp
  have hp' : (Submodule.Quotient.mk (⟨p, hp⟩ : U) : U ⧸ jU) = 0 :=
    hinj (by rw [hMap, hzp', map_zero])
  exact (Submodule.Quotient.mk_eq_zero jU).mp hp'

private theorem high_degree_in_ideal_of_variable_powers {K : Type u} [Field K] {σ : Type*}
    [Fintype σ] [Nonempty σ] {J : Ideal (MvPolynomial σ K)} {k n : ℕ}
    (hn : Fintype.card σ * k ≤ n)
    (hpow : ∀ i : σ, (X i) ^ k ∈ J) {p : MvPolynomial σ K} (hp : p.IsHomogeneous n) :
    p ∈ J := by
  classical
  have heq : p = ∑ v ∈ p.support, monomial v (p.coeff v) := p.as_sum
  rw [heq]
  apply J.sum_mem
  intro v hv
  have hvn := hp (mem_support_iff.mp hv)
  have hvn' : ∑ i : σ, v i = n := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hvn
  by_cases h0 : k = 0
  · subst k
    let i : σ := Classical.choice inferInstance
    have h1 : (1 : MvPolynomial σ K) ∈ J := by simpa using hpow i
    simpa using J.mul_mem_left (monomial v (p.coeff v)) h1
  · have hi : ∃ i : σ, k ≤ v i := by
      by_contra! hh
      have hpoint (i : σ) : v i ≤ k-1 := by
        have := hh i
        omega
      have hsum : (∑ i : σ, v i) ≤ (∑ _ : σ, (k-1)) := by
        exact Finset.sum_le_sum (s := (Finset.univ : Finset σ)) (fun i _ => hpoint i)
      rw [hvn', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      have hlt : Fintype.card σ * (k-1) < Fintype.card σ * k :=
        Nat.mul_lt_mul_of_pos_left (by omega) Fintype.card_pos
      exact (Nat.not_lt_of_ge (hn.trans hsum)) hlt
    obtain ⟨i, hi⟩ := hi
    have hle : Finsupp.single i k ≤ v := by
      intro j
      by_cases hj : j = i
      · simpa [hj] using hi
      · simp [Finsupp.single_eq_of_ne hj]
    have hd : X i ^ k ∣ monomial v (p.coeff v) := by
      refine ⟨monomial (v - Finsupp.single i k) (p.coeff v), ?_⟩
      rw [X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le hle]
    obtain ⟨a, ha⟩ := hd
    rw [ha, mul_comm]
    exact J.mul_mem_left a (hpow i)

open S_mo_107489

private abbrev PlaneCoord (K : Type u) [Field K] := MvPolynomial (Fin 3) K

private structure PlanePencils {K : Type u} [Field K]
    (J : Ideal (PlaneCoord K)) (g : PlaneCoord K) (e : ℕ) where
  L : Ideal (PlaneCoord K)
  image_le : J ≤ L
  a : PlaneCoord K
  b : PlaneCoord K
  N : ℕ
  aHom : a.IsHomogeneous N
  aMem : ∀ p ∈ L, a * p ∈ J
  bMem : ∀ p ∈ L, b * p ∈ J
  aReg : quotientMap g a ∈ nonZeroDivisors (principalQuotient g)
  aDiv : ∀ x, quotientMap g a ∣ quotientMap g b * x → quotientMap g a ∣ x
  l : Fin e → PlaneCoord K
  r : Fin e → PlaneCoord K
  lPrime : ∀ i, (l i).IsHomogeneous 1 ∧ Prime (l i)
  rHom : ∀ i, (r i).IsHomogeneous 1 ∧ ¬ l i ∣ r i
  lDistinct : ∀ i j, i ≠ j → ¬ l i ∣ l j
  lReg : ∀ i, quotientMap g (l i) ∈ nonZeroDivisors (principalQuotient g)
  product_mem : (∏ i, l i) ∈ L
  switched_mem : ∀ i, (r i * ∏ j ∈ Finset.univ.erase i, l j) ∈ L

private structure PlaneSeeds {K : Type u} [Field K]
    (J : Ideal (PlaneCoord K)) (g : PlaneCoord K) (e : ℕ) where
  z : PlaneCoord K
  zHom : z.IsHomogeneous 1
  k : ℕ
  variable_powers : ∀ i : Fin 3, X i ^ k ∈ J ⊔ Ideal.span {z}
  x : PlaneCoord K
  y : PlaneCoord K
  xHom : x.IsHomogeneous 1
  yHom : y.IsHomogeneous 1
  xReg : quotientMap g x ∈ nonZeroDivisors (principalQuotient g)
  xDiv : ∀ v, quotientMap g x ∣ quotientMap g y * v → quotientMap g x ∣ v
  l : Fin e → PlaneCoord K
  r : Fin e → PlaneCoord K
  lPrime : ∀ i, (l i).IsHomogeneous 1 ∧ Prime (l i)
  rHom : ∀ i, (r i).IsHomogeneous 1 ∧ ¬ l i ∣ r i
  lDistinct : ∀ i j, i ≠ j → ¬ l i ∣ l j
  lReg : ∀ i, quotientMap g (l i) ∈ nonZeroDivisors (principalQuotient g)
  product_mem : (∏ i, l i) ∈ lineSaturation J z
  switched_mem : ∀ i, (r i * ∏ j ∈ Finset.univ.erase i, l j) ∈ lineSaturation J z

private noncomputable abbrev chartIdeal {K : Type u} [Field K] {σ : Type*}
    (J : Ideal (MvPolynomial σ K)) (z : MvPolynomial σ K) := J ⊔ Ideal.span {z - 1}

private noncomputable abbrev chartMap {K : Type u} [Field K] {σ : Type*}
    (J : Ideal (MvPolynomial σ K)) (z : MvPolynomial σ K) :=
  Ideal.Quotient.mkₐ K (chartIdeal J z)

private theorem chartMap_line {K : Type u} [Field K] {σ : Type*}
    (J : Ideal (MvPolynomial σ K)) (z : MvPolynomial σ K) : chartMap J z z = 1 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (chartIdeal J z) z - 1 = 0
  rw [← map_one (Ideal.Quotient.mk (chartIdeal J z)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact (le_sup_right : Ideal.span {z - 1} ≤ chartIdeal J z) (Ideal.subset_span (Set.mem_singleton _))

private noncomputable def chartHomogenize {K : Type u} [Field K] {σ : Type*}
    (z : MvPolynomial σ K) : ℕ → (MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
  | 0 => homogeneousComponent 0
  | n + 1 => (LinearMap.mulLeft K z).comp (chartHomogenize z n) +
      homogeneousComponent (n + 1)

private theorem chartHomogenize_succ {K : Type u} [Field K] {σ : Type*}
    (z p : MvPolynomial σ K) (n : ℕ) :
    chartHomogenize z (n+1) p = z * chartHomogenize z n p + homogeneousComponent (n+1) p :=
  rfl

private theorem chartHomogenize_eq_sum {K : Type u} [Field K] {σ : Type*}
    (z p : MvPolynomial σ K) (n : ℕ) :
    chartHomogenize z n p =
      ∑ i ∈ Finset.range (n+1), z ^ (n-i) * homogeneousComponent i p := by
  induction n with
  | zero => simp [chartHomogenize]
  | succ n ih =>
    rw [chartHomogenize_succ, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show n + 1 - i = n - i + 1 by have := Finset.mem_range.mp hi; omega, pow_succ']
    rw [mul_assoc]

private theorem chartHomogenize_hom {K : Type u} [Field K] {σ : Type*}
    {z : MvPolynomial σ K} (hz : z.IsHomogeneous 1) (p : MvPolynomial σ K) (n : ℕ) :
    (chartHomogenize z n p).IsHomogeneous n := by
  rw [chartHomogenize_eq_sum]
  apply IsHomogeneous.sum
  intro i hi
  have hn : 1 * (n-i) + i = n := by have := Finset.mem_range.mp hi; omega
  simpa only [hn] using (hz.pow (n-i)).mul (homogeneousComponent_isHomogeneous i p)

private theorem chartHomogenize_ideal {K : Type u} [Field K] {σ : Type*}
    {J : Ideal (MvPolynomial σ K)} (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J)
    (z : MvPolynomial σ K) {p : MvPolynomial σ K} (hp : p ∈ J) (n : ℕ) :
    chartHomogenize z n p ∈ J := by
  rw [chartHomogenize_eq_sum]
  exact J.sum_mem (fun i _ => J.mul_mem_left _ (hJ p hp i))

private theorem chartHomogenize_map {K : Type u} [Field K] {σ : Type*}
    (J : Ideal (MvPolynomial σ K)) (z p : MvPolynomial σ K) {n : ℕ}
    (hn : p.totalDegree ≤ n) : chartMap J z (chartHomogenize z n p) = chartMap J z p := by
  rw [chartHomogenize_eq_sum, map_sum]
  simp only [map_mul, map_pow, chartMap_line, one_pow, one_mul]
  have he : (∑ i ∈ Finset.range (p.totalDegree+1), chartMap J z (homogeneousComponent i p)) =
      ∑ i ∈ Finset.range (n+1), chartMap J z (homogeneousComponent i p) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [homogeneousComponent_eq_zero i p (by
      simp only [Finset.mem_range] at hi
      omega), map_zero]
  rw [← he, ← map_sum, sum_homogeneousComponent]

private theorem chartHomogenize_mul_sub_one {K : Type u} [Field K] {σ : Type*}
    {z : MvPolynomial σ K} (hz : z.IsHomogeneous 1) (s : MvPolynomial σ K) (n : ℕ) :
    chartHomogenize z n ((z-1)*s) = -homogeneousComponent n s := by
  induction n with
  | zero =>
    rw [chartHomogenize, sub_mul, one_mul, map_sub,
      component_mul_eq_zero hz (by omega : 0 < 1), zero_sub]
  | succ n ih =>
    rw [chartHomogenize_succ, ih, sub_mul, one_mul, map_sub]
    have hc := component_mul_add (b := n) (y := s) hz
    rw [Nat.add_comm 1 n] at hc
    rw [hc]
    ring

private theorem homogeneous_chart_kernel {K : Type u} [Field K] {σ : Type*}
    {J : Ideal (MvPolynomial σ K)} {z p : MvPolynomial σ K} {a : ℕ}
    (hz : z.IsHomogeneous 1) (hp : p.IsHomogeneous a)
    (hJ : ∀ q ∈ J, ∀ n, homogeneousComponent n q ∈ J)
    (h0 : chartMap J z p = 0) : p ∈ lineSaturation J z := by
  have hmem : p ∈ chartIdeal J z := Ideal.Quotient.eq_zero_iff_mem.mp h0
  obtain ⟨j, hj, b, hb, he⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb
  let n := max a (s.totalDegree + 1)
  have han : a ≤ n := le_max_left _ _
  have hsn : s.totalDegree < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have he₀ : chartHomogenize z n p = z ^ (n-a) * p := by
    classical
    rw [chartHomogenize_eq_sum, Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega))]
    · rw [homogeneousComponent_of_mem hp, if_pos rfl]
    · intro i _ hi
      rw [homogeneousComponent_of_mem hp, if_neg hi, mul_zero]
  have hh := congrArg (chartHomogenize z n) he
  rw [map_add, hs, chartHomogenize_mul_sub_one hz, homogeneousComponent_eq_zero n s hsn,
    neg_zero, add_zero, he₀] at hh
  exact ⟨n-a, hh ▸ chartHomogenize_ideal hJ z hj n⟩

private theorem chart_finite_dim {K : Type u} [Field K] {σ : Type*} [Finite σ]
    {J : Ideal (MvPolynomial σ K)} (z : MvPolynomial σ K) (hz : z.IsHomogeneous 1)
    {e : ℕ} (hHilbert : ∀ᶠ n : ℕ in Filter.atTop,
      Module.finrank K ((homogeneousSubmodule σ K n) ⧸ gradedIdealPart J n) = e) :
    Module.Finite K (MvPolynomial σ K ⧸ chartIdeal J z) ∧
      Module.finrank K (MvPolynomial σ K ⧸ chartIdeal J z) ≤ e := by
  classical
  let B := MvPolynomial σ K ⧸ chartIdeal J z
  let φ (n : ℕ) : ((homogeneousSubmodule σ K n) ⧸ gradedIdealPart J n) →ₗ[K] B :=
    (gradedIdealPart J n).liftQ
      ((chartMap J z).toLinearMap.comp (homogeneousSubmodule σ K n).subtype)
      (fun p hp => LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : J ≤ chartIdeal J z) hp)))
  have hφ (n : ℕ) (p : homogeneousSubmodule σ K n) :
      φ n (Submodule.Quotient.mk p) = chartMap J z p.val := rfl
  have hmon (m n : ℕ) (hmn : m ≤ n) : (φ m).range ≤ (φ n).range := by
    rintro b ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hp : (z^(n-m) * p.val).IsHomogeneous n := by
      have h := (hz.pow (n-m)).mul p.property
      convert h using 1
      omega
    refine ⟨Submodule.Quotient.mk ⟨_, hp⟩, ?_⟩
    rw [hφ, hφ]
    change chartMap J z (z ^ (n-m) * p.val) = chartMap J z p.val
    rw [map_mul, map_pow, chartMap_line, one_pow, one_mul]
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hHilbert
  have hbound (n : ℕ) (hn : n₀ ≤ n) : Module.finrank K (φ n).range ≤ e := by
    letI : Module.Finite K (homogeneousSubmodule σ K n) :=
      Module.Finite.of_fg (homogeneousSubmodule_fg σ K n)
    rw [← hn₀ n hn]
    exact LinearMap.finrank_range_le (φ n)
  obtain ⟨n, hn, hmax⟩ : ∃ n ≥ n₀, ∀ m ≥ n₀,
      Module.finrank K (φ m).range ≤ Module.finrank K (φ n).range := by
    let S := {r : ℕ | ∃ m ≥ n₀, Module.finrank K (φ m).range = r}
    have hS : S.Nonempty := ⟨_, n₀, le_rfl, rfl⟩
    have hb : BddAbove S := ⟨e, fun r ⟨m, hm, hr⟩ => hr ▸ hbound m hm⟩
    obtain ⟨n, hn, he⟩ := Nat.sSup_mem hS hb
    exact ⟨n, hn, fun m hm => he.symm ▸ le_csSup hb ⟨m, hm, rfl⟩⟩
  have hsur : Function.Surjective (φ n) := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := chartIdeal J z) b
    let m := max n p.totalDegree
    have hnm : n ≤ m := le_max_left _ _
    have hmp : p.totalDegree ≤ m := le_max_right _ _
    have heq : (φ n).range = (φ m).range := by
      letI : Module.Finite K (homogeneousSubmodule σ K m) :=
        Module.Finite.of_fg (homogeneousSubmodule_fg σ K m)
      exact Submodule.eq_of_le_of_finrank_le (hmon n m hnm) (hmax m (hn.trans hnm))
    change Ideal.Quotient.mk (chartIdeal J z) p ∈ (φ n).range
    rw [heq]
    exact ⟨Submodule.Quotient.mk ⟨_, chartHomogenize_hom hz p m⟩,
      (hφ m _).trans (chartHomogenize_map J z p hmp)⟩
  letI : Module.Finite K (homogeneousSubmodule σ K n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg σ K n)
  exact ⟨Module.Finite.of_surjective (φ n) hsur,
    (LinearMap.finrank_le_finrank_of_surjective hsur).trans (hn₀ n hn).le⟩

private theorem homogeneous_eval_scale {K : Type u} [Field K] {σ : Type*}
    {p : MvPolynomial σ K} {n : ℕ} (hp : p.IsHomogeneous n) (c : K) (x : σ → K) :
    eval (fun i => c * x i) p = c^n * eval x p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hvn := hp (mem_support_iff.mp hv)
  have he : (∑ i ∈ v.support, v i) = n := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using hvn
  rw [eval_monomial, eval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, he]
  ac_rfl

private theorem finite_normalized_zeros {K : Type u} [Field K] {σ : Type*} [Finite σ]
    {J : Ideal (MvPolynomial σ K)} {e : ℕ}
    (hHilbert : ∀ᶠ n : ℕ in Filter.atTop,
      Module.finrank K ((homogeneousSubmodule σ K n) ⧸ gradedIdealPart J n) = e)
    (i : σ) : {x : σ → K | (∀ p ∈ J, eval x p = 0) ∧ x i = 1}.Finite := by
  classical
  let z : MvPolynomial σ K := X i
  let B := MvPolynomial σ K ⧸ chartIdeal J z
  letI : Module.Finite K B := (chart_finite_dim z (isHomogeneous_X K i) hHilbert).1
  let v (j : σ) : B := chartMap J z (X j)
  let roots (j : σ) := {t : K | (minpoly K (v j)).IsRoot t}
  have hf (j : σ) : (roots j).Finite :=
    Polynomial.finite_setOf_isRoot (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (v j)))
  apply (Set.Finite.pi hf).subset
  intro x hx
  have hx' : (∀ p ∈ J, eval x p = 0) ∧ x i = 1 := hx
  have hker : ∀ a ∈ chartIdeal J z, aeval x a = 0 := by
    intro a ha
    have hc : chartIdeal J z ≤ RingHom.ker (aeval x).toRingHom := by
      apply sup_le
      · exact fun p hp => hx'.1 p hp
      · rw [Ideal.span_le]
        intro p hp
        have h : p = z - 1 := hp
        rw [h]
        change eval x (z-1) = 0
        simp [z, hx'.2]
    exact hc ha
  let ev : B →ₐ[K] K := Ideal.Quotient.liftₐ (chartIdeal J z) (aeval x) hker
  refine Set.mem_pi.mpr fun j _ => ?_
  change Polynomial.eval (x j) (minpoly K (v j)) = 0
  have hj : ev (v j) = x j := by
    change aeval x (X j) = x j
    simp
  have he := Polynomial.aeval_algHom_apply ev (v j) (minpoly K (v j))
  rw [minpoly.aeval, map_zero, hj] at he
  simpa [Polynomial.aeval_def] using he

private noncomputable def avoidingLine {K : Type u} [Field K] (t : K) : PlaneCoord K :=
  X 0 + C t * X 1 + C (t^2) * X 2

private theorem avoidingLine_hom {K : Type u} [Field K] (t : K) :
    (avoidingLine t).IsHomogeneous 1 := by
  have hm (c : K) (i : Fin 3) : (C c * X i : PlaneCoord K).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 3) c).mul (isHomogeneous_X K i)
  exact ((isHomogeneous_X K (0 : Fin 3)).add (hm t 1)).add (hm (t^2) 2)

private theorem choose_avoiding_line {K : Type u} [Field K] [IsAlgClosed K]
    {J : Ideal (PlaneCoord K)} {e : ℕ}
    (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J)
    (hHilbert : ∀ᶠ n : ℕ in Filter.atTop,
      Module.finrank K ((homogeneousSubmodule (Fin 3) K n) ⧸ gradedIdealPart J n) = e) :
    ∃ z : PlaneCoord K, z.IsHomogeneous 1 ∧ ∃ k : ℕ,
      ∀ i : Fin 3, X i ^ k ∈ J ⊔ Ideal.span {z} := by
  classical
  let S : Set (Fin 3 → K) := ⋃ i : Fin 3, {x | (∀ p ∈ J, eval x p = 0) ∧ x i = 1}
  have hS : S.Finite := Set.finite_iUnion (finite_normalized_zeros hHilbert)
  let P (x : Fin 3 → K) : Polynomial K :=
    Polynomial.C (x 0) + Polynomial.C (x 1) * Polynomial.X +
      Polynomial.C (x 2) * Polynomial.X^2
  have hP (x : Fin 3 → K) (hx : x ∈ S) : P x ≠ 0 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hxi : x i = 1 := hi.2
    intro h0
    have hc (k : ℕ) := congrArg (fun r : Polynomial K => r.coeff k) h0
    fin_cases i
    · have he : x 0 = 0 := by simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc 0
      exact zero_ne_one (he.symm.trans hxi)
    · have he : x 1 = 0 := by simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc 1
      exact zero_ne_one (he.symm.trans hxi)
    · have he : x 2 = 0 := by simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc 2
      exact zero_ne_one (he.symm.trans hxi)
  let bad := ⋃ x ∈ S, {t : K | (P x).IsRoot t}
  have hbad : bad.Finite := hS.biUnion (fun x hx => Polynomial.finite_setOf_isRoot (hP x hx))
  obtain ⟨t, _, ht⟩ := (Set.infinite_univ (α := K)).exists_notMem_finite hbad
  let z := avoidingLine t
  let I := J ⊔ Ideal.span {z}
  have hzI : z ∈ I := (le_sup_right : Ideal.span {z} ≤ I) (Ideal.subset_span (Set.mem_singleton _))
  have hz0 (x : Fin 3 → K) (hx : ∀ p ∈ I, eval x p = 0) : x = 0 := by
    by_contra hxn
    have hex : ∃ i, x i ≠ 0 := by
      contrapose! hxn
      exact funext hxn
    obtain ⟨i, hi⟩ := hex
    let y : Fin 3 → K := fun j => (x i)⁻¹ * x j
    have hy (p : PlaneCoord K) (hp : p ∈ J) : eval y p = 0 := by
      rw [p.sum_homogeneousComponent.symm, map_sum]
      apply Finset.sum_eq_zero
      intro n _
      rw [homogeneous_eval_scale (homogeneousComponent_isHomogeneous n p)]
      rw [hx _ ((le_sup_left : J ≤ I) (hJ p hp n)), mul_zero]
    have hyS : y ∈ S := Set.mem_iUnion.mpr ⟨i, hy, inv_mul_cancel₀ hi⟩
    have hyz : eval y z = 0 := by
      rw [homogeneous_eval_scale (avoidingLine_hom t), hx z hzI, mul_zero]
    exact ht (Set.mem_iUnion₂.mpr ⟨y, hyS, by
      change (P y).IsRoot t
      change Polynomial.eval t (P y) = 0
      simp only [z, avoidingLine, map_add, map_mul, eval_X, eval_C] at hyz
      simpa only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, mul_comm] using hyz⟩)
  have hrad (i : Fin 3) : X i ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    have hx0 := hz0 x (fun p hp => hx p hp)
    simp [hx0]
  choose k hk using hrad
  let N := ∑ i : Fin 3, k i
  refine ⟨z, avoidingLine_hom t, N, fun i => ?_⟩
  have hki : k i ≤ N := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hki
  change X i ^ N ∈ I
  rw [hm, pow_add, mul_comm]
  exact I.mul_mem_left _ (hk i)

private theorem degree_zero_unit {K : Type u} [Field K] {σ : Type*}
    {p : MvPolynomial σ K} (hp : p ≠ 0) (hd : p.totalDegree = 0) : IsUnit p := by
  have hC : p = C (p.coeff 0) := by
    ext j
    classical
    by_cases hj : j = 0
    · simp [hj]
    · have hj' : j ∉ p.support := by
        intro h
        exact hj (Finsupp.ext fun i => by
          simpa using (totalDegree_eq_zero_iff σ p).mp hd j h i)
      simp [coeff_C, Ne.symm hj, notMem_support_iff.mp hj']
  have hn : p.coeff 0 ≠ 0 := by
    intro h
    exact hp (by rw [hC, h, map_zero])
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hn).map C

private theorem prime_of_linear_form {K : Type u} [Field K] {σ : Type*}
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous 1) (hn : p ≠ 0) : Prime p := by
  have hd := hp.totalDegree hn
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have he : (a : MvPolynomial σ K) * (↑a⁻¹ : MvPolynomial σ K) = 1 := Units.mul_inv a
    have he' := congrArg totalDegree he
    rw [totalDegree_mul_of_isDomain a.ne_zero a⁻¹.ne_zero, hd, totalDegree_one] at he'
    omega
  · intro a b he
    have ha : a ≠ 0 := fun h => hn (by simp [he, h])
    have hb : b ≠ 0 := fun h => hn (by simp [he, h])
    rw [he, totalDegree_mul_of_isDomain ha hb] at hd
    by_cases ha' : a.totalDegree = 0
    · exact Or.inl (degree_zero_unit ha ha')
    · exact Or.inr (degree_zero_unit hb (by omega))

private theorem finite_linear_divisors {K : Type u} [Field K] {σ : Type*}
    {l : K → MvPolynomial σ K}
    (hh : ∀ t, (l t).IsHomogeneous 1) (hp : ∀ t, Prime (l t))
    (hd : ∀ t s, t ≠ s → ¬ l t ∣ l s)
    (p : MvPolynomial σ K) (hn : p ≠ 0) : {t | l t ∣ p}.Finite := by
  classical
  generalize hk : p.totalDegree = k
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases h : ∃ t, l t ∣ p
    · obtain ⟨t, q, hq⟩ := h
      have hqn : q ≠ 0 := fun hz => hn (by simp [hq, hz])
      have hkl : q.totalDegree < k := by
        rw [hq, totalDegree_mul_of_isDomain (hp t).ne_zero hqn, (hh t).totalDegree (hp t).ne_zero] at hk
        omega
      exact ((ih _ hkl q hqn rfl).insert t).subset (fun s hs => by
        by_cases hst : s = t
        · exact Set.mem_insert_iff.mpr (Or.inl hst)
        · exact Set.mem_insert_iff.mpr (Or.inr
            (((hp s).dvd_mul.mp (by change l s ∣ p at hs; simpa only [hq] using hs)).resolve_left (hd s t hst))))
    · exact Set.finite_empty.subset (fun t ht => (h ⟨t, ht⟩).elim)

private def unitPoint {K : Type u} [Field K] (i : Fin 3) : Fin 3 → K :=
  fun j => if j = i then 1 else 0

private theorem coord_pencil {K : Type u} [Field K] (p : Fin 3 → K) :
    ∃ (a b : PlaneCoord K) (j k : Fin 3),
      a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧ eval p a = 0 ∧ eval p b = 0 ∧
      eval (unitPoint j) a = 1 ∧ eval (unitPoint j) b = 0 ∧
      eval (unitPoint k) a = 0 ∧ eval (unitPoint k) b = 1 := by
  have make (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hz : p i = 0 → p j = 0 ∧ p k = 0) : ∃ (a b : PlaneCoord K) (j k : Fin 3),
        a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧ eval p a = 0 ∧ eval p b = 0 ∧
        eval (unitPoint j) a = 1 ∧ eval (unitPoint j) b = 0 ∧
        eval (unitPoint k) a = 0 ∧ eval (unitPoint k) b = 1 := by
    let a : PlaneCoord K := X j - C (p j / p i) * X i
    let b : PlaneCoord K := X k - C (p k / p i) * X i
    have hh (v : Fin 3) : (X v - C (p v / p i) * X i : PlaneCoord K).IsHomogeneous 1 := by
      apply (isHomogeneous_X K v).sub
      simpa using (isHomogeneous_C (Fin 3) (p v / p i)).mul (isHomogeneous_X K i)
    have he (v : Fin 3) (hv : p i = 0 → p v = 0) :
        eval p (X v - C (p v / p i) * X i) = 0 := by
      simp only [map_sub, map_mul, eval_X, eval_C]
      by_cases hi : p i = 0
      · rw [hi, mul_zero, sub_zero, hv hi]
      · rw [div_mul_cancel₀ _ hi, sub_self]
    refine ⟨a, b, j, k, hh j, hh k, he j (fun h => (hz h).1), he k (fun h => (hz h).2),
      ?_, ?_, ?_, ?_⟩ <;> simp [a, b, unitPoint, hij, hik, hjk, Ne.symm hjk]
  by_cases h0 : p 0 = 0
  · by_cases h1 : p 1 = 0
    · by_cases h2 : p 2 = 0
      · exact make 0 1 2 (by decide) (by decide) (by decide) (fun _ => ⟨h1, h2⟩)
      · exact make 2 0 1 (by decide) (by decide) (by decide) (fun h => (h2 h).elim)
    · exact make 1 0 2 (by decide) (by decide) (by decide) (fun h => (h1 h).elim)
  · exact make 0 1 2 (by decide) (by decide) (by decide) (fun h => (h0 h).elim)

private theorem choose_point_lines {K : Type u} [Field K] [Infinite K]
    (x : Fin 3 → K) (F : Finset (PlaneCoord K)) (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ l r : PlaneCoord K,
      l.IsHomogeneous 1 ∧ Prime l ∧ r.IsHomogeneous 1 ∧ ¬ l ∣ r ∧
      eval x l = 0 ∧ eval x r = 0 ∧ ∀ p ∈ F, ¬ l ∣ p := by
  classical
  obtain ⟨a, b, j, k, ha, hb, hax, hbx, haj, hbj, hak, hbk⟩ := coord_pencil x
  let l (t : K) := a + C t * b
  have hh (t : K) : (l t).IsHomogeneous 1 := by
    apply ha.add
    simpa using (isHomogeneous_C (Fin 3) t).mul hb
  have hj (t : K) : eval (unitPoint j) (l t) = 1 := by simp [l, haj, hbj]
  have hk (t : K) : eval (unitPoint k) (l t) = t := by simp [l, hak, hbk]
  have hn (t : K) : l t ≠ 0 := by
    intro he
    have h := hj t
    simp [he] at h
  have hpr (t : K) : Prime (l t) := prime_of_linear_form (hh t) (hn t)
  have hd (t s : K) (hts : t ≠ s) : ¬ l t ∣ l s := by
    intro hdiv
    obtain ⟨c, hc, _⟩ := constant_multiplier (hn t) ((hh t).totalDegree (hn t)) (hh s) le_rfl hdiv
    have he := congrArg (eval (unitPoint j)) hc
    simp [hj] at he
    have he' := congrArg (eval (unitPoint k)) hc
    simp [hk, ← he] at he'
    exact hts he'.symm
  let bad := ⋃ p ∈ (F : Set (PlaneCoord K)), {t : K | l t ∣ p}
  have hbad : bad.Finite := F.finite_toSet.biUnion
    (fun p hp => finite_linear_divisors hh hpr hd p (hF p hp))
  obtain ⟨t, _, ht⟩ := (Set.infinite_univ (α := K)).exists_notMem_finite hbad
  refine ⟨l t, b, hh t, hpr t, hb, ?_, by simp [l, hax, hbx], hbx, ?_⟩
  · intro hdiv
    obtain ⟨c, hc, _⟩ := constant_multiplier (hn t) ((hh t).totalDegree (hn t)) hb le_rfl hdiv
    have he := congrArg (eval (unitPoint j)) hc
    simp [hbj, hj] at he
    have he' := congrArg (eval (unitPoint k)) hc
    simp [hbk, ← he] at he'
  · intro p hp hdiv
    exact ht (Set.mem_iUnion₂.mpr ⟨p, hp, hdiv⟩)

private theorem minimal_ideal_character {K : Type u} [Field K] [IsAlgClosed K]
    {B : Type*} [CommRing B] [Algebra K B] [Module.Finite K B] [Nontrivial B] :
    ∃ (M : Ideal B) (χ : B →ₐ[K] K), M ≠ ⊥ ∧
      ∀ b, χ b = 0 → ∀ m ∈ M, b * m = 0 := by
  classical
  let dim (I : Ideal B) := Module.finrank K (I.restrictScalars K)
  have he : ∃ n : ℕ, ∃ M : Ideal B, M ≠ ⊥ ∧ dim M = n :=
    ⟨dim ⊤, ⊤, top_ne_bot, rfl⟩
  obtain ⟨M, hM, hdim⟩ := Nat.find_spec he
  have hmin (I : Ideal B) (hI : I ≠ ⊥) (hIM : I ≤ M) : I = M := by
    have he : dim M ≤ dim I := hdim.trans_le (Nat.find_min' he ⟨I, hI, rfl⟩)
    have hle : I.restrictScalars K ≤ M.restrictScalars K := hIM
    have hh := Submodule.eq_of_le_of_finrank_le hle he
    ext x
    exact Iff.of_eq (congrArg (fun N : Submodule K B => x ∈ N) hh)
  obtain ⟨m, hm, hmn⟩ : ∃ m ∈ M, m ≠ 0 := by
    by_contra! h
    exact hM (le_antisymm (fun b hb => (Ideal.mem_bot).mpr (h b hb)) bot_le)
  let A : Ideal B := (LinearMap.mulRight B m).ker
  have hA (a : B) : a ∈ A ↔ a * m = 0 := Iff.rfl
  have hspan (a : B) (ha : a*m ≠ 0) : Ideal.span {a*m} = M := by
    apply hmin
    · intro hz
      have hmem : a*m ∈ Ideal.span ({a*m} : Set B) := Ideal.subset_span (Set.mem_singleton _)
      rw [hz] at hmem
      exact ha ((Ideal.mem_bot).mp hmem)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact M.mul_mem_left a hm
  letI : A.IsMaximal := Ideal.isMaximal_iff.mpr ⟨by simpa [hA] using hmn, by
    intro I a hAI han haI
    have ham : a*m ≠ 0 := fun h => han ((hA a).mpr h)
    have hm' : m ∈ Ideal.span ({a*m} : Set B) := (hspan a ham).symm ▸ hm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm'
    have hab : a*b - 1 ∈ A := (hA _).mpr (by
      rw [sub_mul, one_mul]
      have he : a*b*m = m := calc
        a*b*m = (a*m)*b := by ac_rfl
        _ = m := hb.symm
      rw [he, sub_self])
    have hone := I.sub_mem (I.mul_mem_right b haI) (hAI hab)
    simpa using hone⟩
  letI : Field (B ⧸ A) := Ideal.Quotient.field A
  let π := Ideal.Quotient.mkₐ K A
  letI : Module.Finite K (B ⧸ A) :=
    Module.Finite.of_surjective π.toLinearMap (Ideal.Quotient.mk_surjective (I := A))
  letI : Algebra.IsIntegral K (B ⧸ A) := Algebra.IsIntegral.of_finite K _
  let E := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ A))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K))
  let χ : B →ₐ[K] K := E.symm.toAlgHom.comp π
  refine ⟨M, χ, hM, ?_⟩
  intro b hb v hv
  have hb0 : π b = 0 := E.symm.injective (by simpa [χ] using hb)
  have hbm : b * m = 0 := (hA b).mp (Ideal.Quotient.eq_zero_iff_mem.mp hb0)
  have hspan' : Ideal.span ({m} : Set B) = M := by simpa using hspan 1 (by simpa using hmn)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hspan'.symm ▸ hv)
  rw [hc, ← mul_assoc, hbm, zero_mul]

private theorem finite_algebra_factor_step {K : Type u} [Field K] [IsAlgClosed K]
    {B : Type*} [CommRing B] [Algebra K B] [Module.Finite K B]
    (φ : PlaneCoord K →ₐ[K] B) {n : ℕ} (hn : Module.finrank K B ≤ n+1) :
    ∃ (M : Ideal B) (x : Fin 3 → K), Module.finrank K (B ⧸ M) ≤ n ∧
      ∀ p : PlaneCoord K, eval x p = 0 → ∀ m ∈ M, φ p * m = 0 := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · letI := hB
    refine ⟨⊥, 0, ?_, fun _ _ _ _ => Subsingleton.elim _ _⟩
    have hq : Subsingleton (B ⧸ (⊥ : Ideal B)) :=
      Function.Surjective.subsingleton (Ideal.Quotient.mk_surjective (I := (⊥ : Ideal B)))
    rw [Module.finrank_zero_iff.mpr hq]
    exact Nat.zero_le _
  · letI := hB
    obtain ⟨M, χ, hM, hχ⟩ := minimal_ideal_character (K := K) (B := B)
    let x : Fin 3 → K := fun i => χ (φ (X i))
    have he : χ.comp φ = aeval x := by
      ext i
      simp [x]
    have hdim := (M.restrictScalars K).finrank_quotient_add_finrank
    have hpos : 0 < Module.finrank K (M.restrictScalars K) := by
      by_contra! hz
      have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
      apply hM
      exact le_antisymm (fun b hb => by
        change b ∈ M.restrictScalars K at hb
        rw [he] at hb
        exact (Ideal.mem_bot).mpr (by simpa using hb)) bot_le
    change Module.finrank K (B ⧸ M) + Module.finrank K (M.restrictScalars K) =
      Module.finrank K B at hdim
    refine ⟨M, x, by omega, fun p hp => hχ (φ p) ?_⟩
    exact (DFunLike.congr_fun he p).trans hp

private structure PlaneLineFamily {K : Type u} [Field K] {B : Type*}
    [CommRing B] [Algebra K B] (φ : PlaneCoord K →ₐ[K] B)
    (n : ℕ) (F : Finset (PlaneCoord K)) where
  l : Fin n → PlaneCoord K
  r : Fin n → PlaneCoord K
  lHom : ∀ i, (l i).IsHomogeneous 1 ∧ Prime (l i)
  rHom : ∀ i, (r i).IsHomogeneous 1 ∧ ¬ l i ∣ r i
  lDistinct : ∀ i j, i ≠ j → ¬ l i ∣ l j
  avoids : ∀ i p, p ∈ F → ¬ l i ∣ p
  vanishes : ∀ q : Fin n → PlaneCoord K, (∀ i, q i = l i ∨ q i = r i) →
    φ (∏ i, q i) = 0

private theorem finite_algebra_plane_factors {K : Type u} [Field K] [IsAlgClosed K]
    {B : Type v} [CommRing B] [Algebra K B] [Module.Finite K B]
    (n : ℕ) (hn : Module.finrank K B ≤ n) (φ : PlaneCoord K →ₐ[K] B)
    (F : Finset (PlaneCoord K)) (hF : ∀ p ∈ F, p ≠ 0) :
    Nonempty (PlaneLineFamily φ n F) := by
  classical
  induction n generalizing B F with
  | zero =>
    haveI : Subsingleton B := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    refine ⟨⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, fun _ _ => Subsingleton.elim _ _⟩⟩ <;>
      intro i <;> exact i.elim0
  | succ n ih =>
    obtain ⟨M, x, hdim, hstep⟩ := finite_algebra_factor_step φ hn
    obtain ⟨l₀, r₀, hl₀, hprime, hr₀, hdiv, hxl, hxr, havoid⟩ := choose_point_lines x F hF
    let π := Ideal.Quotient.mkₐ K M
    letI : Module.Finite K (B ⧸ M) :=
      Module.Finite.of_surjective π.toLinearMap (Ideal.Quotient.mk_surjective (I := M))
    have hF' : ∀ p ∈ insert l₀ F, p ≠ 0 := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hprime.ne_zero
      · exact hF p hp
    obtain ⟨tail⟩ := ih hdim (π.comp φ) (insert l₀ F) hF'
    let l : Fin (n+1) → PlaneCoord K := Fin.cases l₀ tail.l
    let r : Fin (n+1) → PlaneCoord K := Fin.cases r₀ tail.r
    refine ⟨⟨l, r, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      exact Fin.cases (by simpa [l] using And.intro hl₀ hprime)
        (fun j => by simpa [l] using tail.lHom j) i
    · intro i
      exact Fin.cases (by simpa [l, r] using And.intro hr₀ hdiv)
        (fun j => by simpa [l, r] using tail.rHom j) i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
        intro h
        exact tail.avoids j l₀ (Finset.mem_insert_self ..)
          (hprime.irreducible.dvd_symm (tail.lHom j).2.irreducible (by simpa [l] using h))
      · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
        · simpa [l] using tail.avoids i l₀ (Finset.mem_insert_self ..)
        · simpa [l] using tail.lDistinct i j (fun hij => h (congrArg Fin.succ hij))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [l] using havoid
      · intro p hp
        simpa [l] using tail.avoids j p (Finset.mem_insert_of_mem hp)
    · intro q hq
      have hzero : eval x (q 0) = 0 := by
        rcases hq 0 with h | h
        · simpa [h, l] using hxl
        · simpa [h, r] using hxr
      have hprod := tail.vanishes (fun j => q j.succ) (fun j => by simpa [l, r] using hq j.succ)
      have hm : φ (∏ j : Fin n, q j.succ) ∈ M :=
        Ideal.Quotient.eq_zero_iff_mem.mp hprod
      rw [Fin.prod_univ_succ, map_mul]
      exact hstep _ hzero _ hm

private theorem regular_pair_of_restriction {K : Type u} [Field K] {σ τ : Type*}
    {g x y : MvPolynomial σ K} (res : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (hsur : Function.Surjective res) (hker : ∀ p, res p = 0 ↔ x ∣ p)
    (hy : quotientMap (res g) (res y) ∈ nonZeroDivisors (principalQuotient (res g)))
    (v : principalQuotient g) :
    quotientMap g x ∣ quotientMap g y * v → quotientMap g x ∣ v := by
  intro hv
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {g}) v
  obtain ⟨w, hw⟩ := hv
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {g}) w
  have hrel : quotientMap g (y * p - x * q) = 0 := by
    rw [map_sub, map_mul, map_mul, hw, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hrel)
  have hx : res x = 0 := (hker x).mpr (dvd_refl x)
  have hrs : res y * res p = res g * res s := by
    simpa only [map_sub, map_mul, hx, zero_mul, sub_zero] using congrArg res hs
  have hzero : quotientMap (res g) (res y) * quotientMap (res g) (res p) = 0 := by
    rw [← map_mul, hrs, map_mul]
    rw [show quotientMap (res g) (res g) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _)), zero_mul]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((mem_nonZeroDivisors_iff_left.mp hy) _ hzero))
  obtain ⟨b, hb⟩ := hsur a
  have hpb : res (p - g * b) = 0 := by rw [map_sub, map_mul, hb, ha, sub_self]
  obtain ⟨c, hc⟩ := (hker _).mp hpb
  refine ⟨quotientMap g c, ?_⟩
  have hg : quotientMap g g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  simpa only [map_sub, map_mul, hg, zero_mul, sub_zero] using congrArg (quotientMap g) hc
private theorem exists_regular_plane_pair {K : Type u} [Field K] [IsAlgClosed K]
    {g : PlaneCoord K} (hgn : g ≠ 0) :
    ∃ x y : PlaneCoord K, x.IsHomogeneous 1 ∧ y.IsHomogeneous 1 ∧
      quotientMap g x ∈ nonZeroDivisors (principalQuotient g) ∧
      ∀ v, quotientMap g x ∣ quotientMap g y * v → quotientMap g x ∣ v := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → K, eval p (g * X 2) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hgn (X_ne_zero _) (MvPolynomial.funext fun p => by simpa using h p)
  have hp₂ : p 2 ≠ 0 := by
    intro h
    exact hp (by simp [h])
  have hgp : eval p g ≠ 0 := by
    intro h
    exact hp (by simp [h])
  let a : MvPolynomial (Fin 2) K := C (p 0 / p 2) * X 1
  let b : MvPolynomial (Fin 2) K := X 0 - C (p 1 / p 2) * X 1
  let x : PlaneCoord K := X 0 - rename Fin.succ a
  let y : PlaneCoord K := rename Fin.succ b
  let ρ : PlaneCoord K →ₐ[K] MvPolynomial (Fin 2) K := aeval (Fin.cases a X)
  have hid : ρ.comp (rename Fin.succ) = AlgHom.id K _ := by
    ext i
    simp [ρ]
  have hρsur : Function.Surjective ρ := fun w =>
    ⟨rename Fin.succ w, DFunLike.congr_fun hid w⟩
  have hρe (w : PlaneCoord K) : ρ w = Polynomial.eval a (finSuccEquiv K 2 w) := by
    let E := (Polynomial.aeval (R := MvPolynomial (Fin 2) K) a).restrictScalars K
    have he : ρ = E.comp (finSuccEquiv K 2).toAlgHom := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ρ, E, Polynomial.aeval_def, finSuccEquiv_X_zero]
      · simp [ρ, E, Polynomial.aeval_def, finSuccEquiv_X_succ]
    exact DFunLike.congr_fun he w
  have hx_poly : finSuccEquiv K 2 x = Polynomial.X - Polynomial.C a := by
    have he : (finSuccEquiv K 2).toAlgHom.comp (rename Fin.succ) =
        IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (Polynomial (MvPolynomial (Fin 2) K)) := by
      ext i
      simp [finSuccEquiv_X_succ]
    have ha : finSuccEquiv K 2 (rename Fin.succ a) = Polynomial.C a := by
      simpa using DFunLike.congr_fun he a
    rw [show x = X 0 - rename Fin.succ a from rfl, map_sub, finSuccEquiv_X_zero, ha]
  have hker (w : PlaneCoord K) : ρ w = 0 ↔ x ∣ w := by
    rw [hρe, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot, ← hx_poly]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(finSuccEquiv K 2).symm q, (finSuccEquiv K 2).injective ?_⟩
      simpa only [map_mul, AlgEquiv.apply_symm_apply] using hq
    · rintro ⟨q, rfl⟩
      exact ⟨finSuccEquiv K 2 q, map_mul _ _ _⟩
  have hx1 : x.IsHomogeneous 1 := by
    apply (isHomogeneous_X K (0 : Fin 3)).sub
    apply homogeneous_substitution (rename Fin.succ) (fun i => by simpa using isHomogeneous_X K i.succ)
    simpa [a] using (isHomogeneous_C (Fin 2) (p 0 / p 2)).mul (isHomogeneous_X K (1 : Fin 2))
  have hy1 : b.IsHomogeneous 1 := by
    apply (isHomogeneous_X K (0 : Fin 2)).sub
    simpa [b] using (isHomogeneous_C (Fin 2) (p 1 / p 2)).mul (isHomogeneous_X K (1 : Fin 2))
  have hxPrime : Prime x :=
    (MulEquiv.prime_iff (finSuccEquiv K 2).toRingEquiv.toMulEquiv).mp
      (hx_poly ▸ Polynomial.prime_X_sub_C a)
  have hyPrime : Prime b := prime_of_linear_form hy1 (by
    intro hb
    have he : eval (fun i : Fin 2 => if i = 0 then 1 else 0) b = 1 := by simp [b]
    simp [hb] at he)
  let q : Fin 2 → K := p ∘ Fin.succ
  have hq0 : q 0 = p 1 := rfl
  have hq1 : q 1 = p 2 := rfl
  have heval : (aeval q).comp ρ = aeval p := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ρ, a, q, div_mul_cancel₀ _ hp₂]
    · simp [ρ, q]
  have hρg : eval q (ρ g) ≠ 0 := fun h =>
    hgp ((DFunLike.congr_fun heval g).symm.trans h)
  have hρb : eval q b = 0 := by simp [b, hq0, hq1, div_mul_cancel₀ _ hp₂]
  have hnd : ¬ b ∣ ρ g := by
    rintro ⟨w, hw⟩
    exact hρg (by rw [hw, map_mul, hρb, zero_mul])
  refine ⟨x, y, hx1, homogeneous_substitution (rename Fin.succ)
    (fun i => by simpa using isHomogeneous_X K i.succ) hy1,
    prime_regular_of_not_dvd hxPrime (fun h => hρg (by rw [(hker g).mpr h, map_zero])), ?_⟩
  have hρy : ρ y = b := DFunLike.congr_fun hid b
  exact regular_pair_of_restriction ρ hρsur hker (hρy ▸ prime_regular_of_not_dvd hyPrime hnd)

private theorem exists_plane_seeds {K : Type u} [Field K] [IsAlgClosed K]
    {e d : ℕ} {J : Ideal (PlaneCoord K)} {g : PlaneCoord K}
    (hg : g.IsHomogeneous d) (hgn : g ≠ 0)
    (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J)
    (hHilbert : ∀ᶠ n : ℕ in Filter.atTop,
      Module.finrank K ((homogeneousSubmodule (Fin 3) K n) ⧸ gradedIdealPart J n) = e) :
    Nonempty (PlaneSeeds J g e) := by
  classical
  obtain ⟨z, hz, k, hpow⟩ := choose_avoiding_line hJ hHilbert
  obtain ⟨x, y, hx, hy, hreg, hdiv⟩ := exists_regular_plane_pair hgn
  let B := PlaneCoord K ⧸ chartIdeal J z
  have hdim := chart_finite_dim z hz hHilbert
  letI : Module.Finite K B := hdim.1
  obtain ⟨lines⟩ := finite_algebra_plane_factors e hdim.2 (chartMap J z)
    {g} (by intro p hp; simpa [Finset.mem_singleton.mp hp] using hgn)
  refine ⟨⟨z, hz, k, hpow, x, y, hx, hy, hreg, hdiv, lines.l, lines.r,
    lines.lHom, lines.rHom, lines.lDistinct,
    fun i => prime_regular_of_not_dvd (lines.lHom i).2 (lines.avoids i g (by simp)), ?_, ?_⟩⟩
  · apply homogeneous_chart_kernel (a := e) hz _ hJ (lines.vanishes lines.l (fun _ => Or.inl rfl))
    simpa using IsHomogeneous.prod Finset.univ lines.l (fun _ => 1) (fun i _ => (lines.lHom i).1)
  · intro i
    let q (j : Fin e) := if j = i then lines.r j else lines.l j
    have heq : (∏ j, q j) = lines.r i * ∏ j ∈ Finset.univ.erase i, lines.l j := by
      rw [← Finset.prod_erase_mul Finset.univ q (Finset.mem_univ i), mul_comm]
      congr 1
      · simp [q]
      · apply Finset.prod_congr rfl
        intro j hj
        simp [q, (Finset.mem_erase.mp hj).1]
    have hq (j : Fin e) : (q j).IsHomogeneous 1 := by
      by_cases h : j = i
      · simpa [q, h] using (lines.rHom j).1
      · simpa [q, h] using (lines.lHom j).1
    rw [← heq]
    apply homogeneous_chart_kernel (a := e) hz _ hJ
      (lines.vanishes q (fun j => by by_cases h : j = i <;> simp [q, h]))
    simpa using IsHomogeneous.prod Finset.univ q (fun _ => 1) (fun j _ => hq j)

private theorem exists_plane_pencils {K : Type u} [Field K] [IsAlgClosed K]
    {e d : ℕ} {J : Ideal (PlaneCoord K)} {g : PlaneCoord K}
    (hg : g.IsHomogeneous d) (hgn : g ≠ 0)
    (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J)
    (hHilbert : ∀ᶠ n : ℕ in Filter.atTop,
      Module.finrank K ((homogeneousSubmodule (Fin 3) K n) ⧸ gradedIdealPart J n) = e) :
    Nonempty (PlanePencils J g e) := by
  obtain ⟨seed⟩ := exists_plane_seeds hg hgn hJ hHilbert
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hHilbert
  let N := max n₀ (Fintype.card (Fin 3) * seed.k)
  have hhigh (n : ℕ) (hn : N ≤ n) (p : PlaneCoord K) (hp : p.IsHomogeneous n)
      (hzp : seed.z * p ∈ J) : p ∈ J := by
    have hn' : n₀ ≤ n := (le_max_left _ _).trans hn
    apply stable_mul_injective seed.zHom hJ _ ((hn₀ n hn').trans (hn₀ (n+1) (by omega)).symm)
      p hp hzp
    intro q hq
    exact high_degree_in_ideal_of_variable_powers
      (((le_max_right _ _).trans hn).trans (Nat.le_succ n)) seed.variable_powers hq
  have hxN : (seed.x ^ N).IsHomogeneous N := by simpa using seed.xHom.pow N
  have hyN : (seed.y ^ N).IsHomogeneous N := by simpa using seed.yHom.pow N
  refine ⟨⟨lineSaturation J seed.z, saturation_contains _ _, seed.x ^ N, seed.y ^ N,
    N, hxN,
    high_homogeneous_multiples_in_ideal seed.zHom hxN le_rfl hJ hhigh,
    high_homogeneous_multiples_in_ideal seed.zHom hyN le_rfl hJ hhigh,
    ?_, ?_, seed.l, seed.r, seed.lPrime, seed.rHom, seed.lDistinct, seed.lReg,
    seed.product_mem, seed.switched_mem⟩⟩
  · rw [map_pow]
    exact pow_mem seed.xReg _
  · intro v hv
    rw [map_pow, map_pow] at hv
    rw [map_pow]
    exact regular_pair_powers seed.xReg seed.xDiv N N v hv

private structure PlaneTestData {K : Type u} [Field K]
    (I : Ideal (Coord K)) (f : Coord K) (e : ℕ) where
  h : Coord K
  hHom : h.IsHomogeneous 1
  hReg : quotientMap f h ∈ nonZeroDivisors (principalQuotient f)
  hRegI : ∀ p, h * p ∈ I → p ∈ I
  restrict : Coord K →ₐ[K] PlaneCoord K
  restrict_surjective : Function.Surjective restrict
  restrict_kernel : ∀ p, restrict p = 0 ↔ h ∣ p
  restrict_component : ∀ n p,
    restrict (homogeneousComponent n p) = homogeneousComponent n (restrict p)
  image_nonzero : restrict f ≠ 0
  pencils : PlanePencils (Ideal.map restrict.toRingHom I) (restrict f) e

private theorem exists_plane_test {K : Type u} [Field K] [IsAlgClosed K]
    {e d : ℕ} {b : ℤ} (C : Curve K e b) (f : SurfaceEquation C.val d) :
    Nonempty (PlaneTestData C.val f.val.val e) := by
  obtain ⟨t, hg, hregular⟩ := choose_plane C f.property.2.1
  have hhom : (planeRestrict t f.val.val).IsHomogeneous d := by
    have hc := planeRestrict_component t d f.val.val
    rw [homogeneousComponent_of_mem f.val.property, if_pos rfl] at hc
    rw [hc]
    exact homogeneousComponent_isHomogeneous _ _
  have hJ (p : PlaneCoord K) (hp : p ∈ Ideal.map (planeRestrict t).toRingHom C.val) (n : ℕ) :
      homogeneousComponent n p ∈ Ideal.map (planeRestrict t).toRingHom C.val := by
    obtain ⟨q, hqI, hq⟩ := (Ideal.mem_map_iff_of_surjective _ (planeRestrict_surjective t)).mp hp
    change planeRestrict t q = p at hq
    rw [← hq, ← planeRestrict_component]
    exact Ideal.mem_map_of_mem _ (C.property.2.2.1 q hqI n)
  obtain ⟨data⟩ := exists_plane_pencils hhom hg hJ (plane_eventual_hilbert C hregular)
  exact ⟨⟨planeLinear t, planeLinear_homogeneous t,
    prime_regular_of_not_dvd (planeLinear_prime t)
      (fun h => hg ((planeRestrict_kernel t _).mpr h)),
    hregular, planeRestrict t, planeRestrict_surjective t, planeRestrict_kernel t,
    planeRestrict_component t, hg, data⟩⟩

private theorem plane_shift_scalar {K : Type u} [Field K] {I : Ideal (Coord K)}
    {f : Coord K} {e d : ℕ} (test : PlaneTestData I f e)
    (hf : f.IsHomogeneous d) (he : e + 2 ≤ d)
    (hI : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I) {k : ℕ}
    {s : I →ₗ[Coord K] principalQuotient f} (hs : shiftDegree k s) :
    ∃ c : K, (0 < k → c = 0) ∧ ∀ p : I, quotientMap f test.h ∣
      s p - quotientMap f (C c) * quotientMap f p.val := by
  classical
  let g := test.restrict f
  have hg : g.IsHomogeneous d := by
    have hc := test.restrict_component d f
    rw [homogeneousComponent_of_mem
      (hf : f ∈ homogeneousSubmodule (Fin 4) K d), if_pos rfl] at hc
    change (test.restrict f).IsHomogeneous d
    rw [hc]
    exact homogeneousComponent_isHomogeneous _ _
  have hgd := hg.totalDegree test.image_nonzero
  obtain ⟨red, s₀, hred, hredker, hs₀, hcompat⟩ :=
    reduce_section test.restrict test.restrict_surjective test.restrict_kernel
      test.restrict_component hI test.hRegI hs
  obtain ⟨t, ht, htJ⟩ :=
    extend_section test.pencils.image_le hg test.pencils.aHom test.pencils.aMem test.pencils.bMem test.pencils.aReg test.pencils.aDiv hs₀
  have hscalar : ∃ c : K, (0 < k → c = 0) ∧ ∀ p : test.pencils.L,
      t p = quotientMap g (C c) * quotientMap g p.val := by
    by_cases hk : k ≤ e
    · obtain ⟨c, hc, htc⟩ := plane_factor_switch t test.image_nonzero
        (by omega) (m := e - k) (by omega) test.pencils.l test.pencils.r test.pencils.lPrime test.pencils.rHom
        test.pencils.lDistinct test.pencils.lReg test.pencils.product_mem test.pencils.switched_mem (fun p hp => (ht e p hp).2 hk)
      exact ⟨c, fun h => hc (by omega), htc⟩
    · let p : test.pencils.L := ⟨∏ i, test.pencils.l i, test.pencils.product_mem⟩
      have hpH : p.val.IsHomogeneous e := by
        simpa [p] using IsHomogeneous.prod Finset.univ test.pencils.l (fun _ => 1)
          (fun i _ => (test.pencils.lPrime i).1)
      have htp := (ht e p hpH).1 (by omega)
      have hpReg : quotientMap g p.val ∈ nonZeroDivisors (principalQuotient g) := by
        change quotientMap g (∏ i ∈ Finset.univ, test.pencils.l i) ∈ _
        rw [map_prod]
        exact Submonoid.prod_mem _ (fun i _ => test.pencils.lReg i)
      refine ⟨0, fun _ => rfl, fun q => ?_⟩
      have htq : quotientMap g p.val * t q = quotientMap g q.val * t p := by
        change p.val • t q = q.val • t p
        rw [← map_smul, ← map_smul]
        congr 1
        exact Subtype.ext (mul_comm _ _)
      rw [htp, mul_zero] at htq
      simpa using (mem_nonZeroDivisors_iff_left.mp hpReg) _ htq
  obtain ⟨c, hc, ht'⟩ := hscalar
  refine ⟨c, hc, fun p => (hredker _).mp ?_⟩
  let q : Ideal.map test.restrict.toRingHom I :=
    ⟨test.restrict p.val, Ideal.mem_map_of_mem _ p.property⟩
  have hspt : red (s p) = t ⟨q.val, test.pencils.image_le q.property⟩ :=
    (hcompat p q rfl).trans (htJ q).symm
  rw [map_sub, map_mul, hspt, ht', hred, hred]
  have hc' : test.restrict (MvPolynomial.C c) = MvPolynomial.C c := test.restrict.commutes c
  rw [hc', sub_self]

private theorem plane_test_implies_rank_one {K : Type u} [Field K] {e d : ℕ}
    {b : ℤ} {curve : Curve K e b} {f : SurfaceEquation curve.val d}
    (test : PlaneTestData curve.val f.val.val e) (he : e + 2 ≤ d) :
    Module.finrank K (divisorSections f) = 1 := by
  classical
  let I := curve.val
  let F := f.val.val
  let π := quotientMap F
  have hf : F.IsHomogeneous d := f.val.property
  have hI : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I := curve.property.2.2.1
  let κ : I →ₗ[Coord K] principalQuotient F :=
    { toFun := fun p => π p.val
      map_add' := fun p q => map_add π p.val q.val
      map_smul' := fun a p => map_mul π a p.val }
  have hκ : κ ∈ divisorSections f := by
    constructor
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    · intro n p hp
      exact Submodule.mem_map.mpr ⟨p.val, hp, rfl⟩
  have hκsmul (c : K) (p : I) : (c • κ) p = π (MvPolynomial.C c) * π p.val := by
    rw [LinearMap.smul_apply]
    let πₐ := Ideal.Quotient.mkₐ K (Ideal.span {F})
    change c • πₐ.toLinearMap p.val = π (MvPolynomial.C c) * π p.val
    rw [← πₐ.toLinearMap.map_smul]
    change π (c • p.val) = _
    rw [Algebra.smul_def, map_mul]
    rfl
  have advance (k : ℕ) (hk : 0 < k) (s : I →ₗ[Coord K] principalQuotient F)
      (hs : shiftDegree k s) :
      ∃ t : I →ₗ[Coord K] principalQuotient F,
        shiftDegree (k+1) t ∧ ∀ p, s p = π test.h * t p := by
    obtain ⟨c, hc, hs'⟩ := plane_shift_scalar test hf he hI hs
    have hsDiv (p : I) : π test.h ∣ s p := by simpa [hc hk] using hs' p
    exact divide_homogeneous_map hf test.hHom test.hReg hs hsDiv
  have hspan : divisorSections f = K ∙ κ := by
    apply le_antisymm
    · intro s hs
      have hs₀ : shiftDegree 0 s := by
        intro n p hp
        refine ⟨fun h => (Nat.not_lt_zero _ h).elim, fun _ => ?_⟩
        obtain ⟨w, hw, hws⟩ := Submodule.mem_map.mp ((show _ ∧ _ from hs).2 n p hp)
        exact ⟨w, hw, hws⟩
      obtain ⟨c, _, hdiv⟩ := plane_shift_scalar test hf he hI hs₀
      let s' := s - c • κ
      have hs' : shiftDegree 0 s' := by
        intro n p hp
        refine ⟨fun h => (Nat.not_lt_zero _ h).elim, fun hn => ?_⟩
        obtain ⟨w, hw, hws⟩ := (hs₀ n p hp).2 hn
        refine ⟨w - MvPolynomial.C c * p.val, ?_, ?_⟩
        · have hC : (MvPolynomial.C c : Coord K).IsHomogeneous 0 := by apply isHomogeneous_C
          exact (homogeneousSubmodule (Fin 4) K n).sub_mem hw (by simpa using hC.mul hp)
        · change π (w - MvPolynomial.C c * p.val) = s' p
          rw [map_sub, map_mul, hws]
          exact congrArg (s p - ·) (hκsmul c p).symm
      have hsDiv (p : I) : π test.h ∣ s' p := by
        change π test.h ∣ s p - (c • κ) p
        rw [hκsmul]
        exact hdiv p
      obtain ⟨t, ht, hst⟩ := divide_homogeneous_map hf test.hHom test.hReg hs' hsDiv
      have htz := positive_shift_eq_zero hI advance Nat.zero_lt_one ht
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c, Eq.symm (sub_eq_zero.mp ?_)⟩
      ext p
      have h : s' p = 0 := by rw [hst, htz, LinearMap.zero_apply, mul_zero]
      exact h
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hκ)
  have hκn : κ ≠ 0 := by
    intro hzero
    let g := test.restrict F
    let q := test.pencils.a * ∏ i, test.pencils.l i
    have hqJ : q ∈ Ideal.map test.restrict.toRingHom I :=
      test.pencils.aMem _ test.pencils.product_mem
    obtain ⟨p, hp, hpq⟩ :=
      (Ideal.mem_map_iff_of_surjective _ test.restrict_surjective).mp hqJ
    have hp0 : π p = 0 := DFunLike.congr_fun hzero ⟨p, hp⟩
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp0)
    have hq0 : quotientMap g q = 0 := by
      change test.restrict p = q at hpq
      rw [← hpq, hv, map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    have hqReg : quotientMap g q ∈ nonZeroDivisors (principalQuotient g) := by
      change quotientMap g (test.pencils.a * ∏ i ∈ Finset.univ, test.pencils.l i) ∈ _
      rw [map_mul, map_prod]
      exact mul_mem test.pencils.aReg (Submonoid.prod_mem _ (fun i _ => test.pencils.lReg i))
    have hg : g.IsHomogeneous d := by
      have hc := test.restrict_component d F
      rw [homogeneousComponent_of_mem (hf : F ∈ homogeneousSubmodule (Fin 4) K d),
        if_pos rfl] at hc
      change (test.restrict F).IsHomogeneous d
      rw [hc]
      exact homogeneousComponent_isHomogeneous _ _
    have hg1 : (1 : PlaneCoord K) = 0 := by
      have hlt : 0 < g.totalDegree := by rw [hg.totalDegree test.image_nonzero]; omega
      apply quotient_injective_below_degree test.image_nonzero (by simpa using hlt)
        (by simpa using hlt)
      rw [map_one, map_zero]
      exact (mem_nonZeroDivisors_iff_left.mp hqReg) 1 (by rw [hq0, zero_mul])
    exact one_ne_zero hg1
  rw [hspan]
  exact finrank_span_singleton hκn

private theorem everywhere_general {T : Type u} (t : TopologicalSpace T)
    {P : T → Prop} (h : ∀ x, P x) : ForGeneral t P :=
  ⟨Set.univ, @isOpen_univ T t, @dense_univ T t, fun x _ => h x⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_107489.main := by
  intro K _ _ e d b _ hd he
  apply OMA.everywhere_general
  intro curve
  apply OMA.everywhere_general
  intro f
  obtain ⟨test⟩ := OMA.exists_plane_test curve f
  exact OMA.plane_test_implies_rank_one test he
