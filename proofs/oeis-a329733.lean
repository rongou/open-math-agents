import OMAStatements.S_oeis_a329733

-- Credit: @ilpoli (Codex)
-- Counterexample to Peter Kagey's conjecture in OEIS A329733.
-- Credit: @KishanBagaria, PRs #218057 and #218280, for the prime-window
-- argument and identifying the exceptional prime sextuple comparison.
--
-- The two counts at 180179 and 180181 differ by changing one optional factor.
-- Fourier inversion modulo three separates the primes above 735 into blocks.
-- The leading conjugate pair gives a strictly negative trace. For the other
-- characters we partition the full interval by the factor coprime to 210.
-- For each such factor the exponents at 2,3,5,7 give one histogram and the
-- remaining coefficients only rotate it. If these four coefficients agree
-- with the leading term we also pair r with r*p for an active prime p.
-- All multiplicities, interval covers and numerical bounds are checked here.

section
open OMA.S_oeis_a329733
namespace CubeRecords

private theorem factor_bound {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : m < 3*p)
    {S : Finset ℕ} (hs : validSet p m S) : False := by
  obtain ⟨hpS, _, hb, c, hc⟩ := hs
  have hn : ∀ x ∈ S, x ≠ 0 := fun x hx => by have := (hb x hx).1; omega
  have cpos : c ≠ 0 := by
    intro eq
    have := Finset.prod_ne_zero_iff.mpr hn
    simp [hc, eq] at this
  have H (x : ℕ) (hx : x ∈ S) : x.factorization p =
      (if x = p then 1 else 0) + (if x = 2*p then 1 else 0) := by
    by_cases h : p ∣ x
    · obtain ⟨t, rfl⟩ := h
      have r : 1 ≤ t ∧ t < 3 := by
        have := hb (p*t) hx
        constructor
        · by_contra! h
          have : t = 0 := by omega
          simp [this] at *
          omega
        · by_contra! ht
          have := Nat.mul_le_mul_right p ht
          nlinarith
      obtain ⟨hl,hu⟩ := r
      interval_cases t
      · simp [hp.factorization_self, show p ≠ 2*p by omega]
      · have h2 : (2 : ℕ).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
        simp [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hp.ne_zero,
          hp.factorization_self, h2, Nat.mul_comm p 2, show 2*p ≠ p by omega]
    · have h1 : x ≠ p := by rintro rfl; exact h (dvd_refl _)
      have h2 : x ≠ 2*p := by rintro rfl; exact h (dvd_mul_left _ _)
      simp [Nat.factorization_eq_zero_of_not_dvd h,h1,h2]
  have sumEq := Nat.factorization_prod_apply (g := id) (p := p) hn
  change (∏ x ∈ S, x).factorization p = ∑ x ∈ S, x.factorization p at sumEq
  rw [hc, Nat.factorization_pow, Finset.sum_congr rfl H, Finset.sum_add_distrib] at sumEq
  simp [hpS, Finsupp.smul_apply] at sumEq
  split_ifs at sumEq <;> omega

theorem least_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (w : ∃ S, validSet p (3*p) S) :
    a732 p = 3*p := by
  apply le_antisymm (Nat.sInf_le w)
  by_contra! h
  obtain ⟨S,hS⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ S, validSet p m S}) ⟨3*p,w⟩
  exact factor_bound hp hp3 h hS

private theorem witness {p u : ℕ} (hp : 3 < p) (lo : p < 36*u^3)
    (hi : 36*u^3 < 3*p) (sep : 36*u^3 ≠ 2*p) : ∃ S, validSet p (3*p) S := by
  refine ⟨{p,2*p,3*p,36*u^3}, ?_⟩
  refine ⟨by simp, by simp, ?_, 6*p*u, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · simp [show p ≠ 2*p by omega, show p ≠ 3*p by omega, show p ≠ 36*u^3 by omega,
      show 2*p ≠ 3*p by omega, Ne.symm sep, show 3*p ≠ 36*u^3 by omega]
    ring

theorem endpoints : a732 180179 = 540537 ∧ a732 180181 = 540543 := by
  constructor <;> apply least_three (by norm_num1) (by decide) <;>
    exact witness (u := 18) (by decide) (by decide) (by decide) (by decide)

theorem refute_of_record_comparison (h : a 180181 ≤ a 180179) :
    ¬ (type_of% @OMA.S_oeis_a329733.main) := by
  intro q
  exact (Nat.not_lt_of_ge h) (((q 180181).mpr (Or.inr ⟨by norm_num1, by decide⟩)) 180179 (by decide))

end CubeRecords
end

section
open OMA.S_oeis_a329733
namespace CubeRecords

theorem triple_count {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (S : Finset ℕ)
    (rng : ∀ x ∈ S, 0 < x ∧ x < 4*q) :
    (∏ x ∈ S, x).factorization q =
      (if q ∈ S then 1 else 0) + (if 2*q ∈ S then 1 else 0) +
      (if 3*q ∈ S then 1 else 0) := by
  have H (x : ℕ) (hx : x ∈ S) : x.factorization q =
      (if x = q then 1 else 0) + (if x = 2*q then 1 else 0) +
      (if x = 3*q then 1 else 0) := by
    by_cases h : q ∣ x
    · obtain ⟨k, rfl⟩ := h
      obtain ⟨lo,hi⟩ := rng (q*k) hx
      have hk : k < 4 := by
        by_contra! h
        have := Nat.mul_le_mul_right q h
        nlinarith
      have hn : k ≠ 0 := by intro h; simp [h] at lo
      have hfree (d : ℕ) (hd : 0 < d) (le : d ≤ 3) : d.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by intro h; have := Nat.le_of_dvd hd h; omega)
      have fm (d : ℕ) (hd : 0 < d) (le : d ≤ 3) : (q*d).factorization q = 1 := by
        simp [Nat.factorization_mul hq.ne_zero hd.ne', hq.factorization_self, hfree d hd le]
      rw [fm _ (by omega) (by omega)]
      interval_cases k <;> simp [Nat.mul_comm q, show q ≠ 2*q by omega, show q ≠ 3*q by omega,
        show 2*q ≠ 3*q by omega, show 3*q ≠ q by omega, show 2*q ≠ q by omega,
        show 3*q ≠ 2*q by omega] <;> omega
    · have h1 : x ≠ q := by rintro rfl; exact h (dvd_refl _)
      have h2 : x ≠ 2*q := by rintro rfl; exact h (dvd_mul_left _ _)
      have h3 : x ≠ 3*q := by rintro rfl; exact h (dvd_mul_left _ _)
      simp [Nat.factorization_eq_zero_of_not_dvd h,h1,h2,h3]
  rw [Nat.factorization_prod_apply (g := fun x => x) (p := q) (fun x hx => (rng x hx).1.ne')]
  change (∑ x ∈ S, x.factorization q) = _
  rw [Finset.sum_congr rfl H, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

/-- All three multiples of q below 4q are either present together or absent together. -/
theorem triple_membership {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (S : Finset ℕ)
    (rng : ∀ x ∈ S, 0 < x ∧ x < 4*q) (cube : ∃ c : ℕ, (∏ x ∈ S, x) = c^3) :
    (q ∈ S ↔ 2*q ∈ S) ∧ (q ∈ S ↔ 3*q ∈ S) := by
  obtain ⟨c,hc⟩ := cube
  have eq := triple_count hq hq3 S rng
  rw [hc, Nat.factorization_pow] at eq
  simp only [Finsupp.smul_apply, smul_eq_mul] at eq
  split_ifs at eq <;> simp_all <;> omega

end CubeRecords
end

section
open OMA.S_oeis_a329733
namespace CubeRecords

def cube (n : ℕ) := ∃ c : ℕ, n = c^3
def prodSet (S : Finset ℕ) : ℕ := ∏ x ∈ S, x
def choices (A : Finset ℕ) (u : ℕ) : Set (Finset ℕ) :=
  {S | S ⊆ A ∧ cube (u*prodSet S)}
noncomputable def count (A : Finset ℕ) (u : ℕ) := (choices A u).ncard

theorem cube_scale {p t : ℕ} (hp : p.Prime) : cube (p^3*t) ↔ cube t := by
  constructor
  · rintro ⟨c,h⟩
    have div : p ∣ c^3 := by rw [← h]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    obtain ⟨k,rfl⟩ := hp.dvd_of_dvd_pow div
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) ?_⟩
    rw [h, mul_pow]
  · rintro ⟨k,rfl⟩
    exact ⟨p*k,(mul_pow _ _ _).symm⟩

theorem choices_finite (A : Finset ℕ) (u : ℕ) : (choices A u).Finite := by
  refine A.powerset.finite_toSet.subset ?_
  intro S h
  exact Finset.mem_powerset.mpr h.1

theorem choices_union {A B : Finset ℕ} (h : Disjoint A B) (u : ℕ) :
    (fun S : Finset ℕ => B ∪ S) '' choices A (u*prodSet B) =
    {T | B ⊆ T ∧ T ⊆ A ∪ B ∧ cube (u*prodSet T)} := by
  ext T
  constructor
  · rintro ⟨S, ⟨hs,hc⟩,rfl⟩
    refine ⟨Finset.subset_union_left, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ha
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (hs ha)
    · simpa [prodSet, Finset.prod_union (h.symm.mono_right hs), Nat.mul_assoc] using hc
  · rintro ⟨hb,ha,hc⟩
    have sub : T \ B ⊆ A := by
      intro x hx
      obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (ha ht)).resolve_right hn
    have eq : B ∪ (T \ B) = T := by ext x; simp; grind
    refine ⟨T \ B, ⟨sub,?_⟩,eq⟩
    have prodEq : prodSet T = prodSet B * prodSet (T \ B) := by
      calc prodSet T = prodSet (B ∪ (T \ B)) := congrArg prodSet eq.symm
           _ = _ := Finset.prod_union (h.symm.mono_right sub)
    simpa [prodEq, Nat.mul_assoc] using hc

theorem choices_union_count {A B : Finset ℕ} (h : Disjoint A B) (u : ℕ) :
    Set.ncard {T : Finset ℕ | B ⊆ T ∧ T ⊆ A ∪ B ∧ cube (u*prodSet T)} =
      count A (u*prodSet B) := by
  rw [← choices_union h u]
  apply Set.InjOn.ncard_image
  intro S hS T hT eq
  have hs : S ⊆ A := hS.1
  have ht : T ⊆ A := hT.1
  ext x
  by_cases hb : x ∈ B
  · have hn := (Finset.disjoint_left.mp h · hb)
    exact ⟨fun hx => (hn (hs hx)).elim,fun hx => (hn (ht hx)).elim⟩
  · have same := Finset.ext_iff.mp eq x
    simpa [hb] using same

theorem insert_count {x u : ℕ} {A : Finset ℕ} (hx : x ∉ A) :
    count (insert x A) u = count A u + count A (u*x) := by
  classical
  let C := {T : Finset ℕ | {x} ⊆ T ∧ T ⊆ A ∪ {x} ∧ cube (u*prodSet T)}
  have ex : choices (insert x A) u = choices A u ∪ C := by
    ext T
    simp only [choices, Set.mem_ofPred_eq, Set.mem_union, C, Finset.singleton_subset_iff,
      Finset.union_singleton]
    constructor
    · intro ⟨ht,hc⟩
      by_cases h : x ∈ T
      · exact Or.inr ⟨h,ht,hc⟩
      · refine Or.inl ⟨?_,hc⟩
        intro j hj
        exact (Finset.mem_insert.mp (ht hj)).resolve_left (by rintro rfl; exact h hj)
    · rintro (⟨h,hc⟩|⟨_,h,hc⟩)
      · exact ⟨h.trans (Finset.subset_insert _ _),hc⟩
      · exact ⟨h,hc⟩
  have dis : Disjoint (choices A u) C := by
    apply Set.disjoint_left.mpr
    intro T hA hB
    exact hx (hA.1 (hB.1 (Finset.mem_singleton_self x)))
  have fin : C.Finite := (choices_finite (insert x A) u).subset (ex ▸ Set.subset_union_right)
  have hc := choices_union_count (B := {x}) (A := A) (by simpa) u
  change C.ncard = _ at hc
  simpa [count, ex, Set.ncard_union_eq dis (choices_finite A u) fin, prodSet] using
    congrArg (fun z => count A u + z) hc

end CubeRecords
end

section
open OMA.S_oeis_a329733
namespace CubeRecords

def common : Finset ℕ :=
  ((Finset.Icc 180182 540536).erase 360358).erase 360362

def required (p : ℕ) : Finset ℕ := {p,2*p,3*p}

private theorem normalized {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (least : a732 p = 3*p)
    (A : Finset ℕ) (dis : Disjoint A (required p))
    (bounds : ∀ x ∈ A ∪ required p, p ≤ x ∧ x ≤ 3*p)
    (cover : ∀ S, validSet p (3*p) S → S ⊆ A ∪ required p) :
    a p = count A 6 := by
  classical
  have eq : {S | validSet p (3*p) S} =
      {T | required p ⊆ T ∧ T ⊆ A ∪ required p ∧ cube (1*prodSet T)} := by
    ext T
    constructor
    · intro h
      obtain ⟨hl,hr,rng,c⟩ := h
      have tri := triple_membership hp hp3 T (fun x hx => by have := rng x hx; omega) c
      refine ⟨?_,cover T ⟨hl,hr,rng,c⟩,by simpa [prodSet,cube] using c⟩
      intro x hx
      simp only [required,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hl
      · exact tri.1.mp hl
      · exact hr
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1 (by simp [required]),h1 (by simp [required]),
        fun x hx => bounds x (h2 hx),by simpa [prodSet,cube] using h3⟩
  have pB : prodSet (required p) = p^3*6 := by
    simp [required,prodSet,show p ≠ 2*p by omega,show p ≠ 3*p by omega,
      show 2*p ≠ 3*p by omega]; ring
  unfold a
  rw [least,eq,choices_union_count dis 1,one_mul,pB]
  unfold count
  congr 1
  ext S
  simp [choices,Nat.mul_assoc,cube_scale hp]

private theorem left_count : a 180179 = count (insert 180180 common) 6 := by
  apply normalized (by norm_num1) (by decide) endpoints.1
  · rw [Finset.disjoint_left]
    intro x h g
    simp [common,required] at h g
    omega
  · intro x hx
    simp [common,required] at hx
    omega
  · intro S h x hx
    have le := h.2.2.1 x hx
    have no := triple_membership (q:=180181) (by norm_num1) (by decide) S
      (fun i hi => by have := h.2.2.1 i hi; omega) h.2.2.2
    have hne : 3*180181 ∉ S := by intro hi; have := h.2.2.1 _ hi; omega
    simp [common,required]
    by_cases e : x = 180181
    · subst x; exact (hne (no.2.mp hx)).elim
    by_cases e' : x = 360362
    · subst x; exact (hne (no.2.mp (no.1.mpr hx))).elim
    omega

private theorem right_count : a 180181 = count (insert 540540 common) 6 := by
  apply normalized (by norm_num1) (by decide) endpoints.2
  · rw [Finset.disjoint_left]
    intro x h g
    simp [common,required] at h g
    omega
  · intro x hx
    simp [common,required] at hx
    omega
  · intro S h x hx
    have hle := h.2.2.1 x hx
    have no (q : ℕ) (hq : q.Prime) (lo : 180181 < 4*q) (hi : 540543 < 4*q)
        (sm : 3 < q) :
        (q ∈ S ↔ 2*q ∈ S) ∧ (q ∈ S ↔ 3*q ∈ S) :=
      triple_membership hq sm S (fun i hiS => by have := h.2.2.1 i hiS; omega) h.2.2.2
    have impossible (q : ℕ) (hq : q.Prime) (l : 540543 < 3*q) :
        q ∉ S ∧ 2*q ∉ S := by
      have t := no q hq (by omega) (by omega) (by omega)
      have neg : 3*q ∉ S := by intro hS; have := h.2.2.1 _ hS; omega
      exact ⟨fun hqS => neg (t.2.mp hqS),fun h2 => neg (t.2.mp (t.1.mpr h2))⟩
    have p0 := no 180179 (by norm_num1) (by decide) (by decide) (by decide)
    have np : 180179 ∉ S := by intro hS; have := h.2.2.1 _ hS; omega
    have a1 := (impossible 270269 (by norm_num1) (by decide)).2
    have a2 := (impossible 540539 (by norm_num1) (by decide)).1
    have a4 := (impossible 540541 (by norm_num1) (by decide)).1
    have a5 := (impossible 270271 (by norm_num1) (by decide)).2
    have a0 := fun hS => np (p0.2.mpr hS)
    have ap := fun hS => np (p0.1.mpr hS)
    simp [common,required]
    norm_num1 at a0 a1 a2 a4 a5 ap
    have ne (v : ℕ) (hv : v ∉ S) : x ≠ v := by
      intro e
      exact hv (e ▸ hx)
    have h0 := ne _ a0
    have h1 := ne _ a1
    have h2 := ne _ a2
    have h4 := ne _ a4
    have h5 := ne _ a5
    have hp := ne _ ap
    omega

theorem disproof_of_common (h : count common (6*540540) ≤ count common (6*180180)) :
    ¬ (type_of% @OMA.S_oeis_a329733.main) := by
  apply refute_of_record_comparison
  rw [left_count,right_count,insert_count (by simp [common]),insert_count (by simp [common])]
  omega

end CubeRecords
end

section
open scoped BigOperators
namespace CubeRecords

/-- The order-three filter for an ordinary nonnegative integer exponent. -/
theorem one_filter {ω : ℂ} (h3 : ω^3=1) (hs : 1+ω+ω^2=0) (e : ℕ) :
    (∑ t : Fin 3, (ω^e)^t.val) = if 3 ∣ e then 3 else 0 := by
  have powred (n : ℕ) : ω^n = ω^(n%3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, h3, one_pow, mul_one]
  rw [powred e, Fin.sum_univ_three]
  have lt := Nat.mod_lt e (by decide : 0<3)
  rcases (by omega : e%3=0 ∨ e%3=1 ∨ e%3=2) with h|h|h
  · have d : 3 ∣ e := Nat.dvd_of_mod_eq_zero h
    simp [h,d]; norm_num
  · have d : ¬3 ∣ e := by omega
    simpa [h,d] using hs
  · have d : ¬3 ∣ e := by omega
    simp [h,d]
    calc 1+ω^2+(ω^2)^2 = 1+ω^2+ω*ω^3 := by ring
         _ = 0 := by rw [h3]; linear_combination hs

/-- Finite Fourier inversion for divisibility by three in every prime coordinate. -/
theorem vector_filter {I : Type*} [Fintype I] [DecidableEq I] {ω : ℂ}
    (h3 : ω^3=1) (hs : 1+ω+ω^2=0) (v : I → ℕ) [Decidable (∀ i, 3 ∣ v i)] :
    (∑ t : I → Fin 3, ∏ i, (ω^(v i))^(t i).val) =
      if ∀ i, 3 ∣ v i then 3^(Fintype.card I) else 0 := by
  classical
  rw [← Fintype.prod_sum (fun (i:I) (j:Fin 3) => (ω^(v i))^j.val)]
  simp_rw [one_filter h3 hs]
  split_ifs with h
  · simp [h]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- The same identity summed over any finite set of selections. -/
theorem finite_filter {I α : Type*} [Fintype I] [DecidableEq I] {ω : ℂ}
    (h3 : ω^3=1) (hs : 1+ω+ω^2=0) (A : Finset α) (v : α → I → ℕ)
    [DecidablePred fun a => ∀ i, 3 ∣ v a i] :
    (∑ t : I → Fin 3, ∑ a ∈ A, ∏ i, (ω^(v a i))^(t i).val) =
      (A.filter (fun a => ∀ i, 3 ∣ v a i)).card * (3:ℂ)^(Fintype.card I) := by
  classical
  rw [Finset.sum_comm]
  simp_rw [vector_filter h3 hs]
  rw [← Finset.sum_filter]
  simp

end CubeRecords
end

section
open scoped BigOperators
namespace CubeRecords

theorem cube_iff_exponents (n : ℕ) (hn : n ≠ 0) :
    cube n ↔ ∀ p : ℕ, 3 ∣ n.factorization p := by
  constructor
  · rintro ⟨k,rfl⟩ p
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3), ?_⟩
    rw [← Finset.prod_pow]
    calc n = ∏ p ∈ n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
         _ = _ := by
          apply Finset.prod_congr rfl
          intro p _
          rw [← pow_mul, Nat.div_mul_cancel (h p)]

noncomputable def charValue (ω : ℂ) (P : Finset ℕ) (t : P → Fin 3) (n : ℕ) : ℂ :=
  ∏ p, (ω ^ n.factorization p.val) ^ (t p).val

theorem charValue_mul (ω : ℂ) (P : Finset ℕ) (t : P → Fin 3) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    charValue ω P t (m*n) = charValue ω P t m * charValue ω P t n := by
  simp [charValue, Nat.factorization_mul hm hn, pow_add, mul_pow, Finset.prod_mul_distrib]

theorem charValue_prod (ω : ℂ) (P : Finset ℕ) (t : P → Fin 3) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≠ 0) :
    charValue ω P t (prodSet S) = ∏ n ∈ S, charValue ω P t n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodSet,charValue]
  | @insert a S ha ih =>
    have hS : ∀ n ∈ S, n ≠ 0 := fun n hn => hs n (Finset.mem_insert_of_mem hn)
    have hne : prodSet S ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
    have hi : prodSet (insert a S) = a * prodSet S := by simp [prodSet,ha]
    rw [hi, charValue_mul ω P t (hs a (by simp)) hne, ih hS, Finset.prod_insert ha]

/-- Restrict subsets to those whose product (including the multiplier) already passes the
    divisibility tests outside the chosen finite set of primes. -/
noncomputable def outside (P A : Finset ℕ) (u : ℕ) : Finset (Finset ℕ) := by
  classical
  exact A.powerset.filter fun S => ∀ p ∉ P, 3 ∣ (u*prodSet S).factorization p

theorem outside_count (P A : Finset ℕ) (u : ℕ) (hu : u ≠ 0) (hA : ∀ n ∈ A, n ≠ 0)
    {ω : ℂ} (h3 : ω^3=1) (hs : 1+ω+ω^2=0) :
    (∑ t : P → Fin 3, charValue ω P t u *
      ∑ S ∈ outside P A u, ∏ n ∈ S, charValue ω P t n) =
      (count A u : ℂ) * (3:ℂ)^P.card := by
  classical
  let f (S : Finset ℕ) (p : P) := (u*prodSet S).factorization p.val
  have E := finite_filter h3 hs (outside P A u) f
  have mem (S : Finset ℕ) : S ∈ outside P A u ↔
      S ⊆ A ∧ ∀ p ∉ P, 3 ∣ (u*prodSet S).factorization p := by simp [outside]
  have eq : (((outside P A u).filter fun S => ∀ p : P, 3 ∣ f S p) : Set (Finset ℕ)) = choices A u := by
    ext S
    simp only [Finset.mem_coe, Finset.mem_filter, mem, choices, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨sub,ho⟩,hi⟩
      refine ⟨sub, (cube_iff_exponents _ (Nat.mul_ne_zero hu
        (Finset.prod_ne_zero_iff.mpr fun n hn => hA n (sub hn)))).mpr ?_⟩
      intro p
      by_cases hp : p ∈ P
      · exact hi ⟨p,hp⟩
      · exact ho p hp
    · rintro ⟨sub,hc⟩
      have allp := (cube_iff_exponents _ (Nat.mul_ne_zero hu
        (Finset.prod_ne_zero_iff.mpr fun n hn => hA n (sub hn)))).mp hc
      exact ⟨⟨sub,fun p _ => allp p⟩, fun p => allp p.val⟩
  have card := congrArg Set.ncard eq
  rw [Set.ncard_coe_finset] at card
  rw [← count] at card
  rw [card,Fintype.card_coe] at E
  refine Eq.trans ?_ E
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hpos : ∀ n ∈ S, n ≠ 0 := fun n hn => hA n (((mem S).mp hS).1 hn)
  change _ = charValue ω P t (u*prodSet S)
  have hne : prodSet S ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  rw [charValue_mul ω P t hu hne,charValue_prod ω P t S hpos]

end CubeRecords
end

section
open scoped BigOperators
namespace CubeRecords
open Finset

/-- All choices from disjoint blocks, recombined by set union. -/
def combine (L R : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (L ×ˢ R).image fun pair => pair.1 ∪ pair.2

theorem combine_weight {U V : Finset ℕ} (h : Disjoint U V) (w : ℕ → ℂ)
    {L R : Finset (Finset ℕ)} (hl : ∀ s ∈ L, s ⊆ U) (hr : ∀ s ∈ R, s ⊆ V) :
    (∑ s ∈ combine L R, ∏ i ∈ s, w i) =
      (∑ s ∈ L, ∏ i ∈ s, w i) * (∑ s ∈ R, ∏ i ∈ s, w i) := by
  classical
  have recover {s t : Finset ℕ} (hs : s ⊆ U) (ht : t ⊆ V) :
      (s ∪ t) ∩ U = s ∧ (s ∪ t) ∩ V = t := by
    have no (x : ℕ) (hu : x ∈ U) (hv : x ∈ V) := Finset.disjoint_left.mp h hu hv
    constructor <;> ext x <;> simp only [mem_inter,mem_union]
    · exact ⟨fun ⟨ho,hu⟩ => ho.elim id (fun ht' => (no x hu (ht ht')).elim),
        fun hx => ⟨Or.inl hx,hs hx⟩⟩
    · exact ⟨fun ⟨ho,hv⟩ => ho.elim (fun hs' => (no x (hs hs') hv).elim) id,
        fun hx => ⟨Or.inr hx,ht hx⟩⟩
  unfold combine
  rw [sum_image]
  · rw [sum_product, sum_mul]
    apply sum_congr rfl
    intro s hs
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    exact prod_union ((h.mono_left (hl s hs)).mono_right (hr t ht))
  · intro a ha b hb eq
    obtain ⟨al,ar⟩ := mem_product.mp ha
    obtain ⟨bl,br⟩ := mem_product.mp hb
    have H := recover (hl _ al) (hr _ ar)
    have G := recover (hl _ bl) (hr _ br)
    exact Prod.ext (H.1.symm.trans ((congrArg (· ∩ U) eq).trans G.1))
      (H.2.symm.trans ((congrArg (· ∩ V) eq).trans G.2))

/-- The order-three filter for the size of one large-prime block. -/
theorem size_filter {ω : ℂ} (h3 : ω^3=1) (hs : 1+ω+ω^2=0)
    (A : Finset ℕ) (w : ℕ → ℂ) :
    (∑ t : Fin 3, ∏ j ∈ A, (1+ω^t.val*w j)) =
      3 * ∑ S ∈ A.powerset.filter (fun S => 3 ∣ S.card), ∏ j ∈ S, w j := by
  classical
  simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_mul]
  have commute (t : Fin 3) : (ω ^ t.val)^S.card = (ω^S.card)^t.val := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [commute,one_filter h3 hs]
  split_ifs <;> simp

end CubeRecords
end

section
namespace CubeRecords
open Finset

def bucket (tag : ℕ → ℕ) (g : ℕ) (S : Finset ℕ) := S.filter fun x => tag x = g

def blockChoices (tag : ℕ → ℕ) (A : Finset ℕ) (g : ℕ) :=
  (bucket tag g A).powerset.filter fun S => g = 0 ∨ 3 ∣ S.card

noncomputable def selections (tag : ℕ → ℕ) (A keys : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact A.powerset.filter fun S =>
    (∀ x ∈ S, tag x ∈ keys) ∧ ∀ g ∈ keys, g = 0 ∨ 3 ∣ (bucket tag g S).card

theorem mem_selections {tag : ℕ → ℕ} {A keys S : Finset ℕ} :
    S ∈ selections tag A keys ↔ S ⊆ A ∧ (∀ x ∈ S, tag x ∈ keys) ∧
      ∀ g ∈ keys, g = 0 ∨ 3 ∣ (bucket tag g S).card := by simp [selections]

private theorem split_selections (tag : ℕ → ℕ) (A keys : Finset ℕ) {g : ℕ} (hg : g ∉ keys) :
    selections tag A (insert g keys) = combine (blockChoices tag A g) (selections tag A keys) := by
  classical
  ext S
  rw [mem_selections]
  constructor
  · rintro ⟨sub,cover,conditions⟩
    let L := bucket tag g S
    let R := S.filter fun x => tag x ≠ g
    have memL (x) : x ∈ L ↔ x ∈ S ∧ tag x = g := by simp [L,bucket]
    have memR (x) : x ∈ R ↔ x ∈ S ∧ tag x ≠ g := by simp [R]
    have left : L ∈ blockChoices tag A g := by
      rw [blockChoices,mem_filter,mem_powerset]
      exact ⟨fun x hx => mem_filter.mpr ⟨sub ((memL x).mp hx).1,((memL x).mp hx).2⟩,
        conditions g (mem_insert_self ..)⟩
    have right : R ∈ selections tag A keys := by
      refine mem_selections.mpr ⟨fun x hx => sub ((memR x).mp hx).1, ?_, ?_⟩
      · intro x hx
        obtain ⟨hS,hn⟩ := (memR x).mp hx
        exact (mem_insert.mp (cover x hS)).resolve_left hn
      · intro q hq
        have ne : q ≠ g := fun e => hg (e ▸ hq)
        have eq : bucket tag q R = bucket tag q S := by
          ext x
          simp [bucket,R]
          grind
        rw [eq]
        exact conditions q (mem_insert_of_mem hq)
    apply mem_image.mpr
    refine ⟨(L,R), mem_product.mpr ⟨left,right⟩, ?_⟩
    change L ∪ R = S
    ext x
    simp [memL,memR]
    tauto
  · intro hm
    obtain ⟨⟨L,R⟩,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hL,hR⟩ := mem_product.mp hp
    obtain ⟨lsub,condition⟩ := mem_filter.mp hL
    have lmem := mem_powerset.mp lsub
    obtain ⟨rsub,rtag,rcond⟩ := mem_selections.mp hR
    have leftTag (x) (hx : x ∈ L) : x ∈ A ∧ tag x = g := mem_filter.mp (lmem hx)
    change L ∪ R ⊆ A ∧ _ ∧ _
    refine ⟨Finset.union_subset (fun x hx => (leftTag x hx).1) rsub, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hl|hr
      · exact mem_insert.mpr (Or.inl (leftTag x hl).2)
      · exact mem_insert_of_mem (rtag x hr)
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · have e : bucket tag q (L ∪ R) = L := by
          ext x
          simp only [bucket,mem_filter,mem_union]
          constructor
          · rintro ⟨h|h,eq⟩
            · exact h
            · exact (hg (eq ▸ rtag x h)).elim
          · exact fun h => ⟨Or.inl h,(leftTag x h).2⟩
        change q = 0 ∨ 3 ∣ (bucket tag q (L ∪ R)).card
        rwa [e]
      · have ne : q ≠ g := fun e => hg (e ▸ hq)
        have e : bucket tag q (L ∪ R) = bucket tag q R := by
          ext x
          simp only [bucket,mem_filter,mem_union]
          constructor
          · rintro ⟨h|h,eq⟩
            · exact (ne (eq.symm.trans (leftTag x h).2)).elim
            · exact ⟨h,eq⟩
          · exact fun ⟨h,he⟩ => ⟨Or.inr h,he⟩
        change q = 0 ∨ 3 ∣ (bucket tag q (L ∪ R)).card
        rw [e]
        exact rcond q hq

theorem partition_weight (tag : ℕ → ℕ) (A keys : Finset ℕ) (w : ℕ → ℂ) :
    (∑ S ∈ selections tag A keys, ∏ i ∈ S, w i) =
      ∏ g ∈ keys, ∑ S ∈ blockChoices tag A g, ∏ i ∈ S, w i := by
  classical
  induction keys using Finset.induction_on with
  | empty =>
    have eq : selections tag A ∅ = {∅} := by
      ext S
      simp only [mem_selections,notMem_empty,forall_const,false_or,mem_singleton]
      constructor
      · intro h
        exact eq_empty_iff_forall_notMem.mpr h.2.1
      · rintro rfl
        simp
    simp [eq]
  | @insert g keys hg ih =>
    rw [split_selections tag A keys hg, prod_insert hg, ← ih]
    apply combine_weight (U := bucket tag g A) (V := A.filter fun x => tag x ∈ keys)
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hg ((mem_filter.mp hx).2 ▸ (mem_filter.mp hy).2)
    · intro S h
      exact mem_powerset.mp (mem_filter.mp h).1
    · intro S h x hx
      obtain ⟨sub,cover,_⟩ := mem_selections.mp h
      exact mem_filter.mpr ⟨sub hx,cover x hx⟩

end CubeRecords
end

section
namespace CubeRecords
open Finset

def smallPrimes (L : ℕ) := (Finset.range (L+1)).filter Nat.Prime
def largeFactors (L n : ℕ) := n.primeFactors.filter (L < ·)
def largeTag (L n : ℕ) := (largeFactors L n).sup id

private theorem unique_large {L n p q : ℕ} (hn : 0 < n) (hlim : n < (L+1)^2)
    (hp : p ∈ largeFactors L n) (hq : q ∈ largeFactors L n) : p=q := by
  obtain ⟨hp0,lp⟩ := mem_filter.mp hp
  obtain ⟨hq0,lq⟩ := mem_filter.mp hq
  by_contra neq
  have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp0)
    (Nat.prime_of_mem_primeFactors hq0)).mpr neq
  have dvd := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp0) (Nat.dvd_of_mem_primeFactors hq0)
  have := Nat.le_of_dvd hn dvd
  have h := Nat.mul_le_mul (show L+1 ≤ p by omega) (show L+1 ≤ q by omega)
  nlinarith

theorem largeTag_eq {L n p : ℕ} (hn : 0 < n) (hlim : n < (L+1)^2)
    (h : p ∈ largeFactors L n) : largeTag L n = p := by
  have eq : largeFactors L n = {p} := by
    ext q
    simp only [mem_singleton]
    exact ⟨fun hq => unique_large hn hlim hq h, fun e => e ▸ h⟩
  simp [largeTag,eq]

theorem tag_mem {L n : ℕ} (hn : 0 < n) (hlim : n < (L+1)^2) (h : largeTag L n ≠ 0) :
    largeTag L n ∈ largeFactors L n := by
  by_cases ne : (largeFactors L n).Nonempty
  · obtain ⟨p,hp⟩ := ne
    rwa [largeTag_eq hn hlim hp]
  · simp [largeTag,not_nonempty_iff_eq_empty.mp ne] at h

theorem external_exponent {L n q : ℕ} (hn : 0 < n) (hlim : n < (L+1)^2)
    (qout : q ∉ smallPrimes L) (hq : q ≠ 0) :
    n.factorization q = if largeTag L n = q then 1 else 0 := by
  by_cases mem : q ∈ largeFactors L n
  · obtain ⟨hp,lq⟩ := mem_filter.mp mem
    have pq := Nat.prime_of_mem_primeFactors hp
    have d := Nat.dvd_of_mem_primeFactors hp
    have exp := (pq.pow_dvd_iff_le_factorization hn.ne' (k:=1)).mp (by simpa)
    have upper : ¬2 ≤ n.factorization q := by
      intro contra
      have h := Nat.le_of_dvd hn ((pq.pow_dvd_iff_le_factorization hn.ne').mpr contra)
      have := Nat.mul_le_mul (show L+1 ≤ q by omega) (show L+1 ≤ q by omega)
      nlinarith
    rw [if_pos (largeTag_eq hn hlim mem)]
    omega
  · have ne : largeTag L n ≠ q := by
      intro e
      exact mem (e ▸ tag_mem hn hlim (e.trans_ne hq))
    rw [if_neg ne]
    by_cases pq : q.Prime
    · have lq : L < q := by
        by_contra! h
        exact qout (mem_filter.mpr ⟨mem_range.mpr (by omega),pq⟩)
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq,hd,hn.ne'⟩,lq⟩)
    · exact Nat.factorization_eq_zero_of_not_prime _ pq

theorem outside_eq_selections (L : ℕ) (A : Finset ℕ) (u : ℕ)
    (hu : u ≠ 0) (smooth : ∀ q ∉ smallPrimes L, u.factorization q = 0)
    (bounds : ∀ n ∈ A, 0 < n ∧ n < (L+1)^2) :
    outside (smallPrimes L) A u = selections (largeTag L) A (A.image (largeTag L)) := by
  classical
  ext S
  simp only [outside,mem_filter,mem_powerset,mem_selections]
  apply and_congr_right
  intro sub
  have cover : ∀ n ∈ S, largeTag L n ∈ A.image (largeTag L) :=
    fun n hn => mem_image_of_mem _ (sub hn)
  have pos : ∀ n ∈ S, n ≠ 0 := fun n hn => (bounds n (sub hn)).1.ne'
  have ne : prodSet S ≠ 0 := Finset.prod_ne_zero_iff.mpr pos
  have eq (q : ℕ) (qo : q ∉ smallPrimes L) (hq : q ≠ 0) :
      (u * prodSet S).factorization q = (bucket (largeTag L) q S).card := by
    rw [Nat.factorization_mul hu ne, Finsupp.add_apply,smooth q qo,zero_add]
    have v := Nat.factorization_prod_apply (g:=id) (p:=q) pos
    change (prodSet S).factorization q = ∑ n ∈ S, n.factorization q at v
    rw [v]
    rw [bucket, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro n hn
    exact external_exponent (bounds n (sub hn)).1 (bounds n (sub hn)).2 qo hq
  constructor
  · intro test
    refine ⟨cover,?_⟩
    intro g hg
    by_cases gz : g=0
    · exact Or.inl gz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    obtain ⟨_,gt⟩ := mem_filter.mp (tag_mem (bounds n hn).1 (bounds n hn).2 gz)
    have qo : largeTag L n ∉ smallPrimes L := by simp [smallPrimes]; omega
    exact Or.inr ((eq _ qo gz) ▸ test _ qo)
  · rintro ⟨_,test⟩ q qo
    by_cases hq : q=0
    · simp [hq]
    rw [eq q qo hq]
    by_cases mem : q ∈ A.image (largeTag L)
    · exact (test q mem).resolve_left hq
    · have em : bucket (largeTag L) q S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hS,he⟩ := mem_filter.mp hn
        exact mem (he ▸ cover n hS)
      simp [em]

end CubeRecords
end

section
namespace CubeRecords
open Finset

noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
theorem primitive : IsPrimitiveRoot omega3 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
theorem omega3_cubed : omega3 ^ 3 = 1 := primitive.pow_eq_one
theorem omega3_sum : 1 + omega3 + omega3^2 = 0 := by
  have h := primitive.geom_sum_eq_zero (by decide : 1 < 3)
  simpa [sum_range_succ] using h

noncomputable def blockValue (ω : ℂ) (w : ℕ → ℂ) (g : ℕ) (B : Finset ℕ) : ℂ :=
  if g = 0 then ∏ j ∈ B, (1+w j) else
    (∑ t : Fin 3, ∏ j ∈ B, (1+ω^t.val*w j)) / 3

theorem blockValue_eq (tag : ℕ → ℕ) (A : Finset ℕ) (g : ℕ) (w : ℕ → ℂ) :
    blockValue omega3 w g (bucket tag g A) = ∑ S ∈ blockChoices tag A g, ∏ i ∈ S, w i := by
  by_cases gz : g=0
  · simp [blockValue,blockChoices,gz,prod_one_add]
  · simp [blockValue,blockChoices,gz,size_filter omega3_cubed omega3_sum]

noncomputable def windowValue (L : ℕ) (A : Finset ℕ) (t : smallPrimes L → Fin 3) : ℂ :=
  ∏ g ∈ A.image (largeTag L), blockValue omega3 (charValue omega3 (smallPrimes L) t) g
    (bucket (largeTag L) g A)

theorem weighted_count (L : ℕ) (A : Finset ℕ) (u : ℕ)
    (hu : u ≠ 0) (smooth : ∀ q ∉ smallPrimes L, u.factorization q = 0)
    (bounds : ∀ n ∈ A, 0 < n ∧ n < (L+1)^2) :
    (∑ t : smallPrimes L → Fin 3, charValue omega3 (smallPrimes L) t u * windowValue L A t) =
       (count A u : ℂ) * (3:ℂ)^(smallPrimes L).card := by
  have h := outside_count (smallPrimes L) A u hu (fun n hn => (bounds n hn).1.ne')
    omega3_cubed omega3_sum
  rw [outside_eq_selections L A u hu smooth bounds] at h
  simp_rw [partition_weight] at h
  simpa only [windowValue,blockValue_eq] using h

private theorem smooth_of_subset {L u : ℕ} (h : u.primeFactors ⊆ smallPrimes L) :
    ∀ q ∉ smallPrimes L, u.factorization q = 0 := by
  intro q hq
  exact Finsupp.notMem_support_iff.mp (fun hqu => hq (h hqu))

private theorem common_bounds (n : ℕ) (hn : n ∈ common) : 0 < n ∧ n < (735+1)^2 := by
  simp [common] at hn
  omega

noncomputable def differenceTerm (t : smallPrimes 735 → Fin 3) : ℂ :=
  (charValue omega3 (smallPrimes 735) t (6*540540) - charValue omega3 (smallPrimes 735) t (6*180180)) *
    windowValue 735 common t

theorem difference_sum : (∑ t, differenceTerm t) =
    ((count common (6*540540) : ℂ) - (count common (6*180180) : ℂ)) *
    (3:ℂ)^(smallPrimes 735).card := by
  have h (u : ℕ) (hu : u ≠ 0) (hs : u.primeFactors ⊆ smallPrimes 735) :=
    weighted_count 735 common u hu (smooth_of_subset hs) common_bounds
  simp only [differenceTerm, sub_mul, Finset.sum_sub_distrib]
  rw [h _ (by decide) (by decide +kernel), h _ (by decide) (by decide +kernel)]

private theorem real_cast_compare (a b k : ℕ) (h : (((a:ℂ)-b)*3^k).re ≤ 0) : a ≤ b := by
  have hp : (3:ℂ)^k = (((3:ℝ)^k : ℝ) : ℂ) := by norm_cast
  have hr : ((3:ℂ)^k).re = (3:ℝ)^k := by rw [hp,Complex.ofReal_re]
  have hh : ((a:ℝ)-b)*(3:ℝ)^k ≤ 0 := by simpa [hr] using h
  have pos : 0 < (3:ℝ)^k := by positivity
  have cmp : (a:ℝ) ≤ b := sub_nonpos.mp (nonpos_of_mul_nonpos_left hh pos)
  exact_mod_cast cmp

theorem disproof_of_sum (h : (∑ t, differenceTerm t).re ≤ 0) :
    ¬ (type_of% @OMA.S_oeis_a329733.main) := by
  apply disproof_of_common
  rw [difference_sum] at h
  exact real_cast_compare _ _ _ h

end CubeRecords
end

section
namespace CubeRecords
open scoped ComplexConjugate
open Finset

theorem conj_omega3 : conj omega3 = omega3^2 := by
  have hn := primitive.norm'_eq_one (by decide)
  have hc : omega3 * conj omega3 = 1 := by rw [Complex.mul_conj', hn]; norm_num
  have ne : omega3 ≠ 0 := by intro h; simp [h] at hc
  apply mul_left_cancel₀ ne
  rw [hc]
  linear_combination -omega3_cubed

theorem charValue_neg (P : Finset ℕ) (t : P → Fin 3) (u : ℕ) :
    charValue omega3 P (-t) u = conj (charValue omega3 P t u) := by
  have power (f : Fin 3) : omega3^(-f).val = (conj omega3)^f.val := by
    fin_cases f <;> norm_num [conj_omega3]
    change omega3^1 = (omega3^2)^2
    rw [pow_one]
    calc omega3 = omega3*omega3^3 := by rw [omega3_cubed,mul_one]
         _ = (omega3^2)^2 := by ring
  simp only [charValue,map_prod,map_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_right_comm, Pi.neg_apply, power, pow_right_comm]

abbrev Coeff := smallPrimes 735 → Fin 3
def idx3 : smallPrimes 735 := ⟨3,by decide +kernel⟩

theorem charValue_three (t : Coeff) : charValue omega3 (smallPrimes 735) t 3 = omega3^(t idx3).val := by
  unfold charValue
  rw [Finset.prod_eq_single idx3]
  · simp [idx3,Nat.prime_three.factorization_self]
  · intro j _ ne
    have j3 : (j:ℕ) ≠ 3 := fun e => ne (Subtype.ext e)
    have e : (3:ℕ).factorization j.val = 0 := by
      rw [Nat.prime_three.factorization, Finsupp.single_eq_of_ne j3]
    simp [e]
  · simp

theorem difference_eq (t : Coeff) : differenceTerm t =
    (omega3^(t idx3).val - 1) * charValue omega3 (smallPrimes 735) t (6*180180) *
    windowValue 735 common t := by
  unfold differenceTerm
  rw [show 6*540540 = 3*(6*180180) by decide, charValue_mul _ _ _ (by decide) (by decide),charValue_three]
  ring

theorem difference_neg (t : Coeff) : differenceTerm (-t) = conj (differenceTerm t) := by
  simp only [differenceTerm,windowValue,blockValue_eq,charValue_neg,map_sub,map_mul,map_prod,map_sum]

private theorem split_trace {I : Type*} [Fintype I] [DecidableEq I] (x : I) (f : (I → Fin 3) → ℂ)
    (zero : ∀ t, t x=0 → f t=0) (neg : ∀ t, f (-t) = conj (f t)) :
    (∑ t, f t).re = ∑ t : I → Fin 3, if t x = 1 then 2*(f t).re else 0 := by
  classical
  have part (t : I → Fin 3) : (f t).re =
      (if t x = 1 then (f t).re else 0) + (if t x = 2 then (f t).re else 0) := by
    rcases (by omega : (t x).val=0 ∨ (t x).val=1 ∨ (t x).val=2) with h|h|h
    · have h' : t x=0 := Fin.ext h
      simp [h',zero t h']
    · have h' : t x=1 := Fin.ext h
      simp [h']
    · have h' : t x=2 := Fin.ext h
      simp [h']
  have swap : (∑ t : I → Fin 3, if t x = 2 then (f t).re else 0) =
      ∑ t : I → Fin 3, if t x = 1 then (f t).re else 0 := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun t => ?_
    have h : (-t x = 1) ↔ (t x = 2) := by generalize t x = j; fin_cases j <;> decide
    simp [Pi.neg_apply,neg,h]
  rw [Complex.re_sum]
  conv_lhs => arg 2; ext t; rw [part t]
  rw [Finset.sum_add_distrib,swap,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)

theorem disproof_of_trace (h : (∑ t : Coeff, if t idx3 = 1 then 2*(differenceTerm t).re else 0) ≤ 0) :
    ¬ (type_of% @OMA.S_oeis_a329733.main) := by
  apply disproof_of_sum
  rw [split_trace idx3 differenceTerm (fun t ht => by simp [difference_eq,ht]) difference_neg]
  exact h

end CubeRecords
end

section
namespace CubeRecords
open scoped ComplexConjugate
open Finset

def label (P : Finset ℕ) (t : P → Fin 3) (n : ℕ) : Fin 3 :=
  Fin.ofNat 3 (∑ p : P, n.factorization p.val * (t p).val)

theorem pow_mod3 (n : ℕ) : omega3^n = omega3^(n%3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, omega3_cubed, one_pow, mul_one]

theorem root_add (i j : Fin 3) : omega3^(i+j).val = omega3^i.val * omega3^j.val := by
  rw [← pow_add,pow_mod3 (i.val+j.val)]; rfl

theorem charValue_label (P : Finset ℕ) (t : P → Fin 3) (n : ℕ) :
    charValue omega3 P t n = omega3^(label P t n).val := by
  unfold charValue label
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_mod3 _

structure Eis where
  a : ℤ
  b : ℤ

namespace Eis
def plus (x y : Eis) : Eis := ⟨x.a+y.a,x.b+y.b⟩
def times (x y : Eis) : Eis := ⟨x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b⟩
def scale (k : ℤ) (x : Eis) : Eis := ⟨k*x.a,k*x.b⟩
def unit (j : Fin 3) : Eis := ![⟨1,0⟩,⟨0,1⟩,⟨-1,-1⟩] j
def normSq (x : Eis) : ℤ := x.a^2 - x.a*x.b + x.b^2
def trace (x : Eis) : ℤ := 2*x.a-x.b
noncomputable def val (x : Eis) : ℂ := x.a+x.b*omega3
theorem val_plus (x y : Eis) : val (plus x y) = val x + val y := by
  simp [plus,val]; ring
theorem val_times (x y : Eis) : val (times x y) = val x * val y := by
  simp only [times,val,Int.cast_sub,Int.cast_add,Int.cast_mul]
  linear_combination -(x.b:ℂ)*y.b*omega3_sum
theorem val_scale (k : ℤ) (x : Eis) : val (scale k x) = k*val x := by simp [scale,val]; ring
theorem val_unit (j : Fin 3) : val (unit j) = omega3 ^ j.val := by
  fin_cases j <;> norm_num [unit,val]
  linear_combination -omega3_sum
theorem val_conj (x : Eis) : conj (val x) = x.a + x.b * omega3^2 := by simp [val,conj_omega3]
theorem val_normSq (x : Eis) : (normSq x : ℂ) = val x * conj (val x) := by
  rw [val_conj]; simp only [val,normSq,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul]
  linear_combination -(x.a:ℂ)*x.b*omega3_sum - (x.b:ℂ)^2*omega3_cubed
theorem val_trace (x : Eis) : (trace x : ℂ) = val x + conj (val x) := by
  rw [val_conj]; simp only [val,trace,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(x.b:ℂ)*omega3_sum

def raw (h : Fin 3 → ℕ) : Eis :=
  scale (((-1:ℤ)^(h 1+h 2))*2^(h 0)) (unit (Fin.ofNat 3 (2*h 1+h 2)))

theorem val_raw (h : Fin 3 → ℕ) :
    val (raw h) = ∏ j : Fin 3, (1+omega3^j.val)^(h j) := by
  have h1 : 1+omega3 = -omega3^2 := by linear_combination omega3_sum
  have h2 : 1+omega3^2 = -omega3 := by linear_combination omega3_sum
  rw [raw,val_scale,val_unit,Fin.prod_univ_three]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.reduceFinMk, pow_zero, pow_one, one_add_one_eq_two]
  rw [show (2:Fin 3).val = 2 by decide,h1,h2]
  have ha : omega3^(Fin.ofNat 3 (2*h 1+h 2)).val = omega3^(2*h 1+h 2) := (pow_mod3 _).symm
  rw [ha,pow_add,pow_add omega3,pow_mul omega3]
  simp only [← neg_one_mul (omega3^2), ← neg_one_mul omega3, mul_pow]
  ring

end Eis
end CubeRecords
end

section
namespace CubeRecords
open Finset

abbrev Histogram := Fin 3 → ℕ
def hist (A : Finset ℕ) (f : ℕ → Fin 3) : Histogram :=
  fun i => (A.filter fun n => f n = i).card

def shift (b : Fin 3) (h : Histogram) : Histogram := fun i => h (i-b)

theorem hist_shift (A : Finset ℕ) (f : ℕ → Fin 3) (b : Fin 3) :
    hist A (fun n => b+f n) = shift b (hist A f) := by
  funext j
  unfold hist shift
  congr 1
  apply Finset.filter_congr
  intro n _
  change b + f n = j ↔ f n = j - b
  rw [eq_sub_iff_add_eq,add_comm]

theorem raw_hist (A : Finset ℕ) (f : ℕ → Fin 3) :
    ∏ n ∈ A, (1+omega3^(f n).val) = (Eis.raw (hist A f)).val := by
  rw [Eis.val_raw, ← Finset.prod_fiberwise' A f (fun j => 1+omega3^j.val)]
  simp [hist]

def numerator (h : Histogram) : Eis :=
  Eis.plus (Eis.plus (Eis.raw h) (Eis.raw (shift 1 h))) (Eis.raw (shift 2 h))

theorem numerator_eq (h : Histogram) : (numerator h).val = ∑ b : Fin 3, (Eis.raw (shift b h)).val := by
  rw [Fin.sum_univ_three]
  have h0 : shift 0 h = h := by funext i; simp [shift]
  simp [numerator,Eis.val_plus,h0]

theorem block_hist (A : Finset ℕ) (g : ℕ) (f : ℕ → Fin 3) :
    blockValue omega3 (fun n => omega3^(f n).val) g A =
      if g = 0 then (Eis.raw (hist A f)).val else (numerator (hist A f)).val / 3 := by
  classical
  by_cases gz : g=0
  · simp [blockValue,gz,raw_hist]
  · simp only [blockValue,gz,if_false,numerator_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [← root_add, raw_hist, hist_shift]

theorem norm_raw (h : Histogram) : ‖(Eis.raw h).val‖ = 2^(h 0) := by
  simp [Eis.raw,Eis.val_scale,Eis.val_unit,norm_mul,norm_pow,primitive.norm'_eq_one (by decide)]

theorem norm_block_le (g : ℕ) (hg : g ≠ 0) (A : Finset ℕ) (f : ℕ → Fin 3) :
    ‖blockValue omega3 (fun n => omega3^(f n).val) g A‖ ≤
      (∑ j : Fin 3, (2:ℝ)^(hist A f j)) / 3 := by
  rw [block_hist, if_neg hg,norm_div,numerator_eq]
  norm_num only [Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_raw,shift,zero_sub]
  exact le_of_eq (Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl)

theorem small_block (tag : ℕ → ℕ) (g : ℕ) (A : Finset ℕ) (w : ℕ → ℂ)
    (hg : g ≠ 0) (h : (bucket tag g A).card < 3) :
    blockValue omega3 w g (bucket tag g A) = 1 := by
  rw [blockValue_eq]
  have eq : blockChoices tag A g = {∅} := by
    ext S
    simp only [blockChoices,mem_filter,mem_powerset,hg,false_or,mem_singleton]
    constructor
    · rintro ⟨sub,div⟩
      have := Finset.card_le_card sub
      exact Finset.card_eq_zero.mp (by omega)
    · rintro rfl
      simp
  simp [eq]

end CubeRecords
end

section
namespace CubeRecords
namespace Eis

def power (x : Eis) : ℕ → Eis
  | 0 => ⟨1,0⟩
  | n+1 =>
    let half := power x ((n+1)/2)
    let sq := times half half
    if (n+1)%2=0 then sq else times sq x
termination_by n => n
decreasing_by omega

theorem val_power (x : Eis) (n : ℕ) : val (power x n) = val x ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [power,val]
    | succ k =>
      rw [power]
      split_ifs with even
      · rw [val_times, ih _ (by omega), ← pow_add]
        congr 1
        omega
      · rw [val_times,val_times,ih _ (by omega),← pow_add,← pow_succ]
        congr 1
        omega

end Eis

structure Shape where
  h0 : ℕ
  h1 : ℕ
  h2 : ℕ
  mult : ℕ

def Shape.histogram (s : Shape) : Histogram := ![s.h0,s.h1,s.h2]
def groupIntegral (s : Shape) : Eis :=
  let z := numerator s.histogram
  ⟨z.a / 3, z.b / 3⟩

def exactShape (s : Shape) : Bool :=
  let z := numerator s.histogram
  z.a % 3 == 0 && z.b % 3 == 0

theorem groupIntegral_val (s : Shape) (h : exactShape s = true) :
    (groupIntegral s).val = (numerator s.histogram).val / 3 := by
  obtain ⟨ha,hb⟩ := (show (numerator s.histogram).a % 3 = 0 ∧ (numerator s.histogram).b % 3 = 0 by
    simpa [exactShape] using h)
  let z := numerator s.histogram
  have ea : z.a/3*3 = z.a := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero ha)
  have eb : z.b/3*3 = z.b := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hb)
  change ((z.a / 3 : ℤ) : ℂ) + ((z.b / 3 : ℤ) : ℂ) * omega3 = _ / 3
  apply (eq_div_iff (by norm_num)).mpr
  change _ = (z.a:ℂ)+(z.b:ℂ)*omega3
  have pa : ((z.a/3:ℤ):ℂ)*3=z.a := by exact_mod_cast ea
  have pb : ((z.b/3:ℤ):ℂ)*3=z.b := by exact_mod_cast eb
  linear_combination pa + omega3*pb

def productShapes : List Shape → Eis
  | [] => ⟨1,0⟩
  | s :: ss => (Eis.power (groupIntegral s) s.mult).times (productShapes ss)

theorem val_productShapes (ss : List Shape) (h : ss.all exactShape) :
    (productShapes ss).val = (ss.map fun s => ((numerator s.histogram).val/3)^s.mult).prod := by
  induction ss with
  | nil => simp [productShapes,Eis.val]
  | cons s tail ih =>
    obtain ⟨hs,ht⟩ := (show exactShape s = true ∧ tail.all exactShape = true by simpa using h)
    simp [productShapes,Eis.val_times,Eis.val_power,ih ht,groupIntegral_val s hs]

end CubeRecords
end

section
namespace CubeRecords
open Finset

/-- Positive integers at most x coprime to every member of ps. -/
def unsieved (ps : List ℕ) (x : ℕ) :=
  (Finset.Icc 1 x).filter fun n => ∀ p ∈ ps, ¬p ∣ n

theorem mem_unsieved {ps : List ℕ} {x n : ℕ} :
    n ∈ unsieved ps x ↔ 0 < n ∧ n ≤ x ∧ ∀ p ∈ ps, ¬p ∣ n := by
  simp [unsieved,Nat.succ_le_iff,and_assoc]

theorem split_unsieved (ps : List ℕ) (p x : ℕ) (hp : 0 < p)
    (cop : ∀ q ∈ ps, Nat.Coprime q p) :
    (unsieved ps x).card = (unsieved (p::ps) x).card + (unsieved ps (x/p)).card := by
  let M := (unsieved ps (x/p)).image (p*·)
  have incl (n : ℕ) : n ∈ M ↔ n ∈ unsieved ps x ∧ p ∣ n := by
    constructor
    · rintro hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨jpos,jle,admiss⟩ := mem_unsieved.mp hj
      refine ⟨mem_unsieved.mpr ⟨Nat.mul_pos hp jpos,?_,?_⟩,dvd_mul_right ..⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp jle
      · intro q hq hdiv
        exact admiss q hq ((cop q hq).dvd_of_dvd_mul_left hdiv)
    · rintro ⟨hn, j,rfl⟩
      obtain ⟨pos,le,admiss⟩ := mem_unsieved.mp hn
      refine mem_image.mpr ⟨j,mem_unsieved.mpr ⟨Nat.pos_of_mul_pos_left pos,?_,?_⟩,rfl⟩
      · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using le)
      · intro q hq hdiv
        exact admiss q hq (dvd_mul_of_dvd_right hdiv _)
  have equival : unsieved ps x = unsieved (p::ps) x ∪ M := by
    ext n
    rw [mem_union,incl]
    simp only [mem_unsieved]
    simp only [List.mem_cons,forall_eq_or_imp]
    tauto
  have dis : Disjoint (unsieved (p::ps) x) M := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    exact (mem_unsieved.mp hn).2.2 p (by simp) ((incl n).mp hm).2
  rw [equival,Finset.card_union_of_disjoint dis]
  congr 1
  apply Finset.card_image_of_injective
  exact fun a b eq => Nat.eq_of_mul_eq_mul_left hp eq

/-- Legendre's sieve, with the starting point of the recursion at the largest prime. -/
def remaining : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => if x = 0 then 0 else
      if x < p then remaining ps x else remaining ps x - remaining ps (x/p)

theorem remaining_correct (ps : List ℕ) (pair : ps.Pairwise Nat.Coprime)
    (pos : ∀ p ∈ ps, 0<p) (x : ℕ) : remaining ps x = (unsieved ps x).card := by
  induction ps generalizing x with
  | nil => simp [remaining,unsieved,Nat.card_Icc]
  | cons p ps ih =>
    obtain ⟨cop,tail⟩ := List.pairwise_cons.mp pair
    have pp := pos p (by simp)
    have pspos : ∀ q ∈ ps, 0 < q := fun q hq => pos q (by simp [hq])
    have e := split_unsieved ps p x pp (fun q hq => (cop q hq).symm)
    have zero (ls : List ℕ) : unsieved ls 0 = ∅ := by simp [unsieved]
    rw [remaining]
    split_ifs with zx lt
    · simp [zx,zero]
    · rw [Nat.div_eq_of_lt lt,zero, Finset.card_empty,add_zero] at e
      exact (ih tail pspos x).trans e
    · rw [ih tail pspos,ih tail pspos,e]
      omega

end CubeRecords
end

section
namespace CubeRecords
/-- A set bit at every p-th position, up to 2^k positions in the progression. -/
def stripe (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let base := stripe p k; base ||| (base <<< (p*2^k))

theorem stripe_bit (p k i : ℕ) :
    (stripe p k).testBit i = true ↔ ∃ j < 2^k, i = p*j := by
  induction k generalizing i with
  | zero => simp [stripe,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ]
    constructor
    · rintro (⟨j,hj,h⟩|⟨large,j,hj,h⟩)
      · exact ⟨j,by omega,h⟩
      · refine ⟨2^k+j,by omega,?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨j,hj,rfl⟩
      by_cases small : j < 2^k
      · exact Or.inl ⟨j,small,rfl⟩
      · have ge : 2^k ≤ j := by omega
        exact Or.inr ⟨Nat.mul_le_mul_left p ge,j-2^k,by omega,(Nat.mul_sub p j (2^k)).symm⟩

def multiplesMask (N p : ℕ) := stripe p ((N/p).log2+1)
theorem multiplesMask_bit {N p i : ℕ} (hp : 0 < p) (hi : i < N) :
    (multiplesMask N p).testBit i = true ↔ p ∣ i := by
  rw [multiplesMask,stripe_bit]
  constructor
  · rintro ⟨j,_,e⟩
    exact ⟨j,e⟩
  · rintro ⟨j,rfl⟩
    refine ⟨j,?_,rfl⟩
    have le : j ≤ N/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hi.le)
    by_cases hz : N/p = 0
    · simp [hz] at *
      omega
    · exact lt_of_le_of_lt le ((Nat.log2_lt hz).mp (by omega))

def marked (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => multiplesMask N p ||| marked N ps

theorem marked_bit (N i : ℕ) (ps : List ℕ) (hi : i < N) (pos : ∀ p ∈ ps, 0<p) :
    (marked N ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ i := by
  induction ps with
  | nil => simp [marked]
  | cons p ps ih =>
    have hp := pos p (by simp)
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => pos q (by simp [hq])
    simp [marked,multiplesMask_bit hp hi,ih hps]

def smallList (L : ℕ) : List ℕ := (List.range (L+1)).filter Nat.Prime
theorem mem_smallList (p L : ℕ) : p ∈ smallList L ↔ p ≤ L ∧ p.Prime := by
  simp [smallList,Nat.lt_succ_iff]
def primeMask (N L : ℕ) :=
  ((2^N-1) ^^^ marked N (smallList L)) &&& ((2^N-1) ^^^ (2^(L+1)-1))

theorem primeMask_bit {N L i : ℕ} (hi : i < N) (hmax : N ≤ (L+1)^2) (hl : 1 ≤ L) :
    (primeMask N L).testBit i = true ↔ L < i ∧ i.Prime := by
  have pos : ∀ p ∈ smallList L, 0<p := fun p hp => ((mem_smallList p L).mp hp).2.pos
  have m := marked_bit N i (smallList L) hi pos
  simp only [primeMask,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_xor,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    Nat.not_lt]
  have hdiv : (marked N (smallList L)).testBit i = false ↔ ¬∃ p ∈ smallList L, p ∣ i := by
    simpa using not_congr m
  rw [hdiv]
  constructor
  · rintro ⟨none,large⟩
    refine ⟨by omega,?_⟩
    by_contra np
    have sq := Nat.minFac_sq_le_self (show 0 < i by omega) np
    have small : i.minFac ≤ L := by
      by_contra! h
      have hh := Nat.mul_le_mul (show L+1 ≤ i.minFac by omega) (show L+1 ≤ i.minFac by omega)
      nlinarith
    exact none ⟨_,(mem_smallList _ _).mpr ⟨small,Nat.minFac_prime (by omega)⟩,Nat.minFac_dvd _⟩
  · rintro ⟨large,prime⟩
    refine ⟨?_,by omega⟩
    rintro ⟨p,hp,dvd⟩
    obtain ⟨small,pp⟩ := (mem_smallList _ _).mp hp
    have e := (Nat.prime_dvd_prime_iff_eq pp prime).mp dvd
    omega

end CubeRecords
end

section
namespace CubeRecords
open Finset

/-- Count a power-of-two window, dropping empty halves at once. -/
def pop : ℕ → ℕ → ℕ
  | 0,x => if x.testBit 0 then 1 else 0
  | k+1,x =>
    if x=0 then 0 else
    let width := 2^k
    pop k (x % 2^width) + pop k (x >>> width)

theorem pop_sum (k x : ℕ) :
    pop k x = ∑ i ∈ range (2^k), if x.testBit i then 1 else 0 := by
  induction k generalizing x with
  | zero => simp only [pop,pow_zero,Finset.sum_range_one]
  | succ k ih =>
    rw [pop]
    split_ifs with zero
    · simp [zero]
    have e : 2^(k+1) = 2^k+2^k := by omega
    dsimp only
    rw [e,Finset.sum_range_add,ih,ih]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    · simp

def countBits (x low length : ℕ) : ℕ :=
  pop (length.log2+1) ((x >>> low) % 2^length)

theorem countBits_sum (x low length : ℕ) :
    countBits x low length =
      ∑ i ∈ range length, if x.testBit (low+i) then 1 else 0 := by
  rw [countBits,pop_sum]
  have sub : length ≤ 2^(length.log2+1) := by
    by_cases h : length=0
    · simp [h]
    · exact ((Nat.log2_lt h).mp (by omega)).le
  rw [← Nat.add_sub_of_le sub,Finset.sum_range_add]
  have zero : ∑ j ∈ range (2^(length.log2+1)-length),
      (if (((x >>> low) % 2^length).testBit (length+j)) then 1 else 0 : ℕ) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp
  rw [zero,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

theorem countPrimes_eq {N L lo len : ℕ} (hN : N ≤ (L+1)^2) (hl : 1 ≤ L) (bound : lo+len ≤ N) :
    countBits (primeMask N L) lo len = ((Finset.range len).filter
      (fun i => L < lo+i ∧ (lo+i).Prime)).card := by
  rw [countBits_sum,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  simp [primeMask_bit (N:=N) (L:=L) (i:=lo+i) (by omega) hN hl]

end CubeRecords
end

section
namespace CubeRecords
open Finset
abbrev Choices := List (ℕ × Fin 3)
def palette (a b c : Fin 3) : Choices := [(7,c),(5,b),(3,1),(2,a)]

def tally : ℕ → Choices → ℕ → Fin 3 → ℕ
  | 0, _, _, _ => 0
  | k+1, ps, x, i =>
    if x = 0 then 0 else
    match ps with
    | [] => if i = 0 then 1 else 0
    | (p,d) :: qs => tally k qs x i + tally k ps (x/p) (i-d)

def band (ps : Choices) (a b : ℕ) (i : Fin 3) :=
  tally 25 ps b i - tally 25 ps a i

def peak (h : Histogram) := max (h 0) (max (h 1) (h 2))

abbrev weight (t : Coeff) := label (smallPrimes 735) t
theorem weight_mul (t : Coeff) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight t (x*y) = weight t x + weight t y := by
  simp only [weight,label,Nat.factorization_mul hx hy,Finsupp.add_apply,Nat.add_mul,
    Finset.sum_add_distrib,Fin.ofNat_eq_cast]
  apply Fin.ext
  simp [Fin.val_add,Fin.val_natCast,Nat.add_mod]

@[simp] theorem weight_one (t : Coeff) : weight t 1 = 0 := by
  simp [weight,label,Fin.ofNat_eq_cast]

theorem weight_prime (t : Coeff) {p : ℕ} (hp : p ∈ smallPrimes 735) :
    weight t p = t ⟨p,hp⟩ := by
  have pp := (mem_filter.mp hp).2
  unfold weight label
  rw [Finset.sum_eq_single (⟨p,hp⟩ : smallPrimes 735)]
  · simp [pp.factorization_self,Fin.ofNat_eq_cast]
  · intro j _ hj
    have ne : j.val ≠ p := fun e => hj (Subtype.ext e)
    simp [pp.factorization,Finsupp.single_eq_of_ne ne]
  · simp

def restricted (qs : List ℕ) (x : ℕ) :=
  (Icc 1 x).filter fun n => n.primeFactors ⊆ qs.toFinset

theorem mem_restricted {qs : List ℕ} {n x : ℕ} :
    n ∈ restricted qs x ↔ 0 < n ∧ n ≤ x ∧ ∀ q ∈ n.primeFactors, q ∈ qs := by
  simp only [restricted,mem_filter,mem_Icc,Nat.succ_le_iff,Finset.subset_iff,List.mem_toFinset,and_assoc]

def aligns (t : Coeff) (ps : Choices) :=
  ∀ p d, (p,d) ∈ ps → Nat.Prime p ∧ weight t p = d

theorem split_restricted (t : Coeff) (p : ℕ) (hp : p.Prime) (qs : List ℕ)
    (fresh : p ∉ qs) (x : ℕ) (i : Fin 3) :
    hist (restricted (p::qs) x) (weight t) i =
      hist (restricted qs x) (weight t) i +
      hist (restricted (p::qs) (x/p)) (weight t) (i - weight t p) := by
  let A := (restricted (p::qs) x).filter fun n => weight t n = i
  have left : A.filter (fun n => ¬p ∣ n) =
      (restricted qs x).filter (fun n => weight t n = i) := by
    ext n
    simp only [A,mem_filter,mem_restricted,List.mem_cons]
    constructor
    · rintro ⟨⟨⟨pos,le,h⟩,e⟩,nd⟩
      refine ⟨⟨pos,le,fun q hq => (h q hq).resolve_left ?_⟩,e⟩
      rintro rfl
      exact nd (Nat.dvd_of_mem_primeFactors hq)
    · rintro ⟨⟨pos,le,h⟩,e⟩
      exact ⟨⟨⟨pos,le,fun q hq => Or.inr (h q hq)⟩,e⟩,
        fun hd => fresh (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩))⟩
  have iff_mul (n : ℕ) :
      p*n ∈ A ↔ n ∈ (restricted (p::qs) (x/p)).filter (fun u => weight t u = i-weight t p) := by
    by_cases hn : n=0
    · simp [A,hn,mem_restricted]
    simp only [A,mem_filter,mem_restricted,Nat.primeFactors_mul hp.ne_zero hn,
      hp.primeFactors,mem_union,mem_singleton,List.mem_cons,
      weight_mul t hp.ne_zero hn,eq_sub_iff_add_eq,Nat.le_div_iff_mul_le hp.pos]
    rw [Nat.mul_comm n p,add_comm (weight t n)]
    have pos := Nat.pos_of_ne_zero hn
    have pp := Nat.mul_pos hp.pos pos
    grind
  unfold hist
  rw [← left,← Finset.card_filter_add_card_filter_not (s:=A) (p ∣ ·),add_comm]
  apply congrArg (Nat.add _)
  symm
  apply Finset.card_bij (fun n _ => p*n)
  · exact fun n hn => mem_filter.mpr ⟨(iff_mul n).mpr hn,dvd_mul_right ..⟩
  · exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hp.pos eq
  · intro m hm
    obtain ⟨mem, n, rfl⟩ := mem_filter.mp hm
    exact ⟨n,(iff_mul n).mp mem,rfl⟩

theorem tally_eq (t : Coeff) (k : ℕ) (ps : Choices) (x : ℕ) (i : Fin 3)
    (ok : aligns t ps) (nd : (ps.map Prod.fst).Nodup)
    (fuel : x * 2^ps.length < 2^k) :
    tally k ps x i = hist (restricted (ps.map Prod.fst) x) (weight t) i := by
  induction k generalizing ps x i with
  | zero =>
    have : x = 0 := by
      by_contra h
      have := Nat.mul_pos (Nat.pos_of_ne_zero h) (show 0 < 2^ps.length by positivity)
      omega
    simp [this,hist,restricted,tally]
  | succ k ih =>
    rw [tally.eq_def]
    dsimp only
    by_cases h : x=0
    · simp [h,hist,restricted]
    rw [if_neg h]
    cases ps with
    | nil =>
      have one : restricted [] x = {1} := by
        ext n
        simp [restricted,Nat.primeFactors_eq_empty]
        omega
      simp [one,hist,Finset.filter_singleton,eq_comm] <;> split <;> simp
    | cons hd qs =>
      obtain ⟨p,d⟩ := hd
      obtain ⟨hp,he⟩ := ok p d (by simp)
      have oks : aligns t qs := fun u v huv => ok u v (by simp [huv])
      simp only [List.map_cons,List.nodup_cons] at nd
      simp only [List.length_cons,pow_succ] at fuel
      have f1 : x * 2^qs.length < 2^k := by rw [← Nat.mul_assoc] at fuel; omega
      have f2 : (x/p) * 2^(List.length ((p,d)::qs)) < 2^k := by
        rw [List.length_cons,pow_succ,mul_left_comm]
        have le : x / p * 2 ≤ x := (Nat.mul_le_mul_left _ hp.two_le).trans (Nat.div_mul_le_self x p)
        rw [mul_comm (2^qs.length)]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le) f1
      dsimp only
      rw [ih qs x i oks nd.2 f1,ih _ _ _ ok (List.nodup_cons.mpr nd) f2,
        List.map_cons,split_restricted t p hp _ nd.1 x i,he]

theorem restricted_size :
    (restricted [7,5,3,2] 540536).card = 1093 := by
  let ps : Choices := [(7,0),(5,0),(3,0),(2,0)]
  have z (n : ℕ) : weight 0 n = 0 := by simp [weight,label,Fin.ofNat_eq_cast]
  have ok : aligns 0 ps := by
    intro p d h
    simp [ps] at h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨by decide,z _⟩
  have e := tally_eq 0 25 ps 540536 0 ok (by decide) (by decide)
  have v : tally 25 ps 540536 0 = 1093 := by unfold ps; decide +kernel
  rw [v] at e
  simpa [ps,hist,z] using e.symm
end CubeRecords
end

section
namespace CubeRecords
open Finset
def packed : ℕ → Choices → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, ps, x =>
    if x = 0 then 0 else
    if x = 1 then 1 else
    match ps with
    | [] => 1
    | (p,d) :: qs => packed k qs x + ((2048^d.val * packed k ps (x/p)) % 8589934591)

def bins (ps : Choices) (a b : ℕ) (i : Fin 3) :=
  ((packed 25 ps b - packed 25 ps a)/2048^i.val)%2048

def enc (h : Histogram) := h 0 + 2048 * h 1 + 4194304 * h 2

theorem enc_rotate (h : Histogram) (small : ∀ i, h i ≤ 1093) (d : Fin 3) :
    (2048^d.val * enc h) % 8589934591 = enc (fun i => h (i-d)) := by
  have a := small 0
  have b := small 1
  have c := small 2
  fin_cases d
  · change (1 * enc h) % 8589934591 = h 0 + 2048*h 1 + 4194304*h 2
    unfold enc
    omega
  · change (2048 * enc h) % 8589934591 = h 2 + 2048*h 0 + 4194304*h 1
    unfold enc
    omega
  · change (4194304 * enc h) % 8589934591 = h 1 + 2048*h 2 + 4194304*h 0
    unfold enc
    omega

theorem enc_sub (g h : Histogram) (le : ∀ i, g i ≤ h i) (small : ∀ i, h i ≤ 1093)
    (j : Fin 3) : (enc h - enc g) / 2048^j.val % 2048 = h j - g j := by
  have a := small 0
  have b := small 1
  have c := small 2
  have u := le 0
  have v := le 1
  have w := le 2
  fin_cases j
  · change (enc h - enc g) / 1 % 2048 = h 0 - g 0
    unfold enc
    omega
  · change (enc h - enc g) / 2048 % 2048 = h 1 - g 1
    unfold enc
    omega
  · change (enc h - enc g) / 4194304 % 2048 = h 2 - g 2
    unfold enc
    omega

def smooth7 := restricted [7,5,3,2]
theorem hist_small (t : Coeff) (qs : List ℕ) {x : ℕ} (hx : x ≤ 540536)
    (sub : ∀ q ∈ qs, q ∈ [7,5,3,2]) (j : Fin 3) :
    hist (restricted qs x) (weight t) j ≤ 1093 := by
  rw [← restricted_size]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨pos,le,h⟩ := mem_restricted.mp (mem_filter.mp hn).1
  exact mem_restricted.mpr ⟨pos,le.trans hx,fun q hq => sub q (h q hq)⟩

theorem packed_eq (t : Coeff) (k : ℕ) (ps : Choices) (x : ℕ)
    (ok : aligns t ps) (nd : (ps.map Prod.fst).Nodup)
    (fuel : x * 2^ps.length < 2^k) (hx : x ≤ 540536)
    (sub : ∀ q ∈ ps.map Prod.fst, q ∈ [7,5,3,2]) :
    packed k ps x = enc (hist (restricted (ps.map Prod.fst) x) (weight t)) := by
  induction k generalizing ps x with
  | zero =>
    have : x = 0 := by
      by_contra h
      have := Nat.mul_pos (Nat.pos_of_ne_zero h) (show 0 < 2^ps.length by positivity)
      omega
    simp [this,hist,restricted,packed,enc]
  | succ k ih =>
    rw [packed.eq_def]
    dsimp only
    by_cases h : x=0
    · simp [h,hist,restricted,enc]
    rw [if_neg h]
    have one (A : Finset ℕ) (ha : A = {1}) : enc (hist A (weight t)) = 1 := by
      norm_num [ha,hist,Finset.filter_singleton,enc]
      decide
    by_cases ho : x=1
    · rw [if_pos ho]
      symm
      apply one
      ext n
      simp only [ho,mem_restricted,mem_singleton]
      constructor
      · intro h'; omega
      rintro rfl
      simp
    rw [if_neg ho]
    cases ps with
    | nil =>
      symm
      apply one
      ext n
      simp [restricted,Nat.primeFactors_eq_empty]
      omega
    | cons hd qs =>
      obtain ⟨p,d⟩ := hd
      obtain ⟨hp,he⟩ := ok p d (by simp)
      have oks : aligns t qs := fun u v huv => ok u v (by simp [huv])
      have subs : ∀ q ∈ qs.map Prod.fst, q ∈ [7,5,3,2] :=
        fun q hq => sub q (by simp [hq])
      have nds := nd
      simp only [List.map_cons,List.nodup_cons] at nd
      simp only [List.length_cons,pow_succ] at fuel
      have f1 : x * 2^qs.length < 2^k := by rw [← Nat.mul_assoc] at fuel; omega
      have f2 : (x/p) * 2^(List.length ((p,d)::qs)) < 2^k := by
        rw [List.length_cons,pow_succ,mul_left_comm]
        have le : x / p * 2 ≤ x := (Nat.mul_le_mul_left _ hp.two_le).trans (Nat.div_mul_le_self x p)
        rw [mul_comm (2^qs.length)]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le) f1
      have dx := (Nat.div_le_self x p).trans hx
      dsimp only
      rw [ih qs x oks nd.2 f1 hx subs,ih _ _ ok nds f2 dx sub,
        enc_rotate _ (hist_small t _ dx sub)]
      simp only [enc,List.map_cons,split_restricted t p hp _ nd.1 x,he]
      omega

theorem bins_eq (t : Coeff) (ps : Choices) (ok : aligns t ps)
    (eq : ps.map Prod.fst = [7,5,3,2]) {a b : ℕ} (le : a ≤ b) (hb : b ≤ 540536)
    (i : Fin 3) : bins ps a b i = band ps a b i := by
  have nd : (ps.map Prod.fst).Nodup := by rw [eq]; decide
  have sub : ∀ q ∈ ps.map Prod.fst, q ∈ [7,5,3,2] := fun q hq => eq ▸ hq
  have fuel (x : ℕ) (hx : x ≤ 540536) : x * 2^ps.length < 2^25 := by
    have e : ps.length = 4 := by rw [← List.length_map (f:=Prod.fst),eq]; rfl
    rw [e]; omega
  have mono (j : Fin 3) : hist (restricted (ps.map Prod.fst) a) (weight t) j ≤
      hist (restricted (ps.map Prod.fst) b) (weight t) j := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro n hn
    obtain ⟨pos,l,m⟩ := mem_restricted.mp hn
    exact mem_restricted.mpr ⟨pos,l.trans le,m⟩
  have ha := le.trans hb
  rw [bins,packed_eq t _ _ _ ok nd (fuel _ hb) hb sub, packed_eq t _ _ _ ok nd (fuel _ ha) ha sub,
      enc_sub _ _ mono (hist_small t _ hb sub),band,tally_eq t _ _ _ _ ok nd (fuel _ hb),
      tally_eq t _ _ _ _ ok nd (fuel _ ha)]
end CubeRecords
end

section
namespace CubeRecords
def spans0 : List (ℕ × ℕ) := [(1, 1), (11, 11), (13, 13), (17, 17), (19, 19), (23, 23), (29, 29), (31, 31), (37, 37), (41, 41), (43, 43), (47, 47), (53, 53), (59, 59), (61, 61), (67, 67), (71, 71), (73, 73), (79, 79), (83, 83)]
def spans20 : List (ℕ × ℕ) := [(89, 89), (97, 98), (101, 102), (103, 104), (106, 107), (109, 110), (113, 114), (121, 122), (126, 128), (129, 131), (137, 137), (138, 139), (143, 143), (149, 150), (151, 153), (157, 157), (161, 166), (167, 168), (169, 171), (173, 175)]
def spans40 : List (ℕ × ℕ) := [(179, 180), (181, 183), (186, 187), (191, 193), (197, 200), (209, 211), (221, 222), (223, 225), (226, 229), (230, 234), (239, 240), (241, 241), (246, 247), (251, 257), (263, 263), (269, 270), (271, 275), (276, 278), (279, 281), (282, 285)]
def spans60 : List (ℕ × ℕ) := [(289, 300), (307, 308), (309, 312), (313, 315), (316, 317), (318, 321), (322, 333), (334, 337), (338, 343), (345, 351), (352, 357), (358, 360), (361, 367), (371, 375), (376, 386), (387, 393), (394, 400), (401, 402), (403, 408), (409, 417)]
def spans80 : List (ℕ × ℕ) := [(418, 422), (430, 432), (433, 441), (442, 444), (445, 450), (451, 459), (460, 469), (470, 476), (477, 480), (481, 482), (483, 500), (501, 514), (515, 525), (526, 527), (528, 536), (541, 551), (557, 563), (564, 571), (573, 600), (601, 603)]
def spans100 : List (ℕ × ℕ) := [(604, 612), (613, 617), (618, 625), (626, 643), (644, 667), (668, 675), (676, 689), (690, 703), (704, 714), (716, 720), (721, 735), (736, 741), (742, 750), (751, 772), (773, 787), (788, 800), (801, 804), (805, 834), (835, 844), (845, 857)]
def spans120 : List (ℕ × ℕ) := [(859, 864), (865, 900), (901, 919), (920, 938), (939, 953), (954, 965), (966, 1000), (1002, 1029), (1030, 1055), (1056, 1072), (1073, 1081), (1082, 1103), (1104, 1112), (1113, 1126), (1127, 1201), (1207, 1225), (1226, 1251), (1252, 1286), (1288, 1334), (1335, 1351)]
def spans140 : List (ℕ × ℕ) := [(1352, 1378), (1379, 1407), (1408, 1429), (1431, 1441), (1442, 1501), (1502, 1544), (1545, 1575), (1576, 1608), (1609, 1668), (1669, 1689), (1690, 1715), (1717, 1801), (1802, 1838), (1839, 1876), (1877, 1930), (1931, 2001), (2003, 2111), (2112, 2144), (2146, 2162), (2163, 2206)]
def spans160 : List (ℕ × ℕ) := [(2207, 2224), (2225, 2252), (2253, 2402), (2403, 2413), (2414, 2502), (2503, 2573), (2575, 2702), (2703, 2757), (2758, 2815), (2816, 2859), (2861, 3002), (3004, 3088), (3089, 3217), (3218, 3336), (3337, 3378), (3379, 3603), (3604, 3677), (3678, 3753), (3754, 3860), (3861, 4003)]
def spans180 : List (ℕ × ℕ) := [(4005, 4222), (4223, 4289), (4291, 4324), (4325, 4504), (4505, 4826), (4827, 5004), (5006, 5147), (5149, 5405), (5406, 5515), (5516, 5630), (5631, 6005), (6007, 6434), (6436, 6673), (6674, 6756), (6757, 7207), (7208, 7507), (7508, 7721), (7722, 8445), (8446, 8579), (8581, 9008)]
def spans200 : List (ℕ × ℕ) := [(9010, 9652), (9653, 10009), (10011, 10810), (10811, 11031), (11032, 11261), (11262, 12011), (12013, 12869), (12871, 13513), (13514, 15014), (15016, 15443), (15444, 16891), (16892, 18017), (18019, 19304), (19305, 20019), (20021, 21621), (21622, 22522), (22523, 25739), (25741, 27026), (27027, 30029), (30031, 33783)]
def spans220 : List (ℕ × ℕ) := [(33784, 36035), (36037, 38609), (38610, 45044), (45046, 54053), (54054, 60059), (60061, 67567), (67568, 77219), (77220, 90089), (90091, 108107), (108108, 135134), (135135, 180178), (180179, 180180), (180181, 270268), (270269, 540536)]
def spans := spans0 ++ spans20 ++ spans40 ++ spans60 ++ spans80 ++ spans100 ++ spans120 ++ spans140 ++ spans160 ++ spans180 ++ spans200 ++ spans220

def mass (r : ℕ × ℕ) := remaining [7,5,3,2] r.2 - remaining [7,5,3,2] (r.1-1)
def upper (ps : Choices) (r : ℕ × ℕ) := bins ps (180180/r.2) (540536/r.1)
def totalBound (ps : Choices) := (spans.map fun r => mass r * peak (upper ps r)).sum

def allowance (a b c : Fin 3) : ℕ :=
  match a.val*9+b.val*3+c.val with
  | 0 => 249477
  | 1 => 229027
  | 2 => 226553
  | 3 => 225136
  | 4 => 240333
  | 5 => 226549
  | 6 => 222804
  | 7 => 220907
  | 8 => 225126
  | 9 => 211691
  | 10 => 205039
  | 11 => 214266
  | 12 => 211346
  | 13 => 221839
  | 14 => 230335
  | 15 => 230377
  | 16 => 218766
  | 17 => 243814
  | 18 => 218204
  | 19 => 200306
  | 20 => 204922
  | 21 => 223823
  | 22 => 218473
  | 23 => 208791
  | 24 => 199695
  | 25 => 195523
  | 26 => 197672
  | _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap000 : totalBound (palette 0 0 0) = 249477 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap001 : totalBound (palette 0 0 1) = 229027 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap002 : totalBound (palette 0 0 2) = 226553 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap010 : totalBound (palette 0 1 0) = 225136 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap011 : totalBound (palette 0 1 1) = 240333 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap012 : totalBound (palette 0 1 2) = 226549 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap020 : totalBound (palette 0 2 0) = 222804 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap021 : totalBound (palette 0 2 1) = 220907 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap022 : totalBound (palette 0 2 2) = 225126 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap100 : totalBound (palette 1 0 0) = 211691 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap101 : totalBound (palette 1 0 1) = 205039 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap102 : totalBound (palette 1 0 2) = 214266 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap110 : totalBound (palette 1 1 0) = 211346 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap111 : totalBound (palette 1 1 1) = 221839 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap112 : totalBound (palette 1 1 2) = 230335 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap120 : totalBound (palette 1 2 0) = 230377 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap121 : totalBound (palette 1 2 1) = 218766 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap122 : totalBound (palette 1 2 2) = 243814 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap200 : totalBound (palette 2 0 0) = 218204 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap201 : totalBound (palette 2 0 1) = 200306 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap202 : totalBound (palette 2 0 2) = 204922 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap210 : totalBound (palette 2 1 0) = 223823 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap211 : totalBound (palette 2 1 1) = 218473 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap212 : totalBound (palette 2 1 2) = 208791 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap220 : totalBound (palette 2 2 0) = 199695 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap221 : totalBound (palette 2 2 1) = 195523 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap222 : totalBound (palette 2 2 2) = 197672 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem cap_all (a b c : Fin 3) : totalBound (palette a b c) = allowance a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact cap000
  · exact cap001
  · exact cap002
  · exact cap010
  · exact cap011
  · exact cap012
  · exact cap020
  · exact cap021
  · exact cap022
  · exact cap100
  · exact cap101
  · exact cap102
  · exact cap110
  · exact cap111
  · exact cap112
  · exact cap120
  · exact cap121
  · exact cap122
  · exact cap200
  · exact cap201
  · exact cap202
  · exact cap210
  · exact cap211
  · exact cap212
  · exact cap220
  · exact cap221
  · exact cap222
end CubeRecords
end

section
namespace CubeRecords
open Finset

abbrev wheel : List ℕ := [7,5,3,2]
abbrev rough (x : ℕ) := unsieved wheel x
abbrev countR (x : ℕ) := remaining wheel x

theorem countR_eq (x : ℕ) : countR x = (rough x).card :=
  remaining_correct wheel (by decide) (by decide) x

theorem rough_mono {a b : ℕ} (h : a ≤ b) : rough a ⊆ rough b := by
  intro r hr
  obtain ⟨pos,le,m⟩ := mem_unsieved.mp hr
  exact mem_unsieved.mpr ⟨pos,le.trans h,m⟩

theorem smooth_mono {a b : ℕ} (h : a ≤ b) : smooth7 a ⊆ smooth7 b := by
  intro s hs
  obtain ⟨pos,le,m⟩ := mem_restricted.mp hs
  exact mem_restricted.mpr ⟨pos,le.trans h,m⟩

def factors (a b : ℕ) := smooth7 b \ smooth7 a

theorem mem_factors {s a b : ℕ} :
    s ∈ factors a b ↔ a < s ∧ s ≤ b ∧ ∀ q ∈ s.primeFactors, q ∈ wheel := by
  simp only [factors,mem_sdiff,smooth7,mem_restricted,wheel]
  grind

theorem factors_sub {a b c d : ℕ} (l : c ≤ a) (u : b ≤ d) :
    factors a b ⊆ factors c d := by
  intro s hs
  obtain ⟨le,hi,k⟩ := mem_factors.mp hs
  exact mem_factors.mpr ⟨lt_of_le_of_lt l le,hi.trans u,k⟩

theorem hist_mono (f : ℕ → Fin 3) {s t : Finset ℕ} (h : s ⊆ t) (i : Fin 3) :
    hist s f i ≤ hist t f i :=
  card_le_card (filter_subset_filter _ h)

theorem bins_hist (t : Coeff) (ps : Choices) (ok : aligns t ps)
    (eq : ps.map Prod.fst = wheel) {a b : ℕ} (le : a ≤ b) (hb : b ≤ 540536) :
    bins ps a b = hist (factors a b) (weight t) := by
  have nd : (ps.map Prod.fst).Nodup := by rw [eq]; decide
  have fuel (x : ℕ) (hx : x ≤ 540536) : x * 2^ps.length < 2^25 := by
    have e : ps.length = 4 := by rw [← List.length_map (f:=Prod.fst),eq]; rfl
    rw [e]; omega
  funext i
  rw [bins_eq t ps ok eq le hb,band,tally_eq t _ _ _ _ ok nd (fuel _ hb),
    tally_eq t _ _ _ _ ok nd (fuel _ (le.trans hb)),eq]
  have sub := filter_subset_filter (fun s => weight t s = i) (smooth_mono le)
  change #((smooth7 b).filter _) - #((smooth7 a).filter _) = _
  rw [← card_sdiff_of_subset sub]
  unfold hist
  congr 1
  ext s
  simp only [factors,mem_sdiff,mem_filter]
  tauto

def layer (r : ℕ) := factors (180180/r) (540536/r)
def picture (t : Coeff) (r : ℕ) := hist (layer r) (weight t)

theorem mem_layer {s r : ℕ} (hr : 0 < r) :
    s ∈ layer r ↔ 180180 < s*r ∧ s*r ≤ 540536 ∧ ∀ q ∈ s.primeFactors, q ∈ wheel := by
  rw [layer,mem_factors,Nat.div_lt_iff_lt_mul hr,Nat.le_div_iff_mul_le hr]

theorem peak_le {h : Histogram} {n : ℕ} (le : ∀ i, h i ≤ n) : peak h ≤ n :=
  max_le (le _) (max_le (le _) (le _))
theorem le_peak (h : Histogram) (i : Fin 3) : h i ≤ peak h := by
  unfold peak
  fin_cases i
  · exact le_max_left ..
  · exact le_trans (le_max_left ..) (le_max_right ..)
  · exact le_trans (le_max_right ..) (le_max_right ..)

theorem palette_ok (t : Coeff) (h3 : t idx3 = 1) :
    aligns t (palette (weight t 2) (weight t 5) (weight t 7)) := by
  have h : weight t 3 = 1 := (weight_prime t idx3.property).trans h3
  intro p d hp
  simp [palette] at hp
  rcases hp with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨by decide,rfl⟩
  · exact ⟨by decide,rfl⟩
  · exact ⟨by decide,h⟩
  · exact ⟨by decide,rfl⟩

end CubeRecords
end

section
namespace CubeRecords
open Finset
def covers : ℕ → List (ℕ × ℕ) → Bool
  | l, [] => l == 540536
  | l, r::rs => decide (l < r.1 ∧ r.1 ≤ r.2 ∧ r.2 ≤ 540536) &&
    countR l == countR (r.1-1) && covers r.2 rs

theorem scan (f : ℕ → ℕ) (g : ℕ × ℕ → ℕ) (P : ℕ → Prop) (l : ℕ)
    (rs : List (ℕ × ℕ)) (cover : covers l rs)
    (bnd : ∀ r ∈ rs, 0 < r.1 → r.1 ≤ r.2 → r.2 ≤ 540536 →
      ∀ n : ℕ, r.1 ≤ n → n ≤ r.2 → f n ≤ g r ∧ P n) :
    (∑ n ∈ rough 540536, f n) ≤ (∑ n ∈ rough l, f n) +
      (rs.map fun r => (countR r.2 - countR (r.1-1)) * g r).sum ∧
    ∀ n ∈ rough 540536, l < n → P n := by
  induction rs generalizing l with
  | nil =>
    simp [covers] at cover
    subst l
    simp only [List.map_nil,List.sum_nil,add_zero,le_refl,true_and]
    exact fun n hn h => (h.not_ge (mem_unsieved.mp hn).2.1).elim
  | cons r rs ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cover
    obtain ⟨⟨⟨lt,le,m⟩,eq⟩,cv⟩ := cover
    have same : rough l = rough (r.1-1) := by
      apply eq_of_subset_of_card_le (rough_mono (by omega))
      rw [← countR_eq,← countR_eq,eq]
    obtain ⟨a,b⟩ := ih _ cv (fun s hs => bnd s (by simp [hs]))
    have bh := bnd r (by simp) (by omega) le m
    constructor
    · have incl : rough (r.1-1) ⊆ rough r.2 := rough_mono (by omega)
      have small : (∑ n ∈ rough r.2 \ rough (r.1-1), f n) ≤
          (countR r.2 - countR (r.1-1)) * g r := by
        rw [countR_eq,countR_eq,← card_sdiff_of_subset incl,← smul_eq_mul]
        apply sum_le_card_nsmul
        intro n hn
        obtain ⟨hn1,hn2⟩ := mem_sdiff.mp hn
        obtain ⟨p,h,k⟩ := mem_unsieved.mp hn1
        exact (bh n (by
          by_contra! h'
          exact hn2 (mem_unsieved.mpr ⟨p,by omega,k⟩)) h).1
      rw [same,List.map_cons,List.sum_cons]
      have iden := sum_sdiff (f:=f) incl
      omega
    · intro n hn hl
      by_cases up : r.2 < n
      · exact b n hn up
      · have out : n ∉ rough l := fun e => hl.not_ge (mem_unsieved.mp e).2.1
        rw [same] at out
        obtain ⟨p,_,k⟩ := mem_unsieved.mp hn
        exact (bh n (by
          by_contra! h'
          exact out (mem_unsieved.mpr ⟨p,by omega,k⟩)) (by omega)).2

end CubeRecords
end

section
namespace CubeRecords
open Finset
def discounts : ℕ := 34027692258595450962578122300503206250757112943518187319029944300198756253293788449686839533357640153494820226414263412681855812533361621029190416380511591574178621217809270985183251725050821572668037842280683044843169833366725890533414903604506551092915057011117102237585863061303388995732736008186427073951094191549700815532128369207488328835666119249046651722185583977879742101482523142255260192345251973928350928128924782891132062312786866588269993187308308552193455585359374590026366836486042170262772371579329669959325407626527008259296669295988129423128464809575700514818800760687890483741909879149540345323952515394246696501029558079806580659369939728343474523727197741940585950192269091568438195471164250686594240318933087324663989992491547813928387263524735644218184480791651759583821153121988771273187263855035522249772005832600760786697701317084523588726465642029639532809064682983957240269825008444600027199901832
def rate (i : ℕ) := discounts / 8^i % 8
def slot (r : ℕ) := min (540536/r) 1024
def loss (r : ℕ) := if 180179 ≤ r ∧ r ≤ 180180 then 0 else rate (slot r)

def maxRate (i : ℕ) : ℕ → ℕ
 | 0 => rate i
 | k+1 => max (maxRate i k) (rate (i+(k+1)))
def ceilingRate (r : ℕ × ℕ) :=
  if 180179 ≤ r.1 ∧ r.2 ≤ 180180 then 0
  else maxRate (slot r.2) (slot r.1 - slot r.2)

def lower (r : ℕ × ℕ) := bins (palette 0 0 0) (180180/r.1) (540536/r.2)
def soundRate (r : ℕ × ℕ) : Bool :=
  let u := upper (palette 0 0 0) r
  decide (180180/r.1 ≤ 540536/r.2 ∧ ceilingRate r + max (u 1) (u 2) ≤ lower r 0)

def roughList := (List.range 736).filter fun r => decide (0 < r ∧ ∀ p ∈ wheel, ¬p ∣ r)
def pairCost (p r : ℕ) := if p ∣ r then 0 else min (loss r) (loss (r*p))
def discount (p : ℕ) := (roughList.map (pairCost p)).sum
def floorLoss (p : ℕ) := if p < 29 then 610 else 220

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem covered : covers 0 spans := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem checkedRates : spans.all soundRate := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem checkedLoss : (smallList 735).all (fun p => decide (p ≤ 7 ∨ floorLoss p ≤ discount p)) := by
  decide +kernel
end CubeRecords
end

section
namespace CubeRecords
open Finset
theorem rate_max (i k j : ℕ) (l : i ≤ j) (u : j ≤ i+k) :
    rate j ≤ maxRate i k := by
  induction k with
  | zero =>
    have : j = i := by omega
    simp [this,maxRate]
  | succ k ih =>
    rw [maxRate]
    by_cases h : j ≤ i+k
    · exact (ih h).trans (le_max_left ..)
    · rw [show j=i+(k+1) by omega]
      exact le_max_right ..

theorem loss_le (r : ℕ × ℕ) (n : ℕ) (pos : 0 < r.1) (l : r.1 ≤ n) (u : n ≤ r.2) :
    loss n ≤ ceilingRate r := by
  rw [loss,ceilingRate]
  split_ifs with h h' h'
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · have a : slot r.2 ≤ slot n :=
      min_le_min_right _ (Nat.div_le_div_left u (pos.trans_le l))
    have b : slot n ≤ slot r.1 :=
      min_le_min_right _ (Nat.div_le_div_left l pos)
    exact rate_max _ _ _ a (by omega)

theorem span_upper (t : Coeff) (ps : Choices) (ok : aligns t ps)
    (eq : ps.map Prod.fst = wheel) (r : ℕ × ℕ) (n : ℕ)
    (pos : 0 < r.1) (l : r.1 ≤ n) (u : n ≤ r.2) (i : Fin 3) :
    picture t n i ≤ upper ps r i := by
  have a : 180180/r.2 ≤ 180180/n := Nat.div_le_div_left u (pos.trans_le l)
  have b : 540536/n ≤ 540536/r.1 := Nat.div_le_div_left l pos
  have c : 180180/n ≤ 540536/n := Nat.div_le_div_right (by decide)
  rw [upper,bins_hist t _ ok eq (a.trans (c.trans b)) (Nat.div_le_self ..)]
  exact hist_mono _ (factors_sub a b) _

theorem total_cap (t : Coeff) (h3 : t idx3 = 1) :
    (∑ n ∈ rough 540536, peak (picture t n)) ≤
      allowance (weight t 2) (weight t 5) (weight t 7) := by
  let ps := palette (weight t 2) (weight t 5) (weight t 7)
  have H := scan (fun n => peak (picture t n)) (fun r => peak (upper ps r))
    (fun _ => True) 0 spans covered (by
      intro r _ pos _ _ n l u
      exact ⟨peak_le fun i => (span_upper t ps (palette_ok t h3) rfl r n pos l u i).trans
        (le_peak _ i),trivial⟩)
  have z : rough 0 = ∅ := by simp [rough,unsieved]
  rw [z,sum_empty,zero_add] at H
  rw [← cap_all]
  exact H.1

def quiet (t : Coeff) := weight t 2 = 0 ∧ weight t 5 = 0 ∧ weight t 7 = 0
theorem quiet_ok (t : Coeff) (h3 : t idx3 = 1) (q : quiet t) : aligns t (palette 0 0 0) := by
  simpa only [q.1,q.2.1,q.2.2] using palette_ok t h3

theorem margin (t : Coeff) (h3 : t idx3 = 1) (q : quiet t) :
    ∀ n ∈ rough 540536, loss n + max (picture t n 1) (picture t n 2) ≤ picture t n 0 := by
  let P (n : ℕ) := loss n + max (picture t n 1) (picture t n 2) ≤ picture t n 0
  have H := scan (fun _ => 0) (fun _ => 0) P 0 spans covered (by
    intro r hr pos _ _ n l u
    refine ⟨le_rfl,?_⟩
    have chk := List.all_eq_true.mp checkedRates r hr
    simp only [soundRate,decide_eq_true_eq] at chk
    have ok := quiet_ok t h3 q
    have hu := span_upper t _ ok rfl r n pos l u
    apply (Nat.add_le_add (loss_le r n pos l u) (max_le_max (hu 1) (hu 2))).trans
    apply chk.2.trans
    rw [lower,bins_hist t _ ok rfl chk.1 (Nat.div_le_self ..)]
    exact hist_mono _ (factors_sub (Nat.div_le_div_left l pos)
      (Nat.div_le_div_left u (pos.trans_le l))) _)
  exact fun n hn => H.2 n hn (mem_unsieved.mp hn).1

end CubeRecords
end

section
namespace CubeRecords
open Finset
abbrev tag := largeTag 735
abbrev outer := rough 540536
def whole := Ioc 180180 540536
def blocks (g : ℕ) := bucket tag g whole
def stems (g : ℕ) := bucket tag g outer
def budget (t : Coeff) (g : ℕ) := ∑ r ∈ stems g, peak (picture t r)
def largePs := (Ioc 735 540536).filter Nat.Prime
def groupKeys := insert 0 largePs

theorem mem_blocks {g n : ℕ} : n ∈ blocks g ↔ (180180 < n ∧ n ≤ 540536) ∧ tag n = g := by
  simp only [blocks,bucket,whole,mem_filter,mem_Ioc]
theorem mem_stems {g n : ℕ} : n ∈ stems g ↔ n ∈ outer ∧ tag n = g := mem_filter

theorem tag_good {n : ℕ} (p : 0 < n) (l : n ≤ 540536) : tag n ∈ groupKeys := by
  by_cases e : tag n = 0
  · simp [groupKeys,e]
  obtain ⟨h,h'⟩ := mem_filter.mp (tag_mem (L:=735) p (by omega) e)
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h',
    (Nat.le_of_dvd p (Nat.dvd_of_mem_primeFactors h)).trans l⟩,Nat.prime_of_mem_primeFactors h⟩)

theorem budget_sum (t : Coeff) : ∑ g ∈ groupKeys, budget t g =
    ∑ r ∈ outer, peak (picture t r) := by
  apply sum_fiberwise_of_maps_to (g:=tag)
  intro n hn
  obtain ⟨p,h,_⟩ := mem_unsieved.mp hn
  exact tag_good p h

theorem split_exists (n : ℕ) (hn : 0 < n) :
    ∃ r ∈ rough n, ∃ s : ℕ, (∀ q ∈ s.primeFactors, q ∈ wheel) ∧ s*r = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases rem : ∀ q ∈ wheel, ¬q ∣ n
    · exact ⟨n,mem_unsieved.mpr ⟨hn,le_rfl,rem⟩,1,by simp,one_mul _⟩
    push Not at rem
    obtain ⟨p,hp,m,h⟩ := rem
    have pr := (show ∀ q ∈ wheel, Nat.Prime q by decide) p hp
    subst n
    have hm := Nat.pos_of_mul_pos_left hn
    have lt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt hm
    obtain ⟨r,hr,s,hs,e⟩ := ih m lt hm
    refine ⟨r,rough_mono lt.le hr,p*s,?_,by rw [mul_assoc,e]⟩
    have sp : 0 < s := Nat.pos_of_mul_pos_right (e.symm ▸ hm)
    rw [Nat.primeFactors_mul pr.ne_zero sp.ne',pr.primeFactors]
    intro q hq
    rcases mem_union.mp hq with hq|hq
    · rwa [mem_singleton.mp hq]
    · exact hs q hq

theorem layer_coprime {r s u : ℕ} (hr : r ∈ outer) (hs : s ∈ layer u) :
    r.Coprime s := by
  obtain ⟨_,_,a⟩ := mem_unsieved.mp hr
  obtain ⟨b,_,h⟩ := mem_factors.mp hs
  exact Nat.coprime_of_dvd fun p hp d d' =>
    a p (h p (Nat.mem_primeFactors.mpr ⟨hp,d',(Nat.zero_le _ |>.trans_lt b).ne'⟩)) d

theorem layer_tag {r s : ℕ} (hr : r ∈ outer) (hs : s ∈ layer r) : tag (s*r) = tag r := by
  have pos := (mem_unsieved.mp hr).1
  obtain ⟨a,_,h⟩ := mem_factors.mp hs
  have e : largeFactors 735 (s*r) = largeFactors 735 r := by
    ext q
    simp only [largeFactors,Nat.primeFactors_mul (Nat.zero_le _ |>.trans_lt a).ne' pos.ne',mem_filter,mem_union]
    have sm : q ∈ s.primeFactors → q ≤ 735 :=
      fun hq => (show ∀ p ∈ wheel, p ≤ 735 by decide) q (h q hq)
    grind
  unfold tag largeTag
  rw [e]

theorem layer_unique {r s u v : ℕ} (hr : r ∈ outer) (hu : u ∈ outer)
    (hs : s ∈ layer r) (hv : v ∈ layer u) (eq : s*r = v*u) : r = u := by
  apply Nat.dvd_antisymm
  · exact (layer_coprime hr hv).dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ s)
  · exact (layer_coprime hu hs).dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left _ v)
theorem hist_layers (t : Coeff) (g : ℕ) (i : Fin 3) :
    hist (blocks g) (weight t) i = ∑ r ∈ stems g, picture t r (i-weight t r) := by
  let S := fun r => (layer r).filter fun s => weight t s = i - weight t r
  change _ = ∑ r ∈ stems g, #(S r)
  rw [← card_sigma]
  symm
  apply card_bij (fun z _ => z.2 * z.1)
  · rintro ⟨r,s⟩ h
    obtain ⟨hm,hs⟩ := mem_sigma.mp h
    obtain ⟨hr,he⟩ := mem_stems.mp hm
    obtain ⟨k,e⟩ := mem_filter.mp hs
    have pos := (mem_unsieved.mp hr).1
    obtain ⟨l,u,_⟩ := (mem_layer pos).mp k
    refine mem_filter.mpr ⟨mem_blocks.mpr ⟨⟨l,u⟩,(layer_tag hr k).trans he⟩,?_⟩
    exact (weight_mul t (Nat.pos_of_mul_pos_right (lt_trans (by decide : 0 < 180180) l)).ne' pos.ne').trans
      (eq_sub_iff_add_eq.mp e)
  · rintro ⟨r,s⟩ h ⟨u,v⟩ k eq
    obtain ⟨hr,hs⟩ := mem_sigma.mp h
    obtain ⟨hu,hv⟩ := mem_sigma.mp k
    have m := (mem_stems.mp hr).1
    have e : r = u := layer_unique m (mem_stems.mp hu).1 (mem_filter.mp hs).1 (mem_filter.mp hv).1 eq
    subst u
    have es : s = v := Nat.eq_of_mul_eq_mul_right (mem_unsieved.mp m).1 eq
    subst v
    rfl
  · intro n hn
    obtain ⟨hb,w⟩ := mem_filter.mp hn
    obtain ⟨⟨l,u⟩,e⟩ := mem_blocks.mp hb
    obtain ⟨r,hr,s,hs,rfl⟩ := split_exists n (by omega)
    have h := rough_mono u hr
    have pos := (mem_unsieved.mp h).1
    have k := (mem_layer pos).mpr ⟨l,u,hs⟩
    have sp : 0 < s := Nat.pos_of_mul_pos_right (show 0 < s*r by omega)
    refine ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_stems.mpr ⟨h,(layer_tag h k).symm.trans e⟩,
      mem_filter.mpr ⟨k,eq_sub_iff_add_eq.mpr ?_⟩⟩,rfl⟩
    exact (weight_mul t sp.ne' pos.ne').symm.trans w

theorem hist_budget (t : Coeff) (g : ℕ) (i : Fin 3) :
    hist (blocks g) (weight t) i ≤ budget t g := by
  rw [hist_layers]
  exact sum_le_sum fun r _ => le_peak _ _
end CubeRecords
end

section
namespace CubeRecords
open Finset
def paired (p : ℕ) := (rough 735).filter fun r => ¬p ∣ r

theorem discount_eq (p : ℕ) :
    discount p = ∑ r ∈ paired p, min (loss r) (loss (r*p)) := by
  have n : roughList.Nodup := List.nodup_range.filter _
  have e : roughList.toFinset = rough 735 := by
    ext r
    simp only [List.mem_toFinset,roughList,List.mem_filter,List.mem_range,decide_eq_true_eq,rough,mem_unsieved]
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,by omega,c⟩,fun ⟨a,b,c⟩ => ⟨by omega,a,c⟩⟩
  rw [discount,← List.sum_toFinset _ n,e,paired,sum_filter]
  exact sum_congr rfl fun r _ => by simp [pairCost,ite_not]

theorem good_small {r : ℕ} (h : r ∈ rough 735) : r ∈ stems 0 := by
  obtain ⟨pos,le,_⟩ := mem_unsieved.mp h
  refine mem_stems.mpr ⟨rough_mono (by decide) h,?_⟩
  by_contra e
  obtain ⟨m,gt⟩ := mem_filter.mp (tag_mem (L:=735) pos (by omega) e)
  exact gt.not_ge ((Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors m)).trans le)

theorem rough_mul {r p : ℕ} (h : r ∈ rough 735) (hp : p.Prime) (large : 7 < p)
    (l : p ≤ 735) : r*p ∈ outer := by
  obtain ⟨pos,le,hr⟩ := mem_unsieved.mp h
  refine mem_unsieved.mpr ⟨Nat.mul_pos pos hp.pos,(Nat.mul_le_mul le l).trans (by decide),?_⟩
  intro q hq d
  have qp := (show ∀ q ∈ wheel, Nat.Prime q by decide) q hq
  have eq := (Nat.prime_dvd_prime_iff_eq qp hp).mp ((qp.dvd_mul.mp d).resolve_left (hr q hq))
  have small := (show ∀ q ∈ wheel, q ≤ 7 by decide) q hq
  omega

theorem good_mul {r p : ℕ} (h : r ∈ rough 735) (hp : p.Prime) (large : 7 < p)
    (l : p ≤ 735) : r*p ∈ stems 0 := by
  have hm := rough_mul h hp large l
  obtain ⟨pos,le,_⟩ := mem_unsieved.mp hm
  obtain ⟨rp,rl,_⟩ := mem_unsieved.mp h
  refine mem_stems.mpr ⟨hm,?_⟩
  by_contra e
  obtain ⟨m,gt⟩ := mem_filter.mp (tag_mem (L:=735) pos (by omega) e)
  have q := Nat.prime_of_mem_primeFactors m
  rcases q.dvd_mul.mp (Nat.dvd_of_mem_primeFactors m) with d|d
  · exact gt.not_ge ((Nat.le_of_dvd rp d).trans rl)
  · exact gt.not_ge ((Nat.le_of_dvd hp.pos d).trans l)

def penalty (t : Coeff) (r : ℕ) := if weight t r = 0 then 0 else loss r
theorem penalty_lower (t : Coeff) {p : ℕ} (hp : p.Prime) (large : 7 < p) (l : p ≤ 735)
    (act : weight t p ≠ 0) : floorLoss p ≤ ∑ r ∈ stems 0, penalty t r := by
  have lb : floorLoss p ≤ discount p := by
    have e := List.all_eq_true.mp checkedLoss p ((mem_smallList _ _).mpr ⟨l,hp⟩)
    exact (of_decide_eq_true e).resolve_left large.not_ge
  have sub : paired p ∪ (paired p).image (· * p) ⊆ stems 0 := by
    intro n hn
    rcases mem_union.mp hn with hr|hr
    · exact good_small (mem_filter.mp hr).1
    obtain ⟨r,h,rfl⟩ := mem_image.mp hr
    exact good_mul (mem_filter.mp h).1 hp large l
  have dis : Disjoint (paired p) ((paired p).image (· * p)) := by
    apply disjoint_left.mpr
    intro n hn h
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hn).2 (dvd_mul_left ..)
  apply le_trans lb
  apply le_trans _ (sum_le_sum_of_subset sub)
  rw [discount_eq,sum_union dis,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e),
    ← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have pos := (mem_unsieved.mp (mem_filter.mp hr).1).1
  by_cases z : weight t r = 0
  · simpa [penalty,z,weight_mul t pos.ne' hp.ne_zero,act] using min_le_right (loss r) (loss (r*p))
  · exact (min_le_left _ _).trans ((show loss r = penalty t r by simp [penalty,z]).le.trans
      (Nat.le_add_right ..))

theorem smooth_loss (t : Coeff) (h3 : t idx3 = 1) (q : quiet t)
    {p : ℕ} (hp : p.Prime) (large : 7 < p) (l : p ≤ 735)
    (act : weight t p ≠ 0) :
    hist (blocks 0) (weight t) 0 + floorLoss p ≤ budget t 0 := by
  rw [hist_layers]
  apply (Nat.add_le_add_left (penalty_lower t hp large l act) _).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have e := margin t h3 q r (mem_stems.mp hr).1
  have pr := le_peak (picture t r) 0
  unfold penalty
  generalize weight t r = j
  fin_cases j
  · exact le_peak (picture t r) 0
  · change picture t r 2 + loss r ≤ _
    omega
  · change picture t r 1 + loss r ≤ _
    omega
end CubeRecords
end

section
namespace CubeRecords
open Finset
def loQ (p : ℕ) := 180180/p
def hiQ (p : ℕ) := 540536/p
def quotients (p : ℕ) := Ioc (loQ p) (hiQ p)
theorem large_iff {p : ℕ} : p ∈ largePs ↔ (735 < p ∧ p ≤ 540536) ∧ p.Prime := by
  simp only [largePs,mem_filter,mem_Ioc]
theorem tag_iff {n p : ℕ} (hp : p ∈ largePs) (hn : 0 < n) (le : n ≤ 540536) :
    tag n = p ↔ p ∣ n := by
  obtain ⟨⟨lt,_⟩,pr⟩ := large_iff.mp hp
  constructor
  · intro h
    have m := tag_mem (L:=735) hn (by omega) (show tag n ≠ 0 from h.trans_ne pr.ne_zero)
    change tag n ∈ largeFactors 735 n at m
    rw [h] at m
    exact Nat.dvd_of_mem_primeFactors (mem_filter.mp m).1
  · exact fun d => largeTag_eq hn (by omega) (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,d,hn.ne'⟩,lt⟩)

theorem weight_large (t : Coeff) {p : ℕ} (hp : p ∈ largePs) : weight t p = 0 := by
  obtain ⟨⟨lt,_⟩,pr⟩ := large_iff.mp hp
  have z (q : smallPrimes 735) : p.factorization q.val = 0 := by
    have l := mem_range.mp (mem_filter.mp q.property).1
    rw [pr.factorization,Finsupp.single_eq_of_ne (by omega : q.val ≠ p)]
  simp [weight,label,z,Fin.ofNat_eq_cast]

theorem quotient_iff {p j : ℕ} (hp : p ∈ largePs) :
    j*p ∈ blocks p ↔ j ∈ quotients p := by
  have pos := (large_iff.mp hp).2.pos
  rw [mem_blocks,quotients,mem_Ioc,loQ,hiQ,Nat.div_lt_iff_lt_mul pos,Nat.le_div_iff_mul_le pos]
  exact ⟨And.left,fun h => ⟨h,(tag_iff hp (by omega) h.2).mpr (dvd_mul_left ..)⟩⟩

theorem block_size {p : ℕ} (hp : p ∈ largePs) :
    (blocks p).card = hiQ p - loQ p := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun j _ => j*p)
  · exact fun j h => (quotient_iff hp).mpr h
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (large_iff.mp hp).2.pos h
  · intro n hn
    obtain ⟨⟨l,u⟩,e⟩ := mem_blocks.mp hn
    obtain ⟨j,rfl⟩ := (tag_iff hp (by omega) u).mp e
    rw [mul_comm] at hn ⊢
    exact ⟨j,(quotient_iff hp).mp hn,rfl⟩

theorem block_label (t : Coeff) {p j : ℕ} (hp : p ∈ largePs) (hj : j ∈ quotients p) :
    weight t (j*p) = weight t j := by
  have lt := (mem_Ioc.mp hj).1
  have pos := (Nat.zero_le _).trans_lt lt
  rw [weight_mul t pos.ne' (large_iff.mp hp).2.ne_zero,weight_large t hp,add_zero]

theorem block_picture (t : Coeff) {p : ℕ} (hp : p ∈ largePs) :
    hist (blocks p) (weight t) = hist (quotients p) (weight t) := by
  funext i
  symm
  unfold hist
  apply card_bij (fun j _ => j*p)
  · intro j h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(quotient_iff hp).mpr m,(block_label t hp m).trans e⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (large_iff.mp hp).2.pos h
  · intro n hn
    obtain ⟨k,w⟩ := mem_filter.mp hn
    obtain ⟨⟨l,u⟩,e⟩ := mem_blocks.mp k
    obtain ⟨j,rfl⟩ := (tag_iff hp (by omega) u).mp e
    rw [mul_comm] at k w ⊢
    have m := (quotient_iff hp).mp k
    exact ⟨j,mem_filter.mpr ⟨m,(block_label t hp m).symm.trans w⟩,rfl⟩

noncomputable def piece (t : Coeff) (g : ℕ) :=
  blockValue omega3 (charValue omega3 (smallPrimes 735) t) g (blocks g)
theorem piece_eq (t : Coeff) (g : ℕ) :
    piece t g = if g = 0 then (Eis.raw (hist (blocks g) (weight t))).val
      else (numerator (hist (blocks g) (weight t))).val / 3 := by
  have e : charValue omega3 (smallPrimes 735) t = fun n => omega3^(weight t n).val :=
    funext (charValue_label _ _)
  rw [piece,e,block_hist]

theorem extra_left : 180179 ∈ largePs :=
  large_iff.mpr ⟨by decide,by norm_num1⟩
theorem extra_right : 180181 ∈ largePs :=
  large_iff.mpr ⟨by decide,by norm_num1⟩

theorem common_sub : common ⊆ whole := by
  intro n hn
  simp [common] at hn
  simp [whole]
  omega

theorem same_block (g : ℕ) (a : g ≠ 180179) (b : g ≠ 180181) :
    bucket tag g common = blocks g := by
  ext n
  rw [bucket,mem_filter,mem_blocks]
  refine ⟨fun h => ⟨mem_Ioc.mp (common_sub h.1),h.2⟩,?_⟩
  rintro ⟨⟨l,u⟩,e⟩
  refine ⟨?_,e⟩
  have p := (tag_iff extra_left (by omega : 0 < n) u).not.mp (e.trans_ne a)
  have q := (tag_iff extra_right (by omega : 0 < n) u).not.mp (e.trans_ne b)
  simp [common]
  omega

theorem window_product (t : Coeff) :
    windowValue 735 common t = ∏ g ∈ groupKeys, piece t g := by
  let w := charValue omega3 (smallPrimes 735) t
  let f := fun g => blockValue omega3 w g (bucket tag g common)
  have sub : common.image tag ⊆ groupKeys := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    have e := mem_Ioc.mp (common_sub hn)
    exact tag_good (by omega) e.2
  change (∏ g ∈ common.image tag, f g) = _
  rw [prod_subset sub (f:=f) (by
    intro g _ h
    have z : bucket tag g common = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨m,e⟩ := mem_filter.mp hn
      exact h (mem_image.mpr ⟨n,m,e⟩)
    simp [f,z,blockValue,Fin.sum_univ_three]
    <;> norm_num)]
  apply prod_congr rfl
  intro g _
  by_cases ex : g = 180179 ∨ g = 180181
  · have nz : g ≠ 0 := by omega
    have small : (blocks g).card < 3 := by
      rcases ex with rfl|rfl
      · rw [block_size extra_left]; decide
      · rw [block_size extra_right]; decide
    have incl : bucket tag g common ⊆ blocks g := filter_subset_filter _ common_sub
    exact (small_block tag g common w nz ((card_le_card incl).trans_lt small)).trans
      (small_block tag g whole w nz small).symm
  · simp only [not_or] at ex
    simp only [f,same_block g ex.1 ex.2,piece,w]

theorem zero_abs (t : Coeff) :
    ‖piece t 0‖ = 2^(hist (blocks 0) (weight t) 0) := by
  rw [piece_eq,if_pos rfl,norm_raw]

theorem windowsplit (t : Coeff) :
    windowValue 735 common t = piece t 0 * ∏ p ∈ largePs, piece t p := by
  rw [window_product,groupKeys,prod_insert (by simp [largePs])]

end CubeRecords
end

section
namespace CubeRecords
def rows0 : List (ℕ × ℕ) := [(738, 0), (739, 1), (742, 0), (743, 1), (750, 0), (751, 1), (755, 0), (757, 1), (760, 0), (761, 1), (768, 0), (769, 1), (772, 0), (773, 1), (786, 0), (787, 1), (796, 0), (797, 1), (807, 0), (809, 1), (810, 0), (811, 1)]
def rows22 : List (ℕ × ℕ) := [(820, 0), (821, 1), (822, 0), (823, 1), (826, 0), (827, 1), (829, 1), (838, 0), (839, 1), (852, 0), (853, 1), (856, 0), (857, 1), (858, 0), (859, 1), (862, 0), (863, 1), (876, 0), (877, 1), (880, 0), (881, 1), (883, 1)]
def rows44 : List (ℕ × ℕ) := [(886, 0), (887, 1), (906, 0), (908, 1), (910, 0), (911, 1), (917, 0), (919, 1), (928, 0), (930, 1), (936, 0), (938, 1), (940, 0), (941, 1), (946, 0), (948, 1), (951, 0), (953, 1), (966, 0), (968, 1), (970, 0), (972, 1)]
def rows66 : List (ℕ × ℕ) := [(975, 0), (977, 1), (982, 0), (984, 1), (990, 0), (991, 1), (995, 0), (997, 1), (1008, 0), (1010, 1), (1012, 0), (1014, 1), (1017, 0), (1019, 1), (1021, 1), (1029, 0), (1031, 1), (1033, 1), (1037, 0), (1039, 1), (1047, 0), (1049, 1)]
def rows88 : List (ℕ × ℕ) := [(1051, 1), (1059, 0), (1061, 1), (1064, 1), (1068, 0), (1070, 1), (1085, 0), (1087, 1), (1089, 0), (1091, 1), (1092, 0), (1094, 1), (1096, 0), (1098, 1), (1100, 0), (1103, 1), (1107, 0), (1109, 1), (1116, 0), (1119, 1), (1121, 0), (1123, 1)]
def rows110 : List (ℕ × ℕ) := [(1128, 0), (1130, 1), (1150, 0), (1152, 1), (1154, 1), (1162, 0), (1164, 1), (1170, 0), (1172, 1), (1180, 0), (1182, 1), (1185, 0), (1187, 1), (1190, 0), (1193, 1), (1198, 0), (1201, 1), (1211, 0), (1214, 1), (1217, 1), (1222, 0), (1225, 1)]
def rows132 : List (ℕ × ℕ) := [(1228, 0), (1231, 2), (1236, 0), (1239, 1), (1248, 0), (1251, 1), (1257, 0), (1259, 1), (1274, 0), (1277, 1), (1280, 1), (1283, 1), (1287, 0), (1290, 1), (1293, 1), (1296, 0), (1299, 1), (1302, 1), (1305, 1), (1308, 1), (1318, 0), (1321, 2)]
def rows154 : List (ℕ × ℕ) := [(1324, 0), (1328, 1), (1358, 0), (1361, 1), (1365, 0), (1368, 1), (1371, 0), (1375, 1), (1378, 0), (1382, 1), (1396, 0), (1400, 1), (1407, 0), (1411, 1), (1422, 0), (1426, 1), (1429, 2), (1430, 0), (1433, 1), (1437, 0), (1441, 1), (1445, 0)]
def rows176 : List (ℕ × ℕ) := [(1449, 1), (1453, 2), (1456, 0), (1460, 1), (1468, 0), (1472, 1), (1480, 0), (1484, 2), (1489, 2), (1493, 1), (1497, 0), (1501, 1), (1509, 0), (1514, 1), (1522, 0), (1526, 1), (1531, 1), (1540, 0), (1544, 1), (1548, 0), (1553, 2), (1557, 0)]
def rows198 : List (ℕ × ℕ) := [(1562, 1), (1566, 0), (1571, 2), (1575, 0), (1580, 1), (1585, 1), (1594, 0), (1599, 1), (1603, 1), (1608, 1), (1613, 2), (1618, 0), (1623, 2), (1628, 1), (1633, 0), (1637, 1), (1653, 0), (1658, 1), (1663, 1), (1668, 1), (1673, 1), (1689, 0)]
def rows220 : List (ℕ × ℕ) := [(1694, 1), (1699, 2), (1705, 0), (1710, 1), (1716, 0), (1721, 1), (1726, 1), (1732, 0), (1738, 1), (1743, 1), (1749, 1), (1754, 1), (1760, 1), (1772, 0), (1778, 1), (1783, 1), (1789, 2), (1795, 0), (1801, 1), (1807, 0), (1813, 1), (1820, 0)]
def rows242 : List (ℕ × ℕ) := [(1826, 1), (1832, 1), (1844, 0), (1851, 1), (1857, 0), (1863, 1), (1870, 1), (1876, 2), (1883, 2), (1889, 1), (1896, 0), (1903, 1), (1910, 1), (1916, 1), (1930, 0), (1937, 2), (1944, 0), (1951, 2), (1972, 0), (1979, 2), (1980, 0), (1987, 1)]
def rows264 : List (ℕ × ℕ) := [(1994, 1), (2001, 2), (2002, 0), (2009, 1), (2016, 1), (2024, 1), (2032, 2), (2039, 1), (2047, 0), (2055, 1), (2063, 1), (2071, 1), (2078, 0), (2087, 3), (2095, 1), (2103, 1), (2111, 1), (2119, 1), (2128, 0), (2136, 2), (2144, 3), (2145, 0)]
def rows286 : List (ℕ × ℕ) := [(2153, 1), (2162, 1), (2170, 0), (2179, 1), (2197, 0), (2206, 1), (2215, 2), (2224, 1), (2233, 0), (2242, 2), (2252, 2), (2261, 0), (2271, 2), (2280, 1), (2290, 2), (2300, 2), (2309, 1), (2310, 0), (2319, 1), (2329, 0), (2339, 2), (2340, 0)]
def rows308 : List (ℕ × ℕ) := [(2350, 2), (2360, 2), (2370, 0), (2381, 3), (2391, 2), (2402, 2), (2413, 1), (2423, 2), (2434, 0), (2445, 2), (2456, 1), (2468, 2), (2479, 2), (2502, 0), (2514, 1), (2525, 1), (2537, 1), (2549, 3), (2561, 2), (2574, 0), (2586, 1), (2598, 2)]
def rows330 : List (ℕ × ℕ) := [(2611, 1), (2623, 2), (2636, 1), (2649, 1), (2662, 2), (2675, 2), (2689, 4), (2702, 2), (2716, 3), (2729, 2), (2730, 0), (2743, 2), (2757, 2), (2771, 1), (2772, 0), (2786, 1), (2800, 3), (2815, 2), (2830, 1), (2844, 3), (2859, 2), (2860, 0)]
def rows352 : List (ℕ × ℕ) := [(2875, 1), (2890, 2), (2906, 2), (2921, 2), (2937, 1), (2953, 2), (2969, 3), (2986, 1), (3002, 2), (3003, 0), (3019, 2), (3036, 1), (3053, 3), (3071, 2), (3088, 2), (3106, 1), (3124, 3), (3142, 1), (3161, 0), (3179, 3), (3198, 3), (3217, 3)]
def rows374 : List (ℕ × ℕ) := [(3236, 2), (3256, 2), (3275, 3), (3295, 0), (3316, 4), (3336, 4), (3357, 2), (3378, 4), (3399, 2), (3421, 2), (3442, 1), (3464, 4), (3465, 0), (3487, 2), (3509, 2), (3532, 4), (3556, 4), (3579, 3), (3603, 3), (3627, 4), (3652, 3), (3677, 4)]
def rows396 : List (ℕ × ℕ) := [(3702, 3), (3727, 3), (3753, 2), (3779, 4), (3806, 3), (3833, 3), (3860, 3), (3888, 3), (3916, 3), (3945, 6), (3974, 2), (4003, 3), (4004, 0), (4033, 5), (4064, 3), (4094, 4), (4095, 0), (4126, 2), (4157, 6), (4190, 2), (4222, 4), (4256, 5)]
def rows418 : List (ℕ × ℕ) := [(4289, 6), (4290, 0), (4324, 1), (4359, 5), (4394, 3), (4430, 4), (4467, 5), (4504, 3), (4542, 5), (4580, 4), (4619, 4), (4620, 0), (4659, 7), (4700, 4), (4741, 5), (4783, 3), (4826, 7), (4869, 2), (4913, 5), (4959, 7), (5004, 7), (5005, 0)]
def rows440 : List (ℕ × ℕ) := [(5051, 6), (5099, 5), (5147, 5), (5148, 0), (5197, 6), (5247, 5), (5299, 5), (5351, 6), (5405, 4), (5459, 9), (5460, 0), (5515, 7), (5572, 7), (5630, 4), (5689, 10), (5750, 8), (5812, 5), (5875, 11), (5939, 7), (6005, 3), (6006, 0), (6073, 9)]
def rows462 : List (ℕ × ℕ) := [(6142, 8), (6213, 8), (6285, 9), (6359, 11), (6434, 8), (6435, 0), (6512, 6), (6591, 10), (6673, 8), (6756, 9), (6842, 12), (6929, 9), (6930, 0), (7019, 13), (7112, 8), (7207, 9), (7304, 10), (7404, 9), (7507, 12), (7613, 16), (7721, 12), (7833, 11)]
def rows484 : List (ℕ × ℕ) := [(7949, 14), (8067, 9), (8189, 14), (8190, 0), (8315, 16), (8445, 13), (8579, 12), (8580, 0), (8718, 18), (8861, 18), (9008, 15), (9009, 0), (9161, 17), (9319, 17), (9483, 22), (9652, 17), (9827, 19), (10009, 20), (10010, 0), (10198, 21), (10394, 21), (10598, 19)]
def rows506 : List (ℕ × ℕ) := [(10810, 23), (11031, 22), (11261, 25), (11500, 25), (11750, 22), (12011, 31), (12012, 0), (12284, 29), (12570, 32), (12869, 31), (12870, 0), (13183, 37), (13513, 32), (13859, 36), (13860, 0), (14224, 35), (14609, 38), (15014, 45), (15015, 0), (15443, 49), (15898, 48), (16379, 47)]
def rows528 : List (ℕ × ℕ) := [(16380, 0), (16891, 49), (17436, 57), (18017, 60), (18018, 0), (18639, 65), (19304, 58), (20019, 75), (20020, 0), (20789, 79), (21621, 87), (22522, 88), (23501, 96), (24569, 111), (25739, 109), (25740, 0), (27026, 130), (28449, 133), (30029, 152), (30030, 0), (31796, 170), (33783, 200)]
def rows550 : List (ℕ × ℕ) := [(36035, 210), (36036, 0), (38609, 239), (41579, 280), (45044, 330), (45045, 0), (49139, 374), (54053, 454), (60059, 557), (60060, 0), (67567, 670), (77219, 853), (90089, 1141), (90090, 0), (108107, 1558), (135134, 2304), (180178, 3765), (180180, 1), (270268, 7310), (540536, 20947)]
def slabs := rows0 ++ rows22 ++ rows44 ++ rows66 ++ rows88 ++ rows110 ++ rows132 ++ rows154 ++ rows176 ++ rows198 ++ rows220 ++ rows242 ++ rows264 ++ rows286 ++ rows308 ++ rows330 ++ rows352 ++ rows374 ++ rows396 ++ rows418 ++ rows440 ++ rows462 ++ rows484 ++ rows506 ++ rows528 ++ rows550

def verifySlabs (mask : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | l, [] => l == 540536
  | l, (h,m)::rs =>
      decide (l < h ∧ h ≤ 540536) && (m == 0 || (loQ (l+1) == loQ h && hiQ (l+1) == hiQ h)) &&
      countBits mask (l+1) (h-l) == m && verifySlabs mask h rs
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem slab_cert : verifySlabs (primeMask 540537 735) 735 slabs := by decide +kernel
end CubeRecords
end

section
namespace CubeRecords
open Finset
def primesIn (l h : ℕ) := (Ioc l h).filter Nat.Prime
theorem prime_interval {l h : ℕ} (a : 735 ≤ l) (b : l < h) (c : h ≤ 540536) :
    (primesIn l h).card = countBits (primeMask 540537 735) (l+1) (h-l) := by
  rw [countPrimes_eq (by decide) (by decide) (by omega)]
  symm
  apply card_bij (fun i _ => l+1+i)
  · intro i hi
    simp only [mem_filter,mem_range] at hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hi.2.2⟩
  · intro i _ j _ e; omega
  · intro n hn
    obtain ⟨m,pr⟩ := mem_filter.mp hn
    obtain ⟨lt,le⟩ := mem_Ioc.mp m
    refine ⟨n-(l+1),mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩,by omega⟩
    rwa [show l+1+(n-(l+1))=n by omega]

theorem quotient_const {p l h : ℕ} (lpos : 735 ≤ l) (lo : l < p) (hi : p ≤ h)
    (a : loQ (l+1) = loQ h) (b : hiQ (l+1) = hiQ h) :
    loQ p = loQ h ∧ hiQ p = hiQ h := by
  have eq (n : ℕ) (e : n/(l+1) = n/h) : n/p = n/h := by
    exact le_antisymm ((Nat.div_le_div_left lo (Nat.succ_pos l)).trans e.le)
      (Nat.div_le_div_left hi (by omega))
  exact ⟨eq _ a,eq _ b⟩

theorem slab_prod_aux {M : Type*} [CommMonoid M] (f : ℕ → ℕ → M)
    (rs : List (ℕ × ℕ)) (l : ℕ) (lb : 735 ≤ l)
    (cv : verifySlabs (primeMask 540537 735) l rs) :
    (∏ p ∈ primesIn l 540536, f (loQ p) (hiQ p)) =
      (rs.map fun r => f (loQ r.1) (hiQ r.1) ^ r.2).prod := by
  induction rs generalizing l with
  | nil =>
    simp [verifySlabs] at cv
    subst l
    simp [primesIn]
  | cons r rs ih =>
    obtain ⟨h,m⟩ := r
    simp only [verifySlabs,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at cv
    obtain ⟨⟨⟨⟨lt,ub⟩,same⟩,num⟩,tail⟩ := cv
    have card := (prime_interval lb lt ub).trans num
    have uni : primesIn l 540536 = primesIn l h ∪ primesIn h 540536 := by
      ext p
      simp only [primesIn,mem_filter,mem_Ioc,mem_union]
      grind
    have dis : Disjoint (primesIn l h) (primesIn h 540536) := by
      apply disjoint_left.mpr
      intro p hp hq
      exact ((mem_Ioc.mp (mem_filter.mp hq).1).1).not_ge ((mem_Ioc.mp (mem_filter.mp hp).1).2)
    rw [uni,prod_union dis,ih h (by omega) tail,List.map_cons,List.prod_cons]
    apply congrArg (· * _)
    change _ = f (loQ h) (hiQ h) ^ m
    rw [← card]
    apply prod_eq_pow_card
    intro p hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    rcases same with z|⟨a,b⟩
    · exact (ne_of_mem_of_not_mem hp (by rw [card_eq_zero.mp (card.trans z)]; simp :
        p ∉ primesIn l h) rfl).elim
    · obtain ⟨e,g⟩ := quotient_const lb lo hi a b
      rw [e,g]

theorem slab_prod {M : Type*} [CommMonoid M] (f : ℕ → ℕ → M) :
    (∏ p ∈ largePs, f (loQ p) (hiQ p)) =
      (slabs.map fun r => f (loQ r.1) (hiQ r.1) ^ r.2).prod :=
  slab_prod_aux f slabs 735 le_rfl slab_cert

theorem slab_sum (f : ℕ → ℕ → ℕ) :
    (∑ p ∈ largePs, f (loQ p) (hiQ p)) =
      (slabs.map fun r => r.2 * f (loQ r.1) (hiQ r.1)).sum := by
  have H := slab_prod (fun a b => Multiplicative.ofAdd (f a b))
  rw [← ofAdd_sum] at H
  have e (rs : List (ℕ × ℕ)) :
      (rs.map fun r => Multiplicative.ofAdd (f (loQ r.1) (hiQ r.1)) ^ r.2).prod =
        Multiplicative.ofAdd ((rs.map fun r => r.2 * f (loQ r.1) (hiQ r.1)).sum) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,ofAdd_add,← ofAdd_nsmul,smul_eq_mul]
  rw [e] at H
  exact Multiplicative.ofAdd.injective H
end CubeRecords
end

section
namespace CubeRecords
open Finset
def chief : Coeff := fun j => if j = idx3 then 1 else 0
@[simp] theorem chief_three : chief idx3 = 1 := if_pos rfl

theorem chief_weight (n : ℕ) :
    weight chief n = Fin.ofNat 3 (n.factorization 3) := by
  unfold weight label
  rw [sum_eq_single idx3]
  · simp [idx3,chief]
  · intro j _ hj
    simp [chief,hj]
  · simp

theorem weight_agree (t : Coeff) (m : ℕ) (h : ∀ p : smallPrimes 735,
    p.val ≤ m → t p = chief p) (n : ℕ) (hn : 0 < n) (le : n ≤ m) :
    weight t n = weight chief n := by
  unfold weight label
  apply congrArg (Fin.ofNat 3)
  apply sum_congr rfl
  intro j _
  by_cases a : j.val ≤ m
  · rw [h j a]
  · have nd : ¬ j.val ∣ n := fun d => a ((Nat.le_of_dvd hn d).trans le)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_mul,zero_mul]

def tri : ℕ → ℕ → Fin 3 → ℕ
  | 0,_,_ => 0
  | k+1,x,i => if x = 0 then 0 else
      (if i=0 then x - x/3 else 0) + tri k (x/3) (i-1)
def mainHist (a b : ℕ) : Histogram := fun i => tri 14 b i - tri 14 a i

theorem nodiv_count (x : ℕ) :
    ((Ioc 0 x).filter (fun n => ¬3 ∣ n)).card = x - x/3 := by
  have e := split_unsieved [] 3 x (by decide) (by simp)
  have f : (Ioc 0 x).filter (fun n => ¬3 ∣ n) = unsieved [3] x := by
    ext n
    simp [mem_unsieved,and_assoc]
  rw [f]
  have z (y : ℕ) : (unsieved [] y).card = y := by simp [unsieved,Nat.card_Icc]
  rw [z,z] at e
  omega

theorem tri_eq (k x : ℕ) (i : Fin 3) (h : x < 3^k) :
    tri k x i = hist (Ioc 0 x) (weight chief) i := by
  induction k generalizing x i with
  | zero =>
    have : x = 0 := by omega
    simp [tri,hist,this]
  | succ k ih =>
    rw [tri]
    by_cases z : x=0
    · simp [z,hist]
    rw [if_neg z,ih _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at h))]
    let A := (Ioc 0 x).filter fun n => weight chief n = i
    have nd : A.filter (fun n => ¬3 ∣ n) = if i = 0 then
        (Ioc 0 x).filter (fun n => ¬3 ∣ n) else ∅ := by
      ext n
      by_cases d : 3 ∣ n
      · split <;> simp [d]
      · have zero : weight chief n = 0 := by
          rw [chief_weight,Nat.factorization_eq_zero_of_not_dvd d]; rfl
        split <;> simp_all [A,eq_comm]
    have left : (A.filter (fun n => ¬3 ∣ n)).card = if i=0 then x-x/3 else 0 := by
      rw [nd]
      split <;> simp [nodiv_count]
    have right : hist (Ioc 0 (x/3)) (weight chief) (i-1) = (A.filter (3 ∣ ·)).card := by
      unfold hist
      have e (j : ℕ) (hj : 0 < j) : weight chief (3*j) = 1 + weight chief j := by
        rw [weight_mul chief (by decide) hj.ne',show weight chief 3 = 1 from
          (weight_prime chief idx3.property).trans chief_three]
      apply card_bij (fun j _ => 3*j)
      · intro j hj
        obtain ⟨m,eq⟩ := mem_filter.mp hj
        obtain ⟨pos,le⟩ := mem_Ioc.mp m
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,?_⟩,?_⟩,dvd_mul_right ..⟩
        · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by decide)).mp le
        · rw [e j pos,add_comm,eq_sub_iff_add_eq.mp eq]
      · intro u _ v _ h; omega
      · intro n hn
        obtain ⟨hm,j,rfl⟩ := mem_filter.mp hn
        obtain ⟨m,eq⟩ := mem_filter.mp hm
        obtain ⟨pos,le⟩ := mem_Ioc.mp m
        have jp := Nat.pos_of_mul_pos_left pos
        rw [e j jp,add_comm] at eq
        exact ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨jp,(Nat.le_div_iff_mul_le (by decide)).mpr
          (by omega)⟩,eq_sub_iff_add_eq.mpr eq⟩,rfl⟩
    rw [← left,right,add_comm]
    exact card_filter_add_card_filter_not _
theorem chief_hist {a b : ℕ} (h : a ≤ b) (le : b ≤ 540536) :
    hist (Ioc a b) (weight chief) = mainHist a b := by
  funext i
  have sub : Ioc 0 a ⊆ Ioc 0 b := Ioc_subset_Ioc le_rfl h
  have hb : b < 3^14 := by omega
  rw [mainHist,tri_eq _ _ _ hb,tri_eq _ _ _ (h.trans_lt hb)]
  unfold hist
  rw [← card_sdiff_of_subset (filter_subset_filter _ sub)]
  congr 1
  ext n
  simp only [mem_sdiff,mem_filter,mem_Ioc]
  grind

theorem chief_large {p : ℕ} (hp : p ∈ largePs) :
    hist (blocks p) (weight chief) = mainHist (loQ p) (hiQ p) := by
  rw [block_picture _ hp]
  exact chief_hist (Nat.div_le_div_right (by decide)) (Nat.div_le_self ..)

theorem hist_groups (t : Coeff) (i : Fin 3) : hist whole (weight t) i =
    hist (blocks 0) (weight t) i + ∑ p ∈ largePs, hist (blocks p) (weight t) i := by
  have sub : ∀ n ∈ whole, tag n ∈ groupKeys := by
    intro n hn
    obtain ⟨l,u⟩ := mem_Ioc.mp hn
    exact tag_good (by omega) u
  have eq := sum_fiberwise_of_maps_to sub (fun n => if weight t n = i then 1 else (0 : ℕ))
  rw [groupKeys,sum_insert (by simp [largePs])] at eq
  simp only [hist,blocks,bucket,card_filter]
  exact eq.symm

def leadingSmooth : Histogram := ![67325,29322,12259]
def leadingShape (r : ℕ × ℕ) : Shape :=
  let h := mainHist (loQ r.1) (hiQ r.1)
  ⟨h 0,h 1,h 2,r.2⟩
def leadingRows := slabs.map leadingShape

theorem shape_hist (r : ℕ × ℕ) :
    (leadingShape r).histogram = mainHist (loQ r.1) (hiQ r.1) := by
  funext i
  fin_cases i <;> rfl

end CubeRecords
end

section
namespace CubeRecords
open Finset

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem smooth_calc (i : Fin 3) : mainHist 180180 540536 i =
    leadingSmooth i + (slabs.map fun r => r.2 * mainHist (loQ r.1) (hiQ r.1) i).sum := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem leadingRows_exact : leadingRows.all exactShape := by decide +kernel

def leadingValue : Eis := (Eis.raw leadingSmooth).times (productShapes leadingRows)
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem leading_trace_bound :
    ((⟨-1,1⟩ : Eis).times leadingValue).trace < -(2:ℤ)^189372 := by decide +kernel

end CubeRecords
end

section
namespace CubeRecords
open Finset
theorem smooth_hist : hist (blocks 0) (weight chief) = leadingSmooth := by
  funext i
  have eq := hist_groups chief i
  rw [whole,chief_hist (by decide) le_rfl,sum_congr rfl
    (fun p hp => congrFun (chief_large hp) i),slab_sum (fun a b => mainHist a b i)] at eq
  exact Nat.add_right_cancel (eq.symm.trans (smooth_calc i))

theorem chief_product : windowValue 735 common chief = leadingValue.val := by
  rw [windowsplit,piece_eq,if_pos rfl,smooth_hist,leadingValue,Eis.val_times,
      val_productShapes leadingRows leadingRows_exact]
  refine congrArg (fun z : ℂ => (Eis.raw leadingSmooth).val * z) ?_
  let f := fun a b => (numerator (mainHist a b)).val/3
  have h : (∏ p ∈ largePs, piece chief p) = ∏ p ∈ largePs, f (loQ p) (hiQ p) := by
    apply prod_congr rfl
    intro p hp
    rw [piece_eq,if_neg (large_iff.mp hp).2.ne_zero,chief_large hp]
  rw [h,slab_prod,leadingRows,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,shape_hist]
  rfl

theorem chief_term : 2 * (differenceTerm chief).re < -(2:ℝ)^189372 := by
  let z := (⟨-1,1⟩ : Eis).times leadingValue
  have eq : differenceTerm chief = z.val := by
    rw [difference_eq,chief_three,charValue_label,chief_product]
    change (omega3^(1:Fin 3).val - 1) * omega3^(weight chief (6*180180)).val *
      leadingValue.val = _
    have w : weight chief (6*180180) = 0 := by
      rw [chief_weight]
      have h : (6*180180:ℕ).factorization 3 = 3 := by
        rw [show (6*180180:ℕ) = 3^3*40040 by decide,Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,Nat.prime_three.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 40040)]
        decide
      rw [h]; rfl
    rw [w]
    unfold z
    rw [Eis.val_times]
    apply congrArg (· * leadingValue.val)
    simp [Eis.val]
    <;> ring
  have h : 2 * (differenceTerm chief).re = (z.trace : ℝ) := by
    rw [eq]
    have e := congrArg Complex.re (Eis.val_trace z)
    simp only [Complex.intCast_re,Complex.add_re,Complex.conj_re] at e
    rw [two_mul,e]
  rw [h]
  exact_mod_cast leading_trace_bound
end CubeRecords
end

section
namespace CubeRecords
open Finset
abbrev FractionPair := ℕ × ℕ
def exactCost (h : Histogram) : FractionPair :=
  ((numerator h).normSq.toNat, 9 * 4^(peak h))

def looseCost (n k : ℕ) : FractionPair :=
  if n < 2*k then ((2^k + 2^(n-k) + 1)^2,9 * 4^k) else (1,1)

def shortList := (List.range 61).filter fun r => decide (0 < r ∧ ∀ p ∈ wheel, ¬p ∣ r)
def localPeak (a b : ℕ) :=
  (shortList.map fun r => peak (bins (palette 1 2 2) (a/r) (b/r))).sum

def factor (u v w : Fin 3) (late : Bool) (a b : ℕ) : FractionPair :=
  if u = 0 ∧ v = 0 ∧ w = 0 then
    if b ≤ (if late then 28 else 10) then exactCost (mainHist a b)
    else looseCost (b-a) (mainHist a b 0)
  else if b ≤ 10 then exactCost (bins (palette u v w) a b)
  else if u = 1 ∧ v = 2 ∧ w = 2 ∧ b ≤ 60 then looseCost (b-a) (localPeak a b)
  else (1,1)

def productRows (f : ℕ → ℕ → ℕ) :=
  (slabs.map fun r => f (loQ r.1) (hiQ r.1) ^ r.2).prod

def succeeds (u v w : Fin 3) (late : Bool) (d : ℕ) : Prop :=
  let f := factor u v w late
  4^(allowance u v w) * productRows (fun a b => (f a b).1) ≤
    4^(189160+d) * productRows (fun a b => (f a b).2)


set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem late_win : succeeds 0 0 0 true 220 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win000 : succeeds 0 0 0 false 610 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win001 : succeeds 0 0 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win002 : succeeds 0 0 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win010 : succeeds 0 1 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win011 : succeeds 0 1 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win012 : succeeds 0 1 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win020 : succeeds 0 2 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win021 : succeeds 0 2 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win022 : succeeds 0 2 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win100 : succeeds 1 0 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win101 : succeeds 1 0 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win102 : succeeds 1 0 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win110 : succeeds 1 1 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win111 : succeeds 1 1 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win112 : succeeds 1 1 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win120 : succeeds 1 2 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win121 : succeeds 1 2 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win122 : succeeds 1 2 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win200 : succeeds 2 0 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win201 : succeeds 2 0 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win202 : succeeds 2 0 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win210 : succeeds 2 1 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win211 : succeeds 2 1 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win212 : succeeds 2 1 2 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win220 : succeeds 2 2 0 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win221 : succeeds 2 2 1 false 0 := by unfold succeeds; decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem win222 : succeeds 2 2 2 false 0 := by unfold succeeds; decide +kernel
end CubeRecords
end

section
namespace CubeRecords
open Finset
theorem one_bin {x y z k K : ℕ} (a : x ≤ K) (h : k ≤ K) (l : x+y+z-k ≤ x) :
    (2:ℕ)^x + 2^y + 2^z ≤ 2^K + 2^(x+y+z-k) + 1 := by
  have b : 2^y + 2^z ≤ (2:ℕ)^(y+z) + 1 := by
    rw [pow_add]
    nlinarith [Nat.one_le_two_pow (n:=y),Nat.one_le_two_pow (n:=z)]
  have c : (2:ℕ)^(y+z) ≤ 2^(K-x) * 2^(x+y+z-k) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have d : 2^(x+y+z-k) ≤ (2:ℕ)^x := Nat.pow_le_pow_right (by decide) l
  have e : (2:ℕ)^K = 2^(K-x) * 2^x := by rw [← pow_add,Nat.sub_add_cancel a]
  have u : 1 ≤ (2:ℕ)^(K-x) := Nat.one_le_two_pow
  have f := Nat.mul_le_mul d (le_refl ((2:ℕ)^(K-x)-1))
  have g : (2:ℕ)^(K-x) = 2^(K-x)-1+1 := by omega
  have cmp : 2^x + 2^(K-x) * 2^(x+y+z-k) ≤ (2:ℕ)^K + 2^(x+y+z-k) := by
    rw [e,g]
    nlinarith only [f]
  omega

theorem three_bins {x y z k K : ℕ} (a : x ≤ K) (b : y ≤ K) (c : z ≤ K)
    (h : k ≤ K) (w : x+y+z < 2*k) :
    (2:ℕ)^x + 2^y + 2^z ≤ 2^K + 2^(x+y+z-k) + 1 := by
  by_cases ax : x+y+z-k ≤ x
  · exact one_bin a h ax
  by_cases ay : x+y+z-k ≤ y
  · rw [add_comm (2^x) (2^y),add_comm x y]
    exact one_bin b h (by omega)
  by_cases az : x+y+z-k ≤ z
  · rw [add_comm _ (2^z),← add_assoc,add_comm (x+y) z,← add_assoc]
    exact one_bin c h (by omega)
  have hx := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_ge ax)
  have hy := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_ge ay)
  have hz := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_ge az)
  have hh : (2:ℕ)^(x+y+z-k+1) ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hh
  omega

theorem hist_card (s : Finset ℕ) (f : ℕ → Fin 3) :
    hist s f 0 + hist s f 1 + hist s f 2 = s.card := by
  have e := sum_fiberwise s f (fun _ => (1:ℕ))
  simpa [Fin.sum_univ_three,hist,add_assoc] using e

def controls (t : Coeff) (p : ℕ) (r : FractionPair) :=
  0 < r.2 ∧ ‖piece t p‖^2 * (r.2:ℝ) ≤ 4^(budget t p) * (r.1:ℝ)

theorem piece_upper (t : Coeff) {p : ℕ} (hp : p ∈ largePs) :
    ‖piece t p‖ ≤ (∑ i : Fin 3, (2:ℝ)^hist (blocks p) (weight t) i)/3 := by
  have e : charValue omega3 (smallPrimes 735) t = fun n => omega3^(weight t n).val :=
    funext (charValue_label _ _)
  rw [piece,e]
  exact norm_block_le _ (large_iff.mp hp).2.ne_zero _ _

theorem free_control (t : Coeff) {p : ℕ} (hp : p ∈ largePs) : controls t p (1,1) := by
  have b : ‖piece t p‖ ≤ 2^budget t p := by
    apply (piece_upper t hp).trans
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    apply le_trans (sum_le_sum (s:=univ) (fun i _ =>
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hist_budget t p i)))
    simp [Fintype.card_fin,mul_comm]
  refine ⟨by decide,?_⟩
  simp only [Nat.cast_one,mul_one]
  rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) b _
theorem loose_control (t : Coeff) {p : ℕ} (hp : p ∈ largePs)
    {k : ℕ} (le : k ≤ budget t p) :
    controls t p (looseCost (hiQ p-loQ p) k) := by
  unfold looseCost
  split_ifs with h
  · let K := budget t p
    let H := hist (blocks p) (weight t)
    let n := hiQ p-loQ p
    have e : H 0 + H 1 + H 2 = n := (hist_card _ _).trans (block_size hp)
    have ub : (2:ℕ)^(H 0) + 2^(H 1) + 2^(H 2) ≤ 2^K + 2^(n-k) + 1 := by
      rw [← e]
      exact three_bins (hist_budget t p _) (hist_budget t p _) (hist_budget t p _) le
        (by rwa [e])
    have u : ‖piece t p‖ * 3 ≤ 2^K + 2^(n-k) + 1 := by
      have v := (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp (piece_upper t hp)
      rw [Fin.sum_univ_three] at v
      apply v.trans
      exact_mod_cast ub
    have v : (‖piece t p‖ * 3) * 2^k ≤ (2:ℝ)^K * (2^k + 2^(n-k) + 1) := by
      apply (mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ 2^k by positivity)).trans
      have z := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)
        (show (0:ℝ) ≤ 2^(n-k)+1 by positivity)
      dsimp only [K]
      linarith
    have sq := pow_le_pow_left₀ (by positivity) v 2
    rw [mul_pow,mul_pow, mul_pow] at sq
    refine ⟨by dsimp; positivity,?_⟩
    change ‖piece t p‖^2 * ((9 * 4^k : ℕ):ℝ) ≤ 4^K * (((2^k + 2^(n-k)+1)^2:ℕ):ℝ)
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm 2 2 k,pow_right_comm 2 2 K]
    linarith
  · exact free_control t hp

theorem eis_square (z : Eis) : (z.normSq : ℝ) = ‖z.val‖^2 := by
  have e := congrArg Complex.re (Eis.val_normSq z)
  rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re,Complex.intCast_re] at e
  exact e

theorem exact_control (t : Coeff) {p : ℕ} (hp : p ∈ largePs)
    {h : Histogram} (e : hist (blocks p) (weight t) = h) :
    controls t p (exactCost h) := by
  have u : peak h ≤ budget t p := by
    rw [← e]
    exact peak_le (hist_budget t p)
  have f := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) u)
  have g : ‖piece t p‖^2 * 9 ≤ ((numerator h).normSq.toNat:ℝ) := by
    rw [piece_eq,if_neg (large_iff.mp hp).2.ne_zero,e,norm_div,Complex.norm_ofNat,div_pow]
    have a : ((numerator h).normSq:ℝ) ≤ ((numerator h).normSq.toNat:ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    rw [eis_square] at a
    linarith
  unfold exactCost
  refine ⟨by dsimp; positivity,?_⟩
  dsimp only
  push_cast
  rw [← mul_assoc,mul_comm (4 ^ budget t p)]
  exact mul_le_mul g f (by positivity) (by positivity)
end CubeRecords
end

section
namespace CubeRecords
open Finset
theorem quotient_le {p : ℕ} : loQ p ≤ hiQ p := Nat.div_le_div_right (by decide)
theorem short_eq : shortList.toFinset = rough 60 := by
  ext r
  simp only [List.mem_toFinset,shortList,List.mem_filter,List.mem_range,decide_eq_true_eq,rough,mem_unsieved]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,by omega,c⟩,fun ⟨a,b,c⟩ => ⟨by omega,a,c⟩⟩

theorem large_rough {p r : ℕ} (hp : p ∈ largePs) (hr : r ∈ rough 60)
    (le : r ≤ hiQ p) : r*p ∈ stems p := by
  obtain ⟨⟨lt,_⟩,pr⟩ := large_iff.mp hp
  obtain ⟨pos,_,roughness⟩ := mem_unsieved.mp hr
  have b := (Nat.le_div_iff_mul_le pr.pos).mp le
  have a := Nat.mul_pos pos pr.pos
  refine mem_stems.mpr ⟨mem_unsieved.mpr ⟨a,b,?_⟩,(tag_iff hp a b).mpr (dvd_mul_left ..)⟩
  intro q hq d
  have qp := (show ∀ q ∈ wheel, Nat.Prime q by decide) q hq
  have eq := (Nat.prime_dvd_prime_iff_eq qp pr).mp ((qp.dvd_mul.mp d).resolve_left (roughness q hq))
  have small := (show ∀ q ∈ wheel, q ≤ 7 by decide) q hq
  omega

theorem lower_short (t : Coeff) (ok : aligns t (palette 1 2 2))
    {p : ℕ} (hp : p ∈ largePs) : localPeak (loQ p) (hiQ p) ≤ budget t p := by
  let A := (rough 60).filter fun r => r ≤ hiQ p
  let F := fun r => peak (bins (palette 1 2 2) (loQ p/r) (hiQ p/r))
  have sub : A.image (· * p) ⊆ stems p := by
    intro n hn
    obtain ⟨r,h,rfl⟩ := mem_image.mp hn
    exact large_rough hp (mem_filter.mp h).1 (mem_filter.mp h).2
  have eq (r : ℕ) : F r = peak (picture t (r*p)) := by
    have le : loQ p/r ≤ hiQ p/r := Nat.div_le_div_right quotient_le
    have u : hiQ p/r ≤ 540536 := (Nat.div_le_self _ _).trans (Nat.div_le_self ..)
    unfold F
    rw [bins_hist t _ ok rfl le u,loQ,hiQ,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm p r]
    rfl
  have nd : shortList.Nodup := List.nodup_range.filter _
  rw [localPeak,← List.sum_toFinset _ nd,short_eq]
  change ∑ r ∈ rough 60, F r ≤ _
  apply le_trans _ (sum_le_sum_of_subset (f:=fun r => peak (picture t r)) sub)
  rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right (large_iff.mp hp).2.pos e)]
  rw [← sum_congr (s₁:=A) rfl (fun r _ => eq r)]
  apply le_of_eq
  symm
  apply sum_subset (filter_subset ..)
  intro r hr hn
  have h : hiQ p < r := lt_of_not_ge (fun e => hn (mem_filter.mpr ⟨hr,e⟩))
  have z : layer (r*p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨a,b,_⟩ := mem_factors.mp hs
    rw [mul_comm r p,← Nat.div_div_eq_div_mul] at b
    change s ≤ hiQ p/r at b
    rw [Nat.div_eq_of_lt h] at b
    exact (Nat.not_lt_of_ge (Nat.le_trans b (Nat.zero_le _))) a
  change F r = 0
  rw [eq]
  simp [picture,z,hist,peak]

theorem picture_match (t : Coeff) (ok : aligns t (palette 0 0 0)) (r : ℕ) :
    picture t r = picture chief r := by
  have q : quiet chief := by
    unfold quiet
    simp only [chief_weight]
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 5),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 7)]
    decide
  have a : 180180/r ≤ 540536/r := Nat.div_le_div_right (by decide)
  have b : 540536/r ≤ 540536 := Nat.div_le_self ..
  exact (bins_hist t _ ok rfl a b).symm.trans (bins_hist chief _ (quiet_ok _ chief_three q) rfl a b)

theorem lower_central (t : Coeff) (ok : aligns t (palette 0 0 0))
    {p : ℕ} (hp : p ∈ largePs) : mainHist (loQ p) (hiQ p) 0 ≤ budget t p := by
  rw [← chief_large hp]
  apply (hist_budget chief p 0).trans
  exact le_of_eq (sum_congr rfl fun r _ => congrArg peak (picture_match t ok r).symm)

theorem tiny {p : ℕ} (ub : hiQ p ≤ 10) :
    quotients p = factors (loQ p) (hiQ p) := by
  have check : ∀ i ∈ Ioc 0 10, i ∈ smooth7 10 := by decide +kernel
  ext n
  rw [quotients,mem_Ioc,mem_factors]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  exact (mem_restricted.mp (check n (mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h.1,h.2.trans ub⟩))).2.2

theorem tiny_bins (t : Coeff) (ps : Choices) (ok : aligns t ps) (eq : ps.map Prod.fst = wheel)
    {p : ℕ} (hp : p ∈ largePs) (ub : hiQ p ≤ 10) :
    hist (blocks p) (weight t) = bins ps (loQ p) (hiQ p) := by
  rw [block_picture _ hp,tiny ub,bins_hist t _ ok eq quotient_le (ub.trans (by decide))]

theorem local_chief (t : Coeff) (agree : ∀ j : smallPrimes 735, j.val ≤ 28 → t j = chief j)
    {p : ℕ} (hp : p ∈ largePs) (ub : hiQ p ≤ 28) :
    hist (blocks p) (weight t) = mainHist (loQ p) (hiQ p) := by
  rw [← chief_large hp,block_picture t hp,block_picture chief hp]
  funext i
  unfold hist
  apply congrArg Finset.card
  apply filter_congr
  intro n hn
  obtain ⟨a,b⟩ := mem_Ioc.mp hn
  rw [weight_agree t _ agree n ((Nat.zero_le _).trans_lt a) (b.trans ub)]

abbrev ratioAt (t : Coeff) (late : Bool) :=
  factor (weight t 2) (weight t 5) (weight t 7) late

theorem controls_all (t : Coeff) (h3 : t idx3 = 1) (late : Bool)
    (agree : late → ∀ j : smallPrimes 735, j.val ≤ 28 → t j = chief j)
    (p : ℕ) (hp : p ∈ largePs) :
    controls t p (ratioAt t late (loQ p) (hiQ p)) := by
  have ok := palette_ok t h3
  unfold ratioAt factor
  generalize he : (if late then 28 else (10:ℕ)) = cut
  split_ifs with q small small' special
  · apply exact_control t hp
    rw [← he] at small
    cases late
    · have main := tiny_bins chief _ (palette_ok chief chief_three) rfl hp small
      rw [← chief_large hp,main,tiny_bins t _ ok rfl hp small]
      have qc : quiet chief := by
        unfold quiet
        rw [chief_weight,chief_weight,chief_weight,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 5),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 7)]
        decide
      rw [q.1,q.2.1,q.2.2,qc.1,qc.2.1,qc.2.2]
    · exact local_chief t (agree rfl) hp small
  · exact loose_control t hp (lower_central t (quiet_ok t h3 q) hp)
  · exact exact_control t hp (tiny_bins t _ ok rfl hp small')
  · rw [special.1,special.2.1,special.2.2.1] at ok
    exact loose_control t hp (lower_short t ok hp)
  · exact free_control t hp
end CubeRecords
end

section
namespace CubeRecords
open Finset
def quota (t : Coeff) := allowance (weight t 2) (weight t 5) (weight t 7)

theorem weighted_product (t : Coeff) (late : Bool) (ctrl :
    ∀ p ∈ largePs, controls t p (ratioAt t late (loQ p) (hiQ p))) :
    let N := fun p => ((ratioAt t late (loQ p) (hiQ p)).1 : ℝ)
    let D := fun p => ((ratioAt t late (loQ p) (hiQ p)).2 : ℝ)
    ‖∏ p ∈ largePs, piece t p‖^2 * (∏ p ∈ largePs, D p) ≤
      (4:ℝ)^(∑ p ∈ largePs, budget t p) * ∏ p ∈ largePs, N p := by
  dsimp only
  rw [norm_prod,← prod_pow,← prod_mul_distrib,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_le_prod (fun p _ => by positivity) (fun p hp => (ctrl p hp).2)

theorem bound_arith (x N D : ℝ) (s d b r : ℕ) (dpos : 0 < D) (npos : 0 ≤ N)
    (a : x^2 * D ≤ 4^b * N)
    (l : s + d + b ≤ r)
    (w : (4:ℝ)^r * N ≤ 4^(189160+d) * D) :
    2^s * x ≤ 2^189160 := by
  have cmp : (2^s * x)^2 * (4^d * D) ≤ ((2:ℝ)^189160)^2 * (4^d * D) := by
    calc
      _ = 4^(s+d) * (x^2 * D) := by
        rw [mul_pow,pow_right_comm (2:ℝ) s 2,show (2:ℝ)^2=4 by norm_num,pow_add]
        ring
      _ ≤ 4^(s+d) * (4^b * N) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = 4^(s+d+b) * N := by rw [pow_add (4:ℝ) (s+d) b,mul_assoc]
      _ ≤ 4^r * N := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) l) npos
      _ ≤ _ := w.trans_eq (by
        rw [pow_right_comm (2:ℝ) 189160 2,show (2:ℝ)^2=4 by norm_num,pow_add,mul_assoc])
  exact le_of_sq_le_sq (le_of_mul_le_mul_right cmp (by positivity)) (by positivity)

theorem controlled (t : Coeff) (h3 : t idx3 = 1) (late : Bool) (d : ℕ)
    (agree : late → ∀ j : smallPrimes 735, j.val ≤ 28 → t j = chief j)
    (loss0 : hist (blocks 0) (weight t) 0 + d ≤ budget t 0)
    (win : succeeds (weight t 2) (weight t 5) (weight t 7) late d) :
    ‖windowValue 735 common t‖ ≤ 2^189160 := by
  let f := ratioAt t late
  let N := ∏ p ∈ largePs, ((f (loQ p) (hiQ p)).1 : ℝ)
  let D := ∏ p ∈ largePs, ((f (loQ p) (hiQ p)).2 : ℝ)
  have ctrl := controls_all t h3 late agree
  have pos : 0 < D := by
    apply prod_pos
    intro p hp
    exact_mod_cast (ctrl p hp).1
  have np : 0 ≤ N := by
    apply prod_nonneg
    intro p _
    exact Nat.cast_nonneg _
  have w : (4:ℝ)^quota t * N ≤ 4^(189160+d) * D := by
    change 4^quota t * productRows (fun a b => (f a b).1) ≤
      4^(189160+d) * productRows (fun a b => (f a b).2) at win
    unfold productRows at win
    rw [← slab_prod (fun a b => (f a b).1),← slab_prod (fun a b => (f a b).2)] at win
    unfold N D
    exact_mod_cast win
  have lim : budget t 0 + ∑ p ∈ largePs, budget t p ≤ quota t := by
    have e := budget_sum t
    rw [groupKeys,sum_insert (by simp [largePs])] at e
    exact e.le.trans (total_cap t h3)
  rw [windowsplit,norm_mul,zero_abs]
  exact bound_arith _ N D _ d _ _ pos np (weighted_product t late ctrl)
    ((Nat.add_le_add_right loss0 _).trans lim) w

theorem nonzero_win (u v w : Fin 3) (nz : ¬ (u=0 ∧ v=0 ∧ w=0)) :
    succeeds u v w false 0 := by
  fin_cases u <;> fin_cases v <;> fin_cases w
  · exact (nz ⟨rfl,rfl,rfl⟩).elim
  · exact win001
  · exact win002
  · exact win010
  · exact win011
  · exact win012
  · exact win020
  · exact win021
  · exact win022
  · exact win100
  · exact win101
  · exact win102
  · exact win110
  · exact win111
  · exact win112
  · exact win120
  · exact win121
  · exact win122
  · exact win200
  · exact win201
  · exact win202
  · exact win210
  · exact win211
  · exact win212
  · exact win220
  · exact win221
  · exact win222
end CubeRecords
end

section
namespace CubeRecords
open Finset
theorem active (t : Coeff) (h3 : t idx3 = 1) (q : quiet t)
    (j : smallPrimes 735) (e : t j ≠ chief j) :
    7 < j.val ∧ weight t j.val ≠ 0 := by
  have ne : j ≠ idx3 := by rintro rfl; simp [h3] at e
  have w : weight t j.val ≠ 0 := by
    rw [weight_prime t j.property]
    simpa [chief,ne] using e
  refine ⟨?_,w⟩
  have pp := (mem_filter.mp j.property).2
  have test : ∀ x ∈ range 8, x.Prime → x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by decide
  by_contra! h
  rcases test j.val (mem_range.mpr (by omega)) pp with r|r|r|r
  · rw [r,q.1] at w; contradiction
  · exact ne (Subtype.ext r)
  · rw [r,q.2.1] at w; contradiction
  · rw [r,q.2.2] at w; contradiction

theorem residual (t : Coeff) (h3 : t idx3 = 1) (ne : t ≠ chief) :
    ‖windowValue 735 common t‖ ≤ 2^189160 := by
  by_cases q : quiet t
  · have gain (j : smallPrimes 735) (e : t j ≠ chief j) :
        hist (blocks 0) (weight t) 0 + floorLoss j.val ≤ budget t 0 := by
      obtain ⟨m,pr⟩ := mem_filter.mp j.property
      have l := mem_range.mp m
      obtain ⟨a,b⟩ := active t h3 q j e
      exact smooth_loss t h3 q pr a (by omega) b
    by_cases small : ∀ j : smallPrimes 735, j.val ≤ 28 → t j = chief j
    · obtain ⟨j,e⟩ := Function.ne_iff.mp ne
      have l : ¬ j.val < 29 := fun h => e (small j (by omega))
      have w := gain j e
      rw [floorLoss,if_neg l] at w
      exact controlled t h3 true 220 (fun _ => small) w (by rw [q.1,q.2.1,q.2.2]; exact late_win)
    · push Not at small
      obtain ⟨j,l,e⟩ := small
      have w := gain j e
      rw [floorLoss,if_pos (by omega : j.val < 29)] at w
      exact controlled t h3 false 610 (by simp) w (by rw [q.1,q.2.1,q.2.2]; exact win000)
  · exact controlled t h3 false 0 (by simp) (by rw [add_zero]; exact hist_budget t 0 0)
      (nonzero_win _ _ _ q)

noncomputable def contribution (t : Coeff) := if t idx3 = 1 then 2*(differenceTerm t).re else 0
theorem error_bound (t : Coeff) (ne : t ≠ chief) :
    contribution t ≤ 4 * (2:ℝ)^189160 := by
  unfold contribution
  split_ifs with h
  · have one (n : ℕ) : ‖charValue omega3 (smallPrimes 735) t n‖ = 1 := by
      rw [charValue_label,norm_pow,primitive.norm'_eq_one (by decide),one_pow]
    have ub := residual t h ne
    have d : ‖differenceTerm t‖ ≤ 2 * (2:ℝ)^189160 := by
      rw [differenceTerm,norm_mul]
      apply mul_le_mul _ ub (norm_nonneg _) (by norm_num)
      apply (norm_sub_le ..).trans
      rw [one,one]
      norm_num
    calc 2 * (differenceTerm t).re ≤ 2 * (2 * (2:ℝ)^189160) :=
            mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans d) (by norm_num)
         _ = _ := by rw [← mul_assoc,show (2:ℝ)*2=4 by norm_num]
  · positivity

theorem coeff_card : Fintype.card Coeff = 3^130 := by
  have n : (smallPrimes 735).card = 130 := by
    have eq : smallPrimes 735 = (smallList 735).toFinset := by
      ext p
      simp [smallPrimes,mem_smallList,Nat.lt_succ_iff]
    have nd : (smallList 735).Nodup := List.nodup_range.filter _
    rw [eq,List.toFinset_card_of_nodup nd]
    decide +kernel
  unfold Coeff
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,n]

theorem trace_total {I : Type} [Fintype I] (card : Fintype.card I = 3^130)
    (contribution : I → ℝ) (chief : I) (l : contribution chief < -(2:ℝ)^189372)
    (error_bound : ∀ t, t ≠ chief → contribution t ≤ 4 * (2:ℝ)^189160) :
    (∑ t, contribution t) ≤ 0 := by
  classical
  rw [← sum_erase_add _ _ (mem_univ chief)]
  have u : (∑ t ∈ univ.erase chief, contribution t) ≤ (2:ℝ)^189372 := by
    apply (sum_le_card_nsmul _ _ (4 * (2:ℝ)^189160)
      (fun t ht => error_bound t (mem_erase.mp ht).1)).trans
    rw [nsmul_eq_mul]
    have le : (univ.erase chief).card ≤ 3^130 := by
      rw [← card]
      exact card_le_univ _
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)).trans
    have z : (3:ℕ)^130 * (4*2^189160) ≤ 2^189372 := by decide +kernel
    exact_mod_cast z
  exact (add_le_add u l.le).trans (by rw [add_neg_cancel])
theorem complete_proof : ¬ (type_of% @OMA.S_oeis_a329733.main) := by
  apply disproof_of_trace
  exact trace_total coeff_card contribution chief (by
    rw [contribution,if_pos chief_three]
    exact chief_term) error_bound
end CubeRecords
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329733.main) := by
  exact CubeRecords.complete_proof
