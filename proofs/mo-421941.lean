import OMAStatements.S_mo_421941

namespace OMA.P_mo_421941

open MvPolynomial OMA.S_mo_421941

universe u

/-! ### Section 0: Prime-characteristic Frobenius, ZMod inverse, and coeff helpers -/

private lemma coeff_sub' {R : Type*} [CommRing R] {I : Type u}
    (f g : MvPolynomial I R) (m : I →₀ ℕ) :
    (f - g).coeff m = f.coeff m - g.coeff m := by
  have h := MvPolynomial.coeff_add m (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma natCast_p_eq_zero (p : ℕ) {R : Type*} [CommRing R] [Algebra (ZMod p) R] :
    (p : R) = 0 := by
  have h : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [← map_natCast (algebraMap (ZMod p) R) p, h, map_zero]

private lemma add_pow_prime (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p := by
  rw [add_pow]
  have hp0 : 0 < p := hp.out.pos
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
    mul_one]
  rw [Finset.sum_eq_single 0]
  · simp [Nat.choose_zero_right]
    rw [add_comm]
  · intro k hk hk0
    have hkp : k < p := Finset.mem_range.mp hk
    have hdvd : p ∣ p.choose k := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hkp.le
      have hpf : p ∣ p.factorial := Nat.dvd_factorial hp.out.pos le_rfl
      rw [← hfac] at hpf
      have hnot_fac : ∀ n, n < p → ¬ p ∣ n.factorial := by
        intro n hn
        induction n with
        | zero =>
          intro h
          have := Nat.le_of_dvd Nat.one_pos h
          have := hp.out.two_le
          omega
        | succ m ih =>
          intro h
          rw [Nat.factorial_succ] at h
          rcases hp.out.dvd_mul.mp h with hm1 | hmf
          · have := Nat.le_of_dvd (Nat.succ_pos m) hm1
            omega
          · exact ih (by omega) hmf
      have h1 : ¬ p ∣ (p - k).factorial := hnot_fac (p - k) (by omega)
      have h2 : ¬ p ∣ k.factorial := hnot_fac k hkp
      rcases hp.out.dvd_mul.mp hpf with h12 | h3
      · rcases hp.out.dvd_mul.mp h12 with hc | hkfac
        · exact hc
        · exact absurd hkfac h2
      · exact absurd h3 h1
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.cast_mul, natCast_p_eq_zero p, zero_mul, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hp0) hnot

private lemma sum_pow_prime (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_prime p, ih, Finset.sum_insert ha]

private lemma zmod_pow_prime (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) : c ^ p = c := by
  have hnat : ∀ n : ℕ, ((n : ZMod p) ^ p) = (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp [zero_pow hp.out.ne_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_pow_prime p, ih, one_pow]
  have hc : ((c.val : ℕ) : ZMod p) = c := ZMod.natCast_zmod_val c
  rw [← hc]
  exact hnat c.val

private lemma zmod_mul_inv_of_not_dvd (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hndvd : ¬ p ∣ n) :
    ((n : ZMod p) * (n : ZMod p)⁻¹) = 1 := by
  have hcop : Nat.Coprime n p := (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
  have hgcd : Nat.gcd (n : ZMod p).val p = 1 := by
    rw [ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have h1 := ZMod.mul_inv_eq_gcd (n : ZMod p)
  rw [hgcd, Nat.cast_one] at h1
  exact h1

private lemma zmod_inv_mul_of_not_dvd (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hndvd : ¬ p ∣ n) :
    ((n : ZMod p)⁻¹ * (n : ZMod p)) = 1 := by
  rw [mul_comm]
  exact zmod_mul_inv_of_not_dvd p hndvd

/-! ### Section 1: Koszul signs and coefficient formula for `deRhamDiff` -/

private lemma wedgeSign_mul_self (p : ℕ) {I : Type u} [LinearOrder I] (j : I) (s : Finset I) :
    wedgeSign p j s * wedgeSign p j s = 1 := by
  unfold wedgeSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

private lemma filter_lt_insert {I : Type u} [LinearOrder I] (a b : I) (v : Finset I)
    (ha : a ∉ v) :
    ((insert a v).filter (· < b)).card =
      (v.filter (· < b)).card + if a < b then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [ha]
  · simp

private lemma wedgeSign_swap (p : ℕ) {I : Type u} [LinearOrder I]
    {a b : I} (hab : a ≠ b) (v : Finset I) (ha : a ∉ v) (hb : b ∉ v) :
    wedgeSign p a (insert b v) * wedgeSign p b v +
      wedgeSign p b (insert a v) * wedgeSign p a v = 0 := by
  unfold wedgeSign
  rw [filter_lt_insert b a v hb, filter_lt_insert a b v ha]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hnot : ¬ b < a := not_lt_of_gt hlt
    simp only [hlt, hnot, ↓reduceIte, add_zero]
    rw [← pow_add, ← pow_add, add_right_comm _ 1 _, pow_add (-1 : ZMod p) _ 1, pow_one,
      add_comm (v.filter (· < b)).card]
    ring
  · have hnot : ¬ a < b := not_lt_of_gt hgt
    simp only [hgt, hnot, ↓reduceIte, add_zero]
    rw [← pow_add, ← pow_add, add_right_comm _ 1 _, pow_add (-1 : ZMod p) _ 1, pow_one,
      add_comm (v.filter (· < a)).card]
    ring

private lemma deRhamDiff_single (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (s : { s : Finset I // s.card = q }) (f : MvPolynomial I (ZMod p)) :
    deRhamDiff p q (Finsupp.single s f) =
      (f.vars \ s.1).attach.sum fun j =>
        have hj : j.1 ∉ s.1 := (Finset.mem_sdiff.mp j.2).2
        Finsupp.single ⟨insert j.1 s.1, by rw [Finset.card_insert_of_notMem hj, s.2]⟩
          (MvPolynomial.C (wedgeSign p j.1 s.1) * MvPolynomial.pderiv j.1 f) := by
  unfold deRhamDiff
  rw [Finsupp.sum_single_index]
  simp

private lemma deRhamDiff_single_coeff (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (s : { s : Finset I // s.card = q }) (f : MvPolynomial I (ZMod p))
    (t : { t : Finset I // t.card = q + 1 }) (m : I →₀ ℕ) :
    (deRhamDiff p q (Finsupp.single s f) t).coeff m =
      ∑ j ∈ t.1.attach,
        if ⟨t.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, t.2]; rfl⟩ = s then
          wedgeSign p j.1 (t.1.erase j.1) * ((m j.1 + 1 : ℕ) : ZMod p) *
            f.coeff (m + Finsupp.single j.1 1)
        else 0 := by
  rw [deRhamDiff_single]
  rw [Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ j : { x // x ∈ f.vars \ s.1 },
      (Finsupp.single
        (⟨insert j.1 s.1, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp j.2).2, s.2]⟩ :
          { u : Finset I // u.card = q + 1 })
        (MvPolynomial.C (wedgeSign p j.1 s.1) * MvPolynomial.pderiv j.1 f) t).coeff m =
      if insert j.1 s.1 = t.1 then
        wedgeSign p j.1 s.1 * ((m j.1 + 1 : ℕ) : ZMod p) *
          f.coeff (m + Finsupp.single j.1 1)
      else 0 := by
    intro j
    rw [Finsupp.single_apply]
    by_cases h2 : insert j.1 s.1 = t.1
    · have h1 : (⟨insert j.1 s.1,
          by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp j.2).2, s.2]⟩ :
          { u : Finset I // u.card = q + 1 }) = t := Subtype.ext h2
      rw [if_pos h1, if_pos h2, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
      push_cast
      ring
    · have h1 : (⟨insert j.1 s.1,
          by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp j.2).2, s.2]⟩ :
          { u : Finset I // u.card = q + 1 }) ≠ t := fun h => h2 (congrArg Subtype.val h)
      rw [if_neg h1, if_neg h2, MvPolynomial.coeff_zero]
  simp_rw [hterm]
  rw [Finset.sum_attach (f.vars \ s.1) (fun j =>
    if insert j s.1 = t.1 then
      wedgeSign p j s.1 * ((m j + 1 : ℕ) : ZMod p) * f.coeff (m + Finsupp.single j 1)
    else 0)]
  by_cases hsub : s.1 ⊆ t.1
  · have hdiff_card : (t.1 \ s.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, t.2, s.2]
      omega
    obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hj₀mem : j₀ ∈ t.1 \ s.1 := by rw [hj₀eq]; exact Finset.mem_singleton_self j₀
    have hj₀t : j₀ ∈ t.1 := (Finset.mem_sdiff.mp hj₀mem).1
    have hj₀s : j₀ ∉ s.1 := (Finset.mem_sdiff.mp hj₀mem).2
    have hinsert : insert j₀ s.1 = t.1 := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact hj₀t
        · exact hsub hx
      · intro hxt
        by_cases hxs : x ∈ s.1
        · exact Or.inr hxs
        · have hxmem : x ∈ t.1 \ s.1 := Finset.mem_sdiff.mpr ⟨hxt, hxs⟩
          rw [hj₀eq, Finset.mem_singleton] at hxmem
          exact Or.inl hxmem
    have herase : t.1.erase j₀ = s.1 := by
      rw [← hinsert, Finset.erase_insert hj₀s]
    have hRHS : (∑ j ∈ t.1.attach,
        if (⟨t.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, t.2]; rfl⟩ :
            { u : Finset I // u.card = q }) = s then
          wedgeSign p j.1 (t.1.erase j.1) * ((m j.1 + 1 : ℕ) : ZMod p) *
            f.coeff (m + Finsupp.single j.1 1)
        else 0) =
        wedgeSign p j₀ s.1 * ((m j₀ + 1 : ℕ) : ZMod p) * f.coeff (m + Finsupp.single j₀ 1) := by
      rw [Finset.sum_eq_single ⟨j₀, hj₀t⟩]
      · simp [herase]
      · intro j _ hjne
        rw [if_neg]
        intro hEq
        have hval : t.1.erase j.1 = s.1 := congrArg Subtype.val hEq
        have hjnot : j.1 ∉ s.1 := by rw [← hval]; exact Finset.notMem_erase j.1 t.1
        have hjmem : j.1 ∈ t.1 \ s.1 := Finset.mem_sdiff.mpr ⟨j.2, hjnot⟩
        rw [hj₀eq, Finset.mem_singleton] at hjmem
        exact hjne (Subtype.ext hjmem)
      · intro hnot
        exact absurd (Finset.mem_attach t.1 ⟨j₀, hj₀t⟩) hnot
    rw [hRHS]
    by_cases hj₀v : j₀ ∈ f.vars
    · rw [Finset.sum_eq_single j₀]
      · simp [hinsert]
      · intro j hj hjne
        rw [if_neg]
        intro hEq
        have hjs : j ∉ s.1 := (Finset.mem_sdiff.mp hj).2
        have hjt : j ∈ t.1 := by rw [← hEq]; exact Finset.mem_insert_self j s.1
        have hjmem : j ∈ t.1 \ s.1 := Finset.mem_sdiff.mpr ⟨hjt, hjs⟩
        rw [hj₀eq, Finset.mem_singleton] at hjmem
        exact hjne hjmem
      · intro hnot
        exact absurd (Finset.mem_sdiff.mpr ⟨hj₀v, hj₀s⟩) hnot
    · have hpderiv0 : MvPolynomial.pderiv j₀ f = 0 :=
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hj₀v
      have hcoeff0 : f.coeff (m + Finsupp.single j₀ 1) * ((m j₀ + 1 : ℕ) : ZMod p) = 0 := by
        have h := congrArg (fun g => MvPolynomial.coeff m g) hpderiv0
        simpa [MvPolynomial.coeff_pderiv] using h
      have hzero : wedgeSign p j₀ s.1 * ((m j₀ + 1 : ℕ) : ZMod p) *
          f.coeff (m + Finsupp.single j₀ 1) = 0 := by
        calc
          wedgeSign p j₀ s.1 * ((m j₀ + 1 : ℕ) : ZMod p) * f.coeff (m + Finsupp.single j₀ 1)
              = wedgeSign p j₀ s.1 *
                  (f.coeff (m + Finsupp.single j₀ 1) * ((m j₀ + 1 : ℕ) : ZMod p)) := by ring
          _ = wedgeSign p j₀ s.1 * 0 := by rw [hcoeff0]
          _ = 0 := mul_zero _
      rw [hzero]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro hEq
      have hjs : j ∉ s.1 := (Finset.mem_sdiff.mp hj).2
      have hjt : j ∈ t.1 := by rw [← hEq]; exact Finset.mem_insert_self j s.1
      have hjmem : j ∈ t.1 \ s.1 := Finset.mem_sdiff.mpr ⟨hjt, hjs⟩
      rw [hj₀eq, Finset.mem_singleton] at hjmem
      subst hjmem
      exact hj₀v (Finset.mem_sdiff.mp hj).1
  · have hLHS : (∑ j ∈ f.vars \ s.1,
        if insert j s.1 = t.1 then
          wedgeSign p j s.1 * ((m j + 1 : ℕ) : ZMod p) * f.coeff (m + Finsupp.single j 1)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro hEq
      exact hsub (by rw [← hEq]; exact Finset.subset_insert j s.1)
    have hRHS : (∑ j ∈ t.1.attach,
        if (⟨t.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, t.2]; rfl⟩ :
            { u : Finset I // u.card = q }) = s then
          wedgeSign p j.1 (t.1.erase j.1) * ((m j.1 + 1 : ℕ) : ZMod p) *
            f.coeff (m + Finsupp.single j.1 1)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro hEq
      have hval : t.1.erase j.1 = s.1 := congrArg Subtype.val hEq
      exact hsub (by rw [← hval]; exact Finset.erase_subset j.1 t.1)
    rw [hLHS, hRHS]

private lemma deRhamDiff_coeff (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (ω : DeRhamForm p I q) (t : { t : Finset I // t.card = q + 1 }) (m : I →₀ ℕ) :
    (deRhamDiff p q ω t).coeff m =
      ∑ j ∈ t.1.attach,
        wedgeSign p j.1 (t.1.erase j.1) * ((m j.1 + 1 : ℕ) : ZMod p) *
          (ω ⟨t.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, t.2]; rfl⟩).coeff
            (m + Finsupp.single j.1 1) := by
  have hlin : deRhamDiff p q ω =
      ∑ s ∈ ω.support, deRhamDiff p q (Finsupp.single s (ω s)) := by
    unfold deRhamDiff
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.sum_single_index]
    simp
  rw [hlin, Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]
  simp_rw [deRhamDiff_single_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let s₀ : { u : Finset I // u.card = q } :=
    ⟨t.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, t.2]; rfl⟩
  by_cases hs₀ : s₀ ∈ ω.support
  · rw [Finset.sum_eq_single s₀]
    · simp [s₀]
    · intro s _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot; exact absurd hs₀ hnot
  · have hzero : ω s₀ = 0 := Finsupp.notMem_support_iff.mp hs₀
    simp only [s₀] at hzero ⊢
    rw [hzero, MvPolynomial.coeff_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro s hs
    rw [if_neg]
    intro hEq
    exact hs₀ (by convert hs)

private lemma deRhamDiff_sub (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (ω₁ ω₂ : DeRhamForm p I q) :
    deRhamDiff p q (ω₁ - ω₂) = deRhamDiff p q ω₁ - deRhamDiff p q ω₂ := by
  ext t m
  simp only [Finsupp.coe_sub, Pi.sub_apply, coeff_sub', deRhamDiff_coeff]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma sum_offDiag_eq_sum_erase' {I : Type u} [DecidableEq I] {M : Type*}
    [AddCommMonoid M] (s : Finset I) (F : I → I → M) :
    ∑ x ∈ s.offDiag, F x.1 x.2 = ∑ j₁ ∈ s, ∑ j₂ ∈ s.erase j₁, F j₁ j₂ := by
  have hoff : s.offDiag = (s ×ˢ s).filter (fun x => x.1 ≠ x.2) := by
    ext x
    simp [Finset.mem_offDiag, and_assoc]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j₂
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

private lemma deRhamDiff_comp_deRhamDiff (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (ω : DeRhamForm p I q) :
    deRhamDiff p (q + 1) (deRhamDiff p q ω) = 0 := by
  ext u m
  rw [Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero, deRhamDiff_coeff]
  simp_rw [deRhamDiff_coeff, Finset.mul_sum]
  let F : I → I → ZMod p := fun j₁ j₂ =>
    if h1 : j₁ ∈ u.1 then
      if h2 : j₂ ∈ u.1.erase j₁ then
        wedgeSign p j₁ (u.1.erase j₁) * wedgeSign p j₂ ((u.1.erase j₁).erase j₂) *
          ((m j₁ + 1 : ℕ) : ZMod p) * ((m j₂ + 1 : ℕ) : ZMod p) *
          (ω ⟨(u.1.erase j₁).erase j₂, by
            rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, u.2]; rfl⟩).coeff
            (m + Finsupp.single j₁ 1 + Finsupp.single j₂ 1)
      else 0
    else 0
  have hLHS :
      (∑ j₁ ∈ u.1.attach, ∑ j₂ ∈ (u.1.erase j₁.1).attach,
        wedgeSign p j₁.1 (u.1.erase j₁.1) * ((m j₁.1 + 1 : ℕ) : ZMod p) *
          (wedgeSign p j₂.1 ((u.1.erase j₁.1).erase j₂.1) *
            (((m + Finsupp.single j₁.1 1 : I →₀ ℕ) j₂.1 + 1 : ℕ) : ZMod p) *
            (ω ⟨(u.1.erase j₁.1).erase j₂.1, by
              rw [Finset.card_erase_of_mem j₂.2, Finset.card_erase_of_mem j₁.2, u.2]; rfl⟩).coeff
              (m + Finsupp.single j₁.1 1 + Finsupp.single j₂.1 1))) =
      ∑ x ∈ u.1.offDiag, F x.1 x.2 := by
    have h1 : ∀ j₁ : { x // x ∈ u.1 },
        (∑ j₂ ∈ (u.1.erase j₁.1).attach,
          wedgeSign p j₁.1 (u.1.erase j₁.1) * ((m j₁.1 + 1 : ℕ) : ZMod p) *
            (wedgeSign p j₂.1 ((u.1.erase j₁.1).erase j₂.1) *
              (((m + Finsupp.single j₁.1 1 : I →₀ ℕ) j₂.1 + 1 : ℕ) : ZMod p) *
              (ω ⟨(u.1.erase j₁.1).erase j₂.1, by
                rw [Finset.card_erase_of_mem j₂.2, Finset.card_erase_of_mem j₁.2, u.2]; rfl⟩).coeff
                (m + Finsupp.single j₁.1 1 + Finsupp.single j₂.1 1))) =
        ∑ j₂ ∈ u.1.erase j₁.1, F j₁.1 j₂ := by
      intro j₁
      rw [← Finset.sum_attach (u.1.erase j₁.1) (fun j₂ => F j₁.1 j₂)]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      have hne : j₂.1 ≠ j₁.1 := (Finset.mem_erase.mp j₂.2).1
      have hm2 : (m + Finsupp.single j₁.1 1 : I →₀ ℕ) j₂.1 = m j₂.1 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
      simp only [F, dif_pos j₁.2, dif_pos j₂.2, hm2]
      ring
    simp_rw [h1]
    rw [Finset.sum_attach u.1 (fun j₁ => ∑ j₂ ∈ u.1.erase j₁, F j₁ j₂)]
    exact (sum_offDiag_eq_sum_erase' u.1 F).symm
  rw [hLHS]
  have hanti : ∀ x ∈ u.1.offDiag, F x.1 x.2 + F x.2 x.1 = 0 := by
    intro x hx
    rcases Finset.mem_offDiag.mp hx with ⟨h1, h2, hne⟩
    have h2' : x.2 ∈ u.1.erase x.1 := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
    have h1' : x.1 ∈ u.1.erase x.2 := Finset.mem_erase.mpr ⟨hne, h1⟩
    let v := (u.1.erase x.1).erase x.2
    have hv_eq : (u.1.erase x.2).erase x.1 = v := Finset.erase_right_comm
    have h1v : x.1 ∉ v := by
      rw [← hv_eq]; exact Finset.notMem_erase x.1 _
    have h2v : x.2 ∉ v := Finset.notMem_erase x.2 _
    have hins1 : insert x.2 v = u.1.erase x.1 := Finset.insert_erase h2'
    have hins2 : insert x.1 v = u.1.erase x.2 := by
      rw [← hv_eq]; exact Finset.insert_erase h1'
    have hm_comm : m + Finsupp.single x.1 1 + Finsupp.single x.2 1 =
        m + Finsupp.single x.2 1 + Finsupp.single x.1 1 := by
      rw [add_assoc, add_comm (Finsupp.single x.1 1), ← add_assoc]
    have hsub_eq : (⟨(u.1.erase x.2).erase x.1, by
        rw [Finset.card_erase_of_mem h1', Finset.card_erase_of_mem h2, u.2]; rfl⟩ :
        { s : Finset I // s.card = q }) =
        ⟨v, by rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1, u.2]; rfl⟩ :=
      Subtype.ext hv_eq
    simp only [F, dif_pos h1, dif_pos h2, dif_pos h1', dif_pos h2', hsub_eq, hm_comm]
    have hsign := wedgeSign_swap p hne v h1v h2v
    rw [hins1, hins2] at hsign
    have hEq2 : (u.1.erase x.2).erase x.1 = v := hv_eq
    simp only [hEq2]
    calc
      wedgeSign p x.1 (u.1.erase x.1) * wedgeSign p x.2 v *
          ((m x.1 + 1 : ℕ) : ZMod p) * ((m x.2 + 1 : ℕ) : ZMod p) *
          (ω ⟨v, _⟩).coeff (m + Finsupp.single x.2 1 + Finsupp.single x.1 1) +
        wedgeSign p x.2 (u.1.erase x.2) * wedgeSign p x.1 v *
          ((m x.2 + 1 : ℕ) : ZMod p) * ((m x.1 + 1 : ℕ) : ZMod p) *
          (ω ⟨v, _⟩).coeff (m + Finsupp.single x.2 1 + Finsupp.single x.1 1)
          = (wedgeSign p x.1 (u.1.erase x.1) * wedgeSign p x.2 v +
              wedgeSign p x.2 (u.1.erase x.2) * wedgeSign p x.1 v) *
            (((m x.1 + 1 : ℕ) : ZMod p) * ((m x.2 + 1 : ℕ) : ZMod p) *
              (ω ⟨v, _⟩).coeff (m + Finsupp.single x.2 1 + Finsupp.single x.1 1)) := by ring
      _ = 0 * _ := by rw [hsign]
      _ = 0 := zero_mul _
  let Slt := u.1.offDiag.filter (fun x => x.1 < x.2)
  let Sgt := u.1.offDiag.filter (fun x => x.2 < x.1)
  have hpart : u.1.offDiag = Slt ∪ Sgt := by
    ext x
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2, hne⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]
    intro x _ hlt hgt
    exact not_lt_of_gt hgt hlt
  rw [hpart, Finset.sum_union hdisj]
  have hswap : (∑ x ∈ Sgt, F x.1 x.2) = ∑ x ∈ Slt, F x.2 x.1 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_offDiag] at hx
      rw [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hx.1.2.1, hx.1.1, hx.1.2.2.symm⟩, hx.2⟩
    · intro x _ y _ hEq
      exact Prod.swap_injective hEq
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hy
      refine ⟨y.swap, Finset.mem_coe.mpr ?_, Prod.swap_swap y⟩
      rw [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hy.1.2.1, hy.1.1, hy.1.2.2.symm⟩, hy.2⟩
    · intro x _; rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x hx => hanti x (Finset.mem_filter.mp hx).1

/-! ### Section 2: Total multi-degree and coefficient formula for `invCartier` -/

private noncomputable def totDeg {I : Type u} (m : I →₀ ℕ) (s : Finset I) : I →₀ ℕ :=
  m + ∑ i ∈ s, Finsupp.single i 1

private noncomputable def indicatorP (p : ℕ) {I : Type u} (s : Finset I) : I →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i (p - 1)

private noncomputable def divP (p : ℕ) {I : Type u} (m : I →₀ ℕ) : I →₀ ℕ :=
  m.mapRange (· / p) (Nat.zero_div p)

private lemma totDeg_apply {I : Type u} [DecidableEq I] (m : I →₀ ℕ) (s : Finset I) (i : I) :
    totDeg m s i = m i + if i ∈ s then 1 else 0 := by
  simp only [totDeg, Finsupp.add_apply, Finsupp.finsetSum_apply]
  congr 1
  by_cases hi : i ∈ s
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hi hnot
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact Finsupp.single_eq_of_ne (fun h => hi (h ▸ hj))

private lemma indicatorP_apply (p : ℕ) {I : Type u} [DecidableEq I] (s : Finset I) (i : I) :
    indicatorP p s i = if i ∈ s then p - 1 else 0 := by
  simp only [indicatorP, Finsupp.finsetSum_apply]
  by_cases hi : i ∈ s
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hi hnot
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact Finsupp.single_eq_of_ne (fun h => hi (h ▸ hj))

private lemma prod_X_pow_eq_monomial (p : ℕ) {I : Type u} (s : Finset I) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial I (ZMod p)) ^ (p - 1)) =
      MvPolynomial.monomial (indicatorP p s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [indicatorP]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    simp only [indicatorP, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul]

private lemma pow_prime_eq_sum_monomial (p : ℕ) [hp : Fact p.Prime] {I : Type u}
    (f : MvPolynomial I (ZMod p)) :
    f ^ p = ∑ d ∈ f.support, MvPolynomial.monomial (p • d) (f.coeff d) := by
  conv_lhs => rw [f.as_sum]
  rw [sum_pow_prime p]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.monomial_pow, zmod_pow_prime p]

open Classical in
private lemma coeff_pow_prime (p : ℕ) [hp : Fact p.Prime] {I : Type u}
    (f : MvPolynomial I (ZMod p)) (m : I →₀ ℕ) :
    (f ^ p).coeff m =
      if ∀ i, p ∣ m i then f.coeff (divP p m) else 0 := by
  rw [pow_prime_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hp0 : 0 < p := hp.out.pos
  split_ifs with hdiv
  · have hpm : p • divP p m = m := by
      ext i
      simp only [Finsupp.smul_apply, smul_eq_mul, divP, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdiv i)
    by_cases hmem : divP p m ∈ f.support
    · rw [Finset.sum_eq_single (divP p m)]
      · simp [hpm]
      · intro d _ hne
        rw [if_neg]
        intro hEq
        apply hne
        ext i
        have hi := congrArg (fun g => g i) (hEq.trans hpm.symm)
        simp only [Finsupp.smul_apply, smul_eq_mul] at hi
        exact Nat.eq_of_mul_eq_mul_left hp0 hi
      · intro hnot; exact absurd hmem hnot
    · have hzero : f.coeff (divP p m) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hzero]
      apply Finset.sum_eq_zero
      intro d hd
      rw [if_neg]
      intro hEq
      have hdeq : d = divP p m := by
        ext i
        have hi := congrArg (fun g => g i) (hEq.trans hpm.symm)
        simp only [Finsupp.smul_apply, smul_eq_mul] at hi
        exact Nat.eq_of_mul_eq_mul_left hp0 hi
      exact hmem (hdeq ▸ hd)
  · apply Finset.sum_eq_zero
    intro d _
    rw [if_neg]
    intro hEq
    apply hdiv
    intro i
    rw [← hEq]
    exact ⟨d i, rfl⟩

private lemma invCartier_add (p : ℕ) [hp : Fact p.Prime] {I : Type u} (q : ℕ)
    (ω₁ ω₂ : DeRhamForm p I q) :
    invCartier p q (ω₁ + ω₂) = invCartier p q ω₁ + invCartier p q ω₂ := by
  unfold invCartier
  rw [Finsupp.sum_add_index']
  · intro s
    rw [zero_pow hp.out.ne_zero, zero_mul, Finsupp.single_zero]
  · intro s f g
    rw [add_pow_prime p, add_mul, Finsupp.single_add]

private lemma invCartier_smul (p : ℕ) [hp : Fact p.Prime] {I : Type u} (q : ℕ)
    (g : MvPolynomial I (ZMod p)) (ω : DeRhamForm p I q) :
    invCartier p q (g • ω) = (g ^ p) • invCartier p q ω := by
  unfold invCartier
  rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
  · refine Finsupp.sum_congr fun s f => ?_
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_pow, mul_assoc]
  · intro s
    rw [zero_pow hp.out.ne_zero, zero_mul, Finsupp.single_zero]

private lemma invCartier_apply (p : ℕ) [hp : Fact p.Prime] {I : Type u} (q : ℕ)
    (ω : DeRhamForm p I q) (s : { s : Finset I // s.card = q }) :
    invCartier p q ω s = (ω s) ^ p * ∏ i ∈ s.1, MvPolynomial.X i ^ (p - 1) := by
  unfold invCartier
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hs : s ∈ ω.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hne
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hs hnot
  · have h0 : ω s = 0 := Finsupp.notMem_support_iff.mp hs
    rw [h0, zero_pow hp.out.ne_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finsupp.single_eq_of_ne]
    intro hEq
    exact hs (hEq ▸ ht)

open Classical in
private lemma invCartier_coeff (p : ℕ) [hp : Fact p.Prime] {I : Type u} [DecidableEq I] (q : ℕ)
    (ω : DeRhamForm p I q) (s : { s : Finset I // s.card = q }) (m : I →₀ ℕ) :
    (invCartier p q ω s).coeff m =
      if ∀ i, p ∣ totDeg m s.1 i then
        (ω s).coeff (divP p (m - indicatorP p s.1))
      else 0 := by
  rw [invCartier_apply, prod_X_pow_eq_monomial]
  have hp1 : 1 ≤ p := hp.out.one_le
  by_cases hle : indicatorP p s.1 ≤ m
  · have hm : m = (m - indicatorP p s.1) + indicatorP p s.1 := (tsub_add_cancel_of_le hle).symm
    have hcoeff : ((ω s) ^ p * MvPolynomial.monomial (indicatorP p s.1) 1).coeff m =
        ((ω s) ^ p).coeff (m - indicatorP p s.1) := by
      conv_lhs => rw [hm]
      rw [MvPolynomial.coeff_mul_monomial, mul_one]
    rw [hcoeff, coeff_pow_prime]
    have hdiv_iff : (∀ i, p ∣ (m - indicatorP p s.1) i) ↔ (∀ i, p ∣ totDeg m s.1 i) := by
      refine forall_congr' fun i => ?_
      have hi_le : indicatorP p s.1 i ≤ m i := hle i
      rw [indicatorP_apply] at hi_le
      rw [Finsupp.tsub_apply, totDeg_apply, indicatorP_apply]
      split_ifs with his
      · simp only [his, ↓reduceIte] at hi_le
        have hEq : m i + 1 = (m i - (p - 1)) + p := by omega
        rw [hEq, Nat.dvd_add_self_right]
      · simp only [Nat.sub_zero, add_zero]
    simp only [hdiv_iff]
  · have hzero : ((ω s) ^ p * MvPolynomial.monomial (indicatorP p s.1) 1).coeff m = 0 := by
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rcases Finset.mem_antidiagonal.mp hx with hsum
      by_cases h2 : x.2 = indicatorP p s.1
      · exfalso
        apply hle
        intro i
        rw [← hsum, Finsupp.add_apply, h2]
        exact Nat.le_add_left _ _
      · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm h2), mul_zero]
    rw [hzero]
    rw [if_neg]
    intro hdiv
    apply hle
    intro i
    rw [indicatorP_apply]
    split_ifs with his
    · have hd := hdiv i
      rw [totDeg_apply, if_pos his] at hd
      obtain ⟨k, hk⟩ := hd
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk
        · exact hpos
      have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hkpos
      omega
    · exact Nat.zero_le _

private lemma deRhamDiff_invCartier (p : ℕ) [hp : Fact p.Prime] {I : Type u} [LinearOrder I]
    (q : ℕ) (ω : DeRhamForm p I q) :
    deRhamDiff p q (invCartier p q ω) = 0 := by
  classical
  ext t m
  rw [Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero, deRhamDiff_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [invCartier_coeff]
  split_ifs with hdiv
  · have hdj := hdiv j.1
    rw [totDeg_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      if_neg (Finset.notMem_erase j.1 t.1), add_zero] at hdj
    have hz : ((m j.1 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdj
    rw [hz, mul_zero, zero_mul]
  · rw [mul_zero]

private lemma deRhamDiff_coeff_eq_zero_of_p_dvd (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (η : DeRhamForm p I q) (t : { t : Finset I // t.card = q + 1 }) (m : I →₀ ℕ)
    (hdiv : ∀ i, p ∣ totDeg m t.1 i) :
    (deRhamDiff p q η t).coeff m = 0 := by
  rw [deRhamDiff_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have hdj := hdiv j.1
  rw [totDeg_apply, if_pos j.2] at hdj
  have hz : ((m j.1 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdj
  rw [hz, mul_zero, zero_mul]

private lemma invCartier_eq_zero_of_coeff (p : ℕ) [hp : Fact p.Prime] {I : Type u} [DecidableEq I]
    (q : ℕ) (ω : DeRhamForm p I q)
    (h : ∀ s m, (∀ i, p ∣ totDeg m s.1 i) → (invCartier p q ω s).coeff m = 0) :
    ω = 0 := by
  classical
  ext s d
  rw [Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero]
  let m : I →₀ ℕ := p • d + indicatorP p s.1
  have hdiv : ∀ i, p ∣ totDeg m s.1 i := by
    intro i
    rw [totDeg_apply]
    simp only [m, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, indicatorP_apply]
    split_ifs with his
    · have hp1 : 1 ≤ p := hp.out.one_le
      have hEq : p * d i + (p - 1) + 1 = p * (d i + 1) := by
        rw [mul_add, mul_one]; omega
      rw [hEq]
      exact ⟨d i + 1, rfl⟩
    · simp
  have h0 := h s m hdiv
  rw [invCartier_coeff, if_pos hdiv] at h0
  have hsub : divP p (m - indicatorP p s.1) = d := by
    ext i
    simp only [m, divP, Finsupp.mapRange_apply, Finsupp.tsub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
    exact Nat.mul_div_right (d i) hp.out.pos
  rwa [hsub] at h0

/-! ### Section 3: Contracting homotopy and surjectivity onto de Rham cohomology -/

open Classical in
private noncomputable def extractCartierPreimage (p : ℕ) {I : Type u} [DecidableEq I] (q : ℕ)
    (ω : DeRhamForm p I q) : DeRhamForm p I q :=
  ω.sum fun s f =>
    Finsupp.single s (∑ m ∈ f.support,
      if ∀ i, p ∣ totDeg m s.1 i then
        MvPolynomial.monomial (divP p (m - indicatorP p s.1)) (f.coeff m)
      else 0)

open Classical in
private lemma invCartier_extract_coeff (p : ℕ) [hp : Fact p.Prime] {I : Type u} [DecidableEq I]
    (q : ℕ) (ω : DeRhamForm p I q) (s : { s : Finset I // s.card = q }) (m : I →₀ ℕ) :
    (invCartier p q (extractCartierPreimage p q ω) s).coeff m =
      if ∀ i, p ∣ totDeg m s.1 i then (ω s).coeff m else 0 := by
  rw [invCartier_coeff]
  split_ifs with hdiv
  · have hextract_s : extractCartierPreimage p q ω s =
        ∑ m' ∈ (ω s).support,
          if ∀ i, p ∣ totDeg m' s.1 i then
            MvPolynomial.monomial (divP p (m' - indicatorP p s.1)) ((ω s).coeff m')
          else 0 := by
      unfold extractCartierPreimage
      rw [Finsupp.sum_apply, Finsupp.sum]
      by_cases hs : s ∈ ω.support
      · rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hne
          exact Finsupp.single_eq_of_ne hne.symm
        · intro hnot; exact absurd hs hnot
      · have h0 : ω s = 0 := Finsupp.notMem_support_iff.mp hs
        rw [h0, MvPolynomial.support_zero, Finset.sum_empty]
        apply Finset.sum_eq_zero
        intro t ht
        rw [Finsupp.single_eq_of_ne]
        intro hEq
        exact hs (hEq ▸ ht)
    rw [hextract_s, MvPolynomial.coeff_sum]
    have hrecon : ∀ m' : I →₀ ℕ, (∀ i, p ∣ totDeg m' s.1 i) →
        p • divP p (m' - indicatorP p s.1) + indicatorP p s.1 = m' := by
      intro m' hm'
      ext i
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, divP,
        Finsupp.mapRange_apply, Finsupp.tsub_apply, indicatorP_apply]
      have hdi := hm' i
      rw [totDeg_apply] at hdi
      by_cases his : i ∈ s.1
      · simp only [if_pos his] at hdi ⊢
        obtain ⟨k, hk⟩ := hdi
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hk
          · exact hpos
        have hp1 : 1 ≤ p := hp.out.one_le
        have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hkpos
        have h1 : m' i - (p - 1) = p * (k - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]; omega
        rw [h1, Nat.mul_div_right (k - 1) hp.out.pos, Nat.mul_sub_left_distrib, mul_one]
        omega
      · simp only [if_neg his, Nat.sub_zero, add_zero] at hdi ⊢
        exact Nat.mul_div_cancel' hdi
    by_cases hm : m ∈ (ω s).support
    · rw [Finset.sum_eq_single m]
      · simp [hdiv]
      · intro m' _ hne
        split_ifs with hdiv'
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro hEq
          apply hne
          rw [← hrecon m' hdiv', ← hrecon m hdiv, hEq]
        · simp
      · intro hnot; exact absurd hm hnot
    · have h0 : (ω s).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [h0]
      apply Finset.sum_eq_zero
      intro m' hm'
      split_ifs with hdiv'
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        have hmEq : m' = m := by
          rw [← hrecon m' hdiv', ← hrecon m hdiv, hEq]
        exact hm (hmEq ▸ hm')
      · simp
  · rfl

private noncomputable def witnessIdx (p : ℕ) {I : Type u} [LinearOrder I]
    (α : I →₀ ℕ) (hα : ∃ j, ¬ p ∣ α j) : I :=
  (α.support.filter (fun j => ¬ p ∣ α j)).min' (by
    obtain ⟨j, hj⟩ := hα
    refine ⟨j, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hj⟩⟩
    intro h0
    exact hj (h0 ▸ dvd_zero p))

private lemma witnessIdx_not_dvd (p : ℕ) {I : Type u} [LinearOrder I]
    (α : I →₀ ℕ) (hα : ∃ j, ¬ p ∣ α j) :
    ¬ p ∣ α (witnessIdx p α hα) := by
  unfold witnessIdx
  exact (Finset.mem_filter.mp (Finset.min'_mem (α.support.filter (fun j => ¬ p ∣ α j)) _)).2

private lemma witnessIdx_pos (p : ℕ) {I : Type u} [LinearOrder I]
    (α : I →₀ ℕ) (hα : ∃ j, ¬ p ∣ α j) :
    0 < α (witnessIdx p α hα) :=
  Nat.pos_of_ne_zero fun h0 => witnessIdx_not_dvd p α hα (h0 ▸ dvd_zero p)

open Classical in
private noncomputable def homotopy (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (ω : DeRhamForm p I (q + 1)) : DeRhamForm p I q :=
  ω.sum fun s f =>
    ∑ β ∈ f.support,
      if hα : ∃ j, ¬ p ∣ totDeg β s.1 j then
        let j := witnessIdx p (totDeg β s.1) hα
        if hj : j ∈ s.1 then
          Finsupp.single ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; rfl⟩
            (MvPolynomial.monomial (β + Finsupp.single j 1)
              (wedgeSign p j (s.1.erase j) * ((totDeg β s.1 j : ℕ) : ZMod p)⁻¹ * f.coeff β))
        else 0
      else 0

open Classical in
private lemma homotopy_coeff (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (ω : DeRhamForm p I (q + 1)) (u : { u : Finset I // u.card = q }) (m : I →₀ ℕ) :
    (homotopy p q ω u).coeff m =
      if hα : ∃ j, ¬ p ∣ totDeg m u.1 j then
        let j := witnessIdx p (totDeg m u.1) hα
        if hj : j ∉ u.1 then
          wedgeSign p j u.1 * ((totDeg m u.1 j : ℕ) : ZMod p)⁻¹ *
            (ω ⟨insert j u.1, by rw [Finset.card_insert_of_notMem hj, u.2]⟩).coeff
              (m - Finsupp.single j 1)
        else 0
      else 0 := by
  unfold homotopy
  rw [Finsupp.sum_apply, Finsupp.sum, MvPolynomial.coeff_sum]
  simp_rw [Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ (s : { s : Finset I // s.card = q + 1 }) (β : I →₀ ℕ),
      ((if hα : ∃ j, ¬ p ∣ totDeg β s.1 j then
          let j := witnessIdx p (totDeg β s.1) hα
          if hj : j ∈ s.1 then
            Finsupp.single ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; rfl⟩
              (MvPolynomial.monomial (β + Finsupp.single j 1)
                (wedgeSign p j (s.1.erase j) * ((totDeg β s.1 j : ℕ) : ZMod p)⁻¹ *
                  (ω s).coeff β))
          else 0
        else 0) u).coeff m =
      if hα : ∃ j, ¬ p ∣ totDeg β s.1 j then
        let j := witnessIdx p (totDeg β s.1) hα
        if hj : j ∈ s.1 then
          if s.1.erase j = u.1 ∧ β + Finsupp.single j 1 = m then
            wedgeSign p j (s.1.erase j) * ((totDeg β s.1 j : ℕ) : ZMod p)⁻¹ * (ω s).coeff β
          else 0
        else 0
      else 0 := by
    intro s β
    by_cases hα : ∃ j, ¬ p ∣ totDeg β s.1 j
    · rw [dif_pos hα, dif_pos hα]
      let j := witnessIdx p (totDeg β s.1) hα
      by_cases hj : j ∈ s.1
      · rw [dif_pos hj, dif_pos hj]
        by_cases hEq : s.1.erase j = u.1 ∧ β + Finsupp.single j 1 = m
        · rw [if_pos hEq]
          have hsub : (⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; rfl⟩ :
              { u : Finset I // u.card = q }) = u := Subtype.ext hEq.1
          rw [hsub, Finsupp.single_eq_same, MvPolynomial.coeff_monomial, if_pos hEq.2]
        · rw [if_neg hEq]
          by_cases hsu : s.1.erase j = u.1
          · have hbm : β + Finsupp.single j 1 ≠ m := fun h => hEq ⟨hsu, h⟩
            have hsub : (⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; rfl⟩ :
                { u : Finset I // u.card = q }) = u := Subtype.ext hsu
            rw [hsub, Finsupp.single_eq_same, MvPolynomial.coeff_monomial, if_neg hbm]
          · have hsub : (⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; rfl⟩ :
                { u : Finset I // u.card = q }) ≠ u := fun h => hsu (congrArg Subtype.val h)
            rw [Finsupp.single_eq_of_ne hsub.symm, MvPolynomial.coeff_zero]
      · rw [dif_neg hj, dif_neg hj]; simp
    · rw [dif_neg hα, dif_neg hα]; simp
  simp_rw [hterm]
  have htot_eq : ∀ (s : { s : Finset I // s.card = q + 1 }) (β : I →₀ ℕ) (j : I),
      j ∈ s.1 → s.1.erase j = u.1 → β + Finsupp.single j 1 = m →
      totDeg β s.1 = totDeg m u.1 := by
    intro s β j hj hsu hbm
    ext i
    rw [totDeg_apply, totDeg_apply, ← hbm, ← hsu, Finsupp.add_apply]
    by_cases hij : i = j
    · subst hij
      simp [hj]
    · rw [Finsupp.single_eq_of_ne hij]
      simp [Finset.mem_erase, hij]
  by_cases hα : ∃ j, ¬ p ∣ totDeg m u.1 j
  · rw [dif_pos hα]
    let j := witnessIdx p (totDeg m u.1) hα
    by_cases hj : j ∉ u.1
    · rw [dif_pos hj]
      let s₀ : { s : Finset I // s.card = q + 1 } :=
        ⟨insert j u.1, by rw [Finset.card_insert_of_notMem hj, u.2]⟩
      let β₀ : I →₀ ℕ := m - Finsupp.single j 1
      have hmj_pos : 0 < m j := by
        have hpos := witnessIdx_pos p (totDeg m u.1) hα
        rw [totDeg_apply, if_neg hj, add_zero] at hpos
        exact hpos
      have hβ₀_add : β₀ + Finsupp.single j 1 = m := by
        ext i
        simp only [β₀, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hij : i = j
        · subst hij
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hij]
          simp
      have htot₀ : totDeg β₀ s₀.1 = totDeg m u.1 :=
        htot_eq s₀ β₀ j (Finset.mem_insert_self j u.1) (Finset.erase_insert hj) hβ₀_add
      have hzero_other : ∀ s ∈ ω.support, ∀ β ∈ (ω s).support,
          (s ≠ s₀ ∨ β ≠ β₀) →
          (if hα' : ∃ j', ¬ p ∣ totDeg β s.1 j' then
            let j' := witnessIdx p (totDeg β s.1) hα'
            if hj' : j' ∈ s.1 then
              if s.1.erase j' = u.1 ∧ β + Finsupp.single j' 1 = m then
                wedgeSign p j' (s.1.erase j') * ((totDeg β s.1 j' : ℕ) : ZMod p)⁻¹ * (ω s).coeff β
              else 0
            else 0
          else 0) = 0 := by
        intro s _ β _ hne
        by_cases hα' : ∃ j', ¬ p ∣ totDeg β s.1 j'
        · rw [dif_pos hα']
          by_cases hj' : witnessIdx p (totDeg β s.1) hα' ∈ s.1
          · rw [dif_pos hj']
            rw [if_neg]
            rintro ⟨hsu, hbm⟩
            have htot := htot_eq s β _ hj' hsu hbm
            have hjEq : witnessIdx p (totDeg β s.1) hα' = j := by
              simp only [j, htot]
            rw [hjEq] at hj' hsu hbm
            have hsEq : s = s₀ := by
              apply Subtype.ext
              change s.1 = insert j u.1
              rw [← hsu, Finset.insert_erase hj']
            have hβEq : β = β₀ := by
              change β = m - Finsupp.single j 1
              rw [← hbm]
              ext i
              simp only [Finsupp.tsub_apply, Finsupp.add_apply]
              exact (Nat.add_sub_cancel _ _).symm
            rcases hne with hsne | hβne
            · exact hsne hsEq
            · exact hβne hβEq
          · rw [dif_neg hj']
        · rw [dif_neg hα']
      by_cases hs₀ : s₀ ∈ ω.support
      · rw [Finset.sum_eq_single s₀]
        · by_cases hβ₀ : β₀ ∈ (ω s₀).support
          · rw [Finset.sum_eq_single β₀]
            · have hα₀ : ∃ j', ¬ p ∣ totDeg β₀ s₀.1 j' := htot₀.symm ▸ hα
              rw [dif_pos hα₀]
              simp only [htot₀]
              change (if hj' : j ∈ insert j u.1 then
                if (insert j u.1).erase j = u.1 ∧ β₀ + Finsupp.single j 1 = m then
                  wedgeSign p j ((insert j u.1).erase j) * ((totDeg m u.1 j : ℕ) : ZMod p)⁻¹ *
                    (ω s₀).coeff β₀
                else 0 else 0) = _
              rw [dif_pos (Finset.mem_insert_self j u.1), Finset.erase_insert hj,
                if_pos ⟨rfl, hβ₀_add⟩]
            · intro β hβ hne
              exact hzero_other s₀ hs₀ β hβ (Or.inr hne)
            · intro hnot; exact absurd hβ₀ hnot
          · have hc0 : (ω s₀).coeff β₀ = 0 := MvPolynomial.notMem_support_iff.mp hβ₀
            change _ = wedgeSign p j u.1 * ((totDeg m u.1 j : ℕ) : ZMod p)⁻¹ * (ω s₀).coeff β₀
            rw [hc0, mul_zero]
            refine Finset.sum_eq_zero fun β hβ => ?_
            exact hzero_other s₀ hs₀ β hβ (Or.inr fun h => hβ₀ (h ▸ hβ))
        · intro s hs hne
          refine Finset.sum_eq_zero fun β hβ => ?_
          exact hzero_other s hs β hβ (Or.inl hne)
        · intro hnot; exact absurd hs₀ hnot
      · have h0 : ω s₀ = 0 := Finsupp.notMem_support_iff.mp hs₀
        change _ = wedgeSign p j u.1 * ((totDeg m u.1 j : ℕ) : ZMod p)⁻¹ * (ω s₀).coeff β₀
        rw [h0, MvPolynomial.coeff_zero, mul_zero]
        refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun β hβ => ?_
        exact hzero_other s hs β hβ (Or.inl fun h => hs₀ (h ▸ hs))
    · rw [dif_neg hj]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun β _ => ?_
      by_cases hα' : ∃ j', ¬ p ∣ totDeg β s.1 j'
      · rw [dif_pos hα']
        by_cases hj' : witnessIdx p (totDeg β s.1) hα' ∈ s.1
        · rw [dif_pos hj', if_neg]
          rintro ⟨hsu, hbm⟩
          have htot := htot_eq s β _ hj' hsu hbm
          have hjEq : witnessIdx p (totDeg β s.1) hα' = j := by simp only [j, htot]
          rw [hjEq] at hsu
          exact hj (by rw [← hsu]; exact Finset.notMem_erase _ _)
        · rw [dif_neg hj']
      · rw [dif_neg hα']
  · rw [dif_neg hα]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun β _ => ?_
    by_cases hα' : ∃ j', ¬ p ∣ totDeg β s.1 j'
    · rw [dif_pos hα']
      by_cases hj' : witnessIdx p (totDeg β s.1) hα' ∈ s.1
      · rw [dif_pos hj', if_neg]
        rintro ⟨hsu, hbm⟩
        exact hα ((htot_eq s β _ hj' hsu hbm) ▸ hα')
      · rw [dif_neg hj']
    · rw [dif_neg hα']

private lemma deRhamDiff_homotopy_of_closed (p : ℕ) [hp : Fact p.Prime] {I : Type u}
    [LinearOrder I] (q : ℕ) (ω : DeRhamForm p I (q + 1))
    (hclosed : deRhamDiff p (q + 1) ω = 0)
    (hndiv : ∀ s m, (∀ i, p ∣ totDeg m s.1 i) → (ω s).coeff m = 0) :
    deRhamDiff p q (homotopy p q ω) = ω := by
  classical
  ext t m
  rw [deRhamDiff_coeff]
  by_cases hα : ∃ j, ¬ p ∣ totDeg m t.1 j
  · let j := witnessIdx p (totDeg m t.1) hα
    have hj_ndvd : ¬ p ∣ totDeg m t.1 j := witnessIdx_not_dvd p (totDeg m t.1) hα
    have htot_k : ∀ k : { x // x ∈ t.1 },
        totDeg (m + Finsupp.single k.1 1) (t.1.erase k.1) = totDeg m t.1 := by
      intro k
      ext i
      rw [totDeg_apply, totDeg_apply, Finsupp.add_apply]
      by_cases hik : i = k.1
      · subst hik; simp [k.2]
      · rw [Finsupp.single_eq_of_ne hik]
        simp [Finset.mem_erase, hik]
    by_cases hjt : j ∈ t.1
    · rw [Finset.sum_eq_single ⟨j, hjt⟩]
      · rw [homotopy_coeff]
        have hα' : ∃ j', ¬ p ∣ totDeg (m + Finsupp.single j 1) (t.1.erase j) j' :=
          (htot_k ⟨j, hjt⟩).symm ▸ hα
        rw [dif_pos hα']
        simp only [htot_k ⟨j, hjt⟩]
        change wedgeSign p j (t.1.erase j) * ((m j + 1 : ℕ) : ZMod p) *
          (if hj' : j ∉ t.1.erase j then
            wedgeSign p j (t.1.erase j) * ((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ *
              (ω ⟨insert j (t.1.erase j), by
                rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hjt, t.2]; rfl⟩).coeff
                (m + Finsupp.single j 1 - Finsupp.single j 1)
          else 0) = (ω t).coeff m
        rw [dif_pos (Finset.notMem_erase j t.1)]
        have hins : (⟨insert j (t.1.erase j), by
            rw [Finset.card_insert_of_notMem (Finset.notMem_erase j t.1),
              Finset.card_erase_of_mem hjt, t.2]; rfl⟩ :
            { s : Finset I // s.card = q + 1 }) = t :=
          Subtype.ext (Finset.insert_erase hjt)
        have hsub : m + Finsupp.single j 1 - Finsupp.single j 1 = m := by
          ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; exact Nat.add_sub_cancel _ _
        have hmj : totDeg m t.1 j = m j + 1 := by rw [totDeg_apply, if_pos hjt]
        have hmj_ndvd : ¬ p ∣ (m j + 1) := by rwa [← hmj]
        rw [hins, hsub, hmj]
        calc
          wedgeSign p j (t.1.erase j) * ((m j + 1 : ℕ) : ZMod p) *
              (wedgeSign p j (t.1.erase j) * ((m j + 1 : ℕ) : ZMod p)⁻¹ * (ω t).coeff m)
              = (wedgeSign p j (t.1.erase j) * wedgeSign p j (t.1.erase j)) *
                (((m j + 1 : ℕ) : ZMod p) * ((m j + 1 : ℕ) : ZMod p)⁻¹) * (ω t).coeff m := by ring
          _ = 1 * 1 * (ω t).coeff m := by
              rw [wedgeSign_mul_self, zmod_mul_inv_of_not_dvd p hmj_ndvd]
          _ = (ω t).coeff m := by ring
      · intro k _ hkne
        rw [homotopy_coeff]
        have hα' : ∃ j', ¬ p ∣ totDeg (m + Finsupp.single k.1 1) (t.1.erase k.1) j' :=
          (htot_k k).symm ▸ hα
        rw [dif_pos hα']
        simp only [htot_k k]
        have hjk : j ≠ k.1 := fun h => hkne (Subtype.ext h.symm)
        have hjmem : j ∈ t.1.erase k.1 := Finset.mem_erase.mpr ⟨hjk, hjt⟩
        change wedgeSign p k.1 (t.1.erase k.1) * ((m k.1 + 1 : ℕ) : ZMod p) *
          (if hj' : j ∉ t.1.erase k.1 then _ else 0) = 0
        rw [dif_neg (not_not.mpr hjmem), mul_zero]
      · intro hnot; exact absurd (Finset.mem_attach t.1 ⟨j, hjt⟩) hnot
    · have hmj_pos : 0 < m j := by
        have hpos := witnessIdx_pos p (totDeg m t.1) hα
        rw [totDeg_apply, if_neg hjt, add_zero] at hpos
        exact hpos
      have hmj_eq : totDeg m t.1 j = m j := by rw [totDeg_apply, if_neg hjt, add_zero]
      let u' : { u : Finset I // u.card = q + 2 } :=
        ⟨insert j t.1, by rw [Finset.card_insert_of_notMem hjt, t.2]⟩
      let m₀ : I →₀ ℕ := m - Finsupp.single j 1
      have hm₀_add : m₀ + Finsupp.single j 1 = m := by
        ext i
        simp only [m₀, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hij : i = j
        · subst hij; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hij]; simp
      have h0 : (deRhamDiff p (q + 1) ω u').coeff m₀ = 0 := by
        rw [hclosed, Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero]
      rw [deRhamDiff_coeff] at h0
      have hsplit : (∑ k ∈ u'.1.attach,
          wedgeSign p k.1 (u'.1.erase k.1) * ((m₀ k.1 + 1 : ℕ) : ZMod p) *
            (ω ⟨u'.1.erase k.1, by rw [Finset.card_erase_of_mem k.2, u'.2]; rfl⟩).coeff
              (m₀ + Finsupp.single k.1 1)) =
          wedgeSign p j t.1 * ((totDeg m t.1 j : ℕ) : ZMod p) * (ω t).coeff m +
          ∑ k ∈ t.1.attach,
            wedgeSign p k.1 (insert j (t.1.erase k.1)) * ((m k.1 + 1 : ℕ) : ZMod p) *
              (ω ⟨insert j (t.1.erase k.1), by
                rw [Finset.card_insert_of_notMem (fun h => hjt (Finset.erase_subset _ _ h)),
                  Finset.card_erase_of_mem k.2, t.2]; rfl⟩).coeff
                (m + Finsupp.single k.1 1 - Finsupp.single j 1) := by
        let G : I → ZMod p := fun k =>
          if hk : k ∈ u'.1 then
            wedgeSign p k (u'.1.erase k) * ((m₀ k + 1 : ℕ) : ZMod p) *
              (ω ⟨u'.1.erase k, by rw [Finset.card_erase_of_mem hk, u'.2]; rfl⟩).coeff
                (m₀ + Finsupp.single k 1)
          else 0
        have hLHS : (∑ k ∈ u'.1.attach,
            wedgeSign p k.1 (u'.1.erase k.1) * ((m₀ k.1 + 1 : ℕ) : ZMod p) *
              (ω ⟨u'.1.erase k.1, by rw [Finset.card_erase_of_mem k.2, u'.2]; rfl⟩).coeff
                (m₀ + Finsupp.single k.1 1)) = ∑ k ∈ u'.1, G k := by
          rw [← Finset.sum_attach u'.1 G]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [G, dif_pos k.2]
        rw [hLHS]
        change (∑ k ∈ insert j t.1, G k) = _
        rw [Finset.sum_insert hjt]
        congr 1
        · have hj_u : j ∈ u'.1 := Finset.mem_insert_self j t.1
          have herase : u'.1.erase j = t.1 := Finset.erase_insert hjt
          have hm₀j : m₀ j + 1 = totDeg m t.1 j := by
            rw [hmj_eq]
            simp only [m₀, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          simp only [G, dif_pos hj_u, herase, hm₀_add, hm₀j]
        · rw [← Finset.sum_attach t.1 G]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hku : k.1 ∈ u'.1 := Finset.mem_insert_of_mem k.2
          have hkj : k.1 ≠ j := fun h => hjt (h ▸ k.2)
          have herase : u'.1.erase k.1 = insert j (t.1.erase k.1) :=
            Finset.erase_insert_of_ne hkj.symm
          have hm₀k : m₀ k.1 = m k.1 := by
            simp only [m₀, Finsupp.tsub_apply]
            rw [Finsupp.single_eq_of_ne hkj, Nat.sub_zero]
          have hm_comm : m₀ + Finsupp.single k.1 1 =
              m + Finsupp.single k.1 1 - Finsupp.single j 1 := by
            ext i
            simp only [m₀, Finsupp.add_apply, Finsupp.tsub_apply]
            by_cases hij : i = j
            · subst hij
              rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hkj.symm, add_zero, add_zero]
            · rw [Finsupp.single_eq_of_ne hij, Nat.sub_zero, Nat.sub_zero]
          simp only [G, dif_pos hku, herase, hm₀k, hm_comm]
      rw [hsplit] at h0
      have hterm_eq : ∀ k : { x // x ∈ t.1 },
          wedgeSign p k.1 (t.1.erase k.1) * ((m k.1 + 1 : ℕ) : ZMod p) *
            (homotopy p q ω ⟨t.1.erase k.1, by rw [Finset.card_erase_of_mem k.2, t.2]; rfl⟩).coeff
              (m + Finsupp.single k.1 1) =
          - (wedgeSign p j t.1 * ((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ *
            (wedgeSign p k.1 (insert j (t.1.erase k.1)) * ((m k.1 + 1 : ℕ) : ZMod p) *
              (ω ⟨insert j (t.1.erase k.1), by
                rw [Finset.card_insert_of_notMem (fun h => hjt (Finset.erase_subset _ _ h)),
                  Finset.card_erase_of_mem k.2, t.2]; rfl⟩).coeff
                (m + Finsupp.single k.1 1 - Finsupp.single j 1))) := by
        intro k
        rw [homotopy_coeff]
        have hα' : ∃ j', ¬ p ∣ totDeg (m + Finsupp.single k.1 1) (t.1.erase k.1) j' :=
          (htot_k k).symm ▸ hα
        have hj_not : j ∉ t.1.erase k.1 := fun h => hjt (Finset.erase_subset _ _ h)
        rw [dif_pos hα']
        simp only [htot_k k]
        change wedgeSign p k.1 (t.1.erase k.1) * ((m k.1 + 1 : ℕ) : ZMod p) *
          (if hj' : j ∉ t.1.erase k.1 then
            wedgeSign p j (t.1.erase k.1) * ((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ *
              (ω ⟨insert j (t.1.erase k.1), by
                rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem k.2, t.2]; rfl⟩).coeff
                (m + Finsupp.single k.1 1 - Finsupp.single j 1)
          else 0) = _
        rw [dif_pos hj_not]
        have hkj : k.1 ≠ j := fun h => hjt (h ▸ k.2)
        have hswap := wedgeSign_swap p hkj (t.1.erase k.1) (Finset.notMem_erase k.1 t.1) hj_not
        rw [Finset.insert_erase k.2] at hswap
        have hsign : wedgeSign p k.1 (t.1.erase k.1) * wedgeSign p j (t.1.erase k.1) =
            - (wedgeSign p j t.1 * wedgeSign p k.1 (insert j (t.1.erase k.1))) := by
          have h1 : wedgeSign p j t.1 * wedgeSign p k.1 (t.1.erase k.1) =
              - (wedgeSign p k.1 (insert j (t.1.erase k.1)) * wedgeSign p j (t.1.erase k.1)) :=
            eq_neg_of_add_eq_zero_right hswap
          have h2 := congrArg (fun x => wedgeSign p j t.1 * (x * wedgeSign p j (t.1.erase k.1))) h1
          calc
            wedgeSign p k.1 (t.1.erase k.1) * wedgeSign p j (t.1.erase k.1)
                = (wedgeSign p j t.1 * wedgeSign p j t.1) *
                  (wedgeSign p k.1 (t.1.erase k.1) * wedgeSign p j (t.1.erase k.1)) := by
                    rw [wedgeSign_mul_self, one_mul]
            _ = wedgeSign p j t.1 *
                  (wedgeSign p j t.1 * wedgeSign p k.1 (t.1.erase k.1) *
                    wedgeSign p j (t.1.erase k.1)) := by ring
            _ = wedgeSign p j t.1 *
                  (- (wedgeSign p k.1 (insert j (t.1.erase k.1)) *
                    wedgeSign p j (t.1.erase k.1)) * wedgeSign p j (t.1.erase k.1)) := h2
            _ = - (wedgeSign p j t.1 * wedgeSign p k.1 (insert j (t.1.erase k.1)) *
                  (wedgeSign p j (t.1.erase k.1) * wedgeSign p j (t.1.erase k.1))) := by ring
            _ = - (wedgeSign p j t.1 * wedgeSign p k.1 (insert j (t.1.erase k.1))) := by
                  rw [wedgeSign_mul_self, mul_one]
        calc
          wedgeSign p k.1 (t.1.erase k.1) * ((m k.1 + 1 : ℕ) : ZMod p) *
              (wedgeSign p j (t.1.erase k.1) * ((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ *
                (ω ⟨insert j (t.1.erase k.1), _⟩).coeff
                  (m + Finsupp.single k.1 1 - Finsupp.single j 1))
              = (wedgeSign p k.1 (t.1.erase k.1) * wedgeSign p j (t.1.erase k.1)) *
                (((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ * ((m k.1 + 1 : ℕ) : ZMod p) *
                  (ω ⟨insert j (t.1.erase k.1), _⟩).coeff
                    (m + Finsupp.single k.1 1 - Finsupp.single j 1)) := by ring
          _ = - (wedgeSign p j t.1 * wedgeSign p k.1 (insert j (t.1.erase k.1))) *
                (((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ * ((m k.1 + 1 : ℕ) : ZMod p) *
                  (ω ⟨insert j (t.1.erase k.1), _⟩).coeff
                    (m + Finsupp.single k.1 1 - Finsupp.single j 1)) := by rw [hsign]
          _ = _ := by ring
      simp_rw [hterm_eq, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hsum_eq : (∑ k ∈ t.1.attach,
          wedgeSign p k.1 (insert j (t.1.erase k.1)) * ((m k.1 + 1 : ℕ) : ZMod p) *
            (ω ⟨insert j (t.1.erase k.1), by
              rw [Finset.card_insert_of_notMem (fun h => hjt (Finset.erase_subset _ _ h)),
                Finset.card_erase_of_mem k.2, t.2]; rfl⟩).coeff
              (m + Finsupp.single k.1 1 - Finsupp.single j 1)) =
          - (wedgeSign p j t.1 * ((totDeg m t.1 j : ℕ) : ZMod p) * (ω t).coeff m) :=
        eq_neg_of_add_eq_zero_right h0
      rw [hsum_eq]
      calc
        - (wedgeSign p j t.1 * ((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ *
            - (wedgeSign p j t.1 * ((totDeg m t.1 j : ℕ) : ZMod p) * (ω t).coeff m))
            = (wedgeSign p j t.1 * wedgeSign p j t.1) *
              (((totDeg m t.1 j : ℕ) : ZMod p)⁻¹ * ((totDeg m t.1 j : ℕ) : ZMod p)) *
              (ω t).coeff m := by ring
        _ = 1 * 1 * (ω t).coeff m := by
            rw [wedgeSign_mul_self, zmod_inv_mul_of_not_dvd p hj_ndvd]
        _ = (ω t).coeff m := by ring
  · push Not at hα
    rw [← deRhamDiff_coeff, deRhamDiff_coeff_eq_zero_of_p_dvd p q (homotopy p q ω) t m hα,
      hndiv t m hα]

private lemma cartier_surj_zero (p : ℕ) [hp : Fact p.Prime] {I : Type u} [LinearOrder I]
    (ω : DeRhamForm p I 0) (hclosed : deRhamDiff p 0 ω = 0) :
    ∃ τ : DeRhamForm p I 0, invCartier p 0 τ = ω := by
  classical
  let τ := extractCartierPreimage p 0 ω
  refine ⟨τ, ?_⟩
  let ω' := ω - invCartier p 0 τ
  have hclosed' : deRhamDiff p 0 ω' = 0 := by
    rw [deRhamDiff_sub, hclosed, deRhamDiff_invCartier, sub_self]
  have hω'_zero : ω' = 0 := by
    ext s m
    rw [Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero]
    by_cases hdiv : ∀ i, p ∣ totDeg m s.1 i
    · change (ω s - invCartier p 0 τ s).coeff m = 0
      rw [coeff_sub', invCartier_extract_coeff, if_pos hdiv, sub_self]
    · push Not at hdiv
      obtain ⟨j, hj⟩ := hdiv
      have hs0 : s.1 = ∅ := Finset.card_eq_zero.mp s.2
      rw [totDeg_apply, hs0, if_neg (Finset.notMem_empty j), add_zero] at hj
      have hmj_pos : 0 < m j := Nat.pos_of_ne_zero fun h0 => hj (h0 ▸ dvd_zero p)
      let t : { t : Finset I // t.card = 1 } := ⟨{j}, Finset.card_singleton j⟩
      let m' : I →₀ ℕ := m - Finsupp.single j 1
      have hm'_add : m' + Finsupp.single j 1 = m := by
        ext i
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hij : i = j
        · subst hij; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hij]; simp
      have h0 : (deRhamDiff p 0 ω' t).coeff m' = 0 := by
        rw [hclosed', Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero]
      rw [deRhamDiff_coeff] at h0
      have hsingle : (∑ k ∈ t.1.attach,
          wedgeSign p k.1 (t.1.erase k.1) * ((m' k.1 + 1 : ℕ) : ZMod p) *
            (ω' ⟨t.1.erase k.1, by rw [Finset.card_erase_of_mem k.2, t.2]⟩).coeff
              (m' + Finsupp.single k.1 1)) =
          ((m j : ℕ) : ZMod p) * (ω' s).coeff m := by
        rw [Finset.sum_eq_single ⟨j, Finset.mem_singleton_self j⟩]
        · have herase : t.1.erase j = ∅ := by simp [t]
          have hsub : (⟨t.1.erase j, by
              rw [Finset.card_erase_of_mem (Finset.mem_singleton_self j), t.2]⟩ :
              { u : Finset I // u.card = 0 }) = s := Subtype.ext (herase.trans hs0.symm)
          have hsign : wedgeSign p j (t.1.erase j) = 1 := by simp [wedgeSign, herase]
          have hm'j : m' j + 1 = m j := by
            simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          rw [hsign, one_mul, hm'j, hsub, hm'_add]
        · intro k _ hkne
          exfalso
          exact hkne (Subtype.ext (Finset.mem_singleton.mp k.2))
        · intro hnot; exact absurd (Finset.mem_attach t.1 ⟨j, Finset.mem_singleton_self j⟩) hnot
      rw [hsingle] at h0
      have hmul := congrArg (fun x => ((m j : ℕ) : ZMod p)⁻¹ * x) h0
      rw [← mul_assoc, zmod_inv_mul_of_not_dvd p hj, one_mul, mul_zero] at hmul
      exact hmul
  exact (sub_eq_zero.mp hω'_zero).symm

private lemma cartier_surj_succ (p : ℕ) [hp : Fact p.Prime] {I : Type u} [LinearOrder I]
    (q : ℕ) (ω : DeRhamForm p I (q + 1)) (hclosed : deRhamDiff p (q + 1) ω = 0) :
    ∃ (τ : DeRhamForm p I (q + 1)) (η : DeRhamForm p I q),
      ω = invCartier p (q + 1) τ + deRhamDiff p q η := by
  classical
  let τ := extractCartierPreimage p (q + 1) ω
  let ω' := ω - invCartier p (q + 1) τ
  have hclosed' : deRhamDiff p (q + 1) ω' = 0 := by
    rw [deRhamDiff_sub, hclosed, deRhamDiff_invCartier, sub_self]
  have hndiv : ∀ s m, (∀ i, p ∣ totDeg m s.1 i) → (ω' s).coeff m = 0 := by
    intro s m hdiv
    change (ω s - invCartier p (q + 1) τ s).coeff m = 0
    rw [coeff_sub', invCartier_extract_coeff, if_pos hdiv, sub_self]
  refine ⟨τ, homotopy p q ω', ?_⟩
  rw [deRhamDiff_homotopy_of_closed p q ω' hclosed' hndiv]
  simp [ω']

/-! ### Section 4: Filtered-colimit bootstrap for cohomology isomorphisms -/

private theorem colim_cohomology_iso {J : Type u} [Preorder J] [IsDirected J (· ≤ ·)]
    (A : DirectedGroup J) (C : DirectedComplex J) (q : ℕ)
    (Φ : DirectedCocycleMap A C q)
    (hiso : ∀ j : J, StageCohomologyIso Φ j) :
    ColimCohomologyIso Φ := by
  cases q with
  | zero =>
    constructor
    · intro j x ⟨m, hjm, _, hEq⟩
      rw [map_zero, Φ.comm hjm x] at hEq
      have hx0 : A.map hjm x = 0 := (hiso m).1 (A.map hjm x) hEq
      exact ⟨m, hjm, hjm, by rw [hx0, map_zero]⟩
    · intro j z ⟨k, hjk, _, hEq⟩
      rw [map_zero, C.map_d hjk 0 z] at hEq
      obtain ⟨x, hx⟩ := (hiso k).2 ((C.term 0).map hjk z) hEq
      exact ⟨k, x, ⟨k, hjk, le_rfl, by rw [(C.term 0).map_id, hx]⟩⟩
  | succ q' =>
    constructor
    · intro j k x y ⟨m, hjm, hkm, hEq⟩
      rw [Φ.comm hjm x, C.map_d hkm q' y] at hEq
      have hx0 : A.map hjm x = 0 := (hiso m).1 (A.map hjm x) ((C.term q').map hkm y) hEq
      exact ⟨m, hjm, hjm, by rw [hx0, map_zero]⟩
    · intro j z ⟨k, hjk, _, hEq⟩
      rw [map_zero, C.map_d hjk (q' + 1) z] at hEq
      obtain ⟨x, y, hxy⟩ := (hiso k).2 ((C.term (q' + 1)).map hjk z) hEq
      exact ⟨k, x, y, ⟨k, hjk, le_rfl, by rw [(C.term (q' + 1)).map_id, hxy]⟩⟩

end OMA.P_mo_421941

/-! ### Main solution -/

theorem OMA.solution : type_of% @OMA.S_mo_421941.main := by
  constructor
  · intro p hp I hI q
    refine ⟨OMA.P_mo_421941.deRhamDiff_comp_deRhamDiff p q,
      OMA.P_mo_421941.invCartier_add p q,
      OMA.P_mo_421941.invCartier_smul p q,
      OMA.P_mo_421941.deRhamDiff_invCartier p q, ?_, ?_⟩
    · cases q with
      | zero =>
        intro ω h0
        exact OMA.P_mo_421941.invCartier_eq_zero_of_coeff p 0 ω fun s m _ => by
          rw [h0, Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero]
      | succ q' =>
        intro ω η hEq
        exact OMA.P_mo_421941.invCartier_eq_zero_of_coeff p (q' + 1) ω fun s m hdiv => by
          rw [hEq]
          exact OMA.P_mo_421941.deRhamDiff_coeff_eq_zero_of_p_dvd p q' η s m hdiv
    · cases q with
      | zero => exact OMA.P_mo_421941.cartier_surj_zero p
      | succ q' => exact OMA.P_mo_421941.cartier_surj_succ p q'
  · intro J _ _ A C q Φ hiso
    exact OMA.P_mo_421941.colim_cohomology_iso A C q Φ hiso
