import OMAStatements.S_mo_441340

open OMA.S_mo_441340 Polynomial

private theorem q_classify {K : Type*} [Field K] (a b : K)
    (hz : a ^ 2 - 4 * b = 0 → ∃ x : K, x ^ 2 - a * x + b = 0) :
    (¬ IsReduced (AdjoinRoot (quadratic a b)) ↔ a ^ 2 - 4 * b = 0) ∧
    (IsDomain (AdjoinRoot (quadratic a b)) ↔ ¬ ∃ x : K, x ^ 2 - a * x + b = 0) ∧
    (Nonempty (AdjoinRoot (quadratic a b) ≃+* (K × K)) ↔
      ∃ x y : K, x ≠ y ∧ x ^ 2 - a * x + b = 0 ∧ y ^ 2 - a * y + b = 0) := by
  classical
  let q := quadratic a b
  have hq : q = C 1 * X ^ 2 + C (-a) * X + C b := by
    simp [q, quadratic, sub_eq_add_neg]
  have hd : q.natDegree = 2 := by
    rw [hq]
    exact natDegree_quadratic one_ne_zero
  have hm : q.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one 2 (by omega)
    rw [hq]
    simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  have hn (x : K) : AdjoinRoot.mk q (X - C x) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt hm (X_sub_C_ne_zero x) (by simp [hd])
  have hp : ¬ IsDomain (K × K) := by
    intro h
    letI := h
    have hh : ((1,0) : K × K) * (0,1) = 0 := by ext <;> simp
    rcases mul_eq_zero.mp hh with h | h <;> simp_all
  have he (x : K) : IsRoot q x ↔ x ^ 2 - a * x + b = 0 := by
    simp [q, quadratic, IsRoot]
  change (¬ IsReduced (AdjoinRoot q) ↔ _) ∧ (IsDomain (AdjoinRoot q) ↔ _) ∧ (_ ↔ _)
  by_cases h : ∃ x : K, x ^ 2 - a * x + b = 0
  · obtain ⟨x,hx⟩ := h
    let y := a - x
    have hy : y ^ 2 - a * y + b = 0 := by dsimp [y]; linear_combination hx
    have hf : q = (X - C x) * (X - C y) := by
      have hb : b = x * y := by dsimp [y]; linear_combination hx
      have ha : a = x + y := by dsimp [y]; ring
      simp only [q, quadratic, hb, ha, map_add, map_mul]
      ring
    have hmul : AdjoinRoot.mk q (X - C x) * AdjoinRoot.mk q (X - C y) = 0 := by
      rw [← map_mul, ← hf, AdjoinRoot.mk_self]
    have hnd : ¬ IsDomain (AdjoinRoot q) := by
      intro H
      letI := H
      exact (mul_eq_zero.mp hmul).elim (hn x) (hn y)
    have hdisc : a ^ 2 - 4 * b = (x-y)^2 := by dsimp [y]; linear_combination -4 * hx
    have hycases (z : K) (hroot : z ^ 2 - a * z + b = 0) : z = x ∨ z = y := by
      have hh : (z-x)*(z-y)=0 := by dsimp [y]; linear_combination hroot - hx
      simpa [sub_eq_zero] using mul_eq_zero.mp hh
    refine ⟨?_, ⟨fun H => False.elim (hnd H), fun H => False.elim (H ⟨x,hx⟩)⟩, ?_⟩
    by_cases hxy : x = y
    · have hnr : ¬ IsReduced (AdjoinRoot q) := by
        intro H
        letI := H
        rw [← hxy, ← pow_two] at hmul
        exact hn x (eq_zero_of_pow_eq_zero hmul)
      simp [hnr, hdisc, hxy]
    · have hc : IsCoprime (Ideal.span {X - C x}) (Ideal.span {X - C y}) :=
        (Ideal.isCoprime_span_singleton_iff _ _).2
          (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit)
      have E : AdjoinRoot q ≃+* (K × K) :=
        (Ideal.quotEquivOfEq (show Ideal.span {q} = Ideal.span {X - C x} * Ideal.span {X - C y} by
          rw [Ideal.span_singleton_mul_span_singleton, hf])).trans
          ((Ideal.quotientMulEquivQuotientProd _ _ hc).trans
            (RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv x).toRingEquiv
              (quotientSpanXSubCAlgEquiv y).toRingEquiv))
      have hr := isReduced_of_injective E E.injective
      simp [hr, hdisc, hxy, sub_ne_zero.mpr hxy]
    constructor
    · rintro ⟨E⟩
      by_cases hxy : x = y
      · have hr := isReduced_of_injective E E.injective
        letI := hr
        rw [← hxy, ← pow_two] at hmul
        exact False.elim (hn x (eq_zero_of_pow_eq_zero hmul))
      · exact ⟨x,y,hxy,hx,hy⟩
    · rintro ⟨v,w,hvw,hv,hw⟩
      have hxy : x ≠ y := by
        intro hh
        rcases hycases v hv with h | h <;> rcases hycases w hw with h' | h' <;> exact hvw (by grind)
      have hc : IsCoprime (Ideal.span {X - C x}) (Ideal.span {X - C y}) :=
        (Ideal.isCoprime_span_singleton_iff _ _).2
          (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit)
      exact ⟨(Ideal.quotEquivOfEq (show Ideal.span {q} = Ideal.span {X - C x} * Ideal.span {X - C y} by
        rw [Ideal.span_singleton_mul_span_singleton, hf])).trans
        ((Ideal.quotientMulEquivQuotientProd _ _ hc).trans
        (RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv x).toRingEquiv
          (quotientSpanXSubCAlgEquiv y).toRingEquiv))⟩
  · have hi : Irreducible q := (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 (by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      exact h ⟨x, (he x).mp ((mem_roots hm.ne_zero).mp hx)⟩)
    letI := AdjoinRoot.isDomain_of_prime hi.prime
    have hr : IsReduced (AdjoinRoot q) := inferInstance
    exact ⟨by simp [hr, show a ^ 2 - 4 * b ≠ 0 from fun H => h (hz H)],
      ⟨fun _ => h, fun _ => inferInstance⟩,
      ⟨fun ⟨E⟩ => False.elim (hp (E.symm.toMulEquiv.isDomain)), fun ⟨x,y,_,hx,_⟩ => False.elim (h ⟨x,hx⟩)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_441340.main := by
  intro p inst t u htu
  classical
  dsimp
  let a := (t : ZMod p)
  let b := (u : ZMod p)
  have castD : ((t ^ 2 - 4 * u : ℤ) : ZMod p) = a ^ 2 - 4 * b := by push_cast; rfl
  have htwo : p ≠ 2 → (2 : ZMod p) ≠ 0 := by
    intro hp h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left inst.out.ne_one)
  have hs (hp : p ≠ 2) : (∃ x : ZMod p, x ^ 2 - a * x + b = 0) ↔ IsSquare (a ^ 2 - 4 * b) := by
    letI : NeZero (2 : ZMod p) := ⟨htwo hp⟩
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨2*x-a, by linear_combination -4 * hx⟩
    · rintro ⟨s,hs⟩
      have hh : discrim (1 : ZMod p) (-a) b = s * s := by simpa [discrim] using hs
      simpa [pow_two, sub_eq_add_neg] using exists_quadratic_eq_zero one_ne_zero ⟨s,hh⟩
  have hz : a ^ 2 - 4 * b = 0 → ∃ x : ZMod p, x ^ 2 - a * x + b = 0 := by
    intro hd
    by_cases hp : p = 2
    · have hh : ∀ a b : ZMod 2, a ^ 2 - 4 * b = 0 → ∃ x : ZMod 2, x ^ 2 - a * x + b = 0 := by decide
      subst p
      exact hh a b hd
    · exact (hs hp).2 (by rw [hd]; exact ⟨0, by simp⟩)
  obtain ⟨hr,hd,hsp⟩ := q_classify a b hz
  have hq : Nonempty ((AdjoinRoot (quadratic t u) ⧸ Ideal.span {(p : AdjoinRoot (quadratic t u))}) ≃+*
    AdjoinRoot (quadratic a b)) := by
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    have H : I.map (AdjoinRoot.of (quadratic t u)) = Ideal.span {(p : AdjoinRoot (quadratic t u))} := by
      simp [I, Ideal.map_span]
    refine ⟨(Ideal.quotEquivOfEq H.symm).trans ((AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I (quadratic t u)).trans ?_)⟩
    apply AdjoinRoot.mapRingEquiv (Int.quotientSpanNatEquivZMod p)
    apply Associated.of_eq
    simp [quadratic, Polynomial.map_map, a, b]
  refine ⟨hq, hr.trans ?_, hd, hsp, ?_⟩
  · rw [← castD, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hp
  refine ⟨hd.trans ((not_congr (hs hp)).trans ?_), ?_, ?_⟩
  · rw [← castD, legendreSym.eq_neg_one_iff]
  · rw [hsp]
    constructor
    · rintro ⟨x,y,hxy,hx,hy⟩
      have hrel : (x-y)*(x+y-a)=0 := by linear_combination hx - hy
      have H := (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hxy)
      have hD : a ^ 2 - 4 * b = (x-y)^2 := by
        have ha : a = x+y := by linear_combination -H
        rw [ha] at hx ⊢
        linear_combination -4 * hx
      have hne : ((t^2-4*u : ℤ) : ZMod p) ≠ 0 := by rw [castD,hD]; exact pow_ne_zero _ (sub_ne_zero.mpr hxy)
      exact (legendreSym.eq_one_iff p hne).2 (by rw [castD,hD]; exact ⟨x-y, pow_two _⟩)
    · intro hl
      have hne : ((t^2-4*u : ℤ) : ZMod p) ≠ 0 := by
        intro H
        simp [legendreSym, H] at hl
      obtain ⟨x,hx⟩ := (hs hp).2 (by rw [← castD]; exact (legendreSym.eq_one_iff p hne).1 hl)
      refine ⟨x,a-x,?_,hx,by linear_combination hx⟩
      intro H
      apply hne
      rw [castD]
      have hh : a = 2*x := by linear_combination -H
      rw [hh] at hx ⊢
      linear_combination -4 * hx
  · intro f d H hf
    rw [H, legendreSym.mul, legendreSym.sq_one' p (fun h => hf ((ZMod.intCast_zmod_eq_zero_iff_dvd f p).mp h)), one_mul]
