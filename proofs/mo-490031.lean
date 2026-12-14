import OMAStatements.S_mo_490031

-- The three binomials cut out the rational quartic away from the closed point.
-- The fourth binomial gives a nonzero class annihilated by all four variables.

namespace OMA.Mo490031

open MvPowerSeries

abbrev R := MvPowerSeries (Fin 4) ℂ
abbrev E := Fin 4 →₀ ℕ
abbrev D := Fin 2 →₀ ℕ
abbrev S := MvPowerSeries (Fin 2) ℂ

noncomputable abbrev Xv (i : Fin 4) : R := X i
noncomputable abbrev x : R := Xv 0
noncomputable abbrev y : R := Xv 1
noncomputable abbrev z : R := Xv 2
noncomputable abbrev w : R := Xv 3

noncomputable def f : R := x*w - y*z
noncomputable def p : R := x^3 - y^2*w
noncomputable def q : R := w^3 - x*z^2
noncomputable def g : R := x^2*z - y*w^2

noncomputable def I : Ideal R := Ideal.span {f, p, q}
noncomputable def P : Ideal R := Ideal.span (insert g {f, p, q})

lemma fI : f ∈ I := Ideal.subset_span (by simp)
lemma pI : p ∈ I := Ideal.subset_span (by simp)
lemma qI : q ∈ I := Ideal.subset_span (by simp)
lemma IP : I ≤ P := Ideal.span_mono (Set.subset_insert _ _)
lemma gP : g ∈ P := Ideal.subset_span (by simp)

noncomputable abbrev mkP := Ideal.Quotient.mk P
noncomputable def qm (a b c d : ℕ) : R ⧸ P :=
  mkP x ^ a * mkP y ^ b * mkP z ^ c * mkP w ^ d

lemma qm_move₁ (a b c d : ℕ) : qm (a+1) b c (d+1) = qm a (b+1) (c+1) d := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (IP fI)
  simp only [f, map_sub, map_mul, sub_eq_zero] at h
  simp only [qm, pow_add, pow_one]
  linear_combination (mkP x ^ a * mkP y ^ b * mkP z ^ c * mkP w ^ d) * h

lemma qm_move₂ (a b c d : ℕ) : qm (a+3) b c d = qm a (b+2) c (d+1) := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (IP pI)
  simp only [p, map_sub, map_mul, map_pow, sub_eq_zero] at h
  simp only [qm, pow_add, pow_one]
  linear_combination (mkP x ^ a * mkP y ^ b * mkP z ^ c * mkP w ^ d) * h

lemma qm_move₃ (a b c d : ℕ) : qm a b c (d+3) = qm (a+1) b (c+2) d := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (IP qI)
  simp only [q, map_sub, map_mul, map_pow, sub_eq_zero] at h
  simp only [qm, pow_add, pow_one]
  linear_combination (mkP x ^ a * mkP y ^ b * mkP z ^ c * mkP w ^ d) * h

lemma qm_move₄ (a b c d : ℕ) : qm (a+2) b (c+1) d = qm a (b+1) c (d+2) := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr gP
  simp only [g, map_sub, map_mul, map_pow, sub_eq_zero] at h
  simp only [qm, pow_add, pow_one]
  linear_combination (mkP x ^ a * mkP y ^ b * mkP z ^ c * mkP w ^ d) * h

def deg (a b c d : ℕ) := a + b + c + d
def wt (a c d : ℕ) := a + 4*c + 3*d

-- The monomial moves decrease the measure 4*a + 3*d. The resulting
-- normal monomials are determined by their degree and parameter weight.
def Normal (a c d : ℕ) : Prop :=
  a ≤ 2 ∧ d ≤ 2 ∧ (a = 0 ∨ d = 0) ∧ (a = 2 → c = 0)

lemma normal_exists (a b c d : ℕ) : ∃ A B C D : ℕ,
    Normal A C D ∧ deg A B C D = deg a b c d ∧ wt A C D = wt a c d ∧
      qm a b c d = qm A B C D := by
  induction hn : (4*a + 3*d) using Nat.strong_induction_on generalizing a b c d with
  | h n ih =>
    have step {a' b' c' d' : ℕ} (hm : 4*a'+3*d' < n)
        (hd : deg a' b' c' d' = deg a b c d) (hw : wt a' c' d' = wt a c d)
        (hq : qm a b c d = qm a' b' c' d') : ∃ A B C D : ℕ,
        Normal A C D ∧ deg A B C D = deg a b c d ∧ wt A C D = wt a c d ∧
          qm a b c d = qm A B C D := by
      obtain ⟨A,B,C,D,hN,hD,hW,hQ⟩ := ih _ hm a' b' c' d' rfl
      exact ⟨A,B,C,D,hN,hD.trans hd,hW.trans hw,hq.trans hQ⟩
    by_cases h₁ : 0 < a ∧ 0 < d
    · refine step (a' := a-1) (b' := b+1) (c' := c+1) (d' := d-1) (by omega)
        (by unfold deg; omega) (by unfold wt; omega) ?_
      convert qm_move₁ (a-1) b c (d-1) using 2 <;> omega
    by_cases h₂ : 3 ≤ a
    · refine step (a' := a-3) (b' := b+2) (c' := c) (d' := d+1) (by omega)
        (by unfold deg; omega) (by unfold wt; omega) ?_
      convert qm_move₂ (a-3) b c d using 2
      omega
    by_cases h₃ : 3 ≤ d
    · refine step (a' := a+1) (b' := b) (c' := c+2) (d' := d-3) (by omega)
        (by unfold deg; omega) (by unfold wt; omega) ?_
      convert qm_move₃ a b c (d-3) using 2
      omega
    by_cases h₄ : a = 2 ∧ 0 < c
    · refine step (a' := a-2) (b' := b+1) (c' := c-1) (d' := d+2) (by omega)
        (by unfold deg; omega) (by unfold wt; omega) ?_
      convert qm_move₄ (a-2) b (c-1) d using 2 <;> omega
    exact ⟨a,b,c,d,⟨by omega,by omega,by omega,by omega⟩,rfl,rfl,rfl⟩

lemma normal_unique {a b c d A B C D : ℕ}
    (h : Normal a c d) (h' : Normal A C D)
    (hd : deg a b c d = deg A B C D) (hw : wt a c d = wt A C D) :
    qm a b c d = qm A B C D := by
  obtain ⟨ha,hd₁,ha' | hd',hc⟩ := h <;>
    obtain ⟨hA,hD₁,hA' | hD',hC⟩ := h' <;>
    unfold deg at hd <;> unfold wt at hw
  all_goals
    interval_cases a <;> interval_cases d <;>
      interval_cases A <;> interval_cases D <;>
      congr 1 <;> omega

lemma qm_eq_of_deg_wt {a b c d A B C D : ℕ}
    (hd : deg a b c d = deg A B C D) (hw : wt a c d = wt A C D) :
    qm a b c d = qm A B C D := by
  obtain ⟨a',b',c',d',h₁,h₂,h₃,h₄⟩ := normal_exists a b c d
  obtain ⟨A',B',C',D',H₁,H₂,H₃,H₄⟩ := normal_exists A B C D
  rw [h₄, H₄]
  exact normal_unique h₁ H₁ (h₂.trans (hd.trans H₂.symm)) (h₃.trans (hw.trans H₃.symm))


noncomputable def e4 (a b c d : ℕ) : E := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
noncomputable def e2 (a b : ℕ) : D := Finsupp.equivFunOnFinite.symm ![a,b]

@[simp] lemma e4_0 (a b c d : ℕ) : e4 a b c d 0 = a := rfl
@[simp] lemma e4_1 (a b c d : ℕ) : e4 a b c d 1 = b := rfl
@[simp] lemma e4_2 (a b c d : ℕ) : e4 a b c d 2 = c := rfl
@[simp] lemma e4_3 (a b c d : ℕ) : e4 a b c d 3 = d := rfl

@[simp] lemma e2_0 (a b : ℕ) : e2 a b 0 = a := rfl
@[simp] lemma e2_1 (a b : ℕ) : e2 a b 1 = b := rfl

def deg4 (e : E) := deg (e 0) (e 1) (e 2) (e 3)

noncomputable def imageExp (e : E) : D := e2 (wt (e 0) (e 2) (e 3)) (3*e 0 + 4*e 1 + e 3)

lemma imageExp_eq {a b : E} (h : imageExp a = imageExp b) :
    deg4 a = deg4 b ∧ wt (a 0) (a 2) (a 3) = wt (b 0) (b 2) (b 3) := by
  have h₀ := DFunLike.congr_fun h (0 : Fin 2)
  have h₁ := DFunLike.congr_fun h (1 : Fin 2)
  simp only [imageExp, e2_0, e2_1] at h₀ h₁
  refine ⟨?_, h₀⟩
  unfold deg4 deg wt at *
  omega

noncomputable def smon (i : Fin 4) : S :=
  monomial (![e2 1 3, e2 0 4, e2 4 0, e2 3 1] i) 1

lemma smon_hasSubst : HasSubst smon := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;>
    rw [← coeff_zero_eq_constantCoeff] <;> simp only [smon, coeff_monomial]
  all_goals
    apply if_neg
    intro h
    first
    | have h₀ := DFunLike.congr_fun h (0 : Fin 2)
      change 0 = 1 at h₀
      omega
    | have h₀ := DFunLike.congr_fun h (0 : Fin 2)
      change 0 = 4 at h₀
      omega
    | have h₀ := DFunLike.congr_fun h (0 : Fin 2)
      change 0 = 3 at h₀
      omega
    | have h₁ := DFunLike.congr_fun h (1 : Fin 2)
      change 0 = 4 at h₁
      omega

noncomputable def param : R →ₐ[ℂ] S := substAlgHom smon_hasSubst

lemma param_X (i : Fin 4) : param (Xv i) = smon i := by
  rw [param, substAlgHom_apply, subst_X smon_hasSubst]

lemma smon_prod (e : E) : (e.prod fun i n => smon i ^ n) = (monomial (imageExp e)) 1 := by
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  change ((monomial (e2 1 3)) (1 : ℂ)) ^ e 0 * ((monomial (e2 0 4)) 1) ^ e 1 *
    ((monomial (e2 4 0)) 1) ^ e 2 * ((monomial (e2 3 1)) 1) ^ e 3 = _
  simp only [monomial_pow, one_pow, monomial_mul_monomial, one_mul]
  apply congrArg (fun d => monomial d (1 : ℂ))
  apply Finsupp.ext
  intro i
  fin_cases i
  · change e 0 * 1 + e 1 * 0 + e 2 * 4 + e 3 * 3 = wt (e 0) (e 2) (e 3)
    unfold wt
    omega
  · change e 0 * 3 + e 1 * 4 + e 2 * 0 + e 3 * 1 = 3*e 0 + 4*e 1 + e 3
    omega

lemma coeff_param (a : R) (d : D) : coeff d (param a) =
    ∑ᶠ (e : E), if imageExp e = d then coeff e a else 0 := by
  rw [param, substAlgHom_apply, coeff_subst smon_hasSubst]
  congr 1
  funext e
  rw [smon_prod, coeff_monomial]
  by_cases he : imageExp e = d
  · simp [he]
  · simp [he, Ne.symm he]

lemma param_ker_sup : P ≤ RingHom.ker param := by
  apply Ideal.span_le.mpr
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl
  all_goals
    change param _ = 0
    simp only [f,p,q,g,map_sub,map_mul,map_pow,param_X,sub_eq_zero]
    simp only [smon, monomial_pow, monomial_mul_monomial, one_pow, one_mul]
    apply congrArg (fun d => monomial d (1 : ℂ))
    apply Finsupp.ext
    intro i
    fin_cases i <;> rfl

lemma mon4 (a b c d : ℕ) :
    monomial (e4 a b c d) (1 : ℂ) = x^a * y^b * z^c * w^d := by
  simp only [x,y,z,w,Xv,X_pow_eq,monomial_mul_monomial,one_mul]
  apply congrArg (fun e => monomial e (1 : ℂ))
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [Fin.reduceFinMk]

lemma mkP_monomial (e : E) (r : ℂ) :
    mkP (monomial e r) = r • qm (e 0) (e 1) (e 2) (e 3) := by
  have he : monomial e r = r • monomial e (1 : ℂ) := by
    rw [← map_smul]
    simp
  have hf : e = e4 (e 0) (e 1) (e 2) (e 3) := by
    apply Finsupp.ext
    intro i
    fin_cases i <;> rfl
  rw [he]
  conv_lhs => rw [hf, mon4]
  change (Ideal.Quotient.mkₐ ℂ P) _ = _
  simp only [map_smul, map_mul, map_pow, qm]
  rfl

noncomputable def small (n : ℕ) : Finset E :=
  (Finset.Iic (e4 n n n n)).filter (fun a => deg4 a < n)

lemma mem_small (n : ℕ) (e : E) : e ∈ small n ↔ deg4 e < n := by
  rw [small, Finset.mem_filter, Finset.mem_Iic]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [Finsupp.le_def]
  intro i
  unfold deg4 deg at h
  fin_cases i <;> simp only [Fin.reduceFinMk, e4_0, e4_1, e4_2, e4_3] <;> omega

noncomputable def clip (n : ℕ) (a : R) : R :=
  ∑ e ∈ small n, monomial e (coeff e a)

lemma coeff_clip (n : ℕ) (a : R) (e : E) (he : deg4 e < n) :
    coeff e (clip n a) = coeff e a := by
  simp only [clip, map_sum, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    exact if_neg hj.symm
  · exact fun h => (h ((mem_small n e).mpr he)).elim

lemma clip_mem_P (n : ℕ) (a : R) (ha : param a = 0) : clip n a ∈ P := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [clip, map_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := imageExp) (t := (small n).image imageExp)
    (fun i hi => Finset.mem_image_of_mem imageExp hi)]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  have hcoeff : (∑ i ∈ (small n).filter (fun i => imageExp i = imageExp e), coeff i a) = 0 := by
    have H := coeff_param a (imageExp e)
    rw [ha, map_zero] at H
    rw [finsum_eq_sum_of_support_subset _ (s := (small n).filter
      (fun i => imageExp i = imageExp e))] at H
    · convert H.symm using 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp [hi.2]
    · intro i hi
      change (if imageExp i = imageExp e then coeff i a else 0) ≠ 0 at hi
      split_ifs at hi with hi'
      · refine Finset.mem_filter.mpr ⟨(mem_small n i).mpr ?_, hi'⟩
        rw [(imageExp_eq hi').1]
        exact (mem_small n e).mp he
      · exact (hi rfl).elim
  rw [← zero_smul (ℂ) (qm (e 0) (e 1) (e 2) (e 3)), ← hcoeff, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hdeg,hwt⟩ := imageExp_eq (Finset.mem_filter.mp hi).2
  rw [mkP_monomial, qm_eq_of_deg_wt hdeg hwt]

noncomputable abbrev mmax := IsLocalRing.maximalIdeal R

lemma Xv_mem_mmax (i : Fin 4) : Xv i ∈ mmax := by
  change ¬ IsUnit (Xv i)
  simp [isUnit_iff_constantCoeff]

noncomputable def pick (n : ℕ) (e : E) : Fin 4 := by
  classical
  exact if h : ∃ i, n ≤ e i then h.choose else 0

lemma pick_spec (n : ℕ) (e : E) (h : ∃ i, n ≤ e i) : n ≤ e (pick n e) := by
  classical
  simpa only [pick, dif_pos h] using h.choose_spec

lemma tail_mem (J : Ideal R) (n : ℕ) (hn : ∀ i, Xv i ^ n ∈ J) (a : R)
    (ha : ∀ e : E, (∀ i, e i < n) → coeff e a = 0) : a ∈ J := by
  classical
  let t (i : Fin 4) : R := fun e => if pick n (e + Finsupp.single i n) = i then
    coeff (e + Finsupp.single i n) a else 0
  have ht : a = ∑ i : Fin 4, Xv i ^ n * t i := by
    apply MvPowerSeries.ext
    intro e
    simp only [map_sum, X_pow_eq, coeff_monomial_mul, one_mul]
    have hterm (i : Fin 4) :
        (if Finsupp.single i n ≤ e then coeff (e - Finsupp.single i n) (t i) else 0) =
          if pick n e = i then coeff e a else 0 := by
      by_cases hi : Finsupp.single i n ≤ e
      · rw [if_pos hi]
        change (if pick n (e - Finsupp.single i n + Finsupp.single i n) = i then
          coeff (e - Finsupp.single i n + Finsupp.single i n) a else 0) = _
        rw [tsub_add_cancel_of_le hi]
      · rw [if_neg hi]
        split_ifs with hp
        · apply (ha e ?_).symm
          intro j
          by_contra! hj
          exact hi (Finsupp.single_le_iff.mpr (hp ▸ pick_spec n e ⟨j,hj⟩))
        · rfl
    simp only [hterm]
    rw [Finset.sum_eq_single (pick n e)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [ht]
  exact J.sum_mem fun i _ => J.mul_mem_right (t i) (hn i)

lemma mmax_eq_span : mmax = Ideal.span (Set.range Xv) := by
  apply le_antisymm
  · intro a ha
    apply tail_mem _ 1 (fun i => by simpa using Ideal.subset_span (Set.mem_range_self i))
    intro e he
    have hz : e = 0 := by
      ext i
      simpa using he i
    rw [hz, coeff_zero_eq_constantCoeff]
    have h' : ¬ IsUnit a := ha
    simpa [isUnit_iff_constantCoeff] using h'
  · exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Xv_mem_mmax i)

lemma mkP_eq_zero_of_tails (a : R)
    (ht : ∀ n : ℕ, ∃ b ∈ P, a - b ∈ mmax ^ n) : mkP a = 0 := by
  have hsep := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ P) mmax
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  suffices hh : mkP a ∈ (⊥ : Submodule R (R ⧸ P)) by simpa only [Submodule.mem_bot] using hh
  rw [← hsep, Submodule.mem_iInf]
  intro n
  obtain ⟨b,hb,hab⟩ := ht n
  have he : mkP (a - b) = mkP a := by
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hb, sub_zero]
  rw [← he]
  have hs := Submodule.smul_mem_smul (N := (⊤ : Submodule R (R ⧸ P))) hab
    (show (1 : R ⧸ P) ∈ (⊤ : Submodule R (R ⧸ P)) from Submodule.mem_top)
  change mkP (a - b) * 1 ∈ (mmax ^ n : Ideal R) • (⊤ : Submodule R (R ⧸ P)) at hs
  rwa [mul_one] at hs


-- Each total-degree truncation of a kernel element lies in P by grouping
-- monomials with the same image. Krull intersection passes to the series.
lemma P_eq_ker : P = RingHom.ker param := by
  refine le_antisymm param_ker_sup ?_
  intro a ha
  change param a = 0 at ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply mkP_eq_zero_of_tails
  intro n
  refine ⟨clip (4*n) a, clip_mem_P _ _ ha, ?_⟩
  apply tail_mem (mmax ^ n) n (fun i => Ideal.pow_mem_pow (Xv_mem_mmax i) n)
  intro e he
  rw [map_sub, coeff_clip]
  · exact sub_self _
  · have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    have h₃ := he 3
    unfold deg4 deg
    omega

lemma P_prime : P.IsPrime := by
  have : IsDomain S := NoZeroDivisors.to_isDomain S
  rw [P_eq_ker]
  exact RingHom.ker_isPrime param

lemma P_ne_mmax : P ≠ mmax := by
  intro he
  have h : x ∈ P := he ▸ Xv_mem_mmax 0
  have hz : param x = 0 := param_ker_sup h
  have hc := congrArg (coeff (e2 1 3)) hz
  rw [param_X] at hc
  change coeff (e2 1 3) (monomial (e2 1 3) 1) = coeff (e2 1 3) 0 at hc
  simp at hc


lemma fmon : f = monomial (e4 1 0 0 1) 1 - monomial (e4 0 1 1 0) 1 := by
  simp [f, mon4]

lemma pmon : p = monomial (e4 3 0 0 0) 1 - monomial (e4 0 2 0 1) 1 := by
  simp [p, mon4]

lemma qmon : q = monomial (e4 0 0 0 3) 1 - monomial (e4 1 0 2 0) 1 := by
  simp [q, mon4]

lemma gmon : g = monomial (e4 2 0 1 0) 1 - monomial (e4 0 1 0 2) 1 := by
  simp [g, mon4]

lemma coeff_test (b : R) (e : E) (i : Fin 4) (hi : e4 2 0 1 0 i < e i) :
    coeff (e4 2 0 1 0) (b * monomial e 1) = 0 := by
  rw [coeff_mul_monomial, if_neg]
  intro h
  exact (not_le_of_gt hi) (Finsupp.le_def.mp h i)

lemma g_not_I : g ∉ I := by
  intro hg
  have H (a : R) (ha : a ∈ I) : ∀ b : R, coeff (e4 2 0 1 0) (b*a) = 0 := by
    refine Submodule.span_induction (p := fun v _ => ∀ b : R, coeff (e4 2 0 1 0) (b*v) = 0)
      ?_ ?_ ?_ ?_ ha
    · intro u hu b
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · rw [fmon, mul_sub, map_sub, coeff_test b _ 3 (by simp), coeff_test b _ 1 (by simp), sub_zero]
      · rw [pmon, mul_sub, map_sub, coeff_test b _ 0 (by simp), coeff_test b _ 1 (by simp), sub_zero]
      · rw [qmon, mul_sub, map_sub, coeff_test b _ 3 (by simp), coeff_test b _ 2 (by simp), sub_zero]
    · simp
    · intro u v _ _ hu hv b
      simp [mul_add, hu b, hv b]
    · intro k v _ hv b
      change coeff (e4 2 0 1 0) (b * (k*v)) = 0
      rw [← mul_assoc, hv]
  have hc := H g hg 1
  rw [one_mul, gmon, map_sub, coeff_monomial, if_pos rfl, coeff_monomial, if_neg] at hc
  · norm_num at hc
  · intro h
    have h₁ := DFunLike.congr_fun h (1 : Fin 4)
    simp at h₁

lemma Xv_mul_g_mem (i : Fin 4) : Xv i * g ∈ I := by
  fin_cases i
  · change x*g ∈ I
    have h : x*g = z*p - y*w*f := by unfold g p f; ring
    rw [h]
    exact I.sub_mem (I.mul_mem_left _ pI) (I.mul_mem_left _ fI)
  · change y*g ∈ I
    have h : y*g = w*p - x^2*f := by unfold g p f; ring
    rw [h]
    exact I.sub_mem (I.mul_mem_left _ pI) (I.mul_mem_left _ fI)
  · change z*g ∈ I
    have h : z*g = w^2*f - x*q := by unfold g q f; ring
    rw [h]
    exact I.sub_mem (I.mul_mem_left _ fI) (I.mul_mem_left _ qI)
  · change w*g ∈ I
    have h : w*g = x*z*f - y*q := by unfold g q f; ring
    rw [h]
    exact I.sub_mem (I.mul_mem_left _ fI) (I.mul_mem_left _ qI)

noncomputable abbrev mkI := Ideal.Quotient.mk I

noncomputable def annG : Ideal R := (⊥ : Submodule R (R ⧸ I)).colon {mkI g}

lemma mem_annG (r : R) : r ∈ annG ↔ r*g ∈ I := by
  rw [annG, Submodule.mem_colon_singleton, Submodule.mem_bot]
  change mkI r * mkI g = 0 ↔ r*g ∈ I
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]

lemma annG_eq_mmax : annG = mmax := by
  symm
  apply (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
  · intro h
    have h₁ : (1 : R) ∈ annG := h.symm ▸ Submodule.mem_top
    apply g_not_I
    simpa using (mem_annG 1).mp h₁
  · change mmax ≤ annG
    rw [mmax_eq_span]
    apply Ideal.span_le.mpr
    rintro u ⟨i,rfl⟩
    exact (mem_annG _).mpr (Xv_mul_g_mem i)

lemma mmax_associated : mmax ∈ associatedPrimes R (R ⧸ I) := by
  let h := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  exact ⟨h, mkI g, by change mmax = annG.radical; rw [annG_eq_mmax, h.radical]⟩

lemma g_mem_mmax : g ∈ mmax := by
  change ¬ IsUnit g
  simp [isUnit_iff_constantCoeff, g]

lemma I_radical : I.radical = P := by
  apply le_antisymm
  · rw [← P_prime.radical]
    exact Ideal.radical_mono IP
  · have hg : g ∈ I.radical := Ideal.mem_radical_iff.mpr ⟨2, by
      rw [pow_two]
      exact (mem_annG g).mp (annG_eq_mmax.symm ▸ g_mem_mmax)⟩
    rw [P, Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hg) Ideal.le_radical

lemma off_mmax (Q : Ideal R) (hQ : Q.IsPrime) (_ : I ≤ Q) (hQm : Q ≠ mmax)
    (a : R) (ha : a ∈ I.radical) : ∃ s ∉ Q, s*a ∈ I := by
  have hnot : ¬ mmax ≤ Q := fun h =>
    hQm ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hQ.ne_top h).symm
  obtain ⟨s,hs,hsQ⟩ : ∃ s ∈ mmax, s ∉ Q := by
    by_contra! h
    exact hnot (fun r hr => h r hr)
  refine ⟨s, hsQ, ?_⟩
  let K : Ideal R := (⊥ : Submodule R (R ⧸ I)).colon {mkI s}
  have hK (r : R) : r ∈ K ↔ s*r ∈ I := by
    change r ∈ (⊥ : Submodule R (R ⧸ I)).colon {mkI s} ↔ s*r ∈ I
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change mkI r * mkI s = 0 ↔ s*r ∈ I
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm r s]
  apply (hK a).mp
  have hPK : P ≤ K := by
    rw [P, Ideal.span_insert]
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ((hK g).mpr ?_)) ?_
    · exact (mem_annG s).mp (annG_eq_mmax.symm ▸ hs)
    · exact fun r hr => (hK r).mpr (I.mul_mem_left _ hr)
  exact hPK (I_radical ▸ ha)

lemma I_spanFinrank : I.spanFinrank ≤ 3 := by
  have h := Submodule.spanFinrank_span_le_encard (R := R) ({f, p, q} : Set R)
  apply ENat.natCast_le_natCast.mp
  change (I.spanFinrank : ℕ∞) ≤ 3
  calc
    (I.spanFinrank : ℕ∞) ≤ ({f, p, q} : Set R).encard := h
    _ ≤ ({p, q} : Set R).encard + 1 := Set.encard_insert_le _ _
    _ ≤ (({q} : Set R).encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
    _ = 3 := by
      rw [Set.encard_singleton]
      change (↑(1 : ℕ) + ↑(1 : ℕ) + ↑(1 : ℕ) : ℕ∞) = ↑(3 : ℕ)
      norm_cast

end OMA.Mo490031

open OMA.Mo490031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490031.main) := by
  intro h
  have hbound := h 4 I (I_radical.symm ▸ P_prime) (I_radical.symm ▸ P_ne_mmax)
    off_mmax mmax_associated
  have hupper := I_spanFinrank
  omega
