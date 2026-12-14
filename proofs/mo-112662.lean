import OMAStatements.S_mo_112662

namespace PlaneABC
open MvPolynomial UniqueFactorizationMonoid
abbrev P := OMA.S_mo_112662.Poly
noncomputable abbrev x : P := X 0
noncomputable abbrev y : P := X 1
noncomputable abbrev conic : P := x^2-y^2-1
noncomputable abbrev quartic (k : ℤ) : P := x^4+C k*y^4
noncomputable def D (u v p : P) := pderiv 1 p * u - pderiv 0 p * v
noncomputable def wr (i : Fin 2) (a b : P) := b * pderiv i a - a * pderiv i b

lemma der_deg (i : Fin 2) (p : P) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup (s := (pderiv i p).support)
    (f := fun s => s.sum fun (_ : Fin 2) e => e) (by simpa using h)
  have hh : d + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hd ⊢
    rw [coeff_pderiv] at hd
    exact left_ne_zero_of_mul hd
  have hl := le_totalDegree hh
  rw [Finsupp.sum_add_index (h := fun (_ : Fin 2) e => e) (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  simpa [totalDegree, he] using hl

lemma wr_deg (i : Fin 2) (a b : P) (h : wr i a b ≠ 0) :
    (wr i a b).totalDegree + 1 ≤ a.totalDegree + b.totalDegree := by
  have hg : 1 ≤ a.totalDegree + b.totalDegree := by
    by_cases ha : pderiv i a = 0
    · have hb : pderiv i b ≠ 0 := by intro hb; simp [wr, ha, hb] at h
      have := der_deg i b hb
      omega
    · have := der_deg i a ha
      omega
  have h₁ : (b * pderiv i a).totalDegree + 1 ≤ a.totalDegree + b.totalDegree := by
    by_cases ha : pderiv i a = 0
    · simpa [ha] using hg
    · have := der_deg i a ha
      have := totalDegree_mul b (pderiv i a)
      omega
  have h₂ : (a * pderiv i b).totalDegree + 1 ≤ a.totalDegree + b.totalDegree := by
    by_cases hb : pderiv i b = 0
    · simpa [hb] using hg
    · have := der_deg i b hb
      have := totalDegree_mul a (pderiv i b)
      omega
  have hh := totalDegree_sub (b * pderiv i a) (a * pderiv i b)
  unfold wr
  omega

lemma constant (p : P) (h : p.totalDegree = 0) : ∃ k : ℤ, p = C k := by
  exact ⟨_, (MonomialOrder.lex (σ := Fin 2)).eq_C_of_degree_eq_zero
    (MonomialOrder.degree_eq_zero_iff_totalDegree_eq_zero.mpr h)⟩

lemma wr_power (i : Fin 2) (f g b : P) (m : ℕ) :
    wr i (f^(m+1) * g) b =
      f^m * (((m : P) + 1) * g * b * pderiv i f + f * wr i g b) := by
  unfold wr
  rw [pderiv_mul, pderiv_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

lemma wr_swap (i : Fin 2) (a b : P) : wr i a b = -wr i b a := by
  unfold wr
  ring

lemma wr_add (i : Fin 2) (a b : P) : wr i (a+b) b = wr i a b := by
  unfold wr
  rw [map_add]
  ring

lemma first_factor {a b c f : P} (ha : a ≠ 0) (hf : Prime f) (hfa : f ∣ a)
    (hfb : ¬ f ∣ b) (hfc : ¬ f ∣ c) :
    ∃ (m : ℕ) (s L : P) (z : Fin 2 → P),
      a*b*c = f^(m+1)*s ∧ (¬f ∣ s) ∧ (0 < f.totalDegree → ¬ f ∣ L) ∧
      ∀ i, wr i a b = f^m*(L*pderiv i f + f*z i) := by
  obtain ⟨n,g,hg,eg⟩ := WfDvdMonoid.max_power_factor ha hf.irreducible
  cases n with
  | zero => exact (hg (by simpa [eg] using hfa)).elim
  | succ m =>
    refine ⟨m, g*b*c, ((m : P)+1)*g*b, fun i => wr i g b, ?_, ?_, ?_, ?_⟩
    · rw [eg]; ring
    · simp [hf.dvd_mul, hg, hfb, hfc]
    · intro hd hL
      have hh := (hf.dvd_mul.mp ((hf.dvd_mul.mp hL).resolve_right hfb)).resolve_right hg
      have he : (m : P) + 1 = C ((m : ℤ) + 1) := by simp
      rw [he] at hh
      have hm : (m : ℤ) + 1 ≠ 0 := by omega
      have hne : (C ((m : ℤ) + 1) : P) ≠ 0 := C_ne_zero.mpr hm
      have hzero : f.totalDegree ≤ 0 := by simpa only [totalDegree_C] using totalDegree_le_of_dvd_of_isDomain hh hne
      omega
    · intro i; rw [eg, wr_power]

lemma local_data {a b c f : P} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsRelPrime a b) (hac : IsRelPrime a c) (hbc : IsRelPrime b c)
    (hs : a+b=c) (hf : Prime f) (hfp : f ∣ a*b*c) :
    ∃ (m : ℕ) (s L : P) (z : Fin 2 → P),
      a*b*c = f^(m+1)*s ∧ (¬f ∣ s) ∧ (0 < f.totalDegree → ¬ f ∣ L) ∧
      ∀ i, wr i a b = f^m*(L*pderiv i f + f*z i) := by
  rcases (hf.dvd_mul.mp hfp).imp_left hf.dvd_mul.mp with (h|h)|h
  · exact first_factor ha hf h (fun hd => hf.not_isUnit (hab h hd))
      (fun hd => hf.not_isUnit (hac h hd))
  · obtain ⟨m,s,L,z,ep,hn,hL,hw⟩ := first_factor hb hf h
      (fun hd => hf.not_isUnit (hab hd h)) (fun hd => hf.not_isUnit (hbc h hd))
    refine ⟨m,s,-L,fun i => -z i, by simpa [mul_comm a b] using ep, hn,
      fun hd => by simpa using hL hd, fun i => ?_⟩
    rw [wr_swap, hw]; ring
  · obtain ⟨m,s,L,z,ep,hn,hL,hw⟩ := first_factor hc hf h
      (fun hd => hf.not_isUnit (hbc hd h)) (fun hd => hf.not_isUnit (hac hd h))
    refine ⟨m,s,L,z, by simpa [mul_comm, mul_left_comm, mul_assoc] using ep, hn, hL, fun i => ?_⟩
    rw [← wr_add i a b, hs, hw]

lemma facts (p : P) (hp : p ≠ 0) : ∃ r T : P,
    r = OMA.S_mo_112662.rad p ∧ Squarefree r ∧ p = r*T ∧
    ∀ f : P, Prime f → f ∣ p → f ∣ r := by
  classical
  let : StrongNormalizationMonoid P := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨T,hT⟩ := radical_dvd_self (a := p)
  exact ⟨radical p, T, rfl, squarefree_radical, hT,
    fun f hf hd => (dvd_radical_iff_of_irreducible hf.irreducible hp).2 hd⟩

lemma residual {p r T f s : P} {m : ℕ} (hp : p = r*T) (hr : Squarefree r)
    (hf : Prime f) (hfr : f ∣ r) (hs : p = f^(m+1)*s) (hns : ¬ f ∣ s) :
    ∃ t : P, ¬ f ∣ t ∧ T = f^m*t := by
  obtain ⟨t, ht⟩ := hr.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_left hf
    (show f^(m+1) ∣ T*r from ⟨s, by rw [mul_comm T r, ← hp, hs]⟩)
  obtain ⟨r', er⟩ := hfr
  have hh : f^(m+1)*s = f^(m+1)*(r'*t) := by
    rw [← hs, hp, er, ht, pow_succ]
    ring
  exact ⟨t, fun h => hns (mul_left_cancel₀ (pow_ne_zero _ hf.ne_zero) hh ▸ dvd_mul_of_dvd_right h _), ht⟩

lemma extend_dvd {p F : P} (E : P → P) (hf : F ∣ p) (hF : F ≠ 0)
    (hm : ∀ a b : P, E (a*b) = E a*b + a*E b)
    (hl : ∀ f : P, Prime f → f ∣ p → f ∣ E f) : F ∣ E F := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ u hu => exact hu.dvd
  | h₃ a b ha hb ih =>
    rw [hm]
    exact dvd_add (mul_dvd_mul (hl b hb ((dvd_mul_right b a).trans hf)) (dvd_refl a))
      (mul_dvd_mul (dvd_refl b) (ih ((dvd_mul_left a b).trans hf) ha))

lemma construct {a b c : P} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsRelPrime a b) (hac : IsRelPrime a c) (hbc : IsRelPrime b c)
    (hs : a+b=c) :
    let p := a*b*c
    let r := OMA.S_mo_112662.rad p
    r ∣ p ∧ ∃ u v : P,
      (∀ d : ℕ, r.totalDegree ≤ c.totalDegree + d + 1 → u.totalDegree ≤ d ∧ v.totalDegree ≤ d) ∧
      (∀ F : P, F ∣ p → F ≠ 0 → F ∣ D u v F) ∧
      (∀ F : P, F ∣ p → pderiv 0 F ≠ 0 → ¬ (u = 0 ∧ v = 0)) := by
  dsimp only
  have hp := mul_ne_zero (mul_ne_zero ha hb) hc
  obtain ⟨r,T,er,hr,ep,hfr⟩ := facts (a*b*c) hp
  rw [← er]
  have hT : T ≠ 0 := by intro h; simp [ep, h] at hp
  have hl := fun f => @local_data a b c f ha hb hc hab hac hbc hs
  have hdiv (i : Fin 2) : T ∣ wr i a b := by
    apply (dvd_iff_emultiplicity_le hT).2
    intro f hf
    apply emultiplicity_le_emultiplicity_iff.2
    intro n hn
    cases n with
    | zero => simp
    | succ n =>
      have hfp : f ∣ a*b*c := ((dvd_pow_self f (Nat.succ_ne_zero n)).trans hn).trans
        ⟨r, by rw [ep, mul_comm]⟩
      obtain ⟨m,s,L,z,es,hn',_,hw⟩ := hl f hf hfp
      obtain ⟨t,ht,et⟩ := residual ep hr hf (hfr f hf hfp) es hn'
      have hm : Nat.succ n ≤ m := by
        by_contra! hh
        have hd := (pow_dvd_pow f hh).trans hn
        rw [et, pow_succ] at hd
        obtain ⟨w,ew⟩ := hd
        apply ht
        exact ⟨w, mul_left_cancel₀ (pow_ne_zero m hf.ne_zero) (by simpa [mul_assoc] using ew)⟩
      exact (pow_dvd_pow f hm).trans ⟨_, hw i⟩
  obtain ⟨u,eu⟩ := hdiv 0
  obtain ⟨v,ev⟩ := hdiv 1
  refine ⟨⟨T,ep⟩,u,v,?_,?_,?_⟩
  · have hdeg := congrArg totalDegree ep
    rw [totalDegree_mul_of_isDomain (mul_ne_zero ha hb) hc, totalDegree_mul_of_isDomain ha hb,
      totalDegree_mul_of_isDomain hr.ne_zero hT] at hdeg
    intro d hd
    have hh (i : Fin 2) (w : P) (ew : wr i a b = T*w) : w.totalDegree ≤ d := by
      by_cases hw : w = 0
      · simp [hw]
      · have h := wr_deg i a b (by rw [ew]; exact mul_ne_zero hT hw)
        rw [ew, totalDegree_mul_of_isDomain hT hw] at h
        omega
    exact ⟨hh 0 u eu, hh 1 v ev⟩
  · intro F hF hFn
    apply extend_dvd (D u v) hF hFn
    · intro A B
      unfold D
      rw [pderiv_mul, pderiv_mul]
      ring
    · intro f hf hfp
      obtain ⟨m,s,L,z,es,hn',_,hw⟩ := hl f hf hfp
      obtain ⟨t,ht,et⟩ := residual ep hr hf (hfr f hf hfp) es hn'
      have e0 : t*u = L*pderiv 0 f + f*z 0 := by
        apply mul_left_cancel₀ (pow_ne_zero m hf.ne_zero)
        simpa only [← mul_assoc, ← et, ← eu] using hw 0
      have e1 : t*v = L*pderiv 1 f + f*z 1 := by
        apply mul_left_cancel₀ (pow_ne_zero m hf.ne_zero)
        simpa only [← mul_assoc, ← et, ← ev] using hw 1
      have hd : f ∣ t * D u v f := by
        refine ⟨pderiv 1 f*z 0 - pderiv 0 f*z 1, ?_⟩
        unfold D
        linear_combination pderiv 1 f*e0-pderiv 0 f*e1
      exact (hf.dvd_mul.mp hd).resolve_left ht
  · intro F hF hd ⟨hu,hv⟩
    have e0 : wr 0 a b = 0 := by simp [eu, hu]
    have hFn : F ≠ 0 := by intro h; simp [h] at hd
    have he : F ∣ pderiv 0 F := by
      apply extend_dvd (fun A => pderiv 0 A) hF hFn (fun _ _ => pderiv_mul)
      intro f hf hfp
      by_cases hn : pderiv 0 f = 0
      · simp [hn]
      · obtain ⟨m,s,L,z,es,hn',hL,hw⟩ := hl f hf hfp
        have hfd : 0 < f.totalDegree := by have := der_deg 0 f hn; omega
        have ee : L*pderiv 0 f + f*z 0 = 0 := by
          apply mul_left_cancel₀ (pow_ne_zero m hf.ne_zero)
          simpa only [e0, mul_zero] using (hw 0).symm
        have hmul : f ∣ L*pderiv 0 f := ⟨-(z 0), by linear_combination ee⟩
        exact (hf.dvd_mul.mp hmul).resolve_left (hL hfd)
    have := totalDegree_le_of_dvd_of_isDomain he hd
    have := der_deg 0 F hd
    omega

lemma dx (u v : P) : D u v x = -v := by
  norm_num [D, x, pderiv_X]
lemma dy (u v : P) : D u v y = u := by
  norm_num [D, y, pderiv_X]
lemma df (u v : P) : D u v conic = -(2*y*u) - 2*x*v := by
  norm_num [D, x, y, pderiv_pow, pderiv_X]
lemma dq (u v : P) (k : ℤ) : D u v (quartic k) = C k*(4*y^3)*u - 4*x^3*v := by
  norm_num [D, x, y, pderiv_pow, pderiv_X, pderiv_C_mul]
lemma dqx (k : ℤ) : pderiv 0 (quartic k) ≠ 0 := by
  intro h
  have hh := congrArg (eval (![1,0] : Fin 2 → ℤ)) h
  norm_num [x, y, pderiv_pow, pderiv_X, pderiv_C_mul] at hh

lemma qdeg (k : ℤ) : 4 ≤ (quartic k).totalDegree := by
  let m := Finsupp.single (0 : Fin 2) 4
  have hne : Finsupp.single (1 : Fin 2) 4 ≠ m := by
    intro he
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 0) he
    norm_num [m, Finsupp.single_apply, show (1 : Fin 2) ≠ 0 by decide] at hh
  have hm : (quartic k).coeff m = 1 := by
    rw [show quartic k = x^4+C k*y^4 from rfl, coeff_add, coeff_C_mul]
    simp only [x, y, X_pow_eq_monomial, coeff_monomial, ← show Finsupp.single (0 : Fin 2) 4 = m from rfl,
      if_neg (show Finsupp.single (1 : Fin 2) 4 ≠ Finsupp.single 0 4 from hne), mul_zero, add_zero]
    rfl
  have h := le_totalDegree (show m ∈ (quartic k).support by simp [mem_support_iff, hm])
  simpa [m, Finsupp.sum_single_index] using h

lemma conic_obstruction (s t : ℤ) (h : conic ∣ D (y*C s) (x*C t) conic) : s = 0 ∧ t = 0 := by
  rw [df] at h
  have he (w : Fin 2 → ℚ) (z : ℤ) : eval₂ (Int.castRingHom ℚ) w (z : P) = (z : ℚ) :=
    map_intCast (eval₂Hom (Int.castRingHom ℚ) w) z
  have h₁ := (eval₂Hom (Int.castRingHom ℚ) (![1,0] : Fin 2 → ℚ)).map_dvd h
  have h₂ := (eval₂Hom (Int.castRingHom ℚ) (![5/4,3/4] : Fin 2 → ℚ)).map_dvd h
  norm_num [conic, x, y, he] at h₁ h₂
  have ht : (t : ℚ) = 0 := by exact_mod_cast h₁
  have hs : (s : ℚ) = 0 := by linarith
  exact ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩

lemma quartic_obstruction (s t k : ℤ) (hk : k ≠ 0)
    (h : quartic k ∣ D (C s) (C t) (quartic k)) : s = 0 ∧ t = 0 := by
  have hdeg : (D (C s) (C t) (quartic k)).totalDegree ≤ 3 := by
    rw [dq]
    have hm (p q : P) (hp : p.totalDegree ≤ 3) (hq : q.totalDegree = 0) :
        (p*q).totalDegree ≤ 3 := by
      have := totalDegree_mul p q
      omega
    have hfour : (4 : P).totalDegree = 0 := by
      rw [show (4 : P) = C (4 : ℤ) by norm_num, totalDegree_C]
    apply (totalDegree_sub _ _).trans (max_le _ _)
    · apply hm _ _ _ (totalDegree_C s)
      have hh := totalDegree_mul (C k : P) (4*y^3)
      rw [totalDegree_C, zero_add] at hh
      apply hh.trans
      have hh' := totalDegree_mul (4 : P) (y^3)
      simpa only [hfour, y, totalDegree_X_pow, zero_add] using hh'
    · apply hm _ _ _ (totalDegree_C t)
      have hh := totalDegree_mul (4 : P) (x^3)
      simpa only [hfour, x, totalDegree_X_pow, zero_add] using hh
  have he : D (C s) (C t) (quartic k) = 0 := by
    by_contra hn
    have := totalDegree_le_of_dvd_of_isDomain h hn
    have := qdeg k
    omega
  rw [dq] at he
  have hs := congrArg (eval (![0,1] : Fin 2 → ℤ)) he
  have ht := congrArg (eval (![1,0] : Fin 2 → ℤ)) he
  norm_num [x,y] at hs ht
  exact ⟨hs.resolve_left hk, ht⟩

lemma x_mul_const {i : Fin 2} {u : P} (hd : u.totalDegree ≤ 1) (h : X i ∣ u) :
    ∃ s : ℤ, u = X i*C s := by
  obtain ⟨w,hw⟩ := h
  have hdw : w.totalDegree = 0 := by
    by_cases hn : w = 0
    · simp [hn]
    · rw [hw, totalDegree_mul_of_isDomain (X_ne_zero _) hn, totalDegree_X] at hd
      omega
  obtain ⟨s,hs⟩ := constant w hdw
  exact ⟨s, hw.trans (by rw [hs])⟩

end PlaneABC

open PlaneABC MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_112662.main := by
  intro a b c hp hab hs
  dsimp only
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hc := right_ne_zero_of_mul hp
  have hac : IsRelPrime a c := by
    intro f hfa hfc
    apply hab hfa
    rw [show b = c - a by rw [← hs]; ring]
    exact dvd_sub hfc hfa
  have hbc : IsRelPrime b c := by
    intro f hfb hfc
    apply hab _ hfb
    rw [show a = c - b by rw [← hs]; ring]
    exact dvd_sub hfc hfb
  obtain ⟨hr,u,v,hdeg,hD,hn⟩ := construct ha hb hc hab hac hbc hs
  have hxy (h : x*y ∣ OMA.S_mo_112662.rad (a*b*c)) :
      y ∣ u ∧ x ∣ v ∧ ¬ (u = 0 ∧ v = 0) := by
    have hx := ((dvd_mul_right x y).trans h).trans hr
    have hy := ((dvd_mul_left y x).trans h).trans hr
    have h₁ := hD x hx (X_ne_zero _)
    have h₂ := hD y hy (X_ne_zero _)
    rw [dx, dvd_neg] at h₁
    rw [dy] at h₂
    exact ⟨h₂,h₁,hn x hx (by simp [x])⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h hg
    obtain ⟨hy,hx,hn'⟩ := hxy h
    obtain ⟨hu,hv⟩ := hdeg 0 (by omega)
    apply hn'
    constructor
    · by_contra hh
      have hl := totalDegree_le_of_dvd_of_isDomain hy hh
      simp only [y,totalDegree_X] at hl
      omega
    · by_contra hh
      have hl := totalDegree_le_of_dvd_of_isDomain hx hh
      simp only [x,totalDegree_X] at hl
      omega
  · intro h _ hg
    obtain ⟨hy,hx,hn'⟩ := hxy ((dvd_mul_right (x*y) conic).trans h)
    obtain ⟨hu,hv⟩ := hdeg 1 (by omega)
    obtain ⟨s,es⟩ := x_mul_const hu hy
    obtain ⟨t,et⟩ := x_mul_const hv hx
    have hf : conic ∣ a*b*c := ((dvd_mul_left conic (x*y)).trans h).trans hr
    have hf0 : conic ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at hf
      exact hp hf
    have ht := hD conic hf hf0
    rw [es,et] at ht
    obtain ⟨hs,ht⟩ := conic_obstruction s t ht
    exact hn' ⟨by simp [es,hs],by simp [et,ht]⟩
  · intro k hk h hg
    obtain ⟨hu,hv⟩ := hdeg 0 (by omega)
    obtain ⟨s,es⟩ := constant u (by omega)
    obtain ⟨t,et⟩ := constant v (by omega)
    have hq : quartic k ≠ 0 := by intro hz; have hd := dqx k; simp [hz] at hd
    have ht := hD (quartic k) h hq
    rw [es,et] at ht
    obtain ⟨hs,ht⟩ := quartic_obstruction s t k hk.1 ht
    exact hn (quartic k) h (dqx k) ⟨by simp [es,hs],by simp [et,ht]⟩
