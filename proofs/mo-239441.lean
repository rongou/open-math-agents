import OMAStatements.S_mo_239441
import Mathlib

-- Problem: mo-239441
-- Upstream: https://mathoverflow.net/questions/239441
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_239441
open OMA.S_mo_239441 MvPolynomial
variable {k : Type*} [Field k]

private noncomputable def e (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private noncomputable def cf (p : ChartPolynomial k) (a b : ℕ) : k := coeff (e a b) p

private lemma e_zero : e 0 0 = 0 := by simp [e]
private lemma e0 (a b : ℕ) : e a b 0 = a := by simp [e]
private lemma e1 (a b : ℕ) : e a b 1 = b := by simp [e]
private lemma e_eta (d : Fin 2 →₀ ℕ) : e (d 0) (d 1) = d := by
  ext i
  fin_cases i
  · exact e0 _ _
  · exact e1 _ _

private lemma e_eq (a b c d : ℕ) : e a b = e c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa only [e0] using congrArg (fun x : Fin 2 →₀ ℕ => x 0) h,
      by simpa only [e1] using congrArg (fun x : Fin 2 →₀ ℕ => x 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma cf_zero (p : ChartPolynomial k) : cf p 0 0 = eval 0 p := by
  rw [cf, e_zero, eval_zero, constantCoeff_eq]

private noncomputable def pull (a b : ChartPolynomial k) (p : ChartPolynomial k) :=
  eval₂ C ![a,b] p

private lemma pull_mono (a b : ChartPolynomial k) (r s : ℕ) (z : k) :
    pull a b (monomial (e r s) z) = C z * a^r * b^s := by
  rw [pull, eval₂_monomial, Finsupp.prod_fintype]
  · simp [Fin.prod_univ_two, e0, e1, mul_assoc]
  · simp

private lemma mono_xy (r s : ℕ) (z : k) :
    C z * (X 0 : ChartPolynomial k)^r * (X 1)^s = monomial (e r s) z := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul]
  simp [e]

private lemma pull_first (p : ChartPolynomial k) (a b : ℕ) :
    cf (pull (X 0) (X 0 * X 1) p) (a+b) b = cf p a b := by
  induction p using MvPolynomial.induction_on' with
  | monomial d z =>
    rw [← e_eta d, pull_mono, mul_pow]
    simp only [mul_assoc]
    rw [← mul_assoc (X 0 ^ d 0), ← pow_add, ← mul_assoc, mono_xy]
    simp only [cf, coeff_monomial, e_eq]
    have h : (d 0 + d 1 = a + b ∧ d 1 = b) ↔ (d 0 = a ∧ d 1 = b) := by omega
    simp only [h]
  | add p q hp hq =>
    simp only [pull, eval₂_add, cf, coeff_add] at *
    rw [hp,hq]

private lemma pull_second (p : ChartPolynomial k) (a b : ℕ) :
    cf (pull (X 0 * X 1) (X 1) p) a (a+b) = cf p a b := by
  induction p using MvPolynomial.induction_on' with
  | monomial d z =>
    rw [← e_eta d, pull_mono, mul_pow]
    simp only [mul_assoc, ← pow_add]
    rw [← mul_assoc, mono_xy]
    simp only [cf, coeff_monomial, e_eq]
    have h : (d 0 = a ∧ d 0 + d 1 = a + b) ↔ (d 0 = a ∧ d 1 = b) := by omega
    simp only [h]
  | add p q hp hq =>
    simp only [pull, eval₂_add, cf, coeff_add] at *
    rw [hp,hq]

private lemma cf_X0 (p : ChartPolynomial k) (a b : ℕ) :
    cf (X 0 * p) (a+1) b = cf p a b := by
  unfold cf
  have h : e (a+1) b = Finsupp.single 0 1 + e a b := by
    ext i
    fin_cases i <;> simp [e, Nat.add_comm]
  rw [h, coeff_X_mul]

private lemma cf_X1 (p : ChartPolynomial k) (a b : ℕ) :
    cf (X 1 * p) a (b+1) = cf p a b := by
  unfold cf
  have h : e a (b+1) = Finsupp.single 1 1 + e a b := by
    ext i
    fin_cases i <;> simp [e, Nat.add_comm]
  rw [h, coeff_X_mul]


private noncomputable def e3 (i : Fin 3) (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single i a + Finsupp.single (i+1) b + Finsupp.single (i+2) c

private lemma e3_0 (i : Fin 3) (a b c : ℕ) : e3 i a b c i = a := by
  fin_cases i <;> simp [e3]

private lemma e3_1 (i : Fin 3) (a b c : ℕ) : e3 i a b c (i+1) = b := by
  fin_cases i <;> simp [e3]

private lemma e3_2 (i : Fin 3) (a b c : ℕ) : e3 i a b c (i+2) = c := by
  fin_cases i <;> simp [e3]

private lemma e3_eta (i : Fin 3) (d : Fin 3 →₀ ℕ) :
    e3 i (d i) (d (i+1)) (d (i+2)) = d := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [e3]

private lemma dehom_mono (i : Fin 3) (d : Fin 3 →₀ ℕ) (z : k) :
    dehomogenize i (monomial d z) = monomial (e (d (i+1)) (d (i+2))) z := by
  rw [dehomogenize, eval₂_monomial, Finsupp.prod_fintype]
  · fin_cases i <;> simp [Fin.prod_univ_three, mul_comm,
      mul_assoc, ← mono_xy]
  · simp

private lemma sum_deg (i : Fin 3) (d : Fin 3 →₀ ℕ) :
    (d.sum fun _ n => n) = d i + d (i+1) + d (i+2) := by
  rw [Finsupp.sum_fintype]
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> omega
  · simp

private lemma cf_dehom (f : CubicPolynomial k) {n : ℕ} (hf : f.IsHomogeneous n)
    (i : Fin 3) (a b c : ℕ) (hs : a+b+c=n) :
    cf (dehomogenize i f) b c = coeff (e3 i a b c) f := by
  classical
  have hmap : dehomogenize i f = ∑ d ∈ f.support, dehomogenize i (monomial d (coeff d f)) := by
    conv_lhs => rw [f.as_sum]
    simp only [dehomogenize, ← coe_eval₂Hom, map_sum]
  rw [hmap]
  unfold cf
  simp only [coeff_sum, dehom_mono, coeff_monomial, e_eq]
  rw [Finset.sum_eq_single (e3 i a b c)]
  · simp [e3_1, e3_2]
  · intro d hd hne
    have hdeg := hf.degree_eq_sum_deg_support hd
    change n = d.sum (fun _ n => n) at hdeg
    rw [sum_deg i] at hdeg
    by_cases h : d (i+1) = b ∧ d (i+2) = c
    · exfalso
      apply hne
      rw [← e3_eta i d, h.1, h.2]
      congr 1
      omega
    · simp [h]
  · intro hn
    rw [notMem_support_iff.mp hn]
    simp


private def vertex (i : Fin 3) : Fin 3 → k :=
  fun j => if j = i then 1 else 0

private lemma cf_vertex (f : CubicPolynomial k) (i : Fin 3) :
    cf (dehomogenize i f) 0 0 = eval (vertex i) f := by
  rw [cf_zero, dehomogenize, ← eval_assoc]
  congr 2
  funext j
  by_cases h : j = i
  · simp [vertex, h]
  · simp [vertex, h]
    split <;> simp

private lemma good_linear (f : CubicPolynomial k) (hf : SmoothCubic f) (i : Fin 3) :
    cf (dehomogenize i f) 0 0 ≠ 0 ∨
      cf (dehomogenize i f) 1 0 ≠ 0 ∨ cf (dehomogenize i f) 0 1 ≠ 0 := by
  by_contra! h
  have hz : eval (vertex i) f = 0 := by rw [← cf_vertex]; exact h.1
  have hv : (vertex i : Fin 3 → k) ≠ 0 := by
    intro h
    have hh := congrArg (fun p : Fin 3 → k => p i) h
    simp [vertex] at hh
  obtain ⟨j, hj⟩ := hf.2.2 (vertex i) hv hz
  rw [← cf_vertex, cf_dehom _ hf.1.pderiv _ 2 0 0 (by decide),
    coeff_pderiv] at hj
  rw [cf_dehom _ hf.1 _ 3 0 0 (by decide),
    cf_dehom _ hf.1 _ 2 1 0 (by decide),
    cf_dehom _ hf.1 _ 2 0 1 (by decide)] at h
  have hjcases : j = i ∨ j = i+1 ∨ j = i+2 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hjcases with hj' | hj' | hj'
  · rw [hj'] at hj
    have he : e3 i 2 0 0 + Finsupp.single i 1 = e3 i 3 0 0 := by
      simp [e3, ← Finsupp.single_add]
    simp [he, h.1] at hj
  · rw [hj'] at hj
    have he : e3 i 2 0 0 + Finsupp.single (i+1) 1 = e3 i 2 1 0 := by
      simp [e3]
    simp [he, h.2.1] at hj
  · rw [hj'] at hj
    have he : e3 i 2 0 0 + Finsupp.single (i+2) 1 = e3 i 2 0 1 := by
      simp [e3]
    simp [he, h.2.2] at hj

private lemma axis_support (f : CubicPolynomial k) (hf : SmoothCubic f) (i : Fin 3) :
    ∃ d : Fin 3 →₀ ℕ, d i = 0 ∧ coeff d f ≠ 0 := by
  by_contra! h
  have hd : (X i : CubicPolynomial k) ∣ f := by
    rw [X_dvd_iff_modMonomial_eq_zero]
    ext d
    rw [coeff_zero]
    by_cases hs : Finsupp.single i 1 ≤ d
    · exact coeff_modMonomial_of_le f hs
    · rw [coeff_modMonomial_of_not_le f hs]
      apply h
      rw [Finsupp.single_le_iff] at hs
      omega
  obtain ⟨q, hq⟩ := hd
  have hu := hf.2.1.isUnit_or_isUnit hq
  have hx : ¬ IsUnit (X i : CubicPolynomial k) := (X_prime (i := i)).not_isUnit
  have hqu := hu.resolve_left hx
  have hdeg := hf.1.totalDegree hf.2.1.ne_zero
  rw [hq, totalDegree_mul_of_isDomain (X_ne_zero i) hqu.ne_zero,
    totalDegree_X, (isUnit_iff_totalDegree_of_isReduced.mp hqu).2] at hdeg
  omega

private def Good (p : ChartPolynomial k) (n : ℕ) : Prop :=
  ∃ r s : ℕ, cf p r 0 ≠ 0 ∧ cf p 0 s ≠ 0 ∧
    (cf p 0 0 ≠ 0 ∨ cf p 1 0 ≠ 0 ∨ cf p 0 1 ≠ 0) ∧ r+s-1 ≤ n

private lemma good_const (p : ChartPolynomial k) (h : cf p 0 0 ≠ 0) : Good p 0 :=
  ⟨0, 0, h, h, Or.inl h, by omega⟩

private lemma good_split {chart first second : PencilChart k} {n : ℕ}
    (h : Good chart.1 n) (hb : IsBasePoint chart 0)
    (hs : IsBlowupChartPair chart first second) :
    ∃ b c : ℕ, Good first.1 b ∧ Good second.1 c ∧ b+c < n := by
  obtain ⟨r,s,hr,hs',hl,hn⟩ := h
  have hz : cf chart.1 0 0 = 0 := by rw [cf_zero]; exact hb.1
  have hrp : 0 < r := by
    by_contra! hh
    have : r = 0 := by omega
    subst r
    exact hr hz
  have hsp : 0 < s := by
    by_contra! hh
    have : s = 0 := by omega
    subst s
    exact hs' hz
  have hfirst : X 0 * first.1 = pull (X 0) (X 0 * X 1) chart.1 := hs.1
  have hsecond : X 1 * second.1 = pull (X 0 * X 1) (X 1) chart.1 := hs.2.2.1
  have hp (a b : ℕ) (hab : 0 < a+b) :
      cf first.1 (a+b-1) b = cf chart.1 a b := by
    rw [← pull_first chart.1 a b, ← hfirst]
    have he : a+b = a+b-1+1 := by omega
    conv_rhs => rw [he]
    rw [cf_X0]
  have hq (a b : ℕ) (hab : 0 < a+b) :
      cf second.1 a (a+b-1) = cf chart.1 a b := by
    rw [← pull_second chart.1 a b, ← hsecond]
    have he : a+b = a+b-1+1 := by omega
    conv_rhs => rw [he]
    rw [cf_X1]
  rcases hl.resolve_left (fun h => h hz) with hl | hl
  · have hc : cf first.1 0 0 ≠ 0 := by simpa using (hp 1 0 (by decide)).trans_ne hl
    have hlin : cf second.1 1 0 ≠ 0 := by simpa using (hq 1 0 (by decide)).trans_ne hl
    have hy : cf second.1 0 (s-1) ≠ 0 := by simpa using (hq 0 s (by omega)).trans_ne hs'
    refine ⟨0, s-1, good_const _ hc, ⟨1,s-1,hlin,hy,Or.inr (Or.inl hlin),by omega⟩, ?_⟩
    omega
  · have hc : cf second.1 0 0 ≠ 0 := by simpa using (hq 0 1 (by decide)).trans_ne hl
    have hlin : cf first.1 0 1 ≠ 0 := by simpa using (hp 0 1 (by decide)).trans_ne hl
    have hx : cf first.1 (r-1) 0 ≠ 0 := by simpa using (hp r 0 (by omega)).trans_ne hr
    refine ⟨r-1, 0, ⟨r-1,1,hx,hlin,Or.inr (Or.inr hlin),by omega⟩,good_const _ hc, ?_⟩
    omega


private lemma degree_support (f : CubicPolynomial k) (hf : f.IsHomogeneous 3)
    (d : Fin 3 →₀ ℕ) (hd : coeff d f ≠ 0) : d 0 + d 1 + d 2 = 3 := by
  have h := hf.degree_eq_sum_deg_support (mem_support_iff.mpr hd)
  change 3 = d.sum (fun _ n => n) at h
  rw [sum_deg 0] at h
  exact h.symm

private lemma cf_support (f : CubicPolynomial k) (hf : f.IsHomogeneous 3)
    (i : Fin 3) (d : Fin 3 →₀ ℕ) (hd : coeff d f ≠ 0) :
    cf (dehomogenize i f) (d (i+1)) (d (i+2)) ≠ 0 := by
  have h := hf.degree_eq_sum_deg_support (mem_support_iff.mpr hd)
  change 3 = d.sum (fun _ n => n) at h
  rw [sum_deg i] at h
  rw [cf_dehom _ hf _ _ _ _ h.symm, e3_eta]
  exact hd

private inductive Budget : List (PencilChart k) → ℕ → Prop
  | nil : Budget [] 0
  | cons {x : PencilChart k} {xs : List (PencilChart k)} {m n : ℕ}
      (hx : Good x.1 m) (hxs : Budget xs n) : Budget (x :: xs) (m+n)

private lemma budget_append {xs ys : List (PencilChart k)} {m n : ℕ}
    (hx : Budget xs m) (hy : Budget ys n) : Budget (xs++ys) (m+n) := by
  induction hx with
  | nil => simpa using hy
  | cons h1 h2 ih =>
    simpa only [List.cons_append, Nat.add_assoc] using Budget.cons h1 ih

private lemma budget_unappend {xs ys : List (PencilChart k)} {n : ℕ}
    (h : Budget (xs++ys) n) :
    ∃ a b, Budget xs a ∧ Budget ys b ∧ a+b=n := by
  induction xs generalizing n with
  | nil => exact ⟨0,n,Budget.nil,h,by simp⟩
  | cons x xs ih =>
    change Budget (x :: (xs++ys)) n at h
    cases h with
    | cons hx htail =>
      obtain ⟨a,b,ha,hb,he⟩ := ih htail
      exact ⟨_,b,Budget.cons hx ha,hb,by omega⟩

private lemma budget_resolution {charts : List (PencilChart k)} {n : ℕ}
    (h : ResolvesAtFixedPoints n charts) :
    ∀ m, Budget charts m → n ≤ m := by
  induction h with
  | done _ => intro m _; omega
  | @blowup n before after chart first second hb hs hr ih =>
    intro m hm
    obtain ⟨a,d,ha,hd,he⟩ := budget_unappend hm
    cases hd with
    | cons hc ht =>
      obtain ⟨b,c,hb',hc',hlt⟩ := good_split hc hb hs
      have hnew := budget_append ha (Budget.cons hb' (Budget.cons hc' ht))
      have hle := ih _ hnew
      omega

private lemma starting_budget (f g : CubicPolynomial k) (hf : SmoothCubic f) :
    ∃ m < 9, Budget (List.ofFn fun i => (dehomogenize i f, dehomogenize i g)) m := by
  obtain ⟨d0,h0,h0'⟩ := axis_support f hf 0
  obtain ⟨d1,h1,h1'⟩ := axis_support f hf 1
  obtain ⟨d2,h2,h2'⟩ := axis_support f hf 2
  have e0 := degree_support f hf.1 d0 h0'
  have e1 := degree_support f hf.1 d1 h1'
  have e2 := degree_support f hf.1 d2 h2'
  have hr0 := cf_support f hf.1 0 d2 h2'
  have hs0 := cf_support f hf.1 0 d1 h1'
  have hr1 := cf_support f hf.1 1 d0 h0'
  have hs1 := cf_support f hf.1 1 d2 h2'
  have hr2 := cf_support f hf.1 2 d1 h1'
  have hs2 := cf_support f hf.1 2 d0 h0'
  change cf (dehomogenize 0 f) (d2 1) (d2 2) ≠ 0 at hr0
  change cf (dehomogenize 0 f) (d1 1) (d1 2) ≠ 0 at hs0
  change cf (dehomogenize 1 f) (d0 2) (d0 0) ≠ 0 at hr1
  change cf (dehomogenize 1 f) (d2 2) (d2 0) ≠ 0 at hs1
  change cf (dehomogenize 2 f) (d1 0) (d1 1) ≠ 0 at hr2
  change cf (dehomogenize 2 f) (d0 0) (d0 1) ≠ 0 at hs2
  rw [h2] at hr0
  rw [h1] at hs0
  rw [h0] at hr1
  rw [h2] at hs1
  rw [h1] at hr2
  rw [h0] at hs2
  let a := d2 1 + d1 2 - 1
  let b := d0 2 + d2 0 - 1
  let c := d1 0 + d0 1 - 1
  have ha : Good (dehomogenize 0 f) a := ⟨_,_,hr0,hs0,good_linear f hf 0,le_rfl⟩
  have hb : Good (dehomogenize 1 f) b := ⟨_,_,hr1,hs1,good_linear f hf 1,le_rfl⟩
  have hc : Good (dehomogenize 2 f) c := ⟨_,_,hr2,hs2,good_linear f hf 2,le_rfl⟩
  refine ⟨a+(b+(c+0)), ?_, ?_⟩
  · dsimp [a,b,c]
    omega
  · have hlist : (List.ofFn fun i : Fin 3 => (dehomogenize i f, dehomogenize i g)) =
        [(dehomogenize 0 f,dehomogenize 0 g), (dehomogenize 1 f,dehomogenize 1 g),
          (dehomogenize 2 f,dehomogenize 2 g)] := by rfl
    rw [hlist]
    exact Budget.cons ha (Budget.cons hb (Budget.cons hc Budget.nil))

theorem impossible (f g : CubicPolynomial k) (hf : SmoothCubic f) :
    ¬ ResolvesAtFixedPoints 9 (List.ofFn fun i => (dehomogenize i f, dehomogenize i g)) := by
  intro h
  obtain ⟨m,hm,hb⟩ := starting_budget f g hf
  have := budget_resolution h m hb
  omega

end OMA.Aux_mo_239441

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239441.main) := by
  rintro ⟨K, hK, hAlg, f, g, hf, hg, hfg, h⟩
  exact OMA.Aux_mo_239441.impossible f g hf h
