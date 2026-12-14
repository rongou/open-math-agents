import OMAStatements.S_mo_389148

/- Crux. For every r : ℕ and every nonzero q : Polynomial ℝ with q.natDegree ≤ r,
form the symmetric r by r real matrix H whose entry at every i,j : Fin r
is the real part of the sum, with multiplicity, of z ^ (i.val + j.val)
over all complex roots z of q. Then H has strictly more positive
eigenvalues than negative eigenvalues, counted with multiplicity,
if and only if there exists t : ℝ with q.eval t = 0. -/

open scoped BigOperators Matrix
open Polynomial

namespace OMA389148

noncomputable section

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℝ

private def newtonPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.HasAntidiagonal.antidiagonal m).filter (fun a => 0 < a.1 ∧ a.1 < m)

private theorem newtonPair_spec {m : ℕ} {a : ℕ × ℕ} (ha : a ∈ newtonPairs m) :
    a.1 + a.2 = m ∧ 0 < a.1 ∧ a.1 < m := by
  simpa [newtonPairs, Finset.HasAntidiagonal.mem_antidiagonal] using ha

private def moments {A : Type*} [CommRing A] (r : ℕ) (b : ℕ → A) (m : ℕ) : A :=
  if m = 0 then r else
    - (m : A) * b m -
      ∑ a ∈ (newtonPairs m).attach, b a.val.1 * moments r b a.val.2
termination_by m
decreasing_by
  have := newtonPair_spec a.property
  omega

private def bcoeff {n : ℕ} (g : Polynomial (P n)) (r j : ℕ) : P n :=
  if j = 0 then 1 else if j ≤ r then (g.coeff (r - j)) * (g.coeff r) ^ (j - 1) else 0

private def matrixOf {n : ℕ} (g : Polynomial (P n)) (r : ℕ) : Matrix (Fin r) (Fin r) (P n) :=
  fun i j => moments r (bcoeff g r) (i.val + j.val)

private def fiber {n : ℕ} (x : Fin n → ℝ) (g : Polynomial (P n)) : Polynomial ℝ :=
  g.map (MvPolynomial.eval x)

private def univar {n : ℕ} (g : MvPolynomial (Fin (n + 1)) ℝ) : Polynomial (P n) :=
  MvPolynomial.optionEquivLeft ℝ (Fin n) (MvPolynomial.rename finSuccEquivLast g)

private theorem eval_univar {n : ℕ} (x : Fin n → ℝ) (t : ℝ)
    (g : MvPolynomial (Fin (n + 1)) ℝ) :
    (fiber x (univar g)).eval t = MvPolynomial.eval (Fin.snoc x t) g := by
  let α := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (MvPolynomial.eval x)).comp
      (((MvPolynomial.optionEquivLeft ℝ (Fin n)).toRingHom).comp
        (MvPolynomial.rename finSuccEquivLast).toRingHom))
  change α g = _
  suffices α = MvPolynomial.eval (Fin.snoc x t) by rw [this]
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [α]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [α, finSuccEquivLast_last]
    · simp [α, finSuccEquivLast_castSucc]

private theorem univar_degree {n : ℕ} (g : MvPolynomial (Fin (n + 1)) ℝ) :
    (univar g).natDegree ≤ g.totalDegree := by
  unfold univar
  rw [MvPolynomial.natDegree_optionEquivLeft]
  exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans
    (MvPolynomial.totalDegree_rename_le _ _)

private theorem univar_coeff_degree {n : ℕ} (g : MvPolynomial (Fin (n + 1)) ℝ) (i : ℕ) :
    ((univar g).coeff i).totalDegree ≤ g.totalDegree :=
  (MvPolynomial.totalDegree_coeff_optionEquivLeft_le ℝ (Fin n) _ i).trans
    (MvPolynomial.totalDegree_rename_le _ _)

private theorem moments_degree {n : ℕ} {r D : ℕ} (b : ℕ → P n)
    (hb : ∀ j, (b j).totalDegree ≤ D * j) (m : ℕ) :
    (moments r b m).totalDegree ≤ D * m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [moments]
    split
    · rename_i hm
      have hc : (r : P n) = MvPolynomial.C (r : ℝ) := (map_natCast (MvPolynomial.C : ℝ →+* P n) r).symm
      rw [hc, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        rw [MvPolynomial.totalDegree_neg, ← map_natCast (MvPolynomial.C : ℝ →+* P n), MvPolynomial.totalDegree_C,
          zero_add]
        exact hb m
      · apply MvPolynomial.totalDegree_finsetSum_le
        intro a _
        obtain ⟨he, hpos, _⟩ := newtonPair_spec a.property
        apply (MvPolynomial.totalDegree_mul _ _).trans
        calc
          _ ≤ D * a.val.1 + D * a.val.2 := Nat.add_le_add (hb _) (ih _ (by omega))
          _ = D * m := by rw [← Nat.mul_add, he]

private theorem bcoeff_degree {n : ℕ} (g : Polynomial (P n)) {D : ℕ}
    (hg : ∀ j, (g.coeff j).totalDegree ≤ D) (r j : ℕ) :
    (bcoeff g r j).totalDegree ≤ D * j := by
  unfold bcoeff
  split
  · simp
  · rename_i hj
    split
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      apply (Nat.add_le_add (hg _) ((MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hg _)))).trans
      rw [Nat.add_comm D, Nat.mul_comm (j - 1), ← Nat.mul_succ]
      simp [Nat.sub_add_cancel (show 1 ≤ j by omega)]
    · simp

private theorem coeffDegree_mul {n r s : ℕ} {p q : Polynomial (P n)}
    (hp : ∀ j, (p.coeff j).totalDegree ≤ r)
    (hq : ∀ j, (q.coeff j).totalDegree ≤ s) (j : ℕ) :
    ((p * q).coeff j).totalDegree ≤ r + s := by
  rw [Polynomial.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

private theorem coeffDegree_prod {n B : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial (P n)) (hp : ∀ i ∈ s, ∀ j, ((p i).coeff j).totalDegree ≤ B) :
    ∀ j, ((∏ i ∈ s, p i).coeff j).totalDegree ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    by_cases hj : j = 0 <;> simp [Polynomial.coeff_one, hj]
  | insert a s ha ih =>
    intro j
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact coeffDegree_mul (hp a (Finset.mem_insert_self _ _))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) j

private theorem charpoly_degree {n r B : ℕ} (M : Matrix (Fin r) (Fin r) (P n))
    (hM : ∀ i j, (M i j).totalDegree ≤ B) (j : ℕ) :
    (M.charpoly.coeff j).totalDegree ≤ r * B := by
  classical
  have hentry (a b : Fin r) (i : ℕ) : ((M.charmatrix a b).coeff i).totalDegree ≤ B := by
    by_cases hab : a = b
    · subst b
      rw [Matrix.charmatrix_apply_eq, Polynomial.coeff_sub]
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · by_cases hi : 1 = i <;> simp [Polynomial.coeff_X, hi]
      · by_cases hi : i = 0 <;> simp [Polynomial.coeff_C, hi, hM]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hab, Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]
      by_cases hi : i = 0 <;> simp [Polynomial.coeff_C, hi, hM]
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  have hp := Int.units_eq_one_or (Equiv.Perm.sign σ)
  rcases hp with hp | hp <;>
    simpa [Units.smul_def, hp, Polynomial.coeff_neg, MvPolynomial.totalDegree_neg] using
      (coeffDegree_prod Finset.univ (fun i => M.charmatrix (σ i) i) (fun i _ => hentry _ _) j)

private theorem moments_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (r : ℕ) (b : ℕ → A) (m : ℕ) :
    φ (moments r b m) = moments r (φ ∘ b) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [moments, moments]
    split
    · simp
    · simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, Function.comp_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [ih]
      have := newtonPair_spec a.property
      omega

private theorem moments_roots (q : Polynomial ℝ) (hq : q.Monic) (r : ℕ)
    (hr : q.natDegree = r) (m : ℕ) :
    ((moments r (fun j => if j ≤ r then q.coeff (r-j) else 0) m : ℝ) : ℂ) =
      (((q.map Complex.ofRealHom).roots.map fun z => z ^ m).sum) := by
  classical
  let Q := q.map Complex.ofRealHom
  have hQ : Q.Monic := hq.map _
  have hQr : Q.natDegree = r := (hq.natDegree_map _).trans hr
  have hcard : Q.roots.card = r := (IsAlgClosed.card_roots_eq_natDegree).trans hQr
  have hcoeff (j : ℕ) :
      (if j ≤ r then Q.coeff (r-j) else 0) = (-1 : ℂ)^j * Q.roots.esymm j := by
    split
    · rename_i hj
      rw [Polynomial.coeff_eq_esymm_roots_of_card (hcard.trans hQr.symm) (by omega),
        hQ.leadingCoeff, one_mul, hQr, Nat.sub_sub_self hj]
    · rename_i hj
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega : Q.roots.card < j)]
      simp
  have hmap (j : ℕ) :
      Complex.ofRealHom (if j ≤ r then q.coeff (r-j) else 0) =
        (-1 : ℂ)^j * Q.roots.esymm j := by
    rw [← hcoeff j]
    split <;> simp [Q]
  let S (j : ℕ) := (Q.roots.map fun z => z ^ j).sum
  have hNewton (j : ℕ) (hj : j ≠ 0) :
      S j = -(j : ℂ) * ((-1 : ℂ)^j * Q.roots.esymm j) -
        ∑ a ∈ newtonPairs j, ((-1 : ℂ)^a.1 * Q.roots.esymm a.1) * S a.2 := by
    obtain ⟨l, hl⟩ := Quot.exists_rep Q.roots
    let z : Fin l.length → ℂ := l.get
    have hz : (Finset.univ : Finset (Fin l.length)).val.map z = Q.roots := by
      rw [Fin.univ_val_map, show List.ofFn z = l from List.ofFn_get l]
      exact hl
    have hp (k : ℕ) : MvPolynomial.aeval z (MvPolynomial.psum (Fin l.length) ℂ k) = S k := by
      simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
      change _ = (Q.roots.map fun t => t ^ k).sum
      rw [← hz]
      simp [Finset.sum, Multiset.map_map, Function.comp_def]
    have hN := congrArg (MvPolynomial.aeval z)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin l.length) ℂ j (Nat.pos_of_ne_zero hj))
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, hz, hp] at hN
    rw [hN]
    simp only [newtonPairs, Set.mem_Ioo] at *
    congr 1
    ring
  change Complex.ofRealHom (moments r _ m) = S m
  rw [moments_map]
  have hb : Complex.ofRealHom ∘ (fun j => if j ≤ r then q.coeff (r-j) else 0) =
      (fun j => (-1 : ℂ)^j * Q.roots.esymm j) := funext hmap
  rw [hb]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [moments]
    split
    · subst m
      simp [S, hcard]
    · rename_i hm
      rw [hNewton m hm]
      congr 1
      rw [← Finset.sum_attach (newtonPairs m) (fun a =>
        ((-1 : ℂ)^a.1 * Q.roots.esymm a.1) * S a.2)]
      apply Finset.sum_congr rfl
      intro a _
      rw [ih]
      have := newtonPair_spec a.property
      omega

private theorem signVariations_congr (p q : Polynomial ℝ)
    (h : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) :
    p.signVariations = q.signVariations := by
  have hs : p.support = q.support := by
    ext i
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, ← sign_ne_zero, h i, sign_ne_zero]
  have hd : p.degree = q.degree := by simp only [Polynomial.degree, hs]
  simp only [Polynomial.signVariations, Polynomial.coeffList, List.map_map, hd]
  have hf : SignType.sign ∘ p.coeff = SignType.sign ∘ q.coeff := funext h
  rw [hf]

private theorem comp_neg_coeff (p : Polynomial ℝ) (i : ℕ) :
    (p.comp (-Polynomial.X)).coeff i = (-1) ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial j a =>
    have he : (-(1 : ℝ[X])) = Polynomial.C (-1) := by simp
    rw [Polynomial.monomial_comp, neg_pow, he, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : j = i <;> simp [Polynomial.coeff_monomial, h, mul_comm]

private def flip (p : Polynomial ℝ) : Polynomial ℝ := p.comp (-Polynomial.X)

private theorem flip_degree (p : Polynomial ℝ) : (flip p).natDegree = p.natDegree := by
  simp [flip, Polynomial.natDegree_comp]

private theorem flip_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) : flip p ≠ 0 := by
  intro he
  have h := congrArg (fun q : Polynomial ℝ => q.coeff p.natDegree) he
  change (p.comp (-Polynomial.X)).coeff p.natDegree = _ at h
  rw [comp_neg_coeff, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Polynomial.leadingCoeff_ne_zero.mpr hp)) h

private theorem flip_erase (p : Polynomial ℝ) : (flip p).eraseLead = flip p.eraseLead := by
  ext i
  rw [Polynomial.eraseLead_coeff, flip_degree]
  simp only [flip, comp_neg_coeff, Polynomial.eraseLead_coeff]
  split <;> simp

private theorem flip_lead (p : Polynomial ℝ) :
    (flip p).leadingCoeff = (-1) ^ p.natDegree * p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, flip_degree]
  exact comp_neg_coeff p _

private theorem neg_sign (x : ℝ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_neg h, sign_pos (neg_pos.mpr h)]
    simp
  · simp
  · rw [sign_pos h, sign_neg (neg_neg_of_pos h)]

private theorem variations_bound (p : Polynomial ℝ) (hp : p ≠ 0) (a : ℕ)
    (ha : ∀ i ∈ p.support, a ≤ i) :
    p.signVariations + (flip p).signVariations ≤ p.natDegree - a := by
  classical
  induction hp' : p.natDegree using Nat.strong_induction_on generalizing p with
  | h m ih =>
    have hflip := flip_ne_zero hp
    rw [Polynomial.signVariations_eq_eraseLead_add_ite hp,
      Polynomial.signVariations_eq_eraseLead_add_ite hflip, flip_erase]
    by_cases hz : p.eraseLead = 0
    · have h1 : SignType.sign p.leadingCoeff ≠ 0 :=
        sign_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
      have h2 : SignType.sign (flip p).leadingCoeff ≠ 0 :=
        sign_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hflip)
      simp [hz, flip, h1, h2, hp]
    have hd : p.eraseLead.natDegree < p.natDegree :=
      (Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p).resolve_right hz
    have hrec := ih p.eraseLead.natDegree (by omega) p.eraseLead hz
      (fun i hi => ha i (Finset.mem_of_mem_erase (Polynomial.eraseLead_support p ▸ hi))) rfl
    have hamin : a ≤ p.eraseLead.natDegree :=
      ha _ (Finset.mem_of_mem_erase
        (Polynomial.eraseLead_support p ▸ Polynomial.natDegree_mem_support_of_nonzero hz))
    by_cases hgap : p.natDegree = p.eraseLead.natDegree + 1
    · rw [flip_lead, flip_lead, hgap, pow_succ, mul_assoc, neg_one_mul, ← neg_mul_eq_mul_neg,
        neg_sign]
      by_cases hsgn : SignType.sign p.leadingCoeff = -SignType.sign p.eraseLead.leadingCoeff
      · rw [if_pos hsgn]
        have hn : ¬ -SignType.sign ((-1 : ℝ) ^ p.eraseLead.natDegree * p.leadingCoeff) =
            -SignType.sign ((-1 : ℝ) ^ p.eraseLead.natDegree * p.eraseLead.leadingCoeff) := by
          simp only [sign_mul, hsgn]
          have hne : SignType.sign ((-1 : ℝ)^p.eraseLead.natDegree) ≠ 0 :=
            sign_ne_zero.mpr (pow_ne_zero _ (by norm_num))
          have hne' : SignType.sign p.eraseLead.leadingCoeff ≠ 0 :=
            sign_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hz)
          rw [mul_neg, neg_neg]
          intro he
          exact (mul_ne_zero hne hne') (SignType.neg_eq_self_iff.mp he.symm)
        rw [if_neg hn]
        omega
      · rw [if_neg hsgn]
        split <;> omega
    · split <;> split <;> omega

private theorem count_three (l : Multiset ℝ) :
    l.countP (0 < ·) + l.countP (· < 0) + l.count 0 = l.card := by
  classical
  induction l using Multiset.induction_on with
  | empty => simp
  | cons z l ih =>
    rcases lt_trichotomy z 0 with hl | rfl | hh
    · simp [Multiset.countP_cons, Multiset.count_cons, hl, hl.ne, hl.ne', not_lt.mpr hl.le]
      omega
    · simp only [Multiset.countP_cons, Multiset.count_cons, lt_irrefl, if_false,
        if_true, add_zero, Multiset.card_cons]
      omega
    · simp [Multiset.countP_cons, Multiset.count_cons, hh, hh.ne, hh.ne', not_lt.mpr hh.le]
      omega

private theorem variations_exact (p : Polynomial ℝ) (hp : p ≠ 0)
    (hc : p.roots.card = p.natDegree) :
    p.signVariations = p.roots.countP (0 < ·) ∧
      (flip p).signVariations = p.roots.countP (· < 0) := by
  classical
  have hpos := Polynomial.roots_countP_pos_le_signVariations p
  have hneg := Polynomial.roots_countP_pos_le_signVariations (flip p)
  have hnn : (flip p).roots.countP (0 < ·) = p.roots.countP (· < 0) := by
    rw [flip, Polynomial.roots_comp_neg_X, Multiset.countP_map, Multiset.countP_eq_card_filter]
    simp only [neg_pos]
  rw [hnn] at hneg
  have hb := variations_bound p hp (p.roots.count 0) (by
    intro i hi
    rw [Polynomial.count_roots, Polynomial.rootMultiplicity_eq_natTrailingDegree']
    exact Polynomial.natTrailingDegree_le_of_mem_supp i hi)
  have ht := count_three p.roots
  omega

private def quad {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ (H *ᵥ v)

private def sqsum {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

private theorem sqsum_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ sqsum v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sqsum_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (h : sqsum v = 0) : v = 0 := by
  classical
  ext i
  have hi := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  change v i ^ 2 ≤ sqsum v at hi
  rw [h] at hi
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

private theorem inertia_le {V A B C D : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : V →ₗ[ℝ] (A → ℝ)) (b : V →ₗ[ℝ] (B → ℝ))
    (c : V →ₗ[ℝ] (C → ℝ)) (d : V →ₗ[ℝ] (D → ℝ))
    (hab : Function.Surjective (a.prod b))
    (h : ∀ v, sqsum (a v) - sqsum (b v) = sqsum (c v) - sqsum (d v)) :
    Fintype.card A ≤ Fintype.card C := by
  classical
  obtain ⟨g, hg⟩ := (a.prod b).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hab)
  let j := g.comp (LinearMap.inl ℝ (A → ℝ) (B → ℝ))
  have hj (x : A → ℝ) : a (j x) = x ∧ b (j x) = 0 := by
    have he := LinearMap.congr_fun hg (x, (0 : B → ℝ))
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hInj : Function.Injective (c.comp j) := by
    apply (LinearMap.ker_eq_bot (f := c.comp j)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he := h (j x)
    change c (j x) = 0 at hx
    rw [(hj x).1, (hj x).2, hx] at he
    have hb0 : sqsum (0 : B → ℝ) = 0 := by simp [sqsum]
    have hc0 : sqsum (0 : C → ℝ) = 0 := by simp [sqsum]
    rw [hb0, hc0, sub_zero, zero_sub] at he
    apply sqsum_eq_zero
    exact le_antisymm (by linarith [sqsum_nonneg (d (j x))]) (sqsum_nonneg x)
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hInj

private def wPos {I : Type*} (w : I → ℝ) :
    (I → ℝ) →ₗ[ℝ] ({i // 0 < w i} → ℝ) :=
  LinearMap.pi fun i => Real.sqrt (w i.val) • LinearMap.proj i.val

private theorem weighted_surj {I : Type*} (w : I → ℝ) :
    Function.Surjective ((wPos w).prod (wPos (-w))) := by
  rintro ⟨x, y⟩
  let v (i : I) :=
    if hi : 0 < w i then x ⟨i,hi⟩ / Real.sqrt (w i)
    else if hi' : 0 < (-w) i then y ⟨i,hi'⟩ / Real.sqrt ((-w) i)
    else 0
  refine ⟨v, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · change Real.sqrt (w i.val) * v i.val = x i
    simp only [v, dif_pos i.property]
    exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 i.property))
  · change Real.sqrt ((-w) i.val) * v i.val = y i
    have hi : ¬ 0 < w i.val := by
      have := i.property
      change 0 < -w i.val at this
      linarith
    simp only [v, dif_neg hi, dif_pos i.property]
    exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 i.property))

private theorem weighted_squares {I : Type*} [Fintype I] (w v : I → ℝ) :
    (∑ i, w i * v i ^ 2) = sqsum (wPos w v) - sqsum (wPos (-w) v) := by
  have hs (a : I → ℝ) : sqsum (wPos a v) = ∑ i with 0 < a i, a i * v i ^ 2 := by
    calc
      _ = ∑ i : {i // 0 < a i}, a i.val * v i.val ^ 2 := by
        unfold sqsum
        apply Finset.sum_congr rfl
        intro i _
        change (Real.sqrt (a i.val) * v i.val)^2 = _
        rw [mul_pow, Real.sq_sqrt i.property.le]
      _ = _ := by
        rw [← Finset.sum_subtype_eq_sum_filter]
        rw [Finset.subtype_univ]
  rw [hs, hs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (w i) 0 with h | h | h
  · have h' : 0 < (-w) i := neg_pos.mpr h
    simp [not_lt.mpr h.le, h, h']
  · simp [h]
  · have h' : ¬ 0 < (-w) i := by simpa using h.le
    simp [h, h', not_lt.mpr h.le]

private theorem weighted_inertia {V I J : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype I] [Fintype J] (a : V →ₗ[ℝ] (I → ℝ)) (b : V →ₗ[ℝ] (J → ℝ))
    (ha : Function.Surjective a) (hb : Function.Surjective b) (w : I → ℝ) (u : J → ℝ)
    (h : ∀ v, ∑ i, w i * a v i ^ 2 = ∑ j, u j * b v j ^ 2) :
    Fintype.card {i // 0 < w i} = Fintype.card {j // 0 < u j} ∧
    Fintype.card {i // w i < 0} = Fintype.card {j // u j < 0} := by
  have haux (w : I → ℝ) (u : J → ℝ)
      (h : ∀ v, ∑ i, w i * a v i ^ 2 = ∑ j, u j * b v j ^ 2) :
      Fintype.card {i // 0 < w i} = Fintype.card {j // 0 < u j} := by
    let A := (wPos w).comp a
    let B := (wPos (-w)).comp a
    let C := (wPos u).comp b
    let D := (wPos (-u)).comp b
    have hA : Function.Surjective (A.prod B) := (weighted_surj w).comp ha
    have hC : Function.Surjective (C.prod D) := (weighted_surj u).comp hb
    have he (v : V) : sqsum (A v) - sqsum (B v) = sqsum (C v) - sqsum (D v) := by
      simpa only [weighted_squares w (a v), weighted_squares u (b v), A, B, C, D,
        LinearMap.comp_apply] using h v
    exact le_antisymm (inertia_le A B C D hA he) (inertia_le C D A B hC fun v => (he v).symm)
  refine ⟨haux w u h, ?_⟩
  have hn (v : V) : ∑ i, (-w) i * a v i ^ 2 = ∑ j, (-u) j * b v j ^ 2 := by
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using congrArg Neg.neg (h v)
  simpa only [Pi.neg_apply, neg_pos] using haux (-w) (-u) hn

private theorem spectral_model {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (hH : H.IsHermitian) :
    ∃ a : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ), Function.Surjective a ∧
      ∀ v, quad H v = ∑ i, hH.eigenvalues i * a v i ^ 2 := by
  let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
  have hu : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  refine ⟨(star U).mulVecLin, ?_, ?_⟩
  · intro v
    exact ⟨U *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]⟩
  intro v
  have hh : H = U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, U]
      using hH.spectral_theorem
  have hs : star U = Uᵀ := by ext i j; rfl
  have hv : v ᵥ* U = star U *ᵥ v := by
    conv_lhs => rw [← Matrix.transpose_transpose U, Matrix.vecMul_transpose]
    rw [hs]
  change quad H v = _
  calc
    quad H v = quad (U * Matrix.diagonal hH.eigenvalues * star U) v :=
      congrArg (fun M => quad M v) hh
    _ = _ := by
      simp only [quad, Matrix.mulVecLin_apply]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hv]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      ring

private def ceval {r : ℕ} (z : ℂ) : (Fin r → ℝ) →ₗ[ℝ] ℂ :=
  ∑ i : Fin r, (LinearMap.proj i).smulRight (z ^ i.val)

private theorem ceval_apply {r : ℕ} (z : ℂ) (v : Fin r → ℝ) :
    ceval z v = ∑ i, (v i : ℂ) * z ^ i.val := by
  simp [ceval, LinearMap.sum_apply, Algebra.smul_def]

private theorem ceval_conj {r : ℕ} (z : ℂ) (v : Fin r → ℝ) :
    ceval (Complex.conjAe z) v = Complex.conjAe (ceval z v) := by
  simp [ceval_apply, map_sum, map_mul, map_pow]

private def rootCoordinates {r : ℕ} (R : Finset ℂ) :
    (Fin r → ℝ) →ₗ[ℝ] (R → ℝ) :=
  LinearMap.pi fun z =>
    if z.val.im < 0 then Complex.imLm.comp (ceval z.val)
    else Complex.reLm.comp (ceval z.val)

private theorem rootCoordinates_apply {r : ℕ} (R : Finset ℂ) (v : Fin r → ℝ) (z : R) :
    rootCoordinates R v z =
      if z.val.im < 0 then (ceval z.val v).im else (ceval z.val v).re := by
  simp only [rootCoordinates, LinearMap.pi_apply]
  split <;> rfl

private theorem rootCoordinates_surj {r : ℕ} (R : Finset ℂ) (hR : R.card ≤ r)
    (hc : ∀ z ∈ R, Complex.conjAe z ∈ R) :
    Function.Surjective (rootCoordinates (r := r) R) := by
  classical
  intro u
  let C (z : R) : R := ⟨Complex.conjAe z.val, hc _ z.property⟩
  have hC (z : R) : C (C z) = z := by ext; simp [C]
  have hCim (z : R) : (C z).val.im = -z.val.im := Complex.conj_im _
  let F (z : R) : ℂ :=
    if z.val.im < 0 then ⟨u (C z), u z⟩
    else ⟨u z, if 0 < z.val.im then -u (C z) else 0⟩
  have hF (z : R) : F (C z) = Complex.conjAe (F z) := by
    rcases lt_trichotomy z.val.im 0 with h | h | h
    · have h' : 0 < (C z).val.im := by rw [hCim]; linarith
      apply Complex.ext <;> simp [F, h, h', not_lt.mpr h'.le, hC]
    · have h' : (C z).val.im = 0 := by simp [hCim, h]
      have he : C z = z := Subtype.ext (Complex.conj_eq_iff_im.mpr h)
      rw [he]
      apply Complex.ext <;> simp [F, h]
    · have h' : (C z).val.im < 0 := by rw [hCim]; linarith
      apply Complex.ext <;> simp [F, h, h', not_lt.mpr h.le, hC]
  let p := Lagrange.interpolate (Finset.univ : Finset R) Subtype.val F
  have hinj : Set.InjOn (Subtype.val : R → ℂ) (Finset.univ : Finset R) :=
    Subtype.val_injective.injOn
  have heval (z : R) : p.eval z.val = F z :=
    Lagrange.eval_interpolate_at_node F hinj (Finset.mem_univ z)
  have hpdeg : p.degree < (Fintype.card R : WithBot ℕ) := by
    simpa [p] using Lagrange.degree_interpolate_lt F hinj
  have hmap : p.map Complex.conjAe.toRingHom = p := by
    apply Lagrange.eq_interpolate_of_eval_eq F hinj
    · simpa using lt_of_le_of_lt (Polynomial.degree_map_le (f := Complex.conjAe.toRingHom)) hpdeg
    · intro z _
      change (p.map Complex.conjAe.toRingHom).eval z.val = F z
      have h := Polynomial.eval_map_apply (p := p) Complex.conjAe.toRingHom (C z).val
      change (p.map Complex.conjAe.toRingHom).eval (C (C z)).val =
        Complex.conjAe (p.eval (C z).val) at h
      rw [hC, heval, hF] at h
      simpa using h
  have hcoeff (i : ℕ) : ((p.coeff i).re : ℂ) = p.coeff i := by
    have h := congrArg (fun g : Polynomial ℂ => g.coeff i) hmap
    change (p.map Complex.conjAe.toRingHom).coeff i = _ at h
    rw [Polynomial.coeff_map] at h
    exact Complex.conj_eq_iff_re.mp h
  refine ⟨fun i => (p.coeff i.val).re, funext fun z => ?_⟩
  have hrpos : 0 < r := (Finset.card_pos.mpr ⟨z.val, z.property⟩).trans_le hR
  have hpN : p.natDegree < r := by
    by_cases h : p = 0
    · simpa [h]
    · rw [Polynomial.degree_eq_natDegree h] at hpdeg
      have hh : p.natDegree < Fintype.card R := by exact_mod_cast hpdeg
      exact hh.trans_le (by simpa using hR)
  have he : ceval z.val (fun i : Fin r => (p.coeff i.val).re) = F z := by
    rw [ceval_apply, ← heval z, Polynomial.eval_eq_sum_range' hpN,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => p.coeff i * z.val ^ i)]
    simp only [hcoeff]
  rw [rootCoordinates_apply, he]
  by_cases h : z.val.im < 0 <;> simp [h, F]

private theorem moment_quad {r : ℕ} (l : Multiset ℂ) (H : Matrix (Fin r) (Fin r) ℝ)
    (hH : ∀ i j, H i j = (l.map fun z => z ^ (i.val + j.val)).sum.re)
    (v : Fin r → ℝ) :
    quad H v = ∑ z : l.toFinset, (l.count z.val : ℝ) * ((ceval z.val v)^2).re := by
  classical
  have hm (i j : Fin r) : H i j =
      ∑ z : l.toFinset, (l.count z.val : ℝ) * (z.val ^ (i.val + j.val)).re := by
    rw [hH, Finset.sum_multiset_map_count, Complex.re_sum, ← Finset.sum_attach l.toFinset]
    apply Finset.sum_congr rfl
    intro z _
    rw [nsmul_eq_mul]
    simp
  have hv (z : ℂ) : ((ceval z v)^2).re =
      ∑ j : Fin r, ∑ i : Fin r, v i * (z ^ (i.val + j.val)).re * v j := by
    rw [ceval_apply, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_add, Complex.mul_re, Complex.mul_im]
    ring
  rw [quad, Matrix.dot_mulVec_eq_sum_sum]
  simp_rw [hm, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    intro j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [hv, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private def rootWeight {R : Finset ℂ} (m : R → ℕ) (z : R) : ℝ :=
  if z.val.im = 0 then m z else if z.val.im < 0 then -2 * (m z : ℝ) else 2 * (m z : ℝ)

private theorem root_quad {r : ℕ} (R : Finset ℂ)
    (C : R ≃ R) (hC : ∀ z, (C z).val = Complex.conjAe z.val)
    (m : R → ℕ) (hm : ∀ z, m (C z) = m z) (v : Fin r → ℝ) :
    (∑ z : R, (m z : ℝ) * ((ceval z.val v)^2).re) =
      ∑ z : R, rootWeight m z * rootCoordinates R v z ^ 2 := by
  let f (z : R) := (m z : ℝ) * ((ceval z.val v)^2).re
  let g (z : R) := rootWeight m z * rootCoordinates R v z ^ 2
  have h (z : R) : f z + f (C z) = g z + g (C z) := by
    have hCim : (C z).val.im = -z.val.im := by rw [hC]; exact Complex.conj_im _
    have he : ceval (C z).val v = Complex.conjAe (ceval z.val v) := by rw [hC, ceval_conj]
    simp only [f, g, rootWeight, rootCoordinates_apply, hm, hCim, he, pow_two,
      Complex.mul_re, Complex.conjAe_coe, Complex.conj_re, Complex.conj_im]
    rcases lt_trichotomy z.val.im 0 with hz | hz | hz
    · have hh : 0 < -z.val.im := by linarith
      simp [hz, hz.ne, hh.ne', not_lt.mpr hh.le]
      ring
    · have hzero : (ceval z.val v).im = 0 := by
        have hh : C z = z := Subtype.ext ((hC z).trans (Complex.conj_eq_iff_im.mpr hz))
        rw [hh] at he
        exact Complex.conj_eq_iff_im.mp he.symm
      simp [hz, hzero]
    · have hh : -z.val.im < 0 := by linarith
      simp [hz.ne', not_lt.mpr hz.le, hh, hh.ne]
      ring
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset R)) rfl (fun z _ => h z)
  simp only [Finset.sum_add_distrib, C.sum_comp] at hs
  change (∑ z, f z) = ∑ z, g z
  linarith

private theorem root_weight_counts {R : Finset ℂ} (C : R ≃ R)
    (hc : ∀ z, (C z).val.im = -z.val.im) (m : R → ℕ) (hm : ∀ z, 0 < m z) :
    Fintype.card {z // rootWeight m z < 0} < Fintype.card {z // 0 < rootWeight m z} ↔
      ∃ z : R, z.val.im = 0 := by
  have hs (z : R) : (0 < rootWeight m z ↔ 0 ≤ z.val.im) ∧
      (rootWeight m z < 0 ↔ z.val.im < 0) := by
    have h : 0 < (m z : ℝ) := by exact_mod_cast hm z
    rcases lt_trichotomy z.val.im 0 with hz | hz | hz
    · simp [rootWeight, hz, hz.ne, not_le.mpr hz, hm z, show -2 * (m z : ℝ) < 0 by linarith,
        show ¬ 0 < -2 * (m z : ℝ) by linarith]
    · simp [rootWeight, hz, h, not_lt.mpr h.le]
    · simp [rootWeight, hz.le, hz.ne', not_lt.mpr hz.le, show 0 < 2 * (m z : ℝ) by linarith,
        show ¬ 2 * (m z : ℝ) < 0 by linarith]
  have hpos := Fintype.card_congr (Equiv.subtypeEquivRight (fun z => (hs z).1))
  have hneg := Fintype.card_congr (Equiv.subtypeEquivRight (fun z => (hs z).2))
  rw [hneg, hpos]
  have he := Fintype.card_congr (Equiv.subtypeEquiv C (p := fun z : R => z.val.im < 0)
    (q := fun z : R => 0 < z.val.im) (fun z => by rw [hc]; exact neg_pos.symm))
  rw [he]
  let j : {z : R // 0 < z.val.im} → {z : R // 0 ≤ z.val.im} :=
    fun z => ⟨z.val, z.property.le⟩
  have hj : Function.Injective j := fun a b hab => Subtype.ext (congrArg (fun z : {z : R // 0 ≤ z.val.im} => z.val) hab)
  constructor
  · intro hl
    by_contra! hn
    have hsurj : Function.Surjective j := by
      intro z
      exact ⟨⟨z.val, lt_of_le_of_ne z.property (Ne.symm (hn z.val))⟩, Subtype.ext rfl⟩
    exact (not_lt_of_ge (Fintype.card_le_of_surjective _ hsurj)) hl
  · rintro ⟨z, hz⟩
    apply Fintype.card_lt_of_injective_not_surjective j hj
    intro h
    obtain ⟨a, ha⟩ := h ⟨z, hz.ge⟩
    have he : a.val = z := congrArg (fun z : {z : R // 0 ≤ z.val.im} => z.val) ha
    have hp := a.property
    rw [he, hz] at hp
    exact (lt_irrefl _ hp)

private theorem root_sign_test (q : Polynomial ℝ) (hq : q ≠ 0) (r : ℕ)
    (hr : q.natDegree ≤ r) (H : Matrix (Fin r) (Fin r) ℝ)
    (hH : ∀ i j, H i j =
      (((q.map Complex.ofRealHom).roots.map fun z => z ^ (i.val + j.val)).sum).re) :
    (∃ t : ℝ, q.eval t = 0) ↔
      (H.charpoly.comp (-Polynomial.X)).signVariations < H.charpoly.signVariations := by
  classical
  let Q := q.map Complex.ofRealHom
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).2 hq
  let R := Q.roots.toFinset
  let m (z : R) := Q.roots.count z.val
  have hR : R.card ≤ r :=
    (Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots_map_le_natDegree q |>.trans hr)
  have hconj : Q.map Complex.conjAe.toRingHom = Q := by
    ext i
    simp [Q, Polynomial.coeff_map]
  have hcount (z : ℂ) : Q.roots.count (Complex.conjAe z) = Q.roots.count z := by
    simp only [Polynomial.count_roots]
    have he := Polynomial.eq_rootMultiplicity_map (p := Q) Complex.conjAe.injective z
    change Q.rootMultiplicity z = (Q.map Complex.conjAe.toRingHom).rootMultiplicity
      (Complex.conjAe z) at he
    rw [hconj] at he
    exact he.symm
  have hc (z : ℂ) (hz : z ∈ R) : Complex.conjAe z ∈ R := by
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount, Multiset.count_pos]
    exact Multiset.mem_toFinset.mp hz
  let C : R ≃ R := Function.Involutive.toPerm (fun z : R => ⟨Complex.conjAe z.val, hc _ z.property⟩)
    (fun z => Subtype.ext (by simp))
  have hC (z : R) : (C z).val = Complex.conjAe z.val := rfl
  have hm (z : R) : 0 < m z := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.property)
  have hs : H.IsHermitian := by
    ext i j
    change H j i = H i j
    rw [hH, hH, Nat.add_comm j.val i.val]
  obtain ⟨a, ha, hqa⟩ := spectral_model H hs
  have hqb (v : Fin r → ℝ) : quad H v =
      ∑ z : R, rootWeight m z * rootCoordinates R v z ^ 2 :=
    (moment_quad Q.roots H hH v).trans (root_quad R C hC m (fun z => hcount z.val) v)
  have hi := weighted_inertia a (rootCoordinates R) ha (rootCoordinates_surj R hR hc)
    hs.eigenvalues (rootWeight m) (fun v => (hqa v).symm.trans (hqb v))
  obtain ⟨hp, hn⟩ := variations_exact H.charpoly H.charpoly_monic.ne_zero (by
    simp [hs.roots_charpoly_eq_eigenvalues, Matrix.charpoly_natDegree_eq_dim])
  have hcp (p : Fin r → Prop) [DecidablePred p] :
      ((Finset.univ : Finset (Fin r)).val.countP p) = Fintype.card {i // p i} := by
    rw [Fintype.card_subtype, Multiset.countP_eq_card_filter]
    rfl
  have hcp' (p : ℝ → Prop) [DecidablePred p] :
      H.charpoly.roots.countP p = Fintype.card {i // p (hs.eigenvalues i)} := by
    rw [hs.roots_charpoly_eq_eigenvalues, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    exact hcp _
  rw [show H.charpoly.comp (-Polynomial.X) = flip H.charpoly from rfl, hp, hn,
    hcp', hcp', hi.1, hi.2, root_weight_counts C (fun z => Complex.conj_im z.val) m hm]
  constructor
  · rintro ⟨t, ht⟩
    have he : Q.eval (t : ℂ) = 0 := by
      change (q.map Complex.ofRealHom).eval (Complex.ofRealHom t) = 0
      rw [Polynomial.eval_map_apply, ht, map_zero]
    exact ⟨⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr he)⟩, rfl⟩
  · rintro ⟨z, hz⟩
    have he := (Polynomial.mem_roots hQ).mp (Multiset.mem_toFinset.mp z.property)
    have hzr : ((z.val.re : ℝ) : ℂ) = z.val :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)
    rw [← hzr] at he
    change (q.map Complex.ofRealHom).eval (Complex.ofRealHom z.val.re) = 0 at he
    rw [Polynomial.eval_map_apply, map_eq_zero_iff _ Complex.ofRealHom.injective] at he
    exact ⟨z.val.re, he⟩

private theorem fiber_sign_test {n : ℕ} (g : Polynomial (P n)) (x : Fin n → ℝ)
    (r : ℕ) (hr : (fiber x g).natDegree = r) (h0 : fiber x g ≠ 0) (hp : 0 < r) :
    (∃ t : ℝ, (fiber x g).eval t = 0) ↔
      (((matrixOf g r).map (MvPolynomial.eval x)).charpoly.comp
        (-Polynomial.X)).signVariations <
      ((matrixOf g r).map (MvPolynomial.eval x)).charpoly.signVariations := by
  let q := (fiber x g).integralNormalization
  have hq : q.Monic := Polynomial.monic_integralNormalization h0
  have hd : q.natDegree = r := by simpa [q] using hr
  have hc : ∀ j, MvPolynomial.eval x (bcoeff g r j) =
      if j ≤ r then q.coeff (r-j) else 0 := by
    intro j
    by_cases h : j = 0
    · subst j
      simp [bcoeff, ← hd, hq.coeff_natDegree]
    unfold bcoeff
    rw [if_neg h]
    split
    · rename_i hj
      have hne : r - j ≠ (fiber x g).natDegree := by omega
      have hrj : r - 1 - (r - j) = j - 1 := by omega
      change MvPolynomial.eval x ((g.coeff (r-j)) * (g.coeff r) ^ (j-1)) =
        (fiber x g).integralNormalization.coeff (r-j)
      rw [Polynomial.integralNormalization_coeff_ne_natDegree hne, Polynomial.leadingCoeff, hr, hrj]
      simp [fiber]
    · simp
  have hh : ∀ i j : Fin r, ((matrixOf g r).map (MvPolynomial.eval x)) i j =
      (((q.map Complex.ofRealHom).roots.map fun z => z ^ (i.val+j.val)).sum).re := by
    intro i j
    change MvPolynomial.eval x (moments r (bcoeff g r) _) = _
    rw [moments_map, show MvPolynomial.eval x ∘ bcoeff g r =
      (fun j => if j ≤ r then q.coeff (r-j) else 0) from funext hc]
    rw [← moments_roots q hq r hd]
    simp
  rw [← root_sign_test q hq.ne_zero r hd.le _ hh]
  let c := (fiber x g).leadingCoeff
  have hc₀ : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
  have he (t : ℝ) : q.eval (c*t) = c ^ (r-1) * (fiber x g).eval t := by
    simpa [q, c, hr] using (Polynomial.integralNormalization_eval₂_leadingCoeff_mul
      (p := fiber x g) (by omega) (RingHom.id ℝ) t)
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨c*t, by simp [he, ht]⟩
  · rintro ⟨t, ht⟩
    refine ⟨c⁻¹ * t, ?_⟩
    have hh := he (c⁻¹ * t)
    rw [← mul_assoc, mul_inv_cancel₀ hc₀, one_mul, ht] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hc₀)

private def tests {n : ℕ} (D : ℕ) (g : Polynomial (P n)) :
    Fin (D+1) ⊕ (Σ r : Fin (D+1), Fin (r.val+1)) → P n
  | .inl j => g.coeff j.val
  | .inr ⟨r, j⟩ => (matrixOf g r.val).charpoly.coeff j.val

private theorem same_sign_root {n D : ℕ} (g : Polynomial (P n)) (hg : g.natDegree ≤ D)
    (x y : Fin n → ℝ)
    (h : ∀ i, SignType.sign (MvPolynomial.eval x (tests D g i)) =
      SignType.sign (MvPolynomial.eval y (tests D g i))) :
    (∃ t : ℝ, (fiber x g).eval t = 0) ↔ (∃ t : ℝ, (fiber y g).eval t = 0) := by
  have hx : (fiber x g).natDegree ≤ D := (Polynomial.natDegree_map_le).trans hg
  have hy : (fiber y g).natDegree ≤ D := (Polynomial.natDegree_map_le).trans hg
  have hs (i : ℕ) : SignType.sign ((fiber x g).coeff i) =
      SignType.sign ((fiber y g).coeff i) := by
    by_cases hi : i ≤ D
    · simpa [fiber, tests] using h (.inl ⟨i, by omega⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (fiber x g).natDegree < i),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (fiber y g).natDegree < i)]
  have hsup : (fiber x g).support = (fiber y g).support := by
    ext i
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, ← sign_ne_zero, hs i, sign_ne_zero]
  have hdeg : (fiber x g).natDegree = (fiber y g).natDegree := by
    simp only [Polynomial.natDegree, Polynomial.degree, hsup]
  by_cases hzx : fiber x g = 0
  · have hzy : fiber y g = 0 := Polynomial.support_eq_empty.mp (by rw [← hsup, hzx]; simp)
    simp [hzx, hzy]
  have hzy : fiber y g ≠ 0 := by
    intro he
    apply hzx
    exact Polynomial.support_eq_empty.mp (by rw [hsup, he]; simp)
  let r := (fiber x g).natDegree
  change r = (fiber y g).natDegree at hdeg
  by_cases hzero : r = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hzero,
      Polynomial.eq_C_of_natDegree_eq_zero (hdeg.symm.trans hzero)]
    simp only [Polynomial.eval_C, exists_const]
    have hz := congrArg (fun z : SignType => z = 0) (hs 0)
    simpa only [sign_eq_zero_iff] using Iff.of_eq hz
  have hpos : 0 < r := Nat.pos_of_ne_zero hzero
  rw [fiber_sign_test g x r rfl hzx hpos, fiber_sign_test g y r hdeg.symm hzy hpos]
  let U := ((matrixOf g r).map (MvPolynomial.eval x)).charpoly
  let V := ((matrixOf g r).map (MvPolynomial.eval y)).charpoly
  have hUV (i : ℕ) : SignType.sign (U.coeff i) = SignType.sign (V.coeff i) := by
    by_cases hi : i ≤ r
    · simpa [U, V, Matrix.charpoly_map, tests] using h (.inr
        ⟨⟨r, Nat.lt_succ_of_le hx⟩, ⟨i, Nat.lt_succ_of_le hi⟩⟩)
    · have hu : U.natDegree = r := by simp [U, Matrix.charpoly_natDegree_eq_dim]
      have hv : V.natDegree = r := by simp [V, Matrix.charpoly_natDegree_eq_dim]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < i),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < i)]
  have hUV' (i : ℕ) : SignType.sign ((U.comp (-Polynomial.X)).coeff i) =
      SignType.sign ((V.comp (-Polynomial.X)).coeff i) := by
    simp only [comp_neg_coeff, sign_mul, hUV]
  change ((U.comp (-Polynomial.X)).signVariations < U.signVariations) ↔
    (V.comp (-Polynomial.X)).signVariations < V.signVariations
  rw [signVariations_congr _ _ hUV, signVariations_congr _ _ hUV']

private theorem projection {n d : ℕ} (G : MvPolynomial (Fin (n+1)) ℝ)
    (hG : G.totalDegree ≤ 2*d) :
    ∃ (k : ℕ) (p : Fin k → P n) (good : Finset (Fin k → SignType)),
      (∀ j, (p j).totalDegree ≤ 16 * d^3) ∧
      ∀ x : Fin n → ℝ,
      (∃ t : ℝ, MvPolynomial.eval (Fin.snoc x t) G = 0) ↔
        (fun j => SignType.sign (MvPolynomial.eval x (p j))) ∈ good := by
  classical
  let D := 2*d
  let g := univar G
  let I := Fin (D+1) ⊕ (Σ r : Fin (D+1), Fin (r.val+1))
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let p : Fin (Fintype.card I) → P n := tests D g ∘ e.symm
  let sig (x : Fin n → ℝ) (j : Fin (Fintype.card I)) :=
    SignType.sign (MvPolynomial.eval x (p j))
  let good := Finset.univ.filter (fun v => ∃ x, (∃ t, (fiber x g).eval t = 0) ∧ sig x = v)
  have hg (j : ℕ) : (g.coeff j).totalDegree ≤ D := (univar_coeff_degree G j).trans hG
  refine ⟨_, p, good, ?_, ?_⟩
  · intro j
    change (tests D g (e.symm j)).totalDegree ≤ _
    generalize e.symm j = i
    cases i with
    | inl k =>
      refine (hg _).trans ?_
      change 2*d ≤ _
      cases d with
      | zero => simp
      | succ d =>
        have h₁ : d+1 ≤ (d+1)^2 := by
          simpa [pow_two] using Nat.mul_le_mul_left (d+1) (show 1 ≤ d+1 by omega)
        have h₂ : (d+1)^2 ≤ (d+1)^3 := by
          simpa [pow_succ] using Nat.mul_le_mul_left ((d+1)^2) (show 1 ≤ d+1 by omega)
        omega
    | inr rj =>
      rcases rj with ⟨r, j⟩
      have hr : r.val ≤ D := by omega
      apply (charpoly_degree (B := D * (2*r.val)) _ ?_ _).trans
      · calc
          r.val * (D * (2*r.val)) ≤ D * (D * (2*D)) := by gcongr
          _ = 16 * d^3 := by dsimp [D]; ring
      · intro a b
        exact (moments_degree (bcoeff g r.val) (bcoeff_degree g hg _) _).trans
          (Nat.mul_le_mul_left _ (by omega))
  · intro x
    change _ ↔ sig x ∈ good
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    have hEval (t : ℝ) : MvPolynomial.eval (Fin.snoc x t) G = (fiber x g).eval t :=
      (eval_univar x t G).symm
    simp only [hEval]
    change (∃ t, (fiber x g).eval t = 0) ↔ _
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, he⟩
      apply (same_sign_root g ((univar_degree G).trans hG) y x ?_).mp hy
      intro i
      simpa [sig, p, Function.comp_apply] using congrFun he (e i)

end

end OMA389148

open OMA389148 in
theorem OMA.solution : type_of% @OMA.S_mo_389148.main := by
  classical
  intro n s d f hf
  let G := ∑ i, (f i)^2
  have hG : G.totalDegree ≤ 2*d := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
  obtain ⟨k,p,good,hd,h⟩ := projection G hG
  refine ⟨k,p,good,hd,fun x => ?_⟩
  rw [← h x]
  simp only [G, map_sum, map_pow]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by simp [ht]⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    have hnonneg (j : Fin s) : 0 ≤ MvPolynomial.eval (Fin.snoc x t) (f j) ^ 2 := sq_nonneg _
    have hb := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    rw [ht] at hb
    exact (sq_eq_zero_iff).mp (le_antisymm hb (hnonneg i))
