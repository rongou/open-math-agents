import OMAStatements.S_mo_60168

/- Crux: inserting a polynomial into a derivative sign table.

private theorem sign_table_insert {κ : Type} {P : Finset (Polynomial (MvPolynomial κ ℝ))}
    {p : Polynomial (MvPolynomial κ ℝ)} {x y : κ → ℝ}
    (h : SignTable (insert p.derivative P) x y)
    (hc : ∀ i, SignType.sign ((p.map (MvPolynomial.eval x)).coeff i) =
      SignType.sign ((p.map (MvPolynomial.eval y)).coeff i))
    (hr : ∀ t u, h.related t u → root_cut (insert p.derivative P) x t →
      SignType.sign (p.eval₂ (MvPolynomial.eval x) t) =
        SignType.sign (p.eval₂ (MvPolynomial.eval y) u)) :
    Nonempty (SignTable (insert p P) x y)
-/

open OMA.S_mo_60168
open Function Set Filter Topology
open scoped Manifold ContDiff

private theorem semialgebraic_substitution {ι κ : Type}
    (p : ι → MvPolynomial κ ℝ) {s : Set (ι → ℝ)} (hs : IsSemialgebraic ι s) :
    IsSemialgebraic κ ((fun z : κ → ℝ => fun i => (p i).eval z) ⁻¹' s) := by
  induction hs with
  | zero q =>
    convert IsSemialgebraic.zero (MvPolynomial.eval₂ MvPolynomial.C p q) using 1
    ext z
    exact Iff.of_eq (congrArg (· = 0) (MvPolynomial.eval_assoc p z q))
  | positive q =>
    convert IsSemialgebraic.positive (MvPolynomial.eval₂ MvPolynomial.C p q) using 1
    ext z
    exact Iff.of_eq (congrArg (0 < ·) (MvPolynomial.eval_assoc p z q))
  | compl _ ih => exact ih.compl
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

private theorem semialgebraic_biInter {κ ι : Type} (I : Finset ι) (t : ι → Set (κ → ℝ))
    (h : ∀ i ∈ I, IsSemialgebraic κ (t i)) : IsSemialgebraic κ (⋂ i ∈ I, t i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
    simpa using IsSemialgebraic.zero (0 : MvPolynomial κ ℝ)
  | insert i I hi ih =>
    rw [Finset.set_biInter_insert]
    exact (h i (Finset.mem_insert_self _ _)).inter
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem semialgebraic_iInter {κ ι : Type} [Fintype ι] {t : ι → Set (κ → ℝ)}
    (h : ∀ i, IsSemialgebraic κ (t i)) : IsSemialgebraic κ (⋂ i, t i) := by
  simpa using semialgebraic_biInter Finset.univ t (fun i _ => h i)

private theorem semialgebraic_iUnion {κ ι : Type} [Finite ι] {t : ι → Set (κ → ℝ)}
    (h : ∀ i, IsSemialgebraic κ (t i)) : IsSemialgebraic κ (⋃ i, t i) := by
  classical
  letI := Fintype.ofFinite ι
  simpa only [compl_iInter, compl_compl] using (semialgebraic_iInter (fun i => (h i).compl)).compl

private theorem eval_option_equiv {κ : Type} (p : MvPolynomial (Option κ) ℝ)
    (x : κ → ℝ) (t : ℝ) :
    ((MvPolynomial.optionEquivLeft ℝ κ) p).eval₂ (MvPolynomial.eval x) t =
      p.eval (Option.elim' t x) := by
  let φ := (Polynomial.eval₂RingHom (MvPolynomial.eval x) t).comp
    (MvPolynomial.optionEquivLeft ℝ κ).toRingHom
  have h : φ = MvPolynomial.eval (Option.elim' t x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ]
    · intro i
      cases i <;> simp [φ]
  exact DFunLike.congr_fun h p

private theorem finite_sign_support {κ : Type} {s : Set (κ → ℝ)} (h : IsSemialgebraic κ s) :
    ∃ P : Finset (MvPolynomial κ ℝ), ∀ x y : κ → ℝ,
      (∀ p ∈ P, SignType.sign (p.eval x) = SignType.sign (p.eval y)) → (x ∈ s ↔ y ∈ s) := by
  classical
  induction h with
  | zero p =>
    refine ⟨{p}, fun x y h => ?_⟩
    simpa only [mem_setOf_eq, sign_eq_zero_iff] using
      (congrArg (· = (0 : SignType)) (h p (Finset.mem_singleton_self p))).to_iff
  | positive p =>
    refine ⟨{p}, fun x y h => ?_⟩
    simpa only [mem_setOf_eq, sign_eq_one_iff] using
      (congrArg (· = (1 : SignType)) (h p (Finset.mem_singleton_self p))).to_iff
  | compl _ ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨P, fun x y h => not_congr (hP x y h)⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨P, hP⟩ := ih₁
    obtain ⟨Q, hQ⟩ := ih₂
    exact ⟨P ∪ Q, fun x y h => and_congr (hP x y fun p hp => h p (Finset.mem_union_left _ hp))
      (hQ x y fun p hp => h p (Finset.mem_union_right _ hp))⟩

private theorem semialgebraic_of_finite_sign_support {κ : Type} {s : Set (κ → ℝ)}
    (P : Finset (MvPolynomial κ ℝ)) (h : ∀ x y : κ → ℝ,
      (∀ p ∈ P, SignType.sign (p.eval x) = SignType.sign (p.eval y)) → (x ∈ s ↔ y ∈ s)) :
    IsSemialgebraic κ s := by
  classical
  let B (σ : P → SignType) := {x : κ → ℝ | ∀ p : P, SignType.sign (p.1.eval x) = σ p}
  have hsign (p : MvPolynomial κ ℝ) (e : SignType) :
      IsSemialgebraic κ {x | SignType.sign (p.eval x) = e} := by
    cases e with
    | zero => simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using IsSemialgebraic.zero p
    | pos => simpa only [SignType.pos_eq_one, sign_eq_one_iff] using IsSemialgebraic.positive p
    | neg =>
      simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, map_neg, neg_pos] using IsSemialgebraic.positive (-p)
  have hB (σ : P → SignType) : IsSemialgebraic κ (B σ) := by
    have he : B σ = ⋂ p : P, {x | SignType.sign (p.1.eval x) = σ p} := by ext x; simp [B]
    rw [he]
    exact semialgebraic_iInter (fun p => hsign p.1 (σ p))
  let Q := {σ : P → SignType // ∃ x ∈ s, x ∈ B σ}
  have hQ : s = ⋃ σ : Q, B σ := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨fun p => SignType.sign (p.1.eval x), x, hx, fun _ => rfl⟩,
        fun _ => rfl⟩
    · intro hx
      obtain ⟨⟨σ, y, hy, hy'⟩, hx'⟩ := mem_iUnion.mp hx
      exact (h x y fun p hp => (hx' ⟨p, hp⟩).trans (hy' ⟨p, hp⟩).symm).mpr hy
  rw [hQ]
  exact semialgebraic_iUnion (fun σ : Q => hB σ.1)

section
open Polynomial


private noncomputable def polynomial_truncate {R : Type*} [Semiring R] (p : Polynomial R)
    (n : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range (n + 1), monomial i (p.coeff i)

private theorem coeff_polynomial_truncate {R : Type*} [Semiring R] (p : Polynomial R) (n i : ℕ) :
    (polynomial_truncate p n).coeff i = if i ≤ n then p.coeff i else 0 := by
  classical
  simp only [polynomial_truncate, finset_sum_coeff, coeff_monomial]
  simp [Finset.sum_ite_eq', Nat.lt_succ_iff]

private theorem natDegree_polynomial_truncate_le {R : Type*} [Semiring R]
    (p : Polynomial R) (n : ℕ) : (polynomial_truncate p n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp [coeff_polynomial_truncate, not_le_of_gt hi]

private noncomputable def coefficient_tests {κ : Type}
    (P : Finset (Polynomial (MvPolynomial κ ℝ))) : Finset (MvPolynomial κ ℝ) := by
  classical
  exact P.biUnion fun p => (Finset.range (p.natDegree + 1)).image p.coeff

private theorem coefficient_sign_eq {κ : Type} {P : Finset (Polynomial (MvPolynomial κ ℝ))}
    {x y : κ → ℝ}
    (h : ∀ q ∈ coefficient_tests P, SignType.sign (q.eval x) = SignType.sign (q.eval y))
    {p : Polynomial (MvPolynomial κ ℝ)} (hp : p ∈ P) (i : ℕ) :
    SignType.sign ((p.map (MvPolynomial.eval x)).coeff i) =
      SignType.sign ((p.map (MvPolynomial.eval y)).coeff i) := by
  classical
  simp only [coeff_map]
  by_cases hi : i ≤ p.natDegree
  · exact h _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]
    simp

private theorem natDegree_eq_of_coeff_sign {p q : Polynomial ℝ}
    (h : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) :
    p.natDegree = q.natDegree := by
  have hz (i : ℕ) : p.coeff i = 0 ↔ q.coeff i = 0 := by
    exact sign_eq_zero_iff.symm.trans
      ((Iff.of_eq (congrArg (· = (0 : SignType)) (h i))).trans sign_eq_zero_iff)
  exact le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (hz i).mpr (coeff_eq_zero_of_natDegree_lt hi))
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (hz i).mp (coeff_eq_zero_of_natDegree_lt hi))

private theorem truncate_specialization {R : Type*} [Semiring R]
    (p : Polynomial R) (f : R →+* ℝ) (n : ℕ) (h : (p.map f).natDegree ≤ n) :
    (polynomial_truncate p n).map f = p.map f := by
  ext i
  by_cases hi : i ≤ n
  · simp [coeff_map, coeff_polynomial_truncate, hi]
  · have hzero := coeff_eq_zero_of_natDegree_lt (p := p.map f)
      (h.trans_lt (Nat.lt_of_not_ge hi))
    simp [coeff_polynomial_truncate, coeff_map, hi] at hzero ⊢
    exact hzero.symm

private theorem truncate_leading_sign {R : Type*} [Semiring R]
    (p : Polynomial R) (f : R →+* ℝ) {n : ℕ} (hn : (p.map f).natDegree = n)
    (hp : p.map f ≠ 0) :
    (polynomial_truncate p n).natDegree = n ∧
      f (polynomial_truncate p n).leadingCoeff = (p.map f).leadingCoeff := by
  have hcoeff : f (p.coeff n) = (p.map f).leadingCoeff := by
    rw [← coeff_map, ← hn, coeff_natDegree]
  have hne : p.coeff n ≠ 0 := by
    intro he
    rw [he, map_zero] at hcoeff
    exact hp (leadingCoeff_eq_zero.mp hcoeff.symm)
  have hlt : n ≤ (polynomial_truncate p n).natDegree := by
    refine le_natDegree_of_ne_zero ?_
    simpa [coeff_polynomial_truncate] using hne
  have hd := le_antisymm (natDegree_polynomial_truncate_le p n) hlt
  refine ⟨hd, ?_⟩
  rwa [← coeff_natDegree, hd, coeff_polynomial_truncate, if_pos le_rfl]

private noncomputable def root_sign_polynomial {R : Type*} [CommRing R]
    (p q : Polynomial R) : Polynomial R :=
  C q.leadingCoeff * q.cancelLeads p

private theorem natDegree_root_sign_polynomial_lt {R : Type*} [CommRing R]
    {p q : Polynomial R} (h : q.natDegree ≤ p.natDegree) (hp : 0 < p.natDegree) :
    (root_sign_polynomial p q).natDegree < p.natDegree :=
  (natDegree_C_mul_le _ _).trans_lt (natDegree_cancelLeads_lt_of_natDegree_le_natDegree h hp)

private theorem eval_root_sign_polynomial {R : Type*} [CommRing R]
    {p q : Polynomial R} (h : q.natDegree ≤ p.natDegree)
    (f : R →+* ℝ) (t : ℝ) (hqt : q.eval₂ f t = 0) (hq : f q.leadingCoeff ≠ 0) :
    SignType.sign ((root_sign_polynomial p q).eval₂ f t) = SignType.sign (p.eval₂ f t) := by
  have he : (root_sign_polynomial p q).eval₂ f t =
      (f q.leadingCoeff)^2 * p.eval₂ f t := by
    simp [root_sign_polynomial, cancelLeads, Nat.sub_eq_zero_of_le h, hqt]
    ring
  rw [he, sign_mul, sign_pos (sq_pos_of_ne_zero hq), one_mul]

open Function Set Filter Topology Polynomial
open scoped Manifold ContDiff

private def root_cut {κ : Type} (P : Finset (Polynomial (MvPolynomial κ ℝ)))
    (x : κ → ℝ) (t : ℝ) : Prop :=
  ∃ p ∈ P, p.map (MvPolynomial.eval x) ≠ 0 ∧ p.eval₂ (MvPolynomial.eval x) t = 0

private def ordered_match (t u a b : ℝ) : Prop :=
  (t < a ↔ u < b) ∧ (a < t ↔ b < u)

private theorem ordered_match_eq {t u a b : ℝ} (h : ordered_match t u a b) :
    t = a ↔ u = b := by
  have h₁ := not_congr h.1
  have h₂ := not_congr h.2
  rw [not_lt, not_lt] at h₁ h₂
  constructor
  · intro e
    subst t
    exact le_antisymm (h₂.mp le_rfl) (h₁.mp le_rfl)
  · intro e
    subst u
    exact le_antisymm (h₂.mpr le_rfl) (h₁.mpr le_rfl)

private structure SignTable {κ : Type} (P : Finset (Polynomial (MvPolynomial κ ℝ)))
    (x y : κ → ℝ) where
  related : ℝ → ℝ → Prop
  total_left : ∀ t, ∃ u, related t u
  total_right : ∀ u, ∃ t, related t u
  signs : ∀ t u, related t u → ∀ p ∈ P,
    SignType.sign (p.eval₂ (MvPolynomial.eval x) t) =
      SignType.sign (p.eval₂ (MvPolynomial.eval y) u)
  ordered : ∀ t u a b, related t u → related a b → root_cut P x a → ordered_match t u a b

private theorem finite_root_cut {κ : Type} (P : Finset (Polynomial (MvPolynomial κ ℝ)))
    (x : κ → ℝ) : {t : ℝ | root_cut P x t}.Finite := by
  classical
  let P' := P.filter fun p => p.map (MvPolynomial.eval x) ≠ 0
  have h : {t : ℝ | root_cut P x t} =
      ⋃ p ∈ P', {t | (p.map (MvPolynomial.eval x)).IsRoot t} := by
    ext t
    simp only [mem_setOf_eq, mem_iUnion, Finset.mem_filter, IsRoot.def, eval₂_eq_eval_map, root_cut, P']
    grind
  rw [h]
  exact P'.finite_toSet.biUnion fun p hp =>
    finite_setOfPred_isRoot (Finset.mem_filter.mp hp).2

private theorem SignTable.zero_iff {κ : Type} {P : Finset (Polynomial (MvPolynomial κ ℝ))}
    {x y : κ → ℝ} (h : SignTable P x y) {p : Polynomial (MvPolynomial κ ℝ)} (hp : p ∈ P) :
    p.map (MvPolynomial.eval x) = 0 ↔ p.map (MvPolynomial.eval y) = 0 := by
  constructor
  · intro h0
    apply Polynomial.funext
    intro u
    obtain ⟨t, htu⟩ := h.total_right u
    have hs := h.signs t u htu p hp
    rw [eval₂_eq_eval_map, eval₂_eq_eval_map, h0, eval_zero, sign_zero, eq_comm, sign_eq_zero_iff] at hs
    simpa only [eval_zero] using hs
  · intro h0
    apply Polynomial.funext
    intro t
    obtain ⟨u, htu⟩ := h.total_left t
    have hs := h.signs t u htu p hp
    rw [eval₂_eq_eval_map, eval₂_eq_eval_map, h0, eval_zero, sign_zero, sign_eq_zero_iff] at hs
    simpa only [eval_zero] using hs

private theorem SignTable.root_cut_iff {κ : Type} {P Q : Finset (Polynomial (MvPolynomial κ ℝ))}
    {x y : κ → ℝ} (h : SignTable P x y) (hQ : Q ⊆ P) {t u : ℝ} (htu : h.related t u) :
    root_cut Q x t ↔ root_cut Q y u := by
  have hp (p : Polynomial (MvPolynomial κ ℝ)) (hp : p ∈ Q) :
      p.eval₂ (MvPolynomial.eval x) t = 0 ↔ p.eval₂ (MvPolynomial.eval y) u = 0 := by
    exact sign_eq_zero_iff.symm.trans ((Iff.of_eq (congrArg (· = (0 : SignType))
      (h.signs t u htu p (hQ hp)))).trans sign_eq_zero_iff)
  constructor
  · rintro ⟨p, hpQ, hnz, hz⟩
    exact ⟨p, hpQ, fun h0 => hnz ((h.zero_iff (hQ hpQ)).mpr h0), (hp p hpQ).mp hz⟩
  · rintro ⟨p, hpQ, hnz, hz⟩
    exact ⟨p, hpQ, fun h0 => hnz ((h.zero_iff (hQ hpQ)).mp h0), (hp p hpQ).mpr hz⟩

private theorem sign_eq_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hz : ∀ z ∈ Icc a b, f z ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have hnot : ¬(f a ≤ 0 ∧ 0 ≤ f b) := by
    intro h
    obtain ⟨z, hz', he⟩ := intermediate_value_Icc hab hf h
    exact hz z hz' he
  have hnot' : ¬(f b ≤ 0 ∧ 0 ≤ f a) := by
    intro h
    obtain ⟨z, hz', he⟩ := intermediate_value_Icc' hab hf h
    exact hz z hz' he
  by_cases h : 0 < f a
  · have hb : 0 < f b := lt_of_not_ge (fun he => hnot' ⟨he, h.le⟩)
    rw [sign_pos h, sign_pos hb]
  · have ha : f a < 0 := lt_of_le_of_ne (le_of_not_gt h) (hz a ⟨le_rfl, hab⟩)
    have hb : f b < 0 := lt_of_not_ge (fun he => hnot ⟨ha.le, he⟩)
    rw [sign_neg ha, sign_neg hb]

private theorem signs_when_matching_cuts {κ : Type} {P Q : Finset (Polynomial (MvPolynomial κ ℝ))}
    {x y : κ → ℝ} (h : SignTable P x y) (hQ : Q ⊆ P) {t u : ℝ}
    (htu : ∀ a b, h.related a b → root_cut Q x a → ordered_match t u a b) :
    ∀ p ∈ Q, SignType.sign (p.eval₂ (MvPolynomial.eval x) t) =
      SignType.sign (p.eval₂ (MvPolynomial.eval y) u) := by
  intro p hp
  obtain ⟨v, hv⟩ := h.total_left t
  rw [h.signs _ _ hv _ (hQ hp)]
  let q := p.map (MvPolynomial.eval y)
  simp only [eval₂_eq_eval_map]
  change SignType.sign (q.eval v) = SignType.sign (q.eval u)
  by_cases hzero : q = 0
  · simp [hzero]
  have hbetween (z : ℝ) (hz : q.IsRoot z) : ordered_match v u z z := by
    have hcut : root_cut Q y z := ⟨p, hp, hzero, by rwa [eval₂_eq_eval_map]⟩
    obtain ⟨a, hza⟩ := h.total_right z
    have ha := (h.root_cut_iff hQ hza).mpr hcut
    have h₁ := h.ordered t v a z hv hza (show root_cut P x a from by
      obtain ⟨p', hp', h0, hr⟩ := ha
      exact ⟨p', hQ hp', h0, hr⟩)
    have h₂ := htu a z hza ha
    exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩
  have hle : ∀ a b : ℝ, a ≤ b → (∀ z, q.IsRoot z → ordered_match a b z z) →
      SignType.sign (q.eval a) = SignType.sign (q.eval b) := by
    intro a b hab hcuts
    rcases eq_or_lt_of_le hab with rfl | hab'
    · rfl
    apply sign_eq_on_Icc hab q.continuous.continuousOn
    intro z hz hz0
    have hh := hcuts z hz0
    rcases eq_or_lt_of_le hz.1 with rfl | hlt
    · exact (hh.2.not.mp (lt_irrefl a)) hab'
    · exact (not_lt_of_ge hz.2) (hh.1.mp hlt)
  rcases le_total v u with hle' | hle'
  · exact hle v u hle' hbetween
  · exact (hle u v hle' (fun z hz => ⟨(hbetween z hz).1.symm, (hbetween z hz).2.symm⟩)).symm

private def SignTable.restrict {κ : Type} {P Q : Finset (Polynomial (MvPolynomial κ ℝ))}
    {x y : κ → ℝ} (h : SignTable P x y) (hQ : Q ⊆ P) : SignTable Q x y where
  related t u := ∀ a b, h.related a b → root_cut Q x a → ordered_match t u a b
  total_left t := by
    obtain ⟨u, hu⟩ := h.total_left t
    refine ⟨u, fun a b hab ha => h.ordered _ _ _ _ hu hab ?_⟩
    obtain ⟨p, hp, h0, hr⟩ := ha
    exact ⟨p, hQ hp, h0, hr⟩
  total_right u := by
    obtain ⟨t, ht⟩ := h.total_right u
    refine ⟨t, fun a b hab ha => h.ordered _ _ _ _ ht hab ?_⟩
    obtain ⟨p, hp, h0, hr⟩ := ha
    exact ⟨p, hQ hp, h0, hr⟩
  signs _ _ := signs_when_matching_cuts h hQ
  ordered t u a b htu hab ha := by
    obtain ⟨b', hb'⟩ := h.total_left a
    have he : b' = b := (ordered_match_eq (hab a b' hb' ha)).mp rfl |>.symm
    exact he ▸ htu a b' hb' ha
open scoped Classical

private theorem exists_sign_between_mono {f g : ℝ → ℝ} {a b c d t : ℝ}
    (ht : t ∈ Ioo a b) (hcd : c < d)
    (hf : StrictMonoOn f (Icc a b)) (hg : StrictMonoOn g (Icc c d))
    (hg' : ContinuousOn g (Icc c d))
    (ha : SignType.sign (f a) = SignType.sign (g c))
    (hb : SignType.sign (f b) = SignType.sign (g d)) :
    ∃ u ∈ Ioo c d, SignType.sign (f t) = SignType.sign (g u) := by
  have hft₁ : f a < f t := hf ⟨le_rfl, (ht.1.trans ht.2).le⟩
    ⟨ht.1.le, ht.2.le⟩ ht.1
  have hft₂ : f t < f b := hf ⟨ht.1.le, ht.2.le⟩
    ⟨(ht.1.trans ht.2).le, le_rfl⟩ ht.2
  have hgcd : g c < g d := hg ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd
  have h₁ (h : f a < 0) : g c < 0 := by
    rwa [sign_neg h, eq_comm, sign_eq_neg_one_iff] at ha
  have h₂ (h : 0 < f b) : 0 < g d := by
    rwa [sign_pos h, eq_comm, sign_eq_one_iff] at hb
  suffices h : ∃ v ∈ Ioo (g c) (g d), SignType.sign (f t) = SignType.sign v by
    obtain ⟨v, hv, hs⟩ := h
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hcd.le hg' (Ioo_subset_Icc_self hv)
    exact ⟨u, ⟨lt_of_le_of_ne hu.1 (fun e => by subst u; exact lt_irrefl _ hv.1),
      lt_of_le_of_ne hu.2 (fun e => by subst u; exact lt_irrefl _ hv.2)⟩, hs⟩
  rcases lt_trichotomy (f t) 0 with hneg | hzero | hpos
  · have hc := h₁ (hft₁.trans hneg)
    let v := (g c + min 0 (g d)) / 2
    have hv : g c < min 0 (g d) := lt_min hc hgcd
    have hv' := min_le_right (0 : ℝ) (g d)
    have hv₀ : v < 0 := by dsimp [v]; linarith [min_le_left (0 : ℝ) (g d)]
    exact ⟨v, ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩,
      by rw [sign_neg hneg, sign_neg hv₀]⟩
  · have hc := h₁ (hzero ▸ hft₁)
    have hd := h₂ (hzero ▸ hft₂)
    exact ⟨0, ⟨hc, hd⟩, by rw [hzero]⟩
  · have hd := h₂ (hpos.trans hft₂)
    let v := (max 0 (g c) + g d) / 2
    have hv : max 0 (g c) < g d := max_lt hd hgcd
    have hv' := le_max_right (0 : ℝ) (g c)
    have hv₀ : 0 < v := by dsimp [v]; linarith [le_max_left (0 : ℝ) (g c)]
    exact ⟨v, ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩,
      by rw [sign_pos hpos, sign_pos hv₀]⟩

private theorem strictMonoOn_eval_Icc_of_derivative {p : Polynomial ℝ} {a b : ℝ}
    (h : ∀ t ∈ Ioo a b, 0 < p.derivative.eval t) :
    StrictMonoOn p.eval (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) p.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [p.deriv]
  exact h t ht

private theorem strictAntiOn_eval_Icc_of_derivative {p : Polynomial ℝ} {a b : ℝ}
    (h : ∀ t ∈ Ioo a b, p.derivative.eval t < 0) :
    StrictAntiOn p.eval (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) p.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [p.deriv]
  exact h t ht

private theorem exists_cut_neighbors {S : Set ℝ} (hS : S.Finite)
    {s l r : ℝ} (hls : l < s) (hsr : s < r) :
    ∃ a b : ℝ, (a = l ∨ a ∈ S) ∧ (b = r ∨ b ∈ S) ∧ a < s ∧ s < b ∧
      (∀ z ∈ S, z < s → z ≤ a) ∧ ∀ z ∈ S, s < z → b ≤ z := by
  classical
  let L := (insert l hS.toFinset).filter (· < s)
  let R := (insert r hS.toFinset).filter (s < ·)
  have hL : L.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hls⟩⟩
  have hR : R.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hsr⟩⟩
  have ha := Finset.mem_filter.mp (Finset.max'_mem L hL)
  have hb := Finset.mem_filter.mp (Finset.min'_mem R hR)
  refine ⟨L.max' hL, R.min' hR, ?_, ?_, ha.2, hb.2, ?_, ?_⟩
  · simpa only [Finset.mem_insert, Set.Finite.mem_toFinset] using ha.1
  · simpa only [Finset.mem_insert, Set.Finite.mem_toFinset] using hb.1
  · intro z hz hzs
    exact Finset.le_max' L z (Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (hS.mem_toFinset.mpr hz), hzs⟩)
  · intro z hz hsz
    exact Finset.min'_le R z (Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (hS.mem_toFinset.mpr hz), hsz⟩)

private theorem exists_sign_between_anti {f g : ℝ → ℝ} {a b c d t : ℝ}
    (ht : t ∈ Ioo a b) (hcd : c < d)
    (hf : StrictAntiOn f (Icc a b)) (hg : StrictAntiOn g (Icc c d))
    (hg' : ContinuousOn g (Icc c d))
    (ha : SignType.sign (f a) = SignType.sign (g c))
    (hb : SignType.sign (f b) = SignType.sign (g d)) :
    ∃ u ∈ Ioo c d, SignType.sign (f t) = SignType.sign (g u) := by
  obtain ⟨u, hu, he⟩ := exists_sign_between_mono ht hcd
    (f := fun z => -f z) (g := fun z => -g z)
    (fun x hx y hy hxy => neg_lt_neg (hf hx hy hxy))
    (fun x hx y hy hxy => neg_lt_neg (hg hx hy hxy))
    hg'.neg (by simpa only [Left.sign_neg] using congrArg Neg.neg ha)
    (by simpa only [Left.sign_neg] using congrArg Neg.neg hb)
  exact ⟨u, hu, by simpa only [Left.sign_neg, neg_inj] using he⟩

private theorem eval_sign_relative_to_root {p : Polynomial ℝ} {t a : ℝ}
    (ha : p.eval a = 0)
    (h : ∀ z ∈ Icc (min t a) (max t a), p.derivative.eval z ≠ 0) :
    (t < a → SignType.sign (p.eval t) = -SignType.sign (p.derivative.eval t)) ∧
    (a < t → SignType.sign (p.eval t) = SignType.sign (p.derivative.eval t)) := by
  have hs (z : ℝ) (hz : z ∈ Icc (min t a) (max t a)) :
      SignType.sign (p.derivative.eval z) = SignType.sign (p.derivative.eval t) := by
    rcases le_total z t with hzt | htz
    · exact sign_eq_on_Icc hzt p.derivative.continuous.continuousOn fun w hw =>
        h w ⟨hz.1.trans hw.1, hw.2.trans (le_max_left _ _)⟩
    · exact (sign_eq_on_Icc htz p.derivative.continuous.continuousOn fun w hw =>
        h w ⟨(min_le_left _ _).trans hw.1, hw.2.trans hz.2⟩).symm
  rcases (h t ⟨min_le_left _ _, le_max_left _ _⟩).lt_or_gt with hn | hp
  · have hn' (z) (hz : z ∈ Icc (min t a) (max t a)) : p.derivative.eval z < 0 := by
      apply sign_eq_neg_one_iff.mp
      rw [hs z hz, sign_neg hn]
    have hanti : StrictAntiOn p.eval (Icc (min t a) (max t a)) :=
      strictAntiOn_eval_Icc_of_derivative fun z hz => hn' z (Ioo_subset_Icc_self hz)
    constructor <;> intro hta
    · have hh := hanti ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hta
      dsimp only at hh
      rw [ha] at hh
      rw [sign_neg hn, sign_pos hh, neg_neg]
    · have hh := hanti ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hta
      dsimp only at hh
      rw [ha] at hh
      rw [sign_neg hn, sign_neg hh]
  · have hp' (z) (hz : z ∈ Icc (min t a) (max t a)) : 0 < p.derivative.eval z := by
      apply sign_eq_one_iff.mp
      rw [hs z hz, sign_pos hp]
    have hmono : StrictMonoOn p.eval (Icc (min t a) (max t a)) :=
      strictMonoOn_eval_Icc_of_derivative fun z hz => hp' z (Ioo_subset_Icc_self hz)
    constructor <;> intro hta
    · have hh := hmono ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hta
      dsimp only at hh
      rw [ha] at hh
      rw [sign_pos hp, sign_neg hh]
    · have hh := hmono ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hta
      dsimp only at hh
      rw [ha] at hh
      rw [sign_pos hp, sign_pos hh]

private def SignTable.flip {κ : Type} {Q : Finset (Polynomial (MvPolynomial κ ℝ))}
    {x y : κ → ℝ} (h : SignTable Q x y) : SignTable Q y x where
  related u t := h.related t u
  total_left := h.total_right
  total_right := h.total_left
  signs _ _ htu p hp := (h.signs _ _ htu p hp).symm
  ordered _ _ _ _ htu hab hb := by
    have hm := h.ordered _ _ _ _ htu hab ((h.root_cut_iff (fun _ hq => hq) hab).mpr hb)
    exact ⟨hm.1.symm, hm.2.symm⟩

private theorem eventual_sign_of_equivalent {l : Filter ℝ} {f g : ℝ → ℝ}
    {k : ℝ} (hk : k ≠ 0) (h : Asymptotics.IsEquivalent l f g)
    (hg : ∀ᶠ t in l, SignType.sign (g t) = SignType.sign k) :
    ∀ᶠ t in l, SignType.sign (f t) = SignType.sign k := by
  rcases hk.lt_or_gt with hn | hp
  · have hneg : ∀ᶠ t in l, g t < 0 := hg.mono fun t ht =>
      sign_eq_neg_one_iff.mp (ht.trans (sign_neg hn))
    exact (h.eventually_neg hneg).mono fun t ht => (sign_neg ht).trans (sign_neg hn).symm
  · have hpos : ∀ᶠ t in l, 0 < g t := hg.mono fun t ht =>
      sign_eq_one_iff.mp (ht.trans (sign_pos hp))
    exact (h.eventually_pos hpos).mono fun t ht => (sign_pos ht).trans (sign_pos hp).symm

private theorem eventual_eval_sign_atTop (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∀ᶠ t in atTop, SignType.sign (p.eval t) = SignType.sign p.leadingCoeff := by
  apply eventual_sign_of_equivalent (leadingCoeff_ne_zero.mpr hp) p.isEquivalent_atTop_lead
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [sign_mul, sign_pos (pow_pos ht _), mul_one]

private theorem eventual_eval_sign_atBot (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∀ᶠ t in atBot, SignType.sign (p.eval t) =
      SignType.sign p.leadingCoeff * (-1 : SignType) ^ p.natDegree := by
  rw [← sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0), ← sign_pow, ← sign_mul]
  apply eventual_sign_of_equivalent
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ (by norm_num)))
    p.isEquivalent_atBot_lead
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  have he : t = (-1) * (-t) := by ring
  rw [he, mul_pow, ← mul_assoc, sign_mul, sign_pos (pow_pos (neg_pos.mpr ht) _), mul_one]

private theorem exists_eval_sign_in_gap {f g : Polynomial ℝ} {a b c d t u : ℝ}
    (ht : t ∈ Ioo a b) (hu : u ∈ Ioo c d)
    (hf : ∀ z ∈ Ioo a b, f.derivative.eval z ≠ 0)
    (hg : ∀ z ∈ Ioo c d, g.derivative.eval z ≠ 0)
    (hm : SignType.sign (f.derivative.eval t) = SignType.sign (g.derivative.eval u))
    (ha : SignType.sign (f.eval a) = SignType.sign (g.eval c))
    (hb : SignType.sign (f.eval b) = SignType.sign (g.eval d)) :
    ∃ v ∈ Ioo c d, SignType.sign (f.eval t) = SignType.sign (g.eval v) := by
  have hs {p : Polynomial ℝ} {l r s z : ℝ} (hs : s ∈ Ioo l r) (hz : z ∈ Ioo l r)
      (h : ∀ w ∈ Ioo l r, p.eval w ≠ 0) : SignType.sign (p.eval z) = SignType.sign (p.eval s) := by
    rcases le_total z s with hzs | hsz
    · exact sign_eq_on_Icc hzs p.continuous.continuousOn fun w hw =>
        h w ⟨hz.1.trans_le hw.1, hw.2.trans_lt hs.2⟩
    · exact (sign_eq_on_Icc hsz p.continuous.continuousOn fun w hw =>
        h w ⟨hs.1.trans_le hw.1, hw.2.trans_lt hz.2⟩).symm
  have hf' (z : ℝ) (hz : z ∈ Ioo a b) := hs ht hz hf
  have hg' (z : ℝ) (hz : z ∈ Ioo c d) := (hs hu hz hg).trans hm.symm
  rcases (hf t ht).lt_or_gt with hn | hp
  · have hn' : SignType.sign (f.derivative.eval t) = -1 := sign_neg hn
    exact exists_sign_between_anti ht (hu.1.trans hu.2)
      (strictAntiOn_eval_Icc_of_derivative fun z hz => sign_eq_neg_one_iff.mp ((hf' z hz).trans hn'))
      (strictAntiOn_eval_Icc_of_derivative fun z hz => sign_eq_neg_one_iff.mp ((hg' z hz).trans hn'))
      g.continuous.continuousOn ha hb
  · have hp' : SignType.sign (f.derivative.eval t) = 1 := sign_pos hp
    exact exists_sign_between_mono ht (hu.1.trans hu.2)
      (strictMonoOn_eval_Icc_of_derivative fun z hz => sign_eq_one_iff.mp ((hf' z hz).trans hp'))
      (strictMonoOn_eval_Icc_of_derivative fun z hz => sign_eq_one_iff.mp ((hg' z hz).trans hp'))
      g.continuous.continuousOn ha hb

private theorem ordered_match_of_between {t u a b z w : ℝ}
    (ht : ordered_match t u z w) (ha : ordered_match a b z w)
    (hz : z ∈ Icc (min t a) (max t a)) : ordered_match t u a b := by
  by_cases h : t ≤ a
  · rw [min_eq_left h, max_eq_right h] at hz
    rcases hz.1.eq_or_lt with h₁ | h₁ <;> rcases hz.2.eq_or_lt with h₂ | h₂
    · have hu : u = w := (ordered_match_eq ht).mp h₁
      have hb : b = w := (ordered_match_eq ha).mp h₂.symm
      simp [ordered_match, h₁.trans h₂, hu.trans hb.symm]
    · have hu : u = w := (ordered_match_eq ht).mp h₁
      exact ⟨iff_of_true (h₁ ▸ h₂) (hu ▸ ha.2.mp h₂),
        iff_of_false (not_lt_of_ge h) (not_lt_of_ge (hu ▸ (ha.2.mp h₂).le))⟩
    · have hb : b = w := (ordered_match_eq ha).mp h₂.symm
      exact ⟨iff_of_true (h₂ ▸ h₁) (hb.symm ▸ ht.1.mp h₁),
        iff_of_false (not_lt_of_ge h) (not_lt_of_ge (hb.symm ▸ (ht.1.mp h₁).le))⟩
    · have hub := (ht.1.mp h₁).trans (ha.2.mp h₂)
      exact ⟨iff_of_true (h₁.trans h₂) hub,
        iff_of_false (not_lt_of_ge h) (not_lt_of_ge hub.le)⟩
  · have h' : a ≤ t := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h'] at hz
    have hzu : w ≤ u := not_lt.mp ((not_congr ht.1).mp (not_lt_of_ge hz.2))
    have hbz : b ≤ w := not_lt.mp ((not_congr ha.2).mp (not_lt_of_ge hz.1))
    have hbu : b < u := by
      rcases hz.1.eq_or_lt with h₁ | h₁
      · exact hbz.trans_lt (ht.2.mp (h₁.symm ▸ lt_of_not_ge h))
      · exact (ha.1.mp h₁).trans_le hzu
    exact ⟨iff_of_false (fun he => h he.le) (not_lt_of_ge hbu.le),
      iff_of_true (lt_of_not_ge h) hbu⟩

private theorem eval_sign_eq_mul_derivative {p : Polynomial ℝ} {t a : ℝ}
    (ha : p.eval a = 0)
    (h : ∀ z ∈ Icc (min t a) (max t a), p.derivative.eval z ≠ 0) :
    SignType.sign (p.eval t) = SignType.sign (t - a) * SignType.sign (p.derivative.eval t) := by
  rcases lt_trichotomy t a with hta | rfl | hat
  · rw [(eval_sign_relative_to_root ha h).1 hta, sign_neg (sub_neg.mpr hta)]
    cases SignType.sign (p.derivative.eval t) <;> rfl
  · simp [ha]
  · rw [(eval_sign_relative_to_root ha h).2 hat, sign_pos (sub_pos.mpr hat), one_mul]

private theorem exists_insert_match_left {κ : Type} {P : Finset (Polynomial (MvPolynomial κ ℝ))}
    {p : Polynomial (MvPolynomial κ ℝ)} {x y : κ → ℝ}
    (h : SignTable (insert p.derivative P) x y)
    (hd : (p.map (MvPolynomial.eval x)).natDegree = (p.map (MvPolynomial.eval y)).natDegree)
    (hl : SignType.sign (p.map (MvPolynomial.eval x)).leadingCoeff =
      SignType.sign (p.map (MvPolynomial.eval y)).leadingCoeff)
    (hn : ∀ t u, h.related t u → root_cut (insert p.derivative P) x t →
      SignType.sign (p.eval₂ (MvPolynomial.eval x) t) = SignType.sign (p.eval₂ (MvPolynomial.eval y) u))
    (t : ℝ) : ∃ v,
      (∀ z w, h.related z w → root_cut (insert p.derivative P) x z → ordered_match t v z w) ∧
      SignType.sign (p.eval₂ (MvPolynomial.eval x) t) = SignType.sign (p.eval₂ (MvPolynomial.eval y) v) := by
  let Q := insert p.derivative P
  let f := p.map (MvPolynomial.eval x)
  let g := p.map (MvPolynomial.eval y)
  change f.natDegree = g.natDegree at hd
  change SignType.sign f.leadingCoeff = SignType.sign g.leadingCoeff at hl
  simp only [eval₂_eq_eval_map] at hn ⊢
  change ∃ v, (∀ z w, h.related z w → root_cut Q x z → ordered_match t v z w) ∧
    SignType.sign (f.eval t) = SignType.sign (g.eval v)
  obtain ⟨u, hu⟩ := h.total_left t
  by_cases hf : f.natDegree = 0
  · have hg : g.natDegree = 0 := hd.symm.trans hf
    refine ⟨u, fun z w hzw hz => h.ordered t u z w hu hzw hz, ?_⟩
    have hconst {k : Polynomial ℝ} (hk : k.natDegree = 0) (z : ℝ) :
        k.eval z = k.leadingCoeff := by
      rw [← coeff_natDegree, hk]
      nth_rw 1 [eq_C_of_natDegree_eq_zero hk]
      rw [eval_C]
    simpa only [hconst hf, hconst hg] using hl
  by_cases ht : root_cut Q x t
  · exact ⟨u, fun z w hzw hz => h.ordered t u z w hu hzw hz, hn t u hu ht⟩
  have hg : g.natDegree ≠ 0 := fun e => hf (hd.trans e)
  have hfd : f.derivative ≠ 0 := fun e => hf ((congrArg natDegree (eq_C_of_derivative_eq_zero e)).trans (natDegree_C _))
  have hgd : g.derivative ≠ 0 := fun e => hg ((congrArg natDegree (eq_C_of_derivative_eq_zero e)).trans (natDegree_C _))
  have hfx : p.derivative.map (MvPolynomial.eval x) = f.derivative := by simp [f, derivative_map]
  have hgy : p.derivative.map (MvPolynomial.eval y) = g.derivative := by simp [g, derivative_map]
  have hdcutx {z} (hz : ¬root_cut Q x z) : f.derivative.eval z ≠ 0 := by
    intro he
    apply hz
    exact ⟨p.derivative, Finset.mem_insert_self _ _, hfx ▸ hfd, by simpa only [eval₂_eq_eval_map, hfx]⟩
  have hdcuty {z} (hz : ¬root_cut Q y z) : g.derivative.eval z ≠ 0 := by
    intro he
    apply hz
    exact ⟨p.derivative, Finset.mem_insert_self _ _, hgy ▸ hgd, by simpa only [eval₂_eq_eval_map, hgy]⟩
  have hs : SignType.sign (f.derivative.eval t) = SignType.sign (g.derivative.eval u) := by
    simpa only [eval₂_eq_eval_map, hfx, hgy] using
      h.signs t u hu p.derivative (Finset.mem_insert_self _ _)
  obtain ⟨xl, hxl⟩ := (finite_root_cut Q x).bddBelow
  obtain ⟨xr, hxr⟩ := (finite_root_cut Q x).bddAbove
  obtain ⟨l, hl₁, hl₂⟩ := ((eventually_lt_atBot (min t xl)).and
    (eventual_eval_sign_atBot f (fun e => hf (by simp [e])))).exists
  obtain ⟨r, hr₁, hr₂⟩ := ((eventually_gt_atTop (max t xr)).and
    (eventual_eval_sign_atTop f (fun e => hf (by simp [e])))).exists
  obtain ⟨l', hl₁', hl₂'⟩ := ((eventually_lt_atBot u).and
    (eventual_eval_sign_atBot g (fun e => hg (by simp [e])))).exists
  obtain ⟨r', hr₁', hr₂'⟩ := ((eventually_gt_atTop u).and
    (eventual_eval_sign_atTop g (fun e => hg (by simp [e])))).exists
  obtain ⟨a, b, ha, hb, hat, htb, hleft, hright⟩ := exists_cut_neighbors (finite_root_cut Q x)
    (hl₁.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt hr₁)
  obtain ⟨c, hcu, hac, hc⟩ : ∃ c, c < u ∧
      SignType.sign (f.eval a) = SignType.sign (g.eval c) ∧
      (∀ z w, h.related z w → root_cut Q x z → z < t → w ≤ c) := by
    rcases ha with rfl | ha
    · refine ⟨l', hl₁', ?_, ?_⟩
      · rw [hl₂, hl₂', hd, hl]
      · intro z w hzw hz hzt
        exact (not_lt_of_ge ((hxl hz).trans (hleft z hz hzt))) (hl₁.trans_le (min_le_right _ _)) |>.elim
    · obtain ⟨c, hac⟩ := h.total_left a
      refine ⟨c, (h.ordered t u a c hu hac ha).2.mp hat, hn a c hac ha, ?_⟩
      intro z w hzw hz hzt
      exact (not_lt.mp ((h.ordered z w a c hzw hac ha).2.not.mp (not_lt_of_ge (hleft z hz hzt))))
  obtain ⟨d, hud, hbd, hd'⟩ : ∃ d, u < d ∧
      SignType.sign (f.eval b) = SignType.sign (g.eval d) ∧
      (∀ z w, h.related z w → root_cut Q x z → t < z → d ≤ w) := by
    rcases hb with rfl | hb
    · refine ⟨r', hr₁', by rw [hr₂, hr₂', hl], ?_⟩
      intro z w hzw hz htz
      exact (not_lt_of_ge ((hright z hz htz).trans (hxr hz))) ((le_max_right _ _).trans_lt hr₁) |>.elim
    · obtain ⟨d, hbd⟩ := h.total_left b
      refine ⟨d, (h.ordered t u b d hu hbd hb).1.mp htb, hn b d hbd hb, ?_⟩
      intro z w hzw hz htz
      exact (not_lt.mp ((h.ordered z w b d hzw hbd hb).1.not.mp (not_lt_of_ge (hright z hz htz))))
  have hm (v : ℝ) (hv : v ∈ Ioo c d) (z w : ℝ) (hzw : h.related z w)
      (hz : root_cut Q x z) : ordered_match t v z w := by
    rcases lt_trichotomy z t with hzt | rfl | htz
    · have hwv := (hc z w hzw hz hzt).trans_lt hv.1
      exact ⟨iff_of_false hzt.not_gt hwv.not_gt, iff_of_true hzt hwv⟩
    · exact (ht hz).elim
    · have hvw := hv.2.trans_le (hd' z w hzw hz htz)
      exact ⟨iff_of_true htz hvw, iff_of_false htz.not_gt hvw.not_gt⟩
  have hfa z (hz : z ∈ Ioo a b) : f.derivative.eval z ≠ 0 := by
    apply hdcutx
    intro hz'
    rcases lt_trichotomy z t with hzt | rfl | htz
    · exact hz.1.not_ge (hleft z hz' hzt)
    · exact ht hz'
    · exact hz.2.not_ge (hright z hz' htz)
  have hgb w (hw : w ∈ Ioo c d) : g.derivative.eval w ≠ 0 := by
    apply hdcuty
    intro hw'
    obtain ⟨z, hzw⟩ := h.total_right w
    have hz := (h.root_cut_iff (fun _ hq => hq) hzw).mpr hw'
    exact ht (((ordered_match_eq (hm w hw z w hzw hz)).mpr rfl) ▸ hz)
  obtain ⟨v, hv, he⟩ := exists_eval_sign_in_gap ⟨hat, htb⟩ ⟨hcu, hud⟩ hfa hgb hs hac hbd
  exact ⟨v, hm v hv, he⟩

private theorem sign_table_insert {κ : Type} {P : Finset (Polynomial (MvPolynomial κ ℝ))}
    {p : Polynomial (MvPolynomial κ ℝ)} {x y : κ → ℝ}
    (h : SignTable (insert p.derivative P) x y)
    (hc : ∀ i, SignType.sign ((p.map (MvPolynomial.eval x)).coeff i) =
      SignType.sign ((p.map (MvPolynomial.eval y)).coeff i))
    (hr : ∀ t u, h.related t u → root_cut (insert p.derivative P) x t →
      SignType.sign (p.eval₂ (MvPolynomial.eval x) t) =
        SignType.sign (p.eval₂ (MvPolynomial.eval y) u)) :
    Nonempty (SignTable (insert p P) x y) := by
  let Q := insert p.derivative P
  let f := p.map (MvPolynomial.eval x)
  let g := p.map (MvPolynomial.eval y)
  have hd : f.natDegree = g.natDegree := natDegree_eq_of_coeff_sign hc
  have hl : SignType.sign f.leadingCoeff = SignType.sign g.leadingCoeff := by
    rw [← coeff_natDegree, ← coeff_natDegree, ← hd]
    exact hc _
  have hf_of_hg (hg : g = 0) : f = 0 := by
    ext i
    have hs : SignType.sign (f.coeff i) = SignType.sign (g.coeff i) := hc i
    rw [hg, coeff_zero, sign_zero, sign_eq_zero_iff] at hs
    simpa using hs
  let old := h.restrict (show Q ⊆ Q from fun _ hp => hp)
  let R (t u : ℝ) := old.related t u ∧
    SignType.sign (p.eval₂ (MvPolynomial.eval x) t) = SignType.sign (p.eval₂ (MvPolynomial.eval y) u)
  refine ⟨{ related := R, total_left := ?_, total_right := ?_, signs := ?_, ordered := ?_ }⟩
  · exact exists_insert_match_left h hd hl hr
  · intro u
    have hr' v t (hvt : h.flip.related v t) (hv : root_cut Q y v) :
        SignType.sign (p.eval₂ (MvPolynomial.eval y) v) =
          SignType.sign (p.eval₂ (MvPolynomial.eval x) t) :=
      (hr t v hvt ((h.root_cut_iff (fun _ hp => hp) hvt).mpr hv)).symm
    obtain ⟨t, hm, hs⟩ := exists_insert_match_left h.flip hd.symm hl.symm hr' u
    refine ⟨t, ?_, hs.symm⟩
    intro a b hab ha
    have hb := (h.root_cut_iff (fun _ hp => hp) hab).mp ha
    exact ⟨(hm b a hab hb).1.symm, (hm b a hab hb).2.symm⟩
  · intro t u htu q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact htu.2
    · exact old.signs t u htu.1 q (Finset.mem_insert_of_mem hq)
  · intro t u a b htu hab ha
    obtain ⟨q, hq, hqnz, hqa⟩ := ha
    rcases Finset.mem_insert.mp hq with hqp | hq
    · subst q
      have ha₀ : f.eval a = 0 := by simpa only [eval₂_eq_eval_map] using hqa
      have hab' : SignType.sign (f.eval a) = SignType.sign (g.eval b) := by
        simpa only [eval₂_eq_eval_map] using hab.2
      have hb₀ : g.eval b = 0 := by
        rw [ha₀, sign_zero, eq_comm, sign_eq_zero_iff] at hab'
        exact hab'
      by_contra! horder
      have derivative_ne_zero {k : Polynomial ℝ} {z : ℝ}
          (hk : k ≠ 0) (hz : k.eval z = 0) : k.derivative ≠ 0 := by
        intro he
        have hC := eq_C_of_derivative_eq_zero he
        have hc₀ : k.coeff 0 = 0 := by nth_rw 1 [hC] at hz; simpa only [eval_C] using hz
        exact hk (by rw [hC, hc₀, C_0])
      have hfd := derivative_ne_zero hqnz ha₀
      have hgd := derivative_ne_zero (fun he => hqnz (hf_of_hg he)) hb₀
      have hfx : p.derivative.map (MvPolynomial.eval x) = f.derivative := by simp [f, derivative_map]
      have hgy : p.derivative.map (MvPolynomial.eval y) = g.derivative := by simp [g, derivative_map]
      have hfn z (hz : z ∈ Icc (min t a) (max t a)) : f.derivative.eval z ≠ 0 := by
        intro he
        have hz' : root_cut Q x z :=
          ⟨p.derivative, Finset.mem_insert_self _ _, hfx ▸ hfd, by simpa only [eval₂_eq_eval_map, hfx]⟩
        obtain ⟨w, hzw⟩ := h.total_left z
        exact horder (ordered_match_of_between (htu.1 z w hzw hz') (hab.1 z w hzw hz') hz)
      have hgn w (hw : w ∈ Icc (min u b) (max u b)) : g.derivative.eval w ≠ 0 := by
        intro he
        have hw' : root_cut Q y w :=
          ⟨p.derivative, Finset.mem_insert_self _ _, hgy ▸ hgd, by simpa only [eval₂_eq_eval_map, hgy]⟩
        obtain ⟨z, hzw⟩ := h.total_right w
        have hz := (h.root_cut_iff (fun _ hp => hp) hzw).mpr hw'
        have ht' := htu.1 z w hzw hz
        have ha' := hab.1 z w hzw hz
        have he' := ordered_match_of_between ⟨ht'.1.symm, ht'.2.symm⟩ ⟨ha'.1.symm, ha'.2.symm⟩ hw
        exact horder ⟨he'.1.symm, he'.2.symm⟩
      have hs : SignType.sign (f.derivative.eval t) = SignType.sign (g.derivative.eval u) := by
        simpa only [eval₂_eq_eval_map, hfx, hgy] using
          old.signs t u htu.1 p.derivative (Finset.mem_insert_self _ _)
      have he : SignType.sign (f.eval t) = SignType.sign (g.eval u) := by
        simpa only [eval₂_eq_eval_map] using htu.2
      rw [eval_sign_eq_mul_derivative ha₀ hfn, eval_sign_eq_mul_derivative hb₀ hgn, ← hs] at he
      have hne := hfn t ⟨min_le_left _ _, le_max_left _ _⟩
      have hsign := mul_right_cancel₀ (fun H => hne (sign_eq_zero_iff.mp H)) he
      apply horder
      constructor
      · simpa only [sign_eq_neg_one_iff, sub_neg] using
          Iff.of_eq (congrArg (· = (-1 : SignType)) hsign)
      · simpa only [sign_eq_one_iff, sub_pos] using
          Iff.of_eq (congrArg (· = (1 : SignType)) hsign)
    · exact old.ordered t u a b htu.1 hab.1 ⟨q, Finset.mem_insert_of_mem hq, hqnz, hqa⟩

private theorem sign_table_tests_step {κ : Type} {P A : Finset (Polynomial (MvPolynomial κ ℝ))}
    {p : Polynomial (MvPolynomial κ ℝ)} (hp : 0 < p.natDegree)
    (hP : ∀ q ∈ P, q.natDegree ≤ p.natDegree)
    (hA : A = (insert p.derivative P).biUnion (fun q =>
      (Finset.range (q.natDegree + 1)).image (fun i => root_sign_polynomial p (polynomial_truncate q i))))
    {x y : κ → ℝ} (h : SignTable ((insert p.derivative P) ∪ A) x y)
    (hc : ∀ q ∈ coefficient_tests (insert p (insert p.derivative P)),
      SignType.sign (q.eval x) = SignType.sign (q.eval y)) :
    Nonempty (SignTable (insert p P) x y) := by
  classical
  let Q := insert p.derivative P
  let hQ : Q ⊆ Q ∪ A := Finset.subset_union_left
  let h' := h.restrict hQ
  apply sign_table_insert h' (coefficient_sign_eq hc (Finset.mem_insert_self _ _))
  intro t u htu ht
  obtain ⟨v, hv⟩ := h.total_left t
  have hvu : v = u := ((ordered_match_eq (htu t v hv ht)).mp rfl).symm
  subst u
  obtain ⟨q, hq, hqnz, hqt⟩ := ht
  let X := MvPolynomial.eval x
  let Y := MvPolynomial.eval y
  have hqny : q.map Y ≠ 0 := fun h0 => hqnz ((h.zero_iff (hQ hq)).mpr h0)
  have hqy : q.eval₂ Y v = 0 := by
    have hs := h.signs t v hv q (hQ hq)
    rw [hqt, sign_zero, eq_comm, sign_eq_zero_iff] at hs
    exact hs
  let n := (q.map X).natDegree
  have hn : n ≤ q.natDegree := natDegree_map_le
  have hny : (q.map Y).natDegree = n := (natDegree_eq_of_coeff_sign
    (coefficient_sign_eq hc (Finset.mem_insert_of_mem hq))).symm
  let q' := polynomial_truncate q n
  obtain ⟨hq'd, hq'l⟩ := truncate_leading_sign q X rfl hqnz
  obtain ⟨_, hq'ly⟩ := truncate_leading_sign q Y hny hqny
  have hq'X : q'.eval₂ X t = 0 := by
    rw [eval₂_eq_eval_map, truncate_specialization _ _ _ le_rfl]
    simpa only [eval₂_eq_eval_map] using hqt
  have hq'Y : q'.eval₂ Y v = 0 := by
    rw [eval₂_eq_eval_map, truncate_specialization _ _ _ hny.le]
    simpa only [eval₂_eq_eval_map] using hqy
  have hqd : q.natDegree ≤ p.natDegree := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (natDegree_derivative_lt hp.ne').le
    · exact hP q hq
  have hq'le : q'.natDegree ≤ p.natDegree := hq'd.trans_le (hn.trans hqd)
  have ha : root_sign_polynomial p q' ∈ A := by
    rw [hA]
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩
  have he := h.signs t v hv _ (Finset.mem_union_right _ ha)
  have hq'lX : X q'.leadingCoeff ≠ 0 := by
    rw [hq'l]
    exact leadingCoeff_ne_zero.mpr hqnz
  have hq'lY : Y q'.leadingCoeff ≠ 0 := by
    rw [hq'ly]
    exact leadingCoeff_ne_zero.mpr hqny
  rwa [eval_root_sign_polynomial hq'le X t hq'X hq'lX,
    eval_root_sign_polynomial hq'le Y v hq'Y hq'lY] at he

private theorem finite_sign_table_tests_bound {κ : Type} (d : ℕ) :
    ∀ P : Finset (Polynomial (MvPolynomial κ ℝ)), (∀ p ∈ P, p.natDegree ≤ d) →
      ∃ T : Finset (MvPolynomial κ ℝ), ∀ x y : κ → ℝ,
        (∀ q ∈ T, SignType.sign (q.eval x) = SignType.sign (q.eval y)) →
        Nonempty (SignTable P x y) := by
  classical
  induction d with
  | zero =>
    intro P hP
    refine ⟨coefficient_tests P, fun x y hxy => ?_⟩
    have hconst (p : Polynomial (MvPolynomial κ ℝ)) (hp : p ∈ P) :
        p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hP p hp))
    refine ⟨⟨fun _ _ => True, fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩, ?_, ?_⟩⟩
    · intro t u _ p hp
      have hh := coefficient_sign_eq hxy hp 0
      rw [hconst p hp] at hh ⊢
      simpa only [eval₂_C, map_C, coeff_C_zero] using hh
    · rintro t u a b _ _ ⟨p, hp, h0, hr⟩
      rw [hconst p hp, eval₂_C] at hr
      exact (h0 (by rw [hconst p hp, map_C, hr, C_0])).elim
  | succ d ih =>
    have hcount (n : ℕ) : ∀ P : Finset (Polynomial (MvPolynomial κ ℝ)),
        (∀ p ∈ P, p.natDegree ≤ d + 1) →
        (P.filter (fun p => p.natDegree = d + 1)).card ≤ n →
        ∃ T : Finset (MvPolynomial κ ℝ), ∀ x y : κ → ℝ,
          (∀ q ∈ T, SignType.sign (q.eval x) = SignType.sign (q.eval y)) →
          Nonempty (SignTable P x y) := by
      induction n with
      | zero =>
        intro P hP h
        apply ih P
        intro p hp
        have hh : P.filter (fun p => p.natDegree = d + 1) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
        have hn : p.natDegree ≠ d + 1 := fun e => by
          have hm : p ∈ P.filter (fun q => q.natDegree = d + 1) :=
            Finset.mem_filter.mpr ⟨hp, e⟩
          rw [hh] at hm
          exact Finset.notMem_empty p hm
        exact Nat.lt_succ_iff.mp (lt_of_le_of_ne (hP p hp) hn)
      | succ n ih' =>
        intro P hP hcount
        by_cases hne : (P.filter fun p => p.natDegree = d + 1).Nonempty
        · obtain ⟨p, hpm⟩ := hne
          obtain ⟨hp, hpd⟩ := Finset.mem_filter.mp hpm
          let P' := P.erase p
          let Q := insert p.derivative P'
          let A := Q.biUnion (fun q =>
            (Finset.range (q.natDegree + 1)).image
              (fun i => root_sign_polynomial p (polynomial_truncate q i)))
          have hpd' : 0 < p.natDegree := by omega
          have hp' (q) (hq : q ∈ P') : q.natDegree ≤ p.natDegree := by
            rw [hpd]
            exact hP q (Finset.mem_of_mem_erase hq)
          have hQ (q) (hq : q ∈ Q) : q.natDegree ≤ p.natDegree := by
            rcases Finset.mem_insert.mp hq with rfl | h
            · exact (natDegree_derivative_lt hpd'.ne').le
            · exact hp' q h
          have hA (q) (hq : q ∈ A) : q.natDegree < p.natDegree := by
            obtain ⟨r, hr, hi⟩ := Finset.mem_biUnion.mp hq
            obtain ⟨i, hi_range, he⟩ := Finset.mem_image.mp hi
            have hn : i ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range)
            rw [← he]
            exact natDegree_root_sign_polynomial_lt
              ((natDegree_polynomial_truncate_le _ _).trans (hn.trans (hQ r hr))) hpd'
          have hbound (q) (hq : q ∈ Q ∪ A) : q.natDegree ≤ d + 1 := by
            rw [← hpd]
            exact (Finset.mem_union.mp hq).elim (hQ q) (fun h => (hA q h).le)
          have hfilter : ((Q ∪ A).filter fun p => p.natDegree = d + 1) =
              (P.filter fun p => p.natDegree = d + 1).erase p := by
            ext q
            have hd : p.derivative.natDegree ≠ d + 1 := by
              rw [← hpd]
              exact (natDegree_derivative_lt hpd'.ne').ne
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Q, P']
            constructor
            · rintro ⟨(rfl | h) | h, hh⟩
              · exact (hd hh).elim
              · exact ⟨h.1, h.2, hh⟩
              · exact ((hA q h).ne (hh.trans hpd.symm)).elim
            · rintro ⟨hne, hm, hd⟩
              exact ⟨Or.inl (Or.inr ⟨hne, hm⟩), hd⟩
          have hcount' : ((Q ∪ A).filter fun p => p.natDegree = d + 1).card ≤ n := by
            rw [hfilter, Finset.card_erase_of_mem hpm]
            omega
          obtain ⟨T, hT⟩ := ih' (Q ∪ A) hbound hcount'
          let U := coefficient_tests (insert p Q)
          refine ⟨T ∪ U, fun x y hxy => ?_⟩
          obtain ⟨hxy'⟩ := hT x y (fun q hq => hxy q (Finset.mem_union_left _ hq))
          rw [← Finset.insert_erase hp]
          exact sign_table_tests_step hpd' hp' rfl hxy'
            (fun q hq => hxy q (Finset.mem_union_right _ hq))
        · apply ih P
          intro p hp
          have hn : p.natDegree ≠ d + 1 := fun e => hne ⟨p, Finset.mem_filter.mpr ⟨hp, e⟩⟩
          exact Nat.lt_succ_iff.mp (lt_of_le_of_ne (hP p hp) hn)
    intro P hP
    exact hcount _ P hP le_rfl

private theorem univariate_sign_finite_tests {κ : Type}
    (P : Finset (Polynomial (MvPolynomial κ ℝ))) :
    ∃ T : Finset (MvPolynomial κ ℝ), ∀ x y : κ → ℝ,
      (∀ q ∈ T, SignType.sign (q.eval x) = SignType.sign (q.eval y)) →
      ∀ t : ℝ, ∃ u : ℝ, ∀ p ∈ P,
        SignType.sign (p.eval₂ (MvPolynomial.eval x) t) =
          SignType.sign (p.eval₂ (MvPolynomial.eval y) u) := by
  obtain ⟨T, hT⟩ := finite_sign_table_tests_bound (P.sup Polynomial.natDegree) P
    (fun _ hp => Finset.le_sup hp)
  refine ⟨T, fun x y hxy t => ?_⟩
  obtain ⟨h⟩ := hT x y hxy
  obtain ⟨u, hu⟩ := h.total_left t
  exact ⟨u, h.signs t u hu⟩

end

private theorem semialgebraic_option_projection {κ : Type} {s : Set (Option κ → ℝ)}
    (h : IsSemialgebraic (Option κ) s) :
    IsSemialgebraic κ ((fun z : Option κ → ℝ => z ∘ some) '' s) := by
  classical
  obtain ⟨P, hP⟩ := finite_sign_support h
  let Φ := MvPolynomial.optionEquivLeft ℝ κ
  obtain ⟨T, hT⟩ := univariate_sign_finite_tests (P.image Φ)
  apply semialgebraic_of_finite_sign_support T
  have htrans (x y : κ → ℝ)
      (hxy : ∀ q ∈ T, SignType.sign (q.eval x) = SignType.sign (q.eval y))
      (hx : x ∈ (fun z : Option κ → ℝ => z ∘ some) '' s) :
      y ∈ (fun z : Option κ → ℝ => z ∘ some) '' s := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨u, hu⟩ := hT (z ∘ some) y hxy (z none)
    refine ⟨Option.elim' u y, ?_, rfl⟩
    apply (hP z (Option.elim' u y) ?_).mp hz
    intro p hp
    have hh := hu (Φ p) (Finset.mem_image_of_mem Φ hp)
    change SignType.sign ((Φ p).eval₂ (MvPolynomial.eval (z ∘ some)) (z none)) =
      SignType.sign ((Φ p).eval₂ (MvPolynomial.eval y) u) at hh
    dsimp only [Φ] at hh
    rw [eval_option_equiv, eval_option_equiv] at hh
    have he : Option.elim' (z none) (z ∘ some) = z := by funext i; cases i <;> rfl
    rwa [he] at hh
  exact fun x y hxy => ⟨htrans x y hxy, htrans y x fun p hp => (hxy p hp).symm⟩

private theorem semialgebraic_fin_projection {κ : Type} (n : ℕ)
    {s : Set ((Fin n ⊕ κ) → ℝ)} (h : IsSemialgebraic (Fin n ⊕ κ) s) :
    IsSemialgebraic κ ((fun z : Fin n ⊕ κ → ℝ => z ∘ Sum.inr) '' s) := by
  induction n with
  | zero =>
    let lift : (κ → ℝ) → Fin 0 ⊕ κ → ℝ := fun z => Sum.elim Fin.elim0 z
    have he : (fun z : Fin 0 ⊕ κ → ℝ => z ∘ Sum.inr) '' s = lift ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h : lift (z ∘ Sum.inr) = z := by
          funext i
          rcases i with i | i
          · exact Fin.elim0 i
          · rfl
        exact h ▸ hz
      · intro hx
        exact ⟨lift x, hx, rfl⟩
    rw [he]
    let π : Fin 0 ⊕ κ → κ := Sum.elim Fin.elim0 id
    have hπ : (fun z : κ → ℝ => z ∘ π) = lift := by
      funext z i
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    rw [← hπ]
    change IsSemialgebraic κ ((fun z i => z (π i)) ⁻¹' s)
    simpa only [Function.comp_apply, MvPolynomial.eval_X] using semialgebraic_substitution (MvPolynomial.X ∘ π) h
  | succ n ih =>
    let π : Fin (n + 1) ⊕ κ → Option (Fin n ⊕ κ) :=
      Sum.elim (Fin.cases none (fun i => some (.inl i))) (fun j => some (.inr j))
    let t := (fun z : Option (Fin n ⊕ κ) → ℝ => z ∘ π) ⁻¹' s
    have ht : IsSemialgebraic (Option (Fin n ⊕ κ)) t := by
      change IsSemialgebraic _ ((fun z i => z (π i)) ⁻¹' s)
      simpa only [Function.comp_apply, MvPolynomial.eval_X] using semialgebraic_substitution (MvPolynomial.X ∘ π) h
    have hh := ih (semialgebraic_option_projection ht)
    convert hh using 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      let w : Option (Fin n ⊕ κ) → ℝ :=
        Option.elim' (v (.inl 0)) (Sum.elim (fun i => v (.inl i.succ)) (fun j => v (.inr j)))
      have hw : w ∘ π = v := by
        funext i
        rcases i with i | j
        · refine Fin.cases ?_ (fun a => ?_) i <;> simp [π, w, Function.comp_apply]
        · rfl
      exact ⟨w ∘ some, ⟨w, by change w ∘ π ∈ s; rwa [hw], rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w ∘ π, hw, rfl⟩

private theorem semialgebraic_projection {ι κ : Type} [Finite ι] [Finite κ]
    {s : Set ((ι ⊕ κ) → ℝ)} (h : IsSemialgebraic (ι ⊕ κ) s) :
    IsSemialgebraic κ ((fun z : (ι ⊕ κ) → ℝ => z ∘ Sum.inr) '' s) := by
  classical
  letI := Fintype.ofFinite ι
  let π := (Fintype.equivFin ι).sumCongr (Equiv.refl κ)
  let t := (fun z : Fin (Fintype.card ι) ⊕ κ → ℝ => z ∘ π) ⁻¹' s
  have ht : IsSemialgebraic _ t := by
    change IsSemialgebraic _ ((fun z i => z (π i)) ⁻¹' s)
    simpa only [Function.comp_apply, MvPolynomial.eval_X] using semialgebraic_substitution (MvPolynomial.X ∘ π) h
  have hh := semialgebraic_fin_projection _ ht
  convert hh using 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have he : (z ∘ π.symm) ∘ π = z := by funext i; simp
    exact ⟨z ∘ π.symm, by change (z ∘ π.symm) ∘ π ∈ s; rwa [he], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ∘ π, hz, rfl⟩

private theorem semialgebraic_orbit_image {a b : ℕ} {G M : Type*} [Group G]
    [MulAction G M] (eG : G → RealCoords a) (eM : M → RealCoords b)
    (heM : Injective eM) (h : IsSemialgebraic _ (actionGraph eG eM)) (x : M) :
    IsSemialgebraic _ (eM '' MulAction.orbit G x) := by
  let lift : ((Fin a ⊕ Fin b) → ℝ) → ((Fin a ⊕ Fin b) ⊕ Fin b) → ℝ :=
    fun z => Sum.elim (Sum.elim (z ∘ Sum.inl) (eM x)) (z ∘ Sum.inr)
  have hs : IsSemialgebraic _ (lift ⁻¹' actionGraph eG eM) := by
    let p : ((Fin a ⊕ Fin b) ⊕ Fin b) → MvPolynomial (Fin a ⊕ Fin b) ℝ :=
      Sum.elim (Sum.elim (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.C ∘ eM x))
        (MvPolynomial.X ∘ Sum.inr)
    convert semialgebraic_substitution p h using 1
    have : lift = fun z i => (p i).eval z := by
      funext z i
      rcases i with (i | i) | i <;> simp [p, lift, Function.comp_def]
    rw [this]
  convert semialgebraic_projection hs using 1
  ext y
  constructor
  · rintro ⟨_, ⟨q, rfl, rfl⟩, rfl⟩
    exact ⟨Sum.elim (eG q) (eM (q • x)), ⟨(q, x), rfl⟩, rfl⟩
  · rintro ⟨z, ⟨⟨q, w⟩, hw⟩, rfl⟩
    have hwx : w = x :=
      heM (funext fun i => congrFun hw (Sum.inl (Sum.inr i)))
    subst w
    exact ⟨q • x, ⟨q, rfl⟩, funext fun i => congrFun hw (Sum.inr i)⟩

private theorem dense_locally_constant_membership {X : Type*} [TopologicalSpace X]
    {s : Set X} (h : IsOpen s ∨ IsClosed s) :
    ∃ u : Set X, IsOpen u ∧ Dense u ∧ ∀ x ∈ u, s ∈ 𝓝 x ∨ sᶜ ∈ 𝓝 x := by
  refine ⟨(frontier s)ᶜ, isClosed_frontier.isOpen_compl, ?_, ?_⟩
  · apply interior_eq_empty_iff_dense_compl.mp
    rcases h with hs | hs
    · rw [← frontier_compl]
      exact interior_frontier hs.isClosed_compl
    · exact interior_frontier hs
  · simp only [compl_frontier_eq_union_interior, mem_union, mem_interior_iff_mem_nhds,
      imp_self, implies_true]

private theorem semialgebraic_locally_constant_membership {ι : Type} {X : Type*}
    [TopologicalSpace X] {f : X → (ι → ℝ)} (hf : Continuous f)
    {s : Set (ι → ℝ)} (hs : IsSemialgebraic ι s) :
    ∃ u : Set X, IsOpen u ∧ Dense u ∧
      ∀ x ∈ u, (f ⁻¹' s) ∈ 𝓝 x ∨ (f ⁻¹' s)ᶜ ∈ 𝓝 x := by
  induction hs with
  | zero p =>
    exact dense_locally_constant_membership
      (Or.inr (isClosed_eq (p.continuous_eval.comp hf) continuous_const))
  | positive p =>
    exact dense_locally_constant_membership
      (Or.inl (isOpen_lt continuous_const (p.continuous_eval.comp hf)))
  | compl _ ih =>
    obtain ⟨u, hu, hd, hu'⟩ := ih
    exact ⟨u, hu, hd, fun x hx => by simpa [preimage_compl, or_comm] using hu' x hx⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨u, hu, hd, hu'⟩ := ih₁
    obtain ⟨v, hv, he, hv'⟩ := ih₂
    refine ⟨u ∩ v, hu.inter hv, hd.inter_of_isOpen_left he hu, fun x hx => ?_⟩
    rcases hu' x hx.1 with ha | ha
    · rcases hv' x hx.2 with hb | hb
      · exact Or.inl (inter_mem ha hb)
      · exact Or.inr (mem_of_superset hb fun y hy hxy => hy hxy.2)
    · exact Or.inr (mem_of_superset ha fun y hy hxy => hy hxy.1)

private theorem semialgebraic_pullback_regular_point {ι : Type} {X : Type*}
    [TopologicalSpace X] {f : X → (ι → ℝ)} (hf : Continuous f)
    {s : Set X} {t : Set (ι → ℝ)} (h : IsSemialgebraic ι t)
    (ht : f ⁻¹' t = s) (hne : s.Nonempty) :
    ∃ (y : X) (U : Set X), y ∈ s ∧ y ∈ U ∧ IsOpen U ∧ U ∩ closure s ⊆ s := by
  obtain ⟨u, hu, hd, hdec⟩ :=
    semialgebraic_locally_constant_membership (hf.comp continuous_subtype_val
      : Continuous (fun z : closure s => f z)) h
  have hDense : Dense (Subtype.val ⁻¹' s : Set (closure s)) := by
    intro z
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    simpa only [mem_preimage, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.mpr subset_closure] using z.property
  obtain ⟨z, hzs, hzU⟩ := hDense.exists_mem_open hu (hd.nonempty_iff.mpr (by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, subset_closure hx⟩⟩))
  have hnhds : (Subtype.val ⁻¹' s : Set (closure s)) ∈ 𝓝 z := by
    have hh := hdec z hzU
    change (Subtype.val ⁻¹' (f ⁻¹' t) : Set (closure s)) ∈ 𝓝 z ∨
      (Subtype.val ⁻¹' (f ⁻¹' t) : Set (closure s))ᶜ ∈ 𝓝 z at hh
    rw [ht] at hh
    exact hh.resolve_right (fun hbad => mem_of_mem_nhds hbad hzs)
  obtain ⟨V, hV, ho, hzV⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp ho
  exact ⟨z, U, hzs, hzV, hU, fun x hx => hV (show (⟨x, hx.2⟩ : closure s) ∈
    Subtype.val ⁻¹' U from hx.1)⟩

private theorem orbit_image_smul {G M : Type*} [Group G] [MulAction G M] (g : G) (x : M) :
    (fun y : M => g • y) '' MulAction.orbit G x = MulAction.orbit G x := by
  ext y
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨g * h, mul_smul _ _ _⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(g⁻¹ * h) • x, ⟨g⁻¹ * h, rfl⟩, by simp [smul_smul]⟩

private theorem orbit_locallyClosed {G M : Type*} [Group G] [MulAction G M]
    [TopologicalSpace M] [ContinuousConstSMul G M] (x : M)
    (h : ∃ (y : M) (U : Set M), y ∈ MulAction.orbit G x ∧ y ∈ U ∧ IsOpen U ∧
      U ∩ closure (MulAction.orbit G x) ⊆ MulAction.orbit G x) :
    IsLocallyClosed (MulAction.orbit G x) := by
  obtain ⟨y, U, ⟨g, rfl⟩, hyU, hU, hsub⟩ := h
  apply ((isLocallyClosed_tfae (MulAction.orbit G x)).out 0 3).mpr
  rintro _ ⟨k, rfl⟩
  let e : M ≃ₜ M := Homeomorph.smul (k * g⁻¹)
  have he : e '' MulAction.orbit G x = MulAction.orbit G x := orbit_image_smul _ _
  have hec : e '' closure (MulAction.orbit G x) = closure (MulAction.orbit G x) := by
    rw [e.image_closure, he]
  refine ⟨e '' U, ⟨g • x, hyU, by simp [e, smul_smul]⟩, e.isOpenMap U hU, ?_⟩
  intro z hz
  rw [← hec, ← Set.image_inter e.injective] at hz
  rw [← he]
  exact image_mono hsub hz

open scoped Pointwise in
private theorem isOpenMap_transitive_orbit {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [MulAction G X] [ContinuousSMul G X] (x : X)
    (hsurj : Surjective fun k : G => k • x) : IsOpenMap (fun k : G => k • x) := by
  let f : G → X := fun k => k • x
  have hf : Continuous f := continuous_id.smul continuous_const
  have hbase : ∀ V : Set G, V ∈ 𝓝 (1 : G) → f '' V ∈ 𝓝 x := by
    intro V hV
    have hcont : Continuous fun p : G × G => p.1⁻¹ * p.2 :=
      continuous_fst.inv.mul continuous_snd
    have hn : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 ((1 : G), (1 : G)) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hn
    obtain ⟨K, hK, hKab, hKc⟩ := local_compact_nhds (inter_mem hA hB)
    obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
      (fun k : G => (show k • K ∈ 𝓝 k by simpa using hK))
    have hcover : ⋃ k ∈ T, f '' (k • K) = univ := by
      rw [← image_iUnion₂, hT]
      exact image_univ.trans hsurj.range_eq
    have hclosed (k : G) : IsClosed (f '' (k • K)) :=
      ((hKc.image (continuous_const_smul k)).image hf).isClosed
    have hint := dense_biUnion_interior_of_closed (fun k _ => hclosed k) hTc hcover
    haveI : Nonempty X := ⟨x⟩
    obtain ⟨y, hy⟩ := hint.nonempty
    simp only [mem_iUnion] at hy
    obtain ⟨k, _, hy⟩ := hy
    have hky := interior_subset hy
    rcases hky with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have htrans : (k * u)⁻¹ • (f '' (k • K)) ∈ 𝓝 x := by
      have hh := smul_mem_nhds_smul (k * u)⁻¹ (mem_interior_iff_mem_nhds.mp hy)
      change _ ∈ 𝓝 ((k * u)⁻¹ • ((k * u) • x)) at hh
      rwa [inv_smul_smul] at hh
    refine mem_of_superset htrans ?_
    rintro z ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    have huv : (u, v) ∈ A ×ˢ B := ⟨(hKab hu).1, (hKab hv).2⟩
    refine ⟨u⁻¹ * v, hAB huv, ?_⟩
    change (u⁻¹ * v) • x = (k * u)⁻¹ • ((k * v) • x)
    simp [smul_smul, mul_assoc]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨k, hk, rfl⟩
  let V : Set G := (fun v => k * v) ⁻¹' U
  have hV : V ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hk)
  have hn := smul_mem_nhds_smul k (hbase V hV)
  refine mem_of_superset hn ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨k * v, hv, mul_smul _ _ _⟩

private theorem isOpenMap_orbit {G M : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [MulAction G M] [ContinuousSMul G M] (x : M)
    (h : IsLocallyClosed (MulAction.orbit G x)) :
    IsOpenMap (fun k : G => (⟨k • x, MulAction.mem_orbit x k⟩ : MulAction.orbit G x)) := by
  letI : LocallyCompactSpace (MulAction.orbit G x) := h.locallyCompactSpace
  letI : ContinuousSMul G (MulAction.orbit G x) := ⟨
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have he : Surjective (fun k : G => k • (⟨x, MulAction.mem_orbit_self x⟩ : MulAction.orbit G x)) := by
    rintro ⟨_, ⟨k, rfl⟩⟩
    exact ⟨k, rfl⟩
  exact isOpenMap_transitive_orbit _ he

private structure OrbitSliceChart {d m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (RealCoords m) M] (s : Set M) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : (RealCoords d × F) ≃L[ℝ] RealCoords m) where
  ambient : OpenPartialHomeomorph M (RealCoords m)
  smooth : ambient ∈ IsManifold.maximalAtlas 𝓘(ℝ, RealCoords m) ∞ M
  mem_iff {y : M} : y ∈ ambient.source → (y ∈ s ↔ (L.symm (ambient y)).2 = 0)

namespace OrbitSliceChart

variable {d m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoords m) M]
    {s : Set M} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : (RealCoords d × F) ≃L[ℝ] RealCoords m} (c : OrbitSliceChart s L)

private theorem ambient_eq (y : s) (hy : (y : M) ∈ c.ambient.source) :
    L ((L.symm (c.ambient y)).1, 0) = c.ambient y := by
  rw [← (c.mem_iff hy).mp y.property]
  exact L.apply_symm_apply _

private noncomputable def coords [Nonempty s] : OpenPartialHomeomorph s (RealCoords d) := by
  classical
  let i : RealCoords d → RealCoords m := fun u => L (u, 0)
  let inv : RealCoords d → s := fun u =>
    if hu : c.ambient.symm (i u) ∈ s then ⟨_, hu⟩ else Classical.choice ‹Nonempty s›
  have hinv (u) (hu : i u ∈ c.ambient.target) : (inv u : M) = c.ambient.symm (i u) := by
    have hsu := c.ambient.map_target hu
    have hm := (c.mem_iff hsu).mpr (by simp [i, c.ambient.right_inv hu])
    simp [inv, hm]
  have hi : Continuous i := L.continuous.comp (continuous_id.prodMk continuous_const)
  refine
    { toFun := fun y => (L.symm (c.ambient y)).1
      invFun := inv
      source := Subtype.val ⁻¹' c.ambient.source
      target := i ⁻¹' c.ambient.target
      map_source' := fun y hy => ?_
      map_target' := fun u hu => ?_
      left_inv' := fun y hy => ?_
      right_inv' := fun u hu => ?_
      open_source := c.ambient.open_source.preimage continuous_subtype_val
      open_target := c.ambient.open_target.preimage hi
      continuousOn_toFun :=
        (L.symm.continuous.fst.comp_continuousOn c.ambient.continuousOn).comp
          continuous_subtype_val.continuousOn (mapsTo_preimage _ _)
      continuousOn_invFun := ?_ }
  · change i ((L.symm (c.ambient y)).1) ∈ c.ambient.target
    rw [show i ((L.symm (c.ambient y)).1) = c.ambient y from c.ambient_eq y hy]
    exact c.ambient.map_source hy
  · change (inv u : M) ∈ c.ambient.source
    rw [hinv u hu]
    exact c.ambient.map_target hu
  · apply Subtype.ext
    have he : i ((L.symm (c.ambient y)).1) = c.ambient y := c.ambient_eq y hy
    change (inv ((L.symm (c.ambient y)).1) : M) = (y : M)
    have hi' : i ((L.symm (c.ambient y)).1) ∈ c.ambient.target := by
      rw [he]
      exact c.ambient.map_source hy
    rw [hinv _ hi', he, c.ambient.left_inv hy]
  · change (L.symm (c.ambient (inv u))).1 = u
    rw [hinv u hu, c.ambient.right_inv hu]
    simp [i]
  · apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (c.ambient.continuousOn_symm.comp hi.continuousOn (mapsTo_preimage _ _)).congr hinv

private theorem coords_symm_val [Nonempty s] {u : RealCoords d} (hu : u ∈ c.coords.target) :
    (c.coords.symm u : M) = c.ambient.symm (L (u, 0)) := by
  have hy := c.coords.map_target hu
  have he := c.ambient_eq (c.coords.symm u) hy
  change L (c.coords (c.coords.symm u), 0) = c.ambient (c.coords.symm u) at he
  rw [c.coords.right_inv hu] at he
  rw [he, c.ambient.left_inv hy]

private theorem coords_transition [Nonempty s] (c' : OrbitSliceChart s L) :
    ContDiffOn ℝ ∞ (c.coords.symm.trans c'.coords) (c.coords.symm.trans c'.coords).source := by
  let V := (c.coords.symm.trans c'.coords).source
  have hi : ContDiff ℝ ∞ (fun u : RealCoords d => L (u, 0)) :=
    L.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hπ : ContDiff ℝ ∞ (fun z : RealCoords m => (L.symm z).1) :=
    contDiff_fst.comp L.symm.contDiff
  have ha : MapsTo (fun u : RealCoords d => L (u, 0)) V c.ambient.target :=
    fun _ hu => hu.1
  have hb : MapsTo (fun u : RealCoords d => c.ambient.symm (L (u, 0))) V c'.ambient.source := by
    intro u hu
    change c.ambient.symm (L (u, 0)) ∈ c'.ambient.source
    rw [← c.coords_symm_val hu.1]
    exact hu.2
  have h : ContMDiffOn 𝓘(ℝ, RealCoords d) 𝓘(ℝ, RealCoords d) ∞
      (fun u => (L.symm (c'.ambient (c.ambient.symm (L (u, 0))))).1) V :=
    hπ.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas c'.smooth).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas c.smooth).comp hi.contMDiff.contMDiffOn ha) hb)
  exact h.contDiffOn.congr (fun u hu => by
    change (L.symm (c'.ambient (c.coords.symm u))).1 = _
    rw [c.coords_symm_val hu.1])

end OrbitSliceChart

private theorem smoothEmbedded_of_slice_charts {d m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (RealCoords m) M] {s : Set M} [Nonempty s] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : (RealCoords d × F) ≃L[ℝ] RealCoords m)
    (c : s → OrbitSliceChart s L) (hc : ∀ y : s, (y : M) ∈ (c y).ambient.source) :
    IsSmoothEmbeddedSubmanifold (m := m) s := by
  let charts : ChartedSpace (RealCoords d) s :=
    { atlas := range fun y => (c y).coords
      chartAt := fun y => (c y).coords
      mem_chart_source := hc
      chart_mem_atlas := fun y => mem_range_self y }
  letI := charts
  haveI : IsManifold 𝓘(ℝ, RealCoords d) ∞ s := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    simpa only [mfld_simps] using (c y).coords_transition (c z)
  refine ⟨d, charts, inferInstance, ?_⟩
  refine ⟨F, ‹NormedAddCommGroup F›, ‹NormedSpace ℝ F›, ?_⟩
  intro y
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts L (c y).coords (c y).ambient
    (hc y) (hc y) (IsManifold.chart_mem_maximalAtlas y) (c y).smooth subset_rfl
  intro u hu
  have hu' : u ∈ (c y).coords.target := by simpa only [mfld_simps] using hu
  have hh := (c y).coords_symm_val hu'
  simp only [mfld_simps, Function.comp_apply]
  rw [hh, (c y).ambient.right_inv (show L (u, 0) ∈ (c y).ambient.target from hu')]

private theorem split_range {g m : ℕ} (A : RealCoords g →L[ℝ] RealCoords m) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (L : (RealCoords (Module.finrank ℝ A.range) × F) ≃L[ℝ] RealCoords m)
      (T : RealCoords g ≃L[ℝ] RealCoords (Module.finrank ℝ A.range) × A.ker),
      ∃ Q : RealCoords g →L[ℝ] A.ker, ∀ z, T z = ((L.symm (A z)).1, Q z) := by
  classical
  let R := A.range
  let K := A.ker
  let d := Module.finrank ℝ R
  obtain ⟨F, hF⟩ := R.exists_isCompl
  obtain ⟨K', hK⟩ := K.exists_isCompl
  let eR : R ≃L[ℝ] RealCoords d := (Module.finBasis ℝ R).equivFun.toContinuousLinearEquiv
  let L : (RealCoords d × F) ≃L[ℝ] RealCoords m :=
    (eR.symm.prodCongr (ContinuousLinearEquiv.refl ℝ F)).trans
      (R.prodEquivOfIsCompl F hF).toContinuousLinearEquiv
  let P : RealCoords m →L[ℝ] RealCoords d :=
    (ContinuousLinearMap.fst ℝ (RealCoords d) F).comp (L.symm : RealCoords m →L[ℝ] RealCoords d × F)
  let Q : RealCoords g →L[ℝ] K :=
    LinearMap.toContinuousLinearMap (K.projectionOnto K' hK)
  have hR (w : R) : L.symm (w : RealCoords m) = (eR w, 0) := by
    apply L.symm_apply_eq.mpr
    symm
    change (R.prodEquivOfIsCompl F hF) (eR.symm (eR w), 0) = w
    simp [Submodule.coe_prodEquivOfIsCompl']
  have hP (z : RealCoords g) : P (A z) = eR ⟨A z, ⟨z,rfl⟩⟩ :=
    congrArg Prod.fst (hR ⟨A z, ⟨z, rfl⟩⟩)
  have hps : (P.comp A).range = ⊤ := LinearMap.range_eq_top.mpr (by
    intro u
    obtain ⟨z, hz⟩ := (eR.symm u).property
    refine ⟨z, ?_⟩
    change P (A z) = u
    rw [hP, show (⟨A z, ⟨z,rfl⟩⟩ : R) = eR.symm u from Subtype.ext hz]
    exact eR.apply_symm_apply u)
  have hpk : (P.comp A).ker = K := by
    ext z
    change P (A z) = 0 ↔ A z = 0
    rw [hP, ← eR.map_zero, eR.injective.eq_iff, Subtype.ext_iff]
    rfl
  have hqs : Q.range = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.projectionOnto_surjective hK)
  have hqk : Q.ker = K' := Submodule.ker_projectionOnto hK
  have hcompl : IsCompl (P.comp A).ker Q.ker := by rwa [hpk, hqk]
  exact ⟨F, inferInstance, inferInstance, L,
    (P.comp A).equivProdOfSurjectiveOfIsCompl Q hps hqs hcompl, Q, fun _ => rfl⟩

private theorem vanishes_on_vertical {d m : ℕ} {F K : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (P : RealCoords m →L[ℝ] RealCoords d)
    (B : (RealCoords d × K) →L[ℝ] RealCoords m)
    (hB : P.comp B = ContinuousLinearMap.fst ℝ (RealCoords d) K)
    (hD : Module.finrank ℝ B.range ≤ d) (v : K) : B (0, v) = 0 := by
  let C : B.range →ₗ[ℝ] RealCoords d := (P : _ →ₗ[ℝ] _).comp B.range.subtype
  have hh (z : RealCoords d × K) : P (B z) = z.1 :=
    DFunLike.congr_fun hB z
  have hs : Surjective C := fun u => ⟨⟨B (u, 0), ⟨_, rfl⟩⟩, hh (u, 0)⟩
  have hdim : Module.finrank ℝ (RealCoords d) = d := by simp [RealCoords]
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  have hi : Injective C :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim]; rw [hdim] at hd; exact le_antisymm hD hd)).mpr hs
  have hz : (⟨B (0, v), ⟨_, rfl⟩⟩ : B.range) = 0 :=
    hi (by rw [map_zero]; exact hh (0, v))
  exact congrArg Subtype.val hz

private theorem local_smooth_inverse {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Set E} (hS : IsOpen S) {p : E} (hp : p ∈ S) {f : E → H}
    (hf : ContDiffOn ℝ ∞ f S) (T : E ≃L[ℝ] H) (hT : HasFDerivAt f (T : E →L[ℝ] H) p) :
    ∃ e : OpenPartialHomeomorph E H, (e : E → H) = f ∧
      e.source ⊆ S ∧ p ∈ e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let hfAt := hf.contDiffAt (hS.mem_nhds hp)
  have hzero : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e₀ := hfAt.toOpenPartialHomeomorph f hT hzero
  let O := S ∩ (fderiv ℝ f) ⁻¹' range (fun a : E ≃L[ℝ] H => (a : E →L[ℝ] H))
  have hO : IsOpen O := (hf.continuousOn_fderiv_of_isOpen hS (by simp)).isOpen_inter_preimage
    hS ContinuousLinearEquiv.isOpen
  let e := e₀.restrOpen O hO
  have hep : p ∈ e.source :=
    ⟨hfAt.mem_toOpenPartialHomeomorph_source hT hzero, hp, T, hT.fderiv.symm⟩
  refine ⟨e, rfl, fun _ hy => hy.2.1, hep, ?_⟩
  intro y hy
  have hx : e.symm y ∈ e.source := e.map_target hy
  have hs := hf.contDiffAt (hS.mem_nhds hx.2.1)
  obtain ⟨U, hU⟩ := hx.2.2
  have hd := (hs.differentiableAt hzero).hasFDerivAt
  rw [← hU] at hd
  exact (e.contDiffAt_symm hy hd hs).contDiffWithinAt

private theorem image_is_graph_of_maximal_rank {g m : ℕ}
    {S : Set (RealCoords g)} (hS : IsOpen S) (hne : S.Nonempty)
    {f : RealCoords g → RealCoords m} (hf : ContDiffOn ℝ ∞ f S) :
    ∃ (d : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (L : (RealCoords d × F) ≃L[ℝ] RealCoords m)
      (V : Set (RealCoords g)) (W : Set (RealCoords d)) (q : RealCoords d → F),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ S ∧ IsOpen W ∧ ContDiffOn ℝ ∞ q W ∧
      f '' V = (fun u => L (u, q u)) '' W := by
  classical
  let r := fun z => Module.finrank ℝ (fderiv ℝ f z).range
  have hr : (r '' S).Finite := (finite_Iic (Module.finrank ℝ (RealCoords m))).subset (by
    rintro _ ⟨z, _, rfl⟩
    exact Submodule.finrank_le _)
  obtain ⟨n, ⟨p, hp, rfl⟩, hmax⟩ := exists_max_image (r '' S) id hr (hne.image r)
  let A := fderiv ℝ f p
  let d := r p
  obtain ⟨F, _, _, L, T, Q, hT⟩ := split_range A
  let P : RealCoords m →L[ℝ] RealCoords d :=
    (ContinuousLinearMap.fst ℝ (RealCoords d) F).comp (L.symm : RealCoords m →L[ℝ] RealCoords d × F)
  let H : RealCoords g → RealCoords d × A.ker := fun z => (P (f z), Q z)
  have hsH : ContDiffOn ℝ ∞ H S :=
    (P.contDiff.comp_contDiffOn hf).prodMk Q.contDiff.contDiffOn
  have hder : HasFDerivAt f A p :=
    ((hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt H (T : RealCoords g →L[ℝ] RealCoords d × A.ker) p := by
    have hlin : (T : RealCoords g →L[ℝ] RealCoords d × A.ker) = (P.comp A).prod Q :=
      ContinuousLinearMap.ext hT
    rw [hlin]
    exact (P.hasFDerivAt.comp p hder).prodMk Q.hasFDerivAt
  obtain ⟨e, he, heS, hep, hes⟩ := local_smooth_inverse hS hp hsH T hh
  let b : RealCoords d × A.ker := H p
  have hb : b ∈ e.target := by
    change H p ∈ e.target
    rw [← he]
    exact e.map_source hep
  obtain ⟨U, hU, J, hJ, hUJ⟩ :=
    mem_nhds_prod_iff.mp (show e.target ∈ 𝓝 (b.1, b.2) from e.open_target.mem_nhds hb)
  obtain ⟨W, hWU, hWo, hbW⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.mp hJ
  let B := Metric.ball b.2 ε
  let R := W ×ˢ B
  have hRo : IsOpen R := hWo.prod Metric.isOpen_ball
  have hRt : R ⊆ e.target := fun _ hz => hUJ ⟨hWU hz.1, hεJ hz.2⟩
  have hbb : b.2 ∈ B := Metric.mem_ball_self hε
  let V := e.symm '' R
  have hVo : IsOpen V := e.symm.isOpen_image_of_subset_source hRo hRt
  have hVS : V ⊆ S := by
    rintro z ⟨w, hw, rfl⟩
    exact heS (e.map_target (hRt hw))
  let ff := f ∘ e.symm
  have hff : ContDiffOn ℝ ∞ ff R := hf.comp (hes.mono hRt) (fun z hz => hVS ⟨z, hz, rfl⟩)
  have hproj (z : RealCoords d × A.ker) (hz : z ∈ R) : P (ff z) = z.1 := by
    have hh' : H (e.symm z) = z := by
      rw [← he]
      exact e.right_inv (hRt hz)
    exact congrArg Prod.fst hh'
  have hconst (u : RealCoords d) (hu : u ∈ W) (v : A.ker) (hv : v ∈ B) :
      ff (u, v) = ff (u, b.2) := by
    have hver (w : A.ker) (hw : w ∈ B) :
        HasFDerivAt (fun ξ : A.ker => ff (u, ξ)) (0 : A.ker →L[ℝ] RealCoords m) w := by
      let z : RealCoords d × A.ker := (u, w)
      have hz : z ∈ R := ⟨hu, hw⟩
      have hx : e.symm z ∈ S := hVS ⟨z, hz, rfl⟩
      have hd₁ := ((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have hd₂ := ((hes.contDiffAt (e.open_target.mem_nhds (hRt hz))).differentiableAt
        (by simp)).hasFDerivAt
      let D' := (fderiv ℝ f (e.symm z)).comp (fderiv ℝ e.symm z)
      have hd : HasFDerivAt ff D' z := hd₁.comp z hd₂
      have hDP : P.comp D' = ContinuousLinearMap.fst ℝ (RealCoords d) A.ker := by
        have hh' := (P.hasFDerivAt.comp z hd).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hRo.mem_nhds hz) fun t ht => (hproj t ht).symm)
        exact hh'.unique (ContinuousLinearMap.fst ℝ (RealCoords d) A.ker).hasFDerivAt
      have hDr : Module.finrank ℝ D'.range ≤ d :=
        (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
          (hmax _ ⟨e.symm z, hx, rfl⟩)
      have hzero : D'.comp (ContinuousLinearMap.inr ℝ (RealCoords d) A.ker) = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        exact vanishes_on_vertical (F := F) P D' hDP hDr y
      have hw' : HasFDerivAt (fun ξ : A.ker => (u, ξ))
          (ContinuousLinearMap.inr ℝ (RealCoords d) A.ker) w :=
        (hasFDerivAt_const u w).prodMk (hasFDerivAt_id w)
      rw [← hzero]
      exact hd.comp w hw'
    exact (convex_ball b.2 ε).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hver w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hver w hw).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hw)) hv hbb
  let q : RealCoords d → F := fun u => (L.symm (ff (u, b.2))).2
  have hq : ContDiffOn ℝ ∞ q W :=
    (contDiff_snd.comp L.symm.contDiff).comp_contDiffOn
      (hff.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => ⟨hu, hbb⟩))
  have hgraph (u : RealCoords d) (hu : u ∈ W) : L (u, q u) = ff (u, b.2) := by
    have hpu := hproj (u, b.2) ⟨hu, hbb⟩
    change (L.symm (ff (u, b.2))).1 = u at hpu
    calc
      L (u, q u) = L (L.symm (ff (u, b.2))) := congrArg L (Prod.ext hpu.symm rfl)
      _ = ff (u, b.2) := L.apply_symm_apply _
  refine ⟨d, F, inferInstance, inferInstance, L, V, W, q, hVo, ?_, hVS, hWo, hq, ?_⟩
  · exact ⟨e.symm b, b, ⟨hbW, hbb⟩, rfl⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, huv, rfl⟩, rfl⟩
      exact ⟨u, huv.1, (hgraph u huv.1).trans (hconst u huv.1 v huv.2).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e.symm (u, b.2), ⟨(u, b.2), ⟨hu, hbb⟩, rfl⟩, (hgraph u hu).symm⟩

private noncomputable def flatten_graph {d m : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : (RealCoords d × F) ≃L[ℝ] RealCoords m)
    {W : Set (RealCoords d)} (hW : IsOpen W)
    {q : RealCoords d → F} (hq : ContDiffOn ℝ ∞ q W) :
    OpenPartialHomeomorph (RealCoords m) (RealCoords m) := by
  let p := fun z => (L.symm z).1
  let r := fun z => (L.symm z).2
  let U := p ⁻¹' W
  let f := fun z => L (p z, r z - q (p z))
  let g := fun z => L (p z, r z + q (p z))
  have hp : ContDiff ℝ ∞ p := contDiff_fst.comp L.symm.contDiff
  have hr : ContDiff ℝ ∞ r := contDiff_snd.comp L.symm.contDiff
  have hU := hW.preimage hp.continuous
  have hq' := hq.comp hp.contDiffOn (mapsTo_preimage p W)
  have hf : ContDiffOn ℝ ∞ f U :=
    L.contDiff.comp_contDiffOn (hp.contDiffOn.prodMk (hr.contDiffOn.sub hq'))
  have hg : ContDiffOn ℝ ∞ g U :=
    L.contDiff.comp_contDiffOn (hp.contDiffOn.prodMk (hr.contDiffOn.add hq'))
  refine
    { toFun := f
      invFun := g
      source := U
      target := U
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hU
      open_target := hU
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hg.continuousOn }
  · intro z hz
    show p (f z) ∈ W
    simpa only [p, f, L.symm_apply_apply] using (show p z ∈ W from hz)
  · intro z hz
    show p (g z) ∈ W
    simpa only [p, g, L.symm_apply_apply] using (show p z ∈ W from hz)
  · intro z hz
    simp [g, f, p, r]
  · intro z hz
    simp [g, f, p, r]

private theorem flatten_graph_smooth {d m : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : (RealCoords d × F) ≃L[ℝ] RealCoords m)
    {W : Set (RealCoords d)} (hW : IsOpen W)
    {q : RealCoords d → F} (hq : ContDiffOn ℝ ∞ q W) :
    ContDiffOn ℝ ∞ (flatten_graph L hW hq) (flatten_graph L hW hq).source ∧
    ContDiffOn ℝ ∞ (flatten_graph L hW hq).symm (flatten_graph L hW hq).target := by
  let p := fun z => (L.symm z).1
  let r := fun z => (L.symm z).2
  have hp : ContDiff ℝ ∞ p := contDiff_fst.comp L.symm.contDiff
  have hr : ContDiff ℝ ∞ r := contDiff_snd.comp L.symm.contDiff
  have hq' := hq.comp hp.contDiffOn (mapsTo_preimage p W)
  exact ⟨L.contDiff.comp_contDiffOn (hp.contDiffOn.prodMk (hr.contDiffOn.sub hq')),
    L.contDiff.comp_contDiffOn (hp.contDiffOn.prodMk (hr.contDiffOn.add hq'))⟩

private theorem orbit_slice_chart {g m : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (RealCoords g) G]
    [LieGroup 𝓘(ℝ, RealCoords g) ∞ G]
    [TopologicalSpace M] [ChartedSpace (RealCoords m) M]
    [IsManifold 𝓘(ℝ, RealCoords m) ∞ M] [MulAction G M]
    [ContMDiffSMul 𝓘(ℝ, RealCoords g) 𝓘(ℝ, RealCoords m) ∞ G M] (x : M)
    (hopen : IsOpenMap (fun k : G => (⟨k • x, MulAction.mem_orbit x k⟩ : MulAction.orbit G x))) :
    ∃ (d : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (L : (RealCoords d × F) ≃L[ℝ] RealCoords m) (c : OrbitSliceChart (MulAction.orbit G x) L),
      ∃ y : MulAction.orbit G x, (y : M) ∈ c.ambient.source := by
  classical
  let C := chartAt (RealCoords g) (1 : G)
  let D := chartAt (RealCoords m) x
  let α : G → M := fun k => k • x
  let α' : G → MulAction.orbit G x := fun k => ⟨α k, MulAction.mem_orbit x k⟩
  have hα : ContMDiff 𝓘(ℝ, RealCoords g) 𝓘(ℝ, RealCoords m) ∞ α :=
    contMDiff_id.smul contMDiff_const
  let S := C.target ∩ C.symm ⁻¹' (α ⁻¹' D.source)
  have hSo : IsOpen S := C.isOpen_inter_preimage_symm (D.open_source.preimage hα.continuous)
  have hsne : S.Nonempty := by
    have h₁ : (1 : G) ∈ C.source := mem_chart_source _ _
    refine ⟨C 1, C.map_source h₁, ?_⟩
    change α (C.symm (C 1)) ∈ D.source
    rw [C.left_inv h₁]
    change (1 : G) • x ∈ D.source
    rw [one_smul]
    exact mem_chart_source _ _
  let f := D ∘ α ∘ C.symm
  have hf : ContDiffOn ℝ ∞ f S := by
    have hC : ContMDiffOn 𝓘(ℝ, RealCoords g) 𝓘(ℝ, RealCoords g) ∞ C.symm C.target :=
      contMDiffOn_chart_symm
    have hD : ContMDiffOn 𝓘(ℝ, RealCoords m) 𝓘(ℝ, RealCoords m) ∞ D D.source :=
      contMDiffOn_chart
    exact (hD.comp (hα.comp_contMDiffOn (hC.mono inter_subset_left)) (fun _ ht => ht.2)).contDiffOn
  obtain ⟨d, F, _, _, L, V, W, q, hVo, hVne, hVS, hWo, hq, hgraph⟩ :=
    image_is_graph_of_maximal_rank hSo hsne hf
  have hVt : V ⊆ C.target := hVS.trans inter_subset_left
  have hαo : IsOpen (α' '' (C.symm '' V)) := hopen _ (C.symm.isOpen_image_of_subset_source hVo hVt)
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hαo
  have hUm (y : MulAction.orbit G x) : (y : M) ∈ U ↔ y ∈ α' '' (C.symm '' V) :=
    Set.ext_iff.mp hUeq y
  have hVL (v : RealCoords g) (hv : v ∈ V) : α (C.symm v) ∈ D.source := (hVS hv).2
  have hmem {y : M} (hy : y ∈ D.source) :
      y ∈ MulAction.orbit G x ∧ y ∈ U ↔ D y ∈ f '' V := by
    constructor
    · rintro ⟨hyO, hyU⟩
      obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := (hUm ⟨y, hyO⟩).mp hyU
      exact ⟨v, hv, congrArg (fun z : MulAction.orbit G x => D z) he⟩
    · rintro ⟨v, hv, he⟩
      have hyy : α (C.symm v) = y := D.injOn (hVL v hv) hy he
      have hy' : y ∈ MulAction.orbit G x := hyy ▸ (α' (C.symm v)).property
      refine ⟨hy', (hUm ⟨y, hy'⟩).mpr ⟨C.symm v, ⟨v, hv, rfl⟩, Subtype.ext hyy⟩⟩
  let e := flatten_graph L hWo hq
  have hes : ∀ z : RealCoords m, z ∈ e.source ↔ (L.symm z).1 ∈ W := fun _ => Iff.rfl
  let D' := D.restrOpen U hU
  let c := D'.trans e
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, RealCoords m) ∞ M := by
    have hD : D ∈ IsManifold.maximalAtlas 𝓘(ℝ, RealCoords m) ∞ M :=
      IsManifold.chart_mem_maximalAtlas x
    obtain ⟨he, he'⟩ := flatten_graph_smooth L hWo hq
    apply c.mem_maximalAtlas_of_contMDiffOn
    · exact he.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hD).mono
        (fun _ hz => hz.1.1)) (fun _ hz => hz.2)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hD).comp
        (he'.contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2.1)
  have hflat (z : RealCoords m) (hz : z ∈ e.source) :
      z ∈ (fun u => L (u, q u)) '' W ↔ (L.symm (e z)).2 = 0 := by
    change _ ↔ (L.symm (L ((L.symm z).1, (L.symm z).2 - q (L.symm z).1))).2 = 0
    rw [L.symm_apply_apply, sub_eq_zero]
    constructor
    · rintro ⟨u, _, rfl⟩
      simp
    · intro h
      refine ⟨(L.symm z).1, (hes z).mp hz, ?_⟩
      change L ((L.symm z).1, q (L.symm z).1) = z
      rw [← h]
      exact L.apply_symm_apply z
  have hslice {y : M} (hy : y ∈ c.source) : y ∈ MulAction.orbit G x ↔ (L.symm (c y)).2 = 0 := by
    have hh := hmem hy.1.1
    change _ ↔ (L.symm (e (D y))).2 = 0
    have hey : D y ∈ e.source := hy.2
    rw [← hflat (D y) hey, ← hgraph, ← hh]
    exact ⟨fun h => ⟨h, hy.1.2⟩, And.left⟩
  obtain ⟨v, hv⟩ := hVne
  let y := α' (C.symm v)
  have hyU : (y : M) ∈ U := (hUm y).mpr ⟨C.symm v, ⟨v, hv, rfl⟩, rfl⟩
  have hyD : (y : M) ∈ D.source := hVL v hv
  have hyW : (L.symm (D y)).1 ∈ W := by
    have hyF : D y ∈ f '' V := ⟨v, hv, rfl⟩
    rw [hgraph] at hyF
    obtain ⟨u, hu, he⟩ := hyF
    rw [← he, L.symm_apply_apply]
    exact hu
  exact ⟨d, F, inferInstance, inferInstance, L, ⟨c, hc, hslice⟩, y,
    ⟨⟨hyD, hyU⟩, (hes (D y)).mpr hyW⟩⟩

private theorem locallyClosed_smooth_orbit {g m : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (RealCoords g) G] [LieGroup 𝓘(ℝ, RealCoords g) ∞ G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (RealCoords m) M] [IsManifold 𝓘(ℝ, RealCoords m) ∞ M] [MulAction G M]
    [ContMDiffSMul 𝓘(ℝ, RealCoords g) 𝓘(ℝ, RealCoords m) ∞ G M]
    (x : M) (h : IsLocallyClosed (MulAction.orbit G x)) :
    IsSmoothEmbeddedSubmanifold (m := m) (MulAction.orbit G x) := by
  classical
  letI : ContinuousSMul G M :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, RealCoords g)) (I' := 𝓘(ℝ, RealCoords m)) ∞
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, RealCoords g) ∞
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (RealCoords g) G
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (RealCoords m) M
  obtain ⟨d, F, _, _, L, c, ⟨_, ⟨k, rfl⟩⟩, hk⟩ :=
    orbit_slice_chart (g := g) (m := m) x (isOpenMap_orbit x h)
  letI : Nonempty (MulAction.orbit G x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
  have htrans : ∀ y : MulAction.orbit G x, ∃ c' : OrbitSliceChart (MulAction.orbit G x) L,
      (y : M) ∈ c'.ambient.source := by
    rintro ⟨_, ⟨l, rfl⟩⟩
    let e := Diffeomorph.smul 𝓘(ℝ, RealCoords g) 𝓘(ℝ, RealCoords m) ∞ (k * l⁻¹) (M := M)
    let D := e.toHomeomorph.toOpenPartialHomeomorph.trans c.ambient
    have hDs : D.source = e ⁻¹' c.ambient.source := by simp [D]
    have hDt : D.target = c.ambient.target := by simp [D]
    have hD : D ∈ IsManifold.maximalAtlas 𝓘(ℝ, RealCoords m) ∞ M := by
      apply D.mem_maximalAtlas_of_contMDiffOn
      · exact (contMDiffOn_of_mem_maximalAtlas c.smooth).comp
          e.contMDiff.contMDiffOn (by rw [hDs]; exact mapsTo_preimage _ _)
      · rw [hDt]
        exact e.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas c.smooth)
    have hmem (y : M) (hy : y ∈ D.source) :
        y ∈ MulAction.orbit G x ↔ (L.symm (D y)).2 = 0 := by
      have he : e y ∈ c.ambient.source := by rwa [hDs] at hy
      change y ∈ MulAction.orbit G x ↔ (L.symm (c.ambient (e y))).2 = 0
      rw [← c.mem_iff he]
      constructor
      · intro hy'
        exact MulAction.mapsTo_smul_orbit (k * l⁻¹) x hy'
      · intro hy'
        have ht := MulAction.mapsTo_smul_orbit (k * l⁻¹)⁻¹ x hy'
        change (k * l⁻¹)⁻¹ • ((k * l⁻¹) • y) ∈ MulAction.orbit G x at ht
        rwa [inv_smul_smul] at ht
    refine ⟨⟨D, hD, hmem _⟩, ?_⟩
    rw [hDs]
    change (k * l⁻¹) • (l • x) ∈ c.ambient.source
    simpa [mul_smul] using hk
  exact smoothEmbedded_of_slice_charts L (fun y => (htrans y).choose)
    (fun y => (htrans y).choose_spec)

theorem OMA.solution : type_of% @OMA.S_mo_60168.main := by
  intro g m a b G M _ _ _ _ _ _ _ _ _ _ _ _ eG eM hG hM hsG hsM hSmooth hGraph x
  letI : ContMDiffSMul 𝓘(ℝ, RealCoords g) 𝓘(ℝ, RealCoords m) ∞ G M := ⟨hSmooth⟩
  letI : ContinuousSMul G M :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, RealCoords g)) (I' := 𝓘(ℝ, RealCoords m)) ∞
  have h := semialgebraic_orbit_image eG eM hM.injective hGraph x
  apply locallyClosed_smooth_orbit (g := g) (m := m) x
  apply orbit_locallyClosed x
  exact semialgebraic_pullback_regular_point hM.continuous h
    (Set.preimage_image_eq _ hM.injective) ⟨x, MulAction.mem_orbit_self x⟩
