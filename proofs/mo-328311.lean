import OMAStatements.S_mo_328311
open OMA.S_mo_328311
open AlgebraicGeometry TopologicalSpace CategoryTheory
universe u
namespace Mo328311
open Polynomial
abbrev G := Lex (ℕ →₀ ℤ)
abbrev K := HahnSeries G (ULift.{u} ℚ)
noncomputable def V : ValuationSubring K.{u} :=
  (AddValuation.toValuation (HahnSeries.addVal G (ULift.{u} ℚ))).valuationSubring
abbrev R := ↥V.{u}
noncomputable def v (x : R.{u}) : WithTop G := (x : K.{u}).orderTop
noncomputable def e (i : ℕ) : G := toLex (Finsupp.single i 1)
lemma ecol (i j : ℕ) : ofLex (e i) j = if i = j then 1 else 0 := by
  classical
  exact Finsupp.single_apply
lemma ncol (g : G) (m j : ℕ) : ofLex (m • g) j = m • ofLex g j := by
  change (m • ofLex g) j = _
  exact Finsupp.nsmul_apply _ _ _
lemma epos (i : ℕ) : 0 < e i := by
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp [ecol, ne_of_gt hj]
  · simp [ecol]
lemma enonneg (i : ℕ) : (0 : WithTop G) ≤ (e i : WithTop G) :=
  WithTop.coe_le_coe.mpr (epos i).le
lemma memV (x : K.{u}) : x ∈ V.{u} ↔ 0 ≤ x.orderTop := by
  rfl
lemma vnonneg (x : R.{u}) : 0 ≤ v x := (memV _).mp x.property
lemma vz : v (0 : R.{u}) = ⊤ := HahnSeries.orderTop_zero
lemma vo : v (1 : R.{u}) = 0 := HahnSeries.orderTop_one
lemma vm (x y : R.{u}) : v (x*y) = v x + v y := HahnSeries.orderTop_mul _ _
lemma va (x y : R.{u}) : min (v x) (v y) ≤ v (x+y) :=
  HahnSeries.min_orderTop_le_orderTop_add
lemma vtop (x : R.{u}) : v x = ⊤ ↔ x = 0 := by
  rw [v, HahnSeries.orderTop_eq_top]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
noncomputable def t (i : ℕ) : R.{u} :=
  ⟨HahnSeries.single (e i) 1, (memV _).mpr (by
    rw [HahnSeries.orderTop_single one_ne_zero]
    exact enonneg i)⟩
lemma vt (i : ℕ) : v (t i : R.{u}) = (e i : WithTop G) :=
  HahnSeries.orderTop_single one_ne_zero
lemma vp (x : R.{u}) (m : ℕ) : v (x^m) = m • v x := by
  induction m with
  | zero => simp [vo]
  | succ m ih => rw [pow_succ, vm, ih, succ_nsmul]
lemma dv (x y : R.{u}) (h : v x ≤ v y) : x ∣ y := by
  by_cases hx : x = 0
  · subst x
    have := (vtop y).mp (top_le_iff.mp (vz ▸ h))
    simp [this]
  have hx' : (x : K.{u}) ≠ 0 := fun h => hx (Subtype.ext h)
  let a : K.{u} := (x : K.{u})⁻¹ * y
  have ha : (x : K.{u}) * a = y := by simp [a, ← mul_assoc, hx']
  have hb : (x : K.{u}).orderTop + a.orderTop = (y : K.{u}).orderTop := by
    rw [← HahnSeries.orderTop_mul, ha]
  have hc : 0 ≤ a.orderTop := by
    rcases WithTop.ne_top_iff_exists.mp (fun h => hx ((vtop x).mp h)) with ⟨g, hg⟩
    change _ = (x : K.{u}).orderTop at hg
    rw [← hg] at hb
    change (x : K.{u}).orderTop ≤ (y : K.{u}).orderTop at h
    rw [← hg, ← hb] at h
    exact (WithTop.add_le_add_iff_left (WithTop.coe_ne_top)).mp (by simpa using h)
  exact ⟨⟨a, (memV _).mpr hc⟩, Subtype.ext ha.symm⟩

lemma lead (g : G) (hg : 0 < g) :
    ∃ j : ℕ, (∀ l < j, ofLex g l = 0) ∧ 0 < ofLex g j := by
  simpa [eq_comm] using (Finsupp.Lex.lt_iff.mp hg)

lemma lead_bounds {g : G} {j : ℕ} (hj : ∀ l < j, ofLex g l = 0)
    (hp : 0 < ofLex g j) : e j ≤ 2 • g ∧ ∃ m : ℕ, g ≤ m • e j := by
  constructor
  · apply le_of_lt
    apply Finsupp.Lex.lt_iff.mpr
    refine ⟨j, fun l hl => ?_, ?_⟩
    · simp [ecol, ncol, hj l hl, ne_of_gt hl]
    · rw [ncol]
      simp only [ecol, if_pos rfl, two_nsmul]
      omega
  · refine ⟨(ofLex g j).toNat + 1, le_of_lt (Finsupp.Lex.lt_iff.mpr ?_)⟩
    refine ⟨j, fun l hl => ?_, ?_⟩
    · simp [ecol, ncol, hj l hl, ne_of_gt hl]
    · simp [ecol, ncol]

lemma lead_test {g : G} {j k : ℕ} (hj : ∀ l < j, ofLex g l = 0)
    (hp : 0 < ofLex g j) :
    (∀ m : ℕ, (m • e k : G) < g) ↔ j < k := by
  constructor
  · intro h
    by_contra! hkj
    obtain ⟨m, hm⟩ := (lead_bounds hj hp).2
    rcases eq_or_lt_of_le hkj with rfl | hh
    · exact (not_lt_of_ge hm) (h m)
    · apply (not_lt_of_ge (le_of_lt (Finsupp.Lex.lt_iff.mpr ?_))) (h 1)
      refine ⟨k, fun l hl => ?_, ?_⟩
      · simp [hj l (hl.trans hh), ecol, ne_of_gt hl]
      · simp [hj k hh, ecol]
  · intro h m
    apply Finsupp.Lex.lt_iff.mpr
    refine ⟨j, fun l hl => ?_, ?_⟩
    · simp [ncol, ecol, hj l hl, ne_of_gt (hl.trans h)]
    · simpa [ncol, ecol, ne_of_gt h] using hp

noncomputable def P (k : ℕ) : Ideal R.{u} where
  carrier := {x | ∀ m : ℕ, ((m • e k : G) : WithTop G) < v x}
  zero_mem' := by
    intro m
    rw [vz]
    exact WithTop.coe_lt_top _
  add_mem' := by
    intro x y hx hy m
    exact (lt_min (hx m) (hy m)).trans_le (va x y)
  smul_mem' := by
    intro a x hx m
    change _ < v (a*x)
    rw [vm]
    exact (hx m).trans_le (le_add_of_nonneg_left (vnonneg a))

lemma memP (k : ℕ) (x : R.{u}) :
    x ∈ P k ↔ ∀ m : ℕ, ((m • e k : G) : WithTop G) < v x := Iff.rfl
instance pPrime (k : ℕ) : (P k : Ideal R.{u}).IsPrime := by
  constructor
  · intro h
    have hz := (memP k (1 : R.{u})).mp (h ▸ (Submodule.mem_top : (1 : R.{u}) ∈ (⊤ : Ideal R.{u}))) 0
    simpa [vo] using hz
  · intro x y h
    by_contra! hn
    obtain ⟨a, ha⟩ := not_forall.mp (mt (memP k x).mpr hn.1)
    obtain ⟨b, hb⟩ := not_forall.mp (mt (memP k y).mpr hn.2)
    have hh := (memP k (x*y)).mp h (a+b)
    rw [vm, add_nsmul, WithTop.coe_add] at hh
    exact (not_lt_of_ge (add_le_add (le_of_not_gt ha) (le_of_not_gt hb))) hh

noncomputable def M : Ideal R.{u} where
  carrier := {x | 0 < v x}
  zero_mem' := by simp [vz]
  add_mem' := by
    intro x y hx hy
    exact (lt_min hx hy).trans_le (va x y)
  smul_mem' := by
    intro a x hx
    change 0 < v (a*x)
    rw [vm]
    exact hx.trans_le (le_add_of_nonneg_left (vnonneg a))
lemma memM (x : R.{u}) : x ∈ M ↔ 0 < v x := Iff.rfl
lemma leM (Q : Ideal R.{u}) (hQ : Q ≠ ⊤) : Q ≤ M := by
  intro x hx
  by_contra hn
  have hd := dv x 1 (by simpa [vo] using le_of_not_gt (mt (memM x).mpr hn))
  exact hQ (Ideal.eq_top_of_isUnit_mem Q hx (isUnit_iff_dvd_one.mpr hd))
instance mPrime : (M : Ideal R.{u}).IsPrime := by
  constructor
  · intro h
    have hh := (memM (1 : R.{u})).mp (h ▸ (Submodule.mem_top : (1 : R.{u}) ∈ (⊤ : Ideal R.{u})))
    simpa [vo] using hh
  · intro x y h
    by_contra! hn
    have hx := le_of_not_gt (mt (memM x).mpr hn.1)
    have hy := le_of_not_gt (mt (memM y).mpr hn.2)
    exact (not_lt_of_ge (by simpa [vm] using add_le_add hx hy)) ((memM _).mp h)
end Mo328311
namespace Mo328311
open Polynomial
lemma tP (i k : ℕ) : t i ∈ (P k : Ideal R.{u}) ↔ i < k := by
  rw [memP, vt]
  simpa only [WithTop.coe_lt_coe] using
    (lead_test (g := e i) (j := i) (k := k)
       (fun l hl => by simp [ecol, ne_of_gt hl]) (by simp [ecol]))
lemma pmono : Monotone P.{u} := by
  intro i j hij x hx
  by_cases h : x = 0
  · simpa [h]
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (fun h' => h ((vtop x).mp h'))
  have hgpos : 0 < g := by
    have := (memP i x).mp hx 0
    rw [← hg] at this
    exact WithTop.coe_lt_coe.mp (by simpa using this)
  obtain ⟨k, hk, hp⟩ := lead g hgpos
  have ht (l : ℕ) : x ∈ P l ↔ k < l := by
    rw [memP, ← hg]
    simpa only [WithTop.coe_lt_coe] using (lead_test (k := l) hk hp)
  exact (ht j).mpr ((ht i).mp hx |>.trans_le hij)
lemma pstrict : StrictMono P.{u} := by
  intro i j h
  refine lt_of_le_of_ne (pmono h.le) ?_
  intro he
  have ht := (tP.{u} i j).mpr h
  rw [← he] at ht
  exact (Nat.lt_irrefl i) ((tP i i).mp ht)

lemma prime_index (Q : Ideal R.{u}) (hQ : Q.IsPrime) (hne : Q ≠ M) :
    ∃ k, Q = P k := by
  classical
  have hl := leM Q hQ.ne_top
  have hcomp (x : R.{u}) (g : G) (hg : (g : WithTop G) = v x) (j : ℕ)
      (hj : ∀ l < j, ofLex g l = 0) (hp : 0 < ofLex g j) :
      x ∈ Q ↔ t j ∈ Q := by
    obtain ⟨h₁, m, h₂⟩ := lead_bounds hj hp
    constructor
    · intro hx
      have hd : x ∣ t j ^ m := by
        apply dv
        rw [← hg, vp, vt, ← WithTop.coe_nsmul]
        exact WithTop.coe_le_coe.mpr h₂
      obtain ⟨a, ha⟩ := hd
      exact hQ.mem_of_pow_mem m (ha ▸ Q.mul_mem_right a hx)
    · intro ht
      have hd : t j ∣ x ^ 2 := by
        apply dv
        rw [vp, vt, ← hg, ← WithTop.coe_nsmul]
        exact WithTop.coe_le_coe.mpr h₁
      obtain ⟨a, ha⟩ := hd
      exact hQ.mem_of_pow_mem 2 (ha ▸ Q.mul_mem_right a ht)
  have hex : ∃ j, (t j : R.{u}) ∉ Q := by
    obtain ⟨x, hx, hn⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hl hne)
    have hne0 : x ≠ 0 := fun h => hn (h ▸ Q.zero_mem)
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (fun h => hne0 ((vtop x).mp h))
    have hgpos := (memM x).mp hx
    rw [← hg] at hgpos
    obtain ⟨j, hj, hp⟩ := lead g (WithTop.coe_lt_coe.mp hgpos)
    exact ⟨j, mt (hcomp x g hg j hj hp).mpr hn⟩
  let k := Nat.find hex
  have hk : (t k : R.{u}) ∉ Q := Nat.find_spec hex
  have ht (j : ℕ) : (t j : R.{u}) ∈ Q ↔ j < k := by
    constructor
    · intro h
      by_contra! h'
      rcases eq_or_lt_of_le h' with he | hh
      · exact hk (he ▸ h)
      · apply hk
        have hd : (t j : R.{u}) ∣ t k := by
          apply dv
          rw [vt, vt]
          apply WithTop.coe_le_coe.mpr
          apply le_of_lt
          apply Finsupp.Lex.lt_iff.mpr
          refine ⟨k, fun l h => ?_, ?_⟩
          · simp [ecol, ne_of_gt h, ne_of_gt (h.trans hh)]
          · simp [ecol, ne_of_gt hh]
        obtain ⟨a, ha⟩ := hd
        rw [ha]
        exact Q.mul_mem_right a h
    · intro h
      exact not_not.mp (Nat.find_min hex h)
  refine ⟨k, ?_⟩
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (fun h => hx ((vtop x).mp h))
  by_cases hp : 0 < g
  · obtain ⟨j, hj, hpj⟩ := lead g hp
    rw [hcomp x g hg j hj hpj, ht, memP, ← hg]
    simpa only [WithTop.coe_lt_coe] using (lead_test (k := k) hj hpj).symm
  · have hh : x ∉ M := by
      rw [memM, ← hg]
      exact mt WithTop.coe_lt_coe.mp hp
    exact iff_of_false (fun h => hh (hl h)) (fun h => hh (leM _ (pPrime k).ne_top h))

noncomputable def E (I : Ideal R.{u}) : Ideal (Polynomial R.{u}) := Ideal.map C I
lemma memE (I : Ideal R.{u}) (f : Polynomial R.{u}) :
    f ∈ E I ↔ ∀ i, f.coeff i ∈ I := by
  rw [E, ← (Ideal.mk_ker (I := I)), ← Polynomial.ker_mapRingHom]
  change Polynomial.map (Ideal.Quotient.mk I) f = 0 ↔ _
  rw [Polynomial.ext_iff]
  simp [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
instance ePrime (I : Ideal R.{u}) [I.IsPrime] : (E I).IsPrime := by
  letI : (⊥ : Ideal (Polynomial (R.{u} ⧸ I))).IsPrime := Ideal.isPrime_bot
  have h : (RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I))).IsPrime :=
    Ideal.comap_isPrime (Polynomial.mapRingHom (Ideal.Quotient.mk I)) ⊥
  rwa [Polynomial.ker_mapRingHom, Ideal.mk_ker] at h
lemma ele {I J : Ideal R.{u}} : E I ≤ E J ↔ I ≤ J := by
  constructor
  · intro h x hx
    have hh : C x ∈ E I := Ideal.mem_map_of_mem C hx
    simpa using (memE J _).mp (h hh) 0
  · exact Ideal.map_mono
noncomputable def B : PrimeSpectrum (Polynomial R.{u}) := ⟨E M, inferInstance⟩
noncomputable def A (n : ℕ) : PrimeSpectrum (Polynomial R.{u}) :=
  ⟨Ideal.comap Polynomial.constantCoeff (P n), Ideal.comap_isPrime _ _⟩
noncomputable def Cpt (k : ℕ) : PrimeSpectrum (Polynomial R.{u}) :=
  ⟨E (P k), inferInstance⟩
lemma cstrict : StrictMono Cpt.{u} := by
  intro i j h
  exact lt_of_le_not_ge (ele.mpr (pmono h.le)) (fun hh => (not_le_of_gt (pstrict h)) (ele.mp hh))
lemma cleB (k : ℕ) : Cpt.{u} k ≤ B :=
  ele.mpr (leM _ (pPrime k).ne_top)
lemma cneB (k : ℕ) : Cpt.{u} k ≠ B := by
  intro he
  have h : (M : Ideal R.{u}) ≤ P k := ele.mp (le_of_eq (congrArg PrimeSpectrum.asIdeal he.symm))
  exact (Nat.lt_irrefl k) ((tP k k).mp (h ((memM _).mpr (by rw [vt]; exact (WithTop.coe_lt_coe.mpr (epos k))))))
lemma cA (k n : ℕ) : Cpt.{u} k ≤ A n ↔ k ≤ n := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hn
    have hh := h (Ideal.mem_map_of_mem C ((tP n k).mpr hn))
    change Polynomial.constantCoeff (C (t n : R.{u})) ∈ P n at hh
    exact (Nat.lt_irrefl n) ((tP n n).mp (by simpa using hh))
  · intro h f hf
    exact pmono h ((memE _ _).mp hf 0)
lemma notAB (n : ℕ) : ¬ A.{u} n ≤ B := by
  intro h
  have hh : (X : Polynomial R.{u}) ∈ (A n).asIdeal := by
    change Polynomial.constantCoeff X ∈ P n
    simp
  have hb := (memE M _).mp (h hh) 1
  simpa [Polynomial.coeff_X, memM, vo] using hb

lemma belowB (q : PrimeSpectrum (Polynomial R.{u})) (hq : q ≤ B) :
    q.asIdeal = E (Ideal.comap C q.asIdeal) := by
  classical
  apply le_antisymm _ (Ideal.map_le_iff_le_comap.mpr le_rfl)
  intro f hf
  by_cases hz : f = 0
  · simp [hz]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image f.support (fun i => v (f.coeff i))
    (Polynomial.support_nonempty.mpr hz)
  have hc : f.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hd : C (f.coeff i) ∣ f := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    by_cases hj : j ∈ f.support
    · exact dv _ _ (hmin j hj)
    · simp [Polynomial.notMem_support_iff.mp hj]
  obtain ⟨g, hg⟩ := hd
  have hgi : g.coeff i = 1 := by
    have hh := congrArg (fun p : Polynomial R.{u} => p.coeff i) hg
    rw [Polynomial.coeff_C_mul] at hh
    exact mul_left_cancel₀ hc (by simpa using hh.symm)
  have hgb : g ∉ B.asIdeal := by
    intro hb
    have hh := (memE M g).mp hb i
    simpa [hgi, memM, vo] using hh
  have hcf : C (f.coeff i) ∈ q.asIdeal :=
    (q.isPrime.mem_or_mem (hg ▸ hf)).resolve_right (fun h => hgb (hq h))
  rw [hg]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C hcf)
end Mo328311
namespace Mo328311
open Polynomial
lemma cCases (q : PrimeSpectrum (Polynomial R.{u})) (hq : q ≤ B) (hn : q ≠ B) :
    ∃ k, q = Cpt k := by
  let Q := Ideal.comap C q.asIdeal
  have he : q.asIdeal = E Q := belowB q hq
  have hp : Q.IsPrime := Ideal.comap_isPrime C _
  have hM : Q ≠ M := by
    intro h
    exact hn (PrimeSpectrum.ext (he.trans (congrArg E h)))
  obtain ⟨k, hk⟩ := prime_index Q hp hM
  exact ⟨k, PrimeSpectrum.ext (he.trans (congrArg E hk))⟩

noncomputable def S (n : ℕ) : Submonoid (Polynomial R.{u}) :=
  (A n).asIdeal.primeCompl ⊓ B.asIdeal.primeCompl
abbrev L (n : ℕ) := Localization (S.{u} n)
lemma disj (n : ℕ) (q : PrimeSpectrum (Polynomial R.{u})) :
    Disjoint (S n : Set (Polynomial R.{u})) ↑q.asIdeal ↔ q ≤ A n ∨ q ≤ B := by
  classical
  constructor
  · intro h
    by_contra! hh
    change ¬ q.asIdeal ≤ (A n).asIdeal ∧ ¬ q.asIdeal ≤ B.asIdeal at hh
    obtain ⟨a, ha, hna⟩ := SetLike.not_le_iff_exists.mp hh.1
    obtain ⟨b, hb, hnb⟩ := SetLike.not_le_iff_exists.mp hh.2
    have hc : ∃ c ∈ q.asIdeal, c ∉ (A n).asIdeal ∧ c ∉ B.{u}.asIdeal := by
      by_cases hab : a ∈ B.{u}.asIdeal
      · by_cases hba : b ∈ (A n).asIdeal
        · exact ⟨a+b, q.asIdeal.add_mem ha hb,
            fun hh => hna (by simpa using (A n).asIdeal.sub_mem hh hba),
            fun hh => hnb (by rw [add_comm] at hh; simpa using B.asIdeal.sub_mem hh hab)⟩
        · exact ⟨b, hb, hba, hnb⟩
      · exact ⟨a, ha, hna, hab⟩
    obtain ⟨c, hc, hca, hcb⟩ := hc
    exact Set.disjoint_left.mp h (Submonoid.mem_inf.mpr
      ⟨Ideal.mem_primeCompl_iff.mpr hca, Ideal.mem_primeCompl_iff.mpr hcb⟩) hc
  · intro h
    apply Set.disjoint_left.mpr
    intro a ha hb
    have hh := Submonoid.mem_inf.mp ha
    exact h.elim (fun h => Ideal.mem_primeCompl_iff.mp hh.1 (h hb))
      (fun h => Ideal.mem_primeCompl_iff.mp hh.2 (h hb))

noncomputable def liso (n : ℕ) :
    PrimeSpectrum (L.{u} n) ≃o {q : PrimeSpectrum (Polynomial R.{u}) // q ≤ A n ∨ q ≤ B} :=
  (IsLocalization.primeSpectrumOrderIso (S n) (L n)).trans
    { toFun := fun q => ⟨q, (disj n q).mp q.property⟩
      invFun := fun q => ⟨q, (disj n q).mpr q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

lemma notBA (n : ℕ) : ¬ B ≤ A.{u} n := fun h =>
  (Nat.not_succ_le_self n) ((cA (n+1) n).mp ((cleB (n+1)).trans h))

noncomputable def bad (n : ℕ) : PrimeSpectrum (L.{u} n) :=
  (liso n).symm ⟨B, Or.inr le_rfl⟩

lemma badMax (n : ℕ) : IsMax (bad.{u} n) := by
  intro q hq
  have h := (liso n).monotone hq
  rw [bad, OrderIso.apply_symm_apply] at h
  change B ≤ ((liso n) q).val at h
  rcases ((liso n) q).property with ha | hb
  · exact (notBA n (h.trans ha)).elim
  · apply (liso n).symm.monotone (a := (liso n) q) (b := ⟨B, Or.inr le_rfl⟩) at hb
    simpa [bad] using hb

lemma closed_bad (n : ℕ) : IsClosed ({bad.{u} n} : Set (PrimeSpectrum (L n))) := by
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro q hq
  have h := (PrimeSpectrum.le_iff_specializes _ _).mpr (specializes_iff_mem_closure.mpr hq)
  exact Set.mem_singleton_iff.mpr (le_antisymm (badMax n h) h)

noncomputable def ambient (n : ℕ) : Scheme.{u} := Spec (CommRingCat.of (L.{u} n))
noncomputable def U (n : ℕ) : (ambient.{u} n).Opens :=
  ⟨{bad n}ᶜ, (closed_bad n).isOpen_compl⟩
noncomputable def model (n : ℕ) : Scheme.{u} := (U.{u} n).toScheme

abbrev D (n : ℕ) :=
  {q : PrimeSpectrum (Polynomial R.{u}) // (q ≤ A n ∨ q ≤ B) ∧ q ≠ B}
noncomputable def pt (n : ℕ) (x : model.{u} n) : PrimeSpectrum (L.{u} n) :=
  (U n).ι x
lemma ptne (n : ℕ) (x : model.{u} n) : pt n x ≠ bad n := by
  exact x.property

noncomputable def equiv (n : ℕ) : (model.{u} n) ≃ D.{u} n where
  toFun x := ⟨(liso n (pt n x)).val, (liso n (pt n x)).property, fun h =>
    ptne n x ((liso n).injective (Subtype.ext (h.trans (by simp [bad]))))⟩
  invFun q := ⟨(liso n).symm ⟨q.val, q.property.1⟩, fun h =>
    q.property.2 (congrArg Subtype.val ((liso n).symm.injective h))⟩
  left_inv x := by
    apply Subtype.ext
    exact (liso n).symm_apply_apply (pt n x)
  right_inv q := by
    apply Subtype.ext
    change ((liso n) ((liso n).symm ⟨q.val, q.property.1⟩)).val = q.val
    rw [OrderIso.apply_symm_apply]
lemma eqspec (n : ℕ) (x y : model.{u} n) : x ⤳ y ↔ equiv n x ≤ equiv n y := by
  have h := (U n).ι.isOpenEmbedding.isInducing.specializes_iff (x := x) (y := y)
  refine h.symm.trans ?_
  change pt n x ⤳ pt n y ↔ liso n (pt n x) ≤ liso n (pt n y)
  rw [← PrimeSpectrum.le_iff_specializes, (liso n).le_iff_le]

noncomputable def cliso (n : ℕ) : D.{u} n ≃o (IrreducibleCloseds (model.{u} n))ᵒᵈ := by
  let f (x : model.{u} n) : IrreducibleCloseds (model.{u} n) :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hh := congrArg (fun s : IrreducibleCloseds (model.{u} n) => (s : Set (model n))) h
      exact IsGenericPoint.eq (show IsGenericPoint x (closure {x}) from rfl)
        (show IsGenericPoint y (closure {x}) from hh.symm)
    · intro s
      obtain ⟨x, hx⟩ := QuasiSober.sober s.isIrreducible s.isClosed
      exact ⟨x, IrreducibleCloseds.ext hx.def⟩
  exact
    { toEquiv := (equiv n).symm.trans (Equiv.ofBijective f hf)
      map_rel_iff' := by
        intro a b
        change closure ({(equiv n).symm b} : Set (model n)) ⊆ closure {(equiv n).symm a} ↔ _
        rw [← specializes_iff_closure_subset, eqspec]
        simp }
lemma codim (n : ℕ) (x : model.{u} n) :
    pointCodimension (model n) x = Order.height (equiv n x) := by
  rw [← Order.height_orderIso (cliso n)]
  have h : cliso n (equiv n x) = OrderDual.toDual
      (⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        IrreducibleCloseds (model n)) := by
    change OrderDual.toDual (⟨closure {(equiv n).symm (equiv n x)}, _, _⟩ :
      IrreducibleCloseds (model n)) = _
    apply congrArg OrderDual.toDual
    apply IrreducibleCloseds.ext
    change closure ({(equiv n).symm (equiv n x)} : Set (model n)) = closure {x}
    rw [Equiv.symm_apply_apply]
  rw [h, Order.height_toDual]
  rfl

lemma closed_iff (n : ℕ) (x : model.{u} n) :
    IsClosed ({x} : Set (model n)) ↔ IsMax (equiv n x) := by
  constructor
  · intro h q hq
    have hh : x ⤳ (equiv n).symm q := (eqspec n _ _).mpr (by simpa using hq)
    have hc := specializes_iff_mem_closure.mp hh
    rw [h.closure_eq, Set.mem_singleton_iff] at hc
    simp [← hc]
  · intro h
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun y hy => ?_) subset_closure
    have hh := (eqspec n _ _).mp (specializes_iff_mem_closure.mpr hy)
    exact Set.mem_singleton_iff.mpr ((equiv n).injective (le_antisymm (h hh) hh))
end Mo328311
namespace Mo328311
noncomputable def cc (n k : ℕ) : D.{u} n :=
  ⟨Cpt k, Or.inr (cleB k), cneB k⟩
lemma ccstrict (n : ℕ) : StrictMono (cc.{u} n) :=
  fun _ _ h => cstrict h
noncomputable def good (n : ℕ) : D.{u} n :=
  ⟨A n, Or.inl le_rfl, fun h => notAB n h.le⟩
lemma goodmax (n : ℕ) : IsMax (good.{u} n) := by
  intro q hq
  rcases q.property.1 with h | h
  · exact h
  · change A n ≤ q.val at hq
    exact (notAB n (hq.trans h)).elim
lemma cc_height (n k : ℕ) : Order.height (cc.{u} n k) = (k : ℕ∞) := by
  classical
  apply le_antisymm
  · apply Order.height_le_iff.mpr
    intro p hp
    have hc (i : Fin (p.length+1)) : ∃ t, p i = cc n t := by
      have hh : p i ≤ cc n k := (p.strictMono.monotone (Fin.le_last i)).trans hp
      change (p i).val ≤ Cpt k at hh
      have hb : (p i).val ≤ B := hh.trans (cleB k)
      obtain ⟨t, ht⟩ := cCases (p i).val hb (p i).property.2
      exact ⟨t, Subtype.ext ht⟩
    choose f hf using hc
    have hm : StrictMono f := by
      intro i j hij
      have h := p.strictMono hij
      rw [hf i, hf j] at h
      by_contra! h'
      exact (not_le_of_gt h) ((ccstrict n).monotone h')
    let q : LTSeries ℕ := LTSeries.mk p.length f hm
    have hq : q.last ≤ k := by
      change f (Fin.last p.length) ≤ k
      by_contra! h
      have ht := ccstrict n h
      exact (not_le_of_gt ht) (by rwa [← hf (Fin.last p.length)])
    simpa [Order.height_nat, q, LTSeries.mk] using (Order.length_le_height (p := q) hq)
  · let p := (LTSeries.range k).map (cc n) (ccstrict n)
    have h : p.last ≤ cc n k := by
      change cc n (LTSeries.range k).last ≤ cc n k
      rw [LTSeries.last_range]
    have hp := Order.length_le_height h
    change ((LTSeries.range k).length : ℕ∞) ≤ Order.height (cc n k) at hp
    rwa [LTSeries.length_range] at hp

lemma model_irr (n : ℕ) : IrreducibleSpace (model.{u} n) := by
  let o : PrimeSpectrum (Polynomial R.{u}) := ⟨⊥, Ideal.bot_prime⟩
  have ho : o ≤ A n := bot_le
  let b : D.{u} n := ⟨o, Or.inl ho, fun h => notBA n (h ▸ ho)⟩
  let x := (equiv n).symm b
  have hx : closure ({x} : Set (model n)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    apply specializes_iff_mem_closure.mp
    apply (eqspec n _ _).mpr
    change equiv n ((equiv n).symm b) ≤ equiv n y
    rw [Equiv.apply_symm_apply]
    exact (bot_le : o.asIdeal ≤ (equiv n y).val.asIdeal)
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set (model n))
  rw [← hx]
  exact isIrreducible_singleton.closure
end Mo328311

open Mo328311

theorem OMA.solution : type_of% @OMA.S_mo_328311.main := by
  classical
  intro n
  refine ⟨model n, model_irr n, ?_, ?_⟩
  · intro x hx
    rw [codim] at hx
    have hgood : (equiv n x).val ≤ A n := by
      rcases (equiv n x).property.1 with h | h
      · exact h
      · obtain ⟨k, hk⟩ := cCases _ h (equiv n x).property.2
        have hq : equiv n x = cc n k := Subtype.ext hk
        rw [hq, cc_height] at hx
        rw [hk]
        exact (cA k n).mpr (by exact_mod_cast hx)
    let z := (equiv n).symm (good n)
    have hz : equiv n z = good n := Equiv.apply_symm_apply _ _
    refine ⟨z, (closed_iff n z).mpr (hz ▸ goodmax n), ?_⟩
    apply specializes_iff_mem_closure.mp
    apply (eqspec n _ _).mpr
    rw [hz]
    exact hgood
  · let x := (equiv n).symm (cc n (n+1))
    have hx : equiv n x = cc n (n+1) := Equiv.apply_symm_apply _ _
    refine ⟨x, by rw [codim, hx, cc_height], ?_⟩
    rintro ⟨z, hz, hzx⟩
    have h := (eqspec n x z).mp (specializes_iff_mem_closure.mpr hzx)
    rw [hx] at h
    have hB : (equiv n z).val ≤ B := by
      rcases (equiv n z).property.1 with hA | hB
      · change Cpt (n+1) ≤ (equiv n z).val at h
        exact (Nat.not_succ_le_self n ((cA (n+1) n).mp (h.trans hA))).elim
      · exact hB
    obtain ⟨k, hk⟩ := cCases _ hB (equiv n z).property.2
    have he : equiv n z = cc n k := Subtype.ext hk
    have hm := (closed_iff n z).mp hz
    rw [he] at hm
    exact (not_le_of_gt (ccstrict n (Nat.lt_succ_self k))) (hm ((ccstrict n (Nat.lt_succ_self k)).le))
