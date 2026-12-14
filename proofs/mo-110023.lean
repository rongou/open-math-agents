import OMAStatements.S_mo_110023

/- Crux (the averaging step).
For every commutative ring R, every finite group G, every r and c in R
with c * (|G| : R) = 1, and every function A : G → GL₂(R), suppose that
for all g and h in G, A(g) A(h) and A(gh) agree over R/(r).
For each g define B(g) = c • ∑ h : G, A(gh) A(h)⁻¹ in the matrix ring.
Then for every g, B(g) and A(g) agree over R/(r), and for every g and h,
B(g) B(h) and B(gh) agree over R/(r²).
-/

open scoped BigOperators
open Matrix (GeneralLinearGroup)

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

private def reduce {R : Type*} [CommRing R] (r : R) :=
  (Ideal.Quotient.mk (Ideal.span {r})).mapMatrix (m := Fin 2)

private lemma reduce_eq {R : Type*} [CommRing R] (r : R) (X Y : Mat R) :
    reduce r X = reduce r Y ↔ ∃ Z : Mat R, X - Y = r • Z := by
  classical
  constructor
  · intro h
    have hj (i j : Fin 2) : ∃ z, (X - Y) i j = r * z := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq.mp
      exact congrFun (congrFun h i) j
    choose Z hZ using hj
    exact ⟨Z, Matrix.ext hZ⟩
  · rintro ⟨Z, hZ⟩
    ext i j
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr ⟨Z i j, congrFun (congrFun hZ i) j⟩

private def mean {R G : Type*} [CommRing R] [Fintype G]
    (c : R) (F : G → Mat R) : Mat R :=
  c • ∑ k, F k

private lemma mean_const {R G : Type*} [CommRing R] [Fintype G]
    (c : R) (hc : c * (Fintype.card G : R) = 1) (X : Mat R) :
    mean c (fun _ : G => X) = X := by
  simp [mean, ← Nat.cast_smul_eq_nsmul R, smul_smul, hc]

private lemma mean_sub {R G : Type*} [CommRing R] [Fintype G] (c : R)
    (F H : G → Mat R) :
    mean c (fun k => F k - H k) = mean c F - mean c H := by
  rw [mean, Finset.sum_sub_distrib, smul_sub]
  rfl

private lemma mean_mul_const {R G : Type*} [CommRing R] [Fintype G]
    (c : R) (F : G → Mat R) (X : Mat R) :
    mean c (fun k => F k * X) = mean c F * X := by
  simp [mean, Finset.sum_mul]

private lemma mean_const_mul {R G : Type*} [CommRing R] [Fintype G]
    (c : R) (F : G → Mat R) (X : Mat R) :
    mean c (fun k => X * F k) = X * mean c F := by
  simp [mean, Finset.mul_sum]

private def average {R G : Type*} [CommRing R] [Group G] [Fintype G]
    (c : R) (A : G → GeneralLinearGroup (Fin 2) R) (g : G) : Mat R :=
  mean c (fun k => (A (g * k) * (A k)⁻¹).val)

private lemma average_step {R G : Type*} [CommRing R] [Group G] [Fintype G]
    (r c : R) (hc : c * (Fintype.card G : R) = 1)
    (A : G → GeneralLinearGroup (Fin 2) R)
    (hA : ∀ g h, reduce r (A g * A h).val = reduce r (A (g * h)).val) :
    (∀ g, reduce r (average c A g) = reduce r (A g).val) ∧
    ∀ g h, reduce (r ^ 2) (average c A g * average c A h) =
      reduce (r ^ 2) (average c A (g * h)) := by
  classical
  let X (g k : G) : Mat R := (A (g * k) * (A k)⁻¹).val
  have hX (g k : G) : reduce r (X g k) = reduce r (A g).val := by
    change reduce r ((A (g * k)).val * ((A k)⁻¹).val) = _
    rw [map_mul, ← hA, ← map_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
  have hB (g : G) : reduce r (average c A g) = reduce r (A g).val := by
    have hm : ∃ Z : G → Mat R, ∀ k, X g k - (A g).val = r • Z k := by
      choose Z hZ using fun k => (reduce_eq r _ _).mp (hX g k)
      exact ⟨Z, hZ⟩
    obtain ⟨Z, hZ⟩ := hm
    apply (reduce_eq r _ _).mpr
    refine ⟨mean c Z, ?_⟩
    change mean c (X g) - (A g).val = _
    rw [← mean_const c hc (A g).val, ← mean_sub]
    simp only [hZ, mean, ← Finset.smul_sum, smul_smul, mul_comm c r]
  refine ⟨hB, fun g h => ?_⟩
  have hmean : mean c (fun k => X g (h * k)) = average c A g := by
    unfold mean average
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  have hprod (k : G) : X g (h * k) * X h k = X (g * h) k := by
    dsimp only [X]
    rw [← Units.val_mul, ← mul_assoc g h k]
    congr 1
    group
  -- The two factors average to B(g) and B(h). Their product averages to B(gh).
  have hid :
      mean c (fun k => (X g (h * k) - average c A g) * (X h k - average c A h)) =
        average c A (g * h) - average c A g * average c A h := by
    simp only [sub_mul, mul_sub, mean_sub, mean_mul_const, mean_const_mul, hprod, hmean,
      mean_const c hc, show mean c (X h) = average c A h from rfl,
      show mean c (X (g * h)) = average c A (g * h) from rfl, sub_self, sub_zero]
  choose U hU using fun k => (reduce_eq r _ _).mp ((hX g (h * k)).trans (hB g).symm)
  choose V hV using fun k => (reduce_eq r _ _).mp ((hX h k).trans (hB h).symm)
  apply (reduce_eq (r ^ 2) _ _).mpr
  refine ⟨-mean c (fun k => U k * V k), ?_⟩
  apply neg_injective
  rw [neg_sub, ← hid, smul_neg, neg_neg]
  simp only [hU, hV, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, mean,
    ← Finset.smul_sum, smul_smul, mul_comm c (r ^ 2)]

private noncomputable abbrev coeffZero (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    WittVector p k →+* k := WittVector.constantCoeff

private lemma reduce_witt_iff {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] (n : ℕ)
    (X Y : Mat (WittVector p k)) :
    reduce ((p : WittVector p k) ^ n) X = reduce ((p : WittVector p k) ^ n) Y ↔
      ∀ i j m, m < n → (X i j).coeff m = (Y i j).coeff m := by
  change (X.map (Ideal.Quotient.mk _) = Y.map (Ideal.Quotient.mk _)) ↔ _
  rw [← Matrix.ext_iff]
  simp only [Matrix.map_apply, Ideal.Quotient.eq,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]

set_option maxHeartbeats 800000 in
private lemma witt_lift {p : ℕ} [Fact p.Prime] {k G : Type*}
    [Field k] [CharP k p] [PerfectRing k p] [Group G] [Fintype G]
    (hcard : ¬ p ∣ Fintype.card G) (ρ : G →* GeneralLinearGroup (Fin 2) k) :
    ∃ τ : G →* GeneralLinearGroup (Fin 2) (WittVector p k),
      (GeneralLinearGroup.map (coeffZero p k)).comp τ = ρ := by
  classical
  let R := WittVector p k
  let π := coeffZero p k
  let P (n : ℕ) : Mat R →+* _ := reduce ((p : R) ^ n)
  have hcongr (n : ℕ) (X Y : Mat R) :
      P n X = P n Y ↔ ∀ i j m, m < n → (X i j).coeff m = (Y i j).coeff m :=
    reduce_witt_iff n X Y
  have hmono {m n : ℕ} (hmn : m ≤ n) {X Y : Mat R} (h : P n X = P n Y) :
      P m X = P m Y :=
    (hcongr m X Y).mpr fun i j l hl => (hcongr n X Y).mp h i j l (lt_of_lt_of_le hl hmn)
  have hfirst (X Y : Mat R) : P 1 X = P 1 Y ↔ π.mapMatrix X = π.mapMatrix Y := by
    rw [hcongr, ← Matrix.ext_iff]
    simp [π, WittVector.constantCoeff_apply]
  have hu : IsUnit (Fintype.card G : R) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change π (Fintype.card G : R) ≠ 0
    simpa [CharP.cast_eq_zero_iff] using hcard
  obtain ⟨u, hu⟩ := hu
  let c : R := ↑u⁻¹
  have hc : c * (Fintype.card G : R) = 1 := by
    rw [← hu]
    exact u.inv_mul
  have toGL (X : Mat R) (g : G) (hX : π.mapMatrix X = (ρ g).val) :
      ∃ A : GeneralLinearGroup (Fin 2) R, A.val = X := by
    have hd : IsUnit X.det := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change π X.det ≠ 0
      rw [RingHom.map_det]
      rw [hX]
      exact GeneralLinearGroup.det_ne_zero (ρ g)
    exact ⟨GeneralLinearGroup.mk'' X hd, rfl⟩
  let Approx (n : ℕ) := {A : G → GeneralLinearGroup (Fin 2) R //
    (∀ g, π.mapMatrix (A g).val = (ρ g).val) ∧
    ∀ g h, P (n + 1) ((A g).val * (A h).val) = P (n + 1) (A (g * h)).val}
  have init : Nonempty (Approx 0) := by
    have hlift (g : G) : ∃ X : Mat R, π.mapMatrix X = (ρ g).val := by
      refine ⟨fun i j => WittVector.mk p (fun _ => ρ g i j), ?_⟩
      ext i j
      rfl
    choose X hX using hlift
    choose A hA using fun g => toGL (X g) g (hX g)
    have hr (g : G) : π.mapMatrix (A g).val = (ρ g).val := by rw [hA, hX]
    refine ⟨⟨A, hr, fun g h => ?_⟩⟩
    apply (hfirst _ _).mpr
    rw [map_mul, hr, hr, hr, map_mul]
    rfl
  have step (n : ℕ) (A : Approx n) :
      ∃ B : Approx (n + 1), ∀ g, P (n + 1) (B.val g).val = P (n + 1) (A.val g).val := by
    obtain ⟨hclose, hmul⟩ := average_step ((p : R) ^ (n + 1)) c hc A.val A.property.2
    have hclose' (g : G) :
        P (n + 1) (average c A.val g) = P (n + 1) (A.val g).val := hclose g
    have hr (g : G) : π.mapMatrix (average c A.val g) = (ρ g).val :=
      ((hfirst _ _).mp (hmono (by omega) (hclose' g))).trans (A.property.1 g)
    choose B hB using fun g => toGL (average c A.val g) g (hr g)
    refine ⟨⟨B, fun g => by rw [hB, hr], fun g h => ?_⟩, fun g => by rw [hB, hclose']⟩
    rw [hB, hB, hB]
    have hm : P ((n + 1) * 2) (average c A.val g * average c A.val h) =
        P ((n + 1) * 2) (average c A.val (g * h)) := by
      have he : (p : R) ^ ((n + 1) * 2) = ((p : R) ^ (n + 1)) ^ 2 := pow_mul _ _ _
      change reduce ((p : R) ^ ((n + 1) * 2)) _ = reduce ((p : R) ^ ((n + 1) * 2)) _
      rw [he]
      exact hmul g h
    exact hmono (by omega) hm
  choose next hnext using step
  let seq : (n : ℕ) → Approx n := Nat.rec (Classical.choice init) next
  let W (n : ℕ) (g : G) : Mat R := (seq n |>.val g).val
  have hseq {m n : ℕ} (hmn : m ≤ n) (g : G) : P (m + 1) (W n g) = P (m + 1) (W m g) := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hs : P (n + 1) (W (n + 1) g) = P (n + 1) (W n g) := hnext n (seq n) g
      exact (hmono (Nat.succ_le_succ hn) hs).trans ih
  -- The coefficient at index n stabilizes at stage n.
  let L (g : G) : Mat R := fun i j => WittVector.mk p (fun n => (W n g i j).coeff n)
  have hlim (n : ℕ) (g : G) : P (n + 1) (L g) = P (n + 1) (W n g) := by
    apply (hcongr _ _ _).mpr
    intro i j m hm
    exact ((hcongr _ _ _).mp (hseq (Nat.le_of_lt_succ hm) g) i j m (Nat.lt_succ_self m)).symm
  have hL (g : G) : π.mapMatrix (L g) = (ρ g).val :=
    ((hfirst _ _).mp (hlim 0 g)).trans ((seq 0).property.1 g)
  choose B hB using fun g => toGL (L g) g (hL g)
  have hmul (g h : G) : L (g * h) = L g * L h := by
    ext i j m
    apply (hcongr (m + 1) _ _).mp ?_ i j m (Nat.lt_succ_self m)
    rw [hlim, map_mul, hlim, hlim, ← map_mul]
    exact ((seq m).property.2 g h).symm
  refine ⟨MonoidHom.mk' B (fun g h => Units.ext ?_), ?_⟩
  · change (B (g * h)).val = (B g).val * (B h).val
    rw [hB, hB, hB, hmul]
  · apply MonoidHom.ext
    intro g
    apply Units.ext
    change π.mapMatrix (B g).val = (ρ g).val
    rw [hB, hL]

open OMA.S_mo_110023

private lemma witt_charZero {p : ℕ} [hp : Fact p.Prime] (k : Type*)
    [Field k] [CharP k p] [PerfectRing k p] : CharZero (WittVector p k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
  intro q hq hz
  have hz' : (q : k) = 0 := by simpa using congrArg (coeffZero p k) hz
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp
    ((CharP.cast_eq_zero_iff k p q).mp hz')
  subst q
  exact WittVector.p_nonzero p k hz

private lemma exceptional_card {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 < p)
    (ρ : AbsoluteGaloisGroup →* GeneralLinearGroup (Fin 2) (ResidualCoefficients p))
    [Finite ρ.range] (he : HasExceptionalProjectiveImage ρ) : ¬ p ∣ Nat.card ρ.range := by
  classical
  let F := ResidualCoefficients p
  let π : GeneralLinearGroup (Fin 2) F →* _ := Matrix.ProjGenLinGroup.mk
  have : CharP F p := charP_of_injective_algebraMap' (ZMod p) p
  have hsize : Nat.card (π.comp ρ).range ∣ Nat.factorial 5 := by
    unfold HasExceptionalProjectiveImage at he
    rcases he with h | h | h
    · obtain ⟨e⟩ := h
      rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
      norm_num
    · obtain ⟨e⟩ := h
      rw [Nat.card_congr e.toEquiv, Nat.card_perm]
      norm_num
    · obtain ⟨e⟩ := h
      rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
      norm_num
  intro hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have hgp : g ^ p = 1 := by simpa only [hg] using pow_orderOf_eq_one g
  let z : (π.comp ρ).range :=
    ⟨π g.val, by
      obtain ⟨x, hx⟩ := g.property
      exact ⟨x, congrArg π hx⟩⟩
  have hgp' : g.val ^ p = 1 := by
    exact congrArg (fun x : ρ.range => x.val) hgp
  have hzp : z ^ p = 1 := by
    apply Subtype.ext
    change π g.val ^ p = 1
    rw [← map_pow, hgp', map_one]
  have hz : orderOf z = 1 := by
    rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hzp) with hz | hz
    · exact hz
    · have ha := (orderOf_dvd_natCard z).trans hsize
      rw [hz] at ha
      exact (not_le_of_gt hp5 (hp.out.dvd_factorial.mp ha)).elim
  have hz' : π g.val = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp hz)
  obtain ⟨u, hu⟩ := (Matrix.ProjGenLinGroup.mk_eq_mk_iff
      (g₁ := (1 : GeneralLinearGroup (Fin 2) F)) (g₂ := g.val)).mp (by simpa using hz'.symm)
  simp only [one_mul] at hu
  have hs : GeneralLinearGroup.scalar (Fin 2) (u ^ p) = 1 := by
    rw [map_pow, hu, hgp']
  have huf : (u.val : F) ^ p = 1 := by
    have hh := congrArg (fun a : GeneralLinearGroup (Fin 2) F => a.val 0 0) hs
    change (GeneralLinearGroup.scalar (Fin 2) (u ^ p)).val 0 0 = (1 : Mat F) 0 0 at hh
    simpa only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Units.val_pow_eq_pow_val] using hh
  have hus : (u.val - 1) ^ p = 0 := by rw [sub_pow_char, huf, one_pow, sub_self]
  have hu1 : u = 1 := Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hus))
  have hg1 : g = 1 := Subtype.ext (by simpa [hu1] using hu.symm)
  exact hp.out.ne_one (by rw [← hg, hg1, orderOf_one])

theorem OMA.solution : type_of% @OMA.S_mo_110023.main := by
  classical
  intro p hp hp5 N q hpN hq hqN χ f ρ hatt hodd hunram hopen he
  let F := ResidualCoefficients p
  let G := ρ.range
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    have h : (AlgebraicClosure.instAlgebra ℚ : Algebra ℚ (AlgebraicClosure ℚ)) =
        (inferInstance : Algebra ℚ (AlgebraicClosure ℚ)) := Subsingleton.elim _ _
    exact Eq.mp (congrArg (fun a => @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ a) h)
      (AlgebraicClosure.isAlgebraic ℚ)
  have : IsGalois ℚ (AlgebraicClosure ℚ) :=
    isGalois_iff.mpr ⟨inferInstance, normal_iff.mpr fun x =>
      ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩⟩
  have : Finite (AbsoluteGaloisGroup ⧸ ρ.ker) :=
    Subgroup.quotient_finite_of_isOpen ρ.ker hopen
  have : Finite G := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  let : Fintype G := Fintype.ofFinite G
  have hcard : ¬ p ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact exceptional_card hp5 ρ he
  -- The entries of the finite image generate a finite coefficient field.
  let s : Set F := Set.range fun v : G × Fin 2 × Fin 2 => v.1.val.val v.2.1 v.2.2
  let k := IntermediateField.adjoin (ZMod p) s
  have : Finite s := (Set.finite_range _).to_subtype
  have : FiniteDimensional (ZMod p) k :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : Finite k := Module.finite_of_finite (ZMod p)
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  let e : k →+* F := k.subtype
  let M (g : G) : Mat k :=
    fun i j => ⟨g.val.val i j, IntermediateField.subset_adjoin _ _ ⟨⟨g, i, j⟩, rfl⟩⟩
  have hM (g : G) : e.mapMatrix (M g) = g.val.val := rfl
  have hinj : Function.Injective (e.mapMatrix (m := Fin 2)) := by
    intro A B hab
    exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun hab i) j)
  let ψ : G →* GL (Fin 2) k :=
    MonoidHom.toHomUnits
      { toFun := M
        map_one' := hinj (by rw [hM, map_one]; rfl)
        map_mul' := fun g h => hinj (by rw [hM, map_mul, hM, hM]; rfl) }
  have hψ (g : G) : GeneralLinearGroup.map e (ψ g) = g.val := Units.ext (hM g)
  obtain ⟨τ, hτ⟩ := witt_lift hcard ψ
  let R := WittVector p k
  have : CharZero R := witt_charZero k
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
    rw [hmax]
    infer_instance
  let res : IsLocalRing.ResidueField R ≃+* k :=
    (Ideal.quotEquivOfEq hmax).trans WittVector.quotientPEquiv
  have : Finite (IsLocalRing.ResidueField R) := Finite.of_equiv k res.symm.toEquiv
  let ι := e.comp res.toRingHom
  have hr : ι.comp (IsLocalRing.residue R) = e.comp (coeffZero p k) := by
    apply RingHom.ext
    intro x
    change e (WittVector.quotientPEquiv ((Ideal.quotEquivOfEq hmax) (Ideal.Quotient.mk _ x))) = _
    rw [Ideal.quotEquivOfEq_mk]
    rfl
  let lift := τ.comp ρ.rangeRestrict
  have hl : (GeneralLinearGroup.map (ι.comp (IsLocalRing.residue R))).comp lift = ρ := by
    rw [hr, GeneralLinearGroup.map_comp]
    ext g : 1
    change GeneralLinearGroup.map e ((GeneralLinearGroup.map (coeffZero p k)).comp τ
      (ρ.rangeRestrict g)) = ρ g
    rw [hτ, hψ]
    rfl
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, lift, hl, ?_⟩
  ext g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hh := DFunLike.congr_fun hl g
    rw [MonoidHom.comp_apply, hg, map_one] at hh
    exact hh.symm
  · intro hg
    have hh : ρ.rangeRestrict g = 1 := Subtype.ext hg
    change τ (ρ.rangeRestrict g) = 1
    rw [hh, map_one]
