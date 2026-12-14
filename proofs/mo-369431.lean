import OMAStatements.S_mo_369431

/-
Crux (normal decomposition). For every prime p, commutative ring A, field k,
ring homomorphism q : A →+* k, Z : ZinkRing p q, natural number n, and submodule
L ≤ A^n, write W = Z.ring and Q = displaySubmodule Z L. For every set T ⊆ Fin n
and W-linear isomorphism e : W^n ≃ W^n satisfying
  ∀ x ∈ W^n, x ∈ Q ↔ ∀ i ∉ T, Z.first (e⁻¹ x)_i = 0,
every display on Q has an invertible matrix G whose column at i is F₁(e δᵢ)
for i ∈ T and F(e δᵢ) for i ∉ T, where δᵢ is the ith coordinate vector.
For every x ∈ W^n, F(x) = G a where aᵢ is p σ(cᵢ) for i ∈ T and σ(cᵢ)
for i ∉ T, and c = e⁻¹ x. For every x ∈ Q, F₁(x) = G b where bᵢ is σ(cᵢ)
for i ∈ T and the unique y ∈ W with V(y) = cᵢ for i ∉ T. Here σ is
Witt Frobenius and V is Verschiebung. Conversely, for every invertible G
over W the two formulas define a display on Q.
-/

open OMA.S_mo_369431 Module
open scoped BigOperators

noncomputable section

namespace OMA.DisplayLift

variable {p : ℕ} [Fact p.Prime]
variable {A B k : Type*} [CommRing A] [CommRing B] [Field k]

private theorem map_section {q : A →+* k} (Z : ZinkRing p q) (x : WittVector p k) :
    WittVector.map q (Z.sectionMap x) = x :=
  DFunLike.congr_fun Z.section_spec x

private theorem section_mem {q : A →+* k} (Z : ZinkRing p q) (x : WittVector p k) :
    Z.sectionMap x ∈ Z.ring := by
  rw [Z.mem_ring, map_section, sub_self]
  exact ⟨0, fun i _ => WittVector.zero_coeff p A i⟩

private def sectionAt {q : A →+* k} (Z : ZinkRing p q) :
    WittVector p k →+* Z.ring :=
  Z.sectionMap.codRestrict Z.ring (section_mem Z)

private theorem first_surj {q : A →+* k} (Z : ZinkRing p q) :
    Function.Surjective Z.first := by
  intro a
  let t := Z.sectionMap (WittVector.teichmuller p (q a))
  let z := WittVector.teichmuller p (a - t.coeff 0)
  have hz : WittVector.map q z = 0 := by
    apply WittVector.ext
    intro i
    cases i with
    | zero =>
      rw [WittVector.map_coeff, WittVector.zero_coeff, WittVector.teichmuller_coeff_zero,
        map_sub, sub_eq_zero]
      simpa only [t, WittVector.map_coeff, WittVector.teichmuller_coeff_zero] using
        (congrArg (fun x : WittVector p k => x.coeff 0)
          (map_section Z (WittVector.teichmuller p (q a)))).symm
    | succ i =>
      rw [WittVector.map_coeff, WittVector.zero_coeff,
        WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _), map_zero]
  have hzm : z ∈ Z.ring := by
    rw [Z.mem_ring, hz, map_zero, sub_zero]
    exact ⟨1, fun i hi => WittVector.teichmuller_coeff_pos p _ i hi⟩
  refine ⟨⟨t + z, Z.ring.add_mem (section_mem Z _) hzm⟩, ?_⟩
  change (t + z).coeff 0 = a
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
  abel

private def vAt {q : A →+* k} (Z : ZinkRing p q) : Z.ring →+ Z.ring where
  toFun x := ⟨WittVector.verschiebung x.val, Z.verschiebung_mem _ x.property⟩
  map_zero' := Subtype.ext (map_zero WittVector.verschiebung)
  map_add' x y := Subtype.ext (map_add WittVector.verschiebung x.val y.val)

private theorem vAt_inj {q : A →+* k} (Z : ZinkRing p q) :
    Function.Injective (vAt Z) :=
  fun _ _ h => Subtype.ext (WittVector.verschiebung_injective p A (congrArg Subtype.val h))

private theorem vAt_exists {q : A →+* k} (Z : ZinkRing p q) (x : Z.ring)
    (hx : Z.first x = 0) : ∃ y, vAt Z y = x := by
  let y := WittVector.mk p (fun i => x.val.coeff (i + 1))
  have hy : WittVector.verschiebung y = x.val := by
    apply WittVector.ext
    intro i
    cases i with
    | zero => exact (WittVector.verschiebung_coeff_zero y).trans hx.symm
    | succ i => simp [WittVector.verschiebung_coeff_succ, y]
  let t := Z.sectionMap (WittVector.map q y)
  have ht := Z.verschiebung_mem _ (section_mem Z (WittVector.map q y))
  have hm : WittVector.map q (WittVector.verschiebung t) = WittVector.map q x.val := by
    rw [WittVector.map_verschiebung, map_section, ← hy, WittVector.map_verschiebung]
  have hd := (Z.mem_ring _).mp (Z.ring.sub_mem x.property ht)
  rw [map_sub, hm, sub_self, map_zero, sub_zero] at hd
  obtain ⟨N, hN⟩ := hd
  have hyt : y ∈ Z.ring := by
    rw [Z.mem_ring]
    refine ⟨N, fun i hi => ?_⟩
    have hh := hN (i + 1) (hi.trans (Nat.le_succ i))
    rw [← hy, ← map_sub, WittVector.verschiebung_coeff_add_one] at hh
    exact hh
  exact ⟨⟨y, hyt⟩, Subtype.ext hy⟩

private def vInv {q : A →+* k} (Z : ZinkRing p q) (x : RingHom.ker Z.first) :
    Z.ring := (vAt_exists Z x.val x.property).choose

private theorem v_vInv {q : A →+* k} (Z : ZinkRing p q) (x : RingHom.ker Z.first) :
    vAt Z (vInv Z x) = x.val := (vAt_exists Z x.val x.property).choose_spec

private theorem first_vAt {q : A →+* k} (Z : ZinkRing p q) (x : Z.ring) :
    Z.first (vAt Z x) = 0 := WittVector.verschiebung_coeff_zero x.val

private theorem vAt_proj {q : A →+* k} (Z : ZinkRing p q) (x y : Z.ring) :
    vAt Z (x * Z.frob y) = vAt Z x * y :=
  Subtype.ext (WittVector.verschiebung_mul_frobenius x.val y.val)

private theorem v_frob {q : A →+* k} (Z : ZinkRing p q) (a : Z.ring) :
    vAt Z (Z.frob a) = vAt Z 1 * a := by
  simpa only [one_mul] using vAt_proj Z 1 a

private theorem frob_vAt {q : A →+* k} (Z : ZinkRing p q) (x : Z.ring) :
    Z.frob (vAt Z x) = x * (p : Z.ring) :=
  Subtype.ext (WittVector.frobenius_verschiebung x.val)

private theorem red_surj (f : A →+* B) (hf : Function.Surjective f) (q : B →+* k)
    (Z : ZinkRing p (q.comp f)) (Z' : ZinkRing p q)
    (h : ∀ w ∈ Z.ring, WittVector.map f w ∈ Z'.ring) :
    Function.Surjective ((WittVector.map f).restrict Z.ring Z'.ring h) := by
  intro w
  let t := Z.sectionMap (WittVector.map q w.val)
  let d := w.val - WittVector.map f t
  have hmap : WittVector.map q (WittVector.map f t) = WittVector.map q w.val := by
    have ht := map_section Z (WittVector.map q w.val)
    apply WittVector.ext
    intro i
    simpa only [WittVector.map_coeff, RingHom.comp_apply] using congrArg (fun x : WittVector p k => x.coeff i) ht
  have hqd : WittVector.map q d = 0 := by simp only [d, map_sub, hmap, sub_self]
  have hdm : d ∈ Z'.ring := Z'.ring.sub_mem w.property (h t (section_mem Z _))
  obtain ⟨N, hN⟩ := (Z'.mem_ring d).mp hdm
  simp only [hqd, map_zero, sub_zero] at hN
  let x := WittVector.mk p (fun i => if i < N then (hf (d.coeff i)).choose else 0)
  have hx : WittVector.map f x = d := by
    apply WittVector.ext
    intro i
    rw [WittVector.map_coeff, WittVector.coeff_mk]
    split
    · exact (hf _).choose_spec
    · rw [map_zero, hN _ (by omega)]
  have hqx : WittVector.map (q.comp f) x = 0 := by
    apply WittVector.ext
    intro i
    have hi := congrArg (fun x : WittVector p k => x.coeff i) (show
        WittVector.map q (WittVector.map f x) = 0 from hx ▸ hqd)
    rw [WittVector.map_coeff, RingHom.comp_apply]
    simpa only [WittVector.map_coeff] using hi
  have hxm : x ∈ Z.ring := by
    rw [Z.mem_ring, hqx, map_zero, sub_zero]
    exact ⟨N, fun i hi => by simp [x, Nat.not_lt.mpr hi]⟩
  refine ⟨⟨x + t, Z.ring.add_mem hxm (section_mem Z _)⟩, Subtype.ext ?_⟩
  change WittVector.map f (x + t) = w.val
  simp [hx, d]

-- In the ring of triples below, the deviations from the first coordinate
-- multiply to zero across the two ideals. This makes the sum of deviations
-- a ring homomorphism and reduces the Witt product to coordinate projections.
private theorem witt_mul_zero (I J : Ideal A)
    (hIJ : ∀ a ∈ I, ∀ b ∈ J, a * b = 0) (x y : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ I) (hy : ∀ i, y.coeff i ∈ J) : x * y = 0 := by
  let T : Subring (A × A × A) :=
    { carrier := {r | r.2.1 - r.1 ∈ I ∧ r.2.2 - r.1 ∈ J}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        constructor
        · change a.2.1 + b.2.1 - (a.1 + b.1) ∈ I
          rw [show a.2.1 + b.2.1 - (a.1 + b.1) = (a.2.1 - a.1) + (b.2.1 - b.1) by ring]
          exact I.add_mem ha hb
        · change a.2.2 + b.2.2 - (a.1 + b.1) ∈ J
          rw [show a.2.2 + b.2.2 - (a.1 + b.1) = (a.2.2 - a.1) + (b.2.2 - b.1) by ring]
          exact J.add_mem ha' hb'
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        constructor
        · change -a.2.1 - -a.1 ∈ I
          rw [show -a.2.1 - -a.1 = -(a.2.1 - a.1) by ring]
          exact I.neg_mem ha
        · change -a.2.2 - -a.1 ∈ J
          rw [show -a.2.2 - -a.1 = -(a.2.2 - a.1) by ring]
          exact J.neg_mem ha'
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        constructor
        · change a.2.1 * b.2.1 - a.1 * b.1 ∈ I
          rw [show a.2.1 * b.2.1 - a.1 * b.1 =
            b.2.1 * (a.2.1 - a.1) + a.1 * (b.2.1 - b.1) by ring]
          exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
        · change a.2.2 * b.2.2 - a.1 * b.1 ∈ J
          rw [show a.2.2 * b.2.2 - a.1 * b.1 =
            b.2.2 * (a.2.2 - a.1) + a.1 * (b.2.2 - b.1) by ring]
          exact J.add_mem (J.mul_mem_left _ ha') (J.mul_mem_left _ hb') }
  let a : T →+* A := (RingHom.fst A (A × A)).comp T.subtype
  let b : T →+* A := (RingHom.fst A A).comp ((RingHom.snd A (A × A)).comp T.subtype)
  let c : T →+* A := (RingHom.snd A A).comp ((RingHom.snd A (A × A)).comp T.subtype)
  let s : T →+* A :=
    { toFun := fun r => b r + c r - a r
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun r t => by simp only [map_add]; ring
      map_mul' := fun r t => by
        have hr : b r - a r ∈ I ∧ c r - a r ∈ J := r.property
        have ht : b t - a t ∈ I ∧ c t - a t ∈ J := t.property
        simp only [map_mul]
        linear_combination -(hIJ _ hr.1 _ ht.2) - (hIJ _ ht.1 _ hr.2) }
  let x' : WittVector p T := WittVector.mk p (fun i =>
    ⟨(0, x.coeff i, 0), by exact ⟨by simpa using hx i, by simp⟩⟩)
  let y' : WittVector p T := WittVector.mk p (fun i =>
    ⟨(0, 0, y.coeff i), by exact ⟨by simp, by simpa using hy i⟩⟩)
  have hx₀ : WittVector.map a x' = 0 := by ext i; simp [a, x', WittVector.zero_coeff]
  have hy₁ : WittVector.map b y' = 0 := by ext i; simp [b, y', WittVector.zero_coeff]
  have hx₂ : WittVector.map c x' = 0 := by ext i; simp [c, x', WittVector.zero_coeff]
  have h₀ : WittVector.map a (x' * y') = 0 := by simp [hx₀]
  have h₁ : WittVector.map b (x' * y') = 0 := by simp [hy₁]
  have h₂ : WittVector.map c (x' * y') = 0 := by simp [hx₂]
  have hz : x' * y' = 0 := by
    apply WittVector.ext
    intro i
    rw [WittVector.zero_coeff]
    apply Subtype.ext
    apply Prod.ext
    · change a ((x' * y').coeff i) = 0
      simpa only [WittVector.map_coeff, WittVector.zero_coeff] using
        congrArg (fun z : WittVector p A => z.coeff i) h₀
    · apply Prod.ext
      · change b ((x' * y').coeff i) = 0
        simpa only [WittVector.map_coeff, WittVector.zero_coeff] using
          congrArg (fun z : WittVector p A => z.coeff i) h₁
      · change c ((x' * y').coeff i) = 0
        simpa only [WittVector.map_coeff, WittVector.zero_coeff] using
          congrArg (fun z : WittVector p A => z.coeff i) h₂
  have hxs : WittVector.map s x' = x := by ext i; simp [s, a, b, c, x']
  have hys : WittVector.map s y' = y := by ext i; simp [s, a, b, c, y']
  rw [← hxs, ← hys, ← map_mul, hz, map_zero]

private theorem witt_mul_mem (I J : Ideal A) (x y : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ I) (hy : ∀ i, y.coeff i ∈ J) :
    ∀ i, (x * y).coeff i ∈ I * J := by
  let f := Ideal.Quotient.mk (I * J)
  have H : ∀ a ∈ I.map f, ∀ b ∈ J.map f, a * b = 0 := by
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := (Ideal.mem_map_iff_of_surjective f
      Ideal.Quotient.mk_surjective).mp ha
    obtain ⟨b', hb', rfl⟩ := (Ideal.mem_map_iff_of_surjective f
      Ideal.Quotient.mk_surjective).mp hb
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul ha' hb')
  have hxy := witt_mul_zero (I.map f) (J.map f) H (WittVector.map f x)
    (WittVector.map f y) (fun i => by rw [WittVector.map_coeff]; exact Ideal.mem_map_of_mem _ (hx i))
    (fun i => by rw [WittVector.map_coeff]; exact Ideal.mem_map_of_mem _ (hy i))
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [← map_mul, WittVector.map_coeff, WittVector.zero_coeff] using
    congrArg (fun z : WittVector p (A ⧸ (I * J)) => z.coeff i) hxy

private theorem witt_nilpotent (I : Ideal A) (hI : IsNilpotent I) (x : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ I) : IsNilpotent x := by
  have H (n : ℕ) : ∀ i, (x ^ n).coeff i ∈ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact witt_mul_mem _ _ _ _ ih hx
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, WittVector.ext fun i => ?_⟩
  simpa [hn, WittVector.zero_coeff] using H n i

private theorem first_reflects_unit {q : A →+* k} [IsLocalRing A] [IsArtinianRing A]
    [CharP k p] (Z : ZinkRing p q) (hres : RingHom.ker q = IsLocalRing.maximalIdeal A)
    (x : Z.ring) (hx : q (Z.first x) ≠ 0) :
    IsUnit x := by
  let t := WittVector.map q x.val
  let s := sectionAt Z t
  have hs : IsUnit s := (WittVector.isUnit_of_coeff_zero_ne_zero t hx).map (sectionAt Z)
  have hn : IsNilpotent (x - s) := by
    have hnil : IsNilpotent (nilradical A) := IsArtinianRing.isNilpotent_nilradical
    have hker : WittVector.map q (x - s).val = 0 := by
      change WittVector.map q (x.val - Z.sectionMap t) = 0
      rw [map_sub, map_section, sub_self]
    have hcoeff (i : ℕ) : (x - s).val.coeff i ∈ nilradical A := by
      rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal, ← hres]
      exact (WittVector.map_coeff q _ i).symm.trans (by rw [hker, WittVector.zero_coeff])
    obtain ⟨n, h⟩ := witt_nilpotent (nilradical A) hnil (x - s).val hcoeff
    exact ⟨n, Subtype.ext h⟩
  simpa using hn.isUnit_add_right_of_commute hs (Commute.all _ _)

private theorem coordinate_surj (f : A →+* B) (hf : Function.Surjective f) (n : ℕ) :
    Function.Surjective (coordMap f n) := by
  intro x
  exact ⟨fun i => (hf (x i)).choose, funext fun i => (hf (x i)).choose_spec⟩

private theorem coordinate_mulVec {n : ℕ} (f : A →+* B)
    (M : Matrix (Fin n) (Fin n) A) (c : Fin n → A) :
    coordMap f n (M.mulVec c) = (f.mapMatrix M).mulVec (coordMap f n c) := by
  funext i
  change f (∑ j, M i j * c j) = ∑ j, f (M i j) * f (c j)
  simp only [map_sum, map_mul]

private theorem mulVec_cols {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (c : Fin n → A) :
    M.mulVec c = ∑ j, c j • M.col j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private theorem coord_col {n : ℕ} (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) (j : Fin n) :
    coordMap f n (M.col j) = (f.mapMatrix M).col j := rfl

private def transfer {n : ℕ} (f : A →+* B) (P : (Fin n → A) →ₗ[A] Fin n → A) :
    (Fin n → B) →ₗ[B] Fin n → B :=
  Matrix.toLin' (f.mapMatrix (LinearMap.toMatrix' P))

private theorem transfer_coord {n : ℕ} (f : A →+* B) (P : (Fin n → A) →ₗ[A] Fin n → A)
    (x : Fin n → A) : transfer f P (coordMap f n x) = coordMap f n (P x) := by
  rw [transfer, Matrix.toLin'_apply, ← coordinate_mulVec, ← Matrix.toLin'_apply,
    ← LinearMap.toMatrix'_symm, LinearEquiv.symm_apply_apply]

private theorem transfer_idem {n : ℕ} (f : A →+* B) (hf : Function.Surjective f)
    (P : (Fin n → A) →ₗ[A] Fin n → A) (hP : ∀ x, P (P x) = P x) :
    IsIdempotentElem (transfer f P) := by
  change transfer f P * transfer f P = transfer f P
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := coordinate_surj f hf n y
  change transfer f P (transfer f P (coordMap f n x)) = transfer f P (coordMap f n x)
  rw [transfer_coord, transfer_coord, hP]

private theorem unit_matrix_of_surj {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (h : Function.Surjective M.mulVec) : IsUnit M := by
  obtain ⟨g, hg⟩ := (Matrix.toLin' M).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  let N := LinearMap.toMatrix' g
  have hMN : M * N = 1 := by
    have hh := congrArg (LinearMap.toMatrix' (R := A)) hg
    rw [LinearMap.toMatrix'_comp] at hh
    change LinearMap.toMatrix' (Matrix.toLin' M) * N = LinearMap.toMatrix' 1 at hh
    rwa [← LinearMap.toMatrix'_symm, LinearEquiv.apply_symm_apply, LinearMap.toMatrix'_one] at hh
  apply (Matrix.isUnit_iff_isUnit_det M).2
  have hd := congrArg Matrix.det hMN
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact IsUnit.of_mul_eq_one _ hd

private def equivMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (hM : IsUnit M) :
    (Fin n → A) ≃ₗ[A] (Fin n → A) := by
  let N := (↑(hM.unit⁻¹) : Matrix (Fin n) (Fin n) A)
  have hMN : M * N = 1 := by rw [← hM.unit_spec]; exact hM.unit.val_inv
  have hNM : N * M = 1 := by rw [← hM.unit_spec]; exact hM.unit.inv_val
  exact LinearEquiv.ofLinear (Matrix.toLin' M) (Matrix.toLin' N)
    (by rw [← Matrix.toLin'_mul, hMN, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, hNM, Matrix.toLin'_one])

private theorem equivMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (hM : IsUnit M)
    (x : Fin n → A) : equivMatrix M hM x = M.mulVec x := rfl

private theorem span_cols_eq_range {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    Submodule.span A (Set.range M.col) = (Matrix.toLin' M).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec_single]
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.toLin'_apply, mulVec_cols]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem span_cols_of_unit {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (hM : IsUnit M) :
    Submodule.span A (Set.range M.col) = ⊤ := by
  rw [span_cols_eq_range, LinearMap.range_eq_top]
  exact (equivMatrix M hM).surjective

private theorem unit_matrix_of_span {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (h : Submodule.span A (Set.range M.col) = ⊤) : IsUnit M := by
  rw [span_cols_eq_range, LinearMap.range_eq_top] at h
  exact unit_matrix_of_surj M h

private theorem basis_matrix_unit {n : ℕ} (b : Basis (Fin n) k (Fin n → k)) :
    IsUnit (Matrix.of fun i j => b j i) := by
  apply unit_matrix_of_span
  exact b.span_eq

private theorem residue_basis {n : ℕ} (P : (Fin n → k) →ₗ[k] Fin n → k)
    (hP : IsIdempotentElem P) :
    ∃ (T : Finset (Fin n)) (b : Basis (Fin n) k (Fin n → k)),
      ∀ i, P (b i) = if i ∈ T then b i else 0 := by
  classical
  let U := P.range
  let V := P.ker
  have hUV : IsCompl U V := LinearMap.IsIdempotentElem.isCompl hP
  let bU := Module.Free.chooseBasis k U
  let bV := Module.Free.chooseBasis k V
  let b₀ := (bU.prod bV).map (U.prodEquivOfIsCompl V hUV)
  let e := Fintype.equivOfCardEq (β := Fin n)
    ((Module.finrank_eq_card_basis b₀).symm.trans (by simp))
  let b : Basis (Fin n) k (Fin n → k) := b₀.reindex e
  let T : Finset (Fin n) := Finset.univ.filter (fun i => ∃ j, e.symm i = Sum.inl j)
  refine ⟨T, b, ?_⟩
  intro i
  have hb : b i = b₀ (e.symm i) := Basis.reindex_apply _ _ _
  cases h : e.symm i with
  | inl j =>
    have hT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, h⟩⟩
    rw [if_pos hT, hb, h]
    have hj : (b₀ (Sum.inl j)) ∈ U := by
      have H : bU.prod bV (Sum.inl j) = (bU j, 0) :=
        Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)
      rw [Basis.map_apply, H]
      change ((bU j : U) : Fin n → k) + (0 : V).val ∈ U
      simpa using (bU j).property
    obtain ⟨x, hx⟩ := hj
    rw [← hx]
    exact LinearMap.congr_fun hP.eq x
  | inr j =>
    have hT : i ∉ T := by simp [T, h]
    rw [if_neg hT, hb, h]
    have hj : (b₀ (Sum.inr j)) ∈ V := by
      have H : bU.prod bV (Sum.inr j) = (0, bV j) :=
        Prod.ext (Basis.prod_apply_inr_fst _ _ _) (Basis.prod_apply_inr_snd _ _ _)
      rw [Basis.map_apply, H]
      change (0 : U).val + ((bV j : V) : Fin n → k) ∈ V
      simpa using (bV j).property
    exact hj

private theorem adapted_matrix {n : ℕ} {q : A →+* k} [IsLocalRing A] [IsArtinianRing A]
    [CharP k p] (Z : ZinkRing p q) (hq : Function.Surjective q)
    (hres : RingHom.ker q = IsLocalRing.maximalIdeal A)
    (P : (Fin n → A) →ₗ[A] Fin n → A) (hP : ∀ x, P (P x) = P x) :
    ∃ (T : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) Z.ring), IsUnit M ∧
      ∀ i, P (coordMap Z.first n (M.col i)) =
        if i ∈ T then coordMap Z.first n (M.col i) else 0 := by
  obtain ⟨T, b, hb⟩ := residue_basis (transfer q P) (transfer_idem q hq P hP)
  let a (i : Fin n) := (coordinate_surj q hq n (b i)).choose
  have ha (i : Fin n) : coordMap q n (a i) = b i :=
    (coordinate_surj q hq n (b i)).choose_spec
  let d (i : Fin n) := if i ∈ T then P (a i) else a i - P (a i)
  have hd (i : Fin n) : P (d i) = if i ∈ T then d i else 0 := by
    by_cases hi : i ∈ T <;> simp [d, hi, hP]
  have hda (i : Fin n) : coordMap q n (d i) = b i := by
    by_cases hi : i ∈ T <;>
      simp [d, hi, ← transfer_coord, ha, hb]
  let w (i : Fin n) := (coordinate_surj Z.first (first_surj Z) n (d i)).choose
  have hw (i : Fin n) : coordMap Z.first n (w i) = d i :=
    (coordinate_surj Z.first (first_surj Z) n (d i)).choose_spec
  let M := Matrix.of fun i j => w j i
  have hM : (q.comp Z.first).mapMatrix M = Matrix.of (fun i j => b j i) := by
    ext i j
    change q (Z.first (w j i)) = b j i
    rw [← hda j, ← hw j]
    rfl
  refine ⟨T, M, (Matrix.isUnit_iff_isUnit_det M).2
    (first_reflects_unit Z hres M.det ?_), ?_⟩
  · change (q.comp Z.first) M.det ≠ 0
    rw [RingHom.map_det, hM]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (basis_matrix_unit b)).ne_zero
  · intro i
    change P (coordMap Z.first n (w i)) = if i ∈ T then coordMap Z.first n (w i) else 0
    simpa only [hw] using hd i

private theorem projection_filter {n : ℕ} (T : Finset (Fin n))
    (P : (Fin n → A) →ₗ[A] Fin n → A) (M : Matrix (Fin n) (Fin n) A)
    (hP : ∀ i, P (M.col i) = if i ∈ T then M.col i else 0) (c : Fin n → A) :
    P (M.mulVec c) = M.mulVec (fun i => if i ∈ T then c i else 0) := by
  rw [mulVec_cols, mulVec_cols, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [hP i, hi]

private theorem filtration_coordinates {q : A →+* k} (Z : ZinkRing p q) {n : ℕ}
    (L : Submodule A (Fin n → A)) (T : Finset (Fin n))
    (P : (Fin n → A) →ₗ[A] Fin n → A) (hPL : ∀ x, P x = x ↔ x ∈ L)
    (M : Matrix (Fin n) (Fin n) Z.ring) (hM : IsUnit M)
    (hP : ∀ i, P (coordMap Z.first n (M.col i)) =
      if i ∈ T then coordMap Z.first n (M.col i) else 0)
    (x : Fin n → Z.ring) :
    x ∈ displaySubmodule Z L ↔ ∀ i ∉ T, Z.first ((equivMatrix M hM).symm x i) = 0 := by
  let M₀ := Z.first.mapMatrix M
  let c := (equivMatrix M hM).symm x
  let c₀ := coordMap Z.first n c
  have hx : coordMap Z.first n x = M₀.mulVec c₀ := by
    have H := coordinate_mulVec Z.first M c
    rw [← equivMatrix_apply M hM, show equivMatrix M hM c = x from
      (equivMatrix M hM).apply_symm_apply x] at H
    exact H
  change coordMap Z.first n x ∈ L ↔ (∀ i ∉ T, c₀ i = 0)
  rw [← hPL, hx, projection_filter T P M₀ hP]
  constructor
  · intro h i hi
    have h' := (equivMatrix M₀ (hM.map Z.first.mapMatrix)).injective h
    have hii := congrFun h' i
    simpa [hi] using hii.symm
  · intro h
    congr 1
    funext i
    by_cases hi : i ∈ T <;> simp [hi, h]

section Normal

variable {q : A →+* k} (Z : ZinkRing p q) {n : ℕ}
variable (L : Submodule A (Fin n → A)) (T : Finset (Fin n))
variable (e : (Fin n → Z.ring) ≃ₗ[Z.ring] (Fin n → Z.ring))
variable (hQ : ∀ x, x ∈ displaySubmodule Z L ↔ ∀ i ∉ T, Z.first (e.symm x i) = 0)

private def fCoordinates : (Fin n → Z.ring) →ₛₗ[Z.frob] (Fin n → Z.ring) where
  toFun x i := if i ∈ T then (p : Z.ring) * Z.frob (e.symm x i) else Z.frob (e.symm x i)
  map_add' x y := by
    funext i
    change (if i ∈ T then (p : Z.ring) * Z.frob (e.symm (x + y) i) else Z.frob (e.symm (x + y) i)) =
      (if i ∈ T then (p : Z.ring) * Z.frob (e.symm x i) else Z.frob (e.symm x i)) +
        (if i ∈ T then (p : Z.ring) * Z.frob (e.symm y i) else Z.frob (e.symm y i))
    by_cases hi : i ∈ T <;> simp [hi, mul_add]
  map_smul' a x := by
    funext i
    change (if i ∈ T then _ else _) = Z.frob a * (if i ∈ T then _ else _)
    by_cases hi : i ∈ T <;> simp [hi, mul_left_comm]

private theorem fCoordinates_apply (x : Fin n → Z.ring) (i : Fin n) :
    fCoordinates Z T e x i =
      if i ∈ T then (p : Z.ring) * Z.frob (e.symm x i) else Z.frob (e.symm x i) := rfl

private def qValue (x : displaySubmodule Z L) (i : Fin n) : Z.ring :=
  if hi : i ∈ T then Z.frob (e.symm x.val i)
  else vInv Z ⟨e.symm x.val i, (hQ _).mp x.property i hi⟩

private theorem qValue_in (x : displaySubmodule Z L) (i : Fin n) (hi : i ∈ T) :
    qValue Z L T e hQ x i = Z.frob (e.symm x.val i) := dif_pos hi

private theorem qValue_out (x : displaySubmodule Z L) (i : Fin n) (hi : i ∉ T) :
    vAt Z (qValue Z L T e hQ x i) = e.symm x.val i := by
  rw [qValue, dif_neg hi, v_vInv]

private def qCoordinates : displaySubmodule Z L →ₛₗ[Z.frob] (Fin n → Z.ring) where
  toFun := qValue Z L T e hQ
  map_add' x y := by
    funext i
    change qValue Z L T e hQ (x + y) i = qValue Z L T e hQ x i + qValue Z L T e hQ y i
    by_cases hi : i ∈ T
    · simp only [qValue_in _ _ _ _ _ _ _ hi, Submodule.coe_add, map_add, Pi.add_apply]
    · apply vAt_inj Z
      simp only [map_add, qValue_out _ _ _ _ _ _ _ hi, Submodule.coe_add, Pi.add_apply]
  map_smul' a x := by
    funext i
    change qValue Z L T e hQ (a • x) i = Z.frob a * qValue Z L T e hQ x i
    by_cases hi : i ∈ T
    · simp only [qValue_in _ _ _ _ _ _ _ hi, Submodule.coe_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, map_mul]
    · apply vAt_inj Z
      rw [mul_comm, vAt_proj]
      simp only [qValue_out _ _ _ _ _ _ _ hi, Submodule.coe_smul, map_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem qCoordinates_apply (x : displaySubmodule Z L) (i : Fin n) :
    qCoordinates Z L T e hQ x i = qValue Z L T e hQ x i := rfl

private theorem qCoordinates_v (w : Z.ring) (x : Fin n → Z.ring) :
    qCoordinates Z L T e hQ (verschiebungSmul Z L w x) = w • fCoordinates Z T e x := by
  funext i
  have hx : e.symm (verschiebungSmul Z L w x).val i = vAt Z w * e.symm x i := by
    change e.symm (vAt Z w • x) i = _
    rw [map_smul]
    rfl
  rw [qCoordinates_apply, Pi.smul_apply, smul_eq_mul, fCoordinates_apply]
  by_cases hi : i ∈ T
  · rw [qValue_in _ _ _ _ _ _ _ hi, hx, if_pos hi, map_mul, frob_vAt]
    ring
  · rw [if_neg hi]
    apply vAt_inj Z
    rw [qValue_out _ _ _ _ _ _ _ hi, hx, vAt_proj]

private def columnQ (i : Fin n) (hi : i ∈ T) : displaySubmodule Z L :=
  ⟨e (Pi.single i 1), (hQ _).2 fun j hj => by
    rw [LinearEquiv.symm_apply_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm,
      map_zero]⟩

private theorem qCoordinates_columnQ (i : Fin n) (hi : i ∈ T) :
    qCoordinates Z L T e hQ (columnQ Z L T e hQ i hi) = Pi.single i 1 := by
  funext j
  rw [qCoordinates_apply]
  by_cases hj : j ∈ T
  · rw [qValue_in _ _ _ _ _ _ _ hj]
    change Z.frob (e.symm (e (Pi.single i 1)) j) = _
    rw [LinearEquiv.symm_apply_apply]
    by_cases hji : j = i
    · subst j; simp
    · rw [Pi.single_eq_of_ne hji, map_zero]
  · apply vAt_inj Z
    rw [qValue_out _ _ _ _ _ _ _ hj]
    change e.symm (e (Pi.single i 1)) j = _
    rw [LinearEquiv.symm_apply_apply,
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm, map_zero]

private theorem fCoordinates_single (i : Fin n) (hi : i ∉ T) :
    fCoordinates Z T e (e (Pi.single i 1)) = Pi.single i 1 := by
  funext j
  rw [fCoordinates_apply, LinearEquiv.symm_apply_apply]
  by_cases hji : j = i
  · subst j; simp [hi]
  · rw [Pi.single_eq_of_ne hji, map_zero, mul_zero]
    simp

private def normalDisplay (G : Matrix (Fin n) (Fin n) Z.ring) (hG : IsUnit G) :
    Display Z L where
  frobenius := (Matrix.toLin' G).comp (fCoordinates Z T e)
  dividedFrobenius := (Matrix.toLin' G).comp (qCoordinates Z L T e hQ)
  generates := by
    rw [← top_le_iff, ← span_cols_of_unit G hG]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    by_cases hi : i ∈ T
    · refine ⟨columnQ Z L T e hQ i hi, ?_⟩
      change G.mulVec (qCoordinates Z L T e hQ (columnQ Z L T e hQ i hi)) = G.col i
      rw [qCoordinates_columnQ]
      simp [Matrix.mulVec_single]
    · refine ⟨verschiebungSmul Z L 1 (e (Pi.single i 1)), ?_⟩
      change G.mulVec (qCoordinates Z L T e hQ (verschiebungSmul Z L 1
        (e (Pi.single i 1)))) = G.col i
      rw [qCoordinates_v, one_smul, fCoordinates_single _ _ _ _ hi]
      simp [Matrix.mulVec_single]
  relation w x := by
    rw [LinearMap.comp_apply, qCoordinates_v, map_smul]
    rfl

private def displayColumns (D : Display Z L) : Matrix (Fin n) (Fin n) Z.ring :=
  Matrix.of fun j i =>
    if hi : i ∈ T then D.dividedFrobenius (columnQ Z L T e hQ i hi) j
    else D.frobenius (e (Pi.single i 1)) j

private theorem displayColumns_in (D : Display Z L) (i : Fin n) (hi : i ∈ T) :
    (displayColumns Z L T e hQ D).col i =
      D.dividedFrobenius (columnQ Z L T e hQ i hi) := by
  funext j
  exact dif_pos hi

private theorem displayColumns_out (D : Display Z L) (i : Fin n) (hi : i ∉ T) :
    (displayColumns Z L T e hQ D).col i = D.frobenius (e (Pi.single i 1)) := by
  funext j
  exact dif_neg hi

private theorem sum_basis_single (x : Fin n → Z.ring) :
    (∑ i, e.symm x i • e (Pi.single i 1)) = x := by
  simp_rw [← map_smul]
  rw [← map_sum]
  have hh : (∑ i, e.symm x i • (Pi.single i 1 : Fin n → Z.ring)) = e.symm x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [hh, LinearEquiv.apply_symm_apply]

private theorem display_f_formula (D : Display Z L) (x : Fin n → Z.ring) :
    D.frobenius x = (displayColumns Z L T e hQ D).mulVec (fCoordinates Z T e x) := by
  conv_lhs => rw [← sum_basis_single Z e x]
  rw [map_sum, mulVec_cols]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smulₛₗ, fCoordinates_apply]
  by_cases hi : i ∈ T
  · rw [if_pos hi, displayColumns_in _ _ _ _ _ _ _ hi]
    have hv : verschiebungSmul Z L 1 (e (Pi.single i 1)) =
        vAt Z 1 • columnQ Z L T e hQ i hi := Subtype.ext rfl
    have H := D.relation 1 (e (Pi.single i 1))
    rw [hv, map_smulₛₗ, one_smul, frob_vAt, one_mul] at H
    rw [← H, smul_smul, mul_comm]
  · rw [if_neg hi, displayColumns_out _ _ _ _ _ _ _ hi]

private theorem display_q_formula (D : Display Z L) (x : displaySubmodule Z L) :
    D.dividedFrobenius x = (displayColumns Z L T e hQ D).mulVec (qCoordinates Z L T e hQ x) := by
  let c := e.symm x.val
  let d := qCoordinates Z L T e hQ x
  let part (i : Fin n) : displaySubmodule Z L :=
    if hi : i ∈ T then c i • columnQ Z L T e hQ i hi
    else verschiebungSmul Z L (d i) (e (Pi.single i 1))
  have hpart (i : Fin n) : (part i).val = c i • e (Pi.single i 1) := by
    by_cases hi : i ∈ T
    · simp only [part, dif_pos hi]
      rfl
    · simp only [part, dif_neg hi]
      change vAt Z (qCoordinates Z L T e hQ x i) • e (Pi.single i 1) = _
      rw [qCoordinates_apply, qValue_out _ _ _ _ _ _ _ hi]
  have hx : x = ∑ i, part i := by
    apply Subtype.ext
    change x.val = _
    rw [Submodule.coe_sum]
    simp only [hpart]
    exact (sum_basis_single Z e x.val).symm
  conv_lhs => rw [hx]
  rw [map_sum, mulVec_cols]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · simp only [part, dif_pos hi]
    rw [map_smulₛₗ, displayColumns_in _ _ _ _ _ _ _ hi,
      qCoordinates_apply, qValue_in _ _ _ _ _ _ _ hi]
  · simp only [part, dif_neg hi]
    rw [D.relation, displayColumns_out _ _ _ _ _ _ _ hi]

private theorem displayColumns_unit (D : Display Z L) :
    IsUnit (displayColumns Z L T e hQ D) := by
  apply unit_matrix_of_span
  rw [← top_le_iff, ← D.generates]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  rw [display_q_formula Z L T e hQ]
  rw [span_cols_eq_range]
  exact ⟨_, rfl⟩

end Normal

section Reduction

variable (f : A →+* B) {q : B →+* k}
variable (Z : ZinkRing p (q.comp f)) (Z' : ZinkRing p q)
variable (h : ∀ w ∈ Z.ring, WittVector.map f w ∈ Z'.ring)

private def restrictMap : Z.ring →+* Z'.ring :=
  (WittVector.map f).restrict Z.ring Z'.ring h

private theorem red_v (a : Z.ring) :
    restrictMap f Z Z' h (vAt Z a) = vAt Z' (restrictMap f Z Z' h a) :=
  Subtype.ext (WittVector.map_verschiebung f a.val)

private theorem red_frob (a : Z.ring) :
    restrictMap f Z Z' h (Z.frob a) = Z'.frob (restrictMap f Z Z' h a) := by
  apply vAt_inj Z'
  rw [← red_v, v_frob, map_mul, red_v, map_one, v_frob]

private theorem red_first_coord {n : ℕ} (x : Fin n → Z.ring) :
    coordMap Z'.first n (coordMap (restrictMap f Z Z' h) n x) =
      coordMap f n (coordMap Z.first n x) := rfl

private theorem red_equivMatrix_symm {n : ℕ} (M : Matrix (Fin n) (Fin n) Z.ring)
    (hM : IsUnit M) (hM' : IsUnit ((restrictMap f Z Z' h).mapMatrix M))
    (x : Fin n → Z.ring) :
    coordMap (restrictMap f Z Z' h) n ((equivMatrix M hM).symm x) =
      (equivMatrix _ hM').symm (coordMap (restrictMap f Z Z' h) n x) := by
  apply (equivMatrix _ hM').injective
  rw [LinearEquiv.apply_symm_apply, equivMatrix_apply, ← coordinate_mulVec,
    ← equivMatrix_apply M hM, LinearEquiv.apply_symm_apply]

section Operators

variable {n : ℕ} (T : Finset (Fin n))
variable (M : Matrix (Fin n) (Fin n) Z.ring) (hM : IsUnit M)
variable (hM' : IsUnit ((restrictMap f Z Z' h).mapMatrix M))

private theorem red_fCoordinates (x : Fin n → Z.ring) :
    coordMap (restrictMap f Z Z' h) n (fCoordinates Z T (equivMatrix M hM) x) =
      fCoordinates Z' T (equivMatrix _ hM') (coordMap (restrictMap f Z Z' h) n x) := by
  funext i
  have he := congrFun (red_equivMatrix_symm f Z Z' h M hM hM' x) i
  change restrictMap f Z Z' h (fCoordinates Z T (equivMatrix M hM) x i) =
    fCoordinates Z' T (equivMatrix _ hM') _ i
  change restrictMap f Z Z' h ((equivMatrix M hM).symm x i) = _ at he
  rw [fCoordinates_apply, fCoordinates_apply]
  by_cases hi : i ∈ T <;> simp only [hi, if_true, if_false, map_mul, map_natCast, red_frob, he]

variable (L : Submodule A (Fin n → A)) (L' : Submodule B (Fin n → B))
variable (hQ : ∀ x, x ∈ displaySubmodule Z L ↔
  ∀ i ∉ T, Z.first ((equivMatrix M hM).symm x i) = 0)
variable (hQ' : ∀ x, x ∈ displaySubmodule Z' L' ↔
  ∀ i ∉ T, Z'.first ((equivMatrix _ hM').symm x i) = 0)

private theorem red_qCoordinates (x : displaySubmodule Z L)
    (hx : coordMap (restrictMap f Z Z' h) n x.val ∈ displaySubmodule Z' L') :
    coordMap (restrictMap f Z Z' h) n (qCoordinates Z L T (equivMatrix M hM) hQ x) =
      qCoordinates Z' L' T (equivMatrix _ hM') hQ' ⟨coordMap (restrictMap f Z Z' h) n x.val, hx⟩ := by
  funext i
  have he := congrFun (red_equivMatrix_symm f Z Z' h M hM hM' x.val) i
  change restrictMap f Z Z' h ((equivMatrix M hM).symm x.val i) = _ at he
  change restrictMap f Z Z' h (qCoordinates Z L T (equivMatrix M hM) hQ x i) = _
  rw [qCoordinates_apply, qCoordinates_apply]
  by_cases hi : i ∈ T
  · rw [qValue_in _ _ _ _ _ _ _ hi, qValue_in _ _ _ _ _ _ _ hi, red_frob, he]
  · apply vAt_inj Z'
    rw [← red_v, qValue_out _ _ _ _ _ _ _ hi, qValue_out _ _ _ _ _ _ _ hi, he]

end Operators
end Reduction

theorem lift_display (p : ℕ) [Fact p.Prime] (S R k : Type*) [CommRing S] [CommRing R]
    [IsLocalRing S] [IsArtinianRing S] [Field k] [CharP k p]
    (f : S →+* R) (hf : Function.Surjective f)
    (qR : R →+* k) (hqR : Function.Surjective qR)
    (hresS : RingHom.ker (qR.comp f) = IsLocalRing.maximalIdeal S)
    (ZS : ZinkRing p (qR.comp f)) (ZR : ZinkRing p qR)
    (hW : ∀ w ∈ ZS.ring, WittVector.map f w ∈ ZR.ring)
    (n : ℕ) (Lbar : Submodule R (Fin n → R)) (Dbar : Display ZR Lbar)
    (L : Submodule S (Fin n → S)) (hL : ∃ C, IsCompl L C)
    (hLred : (coordMap f n '' (L : Set (Fin n → S))) = (Lbar : Set (Fin n → R))) :
    ∃ D : Display ZS L, ReducesTo ((WittVector.map f).restrict ZS.ring ZR.ring hW) D Dbar := by
  classical
  obtain ⟨C, hC⟩ := hL
  let P := L.projection C hC
  have hPL (x : Fin n → S) : P x = x ↔ x ∈ L := Submodule.projection_eq_self_iff hC x
  have hP (x : Fin n → S) : P (P x) = P x :=
    (hPL _).2 (Submodule.projection_apply_mem hC x)
  obtain ⟨T, M, hM, hPM⟩ := adapted_matrix ZS (hqR.comp hf) hresS P hP
  let r := restrictMap f ZS ZR hW
  let M' := r.mapMatrix M
  have hM' : IsUnit M' := hM.map r.mapMatrix
  let P' := transfer f P
  have hP' : IsIdempotentElem P' := transfer_idem f hf P hP
  have hRange : P'.range = Lbar := by
    ext y
    change (∃ x, P' x = y) ↔ y ∈ (Lbar : Set (Fin n → R))
    rw [← hLred]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨v, rfl⟩ := coordinate_surj f hf n x
      exact ⟨P v, Submodule.projection_apply_mem hC v, (transfer_coord f P v).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨coordMap f n x, (transfer_coord f P x).trans (congrArg (coordMap f n) ((hPL _).2 hx))⟩
  have hP'L (x : Fin n → R) : P' x = x ↔ x ∈ Lbar := by
    rw [← hRange]
    constructor
    · intro h; exact ⟨x, h⟩
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun hP'.eq y
  have hPM' (i : Fin n) :
      P' (coordMap ZR.first n (M'.col i)) = if i ∈ T then coordMap ZR.first n (M'.col i) else 0 := by
    change transfer f P (coordMap ZR.first n ((r.mapMatrix M).col i)) = _
    simp only [M', ← coord_col, r, red_first_coord, transfer_coord, hPM]
    by_cases hi : i ∈ T <;> simp [hi]
  let e := equivMatrix M hM
  let e' := equivMatrix M' hM'
  have hQ := filtration_coordinates ZS L T P hPL M hM hPM
  have hQ' := filtration_coordinates ZR Lbar T P' hP'L M' hM' hPM'
  let G' := displayColumns ZR Lbar T e' hQ' Dbar
  have hG' : IsUnit G' := displayColumns_unit ZR Lbar T e' hQ' Dbar
  have hr : Function.Surjective r := red_surj f hf qR ZS ZR hW
  let G : Matrix (Fin n) (Fin n) ZS.ring := Matrix.of fun i j => (hr (G' i j)).choose
  have hredG : r.mapMatrix G = G' := by
    apply Matrix.ext
    intro i j
    exact (hr _).choose_spec
  have hG : IsUnit G := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    apply first_reflects_unit ZS hresS
    have h := ((Matrix.isUnit_iff_isUnit_det _).mp hG').map (qR.comp ZR.first)
    rw [← hredG, ← RingHom.map_det] at h
    exact h.ne_zero
  let D := normalDisplay ZS L T e hQ G hG
  refine ⟨D, ?_, ?_⟩
  · intro x
    change coordMap r n (G.mulVec (fCoordinates ZS T e x)) =
      Dbar.frobenius (coordMap r n x)
    rw [coordinate_mulVec, hredG, red_fCoordinates f ZS ZR hW T M hM hM',
      display_f_formula ZR Lbar T e' hQ']
  · have hmod (x : displaySubmodule ZS L) : coordMap r n x.val ∈ displaySubmodule ZR Lbar := by
      change coordMap ZR.first n (coordMap r n x.val) ∈ Lbar
      rw [red_first_coord f ZS ZR hW]
      change _ ∈ (Lbar : Set (Fin n → R))
      rw [← hLred]
      exact Set.mem_image_of_mem _ x.property
    refine ⟨hmod, fun x => ?_⟩
    change coordMap r n (G.mulVec (qCoordinates ZS L T e hQ x)) =
      Dbar.dividedFrobenius ⟨coordMap r n x.val, hmod x⟩
    rw [coordinate_mulVec, hredG, red_qCoordinates f ZS ZR hW T M hM hM' L Lbar hQ hQ' x (hmod x),
      display_q_formula ZR Lbar T e' hQ']

end OMA.DisplayLift

theorem OMA.solution : type_of% @OMA.S_mo_369431.main := by
  intro p _ S R k _ _ _ _ _ _ _ _ _ f hf _ qR hqR _ hresS _ _ ZS ZR hW
    n Lbar _ Dbar L hL hLred
  exact OMA.DisplayLift.lift_display p S R k f hf qR hqR hresS ZS ZR hW n Lbar Dbar L hL hLred
