import OMAStatements.S_mo_185597

/-
Crux: For every field k of characteristic two, every group G with elements r and s
such that every g is r^n or s * r^n for some n : ℕ, r^4 = 1, r * s = s * r^3,
and s^2 = 1 or s^2 = r^2, every representation ρ of G on a nonzero
finite-dimensional k-vector space V has a vector v ≠ 0 with ρ g v = v for every g.
These hypotheses persist on the quotient by any invariant line.
-/

open Module
open OMA.S_mo_185597

private def GeneratedPair {G : Type} [Group G] (r s : G) : Prop :=
  ∀ g : G, ∃ n : ℕ, g = r ^ n ∨ g = s * r ^ n

private theorem dihedral_pair :
    GeneratedPair (DihedralGroup.r 1 : DihedralGroup 4) (DihedralGroup.sr 0) := by
  intro g
  cases g with
  | r i =>
    exact ⟨i.val, Or.inl (by rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val])⟩
  | sr i =>
    exact ⟨i.val, Or.inr (by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add])⟩

private theorem quaternion_pair :
    GeneratedPair (QuaternionGroup.a 1 : QuaternionGroup 2) (QuaternionGroup.xa 0) := by
  intro g
  cases g with
  | a i =>
    exact ⟨i.val, Or.inl (by rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val])⟩
  | xa i =>
    exact ⟨i.val, Or.inr (by
      rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add])⟩

private theorem end_sub_one_sq {k V : Type} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] (A : End k V) :
    (A - 1) ^ 2 = A ^ 2 - 1 := by
  have hadd (B : End k V) : B + B = 0 := by
    ext x
    change B x + B x = 0
    rw [← two_smul k, show (2 : k) = 0 from CharP.cast_eq_zero k 2, zero_smul]
  have hone : -(1 : End k V) = 1 := neg_eq_of_add_eq_zero_left (hadd 1)
  calc
    (A - 1) ^ 2 = A ^ 2 - (A + A) + 1 := by noncomm_ring
    _ = A ^ 2 - 1 := by rw [hadd, sub_zero, sub_eq_add_neg, hone]

private theorem generator_fixed {k V G : Type} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [Nontrivial V] [Group G]
    (ρ : Representation k G V) {r : G} (hr : r ^ 4 = 1) :
    ∃ v : V, v ≠ 0 ∧ ρ r v = v := by
  have hp : (ρ r - 1) ^ 4 = 0 := by
    calc
      (ρ r - 1) ^ 4 = ((ρ r - 1) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (ρ r ^ 2) ^ 2 - 1 := by rw [end_sub_one_sq, end_sub_one_sq]
      _ = 0 := by rw [← pow_mul, show 2 * 2 = (4 : ℕ) by decide, ← map_pow, hr, map_one, sub_self]
  by_contra! h
  have hinj : Function.Injective (⇑(ρ r - (1 : End k V))) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change ρ r v - v = 0 at hv
    exact Classical.byContradiction fun hn => h v hn (sub_eq_zero.mp hv)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv (hinj.iterate 4 ?_)
  rw [← End.pow_apply, ← End.pow_apply, hp]
  rfl

private theorem fixed_by_powers {k V G : Type} [Field k] [AddCommGroup V] [Module k V]
    [Group G] (ρ : Representation k G V) {r : G} {v : V}
    (h : ρ r v = v) (n : ℕ) : ρ (r ^ n) v = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul, End.mul_apply, h, ih]

private theorem common_fixed {k V G : Type} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [Nontrivial V] [Group G]
    (ρ : Representation k G V) {r s : G} (hgen : GeneratedPair r s)
    (hr : r ^ 4 = 1) (hrs : r * s = s * r ^ 3) (hs : s ^ 2 = 1 ∨ s ^ 2 = r ^ 2) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  obtain ⟨v, hv, hrv⟩ := generator_fixed ρ hr
  have extend_fixed (w : V) (rw' : ρ r w = w) (sw' : ρ s w = w) :
      ∀ g, ρ g w = w := by
    intro g
    obtain ⟨n, rfl | rfl⟩ := hgen g
    · exact fixed_by_powers ρ rw' n
    · rw [map_mul, End.mul_apply, fixed_by_powers ρ rw', sw']
  by_cases hsv : ρ s v = v
  · exact ⟨v, hv, extend_fixed v hrv hsv⟩
  have hrsv : ρ r (ρ s v) = ρ s v := by
    rw [← End.mul_apply, ← map_mul, hrs, map_mul, End.mul_apply, fixed_by_powers ρ hrv]
  have hssv : ρ s (ρ s v) = v := by
    rw [← End.mul_apply, ← map_mul, ← pow_two]
    rcases hs with h | h
    · rw [h, map_one, End.one_apply]
    · rw [h, fixed_by_powers ρ hrv]
  have hadd (x : V) : x + x = 0 := by
    rw [← two_smul k, show (2 : k) = 0 from CharP.cast_eq_zero k 2, zero_smul]
  have hneg (x : V) : -x = x := neg_eq_of_add_eq_zero_left (hadd x)
  refine ⟨ρ s v - v, sub_ne_zero.mpr hsv, extend_fixed _ ?_ ?_⟩
  · rw [map_sub, hrsv, hrv]
  · rw [map_sub, hssv, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, add_comm]

private theorem unitriangular_of_pair {k G : Type} [Field k] [CharP k 2] [Group G]
    {r s : G} (hgen : GeneratedPair r s) (hr : r ^ 4 = 1)
    (hrs : r * s = s * r ^ 3) (hs : s ^ 2 = 1 ∨ s ^ 2 = r ^ 2) :
    UnitriangularForm k G := by
  classical
  suffices h : ∀ n (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank k V = n → ∀ ρ : Representation k G V,
        ∃ b : Basis (Fin n) k V, ∀ g, Unitriangular (LinearMap.toMatrix b b (ρ g)) by
    intro V _ _ _ ρ
    exact h (finrank k V) V rfl ρ
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hd ρ
    let b := (Module.finBasis k V).reindex (finCongr hd)
    exact ⟨b, fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    intro V _ _ _ hd ρ
    letI : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hd]; omega : 0 < finrank k V)
    obtain ⟨v, hv, hfix⟩ := common_fixed ρ hgen hr hrs hs
    let L : Submodule k V := k ∙ v
    have hqv : L.mkQ v = 0 :=
      (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton v))
    have hstable (g : G) : L ≤ L.comap (ρ g) := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change ρ g (a • v) ∈ L
      rw [map_smul, hfix]
      exact Submodule.smul_mem L a (Submodule.subset_span (Set.mem_singleton v))
    have hdq : finrank k (V ⧸ L) = n := by
      have hdim := L.finrank_quotient_add_finrank
      have hline : finrank k L = 1 := finrank_span_singleton hv
      omega
    let σ := ρ.quotient L hstable
    obtain ⟨bq, hbq⟩ := ih (V ⧸ L) hdq σ
    choose w hw using fun i : Fin n => L.mkQ_surjective (bq i)
    have hli : LinearIndependent k w := by
      apply LinearIndependent.of_comp L.mkQ
      simpa only [Function.comp_def, hw] using bq.linearIndependent
    have hvw : v ∉ Submodule.span k (Set.range w) := by
      let lift : (V ⧸ L) →ₗ[k] V := bq.constr k w
      have hspan : Submodule.span k (Set.range w) ≤
          (lift.comp L.mkQ).eqLocus LinearMap.id := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply LinearMap.mem_eqLocus.mpr
        change lift (L.mkQ (w i)) = w i
        rw [hw, Basis.constr_basis]
      intro hm
      have he := LinearMap.mem_eqLocus.mp (hspan hm)
      change lift (L.mkQ v) = v at he
      rw [hqv, map_zero] at he
      exact hv he.symm
    have hli' : LinearIndependent k (Fin.cons v w) := hli.finCons hvw
    have hspan : Submodule.span k (Set.range (Fin.cons v w)) = ⊤ :=
      hli'.span_eq_top_of_card_eq_finrank (by simp [hd])
    let b : Basis (Fin (n + 1)) k V := Basis.mk hli' hspan.ge
    have hb (i : Fin (n + 1)) : b i = (Fin.cons v w : Fin (n + 1) → V) i := by
      simp [b]
    have hb0 : b 0 = v := hb 0
    have hbS (i : Fin n) : b i.succ = w i := hb i.succ
    have hcoord (x : V) (i : Fin n) :
        b.repr x i.succ = bq.repr (L.mkQ x) i := by
      have he : b.coord i.succ = (bq.coord i).comp L.mkQ := by
        apply b.ext
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · change b.repr (b 0) i.succ = bq.repr (L.mkQ (b 0)) i
          rw [Basis.repr_self_apply, hb0, hqv, map_zero, Finsupp.zero_apply]
          simp [Ne.symm (Fin.succ_ne_zero i)]
        · change b.repr (b j.succ) i.succ = bq.repr (L.mkQ (b j.succ)) i
          rw [Basis.repr_self_apply, hbS, hw, Basis.repr_self_apply]
          simp
      exact LinearMap.congr_fun he x
    have hcolumn (g : G) (i : Fin (n + 1)) :
        LinearMap.toMatrix b b (ρ g) i 0 = if i = 0 then 1 else 0 := by
      rw [LinearMap.toMatrix_apply, hb0, hfix, ← hb0, Basis.repr_self_apply]
      split <;> rename_i h <;> simp_all [eq_comm]
    have hblock (g : G) (i j : Fin n) :
        LinearMap.toMatrix b b (ρ g) i.succ j.succ =
          LinearMap.toMatrix bq bq (σ g) i j := by
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hcoord, hbS, ← hw j]
      rfl
    refine ⟨b, fun g => ⟨?_, ?_⟩⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hcolumn]
      · exact (hblock g i i).trans ((hbq g).1 i)
    · intro i j
      refine Fin.cases (fun h => ?_) (fun i => ?_) i
      · exact (Fin.not_lt_zero _ h).elim
      · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
        · simp [hcolumn, Fin.succ_ne_zero]
        · exact (hblock g i j).trans ((hbq g).2 i j (Fin.succ_lt_succ_iff.mp h))

private abbrev endMatrix {k : Type} [Field k] :
    End k (Fin 2 → k) ≃ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  LinearMap.toMatrixAlgEquiv'

private abbrev matrixAction {k G : Type} [Field k] [Group G]
    (ρ : Representation k G (Fin 2 → k)) : G →* Matrix (Fin 2) (Fin 2) k :=
  endMatrix.toRingEquiv.toMonoidHom.comp ρ

private theorem matrix_intertwines {G M : Type} [Group G] [Monoid M]
    {r s : G} (hgen : GeneratedPair r s) (ρ σ : G →* M) (P : M)
    (hr : P * ρ r = σ r * P) (hs : P * ρ s = σ s * P) :
    ∀ g, P * ρ g = σ g * P := by
  have hp (n : ℕ) : P * ρ r ^ n = σ r ^ n * P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, hr, mul_assoc]
  intro g
  obtain ⟨n, rfl | rfl⟩ := hgen g
  · simpa only [map_pow] using hp n
  · rw [map_mul, map_mul, map_pow, map_pow, ← mul_assoc, hs, mul_assoc, hp, mul_assoc]

private theorem shear_zero {k : Type} [Field k] : shear (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.one_apply]

private theorem shear_mul {k : Type} [Field k] (a b : k) :
    shear a * shear b = shear (a + b) := by
  rw [shear, shear, shear, Matrix.mul_fin_two]
  simp [add_comm]

private theorem shear_entries {k : Type} [Field k] {P : Matrix (Fin 2) (Fin 2) k}
    {a b : k} (h : P * shear a = shear b * P) :
    P 1 0 * a = 0 ∧ b * P 1 0 = 0 ∧ P 0 0 * a = b * P 1 1 := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, shear] at h00 h01 h11
  exact ⟨mul_eq_zero.mpr h11, mul_eq_zero.mpr h00, by linear_combination h01⟩

private theorem idempotent_commuting_shear {k : Type} [Field k]
    {P : Matrix (Fin 2) (Fin 2) k} {a : k} (ha : a ≠ 0)
    (hP : P * P = P) (hc : P * shear a = shear a * P) : P = 0 ∨ P = 1 := by
  obtain ⟨hl, _, hd⟩ := shear_entries hc
  have h10 : P 1 0 = 0 := (mul_eq_zero.mp hl).resolve_right ha
  have hdd : P 0 0 = P 1 1 := mul_right_cancel₀ ha (by simpa [mul_comm] using hd)
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 1) hP
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) hP
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, hdd] at h11 h01
  have hh : P 1 1 * (P 1 1 - 1) = 0 := by linear_combination h11
  have he : P 1 1 = 0 ∨ P 1 1 = 1 := (mul_eq_zero.mp hh).imp id sub_eq_zero.mp
  rcases he with h0 | h1
  · have h01zero : P 0 1 = 0 := by simpa [h0] using h01.symm
    left
    rw [Matrix.eta_fin_two P, h10, hdd, h0, h01zero]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have h01zero : P 0 1 = 0 := by
      rw [h1, one_mul, mul_one] at h01
      exact add_left_cancel (h01.trans (add_zero _).symm)
    right
    rw [Matrix.eta_fin_two P, h10, hdd, h1, h01zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

private theorem indecomposable_of_shears {k G : Type} [Field k] [Group G]
    {r s : G} (hgen : GeneratedPair r s) {ρ : Representation k G (Fin 2 → k)}
    {a b : k} (h : HasDimTwoForm ρ r s a b) :
    Indecomposable ρ ↔ a ≠ 0 ∨ b ≠ 0 := by
  have hr : matrixAction ρ r = shear a := h.1
  have hs : matrixAction ρ s = shear b := h.2
  constructor
  · intro hi
    by_contra! hz
    rw [hz.1, shear_zero] at hr
    rw [hz.2, shear_zero] at hs
    let P : Matrix (Fin 2) (Fin 2) k := !![1, 0; 0, 0]
    have hPP : P * P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    obtain h0 | h1 := hi (endMatrix.symm P) (by
      rw [← map_mul, hPP]) (by
      intro g
      change endMatrix.symm P * ρ g = ρ g * endMatrix.symm P
      apply endMatrix.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      exact matrix_intertwines hgen (matrixAction ρ) (matrixAction ρ) P
        (by simp [hr]) (by simp [hs]) g)
    · have he : P = 0 := by
        simpa only [AlgEquiv.apply_symm_apply, map_zero] using congrArg (endMatrix (k := k)) h0
      exact one_ne_zero (congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) he)
    · have he : P = 1 := by
        simpa only [AlgEquiv.apply_symm_apply, map_one] using congrArg (endMatrix (k := k)) h1
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 1) he
      exact (zero_ne_one : (0 : k) ≠ 1) (by simpa [Matrix.one_apply, P] using hh)
  · intro hn E hE hc
    have hEE : endMatrix E * endMatrix E = endMatrix E := by rw [← map_mul, hE]
    have hcomm (g : G) : endMatrix E * matrixAction ρ g =
        matrixAction ρ g * endMatrix E := by
      change endMatrix E * endMatrix (ρ g) = endMatrix (ρ g) * endMatrix E
      rw [← map_mul, ← map_mul, (hc g).eq]
    have he : endMatrix E = 0 ∨ endMatrix E = 1 := by
      rcases hn with ha | hb
      · exact idempotent_commuting_shear ha hEE (hr ▸ hcomm r)
      · exact idempotent_commuting_shear hb hEE (hs ▸ hcomm s)
    exact he.imp (fun hz => endMatrix.injective (hz.trans (map_zero _).symm))
      (fun ho => endMatrix.injective (ho.trans (map_one _).symm))

private theorem matrix_equiv_det {k : Type} [Field k]
    (f : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)) :
    (endMatrix f.toLinearMap).det ≠ 0 := by
  have hcomp : f.symm.toLinearMap * f.toLinearMap = (1 : End k (Fin 2 → k)) :=
    LinearMap.ext f.symm_apply_apply
  have hprod : endMatrix f.symm.toLinearMap * endMatrix f.toLinearMap = 1 := by
    rw [← map_mul, hcomp, map_one]
  intro hz
  have hdet := congrArg Matrix.det hprod
  simp [Matrix.det_mul, hz] at hdet

private noncomputable def linearEquivOfMatrix {k : Type} [Field k]
    (P : Matrix (Fin 2) (Fin 2) k) (hP : P.det ≠ 0) :
    (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
  LinearEquiv.ofLinear (Matrix.toLin' P) (Matrix.toLin' P⁻¹)
    (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.toLin'_one])

private theorem matrix_linearEquivOfMatrix {k : Type} [Field k]
    (P : Matrix (Fin 2) (Fin 2) k) (hP : P.det ≠ 0) :
    endMatrix (linearEquivOfMatrix P hP).toLinearMap = P :=
  LinearMap.toMatrix'_toLin' P

private theorem isomorphic_of_shears {k G : Type} [Field k] [Group G]
    {r s : G} (hgen : GeneratedPair r s) {ρ σ : Representation k G (Fin 2 → k)}
    {a b a' b' : k} (hρ : HasDimTwoForm ρ r s a b) (hσ : HasDimTwoForm σ r s a' b') :
    Isomorphic ρ σ ↔ ∃ c : k, c ≠ 0 ∧ a' = c * a ∧ b' = c * b := by
  have hr : matrixAction ρ r = shear a := hρ.1
  have hs : matrixAction ρ s = shear b := hρ.2
  have hr' : matrixAction σ r = shear a' := hσ.1
  have hs' : matrixAction σ s = shear b' := hσ.2
  constructor
  · rintro ⟨f, hf⟩
    let P := endMatrix f.toLinearMap
    have he (g : G) : P * matrixAction ρ g = matrixAction σ g * P := by
      change endMatrix f.toLinearMap * endMatrix (ρ g) =
        endMatrix (σ g) * endMatrix f.toLinearMap
      rw [← map_mul, ← map_mul]
      exact congrArg endMatrix (LinearMap.ext (hf g))
    obtain ⟨hal, har, ha⟩ := shear_entries (P := P) (a := a) (b := a') (by
      simpa only [hr, hr'] using he r)
    obtain ⟨hbl, hbr, hb⟩ := shear_entries (P := P) (a := b) (b := b') (by
      simpa only [hs, hs'] using he s)
    by_cases h10 : P 1 0 = 0
    · have hd := matrix_equiv_det f
      change P.det ≠ 0 at hd
      rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
      have hp : P 0 0 ≠ 0 := fun h => hd (by simp [h])
      have hq : P 1 1 ≠ 0 := fun h => hd (by simp [h])
      refine ⟨P 0 0 / P 1 1, div_ne_zero hp hq, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff_mul_eq hq]
        exact ha.symm
      · rw [div_mul_eq_mul_div, eq_div_iff_mul_eq hq]
        exact hb.symm
    · have hza : a = 0 := (mul_eq_zero.mp hal).resolve_left h10
      have hza' : a' = 0 := (mul_eq_zero.mp har).resolve_right h10
      have hzb : b = 0 := (mul_eq_zero.mp hbl).resolve_left h10
      have hzb' : b' = 0 := (mul_eq_zero.mp hbr).resolve_right h10
      exact ⟨1, one_ne_zero, by simp [hza, hza'], by simp [hzb, hzb']⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    let P : Matrix (Fin 2) (Fin 2) k := !![c, 0; 0, 1]
    have hP : P.det ≠ 0 := by simpa [P, Matrix.det_fin_two] using hc
    have hmul (d : k) : P * shear d = shear (c * d) * P := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, shear, Matrix.mul_apply, Fin.sum_univ_two]
    let f := linearEquivOfMatrix P hP
    have hf : endMatrix f.toLinearMap = P := matrix_linearEquivOfMatrix P hP
    refine ⟨f, fun g v => ?_⟩
    have he := matrix_intertwines hgen (matrixAction ρ) (matrixAction σ) P
      (by rw [hr, hr']; exact hmul a) (by rw [hs, hs']; exact hmul b) g
    change P * endMatrix (ρ g) = endMatrix (σ g) * P at he
    rw [← hf, ← map_mul, ← map_mul] at he
    exact LinearMap.congr_fun (endMatrix.injective he) v

private theorem unitriangular_two_shear {k : Type} [Field k]
    {A : Matrix (Fin 2) (Fin 2) k} (h : Unitriangular A) :
    A = shear (A 0 1) := by
  have h10 : A 1 0 = 0 := h.2 1 0 (by decide)
  conv_lhs => rw [Matrix.eta_fin_two A]
  rw [h.1 0, h.1 1, h10]
  rfl

private theorem exists_shear_form {k G : Type} [Field k] [Group G]
    (hu : UnitriangularForm k G) (r s : G) (ρ : Representation k G (Fin 2 → k)) :
    ∃ (a b : k) (σ : Representation k G (Fin 2 → k)),
      HasDimTwoForm σ r s a b ∧ Isomorphic ρ σ := by
  have hd : finrank k (Fin 2 → k) = 2 := by simp [Module.finrank_fintype_fun_eq_card]
  have hu' (n : ℕ) (hn : finrank k (Fin 2 → k) = n) :
      ∃ basis : Basis (Fin n) k (Fin 2 → k),
        ∀ g, Unitriangular (LinearMap.toMatrix basis basis (ρ g)) := by
    subst n
    exact hu (Fin 2 → k) ρ
  obtain ⟨basis, hb⟩ := hu' 2 hd
  let e := basis.equivFun
  let σ : Representation k G (Fin 2 → k) := e.conjRingEquiv.toMonoidHom.comp ρ
  have hmat (g : G) : LinearMap.toMatrix' (σ g) = LinearMap.toMatrix basis basis (ρ g) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
    change basis.equivFun (ρ g (basis.equivFun.symm (Pi.single j 1))) i = _
    rw [Basis.equivFun_symm_single, Basis.equivFun_apply]
  refine ⟨LinearMap.toMatrix basis basis (ρ r) 0 1, LinearMap.toMatrix basis basis (ρ s) 0 1,
    σ, ⟨?_, ?_⟩, ⟨e, fun g v => ?_⟩⟩
  · rw [hmat]
    exact unitriangular_two_shear (hb r)
  · rw [hmat]
    exact unitriangular_two_shear (hb s)
  · change e (ρ g v) = e (ρ g (e.symm (e v)))
    rw [e.symm_apply_apply]

private def parityCast (k : Type) [Field k] [CharP k 2] : ZMod 4 →+* k :=
  ZMod.castHom (by decide : 2 ∣ 4) k

private def dihedralShears {k : Type} [Field k] [CharP k 2] (a b : k) :
    DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) k where
  toFun
    | .r i => shear (parityCast k i * a)
    | .sr i => shear (b + parityCast k i * a)
  map_one' := by
    change shear (parityCast k 0 * a) = 1
    rw [map_zero, zero_mul, shear_zero]
  map_mul' := by
    intro g h
    have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
    cases g <;> cases h <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, shear_mul, map_add, map_sub, CharTwo.sub_eq_add] <;>
      congr 1 <;> ring_nf <;> simp [htwo]

private def quaternionShears {k : Type} [Field k] [CharP k 2] (a b : k) :
    QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) k where
  toFun
    | .a i => shear (parityCast k i * a)
    | .xa i => shear (b + parityCast k i * a)
  map_one' := by
    change shear (parityCast k 0 * a) = 1
    rw [map_zero, zero_mul, shear_zero]
  map_mul' := by
    intro g h
    have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
    cases g <;> cases h <;>
      simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        QuaternionGroup.xa_mul_xa, shear_mul, map_add, map_sub, map_natCast, CharTwo.sub_eq_add,
        htwo, zero_add] <;>
      congr 1 <;> ring_nf <;> simp [htwo]

private theorem dihedral_realizes {k : Type} [Field k] [CharP k 2] (a b : k) :
    ∃ ρ : Representation k (DihedralGroup 4) (Fin 2 → k),
      HasDimTwoForm ρ (.r 1) (.sr 0) a b := by
  refine ⟨endMatrix.symm.toRingEquiv.toMonoidHom.comp (dihedralShears a b), ?_, ?_⟩
  · change endMatrix (endMatrix.symm (shear (parityCast k 1 * a))) = shear a
    rw [AlgEquiv.apply_symm_apply, map_one, one_mul]
  · change endMatrix (endMatrix.symm (shear (b + parityCast k 0 * a))) = shear b
    rw [AlgEquiv.apply_symm_apply, map_zero, zero_mul, add_zero]

private theorem quaternion_realizes {k : Type} [Field k] [CharP k 2] (a b : k) :
    ∃ ρ : Representation k (QuaternionGroup 2) (Fin 2 → k),
      HasDimTwoForm ρ (.a 1) (.xa 0) a b := by
  refine ⟨endMatrix.symm.toRingEquiv.toMonoidHom.comp (quaternionShears a b), ?_, ?_⟩
  · change endMatrix (endMatrix.symm (shear (parityCast k 1 * a))) = shear a
    rw [AlgEquiv.apply_symm_apply, map_one, one_mul]
  · change endMatrix (endMatrix.symm (shear (b + parityCast k 0 * a))) = shear b
    rw [AlgEquiv.apply_symm_apply, map_zero, zero_mul, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_185597.main := by
  intro k _ _
  have hd : UnitriangularForm k (DihedralGroup 4) :=
    unitriangular_of_pair dihedral_pair (by decide) (by decide) (Or.inl (by decide))
  have hq : UnitriangularForm k (QuaternionGroup 2) :=
    unitriangular_of_pair quaternion_pair (by decide) (by decide) (Or.inr (by decide))
  exact ⟨⟨hd, exists_shear_form hd _ _, dihedral_realizes,
      fun _ _ _ h => indecomposable_of_shears dihedral_pair h,
      fun _ _ _ _ _ _ hρ hσ => isomorphic_of_shears dihedral_pair hρ hσ⟩,
    ⟨hq, exists_shear_form hq _ _, quaternion_realizes,
      fun _ _ _ h => indecomposable_of_shears quaternion_pair h,
      fun _ _ _ _ _ _ hρ hσ => isomorphic_of_shears quaternion_pair hρ hσ⟩⟩
