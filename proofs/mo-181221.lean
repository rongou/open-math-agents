import OMAStatements.S_mo_181221

/-
Crux. For every commutative ring R, every R-module C with an additive
commutative group structure, and all submodules A, B, T, D, E, G of C,
write Q(N, P) for N ⧸ P.comap N.subtype. If A ≤ B ≤ T, D ≤ G,
A ⊓ D = A ⊓ E, B ⊓ G = B ⊓ (A ⊔ D), and T ≤ B ⊔ G, then there
exist R-linear maps i : Q(A, E) → Q(B, D) and π : Q(B, D) → Q(T, G)
with i injective, π surjective, and range i = ker π.
-/

open OMA.S_mo_181221

section
variable {R C : Type} [CommRing R] [AddCommGroup C] [Module R C]

private abbrev subquotient (N D : Submodule R C) :=
  N ⧸ D.comap N.subtype

private theorem subquotientShortExact
    (A B T D E G : Submodule R C) (hAB : A ≤ B) (hBT : B ≤ T)
    (hDG : D ≤ G) (hleft : A ⊓ D = A ⊓ E)
    (hright : B ⊓ G = B ⊓ (A ⊔ D)) (hcover : T ≤ B ⊔ G) :
    ∃ (i : subquotient A E →ₗ[R] subquotient B D)
      (π : subquotient B D →ₗ[R] subquotient T G), IsShortExact i π := by
  let i : subquotient A E →ₗ[R] subquotient B D :=
    (E.comap A.subtype).mapQ (D.comap B.subtype) (Submodule.inclusion hAB) (by
      intro x hx
      change (x : C) ∈ D
      have hm : (x : C) ∈ A ⊓ E := ⟨x.property, hx⟩
      rw [← hleft] at hm
      exact hm.2)
  let π : subquotient B D →ₗ[R] subquotient T G :=
    (D.comap B.subtype).mapQ (G.comap T.subtype) (Submodule.inclusion hBT)
      (fun _ hx => hDG hx)
  refine ⟨i, π, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := (Submodule.Quotient.mk_surjective (E.comap A.subtype)) x
    obtain ⟨b, rfl⟩ := (Submodule.Quotient.mk_surjective (E.comap A.subtype)) y
    change Submodule.Quotient.mk (Submodule.inclusion hAB a) =
      Submodule.Quotient.mk (Submodule.inclusion hAB b) at h
    have hd := (Submodule.Quotient.eq (D.comap B.subtype)).mp h
    change (a : C) - (b : C) ∈ D at hd
    have hm : (a : C) - (b : C) ∈ A ⊓ D := ⟨A.sub_mem a.property b.property, hd⟩
    rw [hleft] at hm
    exact (Submodule.Quotient.eq (E.comap A.subtype)).mpr hm.2
  · intro x
    obtain ⟨t, rfl⟩ := (Submodule.Quotient.mk_surjective (G.comap T.subtype)) x
    obtain ⟨b, hb, g, hg, hbg⟩ := Submodule.mem_sup.mp (hcover t.property)
    refine ⟨Submodule.Quotient.mk ⟨b, hb⟩, ?_⟩
    change Submodule.Quotient.mk (Submodule.inclusion hBT ⟨b, hb⟩) =
      Submodule.Quotient.mk t
    apply (Submodule.Quotient.eq (G.comap T.subtype)).mpr
    change b - (t : C) ∈ G
    rw [← hbg, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact G.neg_mem hg
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := (Submodule.Quotient.mk_surjective (E.comap A.subtype)) y
      change Submodule.Quotient.mk (Submodule.inclusion hBT (Submodule.inclusion hAB a)) = 0
      apply (Submodule.Quotient.mk_eq_zero (G.comap T.subtype)).mpr
      have ha : (a : C) ∈ B ⊓ (A ⊔ D) :=
        ⟨hAB a.property, (show A ≤ A ⊔ D from le_sup_left) a.property⟩
      rw [← hright] at ha
      exact ha.2
    · intro hx
      obtain ⟨b, rfl⟩ := (Submodule.Quotient.mk_surjective (D.comap B.subtype)) x
      change Submodule.Quotient.mk (Submodule.inclusion hBT b) = 0 at hx
      have hm : (b : C) ∈ B ⊓ G :=
        ⟨b.property, (Submodule.Quotient.mk_eq_zero (G.comap T.subtype)).mp hx⟩
      rw [hright] at hm
      obtain ⟨a, ha, d, hd, had⟩ := Submodule.mem_sup.mp hm.2
      refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
      change Submodule.Quotient.mk (Submodule.inclusion hAB ⟨a, ha⟩) =
        Submodule.Quotient.mk b
      apply (Submodule.Quotient.eq (D.comap B.subtype)).mpr
      change a - (b : C) ∈ D
      rw [← had, sub_add_eq_sub_sub, sub_self, zero_sub]
      exact D.neg_mem hd

private theorem differentialRangeLeKer (fc : FilteredComplex R C) :
    LinearMap.range fc.d ≤ LinearMap.ker fc.d := by
  rintro x ⟨y, rfl⟩
  exact fc.d_comp_d y

private theorem hStepShortExact (fc : FilteredComplex R C) (q : ℤ) :
    ∃ (i : EInf fc q →ₗ[R] HStep fc (q - 1) (q + 1))
      (π : HStep fc (q - 1) (q + 1) →ₗ[R] EInf fc (q + 1)), IsShortExact i π := by
  let L := fc.F (q - 1)
  let M := fc.F q
  let A := ZInf fc q ⊔ L
  let B := ZInf fc (q + 1) ⊔ L
  let T := ZInf fc (q + 1) ⊔ M
  let W := BInf fc (q + 1)
  have hLM : L ≤ M := fc.mono (by omega)
  have hM : M ≤ fc.F (q + 1) := fc.mono (by omega)
  have hAB : A ≤ B := sup_le_sup_right (inf_le_inf hM le_rfl) L
  have hBT : B ≤ T := sup_le_sup_left hLM _
  have hWB : W ≤ B :=
    le_trans (inf_le_inf le_rfl (differentialRangeLeKer fc)) le_sup_left
  have hAM : A ≤ M := sup_le inf_le_left hLM
  have hWA : W ⊓ A = BInf fc q := by
    apply le_antisymm
    · exact le_inf (le_trans inf_le_right hAM) (le_trans inf_le_left inf_le_right)
    · exact le_inf (inf_le_inf hM le_rfl)
        (le_trans (inf_le_inf le_rfl (differentialRangeLeKer fc)) le_sup_left)
  have hBM : B ⊓ M = A := by
    have hZM : ZInf fc (q + 1) ⊓ M = ZInf fc q := by
      apply le_antisymm
      · exact le_inf inf_le_right (le_trans inf_le_left inf_le_right)
      · exact le_inf (inf_le_inf hM le_rfl) inf_le_left
    change (ZInf fc (q + 1) ⊔ L) ⊓ M = ZInf fc q ⊔ L
    rw [sup_comm (ZInf fc (q + 1)) L, sup_inf_assoc_of_le _ hLM, hZM, sup_comm]
  have hleft : A ⊓ (W ⊔ L) = A ⊓ (BInf fc q ⊔ L) := by
    have hLA : L ≤ A := le_sup_right
    rw [inf_comm A (W ⊔ L), sup_comm W L, sup_inf_assoc_of_le _ hLA, hWA, sup_comm L]
    exact (inf_eq_right.mpr (sup_le (hWA ▸ inf_le_right) hLA)).symm
  have hright : B ⊓ (W ⊔ M) = B ⊓ (A ⊔ (W ⊔ L)) := by
    rw [inf_comm B (W ⊔ M), sup_inf_assoc_of_le _ hWB, inf_comm M B, hBM]
    have hLA : L ≤ A := le_sup_right
    rw [sup_left_comm A W L, sup_eq_left.mpr hLA, inf_eq_right.mpr (sup_le hWB hAB)]
  have hcover : T ≤ B ⊔ (W ⊔ M) :=
    sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_right le_sup_right)
  have hs := subquotientShortExact A B T (W ⊔ L) (BInf fc q ⊔ L) (W ⊔ M)
    hAB hBT (sup_le_sup_left hLM W) hleft hright hcover
  unfold EInf HStep EInfNum EInfDen HStepNum
  rw [show q + 1 - 1 = q by omega]
  exact hs

private theorem coarsenFOfLt (fc : FilteredComplex R C) {q k : ℤ} (h : k < q) :
    (coarsenAt fc q).F k = fc.F k := by
  change fc.F (coarsenIndex q k) = _
  simp only [coarsenIndex, if_pos h]

private theorem coarsenFOfGe (fc : FilteredComplex R C) {q k : ℤ} (h : q ≤ k) :
    (coarsenAt fc q).F k = fc.F (k + 1) := by
  change fc.F (coarsenIndex q k) = _
  simp only [coarsenIndex, if_neg (not_lt.mpr h)]

private theorem coarsenFirstShortExact (fc : FilteredComplex R C) (q : ℤ) :
    ∃ (i : CoarsenE1Sub fc q →ₗ[R] EPage (coarsenAt fc q) 1 q)
      (π : EPage (coarsenAt fc q) 1 q →ₗ[R] CoarsenE1Quot fc q), IsShortExact i π := by
  let L := fc.F (q - 1)
  let A := ZPage fc 1 q
  let B := ZPage fc 2 (q + 1)
  let W := BPage fc 1 (q + 1)
  let V := BPage fc 2 q
  have hLA : L ≤ A := fun x hx => ⟨fc.mono (by omega) hx, fc.d_maps _ x hx⟩
  have hAB : A ≤ B := by
    change fc.F q ⊓ (fc.F (q - 1)).comap fc.d ≤
      fc.F (q + 1) ⊓ (fc.F (q + 1 - 2)).comap fc.d
    rw [show q + 1 - 2 = q - 1 by omega]
    exact inf_le_inf (fc.mono (by omega)) le_rfl
  have hWV : W ⊓ A = V := by
    have hW : W = fc.F (q + 1) ⊓ (fc.F (q + 1)).map fc.d := by
      change fc.F (q + 1) ⊓ (fc.F (q + 1 + 1 - 1)).map fc.d = _
      rw [add_sub_cancel_right]
    have hV : V = fc.F q ⊓ (fc.F (q + 1)).map fc.d := by
      change fc.F q ⊓ (fc.F (q + 2 - 1)).map fc.d = _
      rw [show q + 2 - 1 = q + 1 by omega]
    rw [hW, hV]
    apply le_antisymm
    · exact le_inf (le_trans inf_le_right inf_le_left) (le_trans inf_le_left inf_le_right)
    · refine le_inf (inf_le_inf (fc.mono (by omega)) le_rfl) ?_
      intro x hx
      obtain ⟨y, _, rfl⟩ := hx.2
      refine ⟨hx.1, ?_⟩
      change fc.d (fc.d y) ∈ L
      rw [fc.d_comp_d]
      exact L.zero_mem
  have hleft : A ⊓ (W ⊔ L) = A ⊓ (V ⊔ L) := by
    rw [inf_comm A (W ⊔ L), sup_comm W L, sup_inf_assoc_of_le _ hLA, hWV, sup_comm L]
    exact (inf_eq_right.mpr (sup_le (hWV ▸ inf_le_right) hLA)).symm
  have hright : A ⊔ (W ⊔ L) = A ⊔ W := by
    rw [sup_left_comm A W L, sup_eq_left.mpr hLA, sup_comm]
  have hDG : W ⊔ L ≤ A ⊔ W := by
    rw [← hright]
    exact le_sup_right
  have hn : EPageNum (coarsenAt fc q) 1 q = B := by
    change ((coarsenAt fc q).F q ⊓
      ((coarsenAt fc q).F (q - 1)).comap fc.d) ⊔ (coarsenAt fc q).F (q - 1) = B
    rw [coarsenFOfGe fc le_rfl, coarsenFOfLt fc (by omega : q - 1 < q)]
    change (fc.F (q + 1) ⊓ L.comap fc.d) ⊔ L = B
    have hb : fc.F (q + 1) ⊓ L.comap fc.d = B := by
      change _ = fc.F (q + 1) ⊓ (fc.F (q + 1 - 2)).comap fc.d
      rw [show q + 1 - 2 = q - 1 by omega]
    rw [hb, sup_eq_left.mpr (hLA.trans hAB)]
  have hd : EPageDen (coarsenAt fc q) 1 q = W ⊔ L := by
    change ((coarsenAt fc q).F q ⊓
      ((coarsenAt fc q).F (q + 1 - 1)).map fc.d) ⊔ (coarsenAt fc q).F (q - 1) = W ⊔ L
    rw [add_sub_cancel_right, coarsenFOfGe fc le_rfl, coarsenFOfLt fc (by omega : q - 1 < q)]
    change _ = (fc.F (q + 1) ⊓ (fc.F (q + 1 + 1 - 1)).map fc.d) ⊔ L
    rw [add_sub_cancel_right]
  have ha : CoarsenE1SubNum fc q = A := sup_eq_left.mpr hLA
  change ∃ (i : subquotient (CoarsenE1SubNum fc q) (V ⊔ L) →ₗ[R]
      subquotient (EPageNum (coarsenAt fc q) 1 q) (EPageDen (coarsenAt fc q) 1 q))
    (π : subquotient (EPageNum (coarsenAt fc q) 1 q) (EPageDen (coarsenAt fc q) 1 q) →ₗ[R]
      subquotient B (A ⊔ W)), IsShortExact i π
  rw [ha, hn, hd]
  exact subquotientShortExact A B B (W ⊔ L) (V ⊔ L) (A ⊔ W) hAB le_rfl
    hDG hleft (by rw [hright]) le_sup_left

private def subquotientEquiv {N₁ N₂ D₁ D₂ : Submodule R C}
    (hn : N₁ = N₂) (hd : D₁ = D₂) : subquotient N₁ D₁ ≃ₗ[R] subquotient N₂ D₂ := by
  subst N₂
  subst D₂
  exact LinearEquiv.refl R _

private theorem comparePages (K fc : FilteredComplex R C) (r : ℕ) (k p : ℤ)
    (hd : K.d = fc.d) (hF : K.F k = fc.F p)
    (hZ : K.F (k - r) = fc.F (p - r))
    (hB : K.F (k + r - 1) = fc.F (p + r - 1))
    (hprev : K.F (k - 1) = fc.F (p - 1)) :
    ZPage K r k = ZPage fc r p ∧ BPage K r k = BPage fc r p ∧
      Nonempty (EPage K r k ≃ₗ[R] EPage fc r p) := by
  have hz : ZPage K r k = ZPage fc r p := by
    rw [ZPage, ZPage, hF, hZ, hd]
  have hb : BPage K r k = BPage fc r p := by
    rw [BPage, BPage, hF, hB, hd]
  exact ⟨hz, hb, ⟨subquotientEquiv (by rw [EPageNum, EPageNum, hz, hprev])
    (by rw [EPageDen, EPageDen, hb, hprev])⟩⟩

private theorem compareFirstPages (K fc : FilteredComplex R C) (k p : ℤ)
    (hd : K.d = fc.d) (hF : K.F k = fc.F p) (hprev : K.F (k - 1) = fc.F (p - 1)) :
    Nonempty (EPage K 1 k ≃ₗ[R] EPage fc 1 p) := by
  refine (comparePages K fc 1 k p hd hF hprev ?_ hprev).2.2
  change K.F (k + 1 - 1) = fc.F (p + 1 - 1)
  simpa only [add_sub_cancel_right] using hF

private theorem compareLimits (K fc : FilteredComplex R C) (k p : ℤ)
    (hd : K.d = fc.d) (hF : K.F k = fc.F p) (hprev : K.F (k - 1) = fc.F (p - 1)) :
    ZInf K k = ZInf fc p ∧ BInf K k = BInf fc p ∧
      Nonempty (EInf K k ≃ₗ[R] EInf fc p) := by
  have hz : ZInf K k = ZInf fc p := by rw [ZInf, ZInf, hF, hd]
  have hb : BInf K k = BInf fc p := by rw [BInf, BInf, hF, hd]
  exact ⟨hz, hb, ⟨subquotientEquiv (by rw [EInfNum, EInfNum, hz, hprev])
    (by rw [EInfDen, EInfDen, hb, hprev])⟩⟩

private def stepComplex (cut : ℤ) : FilteredComplex ℤ (ℤ × ℤ) where
  d := 0
  d_comp_d := by simp
  F p := if p < cut then ⊥ else ⊤
  mono := by
    intro p q hpq
    split_ifs <;> first | exact bot_le | exact le_top | omega
  d_maps := by intro p x hx; exact Submodule.zero_mem _
  bound_lo := cut - 1
  bound_hi := cut
  eq_bot_of_le := by
    intro p hp
    exact if_pos (by omega)
  eq_top_of_ge := by
    intro p hp
    exact if_neg (by omega)

private theorem pageWitness :
    ∃ (fc₁ fc₂ : FilteredComplex ℤ (ℤ × ℤ)),
      fc₁.d = fc₂.d ∧
      (∀ p : ℤ, p ≠ 1 → fc₁.F p = fc₂.F p) ∧
      (∃ x : EPage fc₁ 1 1, x ≠ 0) ∧ (∀ x : EPage fc₂ 1 1, x = 0) := by
  refine ⟨stepComplex 1, stepComplex 2, rfl, ?_, ?_, ?_⟩
  · intro p hp
    change (if p < 1 then ⊥ else ⊤ : Submodule ℤ (ℤ × ℤ)) =
      (if p < 2 then ⊥ else ⊤)
    split_ifs <;> first | rfl | omega
  · have hn : EPageNum (stepComplex 1) 1 1 = ⊤ := by
      simp [EPageNum, ZPage, stepComplex]
    have hd : EPageDen (stepComplex 1) 1 1 = ⊥ := by
      simp [EPageDen, BPage, stepComplex]
    change ∃ x : subquotient (EPageNum (stepComplex 1) 1 1)
      (EPageDen (stepComplex 1) 1 1), x ≠ 0
    rw [hn, hd]
    let v : (⊤ : Submodule ℤ (ℤ × ℤ)) := ⟨(1, 0), Submodule.mem_top⟩
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    intro hx
    have hm := (Submodule.Quotient.mk_eq_zero _).mp hx
    change (1, 0) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) at hm
    simp at hm
  · have hn : EPageNum (stepComplex 2) 1 1 = ⊥ := by
      simp [EPageNum, ZPage, stepComplex]
    intro x
    obtain ⟨v, rfl⟩ := (Submodule.Quotient.mk_surjective _) x
    have hv : (v : ℤ × ℤ) = 0 := by
      have hle : EPageNum (stepComplex 2) 1 1 ≤ ⊥ := le_of_eq hn
      have hm : (v : ℤ × ℤ) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := hle v.property
      simpa using hm
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (v : ℤ × ℤ) ∈ EPageDen (stepComplex 2) 1 1
    rw [hv]
    exact Submodule.zero_mem _

private theorem indexGrowth {idx : ℤ → ℤ} (h : StrictMono idx) (k : ℤ) (n : ℕ) :
    idx k + n ≤ idx (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h (show k + (n : ℤ) < k + (n.succ : ℤ) by omega)
    simp only [Int.natCast_succ] at hs ⊢
    omega

private theorem thinningBounds (fc K : FilteredComplex R C) (idx : ℤ → ℤ)
    (hd : K.d = fc.d) (hidx : StrictMono idx) (hF : ∀ k : ℤ, K.F k = fc.F (idx k))
    (r : ℕ) (k : ℤ) (hr : 1 ≤ r) :
    ZPage K r k ≤ ZPage fc r (idx k) ∧ BPage fc r (idx k) ≤ BPage K r k := by
  have hZ := indexGrowth hidx (k - (r : ℤ)) r
  rw [sub_add_cancel] at hZ
  have hB := indexGrowth hidx k (r - 1)
  have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  simp only [hcast, ← add_sub_assoc] at hB
  constructor
  · simp only [ZPage, hF, hd]
    exact inf_le_inf le_rfl (Submodule.comap_mono (fc.mono (by omega)))
  · simp only [BPage, hF, hd]
    exact inf_le_inf le_rfl (Submodule.map_mono (fc.mono hB))
end

theorem OMA.solution : type_of% @OMA.S_mo_181221.main := by
  refine ⟨?_, pageWitness, ?_, ?_, ?_⟩
  · intro R _ C _ _ fc₁ fc₂ q hd hF
    refine ⟨?_, ?_, ?_, hStepShortExact fc₁ q, hStepShortExact fc₂ q⟩
    · intro r p hp hprev hz hb
      exact comparePages fc₁ fc₂ r p p hd (hF p hp) (hF _ (by omega))
        (hF _ (by omega)) (hF _ (by omega))
    · intro p hp hprev
      exact compareLimits fc₁ fc₂ p p hd (hF p hp) (hF _ (by omega))
    · have hprev := hF (q - 1) (by omega)
      have hnext := hF (q + 1) (by omega)
      exact ⟨subquotientEquiv (by rw [HStepNum, HStepNum, ZInf, ZInf, hd, hprev, hnext])
        (by rw [BInf, BInf, hd, hprev, hnext])⟩
  · intro R _ C _ _ fc q
    refine ⟨?_, ?_, coarsenFirstShortExact fc q⟩
    · intro k hk
      exact compareFirstPages (coarsenAt fc q) fc k k rfl
        (coarsenFOfLt fc (by omega)) (coarsenFOfLt fc (by omega))
    · intro k hk
      refine compareFirstPages (coarsenAt fc q) fc k (k + 1) rfl
        (coarsenFOfGe fc (by omega)) ?_
      rw [coarsenFOfGe fc (by omega : q ≤ k - 1), sub_add_cancel, add_sub_cancel_right]
  · intro R _ C _ _ fc K idx hd hidx hF r k hr
    exact thinningBounds fc K idx hd hidx hF r k hr
  · intro R _ C _ _ fc q
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      exact (compareLimits (coarsenAt fc q) fc k k rfl
        (coarsenFOfLt fc hk) (coarsenFOfLt fc (by omega))).2.2
    · intro k hk
      refine (compareLimits (coarsenAt fc q) fc k (k + 1) rfl
        (coarsenFOfGe fc hk.le) ?_).2.2
      rw [coarsenFOfGe fc (by omega : q ≤ k - 1), sub_add_cancel, add_sub_cancel_right]
    · unfold EInf EInfNum EInfDen ZInf BInf
      rw [coarsenFOfGe fc le_rfl, coarsenFOfLt fc (by omega : q - 1 < q)]
      have hs := hStepShortExact fc q
      exact hs
