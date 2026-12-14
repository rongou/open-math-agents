import OMAStatements.S_mo_292414
import Mathlib
-- Credit: @pankajarm

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OMA.X191C

open OMA.S_mo_292414

variable {X : Scheme} [IsIntegral X]

theorem val_res {U V : X.Opens} (hVU : V ≤ U) (hV : Nonempty V) (hU : Nonempty U) (s : Γ(X, U)) :
    valAt X V hV (X.presheaf.map (homOfLE hVU).op s) = valAt X U hU s := by
  simp only [valAt, Scheme.germToFunctionField]
  exact X.presheaf.germ_res_apply (homOfLE hVU) _ _ s

theorem val_res' {U V : X.Opens} (i : V ⟶ U) (hV : Nonempty V) (hU : Nonempty U) (s : Γ(X, U)) :
    valAt X V hV (X.presheaf.map i.op s) = valAt X U hU s := by
  simp only [valAt, Scheme.germToFunctionField]
  exact X.presheaf.germ_res_apply i _ _ s

theorem val_mul {U : X.Opens} (h : Nonempty U) (s t : Γ(X, U)) :
    valAt X U h (s * t) = valAt X U h s * valAt X U h t :=
  (X.germToFunctionField U).hom.map_mul s t

theorem val_pow {U : X.Opens} (h : Nonempty U) (s : Γ(X, U)) (n : Nat) :
    valAt X U h (s ^ n) = valAt X U h s ^ n :=
  (X.germToFunctionField U).hom.map_pow s n

theorem val_one {U : X.Opens} (h : Nonempty U) :
    valAt X U h 1 = 1 :=
  (X.germToFunctionField U).hom.map_one

theorem val_inj {U : X.Opens} (h : Nonempty U) {s t : Γ(X, U)}
    (e : valAt X U h s = valAt X U h t) : s = t := by
  have := h
  exact X.germToFunctionField_injective U e

theorem val_zero {U : X.Opens} (h : Nonempty U) : valAt X U h 0 = 0 := map_zero _

theorem val_ne_zero {U : X.Opens} (h : Nonempty U) {s : Γ(X, U)} (hs : s ≠ 0) :
    valAt X U h s ≠ 0 := by
  intro e; rw [← val_zero h] at e; exact hs (val_inj h e)

theorem reg_of {U : X.Opens} {a : X.functionField} (h : Nonempty U) (s : Γ(X, U))
    (e : valAt X U h s = a) : RegularOn X U a := fun _ => ⟨s, e⟩

theorem reg_mono {U V : X.Opens} (hVU : V ≤ U) {a : X.functionField}
    (h : RegularOn X U a) : RegularOn X V a := by
  intro hV
  have hU : Nonempty U := by
    obtain ⟨⟨x, hx⟩⟩ := hV; exact ⟨⟨x, hVU hx⟩⟩
  obtain ⟨s, hs⟩ := h hU
  exact ⟨_, (val_res hVU hV hU s).trans hs⟩

theorem reg_mul {U : X.Opens} {a b : X.functionField} (ha : RegularOn X U a)
    (hb : RegularOn X U b) : RegularOn X U (a * b) := by
  intro h
  obtain ⟨s, hs⟩ := ha h
  obtain ⟨t, ht⟩ := hb h
  exact ⟨s * t, by rw [val_mul, hs, ht]⟩

theorem inter_ne {U V : X.Opens} (hU : Nonempty U) (hV : Nonempty V) : Nonempty ↥(U ⊓ V) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨y, hy⟩⟩ := hV
  obtain ⟨z, hz1, hz2⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨⟨z, hz1, hz2⟩⟩

theorem top_ne : Nonempty ↥(⊤ : X.Opens) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨⟨x, trivial⟩⟩

theorem reg_top_res {U : X.Opens} (f : Γ(X, ⊤)) :
    RegularOn X U (valAt X ⊤ top_ne f) := by
  intro h
  exact ⟨_, val_res le_top h top_ne f⟩

theorem glue_local {U : X.Opens} {a : X.functionField}
    (H : ∀ x ∈ U, ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ RegularOn X V a) : RegularOn X U a := by
  intro hU
  choose V hVU hxV hreg using H
  have hne : ∀ x : U, Nonempty ↥(V x.1 x.2) := fun x => ⟨⟨x.1, hxV x.1 x.2⟩⟩
  choose sf hsf using fun x : U => hreg x.1 x.2 (hne x)
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 (fun x : U => V x.1 x.2) sf := by
    intro x y
    have hxy := inter_ne (hne x) (hne y)
    apply val_inj hxy
    exact (val_res' _ hxy (hne x) (sf x)).trans
      ((hsf x).trans ((hsf y).symm.trans (val_res' _ hxy (hne y) (sf y)).symm))
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun x : U => V x.1 x.2) U
    (fun x => homOfLE (hVU x.1 x.2))
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV x hx⟩) sf hcomp
  refine ⟨s, ?_⟩
  obtain ⟨x⟩ := id hU
  have := hs x
  exact (val_res' (homOfLE (hVU x.1 x.2)) (hne x) hU s).symm.trans
    ((congrArg (valAt X _ (hne x)) this).trans (hsf x))


theorem affine_loc {V : X.Opens} (hV : IsAffineOpen V) (hVne : Nonempty V) (f : Γ(X, V))
    (hD : Nonempty ↥(X.basicOpen f)) {a : X.functionField}
    (ha : RegularOn X (X.basicOpen f) a) :
    ∃ N : Nat, ∃ b : Γ(X, V), valAt X V hVne b = valAt X V hVne f ^ N * a := by
  obtain ⟨t, ht⟩ := ha hD
  have := hV.isLocalization_basicOpen f
  obtain ⟨⟨b, ⟨_, N, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers f) t
  have e2 := congrArg (valAt X _ hD) e
  have hr : ∀ c, valAt X _ hD (algebraMap Γ(X, V) Γ(X, X.basicOpen f) c) = valAt X V hVne c :=
    fun c => val_res' (homOfLE (X.basicOpen_le f)) hD hVne c
  simp only at e2
  rw [val_mul hD, hr, hr, val_pow hVne, ht] at e2
  exact ⟨N, b, by rw [← e2, mul_comm]⟩

omit [IsIntegral X] in
theorem affine_nbhd {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U := by
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨V, hV, hxV, hVU⟩

omit [IsIntegral X] in
theorem fin_cover [CompactSpace X] (V : X → X.Opens) (hV : ∀ x, x ∈ V x) (N : X → Nat) :
    ∃ M, ∀ y, ∃ x, y ∈ V x ∧ N x ≤ M := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hV y⟩)
  refine ⟨∑ x ∈ t, N x, fun y => ?_⟩
  have := ht (Set.mem_univ y)
  simp only [Set.mem_iUnion] at this
  obtain ⟨x, hxt, hy⟩ := this
  exact ⟨x, hy, Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxt⟩

theorem gv_res {V : X.Opens} (hV : Nonempty V) (f : Γ(X, ⊤)) :
    valAt X V hV (X.presheaf.map (homOfLE le_top).op f) = valAt X ⊤ top_ne f :=
  val_res' _ hV top_ne f

theorem pow_ext [CompactSpace X] (f : Γ(X, ⊤)) (hf : Nonempty ↥(X.basicOpen f))
    (U : X → X.Opens) (hU : ∀ x, x ∈ U x) (a : X → X.functionField)
    (ha : ∀ x, RegularOn X (U x ⊓ X.basicOpen f) (a x)) :
    ∃ M : Nat, ∀ y, ∃ x, ∃ V : X.Opens, y ∈ V ∧ V ≤ U x ∧
      RegularOn X V (valAt X ⊤ top_ne f ^ M * a x) := by
  choose V hV hxV hVU using fun x => affine_nbhd (hU x)
  have hVne : ∀ x, Nonempty ↥(V x) := fun x => ⟨⟨x, hxV x⟩⟩
  have hN : ∀ x, ∃ N : Nat, RegularOn X (V x) (valAt X ⊤ top_ne f ^ N * a x) := by
    intro x
    let fx := X.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op f
    have hb : X.basicOpen fx = V x ⊓ X.basicOpen f := X.basicOpen_res f _
    have hD : Nonempty ↥(X.basicOpen fx) := by rw [hb]; exact inter_ne (hVne x) hf
    have hreg : RegularOn X (X.basicOpen fx) (a x) := by
      rw [hb]; exact reg_mono (inf_le_inf_right _ (hVU x)) (ha x)
    obtain ⟨N, b, hbv⟩ := affine_loc (hV x) (hVne x) fx hD hreg
    refine ⟨N, reg_of (hVne x) b ?_⟩
    rw [hbv, gv_res (hVne x)]
  choose N hN using hN
  obtain ⟨M, hM⟩ := fin_cover V hxV N
  refine ⟨M, fun y => ?_⟩
  obtain ⟨x, hy, hle⟩ := hM y
  refine ⟨x, V x, hy, hVU x, ?_⟩
  have := reg_mul (reg_top_res (U := V x) (f ^ (M - N x))) (hN x)
  rwa [val_pow top_ne, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at this


section line
variable (L : Line X)

theorem g_inv (i j : X) : L.g i j * L.g j i = 1 := by rw [L.cocycle, L.diag]

theorem g_ne (i j : X) : L.g i j ≠ 0 := by
  intro h; have := g_inv L i j; rw [h, zero_mul] at this; exact zero_ne_one this

theorem g_neg_one (i j : X) : L.g i j ^ (-1 : ℤ) = L.g j i := by
  rw [zpow_neg_one]; exact inv_eq_of_mul_eq_one_right (g_inv L i j)

theorem glue_iff (n : ℤ) (s : ∀ i, Γ(X, L.U i)) (j : X) :
    Glues L n s ↔ ∃ a : X.functionField, ∀ i, coeff L s i = L.g i j ^ n * a := by
  constructor
  · intro h; exact ⟨coeff L s j, fun i => h i j⟩
  · rintro ⟨a, ha⟩ i k
    rw [ha i, ha k, ← mul_assoc, ← mul_zpow, L.cocycle]

theorem coeff_ne (s : ∀ i, Γ(X, L.U i)) (i : X) (h : s i ≠ 0) : coeff L s i ≠ 0 :=
  val_ne_zero _ h

theorem neI (i : X) : Nonempty ↥(L.U i) := ⟨⟨i, L.mem i⟩⟩

theorem mult_of_glues (s : ∀ i, Γ(X, L.U i)) (hs : Glues L (-1) s) (i j : X)
    (h : Nonempty ↥(L.U i ⊓ L.U j : X.Opens)) (u : Γ(X, L.U i ⊓ L.U j))
    (hu : valAt X _ h u = L.g i j) :
    X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i) * u =
      X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j) := by
  apply val_inj h
  rw [val_mul h, val_res' _ h (neI L i), val_res' _ h (neI L j), hu]
  have := hs i j
  unfold coeff at this
  rw [this, g_neg_one, mul_comm, ← mul_assoc, g_inv, one_mul]

theorem glues_of_mult (s : ∀ i, Γ(X, L.U i))
    (hs : ∀ (i j : X) (h : Nonempty ↥(L.U i ⊓ L.U j : X.Opens))
    (u : Γ(X, L.U i ⊓ L.U j)), valAt X _ h u = L.g i j →
      X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i) * u =
      X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j)) : Glues L (-1) s := by
  intro i j
  have h := inter_ne (neI L i) (neI L j)
  obtain ⟨u, hu⟩ := L.reg i j h
  have e := congrArg (valAt X _ h) (hs i j h u hu)
  rw [val_mul h, val_res' _ h (neI L i), val_res' _ h (neI L j), hu] at e
  unfold coeff
  rw [← e, g_neg_one, mul_comm, mul_assoc, g_inv, mul_one]

theorem dual_iff : HasDual L ↔ Nontrivial (Multipliers L) := by
  let z : Multipliers L := ⟨0, fun i j h u _ => by simp⟩
  constructor
  · rintro ⟨s, hs, i, hi⟩
    refine nontrivial_of_ne ⟨s, mult_of_glues L s hs⟩ z ?_
    intro e
    apply hi
    have := congrArg (fun m : Multipliers L => m.1 i) e
    exact this
  · intro hn
    obtain ⟨m, hm⟩ := exists_ne z
    have : m.1 ≠ 0 := by
      intro e; apply hm; exact Subtype.ext e
    obtain ⟨i, hi⟩ := Function.ne_iff.mp this
    exact ⟨m.1, glues_of_mult L m.1 m.2, i, hi⟩

end line


theorem bo_ne {U : X.Opens} (s : Γ(X, U)) : Nonempty (X.basicOpen s) ↔ s ≠ 0 := by
  constructor
  · rintro ⟨⟨y, hy⟩⟩ rfl
    rw [X.basicOpen_zero] at hy; exact hy
  · intro hs
    by_contra hne
    apply hs
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    exact eq_bot_iff.mpr fun y hy => (hne ⟨⟨y, hy⟩⟩).elim

theorem obs_iff : Obstruction X ↔ ¬ SmallOpens X := by
  constructor
  · rintro ⟨V, hV, h⟩ hS
    obtain ⟨f, hfne, hfle⟩ := hS V hV
    exact (bo_ne f).mp hfne (h f hfle)
  · intro hS
    unfold SmallOpens at hS
    push Not at hS
    obtain ⟨V, hV, h⟩ := hS
    refine ⟨V, hV, fun f hf => ?_⟩
    by_contra hf0
    exact h f ((bo_ne f).mpr hf0) hf

theorem small_of_dual (L : Line X) (hA : Ample L) (hD : HasDual L) : SmallOpens X := by
  intro V hV
  obtain ⟨⟨x, hx⟩⟩ := hV
  obtain ⟨n, hn, s, hs, W, hWa, hxW, hWV, hWs⟩ := hA V x hx
  obtain ⟨σ, hσ, i0, hi0⟩ := hD
  have key : ∀ i, coeff L s i * coeff L σ i ^ n = coeff L s x * coeff L σ x ^ n := by
    intro i
    rw [hs i x, hσ i x, zpow_natCast, mul_pow, g_neg_one]
    calc _ = (L.g i x * L.g x i) ^ n * (coeff L s x * coeff L σ x ^ n) := by ring
      _ = _ := by rw [g_inv, one_pow, one_mul]
  have hreg : RegularOn X ⊤ (coeff L s x * coeff L σ x ^ n) :=
    glue_local fun y _ => ⟨L.U y, le_top, L.mem y,
      reg_of (neI L y) (s y * σ y ^ n) (by rw [val_mul (neI L y), val_pow (neI L y), ← key y]; rfl)⟩
  obtain ⟨F, hF⟩ := hreg top_ne
  have hsx : s x ≠ 0 := by
    intro h0
    have : x ∈ X.basicOpen (s x) := by rw [← hWs x]; exact ⟨hxW, L.mem x⟩
    rw [h0, X.basicOpen_zero] at this; exact this
  have hσx : coeff L σ x ≠ 0 := by
    rw [hσ x i0]; exact mul_ne_zero (zpow_ne_zero _ (g_ne L x i0)) (coeff_ne L σ i0 hi0)
  have ha0 : coeff L s x * coeff L σ x ^ n ≠ 0 := mul_ne_zero (coeff_ne L s x hsx) (pow_ne_zero _ hσx)
  refine ⟨F, ?_, ?_⟩
  · refine (bo_ne _).mpr ?_; rintro rfl; apply ha0; rw [← hF, val_zero top_ne]
  · intro y hy
    have hFy : X.presheaf.map (homOfLE (le_top : L.U y ≤ ⊤)).op F = s y * σ y ^ n := by
      apply val_inj (neI L y)
      rw [val_res' _ (neI L y) top_ne, hF, val_mul (neI L y), val_pow (neI L y), ← key y]; rfl
    have : y ∈ X.basicOpen (X.presheaf.map (homOfLE (le_top : L.U y ≤ ⊤)).op F) := by
      rw [X.basicOpen_res]; exact ⟨L.mem y, hy⟩
    rw [hFy, X.basicOpen_mul] at this
    have h2 : y ∈ X.basicOpen (s y) := this.1
    rw [← hWs y] at h2
    exact hWV h2.1

theorem dual_of_small [CompactSpace X] (hS : SmallOpens X) (L : Line X) : HasDual L := by
  obtain ⟨j0⟩ := (inferInstance : Nonempty X)
  obtain ⟨f, hfne, hfle⟩ := hS (L.U j0) (neI L j0)
  obtain ⟨M, hM⟩ := pow_ext f hfne L.U L.mem (fun x => L.g j0 x)
    (fun x => reg_mono (V := L.U x ⊓ X.basicOpen f) (U := L.U j0 ⊓ L.U x)
      (fun y hy => ⟨hfle hy.2, hy.1⟩) (L.reg j0 x))
  have hreg : ∀ i, RegularOn X (L.U i) (valAt X ⊤ top_ne f ^ M * L.g j0 i) := by
    intro i
    apply glue_local
    intro y hy
    obtain ⟨x, V, hyV, hVU, hV⟩ := hM y
    refine ⟨V ⊓ L.U i, inf_le_right, (by exact ⟨hyV, hy⟩), ?_⟩
    have := reg_mul (reg_mono inf_le_left hV) (reg_mono (inf_le_inf_right _ hVU) (L.reg x i))
    rwa [mul_assoc, L.cocycle] at this
  choose s hs using fun i => hreg i (neI L i)
  have hf0 : f ≠ 0 := (bo_ne f).mp hfne
  refine ⟨s, ?_, j0, ?_⟩
  · rw [glue_iff L (-1) s j0]
    refine ⟨valAt X ⊤ top_ne f ^ M, fun i => ?_⟩
    unfold coeff; rw [hs i, g_neg_one, mul_comm]
  · intro h0
    have := hs j0
    rw [h0, val_zero (neI L j0), L.diag, mul_one] at this
    exact pow_ne_zero M (val_ne_zero top_ne hf0) this.symm

theorem small_iff_affine [CompactSpace X] (hA : ∃ L : Line X, Ample L) :
    SmallOpens X ↔ ∃ f : Γ(X, ⊤), Nonempty (X.basicOpen f) ∧ IsAffineOpen (X.basicOpen f) := by
  constructor
  · intro hS
    obtain ⟨L, hL⟩ := hA
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨n, hn, s, hs, W, hWa, hxW, hWV, hWs⟩ := hL ⊤ x trivial
    obtain ⟨f, hfne, hfle⟩ := hS W ⟨⟨x, hxW⟩⟩
    refine ⟨f, hfne, ?_⟩
    have : X.basicOpen (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f) = X.basicOpen f := by
      rw [X.basicOpen_res]; exact inf_eq_right.mpr hfle
    rw [← this]; exact hWa.basicOpen _
  · rintro ⟨f0, hne, haff⟩ V hV
    have hVA := inter_ne hV hne
    obtain ⟨⟨z, hzV, hzA⟩⟩ := hVA
    obtain ⟨h', hh'V, hzh'⟩ := haff.exists_basicOpen_le (V := V) ⟨z, hzV⟩ hzA
    obtain ⟨M, hM⟩ := pow_ext f0 hne (fun _ => ⊤) (fun _ => trivial) (fun _ => valAt X _ hne h')
      (fun x => by rw [top_inf_eq]; exact reg_of hne h' rfl)
    have hreg : RegularOn X ⊤ (valAt X ⊤ top_ne f0 ^ M * valAt X _ hne h') := by
      apply glue_local
      intro y _
      obtain ⟨x, V', hyV, -, hV'⟩ := hM y
      exact ⟨V', le_top, hyV, hV'⟩
    obtain ⟨G, hG⟩ := hreg top_ne
    have hh0 : h' ≠ 0 := (bo_ne h').mp ⟨⟨z, hzh'⟩⟩
    have hf0 : valAt X ⊤ top_ne f0 ≠ 0 := val_ne_zero top_ne ((bo_ne f0).mp hne)
    refine ⟨G * f0, ?_, ?_⟩
    · refine (bo_ne _).mpr ?_; intro h0
      have := congrArg (valAt X ⊤ top_ne) h0
      rw [val_mul top_ne, hG, val_zero top_ne] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf0) (val_ne_zero hne hh0)) hf0 this
    · intro y hy
      rw [X.basicOpen_mul] at hy
      obtain ⟨hyG, hyA⟩ := hy
      have hr : X.presheaf.map (homOfLE (X.basicOpen_le f0)).op G =
          (X.presheaf.map (homOfLE (X.basicOpen_le f0)).op f0) ^ M * h' := by
        apply val_inj hne
        rw [val_res' _ hne top_ne, hG, val_mul hne, val_pow hne, val_res' _ hne top_ne]
      have : y ∈ X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le f0)).op G) := by
        rw [X.basicOpen_res]; exact ⟨hyA, hyG⟩
      rw [hr, X.basicOpen_mul] at this
      exact hh'V this.2

omit [IsIntegral X] in
theorem qa_nbhd [X.IsQuasiAffine] {V : X.Opens} {x : X} (hx : x ∈ V) :
    ∃ r : Γ(X, ⊤), IsAffineOpen (X.basicOpen r) ∧ x ∈ X.basicOpen r ∧ X.basicOpen r ≤ V := by
  obtain ⟨_, ⟨r, hr, rfl⟩, hxr, hrV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (Scheme.IsQuasiAffine.isBasis_basicOpen X) hx
  exact ⟨r, hr, hxr, hrV⟩

omit [IsIntegral X] in
theorem sep_iff [CompactSpace X] : Separates X ↔ X.IsQuasiAffine := by
  constructor
  · intro hS
    apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
    intro x
    obtain ⟨W, hW, hxW, -⟩ := affine_nbhd (U := ⊤) (x := x) trivial
    obtain ⟨f, hxf, hfW⟩ := hS W x hxW
    refine ⟨f, ?_, hxf⟩
    have : X.basicOpen (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f) = X.basicOpen f := by
      rw [X.basicOpen_res]; exact inf_eq_right.mpr hfW
    rw [← this]; exact hW.basicOpen _
  · intro hQ V x hx
    obtain ⟨r, -, hxr, hrV⟩ := qa_nbhd hx
    exact ⟨r, hxr, hrV⟩

theorem unit_iff [CompactSpace X] : Ample (unitLine X) ↔ Separates X := by
  constructor
  · intro hA V x hx
    obtain ⟨n, hn, s, hs, W, hWa, hxW, hWV, hWs⟩ := hA V x hx
    refine ⟨s x, ?_, ?_⟩
    · exact (hWs x).le ⟨hxW, trivial⟩
    · exact fun y hy => hWV ((hWs x).ge hy).1
  · intro hS
    have hQ := sep_iff.mp hS
    intro V x hx
    obtain ⟨r, hr, hxr, hrV⟩ := qa_nbhd hx
    refine ⟨1, one_pos, fun _ => r, ?_, X.basicOpen r, hr, hxr, hrV, fun i => inf_top_eq _⟩
    intro i j
    simp only [unitLine, coeff, one_zpow, one_mul]

theorem sol : type_of% @OMA.S_mo_292414.main := by
  intro Y _ _ hA
  refine ⟨unit_iff, ?_, ?_, ?_, fun hS L => dual_of_small hS L, sep_iff, small_iff_affine hA,
    dual_iff, fun L n s j => glue_iff L n s j⟩
  · constructor
    · rintro ⟨L, hL, hD⟩; exact small_of_dual L hL hD
    · intro hS
      obtain ⟨L, hL⟩ := hA
      exact ⟨L, hL, dual_of_small hS L⟩
  · rw [obs_iff]
    constructor
    · rintro ⟨L, hL, hnd⟩ hS; exact hnd (dual_of_small hS L)
    · intro hnS
      obtain ⟨L, hL⟩ := hA
      exact ⟨L, hL, fun hD => hnS (small_of_dual L hL hD)⟩
  · rw [obs_iff]
    constructor
    · intro h hS
      obtain ⟨L, hL⟩ := hA
      exact h L hL (dual_of_small hS L)
    · intro hnS L hL hD; exact hnS (small_of_dual L hL hD)

end OMA.X191C

theorem OMA.solution : type_of% @OMA.S_mo_292414.main := OMA.X191C.sol
