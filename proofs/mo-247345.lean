import OMAStatements.S_mo_247345
open OMA.S_mo_247345
open Set
open scoped BigOperators

namespace Counter247345

abbrev X := WithTop (WithBot ℤ)
abbrev G := Multiplicative ℤ

def pt (n : ℤ) : X := ((n : WithBot ℤ) : X)

@[simp] lemma pt_lt (m n : ℤ) : pt m < pt n ↔ m < n := by simp [pt]
@[simp] lemma pt_le (m n : ℤ) : pt m ≤ pt n ↔ m ≤ n := by simp [pt]
@[simp] lemma pt_eq (m n : ℤ) : pt m = pt n ↔ m = n := by simp [pt]
@[simp] lemma bot_lt_pt (n : ℤ) : ⊥ < pt n := by
  change (↑(⊥ : WithBot ℤ) : X) < ↑(n : WithBot ℤ)
  rw [WithTop.coe_lt_coe]
  simp
@[simp] lemma pt_lt_top (n : ℤ) : pt n < ⊤ := by simp [pt]

lemma casesX (x : X) : x = ⊥ ∨ x = ⊤ ∨ ∃ n, x = pt n := by
  induction x using WithTop.recTopCoe with
  | top => exact Or.inr (Or.inl rfl)
  | coe x =>
    induction x using WithBot.recBotCoe with
    | bot => exact Or.inl rfl
    | coe n => exact Or.inr (Or.inr ⟨n, rfl⟩)

noncomputable def shift (g : G) : X ≃o X :=
  (OrderIso.addRight (2 * g.toAdd)).withBotCongr.withTopCongr

noncomputable instance : MulAction G X where
  smul g x := shift g x
  one_smul x := by
    rcases casesX x with rfl | rfl | ⟨n, rfl⟩
    · rfl
    · rfl
    · change pt (n + 2 * (0 : ℤ)) = pt n
      simp
  mul_smul g h x := by
    rcases casesX x with rfl | rfl | ⟨n, rfl⟩
    · rfl
    · rfl
    · change pt (n + 2 * (g.toAdd + h.toAdd)) = pt (n + 2 * h.toAdd + 2 * g.toAdd)
      congr 1
      ring

@[simp] lemma smul_top (g : G) : g • (⊤ : X) = ⊤ := rfl
@[simp] lemma smul_bot (g : G) : g • (⊥ : X) = ⊥ := rfl
@[simp] lemma smul_pt (g : G) (n : ℤ) : g • pt n = pt (n + 2 * g.toAdd) := rfl

instance : ContinuousSMul G X where
  continuous_smul := continuous_prod_of_discrete_left.mpr fun g => (shift g).continuous

def Z : Set X := {⊥, ⊤}

@[simp] lemma pt_not_Z (n : ℤ) : pt n ∉ Z := by
  simp [Z, ne_of_gt (bot_lt_pt n), ne_of_lt (pt_lt_top n)]

lemma closedZ : IsClosed Z := by
  change IsClosed ({⊥} ∪ {⊤} : Set X)
  exact isClosed_singleton.union isClosed_singleton

lemma invZ : InvariantSet G Z := by
  intro g x hx
  rcases (show x = ⊥ ∨ x = ⊤ by simpa [Z] using hx) with rfl | rfl <;> simp [Z]

lemma open_single_pt (n : ℤ) : IsOpen ({pt n} : Set X) := by
  have he : Ioo (pt (n-1)) (pt (n+1)) = {pt n} := by
    ext x
    rcases casesX x with rfl | rfl | ⟨m, rfl⟩
    · simp [not_lt_of_ge (bot_le : (⊥ : X) ≤ pt (n-1)), ne_of_lt (bot_lt_pt n)]
    · simp [not_lt_of_ge (le_top : pt (n+1) ≤ (⊤ : X)), ne_of_gt (pt_lt_top n)]
    · simp only [mem_Ioo, pt_lt, mem_singleton_iff, pt_eq]
      omega
  rw [← he]
  exact isOpen_Ioo

instance : DiscreteTopology (Zᶜ : Set X) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rcases casesX x.val with hx | hx | ⟨n, hn⟩
  · exact (x.property (by simp [Z, hx])).elim
  · exact (x.property (by simp [Z, hx])).elim
  · convert (open_single_pt n).preimage continuous_subtype_val using 1
    ext y
    simp [← hn, Subtype.ext_iff]

def parity (n : ℤ) : Bool := if n % 2 = 0 then false else true

noncomputable def q (x : (Zᶜ : Set X)) : Bool :=
  parity (Classical.choose (show ∃ n, x.val = pt n from by
    rcases casesX x.val with hx | hx | hn
    · exact (x.property (by simp [Z, hx])).elim
    · exact (x.property (by simp [Z, hx])).elim
    · exact hn))

lemma q_pt (n : ℤ) (h : pt n ∈ Zᶜ) : q ⟨pt n, h⟩ = parity n := by
  unfold q
  congr 1
  apply (pt_eq _ _).mp
  exact (Classical.choose_spec (show ∃ m, pt n = pt m from ⟨n, rfl⟩)).symm

abbrev A (b : Bool) := fiberWithZ Z q b

@[simp] lemma pt_mem_A (b : Bool) (n : ℤ) : pt n ∈ A b ↔ parity n = b := by
  constructor
  · rintro (⟨x, hx, he⟩ | hz)
    · have hq : q x = b := hx
      have hh : x = ⟨pt n, fun h => pt_not_Z n h⟩ := Subtype.ext he
      simpa [hh, q_pt] using hq
    · exact (pt_not_Z n hz).elim
  · intro h
    exact Or.inl ⟨⟨pt n, fun hz => pt_not_Z n hz⟩, by simpa [q_pt] using h, rfl⟩

lemma closedA (b : Bool) : IsClosed (A b) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  rcases casesX x with rfl | rfl | ⟨n, rfl⟩
  · exact (hx (Or.inr (by simp [Z]))).elim
  · exact (hx (Or.inr (by simp [Z]))).elim
  · exact Filter.mem_of_superset ((open_single_pt n).mem_nhds (by simp)) (by intro y hy; rwa [mem_singleton_iff.mp hy])

lemma invA (b : Bool) : InvariantSet G (A b) := by
  intro g x hx
  rcases casesX x with rfl | rfl | ⟨n, rfl⟩
  · simpa using hx
  · simpa using hx
  · simp only [smul_pt, pt_mem_A] at *
    have he : (n + 2 * g.toAdd) % 2 = n % 2 := by omega
    simpa [parity, he] using hx

def residue (b : Bool) : ℤ := if b then 1 else 0
def coord (b : Bool) (n : ℤ) : ℤ := 2*n + residue b

lemma parity_coord (b : Bool) (n : ℤ) : parity (coord b n) = b := by
  cases b <;> simp [parity, coord, residue]

lemma coord_surj {b : Bool} {m : ℤ} (h : parity m = b) : ∃ n, m = coord b n := by
  refine ⟨m / 2, ?_⟩
  cases b <;> simp [parity, coord, residue] at * <;> omega

def p (b : Bool) (n : ℤ) : A b := ⟨pt (coord b n), (pt_mem_A _ _).mpr (parity_coord _ _)⟩

def lo (b : Bool) : A b := ⟨⊥, Or.inr (by simp [Z])⟩
def hi (b : Bool) : A b := ⟨⊤, Or.inr (by simp [Z])⟩

lemma casesA (b : Bool) (x : A b) : x = lo b ∨ x = hi b ∨ ∃ n, x = p b n := by
  rcases casesX x.val with h | h | ⟨m, h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · have hm : pt m ∈ A b := h ▸ x.property
    obtain ⟨n, hn⟩ := coord_surj ((pt_mem_A b m).mp hm)
    exact Or.inr (Or.inr ⟨n, Subtype.ext (h.trans (congrArg pt hn))⟩)

@[simp] lemma p_eq (b : Bool) (m n : ℤ) : p b m = p b n ↔ m = n := by
  simp only [Subtype.ext_iff, p, pt_eq, coord]
  omega

@[simp] lemma act_p (b : Bool) (g : G) (n : ℤ) :
    restrictedAction (invA b) g (p b n) = p b (n + g.toAdd) := by
  apply Subtype.ext
  change g • pt (coord b n) = pt (coord b (n + g.toAdd))
  rw [smul_pt, pt_eq]
  simp [coord]
  omega

lemma testInd {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (U : Set T) (hU : IsClopen U) :
    U.indicator (fun _ => (1 : ℂ)) ∈ TestFunctions T :=
  Submodule.subset_span ⟨U, hU.1.isCompact, hU.2, rfl⟩

noncomputable def ind {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (U : Set T) (hU : IsClopen U) : TestFunctions T :=
  ⟨U.indicator (fun _ => 1), testInd U hU⟩

lemma locally {T : Type*} [TopologicalSpace T] [T2Space T] (f : TestFunctions T) :
    IsLocallyConstant f.val := by
  apply Submodule.span_induction (p := fun f _ => IsLocallyConstant f) _ _ _ _ f.property
  · rintro _ ⟨U, hc, ho, rfl⟩
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    by_cases hx : x ∈ U
    · exact ⟨U, ho, hx, fun y hy => by simp [indicator_of_mem, hx, hy]⟩
    · exact ⟨Uᶜ, hc.isClosed.isOpen_compl, hx, fun y hy => by
        simp [indicator_of_notMem, hx, show y ∉ U from hy]⟩
  · exact IsLocallyConstant.const 0
  · intro f g _ _ hf hg
    exact hf.add hg
  · intro c f _ hf
    exact hf.comp (fun z => c * z)

lemma pull_mem {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [CompactSpace T] [T2Space S] (i : T → S) (hi : Continuous i)
    (f : TestFunctions S) : (fun x => f.val (i x)) ∈ TestFunctions T := by
  apply Submodule.span_induction
    (p := fun f _ => (fun x => f (i x)) ∈ TestFunctions T) _ _ _ _ f.property
  · rintro _ ⟨U, hc, ho, rfl⟩
    convert testInd (i ⁻¹' U) ⟨hc.isClosed.preimage hi, ho.preimage hi⟩ using 1
    ext x
    by_cases hx : i x ∈ U <;> simp [indicator_apply, hx]
  · exact (TestFunctions T).zero_mem
  · intro f g _ _ hf hg
    exact (TestFunctions T).add_mem hf hg
  · intro c f _ hf
    exact (TestFunctions T).smul_mem c hf

noncomputable def pull {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [CompactSpace T] [T2Space S] (i : T → S) (hi : Continuous i) :
    TestFunctions S →ₗ[ℂ] TestFunctions T where
  toFun f := ⟨fun x => f.val (i x), pull_mem i hi f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ends {T : Type*} [TopologicalSpace T] [T2Space T]
    (i : T → X) (liftOpen : ∀ U : Set T, IsOpen U →
      ∃ V : Set X, IsOpen V ∧ i ⁻¹' V = U)
    (l h : T) (hl : i l = ⊥) (hh : i h = ⊤) (f : TestFunctions T) :
    ∃ a b : ℤ, ∀ (x : T) (n : ℤ), i x = pt n →
      (n < a → f.val x = f.val l) ∧ (b < n → f.val x = f.val h) := by
  obtain ⟨U, hU, hmem, hconst⟩ := (IsLocallyConstant.iff_exists_open _).mp (locally f) l
  obtain ⟨V, hV, he⟩ := liftOpen U hU
  have hb : (⊥ : X) ∈ V := by
    rw [← hl]
    exact (show l ∈ i ⁻¹' V by rwa [he])
  obtain ⟨c, hc, hcv⟩ := nhds_bot_basis.mem_iff.mp (hV.mem_nhds hb)
  obtain ⟨U', hU', hmem', hconst'⟩ := (IsLocallyConstant.iff_exists_open _).mp (locally f) h
  obtain ⟨V', hV', he'⟩ := liftOpen U' hU'
  have ht : (⊤ : X) ∈ V' := by
    rw [← hh]
    exact (show h ∈ i ⁻¹' V' by rwa [he'])
  obtain ⟨d, hd, hdv⟩ := nhds_top_basis.mem_iff.mp (hV'.mem_nhds ht)
  have hc' : ∃ a : ℤ, ∀ n : ℤ, n < a → pt n < c := by
    rcases casesX c with rfl | rfl | ⟨a, rfl⟩
    · exact (lt_irrefl _ hc).elim
    · exact ⟨0, fun n _ => pt_lt_top n⟩
    · exact ⟨a, fun n hn => (pt_lt _ _).mpr hn⟩
  have hd' : ∃ b : ℤ, ∀ n : ℤ, b < n → d < pt n := by
    rcases casesX d with rfl | rfl | ⟨b, rfl⟩
    · exact ⟨0, fun n _ => bot_lt_pt n⟩
    · exact (lt_irrefl _ hd).elim
    · exact ⟨b, fun n hn => (pt_lt _ _).mpr hn⟩
  obtain ⟨a, ha⟩ := hc'
  obtain ⟨b, hb'⟩ := hd'
  refine ⟨a, b, fun x n hx => ⟨fun hn => hconst x ?_, fun hn => hconst' x ?_⟩⟩
  · rw [← he]
    exact hcv (show i x < c by rw [hx]; exact ha n hn)
  · rw [← he']
    exact hdv (show d < i x by rw [hx]; exact hb' n hn)

lemma stepOpen (n : ℤ) : IsClopen (Ioi (pt n)) := by
  refine ⟨?_, isOpen_Ioi⟩
  have he : (Ioi (pt n))ᶜ = Iio (pt (n+1)) := by
    ext x
    rcases casesX x with rfl | rfl | ⟨m, rfl⟩
    · simp [bot_lt_pt, not_lt_of_ge (bot_le : (⊥ : X) ≤ pt n)]
    · simp [ne_of_lt (pt_lt_top n), not_lt_of_ge (le_top : pt (n+1) ≤ (⊤ : X))]
    · simp only [mem_compl_iff, mem_Ioi, mem_Iio, pt_lt]
      omega
  apply isOpen_compl_iff.mp
  rw [he]
  exact isOpen_Iio

instance (b : Bool) : CompactSpace (A b) :=
  isCompact_iff_compactSpace.mp (closedA b).isCompact

instance : CompactSpace Z := isCompact_iff_compactSpace.mp closedZ.isCompact

lemma actCont (b : Bool) (g : G) : Continuous (restrictedAction (invA b) g) :=
  ((shift g).continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def delta {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (x : T) (h : IsOpen ({x} : Set T)) : TestFunctions T :=
  ind {x} ⟨isClosed_singleton, h⟩

lemma open_p (b : Bool) (n : ℤ) : IsOpen ({p b n} : Set (A b)) := by
  convert (open_single_pt (coord b n)).preimage (continuous_subtype_val : Continuous (Subtype.val : A b → X)) using 1
  ext x
  simp [Subtype.ext_iff, p]

noncomputable def step (b : Bool) (n : ℤ) : TestFunctions (A b) :=
  ind (Subtype.val ⁻¹' Ioi (pt (coord b n)))
    ⟨(stepOpen _).1.preimage continuous_subtype_val, (stepOpen _).2.preimage continuous_subtype_val⟩

@[simp] lemma step_p (b : Bool) (n m : ℤ) :
    (step b n).val (p b m) = if n < m then 1 else 0 := by
  classical
  have he : coord b n < coord b m ↔ n < m := by simp [coord]
  simp [step, ind, indicator_apply, p, he]

@[simp] lemma step_lo (b : Bool) (n : ℤ) : (step b n).val (lo b) = 0 := by
  classical
  simp [step, ind, indicator_apply, lo, not_lt_of_ge (bot_le : (⊥ : X) ≤ pt (coord b n))]

@[simp] lemma step_hi (b : Bool) (n : ℤ) : (step b n).val (hi b) = 1 := by
  classical
  simp [step, ind, indicator_apply, hi, pt_lt_top]

lemma kill_delta (b : Bool) (D : Distribution (A b))
    (hD : D ∈ InvariantDistributions (restrictedAction (invA b))) (n : ℤ) :
    D (delta (p b n) (open_p b n)) = 0 := by
  classical
  let g : G := Multiplicative.ofAdd 1
  obtain ⟨f, hf, hval⟩ := hD g (step b n)
  have he : f - step b n = delta (p b n) (open_p b n) := by
    apply Subtype.ext
    funext x
    change f.val x - (step b n).val x = (delta (p b n) (open_p b n)).val x
    rw [hf]
    rcases casesA b x with rfl | rfl | ⟨m, rfl⟩
    · have hact : restrictedAction (invA b) g (lo b) = lo b := Subtype.ext rfl
      rw [hact]
      simp [delta, ind, indicator_apply, lo, p, Subtype.ext_iff, ne_of_lt (bot_lt_pt _)]
    · have hact : restrictedAction (invA b) g (hi b) = hi b := Subtype.ext rfl
      rw [hact]
      simp [delta, ind, indicator_apply, hi, p, Subtype.ext_iff, ne_of_gt (pt_lt_top _)]
    · rw [act_p]
      change (step b n).val (p b (m+1)) - (step b n).val (p b m) = _
      simp only [step_p, delta, ind, indicator_apply, mem_singleton_iff, p_eq]
      split_ifs <;> first | omega | simp_all
  rw [← he, map_sub, hval, sub_self]

def eval {T : Type*} [TopologicalSpace T] (x : T) : TestFunctions T →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (TestFunctions T).subtype

lemma kill_zero (b : Bool) (D : Distribution (A b))
    (hD : D ∈ InvariantDistributions (restrictedAction (invA b)))
    (f : TestFunctions (A b)) (hl : f.val (lo b) = 0) (hh : f.val (hi b) = 0) :
    D f = 0 := by
  classical
  obtain ⟨a, c, H⟩ := ends (Subtype.val : A b → X)
    (fun U hU => isOpen_induced_iff.mp hU) (lo b) (hi b) rfl rfl f
  let S := Finset.Icc (a / 2 - 1) (c / 2 + 1)
  have hz (n : ℤ) (hn : n ∉ S) : f.val (p b n) = 0 := by
    have hr : 0 ≤ residue b ∧ residue b ≤ 1 := by cases b <;> decide
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hn
    obtain ho | ho := hn
    · exact ((H _ _ rfl).1 (by unfold coord; omega)).trans hl
    · exact ((H _ _ rfl).2 (by unfold coord; omega)).trans hh
  have he : f = ∑ n ∈ S, f.val (p b n) • delta (p b n) (open_p b n) := by
    apply Subtype.ext
    funext x
    change f.val x = eval x (∑ n ∈ S, f.val (p b n) • delta (p b n) (open_p b n))
    rw [map_sum]
    rcases casesA b x with rfl | rfl | ⟨m, rfl⟩
    · rw [hl, Finset.sum_eq_zero]
      intro n hn
      simp [eval, delta, ind, lo, p, Subtype.ext_iff, ne_of_lt (bot_lt_pt _)]
    · rw [hh, Finset.sum_eq_zero]
      intro n hn
      simp [eval, delta, ind, hi, p, Subtype.ext_iff, ne_of_gt (pt_lt_top _)]
    · by_cases hm : m ∈ S
      · rw [Finset.sum_eq_single m]
        · simp [eval, delta, ind]
        · intro n hn hne
          simp [eval, delta, ind, indicator_apply, Ne.symm hne]
        · exact fun hn => (hn hm).elim
      · rw [hz m hm, Finset.sum_eq_zero]
        intro n hn
        have hne : m ≠ n := fun he => hm (he.symm ▸ hn)
        simp [eval, delta, ind, indicator_apply, hne]
  rw [he, map_sum, Finset.sum_eq_zero]
  intro n hn
  rw [map_smul, kill_delta b D hD, smul_zero]

def lowZ : Z := ⟨⊥, by simp [Z]⟩
def highZ : Z := ⟨⊤, by simp [Z]⟩

lemma fixZ (g : G) (z : Z) : restrictedAction invZ g z = z := by
  apply Subtype.ext
  obtain h | h := (show z.val = ⊥ ∨ z.val = ⊤ by simpa [Z] using z.property)
  · change g • z.val = z.val
    rw [h, smul_bot]
  · change g • z.val = z.val
    rw [h, smul_top]

noncomputable def ones (b : Bool) : TestFunctions (A b) :=
  ind univ ⟨isClosed_univ, isOpen_univ⟩

noncomputable def extendZ (b : Bool) : TestFunctions Z →ₗ[ℂ] TestFunctions (A b) :=
  (eval lowZ).smulRight (ones b - step b 0) + (eval highZ).smulRight (step b 0)

def inc (b : Bool) : Z → A b := Set.inclusion Set.subset_union_right

lemma contInc (b : Bool) : Continuous (inc b) := continuous_subtype_val.subtype_mk _

lemma fiberEq (b : Bool) :
    InvariantDistributions (restrictedAction (invA b)) =
      pushforwardDistributions (inc b) (InvariantDistributions (restrictedAction invZ)) := by
  classical
  ext D
  constructor
  · intro hD
    refine ⟨D.comp (extendZ b), ?_, fun f => ?_⟩
    · intro g f
      exact ⟨f, fun z => by rw [fixZ], rfl⟩
    · let h := pull (inc b) (contInc b) f
      refine ⟨h, fun _ => rfl, ?_⟩
      change D f = D (extendZ b h)
      have hz := kill_zero b D hD (f - extendZ b h) ?_ ?_
      · rwa [map_sub, sub_eq_zero] at hz
      · change f.val (lo b) - (h.val lowZ * ((ones b).val (lo b) - (step b 0).val (lo b)) +
          h.val highZ * (step b 0).val (lo b)) = 0
        change h.val lowZ - _ = _
        simp [ones, ind]
      · change f.val (hi b) - (h.val lowZ * ((ones b).val (hi b) - (step b 0).val (hi b)) +
          h.val highZ * (step b 0).val (hi b)) = 0
        change h.val highZ - _ = _
        simp [ones, ind]
  · rintro ⟨E, hE, hD⟩ g f
    let h := pull (restrictedAction (invA b) g) (actCont b g) f
    refine ⟨h, fun _ => rfl, ?_⟩
    obtain ⟨u, hu, he⟩ := hD h
    obtain ⟨v, hv, he'⟩ := hD f
    rw [he, he']
    congr 1
    apply Subtype.ext
    funext z
    rw [hu, hv]
    change f.val (restrictedAction (invA b) g (inc b z)) = f.val (inc b z)
    exact congrArg f.val (congrArg (inc b) (fixZ g z))

def diff (f : TestFunctions X) (n : ℤ) : ℂ :=
  f.val (pt (2*n)) - f.val (pt (2*n+1))

lemma finiteDiff (f : TestFunctions X) : Function.HasFiniteSupport (diff f) := by
  obtain ⟨a, b, H⟩ := ends (fun x : X => x) (fun U hU => ⟨U, hU, rfl⟩) ⊥ ⊤ rfl rfl f
  apply (Set.finite_Icc (a / 2 - 1) (b / 2 + 1)).subset
  intro n hn
  by_contra ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  apply hn
  obtain ht | ht := ht
  · have h₁ := (H (pt (2*n)) (2*n) rfl).1 (by omega)
    have h₂ := (H (pt (2*n+1)) (2*n+1) rfl).1 (by omega)
    simp [diff, h₁, h₂]
  · have h₁ := (H (pt (2*n)) (2*n) rfl).2 (by omega)
    have h₂ := (H (pt (2*n+1)) (2*n+1) rfl).2 (by omega)
    simp [diff, h₁, h₂]

noncomputable def dist : Distribution X where
  toFun f := ∑ᶠ n : ℤ, diff f n
  map_add' f h := by
    change (∑ᶠ n : ℤ, diff (f + h) n) = _
    rw [← finsum_add_distrib (finiteDiff f) (finiteDiff h)]
    apply finsum_congr
    intro n
    change (f.val (pt (2*n)) + h.val (pt (2*n))) -
      (f.val (pt (2*n+1)) + h.val (pt (2*n+1))) = _
    unfold diff
    ring
  map_smul' c f := by
    change (∑ᶠ n : ℤ, diff (c • f) n) = c * (∑ᶠ n : ℤ, diff f n)
    rw [mul_finsum]
    apply finsum_congr
    intro n
    change c * f.val (pt (2*n)) - c * f.val (pt (2*n+1)) = _
    unfold diff
    ring

lemma dist_inv : dist ∈ InvariantDistributions (fun (g : G) (x : X) => g • x) := by
  intro g f
  let h := pull (fun x : X => g • x) (shift g).continuous f
  refine ⟨h, fun _ => rfl, ?_⟩
  change (∑ᶠ n : ℤ, diff h n) = ∑ᶠ n : ℤ, diff f n
  rw [← finsum_comp_equiv (Equiv.addRight g.toAdd) (f := diff f)]
  apply finsum_congr
  intro n
  change f.val (g • pt (2*n)) - f.val (g • pt (2*n+1)) = diff f (n + g.toAdd)
  have he : 2*n + 2*g.toAdd = 2*(n+g.toAdd) := by ring
  have he' : 2*n+1 + 2*g.toAdd = 2*(n+g.toAdd)+1 := by ring
  simp [diff, he, he']

lemma dist_delta : dist (delta (pt 0) (open_single_pt 0)) = 1 := by
  classical
  let f := delta (pt 0) (open_single_pt 0)
  have he (n : ℤ) : diff f n = if n = 0 then 1 else 0 := by
    have h₁ : 2 * n = 0 ↔ n = 0 := by omega
    have h₂ : 2 * n + 1 ≠ 0 := by omega
    by_cases hn : n = 0
    · subst n
      simp [diff, f, delta, ind]
    · have h₃ : 2 * n ≠ 0 := fun h => hn (h₁.mp h)
      simp [diff, f, delta, ind, h₂, h₃, hn]
  change (∑ᶠ n : ℤ, diff f n) = 1
  rw [finsum_eq_sum_of_support_subset (s := {0})]
  · simp [he]
  · intro n hn
    by_contra hn'
    apply hn
    simpa [he] using hn'

lemma dist_not_push : dist ∉ pushforwardDistributions (Subtype.val : Z → X)
    (InvariantDistributions (restrictedAction invZ)) := by
  rintro ⟨E, hE, h⟩
  obtain ⟨u, hu, he⟩ := h (delta (pt 0) (open_single_pt 0))
  have hz : u = 0 := by
    apply Subtype.ext
    funext z
    rw [hu]
    have hn : z.val ≠ pt 0 := fun hz => pt_not_Z 0 (hz ▸ z.property)
    simp [delta, ind, hn]
  rw [dist_delta, hz, map_zero] at he
  exact one_ne_zero he

end Counter247345


namespace Counter247345

universe u v w

noncomputable def move {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [T2Space T] [T2Space S] [CompactSpace T] [CompactSpace S]
    (e : T ≃ₜ S) (D : Distribution T) : Distribution S :=
  D.comp (pull e e.continuous)

lemma move_back {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [T2Space T] [T2Space S] [CompactSpace T] [CompactSpace S]
    (e : T ≃ₜ S) (D : Distribution T) : move e.symm (move e D) = D := by
  ext f
  change D (pull e e.continuous (pull e.symm e.symm.continuous f)) = D f
  congr 1
  apply Subtype.ext
  funext x
  change f.val (e.symm (e x)) = f.val x
  rw [e.symm_apply_apply]

lemma move_inv {T S B C : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [T2Space T] [T2Space S] [CompactSpace T] [CompactSpace S]
    (e : T ≃ₜ S) (gmap : C → B) (a : B → T → T) (a' : C → S → S)
    (comm : ∀ g x, e (a (gmap g) x) = a' g (e x))
    (D : Distribution T) (hD : D ∈ InvariantDistributions a) :
    move e D ∈ InvariantDistributions a' := by
  intro g f
  obtain ⟨h, hh, hv⟩ := hD (gmap g) (pull e e.continuous f)
  refine ⟨pull e.symm e.symm.continuous h, fun x => ?_, ?_⟩
  · change h.val (e.symm x) = f.val (a' g x)
    rw [hh]
    change f.val (e (a (gmap g) (e.symm x))) = _
    rw [comm, e.apply_symm_apply]
  · change D (pull e e.continuous (pull e.symm e.symm.continuous h)) =
      D (pull e e.continuous f)
    rw [← hv]
    congr 1
    apply Subtype.ext
    funext x
    change h.val (e.symm (e x)) = h.val x
    rw [e.symm_apply_apply]

lemma move_push {T S P Q : Type*}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace P] [TopologicalSpace Q]
    [T2Space T] [T2Space S] [T2Space P] [T2Space Q]
    [CompactSpace T] [CompactSpace S] [CompactSpace P] [CompactSpace Q]
    (e : T ≃ₜ S) (k : P ≃ₜ Q) (i : P → T) (j : Q → S)
    (comm : ∀ x, e (i x) = j (k x)) (U : Set (Distribution P))
    (V : Set (Distribution Q)) (hm : ∀ E ∈ U, move k E ∈ V)
    (D : Distribution T) (hD : D ∈ pushforwardDistributions i U) :
    move e D ∈ pushforwardDistributions j V := by
  obtain ⟨E, hE, h⟩ := hD
  refine ⟨move k E, hm E hE, fun f => ?_⟩
  obtain ⟨l, hl, hv⟩ := h (pull e e.continuous f)
  refine ⟨pull k.symm k.symm.continuous l, fun x => ?_, ?_⟩
  · change l.val (k.symm x) = f.val (j x)
    rw [hl]
    change f.val (e (i (k.symm x))) = _
    rw [comm, k.apply_symm_apply]
  · change D (pull e e.continuous f) =
      E (pull k k.continuous (pull k.symm k.symm.continuous l))
    rw [hv]
    congr 1
    apply Subtype.ext
    funext x
    change l.val x = l.val (k.symm (k x))
    rw [k.symm_apply_apply]

abbrev GX := ULift.{u} G
abbrev XX := ULift.{v} X
abbrev YY := ULift.{w} Bool

noncomputable instance : MulAction GX.{u} XX.{v} where
  smul g x := ULift.up (g.down • x.down)
  one_smul x := by cases x; exact congrArg ULift.up (one_smul G _)
  mul_smul g h x := congrArg ULift.up (mul_smul g.down h.down x.down)

instance : ContinuousSMul GX.{u} XX.{v} where
  continuous_smul := continuous_prod_of_discrete_left.mpr fun g =>
    Homeomorph.ulift.symm.continuous.comp ((shift g.down).continuous.comp Homeomorph.ulift.continuous)

def ZZ : Set XX.{v} := ULift.down ⁻¹' Z

lemma closedZZ : IsClosed ZZ.{v} := closedZ.preimage Homeomorph.ulift.continuous

lemma invZZ : InvariantSet GX.{u} ZZ.{v} :=
  fun g _ hx => invZ g.down hx

noncomputable def qq (x : (ZZ.{v}ᶜ : Set XX.{v})) : YY.{w} :=
  ULift.up (q ⟨x.val.down, x.property⟩)

lemma contQQ : Continuous qq.{v,w} :=
  Homeomorph.ulift.symm.continuous.comp
    ((continuous_of_discreteTopology : Continuous q).comp
      ((Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _))

abbrev AA (b : YY.{w}) : Set XX.{v} := fiberWithZ ZZ qq b

lemma memAA (b : YY.{w}) (x : XX.{v}) : x ∈ AA b ↔ x.down ∈ A b.down := by
  constructor
  · rintro (⟨y, hy, rfl⟩ | hz)
    · exact Or.inl ⟨⟨y.val.down, y.property⟩, congrArg ULift.down hy, rfl⟩
    · exact Or.inr hz
  · rintro (⟨y, hy, he⟩ | hz)
    · exact Or.inl ⟨⟨ULift.up y.val, y.property⟩, congrArg ULift.up hy, congrArg ULift.up he⟩
    · exact Or.inr hz

lemma invAA (b : YY.{w}) : InvariantSet GX.{u} (AA.{v,w} b) := by
  intro g x hx
  exact (memAA _ _).mpr (invA b.down g.down ((memAA _ _).mp hx))

noncomputable def zHome : ZZ.{v} ≃ₜ Z := Homeomorph.ulift.subtype fun _ => Iff.rfl

noncomputable def aHome (b : YY.{w}) : AA.{v,w} b ≃ₜ A b.down :=
  Homeomorph.ulift.subtype (memAA b)

instance : CompactSpace ZZ.{v} := zHome.symm.compactSpace

instance (b : YY.{w}) : CompactSpace (AA.{v,w} b) := (aHome b).symm.compactSpace

def iLift (b : YY.{w}) : ZZ.{v} → AA.{v,w} b := Set.inclusion Set.subset_union_right

lemma fiberEqLift (b : YY.{w}) :
    InvariantDistributions (restrictedAction (invAA b : InvariantSet GX.{u} (AA.{v,w} b))) =
      pushforwardDistributions (iLift b) (InvariantDistributions (restrictedAction (invZZ : InvariantSet GX.{u} ZZ.{v}))) := by
  ext D
  constructor
  · intro hD
    have h₁ := move_inv (aHome b) (ULift.up : G → GX.{u})
      (restrictedAction (invAA b : InvariantSet GX.{u} (AA.{v,w} b)))
      (restrictedAction (invA b.down)) (fun _ _ => rfl) D hD
    rw [fiberEq] at h₁
    have h₂ := move_push (aHome b).symm zHome.symm (inc b.down) (iLift b)
      (fun _ => rfl) _ _
      (fun E hE => move_inv zHome.symm (ULift.down : GX.{u} → G)
        (restrictedAction invZ) (restrictedAction (invZZ : InvariantSet GX.{u} ZZ.{v}))
        (fun _ _ => rfl) E hE) _ h₁
    simpa only [move_back] using h₂
  · intro hD
    have h₁ := move_push (aHome b) zHome (iLift b) (inc b.down)
      (fun _ => rfl) _ _
      (fun E hE => move_inv zHome (ULift.up : G → GX.{u})
        (restrictedAction (invZZ : InvariantSet GX.{u} ZZ.{v})) (restrictedAction invZ)
        (fun _ _ => rfl) E hE) _ hD
    rw [← fiberEq] at h₁
    have h₂ := move_inv (aHome b).symm (ULift.down : GX.{u} → G)
      (restrictedAction (invA b.down))
      (restrictedAction (invAA b : InvariantSet GX.{u} (AA.{v,w} b)))
      (fun _ _ => rfl) _ h₁
    simpa only [move_back] using h₂

lemma noLift
    (he : InvariantDistributions (fun (g : GX.{u}) (x : XX.{v}) => g • x) =
      pushforwardDistributions (Subtype.val : ZZ.{v} → XX.{v})
        (InvariantDistributions (restrictedAction (invZZ : InvariantSet GX.{u} ZZ.{v})))) : False := by
  have hD := move_inv (Homeomorph.ulift : XX.{v} ≃ₜ X).symm
    (ULift.down : GX.{u} → G) (fun (g : G) (x : X) => g • x)
    (fun (g : GX.{u}) (x : XX.{v}) => g • x) (fun _ _ => rfl) dist dist_inv
  rw [he] at hD
  have hn := move_push Homeomorph.ulift zHome (Subtype.val : ZZ.{v} → XX.{v}) (Subtype.val : Z → X)
    (fun _ => rfl) _ _
    (fun E hE => move_inv zHome (ULift.up : G → GX.{u})
      (restrictedAction (invZZ : InvariantSet GX.{u} ZZ.{v})) (restrictedAction invZ)
      (fun _ _ => rfl) E hE) _ hD
  have hb := move_back (Homeomorph.ulift : XX.{v} ≃ₜ X).symm dist
  change move (Homeomorph.ulift : XX.{v} ≃ₜ X) (move Homeomorph.ulift.symm dist) = dist at hb
  rw [hb] at hn
  exact dist_not_push hn

end Counter247345

open Counter247345

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247345.main) := by
  intro H
  exact noLift (H GX XX YY ZZ closedZZ invZZ qq contQQ invAA
    (fun b => closedZZ.preimage continuous_subtype_val) fiberEqLift)
