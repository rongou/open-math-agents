import OMAStatements.S_mo_475255
import Mathlib

open OMA.S_mo_475255

private lemma mk_div_four_inj {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : (QuotientAddGroup.mk (a / 4) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (b / 4)) :
    a = b := by
  rw [QuotientAddGroup.eq] at h
  rw [AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  have h1 : -1 ≤ a ∧ a ≤ 1 := abs_le.mp ha
  have h2 : -1 ≤ b ∧ b ≤ 1 := abs_le.mp hb
  have hk0 : k = 0 := by
    have hlt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hgt : (k : ℝ) < (1 : ℝ) := by linarith
    have hlt' : (-1 : ℤ) < k := by exact_mod_cast hlt
    have hgt' : k < (1 : ℤ) := by exact_mod_cast hgt
    omega
  subst hk0
  simp only [Int.cast_zero] at hk
  linarith

private lemma sq_le_one_of_sum_sq_le_one {u v : ℝ} (h : u ^ 2 + v ^ 2 ≤ 1) :
    |u| ≤ 1 ∧ |v| ≤ 1 := by
  constructor
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

private noncomputable def toFunRaw : (southHemi × T2) ⊕ T4MinusTube → T4
  | Sum.inl (x, t) => (embedDisk (x.1.1 0) (x.1.1 1), t)
  | Sum.inr y => y.1

private noncomputable def toFun : FiberSum → T4 :=
  Quot.lift toFunRaw (by
    rintro _ _ ⟨x, t, hx, hy⟩
    rfl)

private lemma continuous_toFun : Continuous toFun := by
  apply continuous_quot_lift
  rw [continuous_sum_dom]
  constructor
  · refine Continuous.prodMk ?_ continuous_snd
    unfold embedDisk
    refine Continuous.prodMk ?_ ?_
    · exact continuous_quotient_mk'.comp (((continuous_apply 0).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).div_const 4)
    · exact continuous_quotient_mk'.comp (((continuous_apply 1).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).div_const 4)
  · exact continuous_subtype_val

private lemma toFun_surjective : Function.Surjective toFun := by
  intro p
  by_cases hp : p ∈ openTube
  · obtain ⟨u, v, huv, hp1⟩ := hp
    let w : ℝ := -Real.sqrt (1 - u ^ 2 - v ^ 2)
    have hw2 : w ^ 2 = 1 - u ^ 2 - v ^ 2 := by
      dsimp [w]
      rw [neg_sq, Real.sq_sqrt (by linarith)]
    let x : S2 := ⟨![u, v, w], by simp [hw2]⟩
    have hx : x ∈ southHemi := by
      show x.1 2 ≤ 0
      simp [x, w]
    refine ⟨Quot.mk _ (Sum.inl (⟨x, hx⟩, p.2)), ?_⟩
    change (embedDisk (x.1 0) (x.1 1), p.2) = p
    exact Prod.ext (by simp [x, hp1]) rfl
  · refine ⟨Quot.mk _ (Sum.inr ⟨p, hp⟩), rfl⟩

private lemma toFun_injective : Function.Injective toFun := by
  intro a b hab
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          rcases a with ⟨⟨⟨x₁, hx₁⟩, hs₁⟩, t₁⟩
          rcases b with ⟨⟨⟨x₂, hx₂⟩, hs₂⟩, t₂⟩
          change (embedDisk (x₁ 0) (x₁ 1), t₁) = (embedDisk (x₂ 0) (x₂ 1), t₂) at hab
          have ht : t₁ = t₂ := congrArg Prod.snd hab
          have he : embedDisk (x₁ 0) (x₁ 1) = embedDisk (x₂ 0) (x₂ 1) := congrArg Prod.fst hab
          have h1 : x₁ 0 ^ 2 + x₁ 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x₁ 2)]
          have h2 : x₂ 0 ^ 2 + x₂ 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x₂ 2)]
          have hb1 := sq_le_one_of_sum_sq_le_one h1
          have hb2 := sq_le_one_of_sum_sq_le_one h2
          have h0 : x₁ 0 = x₂ 0 := mk_div_four_inj hb1.1 hb2.1 (congrArg Prod.fst he)
          have h1' : x₁ 1 = x₂ 1 := mk_div_four_inj hb1.2 hb2.2 (congrArg Prod.snd he)
          have h2sq : x₁ 2 ^ 2 = x₂ 2 ^ 2 := by rw [← h0, ← h1'] at hx₂; linarith
          have hs1' : x₁ 2 ≤ 0 := hs₁
          have hs2' : x₂ 2 ≤ 0 := hs₂
          have h2' : x₁ 2 = x₂ 2 := by nlinarith
          have hx : x₁ = x₂ := by
            ext i
            fin_cases i
            · exact h0
            · exact h1'
            · exact h2'
          subst hx ht
          rfl
        | inr y =>
          rcases a with ⟨x, t⟩
          change (embedDisk (x.1.1 0) (x.1.1 1), t) = y.1 at hab
          have hx2 : x.1.1 2 = 0 := by
            by_contra hne
            have hlt : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 < 1 := by
              have hsq : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + x.1.1 2 ^ 2 = 1 := x.1.2
              nlinarith [sq_pos_of_ne_zero hne]
            have hmem : y.1 ∈ openTube := ⟨x.1.1 0, x.1.1 1, hlt, by rw [← hab]⟩
            exact y.2 hmem
          have hy : (embedDisk (x.1.1 0) (x.1.1 1), t) ∈ T4MinusTube := by
            rw [hab]; exact y.2
          have hyeq : (⟨(embedDisk (x.1.1 0) (x.1.1 1), t), hy⟩ : T4MinusTube) = y := by
            ext1; exact hab
          rw [← hyeq]
          exact Quot.sound (FiberSumRel.glue x t hx2 hy)
      | inr y =>
        cases b with
        | inl b =>
          rcases b with ⟨x, t⟩
          change y.1 = (embedDisk (x.1.1 0) (x.1.1 1), t) at hab
          have hx2 : x.1.1 2 = 0 := by
            by_contra hne
            have hlt : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 < 1 := by
              have hsq : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + x.1.1 2 ^ 2 = 1 := x.1.2
              nlinarith [sq_pos_of_ne_zero hne]
            have hmem : y.1 ∈ openTube := ⟨x.1.1 0, x.1.1 1, hlt, by rw [hab]⟩
            exact y.2 hmem
          have hy : (embedDisk (x.1.1 0) (x.1.1 1), t) ∈ T4MinusTube := by
            rw [← hab]; exact y.2
          have hyeq : (⟨(embedDisk (x.1.1 0) (x.1.1 1), t), hy⟩ : T4MinusTube) = y := by
            ext1; exact hab.symm
          rw [← hyeq]
          exact (Quot.sound (FiberSumRel.glue x t hx2 hy)).symm
        | inr y₂ =>
          change y.1 = y₂.1 at hab
          have : y = y₂ := Subtype.ext hab
          rw [this]

private lemma isCompact_S2 : IsCompact {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1} := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · exact isClosed_eq
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2) |>.add ((continuous_apply 2).pow 2))
      continuous_const
  · intro x hx i _
    have h0 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hx
    fin_cases i <;> dsimp <;> constructor <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma isOpen_openTube : IsOpen openTube := by
  have hopen_disk : IsOpen {p : ℝ × ℝ | (4 * p.1) ^ 2 + (4 * p.2) ^ 2 < 1} :=
    isOpen_lt
      ((((continuous_const.mul continuous_fst).pow 2).add
        ((continuous_const.mul continuous_snd).pow 2)))
      continuous_const
  have hmap : IsOpenMap (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
      (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))) :=
    IsOpenMap.prodMap QuotientAddGroup.isOpenMap_coe QuotientAddGroup.isOpenMap_coe
  have himg : IsOpen (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
      (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ''
      {p : ℝ × ℝ | (4 * p.1) ^ 2 + (4 * p.2) ^ 2 < 1}) :=
    hmap _ hopen_disk
  have heq : openTube = Prod.fst ⁻¹' (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
      (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ''
      {p : ℝ × ℝ | (4 * p.1) ^ 2 + (4 * p.2) ^ 2 < 1}) := by
    ext p
    constructor
    · rintro ⟨u, v, huv, hp1⟩
      refine ⟨(u / 4, v / 4), ?_, ?_⟩
      · change (4 * (u / 4)) ^ 2 + (4 * (v / 4)) ^ 2 < 1
        have : 4 * (u / 4) = u := by ring
        have : 4 * (v / 4) = v := by ring
        linarith
      · exact hp1.symm
    · rintro ⟨⟨a, b⟩, hab, hp1⟩
      refine ⟨4 * a, 4 * b, hab, ?_⟩
      rw [← hp1]
      simp [embedDisk]
  rw [heq]
  exact himg.preimage continuous_fst

private lemma compactSpace_fiberSum : CompactSpace FiberSum := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp isCompact_S2
  have hclosed_south : IsClosed southHemi :=
    isClosed_le ((continuous_apply 2).comp continuous_subtype_val) continuous_const
  have : CompactSpace southHemi := isCompact_iff_compactSpace.mp hclosed_south.isCompact
  have hclosed_minus : IsClosed T4MinusTube := isOpen_openTube.isClosed_compl
  have : CompactSpace T4MinusTube := isCompact_iff_compactSpace.mp hclosed_minus.isCompact
  exact isCompact_univ_iff.mp (by
    rw [← Set.range_eq_univ.mpr (Quot.exists_rep (r := FiberSumRel))]
    exact isCompact_range continuous_quot_mk)

theorem OMA.solution : type_of% @OMA.S_mo_475255.main := by
  have : CompactSpace FiberSum := compactSpace_fiberSum
  exact ⟨continuous_toFun.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨toFun_injective, toFun_surjective⟩)⟩
