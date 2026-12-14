import OMAStatements.S_mo_119973
import Mathlib

open OMA.S_mo_119973

namespace OMA.P_mo_119973

lemma ec_pc {V : VocSystem} {L : AbstractLogic V} {τ : V.Voc}
    {K : V.Str τ → Prop} (h : IsEC L K) : IsPC L K := by
  obtain ⟨φ, hp⟩ := h
  refine ⟨τ, V.subId τ, φ, fun M => ?_⟩
  rw [hp]
  constructor
  · intro hm
    exact ⟨M, V.reduct_id M, hm⟩
  · rintro ⟨M', he, hs⟩
    rw [V.reduct_id] at he
    simpa [he] using hs

lemma ec_delta {V : VocSystem} {L : AbstractLogic V} {τ : V.Voc}
    {K : V.Str τ → Bool} (h : IsEC L (fun M => K M = true)) : IsDelta L K := by
  refine ⟨ec_pc h, ec_pc ?_⟩
  obtain ⟨φ, hp⟩ := h
  refine ⟨L.neg φ, fun M => ?_⟩
  rw [L.sat_neg, ← hp]
  cases K M <;> simp

lemma closure_ec {V : VocSystem} {L : AbstractLogic V} (r : DeltaRegular L)
    {τ : V.Voc} {K : V.Str τ → Bool} (h : IsDelta L K) :
    IsEC (deltaClosure L r) (fun M => K M = true) :=
  ⟨⟨K, h⟩, fun _ => Iff.rfl⟩

lemma craig_delta {V : VocSystem} {L : AbstractLogic V} (h : HasCraigInterp L) :
    HasDeltaInterp L := by
  intro τ K hk
  obtain ⟨φ, h1, h2⟩ := h τ (fun M => K M = true) (fun M => K M = false)
    hk.1 hk.2 (by intro M; cases K M <;> simp)
  refine ⟨φ, fun M => ⟨h1 M, ?_⟩⟩
  intro hs
  cases he : K M with
  | true => exact he
  | false => exact False.elim (h2 M he hs)

lemma gap_base_pc {K : Fin3Voc.Str false → Prop} (h : IsPC GapLogic K) :
    K Fin3.c → ∀ M, K M := by
  obtain ⟨σ, hsub, φ, hp⟩ := h
  intro hc M
  obtain ⟨N, hn, hs⟩ := (hp Fin3.c).mp hc
  apply (hp M).mpr
  cases σ
  · exact ⟨M, rfl, hs⟩
  · change N.1 = Fin3.c at hn
    rcases N with ⟨x, y⟩
    change x = Fin3.c at hn
    subst x
    change gapSatTrue (Fin3.c, y) φ at hs
    have hrest : φ.2.2 = true := by cases y <;> exact hs
    refine ⟨(M, false), rfl, ?_⟩
    change gapSatTrue (M, false) φ
    cases M <;> exact hrest

lemma gap_delta : HasDeltaInterp GapLogic := by
  intro τ K hk
  cases τ
  · cases he : K Fin3.c
    · refine ⟨false, fun M => ?_⟩
      have hm := gap_base_pc hk.2 he M
      change K M = true ↔ false = true
      rw [hm]
    · refine ⟨true, fun M => ?_⟩
      have hm := gap_base_pc hk.1 he M
      change K M = true ↔ true = true
      rw [hm]
  · obtain ⟨σ, hsub, φ, hp⟩ := hk.1
    cases σ
    · rcases hsub.down with hh | hh <;> cases hh
    · refine ⟨φ, fun M => ?_⟩
      constructor
      · intro hm
        obtain ⟨N, hn, hs⟩ := (hp M).mp hm
        change N = M at hn
        subst N
        exact hs
      · intro hs
        exact (hp M).mpr ⟨M, rfl, hs⟩

lemma gap_not_craig : ¬ HasCraigInterp GapLogic := by
  intro h
  let A : Fin3Voc.Str false → Prop := fun M => M = Fin3.a
  let B : Fin3Voc.Str false → Prop := fun M => M = Fin3.b
  let e : Fin3Voc.SubVoc false true := ⟨Or.inl rfl⟩
  have hA : IsPC GapLogic A := by
    refine ⟨true, e, (true, false, false), fun M => ?_⟩
    change M = Fin3.a ↔ ∃ N : Fin3 × Bool, N.1 = M ∧ gapSatTrue N (true, false, false)
    constructor
    · intro hm
      subst M
      exact ⟨(Fin3.a, true), rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, hn, hs⟩
      change x = M at hn
      subst M
      cases x <;> cases y <;> simp [gapSatTrue] at hs ⊢ <;> rfl
  have hB : IsPC GapLogic B := by
    refine ⟨true, e, (false, true, false), fun M => ?_⟩
    change M = Fin3.b ↔ ∃ N : Fin3 × Bool, N.1 = M ∧ gapSatTrue N (false, true, false)
    constructor
    · intro hm
      subst M
      exact ⟨(Fin3.b, true), rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, hn, hs⟩
      change x = M at hn
      subst M
      cases x <;> cases y <;> simp [gapSatTrue] at hs ⊢ <;> rfl
  obtain ⟨φ, ha, hb⟩ := h false A B hA hB (by
    rintro M ⟨h1, h2⟩
    change M = Fin3.a at h1
    change M = Fin3.b at h2
    rw [h1] at h2
    cases h2)
  exact hb Fin3.b rfl (ha Fin3.a rfl)

end OMA.P_mo_119973

open OMA.P_mo_119973

theorem OMA.solution : type_of% @OMA.S_mo_119973.main := by
  refine ⟨fun V L τ K => ec_delta, ?_, fun V L => craig_delta, ?_, ?_, gap_delta, gap_not_craig⟩
  · intro V L r
    exact ⟨fun τ K h => closure_ec r (ec_delta h), fun τ K => closure_ec r⟩
  · intro V P L r hm hp τ K hk
    exact hm.2 (deltaClosure L r) (fun τ K h => closure_ec r (ec_delta h))
      (hp hm.1) τ K (closure_ec r hk)
  · have hc : HasCraigInterp CompleteFin3Logic := by
      classical
      intro τ K₁ K₂ h₁ h₂ hd
      refine ⟨fun M => decide (K₁ M), ?_, ?_⟩
      · intro M hm
        change decide (K₁ M) = true
        simp [hm]
      · intro M hm hs
        change decide (K₁ M) = true at hs
        exact hd M ⟨of_decide_eq_true hs, hm⟩
    exact ⟨hc, craig_delta hc⟩
