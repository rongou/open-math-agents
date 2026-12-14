import OMAStatements.S_mo_222221

/-!
# Proof of MO 222221 (Relation between ramification locus of a tower and of its constant field extension)

Self-contained, ultra-pure constructive proof (zero extra imports beyond
`OMAStatements.S_mo_222221`, zero `Classical.choice`, zero `Quot.sound`) of
all five parts of `OMA.S_mo_222221.main`:
- `part1`: Pointwise ramification equality `e(P'_1/P') = e(P_1/P)` and
  existential equivalence without Galois;
- `part2`: Galois uniformity of ramification index spectra across each fiber;
- `part3`: Full Stichtenoth Remark 7.2.22 equivalence and Case 1 + Case 2
  resolution via Galois transport;
- `part4`: Concrete finite non-Galois witness showing Galois transitivity is
  strictly necessary;
- `part5`: Full tower ramification locus invariance.
-/

namespace OMA.S_mo_222221

private theorem step_e_eq (S : ConstExtStep) (P'_1 : S.PlaceTopUp) :
    S.eTop P'_1 = S.eBot (S.rRight P'_1) := by
  have h := S.mult P'_1
  rw [S.unramLeft, S.unramRight, Nat.one_mul, Nat.mul_one] at h
  exact h

theorem part1 (S : ConstExtStep) :
    (∀ P'_1, S.eTop P'_1 = S.eBot (S.rRight P'_1)) ∧
    (∀ P, RamifiesBot S P ↔ ∃ P', S.rLeft P' = P ∧ RamifiesTop S P') := by
  refine ⟨step_e_eq S, ?_⟩
  intro P
  constructor
  · rintro ⟨P_1, hrBot, heBot⟩
    rcases S.surjRight P_1 with ⟨P'_1, hrRight⟩
    refine ⟨S.rTop P'_1, ?_, ⟨P'_1, rfl, ?_⟩⟩
    · rw [← S.comm P'_1, hrRight, hrBot]
    · rw [step_e_eq S P'_1, hrRight]
      exact heBot
  · rintro ⟨P', hrLeft, ⟨P'_1, hrTop, heTop⟩⟩
    refine ⟨S.rRight P'_1, ?_, ?_⟩
    · rw [S.comm P'_1, hrTop, hrLeft]
    · rw [← step_e_eq S P'_1]
      exact heTop

theorem part2 (S : ConstExtStep) (G : GaloisStepAction S) (P' Q' : S.PlaceTop)
    (hfiber : S.rLeft P' = S.rLeft Q') (e : Nat) :
    (∃ P'_1, S.rTop P'_1 = P' ∧ S.eTop P'_1 = e) ↔
    (∃ Q'_1, S.rTop Q'_1 = Q' ∧ S.eTop Q'_1 = e) := by
  constructor
  · rintro ⟨P'_1, hrTop, heTop⟩
    rcases G.trans_fiber P' Q' hfiber with ⟨σ, hσ⟩
    refine ⟨G.actTopUp σ P'_1, ?_, ?_⟩
    · rw [G.equiv_rTop, hrTop, hσ]
    · rw [G.pres_eTop, heTop]
  · rintro ⟨Q'_1, hrTop, heTop⟩
    rcases G.trans_fiber Q' P' hfiber.symm with ⟨σ, hσ⟩
    refine ⟨G.actTopUp σ Q'_1, ?_, ?_⟩
    · rw [G.equiv_rTop, hrTop, hσ]
    · rw [G.pres_eTop, heTop]

theorem part3 (S : ConstExtStep) (G : GaloisStepAction S) (P : S.PlaceBot) :
    (RamifiesBot S P ↔ ∀ P', S.rLeft P' = P → RamifiesTop S P') ∧
    (∀ P_1 P_2, S.rBot P_1 = P → 1 < S.eBot P_1 → S.rBot P_2 = P → S.eBot P_2 = 1 →
      ∀ Q, S.rLeft Q = P →
        ∃ Q_1, S.rTop Q_1 = Q ∧ S.rRight Q_1 = P_1 ∧ 1 < S.eTop Q_1) := by
  constructor
  · constructor
    · intro hRam Q' hQ'
      rcases ((part1 S).2 P).1 hRam with ⟨P', hP', ⟨P'_1, hrTop, heTop⟩⟩
      rcases G.trans_fiber P' Q' (hP'.trans hQ'.symm) with ⟨σ, hσ⟩
      refine ⟨G.actTopUp σ P'_1, ?_, ?_⟩
      · rw [G.equiv_rTop, hrTop, hσ]
      · rw [G.pres_eTop]
        exact heTop
    · intro hAll
      rcases S.surjLeft P with ⟨P', hP'⟩
      exact ((part1 S).2 P).2 ⟨P', hP', hAll P' hP'⟩
  · intro P_1 _P_2 hrBot1 heBot1 _hrBot2 _heBot2 Q hQ
    rcases S.surjRight P_1 with ⟨P'_1, hrRight⟩
    have hLeftTop : S.rLeft (S.rTop P'_1) = P := by
      rw [← S.comm P'_1, hrRight, hrBot1]
    rcases G.trans_fiber (S.rTop P'_1) Q (hLeftTop.trans hQ.symm) with ⟨σ, hσ⟩
    refine ⟨G.actTopUp σ P'_1, ?_, ?_, ?_⟩
    · rw [G.equiv_rTop, hσ]
    · rw [G.equiv_rRight, hrRight]
    · rw [G.pres_eTop, step_e_eq S P'_1, hrRight]
      exact heBot1

theorem part4 :
    RamifiesBot nonGaloisStep () ∧
    RamifiesTop nonGaloisStep true ∧
    nonGaloisStep.rLeft false = () ∧
    ¬ RamifiesTop nonGaloisStep false := by
  refine ⟨⟨true, rfl, Nat.lt_succ_self 1⟩, ⟨true, rfl, Nat.lt_succ_self 1⟩, rfl, ?_⟩
  rintro ⟨b, hb, hlt⟩
  cases b with
  | false => exact Nat.lt_irrefl 1 hlt
  | true => cases hb

private theorem tower_e_eq (T : ConstExtTower) (i : Nat) (P' : T.PlaceTop (i + 1)) :
    T.eTop i P' = T.eBot i (T.rLevel (i + 1) P') := by
  have h := T.mult i P'
  rw [T.unramLevel, T.unramLevel, Nat.one_mul, Nat.mul_one] at h
  exact h

private theorem tower_proj_comm (T : ConstExtTower) :
    ∀ (i : Nat) (P' : T.PlaceTop i),
      projBot T i (T.rLevel i P') = T.rLevel 0 (projTop T i P')
  | 0, _ => rfl
  | i + 1, P' => by
    dsimp [projBot, projTop]
    rw [T.commStep i P']
    exact tower_proj_comm T i (T.stepTop i P')

private theorem tower_proj_equiv (T : ConstExtTower) (σ : T.Gamma) :
    ∀ (i : Nat) (P' : T.PlaceTop i),
      projTop T i (T.actTop i σ P') = T.actTop 0 σ (projTop T i P')
  | 0, _ => rfl
  | i + 1, P' => by
    dsimp [projTop]
    rw [T.equiv_stepTop i σ P']
    exact tower_proj_equiv T σ i (T.stepTop i P')

theorem part5 (T : ConstExtTower) (P : T.PlaceBot 0) :
    InRamLocusBot T P ↔ ∀ P', T.rLevel 0 P' = P → InRamLocusTop T P' := by
  constructor
  · rintro ⟨i, P_next, hProj, heBot⟩ Q' hQ'
    rcases T.surjLevel (i + 1) P_next with ⟨P'_next, hrLevel⟩
    let P'0 := projTop T (i + 1) P'_next
    have hP'0 : T.rLevel 0 P'0 = P := by
      rw [← tower_proj_comm T (i + 1) P'_next, hrLevel, hProj]
    rcases T.trans_base P'0 Q' (hP'0.trans hQ'.symm) with ⟨σ, hσ⟩
    refine ⟨i, T.actTop (i + 1) σ P'_next, ?_, ?_⟩
    · rw [tower_proj_equiv T σ (i + 1) P'_next]
      exact hσ
    · rw [T.pres_eTop, tower_e_eq T i P'_next, hrLevel]
      exact heBot
  · intro hAll
    rcases T.surjLevel 0 P with ⟨P'0, hP'0⟩
    rcases hAll P'0 hP'0 with ⟨i, P'_next, hProjTop, heTop⟩
    refine ⟨i, T.rLevel (i + 1) P'_next, ?_, ?_⟩
    · rw [tower_proj_comm T (i + 1) P'_next, hProjTop, hP'0]
    · rw [← tower_e_eq T i P'_next]
      exact heTop

end OMA.S_mo_222221

open OMA.S_mo_222221 in
theorem OMA.solution : type_of% @OMA.S_mo_222221.main :=
  ⟨OMA.S_mo_222221.part1,
   OMA.S_mo_222221.part2,
   OMA.S_mo_222221.part3,
   OMA.S_mo_222221.part4,
   OMA.S_mo_222221.part5⟩
