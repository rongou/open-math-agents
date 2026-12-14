import OMAStatements.S_mo_386478
import Mathlib.Tactic

open OMA.S_mo_386478

namespace OMA.P_mo_386478

theorem elem_tv (S : LogicSys) (L : Fragment S) (p : S.SubPair)
    (hc : ClosedUnderEx S L) (hn : Nonempty (S.Elem (S.subA p)))
    (he : ElemSub S L p) : TVSub S L p := by
  intro φ hφ hb
  obtain ⟨a⟩ := hn
  obtain ⟨ψ, hψ, hspec⟩ := hc φ hφ
  obtain ⟨a', ha'⟩ := (hspec (S.subA p) a).mp
    ((he ψ hψ a).mpr ((hspec (S.subB p) (S.incl p a)).mpr hb))
  exact ⟨a', (he φ hφ a').mp ha'⟩

theorem stabilize (S : LogicSys) (L : Fragment S) (n : Nat)
    (h : ∀ φ, tvIter S L n φ → tvIter S L (n+1) φ) :
    ∀ k φ, tvIter S L (n+k) φ ↔ tvIter S L n φ := by
  have he : tvStep S (tvIter S L n) = tvIter S L n := by
    funext φ
    exact propext ⟨fun t => t.1, h φ⟩
  intro k
  have hk : tvIter S L (n+k) = tvIter S L n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change tvStep S (tvIter S L (n+k)) = tvIter S L n
      rw [ih, he]
  rw [hk]
  exact fun _ => Iff.rfl

theorem ext_map {A B : UnaryStruct} (h : UnarySub A B) {k : Nat}
    (a : A.U) (env : Fin k → A.U) :
    (fun i => h.incl (extEnv a env i)) =
      extEnv (h.incl a) (fun i => h.incl (env i)) := by
  funext i
  rcases i with ⟨i, hi⟩
  cases i <;> rfl

theorem fol_tv {A B : UnaryStruct} (h : UnarySub A B) :
    TVSubFOL h ↔ ElemSubFOL h := by
  constructor
  · intro ht k φ
    induction φ with
    | eq i j =>
      intro env
      exact ⟨congrArg h.incl, fun heq => h.inj heq⟩
    | relP i => intro env; exact h.presP (env i)
    | neg φ ih =>
      intro env
      exact not_congr (ih env)
    | and φ ψ ihφ ihψ =>
      intro env
      exact and_congr (ihφ env) (ihψ env)
    | ex φ ih =>
      intro env
      change (∃ a, evalFOL A (extEnv a env) φ) ↔
        (∃ b, evalFOL B (extEnv b (fun i => h.incl (env i))) φ)
      constructor
      · rintro ⟨a, ha⟩
        have hb := (ih (extEnv a env)).mp ha
        rw [ext_map h a env] at hb
        exact ⟨h.incl a, hb⟩
      · intro hb
        obtain ⟨a, ha⟩ := ht _ φ env hb
        rw [← ext_map h a env] at ha
        exact ⟨a, (ih (extEnv a env)).mpr ha⟩
  · intro he k φ env hb
    obtain ⟨a, ha⟩ := (he k (.ex φ) env).mpr hb
    have ha' := (he (k+1) φ (extEnv a env)).mp ha
    rw [ext_map h a env] at ha'
    exact ⟨a, ha'⟩

abbrev f0 : twoStepLogic.Form := ⟨0, by decide⟩
abbrev f1 : twoStepLogic.Form := ⟨1, by decide⟩
abbrev f2 : twoStepLogic.Form := ⟨2, by decide⟩
abbrev p0 : twoStepLogic.SubPair := ⟨0, by decide⟩
abbrev p1 : twoStepLogic.SubPair := ⟨1, by decide⟩

theorem tv0 : TVSub twoStepLogic fullFrag p0 := by
  intro φ _ hb
  change Fin 3 at φ
  fin_cases φ
  · exact ⟨⟨0, by decide⟩, trivial⟩
  · obtain ⟨b,hb⟩ := hb
    change Fin 2 at b
    fin_cases b <;> exact False.elim hb
  · obtain ⟨b,hb⟩ := hb
    change Fin 2 at b
    fin_cases b <;> exact False.elim hb

theorem not_tv1 : ¬ TVSub twoStepLogic fullFrag p1 := by
  intro ht
  obtain ⟨a,ha⟩ := ht f2 trivial ⟨⟨1, by decide⟩, trivial⟩
  exact ha

theorem f2gone : ¬ tvIter twoStepLogic fullFrag 1 f2 := by
  intro h
  exact (h.2 p0 tv0 ⟨0, by decide⟩).mp trivial

theorem f1remain : tvIter twoStepLogic fullFrag 1 f1 := by
  refine ⟨trivial, ?_⟩
  intro p hp a
  change Fin 2 at p
  fin_cases p
  · change False ↔ False
    rfl
  · exact False.elim (not_tv1 hp)

theorem tv1_next : TVSub twoStepLogic (tvIter twoStepLogic fullFrag 1) p1 := by
  intro φ hφ hb
  change Fin 3 at φ
  fin_cases φ
  · exact ⟨⟨0, by decide⟩, trivial⟩
  · obtain ⟨b,hb⟩ := hb
    change Fin 2 at b
    fin_cases b <;> exact False.elim hb
  · exact False.elim (f2gone hφ)

theorem f1gone : ¬ tvIter twoStepLogic fullFrag 2 f1 := by
  intro h
  exact (h.2 p1 tv1_next ⟨0, by decide⟩).mp trivial

theorem f0always (n : Nat) : tvIter twoStepLogic fullFrag n f0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih, ?_⟩
    intro p _ a
    change Fin 2 at p
    fin_cases p <;> change True ↔ True <;> rfl

theorem concrete_stable :
    ∀ k φ, tvIter twoStepLogic fullFrag (2+k) φ ↔ tvIter twoStepLogic fullFrag 2 φ := by
  apply stabilize
  intro φ hφ
  change Fin 3 at φ
  fin_cases φ
  · exact f0always 3
  · exact False.elim (f1gone hφ)
  · exact False.elim (f2gone hφ.1)

end OMA.P_mo_386478

open OMA.P_mo_386478

theorem OMA.solution : type_of% @OMA.S_mo_386478.main := by
  refine ⟨⟨elem_tv, ?_, ?_, stabilize, ?_⟩, (fun _ _ h => fol_tv h),
    trivial, f2gone, f1remain, f1gone, f0always 2, concrete_stable⟩
  · intro S L n φ h
    exact h.1
  · intro S L n p h φ hφ
    exact h φ hφ.1
  · intro S L h p ht φ hφ
    exact (h φ hφ).2 p ht
