import OMAStatements.S_arxiv_2404_05899

open OMA.S_arxiv_2404_05899

private def absTerm {C : Type} : Term C Unit → Term C Empty
  | .const a => .app .k (.const a)
  | .var _ => .app (.app .s .k) .k
  | .k => .app .k .k
  | .s => .app .k .s
  | .app t u => .app (.app .s (absTerm t)) (absTerm u)

private lemma absTerm_eval {C A : Type} (M : Applicative A) (c : C → A) (x : A) :
    ∀ t : Term C Unit,
      M.app ((absTerm t).eval M.app M.k M.s c Empty.elim) x =
        t.eval M.app M.k M.s c (fun _ => x)
  | .const a => M.k_rule (c a) x
  | .var _ => by
      simp [absTerm, Term.eval, M.s_rule, M.k_rule]
  | .k => M.k_rule M.k x
  | .s => M.k_rule M.s x
  | .app t u => by
      simp only [absTerm, Term.eval, M.s_rule]
      rw [absTerm_eval M c x t, absTerm_eval M c x u]

private def unitConstToVar : Term Unit Empty → Term Empty Unit
  | .const _ => .var ()
  | .var e => e.elim
  | .k => .k
  | .s => .s
  | .app t u => .app (unitConstToVar t) (unitConstToVar u)

private lemma unitConstToVar_eval {A : Type} (M : Applicative A) (f : A) :
    ∀ t : Term Unit Empty,
      (unitConstToVar t).eval M.app M.k M.s Empty.elim (fun _ => f) =
        t.eval M.app M.k M.s (fun _ => f) Empty.elim
  | .const _ => rfl
  | .var e => e.elim
  | .k => rfl
  | .s => rfl
  | .app t u => by
      simp only [unitConstToVar, Term.eval]
      rw [unitConstToVar_eval M f t, unitConstToVar_eval M f u]

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  constructor
  · intro C t
    exact ⟨absTerm t, fun A M c x => absTerm_eval M c x t⟩
  · let inner : Term Unit Unit := .app (.const ()) (.app (.var ()) (.var ()))
    let half : Term Unit Empty := absTerm inner
    let halfV : Term Empty Unit := unitConstToVar half
    let body : Term Empty Unit := .app halfV halfV
    refine ⟨absTerm body, ?_⟩
    intro A M f
    dsimp only
    rw [absTerm_eval M Empty.elim f body]
    simp only [body, halfV, Term.eval, unitConstToVar_eval]
    have h := absTerm_eval M (fun _ => f) (half.eval M.app M.k M.s (fun _ => f) Empty.elim) inner
    exact h
