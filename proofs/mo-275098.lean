import OMAStatements.S_mo_275098
open FirstOrder FirstOrder.Language Filter OMA.S_mo_275098
open scoped Topology
abbrev T (n : ℕ) := L.Term (Fin 2 ⊕ Fin n)
def z {n} : T n := .func Fn.zero ![]
def app {n} (t : T n) : T n := .func Fn.app ![t]
def gap {n} (t u : T n) : T n := .func Fn.abs ![.func Fn.sub ![t,u]
]
def ltF {n} (t u : T n) : L.BoundedFormula (Fin 2) n := .rel Rel.lt ![t,u]
def limF : L.Formula (Fin 2) :=
  let a : T 3 := .var (.inl 0)
  let b : T 3 := .var (.inl 1)
  let x : T 3 := .var (.inr 2)
  let d : T 3 := .var (.inr 1)
  let e : T 3 := .var (.inr 0)
  .all ((ltF z (.var (.inr 0))).imp
    ((ltF z (.var (.inr 1))) ⊓
      (BoundedFormula.all (((ltF z (gap x a)) ⊓ (ltF (gap x a) d)).imp (ltF (gap (app x) b) e)))).ex)
theorem OMA.solution : type_of% @OMA.S_mo_275098.main := by
  refine ⟨inferInstance, limF, ?_⟩
  intro f a b
  letI := realStructure f
  change limF.Realize (![a,b]) ↔ _
  have h : limF.Realize (![a,b]) ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < |x-a| ∧ |x-a| < d → |f x-b| < e := by
    simp only [limF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_ex]
    rfl
  rw [h, Metric.tendsto_nhdsWithin_nhds]
  simp [Real.dist_eq, abs_pos, sub_ne_zero, and_imp]
