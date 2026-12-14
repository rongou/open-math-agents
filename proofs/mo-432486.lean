import OMAStatements.S_mo_432486
/- References:
Noah Schweber, Can the equational theory of commutative rings be unpacked from the equational theory of exponentiation?, 2022, https://mathoverflow.net/questions/432486
-/
open OMA.S_mo_432486

namespace OMA.MO432486

def expanded (α : Type) [CommRing α] : Operations α :=
  { ringOperations α with pow := fun _ _ => 0 }

theorem large {s : Term} (hs : ExpOnly s) (v : ℕ → ℕ) (hv : ∀ i, 2 ≤ v i) :
    2 ≤ evaluate naturalOperations v s := by
  induction hs with
  | var i => exact hv i
  | pow ha hb iha ihb =>
    change 2 ≤ _ ^ _
    exact iha.trans (Nat.le_self_pow (by omega) _)

theorem compound {a b : Term} (ha : ExpOnly a) (hb : ExpOnly b) :
    4 ≤ evaluate naturalOperations (fun _ => 2) (.pow a b) := by
  have h₁ := large ha (fun _ => 2) (fun _ => le_rfl)
  have h₂ := large hb (fun _ => 2) (fun _ => le_rfl)
  change 2 ^ 2 ≤ _ ^ _
  exact (Nat.pow_le_pow_left h₁ 2).trans (Nat.pow_le_pow_right (by omega) h₂)

theorem expModel (α : Type) [CommRing α] : ExpModel (expanded α) := by
  intro s t hs ht h v
  cases hs with
  | var i =>
    cases ht with
    | var j =>
      have hij : i = j := by
        by_contra hn
        simpa [evaluate, hn, Ne.symm hn] using h (fun k => if k = i then 0 else 1)
      cases hij
      rfl
    | pow ha hb =>
      have H := h (fun _ => 2)
      have L := compound ha hb
      change 2 = _ at H
      omega
  | pow ha hb =>
    cases ht with
    | var j =>
      have H := h (fun _ => 2)
      have L := compound ha hb
      change _ = 2 at H
      omega
    | pow => rfl

theorem evalRing {s : Term} (hs : RingOnly s) (α : Type) [CommRing α] (v : ℕ → α) :
    evaluate (expanded α) v s = evaluate (ringOperations α) v s := by
  induction hs <;> simp_all [evaluate, expanded, ringOperations]

def equations : Set (Term × Term) :=
  {e | ExpOnly e.1 ∧ ∀ (α : Type) [CommRing α], Satisfies (expanded α) e.1 e.2}

end OMA.MO432486

open OMA.MO432486

theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨equations, fun e he => he.1, ?_⟩
  intro s t hs ht
  constructor
  · intro law α op _ model v
    let z := Term.pow (.var 0) (.var 0)
    have hz : (z, Term.zero) ∈ equations :=
      ⟨.pow (.var 0) (.var 0), fun _ _ _ => rfl⟩
    have hd : (z, Term.add s (.neg t)) ∈ equations := by
      refine ⟨.pow (.var 0) (.var 0), ?_⟩
      intro R inst w
      change 0 = evaluate (expanded R) w s + -evaluate (expanded R) w t
      rw [evalRing hs, evalRing ht, law R w, add_neg_cancel]
    have hdiff := (model _ hd v).symm.trans (model _ hz v)
    change op.add (evaluate op v s) (op.neg (evaluate op v t)) = op.zero at hdiff
    have cancel : (Term.var 0, Term.add (.add (.var 0) (.neg (.var 1))) (.var 1)) ∈ equations := by
      refine ⟨.var 0, ?_⟩
      intro R inst w
      change w 0 = (w 0 + -w 1) + w 1
      simp [add_assoc]
    have ident : (Term.var 0, Term.add .zero (.var 0)) ∈ equations := by
      refine ⟨.var 0, ?_⟩
      intro R inst w
      exact (zero_add (w 0)).symm
    have hc := model _ cancel (fun i => if i = 0 then evaluate op v s else evaluate op v t)
    have hi := model _ ident (fun _ => evaluate op v t)
    simp [evaluate, hdiff] at hc
    exact hc.trans hi.symm
  · intro h α inst v
    rw [← evalRing hs, ← evalRing ht]
    exact h α (expanded α) (expModel α) (fun _ he => he.2 α) v
