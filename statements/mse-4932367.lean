import Mathlib

/-!
# Extending a Busy Beaver machine by an unused state

Source: https://math.stackexchange.com/questions/4932367
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the question about consistency across state counts, we show
that adding one unused state preserves the complete run of a
two-symbol machine. Hence every halted tape attainable with n
states is attainable with n+1, giving the monotonicity condition
on the scoring Busy Beaver function.
-/

namespace OMA.S_mse_4932367

abbrev Rule (n : ℕ) := Fin n → Bool → Bool × Bool × Option (Fin n)

structure Configuration (n : ℕ) where
  tape : ℤ → Bool
  head : ℤ
  state : Option (Fin n)

def step {n : ℕ} (M : Rule n) (c : Configuration n) : Configuration n :=
  match c.state with
  | none => c
  | some q =>
    let (color,right,newState) := M q (c.tape c.head)
    ⟨Function.update c.tape c.head color,
      if right then c.head+1 else c.head-1,newState⟩

def run {n : ℕ} (M : Rule n) (c : Configuration n) : ℕ → Configuration n
  | 0 => c
  | t+1 => step M (run M c t)

def lift {n : ℕ} (c : Configuration n) : Configuration (n+1) :=
  ⟨c.tape,c.head,c.state.map Fin.castSucc⟩

def extend {n : ℕ} (M : Rule n) : Rule (n+1) :=
  fun q b =>
    if h : q.val<n then
      let (color,right,s) := M ⟨q.val,h⟩ b
      (color,right,s.map Fin.castSucc)
    else (b,true,none)

theorem main : ∀ (n : ℕ) (M : Rule n) (c : Configuration n) (t : ℕ),
    run (extend M) (lift c) t = lift (run M c t) ∧
    ((run (extend M) (lift c) t).state = none ↔ (run M c t).state = none) := by
  sorry

end OMA.S_mse_4932367
