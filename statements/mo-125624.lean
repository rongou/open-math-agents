import Mathlib

/-! # Turing-complete primitive interaction systems
https://mathoverflow.net/questions/125624 -/
namespace OMA.S_mo_125624

abbrev Ports (n r x b : ℕ) := Fin (r + (n+1)*x + b)
structure Net (n r x b : ℕ) where
  mate : Ports n r x b → Ports n r x b
  inv : Function.Involutive mate
  distinct : ∀ i, mate i ≠ i

def pack {m : ℕ} (f : Fin m → Fin m) : ℕ :=
  (List.ofFn (fun i => (f i).val)).foldr (fun d a => d + (m+1)*a) 0

abbrev Local (n : ℕ) := Option (Fin (n+1)) ⊕ Fin n
structure Rule (n : ℕ) where
  wire : Local n → Local n
  inv : Function.Involutive wire
  diff : ∀ p, wire p ≠ p
  first : ∀ h : 0 < n, wire (.inr ⟨0,h⟩) = .inl none
  second : ∀ h : 1 < n, wire (.inr ⟨1,h⟩) = .inl (some 0)

def rp {n r x b : ℕ} (i : Fin r) : Ports n r x b := ⟨i, by omega⟩
def xp {n r x b : ℕ} (j : Fin x) (s : Fin (n+1)) : Ports n r x b :=
  ⟨r + (n+1)*j.val + s.val, by have := Nat.mul_le_mul_left (n+1) j.isLt; rw [Nat.mul_succ] at this; omega⟩

def splice {n r x b} (i : Fin r) (j : Fin x) : Local n → Ports n r x b ⊕ Ports n r x b
  | .inl none => .inr (rp i)
  | .inl (some s) => .inr (xp j s)
  | .inr s => .inl (xp j s.succ)

/-- The active pair is replaced by one rho and one xi. Reuse their labels:
this leaves counts and boundary unchanged without any global resource bound. -/
def Step {n r x b} (R : Rule n) (A C : Net n r x b) : Prop :=
  ∃ (i : Fin r) (j : Fin x), A.mate (rp i) = xp j 0 ∧
    let edge := fun u v : Ports n r x b ⊕ Ports n r x b =>
      (∃ p, u = .inl p ∧ v = .inl (A.mate p)) ∨
      (∃ p, u = splice i j p ∧ v = splice i j (R.wire p)) ∨
      (∃ p, p ≠ rp i ∧ (∀ s, p ≠ xp j s) ∧ u = .inl p ∧ v = .inr p)
    ∀ p q, C.mate p = q ↔ p ≠ q ∧ Relation.ReflTransGen (fun u v => edge u v ∨ edge v u) (.inr p) (.inr q)

/-- Uniform effective compilation and observation for universal partial recursive
evaluation. For each program and input the possible normal-form answers must
be exactly the values of the partial function. -/
def TuringComplete {n} (R : Rule n) : Prop := ∃ (r x b : Nat.Partrec.Code × ℕ → ℕ)
    (start : ∀ i, Net n (r i) (x i) (b i)) (out : (Nat.Partrec.Code × ℕ) → ℕ → ℕ),
    Computable r ∧ Computable x ∧ Computable b ∧ Computable (fun i => pack (start i).mate) ∧ Computable₂ out ∧
    ∀ (c : Nat.Partrec.Code) (a v : ℕ), v ∈ c.eval a ↔
      ∃ w, Relation.ReflTransGen (Step R) (start (c,a)) w ∧ (¬ ∃ t, Step R w t) ∧ out (c,a) (pack w.mate) = v

theorem main : ¬ ∃ n : ℕ, 2 ≤ n ∧ ∃ R : Rule n, TuringComplete R := by sorry

end OMA.S_mo_125624
