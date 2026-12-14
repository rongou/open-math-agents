import Mathlib
/-! # Quantifierisation of maps
https://mathoverflow.net/questions/403498
First-order syntax over arbitrary background function and relation signatures, with a distinguished unary function. Existential quantifiers bind finite blocks.
-/
namespace OMA.S_mo_403498
inductive T (F : ℕ → Type) (V : Type) where
| var : V → T F V
| app {k} : F k → (Fin k → T F V) → T F V
| op : T F V → T F V
inductive Form (F P : ℕ → Type) : Type → Type 1 where
| eq {V} : T F V → T F V → Form F P V
| rel {V k} : P k → (Fin k → T F V) → Form F P V
| neg {V} : Form F P V → Form F P V
| conj {V} : Form F P V → Form F P V → Form F P V
| ex {V} (k : ℕ) : Form F P (Fin k ⊕ V) → Form F P V
variable {F P : ℕ → Type} {V D : Type}
def T.val (A : ∀ k, F k → (Fin k → D) → D) (f : D → D) (v : V → D) : T F V → D
| .var x => v x
| .app g ts => A _ g (fun i => (ts i).val A f v)
| .op t => f (t.val A f v)
def Form.sat (A : ∀ k, F k → (Fin k → D) → D) (R : ∀ k, P k → (Fin k → D) → Prop) (f : D → D) {V : Type} (v : V → D) : Form F P V → Prop
| .eq t u => t.val A f v = u.val A f v
| .rel r ts => R _ r (fun i => (ts i).val A f v)
| .neg p => ¬ p.sat A R f v
| .conj p q => p.sat A R f v ∧ q.sat A R f v
| .ex k p => ∃ w : Fin k → D, p.sat A R f (Sum.elim w v)
def T.clean : T F V → Prop
| .var _ => True
| .app _ ts => ∀ i, (ts i).clean
| .op _ => False
def T.flat : T F V → Prop
| .var _ => True
| .app _ ts => ∀ i, (ts i).flat
| .op t => t.clean
def Form.flat {V : Type} : Form F P V → Prop
| .eq t u => t.flat ∧ u.flat
| .rel _ ts => ∀ i, (ts i).flat
| .neg p => p.flat
| .conj p q => p.flat ∧ q.flat
| .ex _ p => p.flat
theorem main : ∀ (p : Form F P V), ∃ q : Form F P V, q.flat ∧ ∀ (D : Type) (A : ∀ k, F k → (Fin k → D) → D) (R : ∀ k, P k → (Fin k → D) → Prop) (f : D → D) (v : V → D), q.sat A R f v ↔ p.sat A R f v := by sorry
end OMA.S_mo_403498
