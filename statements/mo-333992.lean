import Mathlib
namespace OMA.S_mo_333992
/-- Why not replace reflection by bounded reflection in Muller's approach?
https://mathoverflow.net/questions/333992
First-order membership formulas with n variable slots. -/
inductive F : ℕ → Type
| eq {n} : Fin n → Fin n → F n
| mem {n} : Fin n → Fin n → F n
| bot {n} : F n
| imp {n} : F n → F n → F n
| ex {n} : F (n+1) → F n

noncomputable def Sat (D : ZFSet.{0} → Prop) : {n : ℕ} → F n → (Fin n → ZFSet.{0}) → Prop
| _, .eq i j, a => a i = a j
| _, .mem i j, a => a i ∈ a j
| _, .bot, _ => False
| _, .imp p q, a => Sat D p a → Sat D q a
| _, .ex p, a => ∃ x, D x ∧ Sat D p (Fin.cons x a)

theorem main : ∃ o : Ordinal.{0}, let V := ZFSet.vonNeumann o
  (∀ {n} (p : F (n+1)) (a : Fin n → ZFSet.{0}), (∀ i, a i ∈ V) →
    (∃ x, Sat (fun _ => True) p (Fin.cons x a)) →
    ∃ x ∈ V, Sat (fun y => y ∈ V) p (Fin.cons x a)) ∧
  ¬ ∃ k : Cardinal.{0}, k.IsInaccessible ∧ k.ord = o := by sorry
end OMA.S_mo_333992
