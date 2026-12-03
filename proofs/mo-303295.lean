import OMAStatements.S_mo_303295
import Mathlib
open OMA.S_mo_303295 FirstOrder
private def tower (K : Type) : ℕ → Type
  | 0 => K ⊕ ℕ
  | n+1 => Set (tower K n)
private def edge : L.Formula (Fin 2) := Language.Relations.formula (L := L) (PLift.up rfl) Language.Term.var
private theorem pairs {X I : Type} [LinearOrder I] {s : I → ℕ × X} (h : Indisc s) {a b c d : I} (hab : a ≠ b) (hcd : c ≠ d) : ((s a).1 = (s b).1 ↔ (s c).1 = (s d).1) := by
  have aux {i j k l : I} (hij : i < j) (hkl : k < l) : ((s i).1 = (s j).1 ↔ (s k).1 = (s l).1) := by
    have hm {p q : I} (hp : p < q) : StrictMono (![p,q] : Fin 2 → I) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i; exact hp
    exact h 2 edge ![i,j] ![k,l] (hm hij) (hm hkl)
  rcases lt_or_gt_of_ne hab with h₁|h₁ <;> rcases lt_or_gt_of_ne hcd with h₂|h₂ <;> have hh := aux h₁ h₂ <;> grind

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303295.main) := by
  classical
  rintro ⟨K,h⟩
  let X := Sigma (tower K)
  let f (n : ℕ) (x : tower K n) : ℕ × X := (n, ⟨n,x⟩)
  let A : Set (ℕ × X) := {p | p.1 = p.2.1}
  let emb (n : ℕ) : tower K n ↪ A := ⟨fun x => ⟨f n x,rfl⟩, by intro x y e; have := congrArg (fun p : A => p.val.2) e; exact sigma_mk_injective this⟩
  let natEmb : ℕ ↪ tower K 0 := ⟨Sum.inr, Sum.inr_injective⟩
  letI : Infinite X := Infinite.of_injective (fun n : ℕ => (⟨0,natEmb n⟩ : X)) (fun _ _ e => natEmb.injective (sigma_mk_injective e))
  obtain ⟨I,ord,s,hs,⟨e⟩,hi⟩ := h X A ⟨(⟨Sum.inl,Sum.inl_injective⟩ : K ↪ tower K 0) |>.trans (emb 0)⟩
  have no (n : ℕ) (g : I → tower K n) (hg : Function.Injective g) : False := by
    exact Function.cantor_injective (α := tower K n) (g ∘ e ∘ emb (n+1)) (hg.comp (e.injective.comp (emb (n+1)).injective))
  by_cases hh : Function.Injective (fun i => (s i).1)
  · exact no 0 (fun i => natEmb (s i).1) (natEmb.injective.comp hh)
  · unfold Function.Injective at hh
    push_neg at hh
    obtain ⟨a,b,he,hn⟩ := hh
    have same (i : I) : (s i).1 = (s a).1 := by
      by_cases eq : i = a
      · rw [eq]
      · exact (pairs hi hn eq).mp he
    let n := (s a).1
    have tag (i : I) : (s i).2.1 = n := (hs ⟨i,rfl⟩ : (s i).1 = (s i).2.1).symm.trans (same i)
    let g (i : I) : tower K n := (tag i) ▸ (s i).2.2
    have recov (i : I) : (⟨n,g i⟩ : X) = (s i).2 := Sigma.ext (tag i).symm (eqRec_heq (φ := tower K) (tag i) (s i).2.2)
    apply no n g
    intro i j hij
    apply s.injective
    apply Prod.ext ((same i).trans (same j).symm)
    rw [← recov i, ← recov j, hij]
