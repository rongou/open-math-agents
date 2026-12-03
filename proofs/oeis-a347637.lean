import OMAStatements.S_oeis_a347637
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace A347637
open OMA.S_oeis_a347637

lemma sum_move (k : ℕ) (c : Position) (i j : Fin 4) (hij : i ≠ j) (h : k + 1 ≤ c i) :
    (∑ v, move k c i j v) + 1 = ∑ v, c v := by
  simp only [Fin.sum_univ_four, move]
  fin_cases i <;> fin_cases j <;> simp at hij h ⊢ <;> omega

lemma wins_succ (k fuel : ℕ) (c : Position) :
    winsWithFuel k (fuel + 1) c = true ↔
      ∃ i j : Fin 4, i ≠ j ∧ k + 1 ≤ c i ∧ winsWithFuel k fuel (move k c i j) = false := by
  simp [winsWithFuel, List.any_eq_true, and_assoc]

theorem loses_of_closed (k : ℕ) (S : Position → Prop)
    (hS : ∀ c, S c → ∀ i j : Fin 4, i ≠ j → k + 1 ≤ c i →
      ∃ i' j' : Fin 4, i' ≠ j' ∧ k + 1 ≤ move k c i j i' ∧ S (move k (move k c i j) i' j'))
    (c : Position) (hc : S c) : nextWins k c = false := by
  have key : ∀ n : ℕ, ∀ c, S c → (∑ v, c v) = n → winsWithFuel k n c = false := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hsum
      cases n with
      | zero => rfl
      | succ n =>
        rw [Bool.eq_false_iff, Ne, wins_succ]
        rintro ⟨i, j, hij, hci, hw⟩
        obtain ⟨i', j', hij', hci', hS'⟩ := hS c hc i j hij hci
        have h1 := sum_move k c i j hij hci
        have h2 := sum_move k (move k c i j) i' j' hij' hci'
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have h3 := ih n' (by omega) _ hS' (by omega)
        have h4 : winsWithFuel k (n' + 1) (move k c i j) = true :=
          (wins_succ k n' _).2 ⟨i', j', hij', hci', h3⟩
        rw [h4] at hw
        exact Bool.noConfusion hw
  exact key _ c hc rfl

lemma move_perm (k : ℕ) (c : Position) (s : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    move k (c ∘ s) i j = move k c (s i) (s j) ∘ s := by
  funext v
  simp only [move, Function.comp_apply, s.injective.eq_iff]

theorem loses_of_closed_perm (k : ℕ) (F : Position → Prop)
    (hF : ∀ c, F c → ∀ i j : Fin 4, i ≠ j → k + 1 ≤ c i →
      ∃ i' j' : Fin 4, i' ≠ j' ∧ k + 1 ≤ move k c i j i' ∧
        ∃ s : Equiv.Perm (Fin 4), F (move k (move k c i j) i' j' ∘ s))
    (c : Position) (hc : F c) : nextWins k c = false := by
  refine loses_of_closed k (fun x => ∃ s : Equiv.Perm (Fin 4), F (x ∘ s)) ?_ c ⟨Equiv.refl _, by simpa using hc⟩
  rintro x ⟨s, hs⟩ i j hij hxi
  have h1 : s.symm i ≠ s.symm j := fun h => hij (s.symm.injective h)
  have h2 : k + 1 ≤ (x ∘ s) (s.symm i) := by simpa using hxi
  obtain ⟨i', j', hij', hle, t, ht⟩ := hF _ hs _ _ h1 h2
  have e : move k (x ∘ s) (s.symm i) (s.symm j) = move k x i j ∘ s := by
    rw [move_perm]; simp
  rw [e] at hle ht
  rw [move_perm] at ht
  exact ⟨s i', s j', fun h => hij' (s.injective h), hle, t.trans s, ht⟩

/-- Some legal move from `x` reaches, up to a permutation of the piles, a tuple in `G`. -/
def R (k : ℕ) (G : ℕ → ℕ → ℕ → ℕ → Prop) (x : Position) : Prop :=
  ∃ i' j' : Fin 4, i' ≠ j' ∧ k + 1 ≤ x i' ∧ ∃ s : Equiv.Perm (Fin 4),
    G (move k x i' j' (s 0)) (move k x i' j' (s 1)) (move k x i' j' (s 2)) (move k x i' j' (s 3))

theorem Rmv (k : ℕ) (G : ℕ → ℕ → ℕ → ℕ → Prop) (x : Position) (i' j' : Fin 4) (hij : i' ≠ j')
    (hle : k + 1 ≤ x i') (s : Equiv.Perm (Fin 4))
    (hG : G (move k x i' j' (s 0)) (move k x i' j' (s 1)) (move k x i' j' (s 2)) (move k x i' j' (s 3))) :
    R k G x :=
  ⟨i', j', hij, hle, s, hG⟩

lemma eta4 (x : Position) : x = ![x 0, x 1, x 2, x 3] := by
  funext v; fin_cases v <;> rfl

theorem loses_tuple (k : ℕ) (G : ℕ → ℕ → ℕ → ℕ → Prop)
    (hG : ∀ a b c d, G a b c d → ∀ i j : Fin 4, i ≠ j → k + 1 ≤ (![a, b, c, d] : Position) i →
      R k G (move k ![a, b, c, d] i j))
    (a b c d : ℕ) (h : G a b c d) : nextWins k ![a, b, c, d] = false := by
  refine loses_of_closed_perm k (fun x => G (x 0) (x 1) (x 2) (x 3)) ?_ _ h
  intro x hx i j hij hxi
  have hxi' : k + 1 ≤ (![x 0, x 1, x 2, x 3] : Position) i := by rwa [← eta4 x]
  have := hG _ _ _ _ hx i j hij hxi'
  rw [← eta4 x] at this
  exact this

lemma R_congr (k : ℕ) (G : ℕ → ℕ → ℕ → ℕ → Prop) (x y : Position) (h : ∀ v, x v = y v)
    (hR : R k G y) : R k G x := by
  rw [show x = y from funext h]; exact hR

abbrev Q := ℕ → ℕ → ℕ → ℕ → Prop

abbrev Inj (C G : Q) : Prop := ∀ x y z w, C x y z w → G x y z w

/-- Every legal move from the tuple is answered into `G`. -/
abbrev St (k : ℕ) (G : Q) (a b c d : ℕ) : Prop :=
  ∀ i j : Fin 4, i ≠ j → k + 1 ≤ (![a, b, c, d] : Position) i → R k G (move k ![a, b, c, d] i j)

theorem R_mono (k : ℕ) (G G' : Q) (h : Inj G G') (x : Position) (hR : R k G x) : R k G' x := by
  obtain ⟨i', j', hij, hle, s, hG⟩ := hR
  exact ⟨i', j', hij, hle, s, h _ _ _ _ hG⟩

theorem close12 (k : ℕ) (G : Q) (a b c d : ℕ)
    (h01 : k + 1 ≤ a → R k G ![a - (k + 1), b + k, c, d])
    (h02 : k + 1 ≤ a → R k G ![a - (k + 1), b, c + k, d])
    (h03 : k + 1 ≤ a → R k G ![a - (k + 1), b, c, d + k])
    (h10 : k + 1 ≤ b → R k G ![a + k, b - (k + 1), c, d])
    (h12 : k + 1 ≤ b → R k G ![a, b - (k + 1), c + k, d])
    (h13 : k + 1 ≤ b → R k G ![a, b - (k + 1), c, d + k])
    (h20 : k + 1 ≤ c → R k G ![a + k, b, c - (k + 1), d])
    (h21 : k + 1 ≤ c → R k G ![a, b + k, c - (k + 1), d])
    (h23 : k + 1 ≤ c → R k G ![a, b, c - (k + 1), d + k])
    (h30 : k + 1 ≤ d → R k G ![a + k, b, c, d - (k + 1)])
    (h31 : k + 1 ≤ d → R k G ![a, b + k, c, d - (k + 1)])
    (h32 : k + 1 ≤ d → R k G ![a, b, c + k, d - (k + 1)]) : St k G a b c d := by
  intro i j hij hle
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h01 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h02 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h03 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h10 hle)
  · exact absurd rfl hij
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h12 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h13 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h20 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h21 hle)
  · exact absurd rfl hij
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h23 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h30 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h31 hle)
  · exact R_congr k G _ _ (by intro v; fin_cases v <;> simp [move]) (h32 hle)
  · exact absurd rfl hij

variable {k : ℕ} {G C : Q} {e0 e1 e2 e3 : ℕ}

def sa : Equiv.Perm (Fin 4) := ⟨![0,1,2,3], ![0,1,2,3], by decide, by decide⟩
def sb : Equiv.Perm (Fin 4) := ⟨![0,1,3,2], ![0,1,3,2], by decide, by decide⟩
def sc : Equiv.Perm (Fin 4) := ⟨![0,2,1,3], ![0,2,1,3], by decide, by decide⟩
def sd : Equiv.Perm (Fin 4) := ⟨![0,2,3,1], ![0,3,1,2], by decide, by decide⟩
def se : Equiv.Perm (Fin 4) := ⟨![0,3,1,2], ![0,2,3,1], by decide, by decide⟩
def sf : Equiv.Perm (Fin 4) := ⟨![0,3,2,1], ![0,3,2,1], by decide, by decide⟩
def sg : Equiv.Perm (Fin 4) := ⟨![1,0,2,3], ![1,0,2,3], by decide, by decide⟩
def sh : Equiv.Perm (Fin 4) := ⟨![1,0,3,2], ![1,0,3,2], by decide, by decide⟩
def si : Equiv.Perm (Fin 4) := ⟨![1,2,0,3], ![2,0,1,3], by decide, by decide⟩
def sj : Equiv.Perm (Fin 4) := ⟨![1,2,3,0], ![3,0,1,2], by decide, by decide⟩
def sk : Equiv.Perm (Fin 4) := ⟨![1,3,0,2], ![2,0,3,1], by decide, by decide⟩
def sl : Equiv.Perm (Fin 4) := ⟨![1,3,2,0], ![3,0,2,1], by decide, by decide⟩
def sm : Equiv.Perm (Fin 4) := ⟨![2,0,1,3], ![1,2,0,3], by decide, by decide⟩
def sn : Equiv.Perm (Fin 4) := ⟨![2,0,3,1], ![1,3,0,2], by decide, by decide⟩
def so : Equiv.Perm (Fin 4) := ⟨![2,1,0,3], ![2,1,0,3], by decide, by decide⟩
def sp : Equiv.Perm (Fin 4) := ⟨![2,1,3,0], ![3,1,0,2], by decide, by decide⟩
def sq : Equiv.Perm (Fin 4) := ⟨![2,3,0,1], ![2,3,0,1], by decide, by decide⟩
def sr : Equiv.Perm (Fin 4) := ⟨![2,3,1,0], ![3,2,0,1], by decide, by decide⟩
def ss : Equiv.Perm (Fin 4) := ⟨![3,0,1,2], ![1,2,3,0], by decide, by decide⟩
def st : Equiv.Perm (Fin 4) := ⟨![3,0,2,1], ![1,3,2,0], by decide, by decide⟩
def su : Equiv.Perm (Fin 4) := ⟨![3,1,0,2], ![2,1,3,0], by decide, by decide⟩
def sv : Equiv.Perm (Fin 4) := ⟨![3,1,2,0], ![3,1,2,0], by decide, by decide⟩
def sw : Equiv.Perm (Fin 4) := ⟨![3,2,0,1], ![2,3,1,0], by decide, by decide⟩
def sx : Equiv.Perm (Fin 4) := ⟨![3,2,1,0], ![3,2,1,0], by decide, by decide⟩

theorem qaa (i : Inj C G) (h : k+1≤e0 ∧ C (e0-(k+1)) (e1+k) e2 e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qab (i : Inj C G) (h : k+1≤e0 ∧ C (e0-(k+1)) (e1+k) e3 e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qac (i : Inj C G) (h : k+1≤e0 ∧ C (e0-(k+1)) e2 (e1+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 sc (i _ _ _ _ h.2)
theorem qad (i : Inj C G) (h : k+1≤e0 ∧ C (e0-(k+1)) e2 e3 (e1+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 sd (i _ _ _ _ h.2)
theorem qag (i : Inj C G) (h : k+1≤e0 ∧ C (e1+k) (e0-(k+1)) e2 e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 sg (i _ _ _ _ h.2)
theorem qai (i : Inj C G) (h : k+1≤e0 ∧ C (e1+k) e2 (e0-(k+1)) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 si (i _ _ _ _ h.2)
theorem qaj (i : Inj C G) (h : k+1≤e0 ∧ C (e1+k) e2 e3 (e0-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 sj (i _ _ _ _ h.2)
theorem qam (i : Inj C G) (h : k+1≤e0 ∧ C e2 (e0-(k+1)) (e1+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 1 (by decide) h.1 sm (i _ _ _ _ h.2)
theorem qba (i : Inj C G) (h : k+1≤e0 ∧ C (e0-(k+1)) e1 (e2+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 2 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qbg (i : Inj C G) (h : k+1≤e0 ∧ C e1 (e0-(k+1)) (e2+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 2 (by decide) h.1 sg (i _ _ _ _ h.2)
theorem qbm (i : Inj C G) (h : k+1≤e0 ∧ C (e2+k) (e0-(k+1)) e1 e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 2 (by decide) h.1 sm (i _ _ _ _ h.2)
theorem qca (i : Inj C G) (h : k+1≤e0 ∧ C (e0-(k+1)) e1 e2 (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 3 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qcc (i : Inj C G) (h : k+1≤e0 ∧ C (e0-(k+1)) e2 e1 (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 3 (by decide) h.1 sc (i _ _ _ _ h.2)
theorem qcg (i : Inj C G) (h : k+1≤e0 ∧ C e1 (e0-(k+1)) e2 (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 3 (by decide) h.1 sg (i _ _ _ _ h.2)
theorem qci (i : Inj C G) (h : k+1≤e0 ∧ C e1 e2 (e0-(k+1)) (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 3 (by decide) h.1 si (i _ _ _ _ h.2)
theorem qcm (i : Inj C G) (h : k+1≤e0 ∧ C e2 (e0-(k+1)) e1 (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 3 (by decide) h.1 sm (i _ _ _ _ h.2)
theorem qco (i : Inj C G) (h : k+1≤e0 ∧ C e2 e1 (e0-(k+1)) (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 0 3 (by decide) h.1 so (i _ _ _ _ h.2)
theorem qda (i : Inj C G) (h : k+1≤e1 ∧ C (e0+k) (e1-(k+1)) e2 e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 0 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qdb (i : Inj C G) (h : k+1≤e1 ∧ C (e0+k) (e1-(k+1)) e3 e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 0 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qdc (i : Inj C G) (h : k+1≤e1 ∧ C (e0+k) e2 (e1-(k+1)) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 0 (by decide) h.1 sc (i _ _ _ _ h.2)
theorem qdd (i : Inj C G) (h : k+1≤e1 ∧ C (e0+k) e2 e3 (e1-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 0 (by decide) h.1 sd (i _ _ _ _ h.2)
theorem qdi (i : Inj C G) (h : k+1≤e1 ∧ C (e1-(k+1)) e2 (e0+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 0 (by decide) h.1 si (i _ _ _ _ h.2)
theorem qdj (i : Inj C G) (h : k+1≤e1 ∧ C (e1-(k+1)) e2 e3 (e0+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 0 (by decide) h.1 sj (i _ _ _ _ h.2)
theorem qdo (i : Inj C G) (h : k+1≤e1 ∧ C e2 (e1-(k+1)) (e0+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 0 (by decide) h.1 so (i _ _ _ _ h.2)
theorem qea (i : Inj C G) (h : k+1≤e1 ∧ C e0 (e1-(k+1)) (e2+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 2 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qeg (i : Inj C G) (h : k+1≤e1 ∧ C (e1-(k+1)) e0 (e2+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 2 (by decide) h.1 sg (i _ _ _ _ h.2)
theorem qfa (i : Inj C G) (h : k+1≤e1 ∧ C e0 (e1-(k+1)) e2 (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 1 3 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qga (i : Inj C G) (h : k+1≤e2 ∧ C (e0+k) e1 (e2-(k+1)) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qgb (i : Inj C G) (h : k+1≤e2 ∧ C (e0+k) e1 e3 (e2-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qgd (i : Inj C G) (h : k+1≤e2 ∧ C (e0+k) (e2-(k+1)) e3 e1) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 sd (i _ _ _ _ h.2)
theorem qgi (i : Inj C G) (h : k+1≤e2 ∧ C e1 (e2-(k+1)) (e0+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 si (i _ _ _ _ h.2)
theorem qgj (i : Inj C G) (h : k+1≤e2 ∧ C e1 (e2-(k+1)) e3 (e0+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 sj (i _ _ _ _ h.2)
theorem qgk (i : Inj C G) (h : k+1≤e2 ∧ C e1 e3 (e0+k) (e2-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 sk (i _ _ _ _ h.2)
theorem qgo (i : Inj C G) (h : k+1≤e2 ∧ C (e2-(k+1)) e1 (e0+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 so (i _ _ _ _ h.2)
theorem qgq (i : Inj C G) (h : k+1≤e2 ∧ C (e2-(k+1)) e3 (e0+k) e1) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 0 (by decide) h.1 sq (i _ _ _ _ h.2)
theorem qha (i : Inj C G) (h : k+1≤e2 ∧ C e0 (e1+k) (e2-(k+1)) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qhb (i : Inj C G) (h : k+1≤e2 ∧ C e0 (e1+k) e3 (e2-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qhc (i : Inj C G) (h : k+1≤e2 ∧ C e0 (e2-(k+1)) (e1+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 sc (i _ _ _ _ h.2)
theorem qhd (i : Inj C G) (h : k+1≤e2 ∧ C e0 (e2-(k+1)) e3 (e1+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 sd (i _ _ _ _ h.2)
theorem qhe (i : Inj C G) (h : k+1≤e2 ∧ C e0 e3 (e1+k) (e2-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 se (i _ _ _ _ h.2)
theorem qhj (i : Inj C G) (h : k+1≤e2 ∧ C (e1+k) (e2-(k+1)) e3 e0) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 sj (i _ _ _ _ h.2)
theorem qhm (i : Inj C G) (h : k+1≤e2 ∧ C (e2-(k+1)) e0 (e1+k) e3) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 sm (i _ _ _ _ h.2)
theorem qhq (i : Inj C G) (h : k+1≤e2 ∧ C (e2-(k+1)) e3 e0 (e1+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 1 (by decide) h.1 sq (i _ _ _ _ h.2)
theorem qia (i : Inj C G) (h : k+1≤e2 ∧ C e0 e1 (e2-(k+1)) (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 3 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qib (i : Inj C G) (h : k+1≤e2 ∧ C e0 e1 (e3+k) (e2-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 3 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qii (i : Inj C G) (h : k+1≤e2 ∧ C e1 (e2-(k+1)) e0 (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 3 (by decide) h.1 si (i _ _ _ _ h.2)
theorem qio (i : Inj C G) (h : k+1≤e2 ∧ C (e2-(k+1)) e1 e0 (e3+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 2 3 (by decide) h.1 so (i _ _ _ _ h.2)
theorem qja (i : Inj C G) (h : k+1≤e3 ∧ C (e0+k) e1 e2 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qjb (i : Inj C G) (h : k+1≤e3 ∧ C (e0+k) e1 (e3-(k+1)) e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qjd (i : Inj C G) (h : k+1≤e3 ∧ C (e0+k) e2 (e3-(k+1)) e1) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sd (i _ _ _ _ h.2)
theorem qje (i : Inj C G) (h : k+1≤e3 ∧ C (e0+k) (e3-(k+1)) e1 e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 se (i _ _ _ _ h.2)
theorem qjf (i : Inj C G) (h : k+1≤e3 ∧ C (e0+k) (e3-(k+1)) e2 e1) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sf (i _ _ _ _ h.2)
theorem qjg (i : Inj C G) (h : k+1≤e3 ∧ C e1 (e0+k) e2 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sg (i _ _ _ _ h.2)
theorem qji (i : Inj C G) (h : k+1≤e3 ∧ C e1 e2 (e0+k) (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 si (i _ _ _ _ h.2)
theorem qjj (i : Inj C G) (h : k+1≤e3 ∧ C e1 e2 (e3-(k+1)) (e0+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sj (i _ _ _ _ h.2)
theorem qjk (i : Inj C G) (h : k+1≤e3 ∧ C e1 (e3-(k+1)) (e0+k) e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sk (i _ _ _ _ h.2)
theorem qjm (i : Inj C G) (h : k+1≤e3 ∧ C e2 (e0+k) e1 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sm (i _ _ _ _ h.2)
theorem qjo (i : Inj C G) (h : k+1≤e3 ∧ C e2 e1 (e0+k) (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 so (i _ _ _ _ h.2)
theorem qjq (i : Inj C G) (h : k+1≤e3 ∧ C e2 (e3-(k+1)) (e0+k) e1) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 0 (by decide) h.1 sq (i _ _ _ _ h.2)
theorem qka (i : Inj C G) (h : k+1≤e3 ∧ C e0 (e1+k) e2 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qkb (i : Inj C G) (h : k+1≤e3 ∧ C e0 (e1+k) (e3-(k+1)) e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qkc (i : Inj C G) (h : k+1≤e3 ∧ C e0 e2 (e1+k) (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sc (i _ _ _ _ h.2)
theorem qkd (i : Inj C G) (h : k+1≤e3 ∧ C e0 e2 (e3-(k+1)) (e1+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sd (i _ _ _ _ h.2)
theorem qke (i : Inj C G) (h : k+1≤e3 ∧ C e0 (e3-(k+1)) (e1+k) e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 se (i _ _ _ _ h.2)
theorem qkg (i : Inj C G) (h : k+1≤e3 ∧ C (e1+k) e0 e2 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sg (i _ _ _ _ h.2)
theorem qkj (i : Inj C G) (h : k+1≤e3 ∧ C (e1+k) e2 (e3-(k+1)) e0) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sj (i _ _ _ _ h.2)
theorem qkk (i : Inj C G) (h : k+1≤e3 ∧ C (e1+k) (e3-(k+1)) e0 e2) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sk (i _ _ _ _ h.2)
theorem qkl (i : Inj C G) (h : k+1≤e3 ∧ C (e1+k) (e3-(k+1)) e2 e0) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sl (i _ _ _ _ h.2)
theorem qkm (i : Inj C G) (h : k+1≤e3 ∧ C e2 e0 (e1+k) (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sm (i _ _ _ _ h.2)
theorem qko (i : Inj C G) (h : k+1≤e3 ∧ C e2 (e1+k) e0 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 so (i _ _ _ _ h.2)
theorem qkq (i : Inj C G) (h : k+1≤e3 ∧ C e2 (e3-(k+1)) e0 (e1+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 1 (by decide) h.1 sq (i _ _ _ _ h.2)
theorem qla (i : Inj C G) (h : k+1≤e3 ∧ C e0 e1 (e2+k) (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sa (i _ _ _ _ h.2)
theorem qlb (i : Inj C G) (h : k+1≤e3 ∧ C e0 e1 (e3-(k+1)) (e2+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sb (i _ _ _ _ h.2)
theorem qlc (i : Inj C G) (h : k+1≤e3 ∧ C e0 (e2+k) e1 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sc (i _ _ _ _ h.2)
theorem qld (i : Inj C G) (h : k+1≤e3 ∧ C e0 (e2+k) (e3-(k+1)) e1) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sd (i _ _ _ _ h.2)
theorem qle (i : Inj C G) (h : k+1≤e3 ∧ C e0 (e3-(k+1)) e1 (e2+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 se (i _ _ _ _ h.2)
theorem qlg (i : Inj C G) (h : k+1≤e3 ∧ C e1 e0 (e2+k) (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sg (i _ _ _ _ h.2)
theorem qli (i : Inj C G) (h : k+1≤e3 ∧ C e1 (e2+k) e0 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 si (i _ _ _ _ h.2)
theorem qlj (i : Inj C G) (h : k+1≤e3 ∧ C e1 (e2+k) (e3-(k+1)) e0) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sj (i _ _ _ _ h.2)
theorem qlk (i : Inj C G) (h : k+1≤e3 ∧ C e1 (e3-(k+1)) e0 (e2+k)) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sk (i _ _ _ _ h.2)
theorem qlm (i : Inj C G) (h : k+1≤e3 ∧ C (e2+k) e0 e1 (e3-(k+1))) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sm (i _ _ _ _ h.2)
theorem qlq (i : Inj C G) (h : k+1≤e3 ∧ C (e2+k) (e3-(k+1)) e0 e1) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sq (i _ _ _ _ h.2)
theorem qlr (i : Inj C G) (h : k+1≤e3 ∧ C (e2+k) (e3-(k+1)) e1 e0) : R k G ![e0,e1,e2,e3] :=
  Rmv k G _ 3 2 (by decide) h.1 sr (i _ _ _ _ h.2)

def Sym (c : Position) : Prop := c 0 = c 1 ∧ c 2 = c 3

def mir (v : Fin 4) : Fin 4 := ![1, 0, 3, 2] v

lemma sym_closed (k : ℕ) (c : Position) (hc : Sym c) (i j : Fin 4) (hij : i ≠ j)
    (hci : k + 1 ≤ c i) :
    ∃ i' j' : Fin 4, i' ≠ j' ∧ k + 1 ≤ move k c i j i' ∧ Sym (move k (move k c i j) i' j') := by
  obtain ⟨h01, h23⟩ := hc
  refine ⟨mir i, mir j, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [mir] at hij ⊢
  · fin_cases i <;> fin_cases j <;> simp [mir, move] at hij hci ⊢ <;> omega
  · fin_cases i <;> fin_cases j <;> simp [mir, move, Sym] at hij hci ⊢ <;> omega

theorem even_case (k m : ℕ) (hm : Even m) :
    ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false := by
  obtain ⟨r, rfl⟩ := hm
  refine ⟨![0, 0, r, r], ?_, ?_⟩
  · simp [Fin.sum_univ_four]
  · exact loses_of_closed k Sym (sym_closed k) _ ⟨rfl, rfl⟩

lemma sum4 (a b c d : ℕ) : (∑ i, (![a, b, c, d] : Position) i) = a + b + c + d := by
  rw [Fin.sum_univ_four]; rfl

abbrev HZ (k : ℕ) : Prop := 3 ≤ k ∧ k % 2 = 1

abbrev R2 (k a b c d : ℕ) : Prop := a≤k ∧ b≤k ∧ c≤k ∧ d≤k
abbrev T1P (k a b c d : ℕ) : Prop := a≤k ∧ b≤k ∧ c≤k ∧ k+1≤d ∧ d≤a+k ∧ d≤b+k ∧ d≤c+k
abbrev FB2 (k a b c d : ℕ) : Prop := a+k+1≤c ∧ b+k+1≤c ∧ c=d ∧ c≤2*k+1
abbrev FB1 (k a b c d : ℕ) : Prop := a=b ∧ 1≤a ∧ a≤k ∧ k+1≤c ∧ c≤a+k ∧ k+1≤d ∧ d≤a+k
abbrev FA (k a b c d : ℕ) : Prop := a+2*k+2≤d ∧ b+2*k+2≤d ∧ c+2*k+2≤d ∧ d≤3*k+2
abbrev CB (k a b c d : ℕ) : Prop := k+1≤a ∧ k+1≤b ∧ c+1≤d ∧ d≤k ∧ a+1≤d+k ∧ b+1≤d+k ∧ a≤b+c ∧ b≤a+c ∧ (a+b+c)%2=0
abbrev F3 (k a b c d : ℕ) : Prop := a≤k ∧ b≤k ∧ c≤k ∧ 3*k+3≤d ∧ d≤a+3*k+2 ∧ d≤b+3*k+2 ∧ d≤c+3*k+2
abbrev S3a (k a b c d : ℕ) : Prop := a≤k ∧ b≤k ∧ c≤k ∧ 3*k+3≤d ∧ d≤4*k+2 ∧ (a+b+c+d+k)%2=0 ∧ d≤a+b+c+3*k+2
abbrev S3b (k a b c d : ℕ) : Prop := 1≤a ∧ 1≤b ∧ 1≤c ∧ a≤k ∧ b≤k ∧ c≤k ∧ 3*k+3≤d ∧ d≤4*k+3 ∧ (a+b+c+d+k)%2=0 ∧ d≤a+b+c+3*k+2
abbrev S4 (k a b c d : ℕ) : Prop := a≤k ∧ b≤k ∧ c≤k ∧ 4*k+4≤d ∧ d≤a+4*k+2 ∧ d≤b+4*k+2 ∧ d≤c+4*k+2 ∧ (a+b+c+d+k)%2=0 ∧ d≤a+b+c+3*k+2
abbrev SPINE (k a b c d : ℕ) : Prop := a=0 ∧ b=0 ∧ c≤k ∧ d=c+6*k+3

inductive FZ (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | R2 (a b c d : ℕ) : R2 k a b c d → FZ k a b c d
  | T1P (a b c d : ℕ) : T1P k a b c d → FZ k a b c d
  | FB2 (a b c d : ℕ) : FB2 k a b c d → FZ k a b c d
  | FB1 (a b c d : ℕ) : FB1 k a b c d → FZ k a b c d
  | FA (a b c d : ℕ) : FA k a b c d → FZ k a b c d
  | CB (a b c d : ℕ) : CB k a b c d → FZ k a b c d
  | F3 (a b c d : ℕ) : F3 k a b c d → FZ k a b c d
  | S3a (a b c d : ℕ) : S3a k a b c d → FZ k a b c d
  | S3b (a b c d : ℕ) : S3b k a b c d → FZ k a b c d
  | S4 (a b c d : ℕ) : S4 k a b c d → FZ k a b c d
  | SPINE (a b c d : ℕ) : SPINE k a b c d → FZ k a b c d

set_option maxHeartbeats 4000000 in
theorem tR2 (hk : HZ k) (a b c d : ℕ) (h : R2 k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)

set_option maxHeartbeats 4000000 in
theorem tT1P (hk : HZ k) (a b c d : ℕ) (h : T1P k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:((d-(k+1))+k)≤k then qca FZ.R2 (by omega) else qca FZ.T1P (by omega))
  (fun _ => if _:((d-(k+1))+k)≤k then qfa FZ.R2 (by omega) else qfa FZ.T1P (by omega))
  (fun _ => if _:((d-(k+1))+k)≤k then qia FZ.R2 (by omega) else qia FZ.T1P (by omega))

set_option maxHeartbeats 4000000 in
theorem tFB2 (hk : HZ k) (a b c d : ℕ) (h : FB2 k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:k+1≤((b)+k) then if _:k+1≤(a+k) then qkq FZ.FB1 (by omega) else qkd FZ.T1P (by omega) else if _:k+1≤(a+k) then qkj FZ.T1P (by omega) else qka FZ.R2 (by omega))
  (fun _ => if _:k+1≤(b+k) then if _:k+1≤((a)+k) then qjq FZ.FB1 (by omega) else qjd FZ.T1P (by omega) else if _:k+1≤((a)+k) then qjj FZ.T1P (by omega) else qja FZ.R2 (by omega))
  (fun _ => if _:(a)+k+1≤((c-(k+1))+k) then if _:(b)+k+1≤((c-(k+1))+k) then qla FZ.FB2 (by omega) else if _:k+1≤((a)+k) then qji FZ.FB1 (by omega) else qja FZ.T1P (by omega) else if _:k+1≤((b)+k) then qkc FZ.FB1 (by omega) else if _:k+1≤((d+k)-(k+1)) then qka FZ.T1P (by omega) else qja FZ.R2 (by omega))
  (fun _ => if _:k+1≤((b)+k) then if _:k+1≤(a+k) then qhq FZ.FB1 (by omega) else qhd FZ.T1P (by omega) else if _:k+1≤(a+k) then qhj FZ.T1P (by omega) else qha FZ.R2 (by omega))
  (fun _ => if _:k+1≤(b+k) then if _:k+1≤((a)+k) then qgq FZ.FB1 (by omega) else qgd FZ.T1P (by omega) else if _:k+1≤((a)+k) then qgj FZ.T1P (by omega) else qga FZ.R2 (by omega))
  (fun _ => if _:(a)+k+1≤((d-(k+1))+k) then if _:(b)+k+1≤((d-(k+1))+k) then qia FZ.FB2 (by omega) else if _:k+1≤((a)+k) then qgk FZ.FB1 (by omega) else qgb FZ.T1P (by omega) else if _:k+1≤((b)+k) then qhe FZ.FB1 (by omega) else if _:k+1≤((c+k)-(k+1)) then qhb FZ.T1P (by omega) else qga FZ.R2 (by omega))

set_option maxHeartbeats 4000000 in
theorem tFB1 (hk : HZ k) (a b c d : ℕ) (h : FB1 k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => qkq FZ.FB2 (by omega))
  (fun _ => qjq FZ.FB2 (by omega))
  (fun _ => if _:k+1≤((d+k)-(k+1)) then if _:k+1≤((c-(k+1))+k) then qla FZ.FB1 (by omega) else qla FZ.T1P (by omega) else if _:k+1≤((c-(k+1))+k) then qlb FZ.T1P (by omega) else qla FZ.R2 (by omega))
  (fun _ => qhq FZ.FB2 (by omega))
  (fun _ => qgq FZ.FB2 (by omega))
  (fun _ => if _:k+1≤((d-(k+1))+k) then if _:k+1≤((c+k)-(k+1)) then qia FZ.FB1 (by omega) else qia FZ.T1P (by omega) else if _:k+1≤((c+k)-(k+1)) then qib FZ.T1P (by omega) else qia FZ.R2 (by omega))

set_option maxHeartbeats 4000000 in
theorem tFA (hk : HZ k) (a b c d : ℕ) (h : FA k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:k+1≤a+k then if _:(b)+2*k+2≤((d-(k+1))+k) then if _:(c)+2*k+2≤((d-(k+1))+k) then qca FZ.FA (by omega) else if _:k+1≤((b)+k) then qkq FZ.FB1 (by omega) else qkj FZ.T1P (by omega) else if _:k+1≤((c)+k) then qlk FZ.FB1 (by omega) else qlj FZ.T1P (by omega) else if _:((c)+k)≤(b)+k then if _:k+1≤((c)+k) then qlb FZ.T1P (by omega) else qla FZ.R2 (by omega) else if _:((b)+k)≤k then qka FZ.R2 (by omega) else qkd FZ.T1P (by omega))
  (fun _ => if _:k+1≤b+k then if _:(a)+2*k+2≤((d-(k+1))+k) then if _:(c)+2*k+2≤((d-(k+1))+k) then qfa FZ.FA (by omega) else if _:k+1≤((a)+k) then qjq FZ.FB1 (by omega) else qjd FZ.T1P (by omega) else if _:k+1≤((c)+k) then qle FZ.FB1 (by omega) else qld FZ.T1P (by omega) else if _:c≤a+0 then if _:k+1≤((c)+k) then qlb FZ.T1P (by omega) else qla FZ.R2 (by omega) else if _:k+1≤((a)+k) then qjj FZ.T1P (by omega) else qja FZ.R2 (by omega))
  (fun _ => if _:k+1≤c+k then if _:(b)+2*k+2≤((d-(k+1))+k) then if _:(a)+2*k+2≤((d-(k+1))+k) then qia FZ.FA (by omega) else if _:k+1≤((b)+k) then qke FZ.FB1 (by omega) else qkb FZ.T1P (by omega) else if _:k+1≤((a)+k) then qjk FZ.FB1 (by omega) else qjb FZ.T1P (by omega) else if _:b≤a+0 then if _:k+1≤((b)+k) then qkd FZ.T1P (by omega) else qka FZ.R2 (by omega) else if _:k+1≤((a)+k) then qjj FZ.T1P (by omega) else qja FZ.R2 (by omega))

set_option maxHeartbeats 4000000 in
theorem tCB (hk : HZ k) (a b c d : ℕ) (h : CB k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => if _:k+1≤((b+k)-(k+1)) then if _:k+1≤((a-(k+1))+k) then qda FZ.CB (by omega) else qdd FZ.T1P (by omega) else if _:k+1≤((a-(k+1))+k) then qdj FZ.T1P (by omega) else qda FZ.R2 (by omega))
  (fun _ => if _:b≤c+1*k+0 then if _:k+1≤((a-(k+1))+k) then qga FZ.CB (by omega) else qgd FZ.T1P (by omega) else if _:k+1≤(c+k) then if _:k+1≤((a-(k+1))+k) then qdc FZ.CB (by omega) else qdb FZ.T1P (by omega) else if _:k+1≤((a-(k+1))+k) then qdj FZ.T1P (by omega) else qda FZ.R2 (by omega))
  (fun _ => if _:(c)+2*k+2≤((d+k)+k) then qfa FZ.FA (by omega) else if _:k+1≤((a-(k+1))+k) then qjq FZ.FB1 (by omega) else qjd FZ.T1P (by omega))
  (fun _ => if _:k+1≤((b-(k+1))+k) then if _:k+1≤((a+k)-(k+1)) then qaa FZ.CB (by omega) else qad FZ.T1P (by omega) else if _:k+1≤((a+k)-(k+1)) then qaj FZ.T1P (by omega) else qaa FZ.R2 (by omega))
  (fun _ => if _:a≤c+1*k+0 then if _:k+1≤((b-(k+1))+k) then qha FZ.CB (by omega) else qhj FZ.T1P (by omega) else if _:k+1≤((b-(k+1))+k) then if _:k+1≤(c+k) then qai FZ.CB (by omega) else qad FZ.T1P (by omega) else if _:k+1≤(c+k) then qab FZ.T1P (by omega) else qaa FZ.R2 (by omega))
  (fun _ => if _:(c)+2*k+2≤((d+k)+k) then qca FZ.FA (by omega) else if _:k+1≤((b-(k+1))+k) then qkq FZ.FB1 (by omega) else qkj FZ.T1P (by omega))
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)

set_option maxHeartbeats 4000000 in
theorem tF3 (hk : HZ k) (a b c d : ℕ) (h : F3 k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:3*k+3≤((d-(k+1))+k) then qca FZ.F3 (by omega) else qca FZ.FA (by omega))
  (fun _ => if _:3*k+3≤((d-(k+1))+k) then qfa FZ.F3 (by omega) else qfa FZ.FA (by omega))
  (fun _ => if _:3*k+3≤((d-(k+1))+k) then qia FZ.F3 (by omega) else qia FZ.FA (by omega))

set_option maxHeartbeats 4000000 in
theorem tS3a (hk : HZ k) (a b c d : ℕ) (h : S3a k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:k+1≤a+k then if _:3*k+3≤((d-(k+1))+k) then qca FZ.S3a (by omega) else qca FZ.FA (by omega) else if _:k+1≤((b)+k) then if _:(c)+1≤(a+k) then if _:k+1≤((c)+k) then if _:c≤b+1 then if _:(b)+1≤(a+k) then if _:((d-(k+1))-(k+1))+1≤(a+k)+k then qlr FZ.CB (by omega) else qji FZ.FB2 (by omega) else qla FZ.FB1 (by omega) else if _:((d-(k+1))-(k+1))+1≤(a+k)+k then qkl FZ.CB (by omega) else qji FZ.FB2 (by omega) else qla FZ.T1P (by omega) else qkc FZ.FB1 (by omega) else qka FZ.T1P (by omega))
  (fun _ => if _:k+1≤b+k then if _:3*k+3≤((d-(k+1))+k) then qfa FZ.S3a (by omega) else qfa FZ.FA (by omega) else if _:k+1≤((c)+k) then if _:(a)+1≤(b+k) then if _:k+1≤((a)+k) then if _:((c)+k)+1≤(b+k)+k then if _:d≤a+3*k+1 then if _:a≤c+0 then qjf FZ.CB (by omega) else qlq FZ.CB (by omega) else if _:((d-(k+1))-(k+1))+1≤(b+k)+k then qjf FZ.CB (by omega) else qkc FZ.FB2 (by omega) else qji FZ.FB1 (by omega) else qja FZ.T1P (by omega) else qla FZ.FB1 (by omega) else qla FZ.T1P (by omega))
  (fun _ => if _:k+1≤c+k then if _:3*k+3≤((d-(k+1))+k) then qia FZ.S3a (by omega) else qia FZ.FA (by omega) else if _:k+1≤((b)+k) then if _:(a)+1≤(c+k) then if _:k+1≤((a)+k) then if _:a≤b+1 then if _:(b)+1≤(c+k) then if _:((d-(k+1))-(k+1))+1≤(c+k)+k then qje FZ.CB (by omega) else qla FZ.FB2 (by omega) else qji FZ.FB1 (by omega) else if _:((d-(k+1))-(k+1))+1≤(c+k)+k then qkk FZ.CB (by omega) else qla FZ.FB2 (by omega) else qja FZ.T1P (by omega) else qkc FZ.FB1 (by omega) else qka FZ.T1P (by omega))

set_option maxHeartbeats 4000000 in
theorem tS3b (hk : HZ k) (a b c d : ℕ) (h : S3b k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:3*k+3≤((d-(k+1))+k) then qca FZ.S3a (by omega) else qca FZ.FA (by omega))
  (fun _ => if _:3*k+3≤((d-(k+1))+k) then qfa FZ.S3a (by omega) else qfa FZ.FA (by omega))
  (fun _ => if _:3*k+3≤((d-(k+1))+k) then qia FZ.S3a (by omega) else qia FZ.FA (by omega))

set_option maxHeartbeats 4000000 in
theorem tS4 (hk : HZ k) (a b c d : ℕ) (h : S4 k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:4*k+4≤((d-(k+1))+k) then qca FZ.S4 (by omega) else qca FZ.S3b (by omega))
  (fun _ => if _:4*k+4≤((d-(k+1))+k) then qfa FZ.S4 (by omega) else qfa FZ.S3b (by omega))
  (fun _ => if _:4*k+4≤((d-(k+1))+k) then qia FZ.S4 (by omega) else qia FZ.S3b (by omega))

set_option maxHeartbeats 4000000 in
theorem tSPINE (hk : HZ k) (a b c d : ℕ) (h : SPINE k a b c d) : St k (FZ k) a b c d :=
  close12 k (FZ k) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:4*k+4≤((d-(k+1))-(k+1)) then qka FZ.S4 (by omega) else if _:((d-(k+1))-(k+1))≤4*k+2 then qka FZ.S3a (by omega) else qka FZ.S3b (by omega))
  (fun _ => if _:4*k+4≤((d-(k+1))-(k+1)) then qja FZ.S4 (by omega) else if _:((d-(k+1))-(k+1))≤4*k+2 then qja FZ.S3a (by omega) else qja FZ.S3b (by omega))
  (fun _ => if _:k+1≤c+k then qia FZ.SPINE (by omega) else qja FZ.S3a (by omega))

theorem clZ (hk : HZ k) (a b c d : ℕ) (h : FZ k a b c d) : St k (FZ k) a b c d :=
  match h with
  | .R2 _ _ _ _ h => tR2 hk _ _ _ _ h
  | .T1P _ _ _ _ h => tT1P hk _ _ _ _ h
  | .FB2 _ _ _ _ h => tFB2 hk _ _ _ _ h
  | .FB1 _ _ _ _ h => tFB1 hk _ _ _ _ h
  | .FA _ _ _ _ h => tFA hk _ _ _ _ h
  | .CB _ _ _ _ h => tCB hk _ _ _ _ h
  | .F3 _ _ _ _ h => tF3 hk _ _ _ _ h
  | .S3a _ _ _ _ h => tS3a hk _ _ _ _ h
  | .S3b _ _ _ _ h => tS3b hk _ _ _ _ h
  | .S4 _ _ _ _ h => tS4 hk _ _ _ _ h
  | .SPINE _ _ _ _ h => tSPINE hk _ _ _ _ h

theorem wZ (hk : HZ k) (a b c d m : ℕ) (hs : a + b + c + d = m) (h : FZ k a b c d) :
    ∃ x : Position, (∑ i, x i) = m ∧ nextWins k x = false :=
  ⟨![a, b, c, d], by rw [sum4]; exact hs, loses_tuple k (FZ k) (clZ hk) a b c d h⟩

/-- Every total up to 8k+3 has a position lost by the player to move (odd k ≥ 3). -/
theorem upto (hk : HZ k) (m : ℕ) (hm : m ≤ 8 * k + 3) :
    ∃ x : Position, (∑ i, x i) = m ∧ nextWins k x = false := by
  rcases Nat.even_or_odd m with he | ho
  · exact even_case k m he
  obtain ⟨r, rfl⟩ := ho
  by_cases h1 : 2 * r + 1 ≤ k
  · exact wZ hk 0 0 0 (2 * r + 1) _ (by omega) (FZ.R2 _ _ _ _ (by omega))
  by_cases h2 : 2 * r + 1 ≤ 2 * k
  · exact wZ hk 0 0 k (2 * r + 1 - k) _ (by omega) (FZ.R2 _ _ _ _ (by omega))
  by_cases h3 : 2 * r + 1 ≤ 3 * k
  · exact wZ hk 0 k k (2 * r + 1 - 2 * k) _ (by omega) (FZ.R2 _ _ _ _ (by omega))
  by_cases h4 : 2 * r + 1 ≤ 4 * k
  · exact wZ hk k k k (2 * r + 1 - 3 * k) _ (by omega) (FZ.R2 _ _ _ _ (by omega))
  by_cases h4b : 2 * r + 1 ≤ 4 * k + 2
  · exact wZ hk 0 0 (2 * r + 1 - 3 * k - 2) (3 * k + 2) _ (by omega) (FZ.FA _ _ _ _ (by omega))
  by_cases h5 : 2 * r + 1 ≤ 5 * k + 2
  · exact wZ hk 0 k (2 * r + 1 - 4 * k - 2) (3 * k + 2) _ (by omega) (FZ.FA _ _ _ _ (by omega))
  by_cases h6 : 2 * r + 1 ≤ 6 * k + 2
  · exact wZ hk k k (2 * r + 1 - 5 * k - 2) (3 * k + 2) _ (by omega) (FZ.FA _ _ _ _ (by omega))
  by_cases h7 : 2 * r + 1 ≤ 7 * k + 2
  · exact wZ hk k k k (2 * r + 1 - 3 * k) _ (by omega) (FZ.F3 _ _ _ _ (by omega))
  by_cases h8 : 2 * r + 1 ≤ 8 * k + 1
  · exact wZ hk k k k (2 * r + 1 - 3 * k) _ (by omega) (FZ.S4 _ _ _ _ (by omega))
  · exact wZ hk 0 0 k (7 * k + 3) _ (by omega) (FZ.SPINE _ _ _ _ (by omega))

abbrev HT (k : ℕ) : Prop := 1 ≤ k

abbrev TA (k a b c d : ℕ) : Prop := a≤k ∧ b≤k ∧ c≤k ∧ (a+b+c+d)%2=1 ∧ 8*k+7≤a+b+c+d
abbrev TB (k a b c d : ℕ) : Prop := k+1≤a ∧ a≤2*k+1 ∧ b≤k ∧ c≤k ∧ (a+b+c+d)%2=1 ∧ 8*k+7≤a+b+c+d
abbrev BA (k a b c d : ℕ) : Prop := a≤b ∧ b≤c ∧ c≤k ∧ a+b+c+d=8*k+5
abbrev BB (k a b c d : ℕ) : Prop := a≤b ∧ b≤k ∧ k+1≤c ∧ c≤2*k+1 ∧ a+b+c+d=8*k+5

set_option maxHeartbeats 4000000 in
theorem tTA (iBA : Inj (BA k) G) (iBB : Inj (BB k) G) (iTA : Inj (TA k) G) (iTB : Inj (TB k) G) (hk : HT k) (a b c d : ℕ) (h : TA k a b c d) : St k (G) a b c d :=
  close12 k (G) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:a≤1 then if _:8*k+7≤((a+k)+k)+(c)+(b)+((d-(k+1))-(k+1)) then qja iTB (by omega) else if _:(b)≤(c) then qji iBB (by omega) else qjo iBB (by omega) else if _:8*k+7≤((a+k)-(k+1))+(c)+(b)+((d-(k+1))+k) then qca iTA (by omega) else if _:k+1≤((c)+k) then if _:b≤1 then qbg iBB (by omega) else if _:(b)≤(c) then if _:((a+k)-(k+1))≤(b) then qac iBB (by omega) else qbg iBB (by omega) else if _:((a+k)-(k+1))≤(c) then qac iBB (by omega) else qam iBB (by omega) else qli iBB (by omega))
  (fun _ => if _:b≤1 then if _:8*k+7≤((b+k)+k)+(a)+(c)+((d-(k+1))-(k+1)) then qkg iTB (by omega) else if _:(c)≤(a) then qkm iBB (by omega) else qkc iBB (by omega) else if _:8*k+7≤(a)+((b+k)-(k+1))+(c)+((d-(k+1))+k) then qfa iTA (by omega) else if _:k+1≤((a)+k) then if _:c≤1 then qdo iBB (by omega) else if _:(a)≤((b+k)-(k+1)) then qea iBB (by omega) else qeg iBB (by omega) else qjm iBB (by omega))
  (fun _ => if _:c≤1 then if _:8*k+7≤((c+k)+k)+(a)+(b)+((d-(k+1))-(k+1)) then qlm iTB (by omega) else if _:(b)≤(a) then qlg iBB (by omega) else qla iBB (by omega) else if _:8*k+7≤(a)+((c+k)-(k+1))+(b)+((d-(k+1))+k) then qia iTA (by omega) else if _:k+1≤((b)+k) then if _:a≤1 then qhc iBB (by omega) else if _:(b)≤((c+k)-(k+1)) then qgi iBB (by omega) else qgo iBB (by omega) else qka iBB (by omega))

set_option maxHeartbeats 4000000 in
theorem tTB (iBA : Inj (BA k) G) (iBB : Inj (BB k) G) (iTA : Inj (TA k) G) (iTB : Inj (TB k) G) (hk : HT k) (a b c d : ℕ) (h : TB k a b c d) : St k (G) a b c d :=
  close12 k (G) a b c d
  (fun _ => if _:b≤1 then if _:8*k+7≤((b+k)+k)+(a-(k+1))+(c)+((d)-(k+1)) then qkg iTB (by omega) else if _:(c)≤(a-(k+1)) then qkm iBB (by omega) else qkc iBB (by omega) else if _:8*k+7≤(a-(k+1))+((b+k)-(k+1))+(c)+((d)+k) then qfa iTA (by omega) else if _:k+1≤((c)+k) then if _:(a-(k+1))≤((b+k)-(k+1)) then qea iBB (by omega) else qeg iBB (by omega) else qlc iBB (by omega))
  (fun _ => if _:c≤1 then if _:8*k+7≤((c+k)+k)+(a-(k+1))+(b)+((d)-(k+1)) then qlm iTB (by omega) else if _:(b)≤(a-(k+1)) then qlg iBB (by omega) else qla iBB (by omega) else if _:8*k+7≤(a-(k+1))+((c+k)-(k+1))+(b)+((d)+k) then qia iTA (by omega) else if _:k+1≤((b)+k) then if _:(a-(k+1))≤((c+k)-(k+1)) then qhc iBB (by omega) else qhm iBB (by omega) else qka iBB (by omega))
  (fun _ => if _:b≤0 then if _:8*k+7≤((b)+k)+(a-(k+1))+(c)+((d+k)-(k+1)) then qka iTA (by omega) else if _:k+1≤((a-(k+1))+k) then qji iBB (by omega) else qji iBA (by omega) else if _:8*k+7≤((b)+k)+(a-(k+1))+(c)+((d+k)-(k+1)) then qkg iTB (by omega) else if _:(a-(k+1))≤(c) then qkc iBB (by omega) else qkm iBB (by omega))
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:k+1≤((a+k)-(k+1)) then if _:8*k+7≤((a+k)-(k+1))+(c)+(b)+((d-(k+1))+k) then qca iTB (by omega) else if _:(b)≤(c) then qci iBB (by omega) else qco iBB (by omega) else if _:8*k+7≤((a+k)-(k+1))+(c)+(b)+((d-(k+1))+k) then qca iTA (by omega) else if _:(b)≤(c) then qci iBA (by omega) else qam iBB (by omega))
  (fun _ => if _:b≤1 then if _:8*k+7≤((b+k)+k)+((a)-(k+1))+(c)+(d-(k+1)) then qag iTB (by omega) else if _:(c)≤((a)-(k+1)) then qam iBB (by omega) else qac iBB (by omega) else if _:8*k+7≤(b+k)+(c)+((a)-(k+1))+((d-(k+1))+k) then qcg iTB (by omega) else if _:((a)-(k+1))≤(c) then qcc iBB (by omega) else qcm iBB (by omega))
  (fun _ => if _:c≤1 then if _:8*k+7≤((c+k)+k)+((a)-(k+1))+(b)+(d-(k+1)) then qbm iTB (by omega) else if _:(b)≤((a)-(k+1)) then qbg iBB (by omega) else qba iBB (by omega) else if _:8*k+7≤(a)+(b)+((c+k)-(k+1))+((d-(k+1))+k) then qcm iTB (by omega) else if _:b≤1 then qii iBB (by omega) else if _:(b)≤((a)-(k+1)) then qcg iBB (by omega) else qca iBB (by omega))

abbrev TC (k a b c d : ℕ) : Prop := a≤k ∧ b≤k ∧ c≤k ∧ (a+b+c+d)%2=1 ∧ 8*k+9≤a+b+c+d
abbrev TD (k a b c d : ℕ) : Prop := k+1≤a ∧ a≤2*k+1 ∧ b≤k ∧ c≤k ∧ (a+b+c+d)%2=1 ∧ 8*k+9≤a+b+c+d
abbrev BC (k a b c d : ℕ) : Prop := a≤b ∧ b≤c ∧ c≤k ∧ a+b+c+d=8*k+7
abbrev BD (k a b c d : ℕ) : Prop := a≤b ∧ b≤k ∧ k+1≤c ∧ c≤2*k+1 ∧ a+b+c+d=8*k+7

set_option maxHeartbeats 4000000 in
theorem tTC (iBA : Inj (BC k) G) (iBB : Inj (BD k) G) (iTA : Inj (TC k) G) (iTB : Inj (TD k) G) (hk : HT k) (a b c d : ℕ) (h : TC k a b c d) : St k (G) a b c d :=
  close12 k (G) a b c d
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:k+1≤a+k then if _:8*k+9≤(c)+(b)+((a+k)-(k+1))+((d-(k+1))+k) then qca iTA (by omega) else if _:k+1≤((b)+k) then if _:(c)≤((a+k)-(k+1)) then qam iBB (by omega) else qac iBB (by omega) else qko iBB (by omega) else if _:8*k+9≤((a+k)+k)+(c)+(b)+((d-(k+1))-(k+1)) then qja iTB (by omega) else if _:k+1≤((b)+k) then qkm iBB (by omega) else qji iBB (by omega))
  (fun _ => if _:k+1≤b+k then if _:8*k+9≤(c)+(a)+((b+k)-(k+1))+((d-(k+1))+k) then qfa iTA (by omega) else if _:k+1≤((c)+k) then if _:b≤a+0 then qeg iBB (by omega) else qea iBB (by omega) else qlc iBB (by omega) else if _:8*k+9≤((b+k)+k)+(a)+(c)+((d-(k+1))-(k+1)) then qkg iTB (by omega) else if _:(a)≤(c) then qkc iBB (by omega) else qjo iBB (by omega))
  (fun _ => if _:k+1≤c+k then if _:8*k+9≤(a)+((c+k)-(k+1))+(b)+((d-(k+1))+k) then qia iTA (by omega) else if _:k+1≤((b)+k) then if _:(a)≤((c+k)-(k+1)) then qhc iBB (by omega) else qhm iBB (by omega) else qka iBB (by omega) else if _:8*k+9≤((c+k)+k)+(a)+(b)+((d-(k+1))-(k+1)) then qlm iTB (by omega) else if _:k+1≤((b)+k) then qkc iBB (by omega) else qka iBA (by omega))

set_option maxHeartbeats 4000000 in
theorem tTD (iBA : Inj (BC k) G) (iBB : Inj (BD k) G) (iTA : Inj (TC k) G) (iTB : Inj (TD k) G) (hk : HT k) (a b c d : ℕ) (h : TD k a b c d) : St k (G) a b c d :=
  close12 k (G) a b c d
  (fun _ => if _:b≤1 then if _:8*k+9≤((b+k)+k)+(a-(k+1))+(c)+((d)-(k+1)) then qkg iTB (by omega) else if _:(c)≤(a-(k+1)) then qkm iBB (by omega) else qkc iBB (by omega) else if _:8*k+9≤(a-(k+1))+((b+k)-(k+1))+(c)+((d)+k) then qfa iTA (by omega) else if _:((b+k)-(k+1))≤(c) then if _:a≤b+2 then qea iBB (by omega) else if _:(c)≤(a-(k+1)) then qdi iBB (by omega) else if _:k+1≤((a-(k+1))+k) then qdi iBB (by omega) else qdi iBA (by omega) else if _:k+1≤((a-(k+1))+k) then qdo iBB (by omega) else qdo iBA (by omega))
  (fun _ => if _:c≤1 then if _:8*k+9≤((c+k)+k)+(a-(k+1))+(b)+((d)-(k+1)) then qlm iTB (by omega) else if _:(a-(k+1))≤(b) then qla iBB (by omega) else qlg iBB (by omega) else if _:8*k+9≤((c+k)-(k+1))+(a-(k+1))+(b)+((d)+k) then qia iTA (by omega) else if _:k+1≤((a-(k+1))+k) then if _:((c+k)-(k+1))≤(b) then qgo iBB (by omega) else qgi iBB (by omega) else qjg iBB (by omega))
  (fun _ => if _:a≤1*k+1 then if _:8*k+9≤((a-(k+1))+k)+(c)+(b)+((d+k)-(k+1)) then qja iTA (by omega) else if _:k+1≤((b)+k) then qkc iBB (by omega) else qji iBA (by omega) else if _:8*k+9≤((a-(k+1))+k)+(c)+(b)+((d+k)-(k+1)) then qja iTB (by omega) else if _:(c)≤(b) then qjo iBB (by omega) else qji iBB (by omega))
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => by omega)
  (fun _ => if _:k+1≤((a+k)-(k+1)) then if _:8*k+9≤((a+k)-(k+1))+(b)+(c)+((d-(k+1))+k) then qca iTB (by omega) else if _:(c)≤(b) then qco iBB (by omega) else qci iBB (by omega) else if _:8*k+9≤(c)+(b)+((a+k)-(k+1))+((d-(k+1))+k) then qca iTA (by omega) else if _:k+1≤((b)+k) then qam iBB (by omega) else qam iBA (by omega))
  (fun _ => if _:b≤1 then if _:8*k+9≤((b+k)+k)+((a)-(k+1))+(c)+(d-(k+1)) then qag iTB (by omega) else if _:(c)≤((a)-(k+1)) then qam iBB (by omega) else qac iBB (by omega) else if _:8*k+9≤(b+k)+((a)-(k+1))+(c)+((d-(k+1))+k) then qcg iTB (by omega) else if _:((a)-(k+1))≤(c) then qcc iBB (by omega) else qcm iBB (by omega))
  (fun _ => if _:c≤1 then if _:8*k+9≤((c+k)+k)+((a)-(k+1))+(b)+(d-(k+1)) then qbm iTB (by omega) else if _:((a)-(k+1))≤(b) then qba iBB (by omega) else qbg iBB (by omega) else if _:8*k+9≤(a)+(b)+((c+k)-(k+1))+((d-(k+1))+k) then qcm iTB (by omega) else if _:((c+k)-(k+1))≤(b) then qio iBB (by omega) else qii iBB (by omega))

def f4 (x : ℕ) : Fin 4 := ⟨x % 4, Nat.mod_lt _ (by decide)⟩

def pm (n : ℕ) : Equiv.Perm (Fin 4) :=
  [sa, sb, sc, sd, se, sf, sg, sh, si, sj, sk, sl, sm, sn, so, sp, sq, sr, ss, st, su, sv, sw, sx].getD n sa

/-- A finite list of positions, as a family of tuples. -/
abbrev FC (L : ℕ) (P : ℕ → Position) : Q := fun a b c d =>
  ∃ n, n < L ∧ a = P n 0 ∧ b = P n 1 ∧ c = P n 2 ∧ d = P n 3

/-- One reply hint `h` (reply move, permutation, index of the target) answers the move `i → j` from `x`. -/
abbrev ok1 (k L : ℕ) (P : ℕ → Position) (x : Position) (i j : Fin 4) (h : ℕ) : Prop :=
  k + 1 ≤ x i →
    f4 h ≠ f4 (h / 4) ∧ k + 1 ≤ move k x i j (f4 h) ∧ h / 512 < L ∧
    move k (move k x i j) (f4 h) (f4 (h / 4)) (pm (h / 16 % 32) 0) = P (h / 512) 0 ∧
    move k (move k x i j) (f4 h) (f4 (h / 4)) (pm (h / 16 % 32) 1) = P (h / 512) 1 ∧
    move k (move k x i j) (f4 h) (f4 (h / 4)) (pm (h / 16 % 32) 2) = P (h / 512) 2 ∧
    move k (move k x i j) (f4 h) (f4 (h / 4)) (pm (h / 16 % 32) 3) = P (h / 512) 3

abbrev okn (k L : ℕ) (P : ℕ → Position) (H : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  ok1 k L P (P n) 0 1 (H n 0) ∧ ok1 k L P (P n) 0 2 (H n 1) ∧ ok1 k L P (P n) 0 3 (H n 2) ∧
  ok1 k L P (P n) 1 0 (H n 3) ∧ ok1 k L P (P n) 1 2 (H n 4) ∧ ok1 k L P (P n) 1 3 (H n 5) ∧
  ok1 k L P (P n) 2 0 (H n 6) ∧ ok1 k L P (P n) 2 1 (H n 7) ∧ ok1 k L P (P n) 2 3 (H n 8) ∧
  ok1 k L P (P n) 3 0 (H n 9) ∧ ok1 k L P (P n) 3 1 (H n 10) ∧ ok1 k L P (P n) 3 2 (H n 11)

theorem cert_St (k L : ℕ) (P : ℕ → Position) (H : ℕ → ℕ → ℕ) (hc : ∀ n, n < L → okn k L P H n)
    (a b c d : ℕ) (h : FC L P a b c d) : St k (FC L P) a b c d := by
  obtain ⟨n, hn, rfl, rfl, rfl, rfl⟩ := h
  intro i j hij hle
  rw [← eta4 (P n)] at hle ⊢
  obtain ⟨h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32⟩ := hc n hn
  have key : ∀ hh : ℕ, ok1 k L P (P n) i j hh → R k (FC L P) (move k (P n) i j) := by
    intro hh hok
    obtain ⟨h1, h2, h3, y0, y1, y2, y3⟩ := hok hle
    exact ⟨f4 hh, f4 (hh / 4), h1, h2, pm (hh / 16 % 32), hh / 512, h3, y0, y1, y2, y3⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key _ h01
  · exact key _ h02
  · exact key _ h03
  · exact key _ h10
  · exact absurd rfl hij
  · exact key _ h12
  · exact key _ h13
  · exact key _ h20
  · exact key _ h21
  · exact absurd rfl hij
  · exact key _ h23
  · exact key _ h30
  · exact key _ h31
  · exact key _ h32
  · exact absurd rfl hij

/-- A statement checked on a block of indices holds at every index of the block. -/
theorem okStepN (P : ℕ → Prop) (lo m : ℕ) (h : ∀ c, c < m → P (lo + c)) (n : ℕ) (h1 : lo ≤ n) (h2 : n < lo + m) :
    P n := by
  have e := h (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at e

structure Lin where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  ck : Int
  cn : Int

namespace Lin

def ev (L : Lin) (x : Fin 4 → Int) (K : Int) : Int :=
  L.c0 * x 0 + L.c1 * x 1 + L.c2 * x 2 + L.c3 * x 3 + L.ck * K + L.cn

def add (L M : Lin) : Lin :=
  ⟨L.c0 + M.c0, L.c1 + M.c1, L.c2 + M.c2, L.c3 + M.c3, L.ck + M.ck, L.cn + M.cn⟩
def sub (L M : Lin) : Lin :=
  ⟨L.c0 - M.c0, L.c1 - M.c1, L.c2 - M.c2, L.c3 - M.c3, L.ck - M.ck, L.cn - M.cn⟩
def smul (t : Int) (L : Lin) : Lin := ⟨t * L.c0, t * L.c1, t * L.c2, t * L.c3, t * L.ck, t * L.cn⟩
def zero : Lin := ⟨0, 0, 0, 0, 0, 0⟩
def neg1 (L : Lin) : Lin := ⟨-L.c0, -L.c1, -L.c2, -L.c3, -L.ck, 1 - L.cn⟩
def inc (L : Lin) : Lin := ⟨L.c0, L.c1, L.c2, L.c3, L.ck, L.cn + 1⟩
def cst (K N : Int) : Lin := ⟨0, 0, 0, 0, K, N⟩
def divc (L : Lin) (g : Int) : Lin := ⟨L.c0 / g, L.c1 / g, L.c2 / g, L.c3 / g, L.ck / g, -((-L.cn) / g)⟩

def dom (G H : Lin) : Bool :=
  decide (G.c0 ≤ H.c0) && decide (G.c1 ≤ H.c1) && decide (G.c2 ≤ H.c2) && decide (G.c3 ≤ H.c3) &&
    decide (G.ck ≤ H.ck) && decide (G.cn ≤ H.cn)
def posit (H : Lin) : Bool :=
  decide (0 ≤ H.c0) && decide (0 ≤ H.c1) && decide (0 ≤ H.c2) && decide (0 ≤ H.c3) &&
    decide (0 ≤ H.ck) && decide (1 ≤ H.cn)
def evn (L : Lin) : Bool :=
  decide (L.c0 % 2 = 0) && decide (L.c1 % 2 = 0) && decide (L.c2 % 2 = 0) && decide (L.c3 % 2 = 0) &&
    decide (L.ck % 2 = 0) && decide (L.cn % 2 = 0)
def dvg (L : Lin) (g : Int) : Bool :=
  decide (L.c0 % g = 0) && decide (L.c1 % g = 0) && decide (L.c2 % g = 0) && decide (L.c3 % g = 0) &&
    decide (L.ck % g = 0)
def isz (L : Lin) : Bool :=
  decide (L.c0 = 0) && decide (L.c1 = 0) && decide (L.c2 = 0) && decide (L.c3 = 0) &&
    decide (L.ck = 0) && decide (L.cn = 0)

def comb (H : List Lin) (c : List Nat) : Lin := c.foldr (fun i acc => add (H.getD i zero) acc) zero

def subst (L : Lin) (y : Fin 4 → Lin) : Lin :=
  add (smul L.c0 (y 0)) (add (smul L.c1 (y 1)) (add (smul L.c2 (y 2)) (add (smul L.c3 (y 3)) (cst L.ck L.cn))))

def U : Fin 4 → Lin := ![⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩]

def mvL (s : Fin 4 → Lin) (i j : Fin 4) : Fin 4 → Lin := fun v =>
  if v = i then add (s v) (cst (-1) (-1)) else if v = j then add (s v) (cst 1 0) else s v

end Lin

open Lin

inductive Nd where
  | ill : Nd
  | spl : Nat → Nd → Nd → Nd
  | spe : Nat → Nd → Nd → Nd
  | drv : List Nat → Nat → Nd → Nd
  | odd : List Nat → List Nat → Nd → Nd
  | eqz : List Nat → List Nat → Nd → Nd
  | par : List Nat → Nd → Nd
  | rep : Nat → Nat → Nat → Nat → Nd

structure Tab where
  pool : List Lin
  epool : List Lin
  cls : List (List Lin × List Lin)
  ble : List Lin
  bev : List Lin

def Tab.cl (T : Tab) (t : Nat) : List Lin × List Lin := T.cls.getD t ([], [])

def repOK (T : Tab) (i j : Fin 4) (p q σ t : Nat) (HL HE : List Lin) : Bool :=
  decide (f4 p ≠ f4 q) && decide (t < T.cls.length) &&
    (HL.any (dom (sub (cst 1 1) (mvL U i j (f4 p)))) &&
      ((T.cl t).1.all fun L => HL.any (dom (subst L fun n => mvL (mvL U i j) (f4 p) (f4 q) (pm σ n)))) &&
      ((T.cl t).2.all fun E => HE.any fun H => evn (sub (subst E fun n => mvL (mvL U i j) (f4 p) (f4 q) (pm σ n)) H)))

def chk (T : Tab) (i j : Fin 4) : Nd → List Lin → List Lin → Bool
  | .ill, HL, _ => HL.any posit
  | .spl A y n, HL, HE => chk T i j y (T.pool.getD A zero :: HL) HE && chk T i j n (neg1 (T.pool.getD A zero) :: HL) HE
  | .spe A y n, HL, HE => chk T i j y HL (T.epool.getD A zero :: HE) && chk T i j n HL (inc (T.epool.getD A zero) :: HE)
  | .drv c g t, HL, HE => decide (1 ≤ g) && dvg (comb HL c) g && chk T i j t (divc (comb HL c) g :: HL) HE
  | .odd c s t, HL, HE => evn (sub (sub (comb HL c) (comb HE s)) (cst 0 1)) && chk T i j t (inc (comb HL c) :: HL) HE
  | .eqz c1 c2 t, HL, HE => isz (add (comb HL c1) (comb HL c2)) && chk T i j t HL (comb HL c1 :: HE)
  | .par s t, HL, HE => chk T i j t HL (comb HE s :: HE)
  | .rep p q σ t, HL, HE => repOK T i j p q σ t HL HE

def initL (T : Tab) (ci : Nat) (i : Fin 4) : List Lin := sub (cst 1 1) (U i) :: ((T.cl ci).1 ++ T.ble)
def initE (T : Tab) (ci : Nat) : List Lin := (T.cl ci).2 ++ T.bev

/-- The tuple satisfies clause `t` of the table. -/
abbrev Holds (T : Tab) (t : Nat) (x : Fin 4 → Int) (K : Int) : Prop :=
  (∀ L ∈ (T.cl t).1, ev L x K ≤ 0) ∧ (∀ E ∈ (T.cl t).2, (2 : Int) ∣ ev E x K)

abbrev Fam (T : Tab) (k : Nat) : Q := fun a b c d =>
  ∃ t, t < T.cls.length ∧ Holds T t (fun v => ((![a, b, c, d] : Position) v : Int)) k

/-! Soundness -/

section Sound
variable {x : Fin 4 → Int} {K : Int}

@[simp] lemma ev_add (L M : Lin) : ev (add L M) x K = ev L x K + ev M x K := by
  simp only [ev, add]; ring
@[simp] lemma ev_sub (L M : Lin) : ev (sub L M) x K = ev L x K - ev M x K := by
  simp only [ev, sub]; ring
@[simp] lemma ev_smul (t : Int) (L : Lin) : ev (smul t L) x K = t * ev L x K := by
  simp only [ev, smul]; ring
@[simp] lemma ev_zero : ev zero x K = 0 := by simp [ev, zero]
@[simp] lemma ev_neg1 (L : Lin) : ev (neg1 L) x K = 1 - ev L x K := by
  simp only [ev, neg1]; ring
@[simp] lemma ev_inc (L : Lin) : ev (inc L) x K = ev L x K + 1 := by
  simp only [ev, inc]; ring
@[simp] lemma ev_cst (A N : Int) : ev (cst A N) x K = A * K + N := by
  simp [ev, cst]

lemma ev_subst (L : Lin) (y : Fin 4 → Lin) :
    ev (subst L y) x K = ev L (fun n => ev (y n) x K) K := by
  simp only [subst, ev_add, ev_smul, ev_cst]; simp only [ev]; ring

lemma ev_U (v : Fin 4) : ev (U v) x K = x v := by
  fin_cases v <;> simp [U, ev]

lemma getD_mem (H : List Lin) (i : Nat) : H.getD i zero ∈ H ∨ H.getD i zero = zero := by
  induction H generalizing i with
  | nil => right; simp
  | cons h t ih =>
    cases i with
    | zero => left; simp
    | succ i =>
      rw [List.getD_cons_succ]
      rcases ih i with h1 | h1
      · left; exact List.mem_cons_of_mem _ h1
      · right; exact h1

lemma comb_le (H : List Lin) (hH : ∀ L ∈ H, ev L x K ≤ 0) (c : List Nat) : ev (comb H c) x K ≤ 0 := by
  induction c with
  | nil => simp [comb]
  | cons i c ih =>
    have e : comb H (i :: c) = add (H.getD i zero) (comb H c) := rfl
    rw [e, ev_add]
    have : ev (H.getD i zero) x K ≤ 0 := by
      rcases getD_mem H i with h | h
      · exact hH _ h
      · rw [h, ev_zero]
    exact Int.add_nonpos this ih

lemma comb_dvd (H : List Lin) (hH : ∀ L ∈ H, (2 : Int) ∣ ev L x K) (c : List Nat) :
    (2 : Int) ∣ ev (comb H c) x K := by
  induction c with
  | nil => simp [comb]
  | cons i c ih =>
    have e : comb H (i :: c) = add (H.getD i zero) (comb H c) := rfl
    rw [e, ev_add]
    have : (2 : Int) ∣ ev (H.getD i zero) x K := by
      rcases getD_mem H i with h | h
      · exact hH _ h
      · rw [h, ev_zero]; exact dvd_zero 2
    exact dvd_add this ih

lemma dom_le (hx : ∀ v, 0 ≤ x v) (hK : 0 ≤ K) (G H : Lin) (h : dom G H = true) :
    ev G x K ≤ ev H x K := by
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e0 := mul_le_mul_of_nonneg_right h0 (hx 0)
  have e1 := mul_le_mul_of_nonneg_right h1 (hx 1)
  have e2 := mul_le_mul_of_nonneg_right h2 (hx 2)
  have e3 := mul_le_mul_of_nonneg_right h3 (hx 3)
  have e4 := mul_le_mul_of_nonneg_right h4 hK
  simp only [ev]; linarith

lemma posit_pos (hx : ∀ v, 0 ≤ x v) (hK : 0 ≤ K) (H : Lin) (h : posit H = true) :
    1 ≤ ev H x K := by
  simp only [posit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e0 := mul_nonneg h0 (hx 0)
  have e1 := mul_nonneg h1 (hx 1)
  have e2 := mul_nonneg h2 (hx 2)
  have e3 := mul_nonneg h3 (hx 3)
  have e4 := mul_nonneg h4 hK
  simp only [ev]; linarith

lemma evn_dvd (L : Lin) (h : evn L = true) : (2 : Int) ∣ ev L x K := by
  simp only [evn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [ev]
  have d0 := Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h0) (x 0)
  have d1 := Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h1) (x 1)
  have d2 := Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h2) (x 2)
  have d3 := Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h3) (x 3)
  have d4 := Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h4) K
  have d5 := Int.dvd_of_emod_eq_zero h5
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add d0 d1) d2) d3) d4) d5

lemma isz_ev (L : Lin) (h : isz L = true) : ev L x K = 0 := by
  simp only [isz, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp [ev, h0, h1, h2, h3, h4, h5]

lemma divc_le (D : Lin) (g : Nat) (hg : 1 ≤ g) (hd : dvg D g = true) (hD : ev D x K ≤ 0) :
    ev (divc D g) x K ≤ 0 := by
  simp only [dvg, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hd
  have g0 : (0 : Int) < g := by omega
  have q0 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h0)
  have q1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)
  have q2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
  have q3 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h3)
  have q4 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h4)
  have e1 : ev D x K = (g : Int) * (D.c0 / g * x 0 + D.c1 / g * x 1 + D.c2 / g * x 2 + D.c3 / g * x 3 +
      D.ck / g * K) + D.cn := by
    calc ev D x K = (g : Int) * (D.c0 / g) * x 0 + (g : Int) * (D.c1 / g) * x 1 + (g : Int) * (D.c2 / g) * x 2 +
          (g : Int) * (D.c3 / g) * x 3 + (g : Int) * (D.ck / g) * K + D.cn := by
            rw [q0, q1, q2, q3, q4]; rfl
      _ = _ := by ring
  have e2 : ev (divc D g) x K = (D.c0 / g * x 0 + D.c1 / g * x 1 + D.c2 / g * x 2 + D.c3 / g * x 3 +
      D.ck / g * K) + -((-D.cn) / g) := rfl
  generalize (D.c0 / g * x 0 + D.c1 / g * x 1 + D.c2 / g * x 2 + D.c3 / g * x 3 + D.ck / g * K) = V at e1 e2
  have h3 : V * g ≤ -D.cn := by rw [e1] at hD; rw [mul_comm]; linarith
  have h4 : V ≤ (-D.cn) / g := Int.le_ediv_of_mul_le g0 h3
  rw [e2]; linarith

end Sound

section Rep

lemma ev_mvL (s : Fin 4 → Lin) (u : Position) (k : Nat) (x : Fin 4 → Int)
    (hs : ∀ v, ev (s v) x k = (u v : Int)) (i j : Fin 4) (hle : k + 1 ≤ u i) :
    ∀ v, ev (mvL s i j v) x k = (move k u i j v : Int) := by
  intro v
  simp only [mvL, move]
  split_ifs with h1 h2
  · subst h1; rw [ev_add, ev_cst, hs]; omega
  · rw [ev_add, ev_cst, hs]; push_cast; omega
  · exact hs v

lemma vec_fun (z : Position) (s : Equiv.Perm (Fin 4)) :
    (fun v => (((![z (s 0), z (s 1), z (s 2), z (s 3)] : Position) v : ℕ) : Int)) = fun n => (z (s n) : Int) := by
  funext v; fin_cases v <;> rfl

theorem chk_sound (T : Tab) (k : Nat) (w : Position) (i j : Fin 4) (hleg : k + 1 ≤ w i) (t : Nd) :
    ∀ HL HE, chk T i j t HL HE = true →
      (∀ H ∈ HL, ev H (fun v => (w v : Int)) k ≤ 0) → (∀ E ∈ HE, (2 : Int) ∣ ev E (fun v => (w v : Int)) k) →
      R k (Fam T k) (move k w i j) := by
  have hx : ∀ v, (0 : Int) ≤ (fun v => (w v : Int)) v := fun v => Int.natCast_nonneg _
  have hK : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg _
  induction t with
  | ill =>
    intro HL HE h hL _
    simp only [chk, List.any_eq_true] at h
    obtain ⟨H, hH, hp⟩ := h
    have := posit_pos hx hK H hp
    have := hL H hH
    omega
  | spl A y n ihy ihn =>
    intro HL HE h hL hE
    simp only [chk, Bool.and_eq_true] at h
    by_cases h0 : ev (T.pool.getD A zero) (fun v => (w v : Int)) k ≤ 0
    · refine ihy _ _ h.1 ?_ hE
      intro H hH; rcases List.mem_cons.mp hH with rfl | hH
      · exact h0
      · exact hL H hH
    · refine ihn _ _ h.2 ?_ hE
      intro H hH; rcases List.mem_cons.mp hH with rfl | hH
      · rw [ev_neg1]; omega
      · exact hL H hH
  | spe A y n ihy ihn =>
    intro HL HE h hL hE
    simp only [chk, Bool.and_eq_true] at h
    rcases Int.emod_two_eq_zero_or_one (ev (T.epool.getD A zero) (fun v => (w v : Int)) k) with h0 | h0
    · refine ihy _ _ h.1 hL ?_
      intro E hE'; rcases List.mem_cons.mp hE' with rfl | hE'
      · exact Int.dvd_of_emod_eq_zero h0
      · exact hE E hE'
    · refine ihn _ _ h.2 hL ?_
      intro E hE'; rcases List.mem_cons.mp hE' with rfl | hE'
      · rw [ev_inc]; omega
      · exact hE E hE'
  | drv c g t ih =>
    intro HL HE h hL hE
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hd⟩, ht⟩ := h
    refine ih _ _ ht ?_ hE
    intro H hH; rcases List.mem_cons.mp hH with rfl | hH
    · exact divc_le _ g hg hd (comb_le HL hL c)
    · exact hL H hH
  | odd c s t ih =>
    intro HL HE h hL hE
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨he, ht⟩ := h
    refine ih _ _ ht ?_ hE
    intro H hH; rcases List.mem_cons.mp hH with rfl | hH
    · have a1 := evn_dvd _ he (x := fun v => (w v : Int)) (K := k)
      have a2 := comb_dvd HE hE s
      have a3 := comb_le HL hL c
      simp only [ev_sub, ev_cst] at a1
      rw [ev_inc]; omega
    · exact hL H hH
  | eqz c1 c2 t ih =>
    intro HL HE h hL hE
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hz, ht⟩ := h
    refine ih _ _ ht hL ?_
    intro E hE'; rcases List.mem_cons.mp hE' with rfl | hE'
    · have a1 := isz_ev _ hz (x := fun v => (w v : Int)) (K := k)
      have a2 := comb_le HL hL c1
      have a3 := comb_le HL hL c2
      rw [ev_add] at a1
      have : ev (comb HL c1) (fun v => (w v : Int)) k = 0 := by omega
      rw [this]; exact dvd_zero 2
    · exact hE E hE'
  | par s t ih =>
    intro HL HE h hL hE
    simp only [chk] at h
    refine ih _ _ h hL ?_
    intro E hE'; rcases List.mem_cons.mp hE' with rfl | hE'
    · exact comb_dvd HE hE s
    · exact hE E hE'
  | rep p q σ tc =>
    intro HL HE h hL hE
    simp only [chk, repOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hpq, htc⟩, ⟨⟨H0, hH0, hd0⟩, hLs⟩, hEs⟩ := h
    have s1 := ev_mvL U w k (fun v => (w v : Int)) (fun v => ev_U v) i j hleg
    have l1 := dom_le hx hK _ _ hd0
    have l2 := hL H0 hH0
    rw [ev_sub, ev_cst, s1] at l1
    have hleg2 : k + 1 ≤ move k w i j (f4 p) := by omega
    have s2 := ev_mvL _ _ k (fun v => (w v : Int)) s1 (f4 p) (f4 q) hleg2
    refine ⟨f4 p, f4 q, hpq, hleg2, pm σ, tc, htc, ?_, ?_⟩
    · intro L hL'
      obtain ⟨H, hH, hd⟩ := hLs L hL'
      have m1 := dom_le hx hK _ _ hd
      have m2 := hL H hH
      rw [ev_subst] at m1
      rw [vec_fun]
      simp only [s2] at m1
      omega
    · intro E hE'
      obtain ⟨H, hH, hd⟩ := hEs E hE'
      have m1 := evn_dvd _ hd (x := fun v => (w v : Int)) (K := k)
      have m2 := hE H hH
      rw [ev_sub, ev_subst] at m1
      rw [vec_fun]
      simp only [s2] at m1
      omega

end Rep

theorem tab_St (T : Tab) (tr : Nat → Fin 4 → Fin 4 → Nd)
    (hT : ∀ ci, ci < T.cls.length → ∀ i j : Fin 4, i ≠ j → chk T i j (tr ci i j) (initL T ci i) (initE T ci) = true)
    (k : Nat)
    (hB : ∀ w : Position, (∀ L ∈ T.ble, ev L (fun v => (w v : Int)) k ≤ 0) ∧
      (∀ E ∈ T.bev, (2 : Int) ∣ ev E (fun v => (w v : Int)) k))
    (a b c d : Nat) (h : Fam T k a b c d) : St k (Fam T k) a b c d := by
  obtain ⟨ci, hci, hL, hE⟩ := h
  intro i j hij hle
  refine chk_sound T k ![a, b, c, d] i j hle (tr ci i j) _ _ (hT ci hci i j hij) ?_ ?_
  · intro H hH
    simp only [initL, List.mem_cons, List.mem_append] at hH
    rcases hH with rfl | hH | hH
    · simp only [ev_sub, ev_cst, ev_U]; omega
    · exact hL H hH
    · exact (hB _).1 H hH
  · intro E hE'
    simp only [initE, List.mem_append] at hE'
    rcases hE' with hE' | hE'
    · exact hE E hE'
    · exact (hB _).2 E hE'

/-! Decoder of the table data (6-bit digits, low first; a digit below 32 ends a number). The decoder is not
trusted: any tree it produces is checked by `chk`, whose soundness is proved above. -/

def rdv : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | f + 1, n => if n % 64 < 32 then (n % 64, n / 64) else
      (n % 64 - 32 + 32 * (rdv f (n / 64)).1, (rdv f (n / 64)).2)

def rdl : Nat → Nat → List Nat × Nat
  | 0, n => ([], n)
  | c + 1, n => ((rdv 4 n).1 :: (rdl c (rdv 4 n).2).1, (rdl c (rdv 4 n).2).2)

def rdL (n : Nat) : List Nat × Nat := rdl (rdv 4 n).1 (rdv 4 n).2

def parse : Nat → Nat → Nd × Nat
  | 0, n => (.ill, n)
  | f + 1, n =>
    match (rdv 4 n).1 with
    | 0 => (.ill, (rdv 4 n).2)
    | 1 =>
      let a := rdv 4 (rdv 4 n).2
      let y := parse f a.2
      let z := parse f y.2
      (.spl a.1 y.1 z.1, z.2)
    | 2 =>
      let a := rdv 4 (rdv 4 n).2
      let y := parse f a.2
      let z := parse f y.2
      (.spe a.1 y.1 z.1, z.2)
    | 3 =>
      let c := rdL (rdv 4 n).2
      let g := rdv 4 c.2
      let t := parse f g.2
      (.drv c.1 g.1 t.1, t.2)
    | 4 =>
      let c := rdL (rdv 4 n).2
      let s := rdL c.2
      let t := parse f s.2
      (.odd c.1 s.1 t.1, t.2)
    | 5 =>
      let c := rdL (rdv 4 n).2
      let s := rdL c.2
      let t := parse f s.2
      (.eqz c.1 s.1 t.1, t.2)
    | 6 =>
      let s := rdL (rdv 4 n).2
      let t := parse f s.2
      (.par s.1 t.1, t.2)
    | _ =>
      let p := rdv 4 (rdv 4 n).2
      let q := rdv 4 p.2
      let s := rdv 4 q.2
      let t := rdv 4 s.2
      (.rep p.1 q.1 s.1 t.1, t.2)

def TPpool : List Lin :=
  [⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨1, 1, 1, 1, -8, -5⟩, ⟨-1, -1, -1, -1, 8, 5⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, -1, 0, 1, -6, -4⟩, ⟨0, 1, 0, -1, 6, 2⟩, ⟨0, 0, 0, 1, -6, -5⟩, ⟨1, 1, 1, 1, -8, -3⟩, ⟨0, 0, 1, -1, 3, 2⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 0, -1, 0, 1, 3⟩, ⟨-1, 1, -1, -1, 5, 3⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨-1, 0, 0, 0, 0, 2⟩, ⟨-1, 0, 1, 0, -1, 0⟩, ⟨0, 0, 1, -1, 2, 2⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨0, -1, 0, 0, 0, 2⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨0, 0, 0, -1, 6, 6⟩, ⟨0, 0, 0, -1, 6, 7⟩, ⟨0, 0, -1, 0, 0, 1⟩, ⟨0, 0, 0, 1, -7, -6⟩, ⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 0, 0, -1, 5, 5⟩, ⟨0, -1, 0, 0, 0, 1⟩, ⟨0, 0, 0, -1, 5, 6⟩, ⟨1, 0, -1, 0, 1, 2⟩, ⟨1, -1, 0, 0, 1, 2⟩, ⟨0, -1, 1, -1, 3, 3⟩, ⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 0, -1, 1, -2, 0⟩, ⟨0, 0, -1, 0, 2, 2⟩, ⟨0, 0, 1, 0, -3, -2⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 0, 0, -1, 4, 5⟩, ⟨0, 0, 1, 0, -1, -1⟩, ⟨0, 1, -1, 0, 1, 2⟩, ⟨0, 0, -1, 1, -3, -3⟩, ⟨0, 0, 1, -1, 3, 1⟩, ⟨-1, 0, 1, 0, -2, 0⟩, ⟨0, 0, -1, 1, -3, -2⟩, ⟨0, 1, -1, 0, 0, 1⟩, ⟨1, 1, -1, 1, -1, 1⟩, ⟨-1, 1, 0, 0, 0, 0⟩, ⟨0, -1, 0, 1, -4, -4⟩, ⟨0, 1, -1, -1, 5, 5⟩, ⟨0, 0, 0, -1, 3, 6⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, -4, -5⟩, ⟨-1, 1, 0, -1, 4, 5⟩, ⟨-1, -1, -1, 1, -3, -3⟩, ⟨-1, 0, 0, 1, -4, -2⟩, ⟨0, -1, 0, 0, 1, 3⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨0, 1, 0, -1, 1, 2⟩, ⟨-1, 1, 0, 0, -1, 1⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨0, -1, 0, 1, -1, -1⟩, ⟨-1, 0, 1, 0, -1, 1⟩, ⟨-1, 0, 0, 0, 0, 3⟩, ⟨1, -1, 0, -2, 7, 4⟩, ⟨0, 0, 0, 1, -4, -2⟩, ⟨0, -1, 1, 0, -1, 0⟩, ⟨0, 1, 0, 0, -1, 1⟩, ⟨1, -1, 1, 1, -4, -2⟩, ⟨0, 0, 0, -1, 4, 7⟩, ⟨1, 0, -1, 0, 0, 1⟩, ⟨-1, -1, -1, 1, 1, 1⟩, ⟨1, 0, 0, -1, 2, 2⟩, ⟨0, 0, 1, 0, -2, 0⟩, ⟨0, -1, 0, 1, -1, 0⟩, ⟨0, -1, 0, 0, 1, 2⟩, ⟨-1, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨0, 0, 1, -1, 0, 0⟩, ⟨-1, 0, 0, 1, -1, 1⟩, ⟨0, 0, 0, 1, -4, -6⟩, ⟨0, 0, 0, 1, -5, -3⟩, ⟨0, 0, 0, -1, 4, 8⟩, ⟨0, 0, -1, 1, -5, -2⟩, ⟨0, 0, -1, 0, 0, 2⟩, ⟨0, 1, 0, 0, -2, -1⟩, ⟨0, 0, 1, -1, 1, 1⟩, ⟨1, -1, 0, 0, 1, 1⟩, ⟨0, 0, 0, -1, 3, 4⟩, ⟨0, -1, 1, 0, 0, 0⟩, ⟨0, 0, -1, 0, 3, 3⟩, ⟨1, 0, -1, -1, 4, 5⟩, ⟨1, -1, -1, -1, 5, 3⟩, ⟨0, 0, 0, -1, 2, 6⟩, ⟨0, 0, 0, 1, -6, -4⟩, ⟨0, 0, 1, -1, 5, 4⟩, ⟨0, 0, 1, -1, 1, 2⟩, ⟨-1, 0, 0, 1, -2, 0⟩, ⟨-1, -2, 0, 1, 1, -1⟩, ⟨0, 0, 1, -1, 2, 3⟩, ⟨1, 0, -1, 0, 2, 2⟩, ⟨0, 0, -1, 0, 2, 3⟩, ⟨-1, 1, 0, 0, -2, 0⟩, ⟨0, 0, 0, -1, 3, 1⟩, ⟨0, 0, -1, 1, -1, 0⟩, ⟨-1, -1, -1, 1, 1, -1⟩, ⟨-1, 0, 1, -2, 4, 2⟩, ⟨0, 0, 0, -1, 2, 2⟩, ⟨1, 0, 0, 0, 0, 0⟩, ⟨-1, 1, 2, 0, -3, -1⟩, ⟨0, -1, 0, 1, -3, -2⟩, ⟨1, 1, -1, 0, 1, 3⟩, ⟨-1, 1, 0, -1, 3, 4⟩, ⟨0, 1, 0, -1, 3, 2⟩, ⟨1, 0, 0, 0, -1, 1⟩, ⟨0, 0, 0, -1, 4, 9⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨-1, 0, 1, 0, -1, -1⟩, ⟨-1, 0, 0, 1, -3, -1⟩, ⟨1, 1, -1, -1, 5, 5⟩, ⟨1, 1, -1, -1, 5, 3⟩, ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, -1, 1, 0, -1, 1⟩, ⟨0, -1, 0, 1, -1, 2⟩, ⟨-1, 1, 1, -1, 1, 1⟩, ⟨0, 0, 1, -1, 1, 3⟩, ⟨0, -1, 0, 1, -2, 0⟩, ⟨-1, -1, -1, 0, 2, 0⟩, ⟨0, 1, 0, -1, 2, 2⟩, ⟨0, -1, 0, 1, -3, -1⟩, ⟨0, -1, 0, 1, -1, 1⟩, ⟨0, 0, 0, 1, -3, 0⟩, ⟨-1, -1, -1, 0, 2, 2⟩, ⟨0, 0, 0, 1, -3, -3⟩, ⟨-1, 1, -1, -1, 3, -1⟩, ⟨-1, -1, -1, 0, 3, 0⟩, ⟨0, 1, 0, -1, 1, 1⟩, ⟨0, 0, -1, 1, 0, 0⟩, ⟨-1, 0, 0, 1, -1, 0⟩, ⟨0, 0, 0, -1, 1, 1⟩, ⟨-1, 0, -1, 1, 0, -1⟩, ⟨0, 0, 0, 1, -1, 0⟩, ⟨0, 0, 0, 1, -2, 1⟩, ⟨0, 0, 0, 1, -3, -1⟩, ⟨1, -1, 1, -1, 1, 1⟩, ⟨1, 0, 0, -1, 2, 4⟩, ⟨0, 1, -1, 0, 1, 1⟩, ⟨0, 0, -1, 1, -1, 1⟩, ⟨-1, 1, 0, 0, -1, 0⟩, ⟨0, 1, 0, 0, -1, -1⟩, ⟨1, 0, 0, -1, 2, 1⟩, ⟨-1, 0, 0, 1, -2, -1⟩, ⟨0, 1, -1, -2, 5, 2⟩, ⟨-1, -1, -1, 0, 2, 1⟩, ⟨1, 1, -1, -1, 3, 3⟩, ⟨-1, 1, 0, -1, 2, 1⟩, ⟨0, 0, 1, -1, 8, 4⟩, ⟨1, 0, 0, -1, 7, 4⟩, ⟨1, 0, 0, 0, 0, -1⟩, ⟨0, 0, 0, -1, 7, 8⟩, ⟨0, 0, 0, 1, -7, -7⟩, ⟨0, 0, 0, -1, 7, 7⟩, ⟨0, 1, 0, -1, 7, 3⟩, ⟨0, -1, 0, 0, 0, 3⟩, ⟨0, 0, 0, -1, 6, 8⟩, ⟨0, 0, 1, -1, 6, 4⟩, ⟨0, 1, 0, -1, 7, 4⟩, ⟨0, 1, 0, 0, 0, -1⟩, ⟨0, 0, 1, -1, 5, 3⟩, ⟨1, -1, 0, 0, 0, 2⟩, ⟨0, 1, 0, -1, 8, 4⟩, ⟨0, -1, 1, 0, 0, -1⟩, ⟨0, 0, 1, -1, 6, 2⟩, ⟨1, 0, 0, -1, 6, 3⟩, ⟨0, 1, 0, -1, 4, 2⟩, ⟨-1, 1, 0, 0, 0, -1⟩, ⟨0, 0, -1, 0, 1, 4⟩, ⟨0, 0, 0, -1, 5, 7⟩, ⟨0, -1, 0, 1, -6, -5⟩, ⟨0, 1, 0, -1, 6, 3⟩, ⟨0, 0, 0, 1, -6, -6⟩, ⟨0, 1, 0, -1, 4, 3⟩, ⟨0, 0, 0, 1, -5, -5⟩, ⟨1, 0, 0, -1, 4, 3⟩, ⟨0, 0, 1, -1, 3, 3⟩, ⟨0, 0, 1, 0, -1, -2⟩, ⟨-1, 0, 0, 1, -6, -4⟩, ⟨0, -1, 1, 0, -1, -1⟩, ⟨-1, 0, 1, 0, -2, 1⟩, ⟨0, -1, 0, 1, -6, -3⟩, ⟨-1, 0, 0, 1, -6, -3⟩, ⟨1, 0, -1, 0, 1, 3⟩, ⟨1, 1, -1, 1, -5, -1⟩, ⟨1, 0, -1, 0, 1, 0⟩, ⟨0, -1, 0, 1, -4, -3⟩, ⟨1, 0, -1, 0, 1, 1⟩, ⟨-1, 1, -1, -1, 5, 5⟩, ⟨0, 0, 0, -1, 4, 6⟩, ⟨-1, -1, -1, 1, -3, -1⟩, ⟨0, 0, 1, -1, 3, 4⟩, ⟨0, 1, -1, -1, 5, 7⟩, ⟨0, 0, -1, 1, -3, -4⟩, ⟨1, -1, 0, 0, 1, 0⟩, ⟨0, -1, 0, 1, -4, -5⟩, ⟨-1, -1, -1, 1, -1, 1⟩, ⟨1, -1, 1, 1, -4, -4⟩, ⟨0, 1, -1, 0, 1, 0⟩, ⟨1, 0, -1, 0, 1, -1⟩, ⟨0, 0, 0, -1, 3, 7⟩, ⟨-1, 0, 0, 1, -3, -2⟩, ⟨0, 0, 0, 1, -4, -4⟩, ⟨0, 0, 0, 1, -4, -7⟩, ⟨-1, 0, 0, 1, -7, -4⟩, ⟨0, 0, -1, 1, -6, -4⟩, ⟨0, 0, -1, 0, 0, 3⟩, ⟨0, -1, 0, 1, -5, -1⟩, ⟨0, 1, -1, 0, 0, 2⟩, ⟨0, -1, 0, 1, -5, -3⟩, ⟨0, 0, 0, 1, -5, -6⟩, ⟨0, 0, -1, 1, -4, -1⟩, ⟨0, 0, 1, -1, 4, 2⟩, ⟨0, 0, -1, 1, -4, -2⟩, ⟨0, -1, 1, 0, -2, 0⟩, ⟨0, 1, -1, 0, 2, 0⟩, ⟨-1, 1, 1, 1, -6, -4⟩, ⟨0, 1, 0, -1, 2, 1⟩, ⟨0, -1, 1, -1, 3, 4⟩, ⟨1, 0, -1, 0, 2, 1⟩, ⟨0, -1, 1, -1, 3, 5⟩, ⟨0, 0, -1, 1, -2, -2⟩, ⟨0, 0, 0, 1, -3, -5⟩, ⟨1, -1, 0, 0, 1, 3⟩, ⟨0, -1, 0, 1, -2, -2⟩, ⟨0, 0, 1, -1, 2, 1⟩, ⟨0, 1, -1, -1, 3, 4⟩, ⟨0, -1, 0, 1, -2, -1⟩, ⟨0, -1, 0, 0, 1, 4⟩, ⟨-1, 1, 0, -2, 5, 3⟩, ⟨-1, 0, 0, 1, -4, -1⟩, ⟨-1, -2, 0, 1, -1, -2⟩, ⟨1, -1, 0, 0, 2, 0⟩, ⟨1, 0, -1, 0, 2, 0⟩, ⟨1, -1, -1, -1, 7, 3⟩, ⟨0, 0, -1, 0, 2, 1⟩, ⟨1, 0, 0, -1, 3, 3⟩, ⟨0, 0, -1, 1, -2, -1⟩, ⟨0, 0, 1, 0, -3, -1⟩, ⟨0, 1, -1, 0, 2, 2⟩, ⟨-1, 1, 2, 0, -5, -2⟩, ⟨0, -1, 1, -1, 1, 2⟩, ⟨0, 1, -1, 0, 2, 1⟩, ⟨0, 1, -1, -2, 8, 5⟩, ⟨0, 0, 0, -1, 3, 5⟩, ⟨0, 0, -1, 0, 2, 4⟩, ⟨-1, 0, 1, 0, -2, -1⟩, ⟨0, 0, 1, 0, -2, -2⟩, ⟨-1, 0, 0, 1, -3, -3⟩, ⟨1, 0, 0, -1, 3, 2⟩, ⟨0, 1, 0, -1, 3, 4⟩, ⟨0, 0, -1, 1, -1, -1⟩, ⟨0, 0, 1, 0, -2, -3⟩, ⟨0, -1, 0, 1, -3, -3⟩, ⟨1, 1, -1, 0, 1, 4⟩, ⟨0, 0, -1, 1, -2, 1⟩, ⟨0, 0, -1, 1, -3, -1⟩, ⟨1, 0, 0, -1, 4, 4⟩, ⟨0, 0, 0, -1, 4, 10⟩, ⟨-1, 0, 0, 1, -4, -3⟩, ⟨2, 1, -1, 0, 0, 0⟩, ⟨0, 1, -1, 0, 1, 3⟩, ⟨-1, -1, 1, -1, 3, 3⟩, ⟨-1, 0, 1, -2, 7, 5⟩, ⟨0, 0, 1, -1, 3, 0⟩, ⟨0, 1, 0, -1, 5, 4⟩, ⟨0, 0, 1, 0, 0, -1⟩, ⟨0, 1, 0, -1, 3, 3⟩, ⟨-1, 0, 1, 0, -3, -1⟩, ⟨0, -1, 1, 0, -3, -1⟩, ⟨1, 0, 0, -1, 3, 4⟩, ⟨0, 1, 0, -1, 4, 4⟩, ⟨1, 0, 0, -1, 5, 3⟩, ⟨0, -1, 0, 0, 0, 4⟩, ⟨-1, 1, 0, 0, -1, -1⟩, ⟨0, 1, 0, -1, 4, 1⟩, ⟨0, -1, 0, 1, -4, -2⟩, ⟨1, 1, -1, -1, 5, 7⟩, ⟨1, 0, -1, -2, 9, 5⟩, ⟨-1, 0, 0, 1, -5, -2⟩, ⟨0, 0, 1, 0, -1, 1⟩, ⟨-1, 0, 1, 0, 0, -1⟩, ⟨-1, 0, 0, 0, 0, 4⟩, ⟨1, -1, 0, -2, 7, 3⟩, ⟨0, -1, 0, 1, -3, 0⟩, ⟨0, 0, 1, -1, 1, 0⟩, ⟨0, -1, 0, 1, -1, -2⟩, ⟨0, 1, 0, -1, 1, 0⟩, ⟨0, 0, 0, 1, -2, -2⟩, ⟨-1, -2, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, -2, -3⟩, ⟨0, 0, 0, -1, 2, 3⟩, ⟨-1, 1, 0, 0, -1, 2⟩, ⟨-1, 1, -1, -1, 3, 3⟩, ⟨1, -1, 0, -2, 7, 6⟩, ⟨1, -1, 1, -1, 3, 3⟩, ⟨-1, 1, 2, 0, -3, -2⟩, ⟨0, -1, -1, 1, -3, -3⟩, ⟨0, -1, 0, 1, -4, -1⟩, ⟨-1, 2, 1, 0, -1, 0⟩, ⟨2, -1, 1, 0, -1, 0⟩, ⟨1, -1, -1, -1, 5, 5⟩, ⟨-1, 1, 0, 2, -6, -4⟩, ⟨1, 0, 0, -1, 2, 3⟩, ⟨1, -1, -1, 1, 1, 1⟩, ⟨0, 0, 0, 1, -2, 0⟩, ⟨1, 0, 0, 0, -1, -1⟩, ⟨-1, 0, 0, 0, 1, 2⟩, ⟨-1, 0, 1, 0, -1, 2⟩, ⟨0, -1, 0, 1, 0, 0⟩, ⟨-1, 0, 1, 0, 0, 0⟩, ⟨-1, 0, 0, 0, 1, 3⟩, ⟨0, -1, 0, 1, 0, -1⟩, ⟨0, 0, 1, -1, 0, 1⟩, ⟨0, 0, 0, -1, 1, 4⟩, ⟨0, 1, 0, -1, 0, 1⟩, ⟨0, 0, -1, 1, 0, -1⟩, ⟨-1, 0, 0, 1, -1, 2⟩, ⟨0, 0, 1, 0, -2, 1⟩, ⟨-1, 1, 0, 0, -1, 3⟩, ⟨-1, 1, -1, -1, 3, 1⟩, ⟨1, -1, 0, -1, 4, 6⟩, ⟨-1, 1, 0, -2, 8, 6⟩, ⟨-1, 1, 2, 0, -3, 0⟩, ⟨-1, 1, 0, -1, 4, 6⟩, ⟨1, -1, 0, -2, 7, 5⟩, ⟨2, -1, 1, 0, -1, -1⟩, ⟨-1, 2, 1, 0, -4, -1⟩, ⟨1, -1, 0, -1, 3, 6⟩, ⟨0, 1, 0, 0, -1, -2⟩, ⟨-1, 0, 0, 1, -4, 0⟩, ⟨1, 0, 0, -1, 4, 2⟩, ⟨0, 0, -1, 1, -2, -3⟩, ⟨0, 1, -1, 0, 2, 3⟩, ⟨0, -1, 1, 0, -3, 0⟩, ⟨1, 0, -1, 0, 3, 1⟩, ⟨0, 1, -1, 0, 3, 1⟩, ⟨-1, 1, 0, 0, -2, 1⟩, ⟨0, 1, -1, -1, 3, 5⟩, ⟨0, -1, 1, -1, 3, 2⟩, ⟨1, 0, -1, 0, 2, 3⟩, ⟨0, 1, 0, -1, 1, 3⟩, ⟨0, 0, 0, 1, -3, -4⟩, ⟨1, 0, 0, -1, 3, 1⟩, ⟨-1, 1, 1, 1, -5, -1⟩, ⟨1, 0, -1, -2, 7, 4⟩, ⟨0, 1, 0, -1, 2, 3⟩, ⟨1, -1, -1, -1, 5, 1⟩, ⟨-2, -1, 0, 1, -2, 0⟩, ⟨0, 0, -1, 0, 3, 4⟩, ⟨0, 0, 1, 0, -3, -3⟩, ⟨1, 0, -1, -1, 7, 5⟩, ⟨0, 0, 1, -1, 0, 2⟩, ⟨0, 0, 0, -1, 4, 2⟩, ⟨1, 0, -1, 0, 3, 3⟩, ⟨0, -1, 1, 0, -2, -2⟩, ⟨-1, 0, 1, 0, -2, -2⟩, ⟨-1, -1, 1, -1, 1, 1⟩, ⟨-1, 0, 0, 1, -3, 0⟩, ⟨2, 1, -1, 0, 1, 1⟩, ⟨0, 0, -1, 0, 2, 5⟩, ⟨0, 0, 0, -1, 2, 7⟩, ⟨-1, -1, 0, -1, 3, 1⟩, ⟨-1, -1, 1, -1, 1, -1⟩, ⟨0, -1, -2, 1, 3, 2⟩, ⟨0, -1, 0, 1, -5, -4⟩, ⟨0, 0, 1, -1, 5, 5⟩, ⟨0, 0, 0, -1, 5, 8⟩, ⟨0, 1, 0, -1, 5, 5⟩, ⟨-1, 1, 1, 1, -4, -4⟩, ⟨1, -1, 1, -1, 3, 1⟩, ⟨0, 0, 1, -1, 2, 4⟩, ⟨-1, 1, 2, 0, -3, -3⟩, ⟨0, -1, 1, 0, -1, 2⟩, ⟨0, -1, 1, 0, -2, -1⟩, ⟨0, 0, 1, 0, -3, 0⟩, ⟨1, 0, -1, -1, 4, 6⟩, ⟨0, 0, 0, -1, 3, 2⟩, ⟨-1, 1, 0, -1, 1, 4⟩, ⟨-1, 0, 1, -2, 5, 5⟩, ⟨0, 0, -1, 0, 1, 6⟩, ⟨-1, 1, 0, -2, 6, 3⟩, ⟨0, 0, -1, 0, 2, 6⟩, ⟨1, 1, -1, 1, -3, -1⟩, ⟨0, -2, 1, -1, 3, 3⟩, ⟨1, 0, 0, -1, 2, 0⟩, ⟨0, 0, -1, 1, -1, -3⟩, ⟨0, -1, 1, -1, 2, 4⟩, ⟨1, 0, 0, -1, 1, 2⟩, ⟨-1, 0, 0, 1, -1, -2⟩, ⟨1, 0, 0, -1, 1, 1⟩, ⟨-1, 0, 1, -2, 4, 3⟩, ⟨-1, 2, 1, 0, -3, -1⟩, ⟨1, 0, -1, 0, 0, 2⟩, ⟨-1, -2, 1, 0, 2, 0⟩, ⟨0, 0, -1, 1, -1, -2⟩, ⟨-1, -2, 1, 0, 2, 1⟩, ⟨-1, 1, 1, 1, -4, -2⟩, ⟨0, 0, 0, 1, -4, -1⟩, ⟨-2, 0, -1, 1, -1, -1⟩, ⟨1, -1, 2, 0, -2, -2⟩, ⟨-1, 0, 0, 1, -2, -2⟩, ⟨1, 1, -1, -1, 3, 5⟩, ⟨-1, 1, 1, -1, 1, 3⟩, ⟨1, -1, 0, -2, 7, 7⟩, ⟨0, 0, 0, 1, -3, -6⟩, ⟨0, -1, 1, -1, 2, 5⟩, ⟨0, 0, 0, 1, -5, -2⟩, ⟨1, -1, 0, 0, 2, 1⟩, ⟨0, 0, 1, -1, 1, 4⟩, ⟨-1, 1, -1, 1, -1, 1⟩, ⟨0, -1, 1, -2, 6, 4⟩, ⟨-1, 0, 0, 1, -1, -1⟩, ⟨-1, 1, 1, -1, -1, 1⟩, ⟨-1, -1, -1, 0, 3, 3⟩, ⟨1, 1, -1, -1, 1, 1⟩, ⟨1, -1, -1, -1, 3, 1⟩, ⟨0, 1, 0, 0, -2, 1⟩, ⟨-1, -1, -1, 0, 3, 2⟩, ⟨0, 1, 0, -1, 0, 2⟩, ⟨0, 0, 0, 1, -1, -1⟩, ⟨0, 0, 0, -1, 1, 2⟩, ⟨-1, 0, -1, 1, 0, 0⟩, ⟨0, -1, -1, 1, 1, 1⟩, ⟨-1, -1, 0, 1, 0, 0⟩, ⟨0, 0, 0, -1, 1, 3⟩, ⟨-1, 0, 0, 1, 0, -1⟩, ⟨-1, -1, -1, 1, 1, 3⟩, ⟨1, -1, -2, 0, 5, 5⟩, ⟨1, 1, -1, 0, 0, 3⟩, ⟨0, 1, 0, 0, -2, 0⟩, ⟨1, -1, 0, 2, -4, -2⟩, ⟨-1, 0, 0, 1, -2, 2⟩, ⟨0, 0, -1, 1, 0, -2⟩, ⟨-1, 0, 1, 0, -2, 2⟩, ⟨1, -1, 2, 0, -4, -2⟩, ⟨1, 0, -1, -1, 4, 4⟩, ⟨0, -1, 1, 0, -2, 1⟩, ⟨1, -1, 0, -2, 5, 3⟩, ⟨-1, 0, 1, 0, -3, 0⟩, ⟨-1, 0, 0, 1, -2, 1⟩, ⟨0, -1, 0, 1, -2, 1⟩, ⟨0, 0, 0, -1, 2, 4⟩, ⟨0, 1, -1, -2, 5, 5⟩, ⟨1, 0, 0, 0, -1, -2⟩, ⟨0, 1, 0, -1, 3, 1⟩, ⟨0, -1, -1, 1, -1, -1⟩, ⟨1, 1, 0, -1, 1, 3⟩, ⟨1, -1, -1, 1, -1, 1⟩, ⟨0, 0, 0, 1, -1, -2⟩, ⟨0, -1, -1, 1, 1, -1⟩, ⟨-1, -1, 1, 1, -3, -1⟩, ⟨1, 0, 0, -1, 0, 2⟩]

def TPepool : List Lin :=
  [⟨1, 1, 1, 1, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 1, 1, 0, 0⟩, ⟨1, 1, 0, 1, 0, 0⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 0, 1⟩, ⟨1, 1, 0, 1, 0, 1⟩, ⟨1, 0, 1, 1, 0, 1⟩]

def TPcls : List (List Lin × List Lin) :=
  [([⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨1, 1, 1, 1, -8, -5⟩, ⟨-1, -1, -1, -1, 8, 5⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, 1, 1, 1, -8, -5⟩, ⟨-1, -1, -1, -1, 8, 5⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 1, -6, -4⟩, ⟨0, 1, 0, -1, 6, 2⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 1, -6, -5⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 1, -1, 3, 2⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 0, -1, 0, 1, 3⟩, ⟨-1, 1, -1, -1, 5, 3⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 2⟩, ⟨-1, 0, 1, 0, -1, 0⟩, ⟨0, 0, 1, -1, 2, 2⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 2⟩, ⟨0, 0, -1, 0, 1, 3⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, -1, 6, 6⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, -1, 6, 7⟩, ⟨0, 0, -1, 0, 0, 1⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, 1, -7, -6⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 2⟩, ⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 5, 5⟩, ⟨0, 0, 0, 1, -6, -5⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 1⟩, ⟨0, 0, 0, -1, 5, 6⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -6, -5⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 0, -1, 0, 1, 2⟩, ⟨0, 0, 0, -1, 5, 6⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -6, -5⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, -1, 0, 0, 1, 2⟩, ⟨0, -1, 1, -1, 3, 3⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 1⟩, ⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 0, -1, 1, -2, 0⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 2, 2⟩, ⟨0, 0, 1, 0, -3, -2⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, -1, 4, 5⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 2⟩, ⟨0, 0, 1, 0, -1, -1⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, -1, 0, 1, 2⟩, ⟨0, 0, -1, 1, -3, -3⟩, ⟨0, 0, 1, -1, 3, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 1, 0, -2, 0⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 0, -1, 1, -3, -2⟩, ⟨0, 0, -1, 0, 1, 3⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, -1, 0, 0, 1⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, -1, 5, 5⟩, ⟨0, 0, 0, 1, -6, -5⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 1, -1, 1, -1, 1⟩, ⟨-1, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, -3, -2⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 2⟩, ⟨0, 0, 1, -1, 3, 2⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, -1, 0, 1, -4, -4⟩, ⟨0, 1, -1, -1, 5, 5⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 0, 0, -1, 3, 6⟩, ⟨-1, 0, 0, 0, 0, 2⟩, ⟨0, -1, 1, -1, 3, 3⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 0, -1, 1, -3, -3⟩, ⟨-1, 1, -1, -1, 5, 3⟩, ⟨0, 0, 0, 1, -4, -5⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 2⟩, ⟨-1, 1, 0, -1, 4, 5⟩, ⟨-1, 1, -1, -1, 5, 3⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, -3, -3⟩, ⟨-1, 0, 0, 1, -4, -2⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 0, 1, -1, 2, 2⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 1, 3⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨0, 1, -1, 0, 0, 1⟩, ⟨0, 1, 0, -1, 1, 2⟩, ⟨-1, 1, 0, 0, -1, 1⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -3, -2⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 1, -1, -1⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨-1, 0, 1, 0, -1, 1⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 3⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨1, -1, 0, -2, 7, 4⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -4, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -4, -2⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, -1, 3, 6⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨0, -1, 1, 0, -1, 0⟩, ⟨0, 0, 1, -1, 2, 2⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 1, -4, -2⟩, ⟨-1, -1, -1, 1, -3, -3⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, 0, 0, -1, 1⟩, ⟨-1, 0, 1, 0, -1, 0⟩, ⟨0, 0, 1, -1, 2, 2⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 1, 0, -1, 0⟩, ⟨1, -1, 1, 1, -4, -2⟩, ⟨0, 0, 1, -1, 2, 2⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 1⟩, ⟨-1, 1, 0, -1, 4, 5⟩, ⟨-1, 1, -1, -1, 5, 3⟩, ⟨0, 0, 0, -1, 4, 7⟩, ⟨1, 0, -1, 0, 0, 1⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 1, -1, 2, 2⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, 1, 1⟩, ⟨1, 0, 0, -1, 2, 2⟩, ⟨0, 0, 1, 0, -2, 0⟩, ⟨0, -1, 0, 1, -1, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 1, 2⟩, ⟨0, 0, -1, 0, 1, 3⟩, ⟨-1, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 1, -1, 1⟩, ⟨-1, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, 1, -4, -6⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -5, -3⟩, ⟨-1, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, -1, 4, 8⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 1⟩, ⟨1, 0, -1, 0, 1, 2⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 1, -5, -2⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, -1, 5, 5⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 0, 0, 2⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, -1, 6, 6⟩, ⟨0, 0, 0, 1, -7, -6⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 2⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 1, -2, 0⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -3, -2⟩, ⟨0, 0, 0, -1, 4, 4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 1⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 5, 5⟩, ⟨0, 0, 0, 1, -6, -5⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, -1, 0, 0, 1, 2⟩, ⟨0, 1, 0, 0, -2, -1⟩, ⟨0, 0, -1, 0, 2, 2⟩, ⟨0, 0, 1, 0, -3, -2⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 1, -1, 1, 1⟩, ⟨0, -1, 0, 0, 1, 2⟩, ⟨1, -1, 0, 0, 1, 1⟩, ⟨0, 1, 0, 0, -2, -1⟩, ⟨0, 0, -1, 0, 2, 2⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -4, -2⟩, ⟨-1, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, -1, 3, 4⟩, ⟨0, -1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 3, 3⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 2⟩, ⟨1, 0, -1, -1, 4, 5⟩, ⟨1, -1, -1, -1, 5, 3⟩, ⟨0, 0, 0, -1, 2, 6⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 2, 2⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -6, -4⟩, ⟨0, 0, 1, -1, 5, 4⟩, ⟨0, 0, 0, -1, 5, 5⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 1, -1, 1, 2⟩, ⟨-1, 0, 0, 1, -2, 0⟩, ⟨-1, -2, 0, 1, 1, -1⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 1, -1, 2, 3⟩, ⟨1, 0, -1, 0, 1, 2⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 0, -1, 0, 2, 2⟩, ⟨0, 0, -1, 0, 2, 3⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 1, 0, 0, -2, 0⟩, ⟨0, 0, 0, -1, 3, 1⟩, ⟨0, 0, -1, 0, 2, 3⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 1, 0, 0, -2, -1⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨0, 0, 1, -1, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 1, 3⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 1, -1, 0⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -3, -2⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 1, -2, 0⟩, ⟨-1, 0, 1, 0, -1, 1⟩, ⟨-1, -1, -1, 1, 1, -1⟩, ⟨-1, 0, 1, -2, 4, 2⟩, ⟨-1, 0, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 2, 2⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, -1, 0, 0, 1⟩, ⟨0, 1, 0, -1, 1, 2⟩, ⟨-1, 0, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 0, 0, 2⟩, ⟨1, 0, 0, 0, 0, 0⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨-1, 1, 2, 0, -3, -1⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 1, -4, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 1, -3, -2⟩, ⟨-1, 1, 0, 0, 0, 0⟩, ⟨1, -1, -1, -1, 5, 3⟩, ⟨1, 1, -1, 0, 1, 3⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 1, 0, -1, 3, 4⟩, ⟨0, 1, 0, -1, 3, 2⟩, ⟨0, 0, -1, 1, -2, 0⟩, ⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 0, 0, 0, -1, 1⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨0, 1, -1, 0, 0, 1⟩, ⟨0, 1, 0, -1, 1, 2⟩, ⟨-1, 1, 0, 0, -1, 1⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -3, -2⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 0, 1, 2⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, -1, 4, 9⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 0, 0, 1, -4, -2⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, 0, 0, 0, 0⟩, ⟨1, -1, -1, -1, 5, 3⟩, ⟨-1, 0, 1, 0, -1, -1⟩, ⟨0, 0, 0, 1, -4, -3⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 1, -3, -1⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 0, -1, 1, -2, 0⟩, ⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 3, 3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 1, 0, -2, 0⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨1, 1, -1, -1, 5, 5⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -4, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 1, -1, -1, 5, 3⟩, ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, -5, -4⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 1, -1, -1, 5, 3⟩, ⟨0, 0, -1, 0, 0, 2⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, -1, 1, 0, -1, 1⟩, ⟨0, 0, 0, 1, -5, -4⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, 1, 1⟩, ⟨1, 0, 0, -1, 2, 2⟩, ⟨0, -1, 0, 1, -1, 2⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 1, -3, -1⟩, ⟨0, 0, -1, 1, -2, 0⟩, ⟨0, 0, 1, 0, -2, 0⟩, ⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 1, 1, -1, 1, 1⟩, ⟨0, 0, 1, -1, 1, 3⟩, ⟨0, -1, 0, 1, -2, 0⟩, ⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 0, 2, 0⟩, ⟨-1, 1, 1, -1, 1, 1⟩, ⟨0, 0, 1, -1, 1, 3⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨0, 0, 0, 1, 0, 0⟩, ⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, -1, -1⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, -1, 1, 2⟩, ⟨0, 1, 0, -1, 2, 2⟩, ⟨1, -1, 0, 0, 0, 1⟩, ⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 0, 0, 1, -3, -2⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, 0, 0, -1, 1⟩, ⟨0, -1, 0, 1, -3, -1⟩, ⟨0, 0, 1, -1, 2, 2⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, 1, -1⟩, ⟨0, -1, 0, 1, -1, 1⟩, ⟨-1, 0, 0, 1, -2, 0⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 2, 2⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -3, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 2, 2⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, 1, -1, 3, 1⟩, ⟨-1, -1, -1, 0, 2, 2⟩, ⟨0, 0, 0, 1, -3, -3⟩, ⟨1, -1, 0, -2, 7, 4⟩, ⟨0, 1, 0, 0, -1, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 1, -1, -1, 3, -1⟩, ⟨0, -1, 1, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨1, -1, 0, 0, 1, 1⟩, ⟨0, 1, 0, -1, 1, 2⟩, ⟨0, 0, 0, 1, -3, -2⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 0, 0, 3⟩, ⟨-1, -1, -1, 0, 3, 0⟩, ⟨0, -1, 0, 0, 1, 2⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, 0, -1, 1, 1⟩, ⟨0, 0, -1, 1, 0, 0⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 0, 0, 1, -1, 0⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, -1, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 0, 1, -1, 1⟩, ⟨-1, 0, -1, 1, 0, -1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 0, 1, 1, 0, 0⟩, ⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 1, 0, 0, 0, 0⟩, ⟨-1, 0, 0, 1, -1, 0⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -1, 0⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -2, 1⟩, ⟨-1, -1, -1, 1, 1, -1⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 0, 2, 0⟩, ⟨0, 0, 0, 1, -3, -1⟩, ⟨1, -1, 1, -1, 1, 1⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, -1, 2, 4⟩, ⟨0, 1, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -4, -2⟩, ⟨1, 0, 0, 0, 0, 0⟩, ⟨0, -1, 1, 0, 0, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨0, 1, -1, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, 1, 1⟩, ⟨-1, 0, 0, 0, 0, 1⟩, ⟨0, 0, -1, 1, -1, 1⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 1, 0, 0, -2, -1⟩, ⟨0, 0, -1, 0, 2, 2⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨0, 0, 1, -1, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 1, -1, 0⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -3, -2⟩, ⟨0, 0, 0, -1, 3, 3⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 0, -1, 0, 1, 2⟩, ⟨-1, 0, 0, 0, 1, 1⟩, ⟨0, 1, 0, 0, -2, -1⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩, ⟨1, 1, 1, 1, -8, -3⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 1, 0, 0, -1, -1⟩, ⟨-1, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, 0, 0, 0, 0⟩, ⟨1, -1, -1, -1, 5, 3⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 0, 0, -1, 2, 1⟩, ⟨-1, 0, 0, 1, -2, -1⟩, ⟨0, -1, 0, 1, -1, -1⟩, ⟨0, 1, -1, 0, 0, 1⟩, ⟨0, 1, -1, -2, 5, 2⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, -1, 2, 2⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 0, 2, 1⟩, ⟨0, 1, 0, 0, -1, 1⟩, ⟨-1, 1, 1, -1, 1, 1⟩, ⟨0, 0, -1, 0, 1, 2⟩, ⟨0, 0, 0, 1, -3, -2⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, -1, 1, 0, -1, 0⟩, ⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 0, 0, 1, -3, -1⟩, ⟨1, 1, -1, -1, 3, 3⟩, ⟨-1, 1, 0, 0, -1, 1⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 0, 0, -1, 2, 2⟩, ⟨-1, 1, -1, -1, 3, -1⟩, ⟨0, -1, 1, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, -1, 0, 1, -1, -1⟩, ⟨0, 0, 1, 0, -2, -1⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 1, -1, 1, 1⟩, ⟨-1, -1, 1, -1, 3, 1⟩, ⟨1, -1, 0, 0, 1, 1⟩, ⟨0, 1, -1, 0, 0, 1⟩, ⟨0, 0, 0, 1, -3, -2⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 0, 0, 1, -3, 0⟩, ⟨1, -1, 1, -1, 1, 1⟩, ⟨0, 1, 0, 0, -1, 1⟩, ⟨0, 1, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, -1, -1⟩, ⟨0, 0, 0, 1, -3, -1⟩, ⟨1, -1, 1, -1, 1, 1⟩, ⟨0, -1, 0, 0, 0, 2⟩, ⟨0, 1, 0, -1, 2, 2⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨1, 1, -1, -1, 3, 3⟩, ⟨-1, 1, 0, 0, -1, 1⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨0, 0, 0, 1, -3, -2⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, 1, -1⟩, ⟨1, -1, 0, 0, 1, 1⟩, ⟨-1, 0, 0, 1, -2, 0⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨-1, -1, -1, 1, 1, -1⟩, ⟨0, 1, -1, 0, 0, 1⟩, ⟨0, -1, 0, 1, -1, 1⟩, ⟨-1, 1, 0, 0, -1, 1⟩, ⟨1, 0, 0, 0, -1, 0⟩, ⟨0, -1, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, -2, -1⟩, ⟨0, 0, 1, -1, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -3, 0⟩, ⟨0, 1, 0, 0, -1, 1⟩, ⟨-1, 1, 1, -1, 1, 1⟩, ⟨-1, 0, 1, 0, -1, 1⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 1, -1, 0, 0, 1⟩, ⟨-1, 1, 0, -1, 2, 1⟩, ⟨0, 0, -1, 1, -2, 0⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 0, 1, 0, 0⟩, ⟨1, 1, 1, 1, 0, 1⟩]),
   ([⟨0, 0, 0, 1, -3, 0⟩, ⟨-1, 0, 1, 0, -1, 0⟩, ⟨0, 1, 0, -1, 2, 2⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨1, -1, 0, 0, 0, 0⟩], [⟨1, 1, 1, 1, 0, 1⟩])]

def TPble : List Lin := [⟨-1, 0, 0, 0, 0, 0⟩, ⟨0, -1, 0, 0, 0, 0⟩, ⟨0, 0, -1, 0, 0, 0⟩, ⟨0, 0, 0, -1, 0, 0⟩, ⟨0, 0, 0, 0, -1, 7⟩]

def TPbev : List Lin := [⟨0, 0, 0, 0, 1, 1⟩]

def TP : Tab := ⟨TPpool, TPepool, TPcls, TPble, TPbev⟩

def TPdat : List (List Nat) :=
  [[0, 0x10c2040103, 0x10c2040103, 0x10c2040103, 0x430800c3, 0, 0x430800c3, 0x430800c3, 0x10c0083, 0x10c0083, 0, 0x10c0083, 0x1480031c128308304b2440c31430410020c43010c704d2cb1430460c130a28a2491070c24102c80c118304c30c30a2082082081c71c71c24432810c60831c114408304b0c30c308f2870c20860c11820030c5a011c00c01c12890430c144c2880411831480031c150208304a1820c448d28a28924620304c2810040c58410c20401c13ce08305038e0c304c2c20c138c30c2cb0870c52000c704b0c20d804700300704a2450c316704808100704c2c20c130b08304a2410c31420401c134c08304f34b00014304c2c20c12890430ca0510459811820401c12070830460c00c31640460810070481c20c11830030c20020070481c30c30460800c36c11650560492000c70830020c004b20504410204c04504f2870400060c92000c70c20401000440c120114204c0451480031c134d34b2451400090c10c10836c10b70470030070481c20c304f0c10c31820401c12070830460420c59015811820401c12070830460420c700300704f0c10c31630482000c70913040401432480031c58811800801d60432000c704f30b2c80c60db04584106f0458010880031c4fc1, 0x520004704d1420c138c30b0050c12ca2430c130a28a2421830480020c23ca2060450c52000470460820c134c2c30c24ce3030850c128008309130a2031432080011c134c2c30c24ce3050c50c12800830913080c30860d804800204704c2c20c128008309130a0c11430c00811c130b08304a0c20c34513092440470ca045b0116b0490020470440c20c12c50030c12410830492020c13ca2020050c920004704b1410c304a2480c30480020c11800835816411880011c11800831c80011c10c10830ef0471830470490820c104008308b2471001431c60c11c12480830480020de0470030470470020cd0458c11670462000470410020c22861861020800090c62000470470800c37811c60c11c12890830491020c12010830491c70c30800000002c30ce2451410060c58c11c80011c62000475811c60c11c14040830c70030470501020c33411630490810c70513080410060c80810c70b70461820477810c20431c13cc30b2031836c116a042a411690420810c70430820c4fc1, 0x308108704d3020c24103ce30c30220305234b1831430420420c12c92492080470c33cf2871c60470c520008704e30c2c014304b2890c30480820c12070430c538008704f34b04114304c2ca0c304b2820c12020830481c10c316e04288120e0021c12c508304c2ca0c304b2820c12420030c11c10030c33cf2871c60870c808108704a2420c240b2470c50c33cf2870801830a90580490810870440c20c12850830c124808304f2880c114308e3891820060c92000870492071021430481c60c324e0021c11c50030c12ca2430c12890830470820c11c60430c5b8158164118c0421c22c71030820002030420020c12450c000018318c0421c13ca1c71820822030460020de0463800871880021c1bc12460031c12070830ef04730308704a2420c11c30030c708308704a2420c10c10830a904700308706f0458c10b70459c10800831c5b41, 0],
   [0, 0x420400c3, 0x420400c3, 0x420400c3, 0x1080083, 0, 0x1080083, 0x1080083, 0x42000c704e28a14414304d2c910414304c2830c21430502c908114304a2082082071c71c604c0c53800c70451020c13081030c50c240b0c20801831480031c114408304c2840c31430902c30820060c4d417411400801c12c408304e30a28914304d2c924214304c2082070460c240b2460450c30020070450020c150f10208118308e30c3030060c500200704b1420c30943cb0c21430490020d104800200709338a10214309234b20314374120c0401c12ca0830490020c248d2430450c330100704b2820c12480c30c34923482030470d004284117104208100704e1020c114208304a1820c138a0c30450c12850030c63010070440820c124108324c0401c11c508304a0820c12890832814411c00801c12ca0830492050c30511820d90460020072400801c11c30832817017c15812080031c244c0c20450c31820c70470020c24ce1440850c248e38e38c14420304a1020ca0492000c708d0c30040c004d0c00c408d30a1040d90490020070481030c30511020c30460420c60020070460810c360158118c0401c10c20830490c20c93010070451020c12c50830492020c12071020850ca0490020070891851451030c32430430420c600200760170120e0031c20820030c038d1001040cd2c51431431820401c12830830470020d60433800c705030c1c50c60ca0458410a5045c0124e0031c12850830491040c40c13830830c10800830880031c22cb28a2001830470820c3135045bc1, 0xc20431c12c108308c1c71c50c30c324304b2460820860c12882082082071c71c714104f0c80810c70481820c304f2850810460d80483800470471820c11010030c12890830523490c214309144c1c20460c338004704c2c20c24103cb2cb24220305338a10314309248d2030c30480c13082081c70870d004938004708100318110308100420110404b04518134114118508304a2420c10400830913071021431cc0c11c244c1020050cd045d011c60c11c12030430c144c2870001832000811c114308305540c0c21430943cd2821430c00811c24d238e38820220305134d0801430554020810401c304f34d2c114340114e0011c13c40830c14cf14300018304e3420c15913440450c255540b0401831460811c149038e3450c134c0831400811c149038e3450c10c008334117304820004704d3020c110008320e0011c134c0830d55502c30060c29417414412460811c12ca0830450020c90020473417c15411800811c618204717205805c05e0460020471860811c5c812400831c230b2431030f70490820c70481c60c30440820c22850c10450c13830830690590420810c70841041001430081020c40471420c11810430c5bc1, 0, 0x2800831c130c30b2c90820090c138910404104000000b0c60020c704e2440820810480d90453800c70471420c13c708315249248e38e38514514400000044304d3020c140c30c2c418314f3cf3cf2cb2cb2cb2cb2cb2c30c30c30c208208205c0c738e30c24908208028305249249234924800a0c40020c70513cf34d3060c140e38c0850c150f34b0450c14d34d338c28a2490c50020c704c1020c13cd2cb0c50c1080083068045cc11400831c11820830420020c25503030850c35143ca2840070c30810c705038e0c30943cd2811430600480020c70943cb10214309338c2431437c120e0031c130408304c2c20c250f2c40850c34d33892430470c33010c704c2c20c130a0c01030d34ce2490c11c3179052045e0128c0431c12480830d13071000000080c90020c708d2c81001432400831de05c045d011800831c63010c70420420c3e0164124e0031c12890830523440c20860c12030001030902c610114318c0431c10c00836411800831c20020c717705c045d811750460020c71c00831c11840830480c20c13420830690459c1, 0x1080c21c12c71c718318304f2881821430491c51451041c30cd3481830c11c31400c01c11c61030c12861861450c70c11020430c104008306804a20008704b2420c11830830c13ca14208104120304e2810040c32000870491020c12c10830430820c12c91860410470c820008704b2420c11810836011400c01c11c30830480820c80030070480820df0460030072400c01c5dc117404420008704f34b08214304e30204114305234b0401432c00401c23cd34d2020070c14ce3030c21830c00c01c11c60430c5ec15812080021c130a0831480021ca05d04584178138124e0021c130a0830470820c140b1830410470c11c20831400c01c11c30830523491011432000c01c148d2440450df0460030072400c01c5dc117404538008704f2cb1c114304e2810001432000c01c15503050450c300300705238e0c305644d18114305030c3082071c317904900300717405604338008705238e2890060c5c0120e0021c12c908360116105504600300720e0c21c12070830460820c5dc10ce0c21c11c608304a1860c31790428810a5045e81, 0x408308704d2492482041c30470820c12c92471c418304a20618114304e2471401431400c11c124508304c28820414304b1c71c60c60c10810831460c11c12860830492020c445144c1451440822830410020c1081083172041a012820421c12c90c30c130a0830513071c30410480c14060832400c11c11040430c148d2440c31830513030820060c63030876417811860c11c10c20830470820c91830470451020c128908305248d2081020822430470820c5dc118c0c21c83030870492020c5dc114c0c21c12461030c12480830450820c5e411660510480810870923440811430c20421c130008304d2c80820860ca04908108704b2420d904908308705130a1c20860c60830876417811820c21c818304704a2420c10c00832000c11cd045dc10c20c21c12c92430c5e411660418011780433030870492020c11c40830d040b1861011c30460820c83030870481c20c12061030c11c30837c118c0c21c11c50c30c93030870470420c11c60830470c20c5dc117404b3000870481041030460d0042841, 0xc0420c704d2492001430481c50c308b1c718014304a2081861460c42ca2492471c71c71c704d0c23481840450c31c50c30810470c700308704a2420c12c90830502020c13ca0820401832800c21c144c2841031830502c30c30801c31800c21d905c04700308704c2c20c134b0830522820c144c1010050c80810870470420c134b0830522820c308108704f1040c30532c60c304d2491421432811660490030870513081021431800c21d905c04818008704b2420c51800872810c00c21c13082030c12c92470c50c5e4117304d04d0030870c10820440810032811030023011010430450811411412c40830c500308709234b20114317304800308709130a1c21437c13000831c12891841030522820c144f0830c140d3080450c5f013420421c124608308c28a2880c60c808108704c2ca0c308e2430c20060c148a0836012480021c130b08304d2c20c12480830512420d90460030872400c21c11c408317705c045d013010831c11c608304b1820c238d34c28a2852033800c21c228a0030c038a1440c51011820030c24513070c018317c04d0030870cc0c20811430902c91c414334110e0021c12071830c13c708316e050056045e81, 0],
   [0, 0x14b144080143, 0x14b144080143, 0x14b144080143, 0x52c4080103, 0, 0x52c4080103, 0x52c4080103, 0x34c0431c14cc2830c114308304a1420c140c2470c50c12cb2cb2ca0c308000b0c11020030c33800c70491020c13c81830c138c2851030a504d2000c70491020c128608304e2820c30430420c1a8124c0401c11440830512880c304a0c20c13c920610304e2050440c900200704c2020c14091c30c128924918608208204b0c12010837014080031c144e2030c12c708304a0020cf2000c70491820c5fc13ce0031c124608304e2871440c5f81161045f41, 0x70830470451020c114208304f2060c304e1420c324e0011c114408304a0020c13c81830c13850830d604918204704c2020c140a24710304f1830c30420020c900204704b1c20c13c81830c13850830cd05c0430810c70490020c12800030d00810c70503470c304a1820c68011c60c11c128608304e1400c37813cc0431c13470830f8045a81, 0, 0x2800831c12c708304f2060c304e2c50c304d0020c90020c704c2020c14091c30c13c91811030480020c90020c70430020c144a2030c14071011030430020d12000c704f3060c3135043bc106d0510020c704d2840c304c1440c40c1a41, 0x2400c01c128608304e1c50c304d1000c30460020c32000870480020c12400030d020008704f3060c30491420c684144e0c21c138b1430c134918410317e043bc1, 0x918304704b1c20c13c920610304e2050040c10400832400c11c128608304e1c50c304d1010c33414020421c140d1c30c12860830c20421c118008304a0000c317604a18304704c2020c140a1030c13c60430c10810837813cc0421c13470830f8045a81, 0x20030870490c10000060c900308704b1000c30502470c304f1800c37814800831c22cb2041040470c230c1c30050c100204110138b1430c68c12800c21c128608304e1c50c304d2840c31a205100308704d2840c304c1440c40c1a41, 0],
   [0, 0x850800c3, 0x850800c3, 0x850800c3, 0x1140083, 0, 0x1140083, 0x1140083, 0x1060831c11410833400801c11c50830460020d10830070461020c690158150c0431c10400830450420d30020070471430c30450420c1c8110c0431c10c10830ef044d41, 0x3020431c12c608304a2450c40c12420830534020c30471410001430470c20c350c0031c11010830430420c11c30830a804d38004704a1c20c11c20430c11840830fd04b0820c70490820c12000833400811c12060835813400811c12880830490020d108304704a2020c12470430c69814c00811c12040830730469410c00811c5cc116c0510030470440820c4d41, 0, 0x3400831c11820830450020d63800c70490c20c12000835880031c11c408313504d0020c70470c20d60500810c70471420c11820030c69410600453010c70491c20c12870830460020c11800834020431c120608304d1c714214308c3050811430600430020c70420020d50020c70461020c2cc11a7041ac1, 0x4000c01c12060830470820c14040401035ce0c21c11c50830460420c3bc158e0c21c12080430c11c30835ce0c21c10400836ce0021c26554450050c10020411024d330b2cb0070c13400030da0810c707e0563830870471810c31ab0590810c70d041040f0800080c6a810fd058301087178046a4134e0c21c12050835811a804b0010070440c00c310c0421c10c10830ef044d41, 0xc00c11c11820430d00030470481820c11c30830c120208306b0450030470461020c114108358150c0021c10c00830480c20c118008310c0021c11430830ef04300304716c04f0030471ac044d41, 0x7060021c12800830400903830c408008c0440c12411411c10830470c20cd0030871060021c10c20830ef0530030870482030c31ae0550430030870410000c317304d0030870460820d81800870ef046a413010831c11c50836c60021c11c008304008904404d1c71421430ef0580000870461810c31ad0430030870420020d50030870461020c2cc11a7041ac1, 0],
   [0, 0x471000c3, 0x471000c3, 0x471000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x600830070513020c12060830471410c30490420c14880030dc00200704f2820c12430030c24890c20450c29017c00801c6c017800801c29811000801c28816000801c6bc17400801c12480830481820c12c80c21030470820c1a41, 0x7860811c13070830502c10c304a1420c31060811c12c808304a1420c59817800811cd05d00204704a2420c124708304c2440c40c12030837460811c134b2830c128808304c2890440c12891030c1243083172041a41, 0, 0x40020c70610020c70471820dd0020c70481c20c12070830bb041a41, 0x623010870420420c12020401031000c01c12010830e60418c30431c14c60c30c11c50c01030460020df00300704b2050c40c14441020411830a105c0030070830420c13070830460c00c31b305b00300704e2c90c304d2c914214304c1c40401430901810040da2400c71240418c11b20419030431c18c20431c10800830460c20c3d010640010c704a1420c6c416c00c01c138b2430c234d34d0c208208028304c3071c20411c30901810040da2400c71240418c10644010c70460420c12070837800c01c39810a1042981, 0x19000031c12850837860c11c12050830513020c304b1420c3f410633000c70420420c59817800c11c11010833410644000c70461420c6d01, 0x40030870610030870471820dd0030870481c20c12070830bb041a41, 0],
   [0, 0x481000c3, 0x481000c3, 0x481000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x50c0431c11400834c00801c13070c20850c1c813400801c11420834413400801c11830830450020d10830070450820c69010a504530100704d2420c13000830450020d008100704b0020c13860830c11c60831a60500020070450c20c12880830c00801c110208306c04d0020074415400801c1dc11a7041b81, 0x50020470440420c10c108358c0c11c134b1430c12881011030f805518204704d2420c130a1030c114108307104c0810c70440c20c13c70c30c13ca2890050d43000c70430400c30a804d38004704e2820c3f413460811c134908307104518204704c2020c5cc13400811c5b0106804e3800470440020ce2000471b1045841, 0, 0x660020c70c204010304414124114204f0450440c20cd3800c704e2820c29413400831cd0419400831c10810831b604e3800c70440420c58411400831c5cc110e0031c150c0430c11c00836c00831c20400c20440c008d0440c204010f0440c124114604d04511338e38e30c30c30c30c0c12c30830a205b3800c704e2820c12cb2830c130a0030c5cc16000831c12480830630442000c704a2060c3135046d41, 0x38e0c21ce2030871350450030074413000801c11830830450020c438308704b2470c31a604420308704a2060c3135046d41, 0x50c0021c11010830430800c33060811c12c70830491020cc0020470491020cd046a41, 0x671800870470020cc0420c70471820c1f01, 0],
   [0, 0x3491030810001c3, 0x3491030810001c3, 0x3491030810001c3, 0x145102040143, 0, 0x145102040143, 0x145102040143, 0x1a060831c40c20401440440c11c114604a0451413411411c408304f2c10c304e1430c320e0031c11420830491c50c35412060831c11800830481820ce0463010071820401c69015811800801c70020070481800c30491420c13440830690493010c70490c20c12040830471430c30ef059041a0c0431c11840830450820c3dc1, 0x1a400811c12881861030440420c134508318e0011c10c20835812420831c11c10830491420c12061430c13030836411800811c618204717205c041a0c0031c11840830450820c3dc1, 0, 0x60020c72400831c12880830491c60c304d1820c11820831770510020c70471430c40c1a400831c11c60030c120408304c0c20d9041a411800831c1a400831c11c50030c120408304c1020c1a4144e0031c11c50c30d12000c70471420c4d41177043bc1, 0x2080021c40c20440411040c20401430441411811420490451013011411020830491c20c92000870450c20c12870830491c20d90451820c704f2c40c30491820c134508306904900300704a2020c138308304d1820c60030076415811800c01c900300704a2020c12471830c13460831770483010870491c20c12050830471440c30ef055041a0c0421c11840830450820c3dc1, 0x6a0000c70420020c30810042011030460450811c11411400832400c11c30810042411040470450c12011412471830c134608354118c0c21d90461830471800c11cd04900304704b2420c12881c30c13870832460c11c12c908328a28a28a2492492482082061041041140c1387083172045dc12060011c11c00830480820c11c50830ef05c041a0c0021c11840830450820c3dc1, 0x1800c21c900308704a2020c12471830c13460830460420c5dc12060021c11800830470820c11840830ef041ac00831c11010030c11420830c5f01, 0],
   [0, 0x71c5081000183, 0x71c5081000183, 0x71c5081000183, 0x460c00c3, 0, 0x460c00c3, 0x460c00c3, 0x10c0083, 0x10c0083, 0, 0x10c0083, 0xc80031c12430830461020c11010834080031c12020830440420c6dc12420401c12480830481420cd1820c708a28a2480c60c3bc1781, 0x100810c70481420c30c20431c12050830c5a415cc0031c6e010690030470460810c304e2800c32480011c12481830d12000470ef042841781, 0x938008704a1030c30490020c12460830470420c938008704a0020c12870830450020c1a400c21c1bc11b905120008744e0021c228a28920318316e043bc1, 0],
   [0, 0x470c00c3, 0x470c00c3, 0x470c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x6a2020c70420420c12450832000801ce0452000c70430020c53800c717e045841, 0x110830470450020c30810041c110204504510120114104b0450470420c90020470460420df041a820831c13040c30c12c708344106b3010c70430820c12860831ba041a8c0031ce041a080011c140c0030c90020470440820df0513800470a5043bc1, 0, 0x1b0e0031c12c70830440420ce0020c71790450020c70810030811010490450012c114d0020c70512420cd0480020c77c13812400831c144d0030c1a0e0031c11410831a10480020c73810c00831c12c91830c11820830450c20c120708358e0031c12061430c5f81179043bc1, 0x80030073400c01c14080831790490030071740452000870430020c538008717e045841, 0x1b800831c12010832460c11c20400c30440c204010c04410120114304d04504c2020c11410833460c11c13080830491c50c3179041c4106a3000870410020ce041b420431c1801, 0x6a1800870430420c1a880021c12450830f8041b400431c5b01, 0],
   [0, 0x470c00c3, 0x470c00c3, 0x470c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0xce0031c11c61030c110108340e0031c11420830470820c68413460831c230c30b14018334e0031c29417010680020070481c20c118108304a1861801432400801d1002007069046ec1581, 0xe3000c72460811c12860835812460811c12c70830410020c90020473415414400811c11850834460811c2289102082183172041a41, 0, 0x680020c70471820c114108304914514014306c2000c70440c10c304008404408100310110204904514128114138a0830682000c70460820c15101030c3bc106c0020c70461830040c20400d12830c404118114504a0450430400c32000831ce055041b000831c12841030001832000831c12830833812000831c104008304a0c20d13800c717e043bc10683000c71ad046f0106c3010c704b1c20d20490020c71740510020c7069046ec1, 0x40e0021c11420830470820c33800870481c60c30440420c5c0134c0421c234d34c1801833480021c1a8134e0021c29417012400c01cd2000870430020c30810040c11040c204014a0440011011410460450c11c11412c00832000c01d50550020070481c60c30501c10c3069046f41581, 0xd3000870440c20c30460020c1bc00031c12840830430820c294106b0020470450c20c6f810800c11c11430830491020c904d18004754106e0810c70471040440c11861030c018304008b2410041020490450480800c320c0c21c110108304d2420d104918304704c2020c5d0106c00304716c041a8c0021ce0419c20431c120408304f2420c5a81581, 0x680030870471820c11410830491451401430700420c70700020c7081081044081003141104049045081381146fc12000c21c20400c50440c204010b0440c120114104d04554106c0030873413060031c14830830c138d2821030ef049003087174051003087069046ec1, 0],
   [0, 0x460c00c3, 0x460c00c3, 0x460c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x34c0431c110208308a28a2440460c90020070430420d60432000c70480420c11840832400801c12400834080031c58411a1041a81, 0x58c0031c11c10830420020d00810c70c20431c5d815cc0031c78011c60c11c918204704c2420c10400832400811cd05505e04900204706c18204704a1c20c1c415420431c11c508316a046f41201, 0, 0xa0020c70491c208014304008b2861041013470030c1b080031c13090830460400c30682000c70470820c144d0830c3bc10683800c70450820c11c10830513420c32000831ce0550490020c71740510810c70f7047841, 0x34c0421c110208308a28a2440460c80030070440810c32400c01c12410831740560432000870480420c11840832000c01c12400834080021c58411a1041a81, 0x160000870440420c11430030c1b420431d508108704a2020c12030c110316a04908308717404b0010c70481820c13c90831e20510830870f7047841, 0x20030870440410040d20020c71a304e1800870430420de041c010831c1c000831c6fc1381, 0],
   [0, 0x2143040103, 0x2143040103, 0x2143040103, 0x6cc0421c124608308e3892491450080c12cb2030c240c1011030491020c18080c21c24cf1c61801830810030c110004e0450471020c140c0c30c12440831e70440810870460810040c12060831e605720308704d0420c20400c104408100320110304d04504a0c10c30491020c430108704a0c20c12440831e404e20308704c1420c12c608306700100704b1c20d104b0010071e504420308704a2881c61430491020c4a0158107b05720308704d0420c20400c104408100320110204d04504a1430c30491020d000300704d2c20c13080c30c12c40830901c40440de20308704c30a2481430912050c40c128508312805604c20008704c2420c12c91c30c12880c21030491020c30480c20d10500030070491850c304c2820c12c70c30c114108308f1830440cb0010071e505f3010870480c20c3bc11e40478c1, 0, 0x1c460031c130a08304b1c20c21440030c13c90030dc18008704d2400c30c20031811030810c80441011c114304d04504a2020c12450830a404d00308704b1c20c12880830491430c304e2040040d604b0010870470820c7a810c00c21c134b08304c1420c11440830470810c30491020cb0010870491020c7a813400c21c11030830491c20c13820430d604c0420c704e2800c304a0020c204238c10310200228110004304504a1c20c12470830481850c35400c21c12880830492460c30480c20c2ec11e9047a01, 0x1c800c21c11c50830440820c12440832c00431c10c10030c7a814400c21c11430830480c20c1bc10670010c70440820c11c30835814400c21c10c10830491020cb0010c70430810c31e70419c00431c12040835811080021c12410830481c00c304008c2820c40492471851430480c20d508108704a2020c12450830480c20c2ec11e9047ac1, 0x1d060811c20400c80440c204328110204c0451813c114130a0830490020dc18204704e3020c124708304a0820c144d0430c29017060811c13cd08304a2020c23ca1030c12080430c11010830730020c70480c20c34102c81031f2047c416060811c114108308108304408100320110404d04504a2020c11430831af0572030470481420c23020430c22cb2c41010070db1820470440820c11c30831f0047bc12c00801d60418080c11c444d34d34d34c2cb08b0c240c3030450c11450030c41820470470420c130a0831112cb1021430440020d720304704c0420c20420811020400c7044081301147b8106304420304704b0820c128a2071850c11410832c20801c12880830491420c7b415815c80c11c13810830810030811020400c90440813811411430830451020c32c20801c134b08304c0420c10c20030c1d020c01c120408304c3090c30912cb2cb20820408a0c4a015813080011c130908304b2470c30480810c30440c10c34412c20801c12c908304a0810040c12450837c60811c12450830ef047b011e3042f01, 0x40800470490c20c304c2820c304b2420c1c4c0031c130a0830c14410831e705c3000470962892470460c20400c30440810032c110505004504d2861040c130a08304b2c80c304a1820c29013420c11c24851401030412050c31012880830491420d604508304704c2020c12c90830460820c12450430db08304704c2820c34092492491451451441041040410530c128a1c30c12450831280428812c00811c7a812c00811c12050401033030431c138a08304d2c20c12040830880420c12000830492460c30cd3481440d604c0c10c704c2020c12c90830460820c11420830482050c37cc0011c3bc11e40478c1, 0, 0x720030470460800c34000811c12470830420420c300204704a2020c12491830c10810831ec04420004704b0c10c304a1820040c10022c60840482061441435400811c12470830480020c2ec11e9047a01, 0x1918304704b1000c30400871021012470830482061441430470c20c19c00c01c11c30830bb0418cb0031c23890830c11000830460420d93800870810020c100228708404008f28210100208110110208304a1820c7d410635400c708d3400c30081400c404008d2021012870830635000c704b2020c22871430c7d011eb0418d20031c234d34d3040c70c128708304f2c10c30881430c31f3041c460811c130a08304b1c20c124208304f2c10c308a28a28a2892082041000003c30642400c707a053045841, 0x750c10870533c91040c238c18310304b1c71440c12870830c12450830713000870440c20c30461840c30491420c6cc10670030470860c10410001c30481020d604b0030470410000c31ea041d800811c12030830491c50c308e2020440c11c50833030421c134b0830481020c12c80830480020c12491830c120408307700304704d0420c13010030c20400c80440c1341141dc50431c11800830810032c110605004504d0c20c248e2410050da1400c70924891840411c317f0479010760420470420400c308100320110304d04504a2020c7d816830031d3043bc11f10418c1, 0x3010811c12860c30c12460830481820c11c51030c11830030cb08308704d2c20c13050830c11000830670830870460420c12c90835816820021c11440c010304008104405134b0c40c12840831f804b00308706f04b0030870770830870810020c100234708404008e2421012c908304a2060c30492460c316e045cc107504204704a2860c014304008b1821012071030c11c508317c047dc1, 0],
   [0, 0x491000c3, 0x491000c3, 0x491000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x3c00c01c130308304d08208014307800200713604c0020070530c20c148b0830c12ca0c30450d104f0030070440810c30471c30c30811c30400830440c208a0440412411450510455400c01c120410110304008104404008b04404f3450c31e904d0030070520c00c30c20401111850441000440451414411419c00401c11430830c14410830e7051041dc00401c11440830502c20c11c1083166041e000801c4d812cc0421c12c108306d041e000801c11410030c1e820431c13810830460820c19c20401d1041e4c0431c124208304c2c20c7f810673010870e804b0010071fd047f013410670810070c108e0440c204010e04400128114304c0453000801c15440430c12830430c3a0107400300705138618014304128710310408100300110404904504e1020c134508307400300704e1020c13450830e7041ec00c01c13410830c20030411030810040c11020470451013411413020831fb0458417880c21c130a1c30c7e81128047e41, 0x3c60c11c134408304e0c30c114304c1020c1e060811c134808304c1020c4d813000811c22c30030c148b0830c12ca0c30450cd041e0c0421c144c0830480820c22c71001030793000c70480820c12ca0831fe041e400031c13cf1030c15880c30c15480820050c19cc0021c78410e80541800470492420c30440c20c14430820050cc00204704e0820c6bc107720004704f2820c138c2830c88412200419c60011c13410830440420c7e813c60c11c15051421030440c10001430400850440c208a0440010811460510450502020d518304704b0810440c30820c11010021c11030823011020440452014c11416120c30c13451001030502020c7a415460c11c148d08304d1440840c13000833460c11c15830831ff055041e060811c13ca08304e1820c4d8107730008704b2420c30a204c1820470562430c30810850440c208504408100324110308100438110300240110504f04518144114140b0830552c30c304e28618214304d1420de08308704e1820c12c80830e7044a01071047e41, 0, 0x750020c704b2820c110008308c2c90410460cc0020c704b1830440c2ec144c0c21c12020830410020c1c8c0c21c13c70030c894140e0021c14ce0830440c20c14491430c140c2c30d33800870461020c14840830512450c30500810c32240553800870513020c13050c30c13c70c30c7a412230419c20431c13450430c5b013000831c3a010710020c70503c20c15cf08305038c0c30553420c30420020c1ece0021c11861851450070c204238d2831012410830c20810440c204010f0440412c114404d04504e30a0c3222041d0e0021c138c2830c134b2030c1b417880021c130a1c30c7e81128047e41, 0x7100300704d3020c150c08304d2c90c304c2881c40c12c70430cc0030070470420c2ec107100300704a0420c30820c110308100440110504c0451013811413440830543020c134b2430c130a20710307504200704a0810c30bb041e010801c1e000c01c898107500300704a2420c4a010e8047981, 0x1e420021c14070c30c20400c40440c208b0440c10900440c204011004410130114504e04504d3420c30544010c30533c20c307100304705038d0440c30820c110308100440110404c0451413811410c00830543020c134b2430c598107100304704f3820c158e08304f34b0c304e3090840c11400833070811c144c08304e3420c13450830440820c1345083172043a013060c11c13890830490c20c13040833000c11cd042ec10751c20470481410040c10023cd2c310110308304d2020c12820430c12c308307a0000870430420c10c00833060c11c13890835413000c11cd041d400c11c130b0830430020c1d460c11c134c08304e2420c1345083172044a010e8047f41, 0x1c0420c70460810c30511c20c1c400c21c13ce0830563820c13440830c150c0c11030530c20c1c400c21c140f0830573c20c140e3030c13cd28110304e0420c40420c70460820c89c14413000c21c2ec10e8041f400c21c11c20836470031c30822c110100240110200240110204a0451013011413cb2830c28810740420c704e0420c8a8107e1c00c704e2890c307d0030870450820c254b10404104020307c00308704f34b0c3229041c4122804c0030870440420c3a0107500308704d3020c13820030c1c400c21c13ce0830563820c13cd2c30c138c1021035413000c21c2ec17810831c89c11b4042981, 0],
   [0, 0x840c00c3, 0x840c00c3, 0x840c00c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x4c00801c11860811030430820c12470834000801c124108304c1c20c8ac107200300717b05100300706a04d0020070440820d10510830070a5051303007481, 0xd3800470461400c30c20401080440810033011020430450412011412070833400811c5b015800811c134908304a2020c30490420c120508344c0c11c5b015c00811c128608304a1020c1e813800811c118308370117c0450020470440420c5cc13480011c12480830420420c11840833400811c5b010723030470f8045e01, 0, 0x653800c70461000c31400831c118408317304d0020c70430420c6a015800831c12860830450c20c11420830460c20c33400831c118108370140c0431c12890830430820c12480830cc0431c128908304a2070c30420420c5e0154c0431c12070830481850c30b3041c81481, 0x1400c01c11830830410020c11440430c19c20401c11010830a50419cc0421c11420832c00401c11c50430c6c4107800200722b041e8c0431d2048b01, 0xa01800470540820c11c50830461030c307f0030470461020c8b413000811c11840830912c30401431a90419cc0021c10810830450c20c50030473811660419c60011c114308313504e0030470c20401040440c008e04410114114204a04504b2400c307a0800c70450c20c12450831a404d00304716c041dc80011c12480830471800c33810660030470f60419400c11c6d81481, 0x650030870460c00c31400c21c11c60c30c5cc13400c21c6a010710420c70ce2cb2cb2451480c148a0830491c60c30481c61440c11440430c5f010a01800870492060440c11410833400c21c6a013400c21c19400c21c6d810f80442000870481c20c1143083069045e81, 0],
   [0, 0x481000c3, 0x481000c3, 0x481000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x103010070450020c20400cd2c210704a04504c2020c12c20830481010c30461420c42020c70461420c5e81, 0x1c8e0c11c12c61430c114108344c0c11c114108316c041e0c0431c13080830461420c11c00830773000c70420020d538004704c2020c114408307704f048b81, 0, 0xcc0431c134908304c2890c30d12cb0c21430451020dd0020c704a2420c11010830460020d03010c704e2820c34cd34a1050c11c60830470c20c1a011a50560020c70491420c11010830460020d03010c70503020c11420830492020c12450830cc0431c140c08304f3050c30430820c12070831780553010c704e2820c134b2830c11c60830b3041c8107b3800c704a2070c31b5048bc1, 0x7a0810c704a1030c30060c004a2071841012010830440c20c19c20401c30423011030810043011060490450412811411440833800c01c1a0144107a0810c704a0820c11820830451020ce00300744107b38308704a2070c31b5048bc1, 0x1e820031c12c40830c11c40830461420ce0030471660419800c11c11850830f604b38008704c2020c12c90830440c20c1c417800c11c30810042c11050480450812411412881801030440c20c6d41, 0x7400c21c12070830470020d70030870481c20c11c10830680442000870461420c5e81, 0],
   [0, 0x2144040103, 0x2144040103, 0x2144040103, 0x840400c3, 0, 0x840400c3, 0x840400c3, 0x43010c70491c20c11830830c11840830430020dd3010c70481820c110208304d1020c3dc14400c01c11420030c10022060840461020d83010c70480c00c30400830440471420c11430830ef046a41, 0x1d3000c70491430040c10022ca18310118408304c0c20d10030470810032411020460450471420c10c00834460c11c114308010308100320110204a0450481820c12040833c00811cd041b81781, 0, 0xa10020c70840400c30400810440420420c11c50c31031400831c12c908304a1c20c11c40830c11400830481420040d52000c70892430040c100230a0840471450040c10022870840400820440481c40c30b3048c414c20431c10810830471420d50020c704a1c20c11830830430420c2cc13c00831c8c010740020c70471020c13450831b5046881, 0x430108704a2020c11c40830c11c50830440020dd3010870470c20c30450c20c13850830f705d0010870481820c110208304d2461040c7f413480c21c12470830492050c30480420d50030070471000c304008a2021012050830461040c30b30583010870480c00c30400830440471420c11430830ef046a41, 0xf0030470440400040dd3000870481820c110208304d1020c3dc13c60c11c11030c01030810032880431010420450491420c120108306718004704a1820c12060830481840440d50583000870480c00c30400830440471420c11430830ef046a41, 0xa018008704c2020c12430830440820c120508310e2481451420880c10c00830a100308704a2840c30c01c304008c2c60c40400800440471430c40c3dc16c60021c13070430c20400c10440c204010404414124114304f04504b2420c12491c71030491820cd00308704b2420c12870830440820d605500308704a1c20c11830830430420c2cc13c00c21c8c010740030870471020c13450831b5046881, 0],
   [0, 0x850800c3, 0x850800c3, 0x850800c3, 0x1140083, 0, 0x1140083, 0x1140083, 0x288c0431c13420030db3010c704a0420c20400c20440c20430811030810043c110304404518144114134a08304d0420c8c810a23800c704a0800c30a50428880031c12830030c1a816060831c11c50830c11850833010a03010c70491820c11000835810a03010c70491820c110008360c0431c11840430c11440830ef045e01, 0x1300204704c1430c304a1820c10800830490c20d10830470470c20c13090830490820c3f413400811c20400c80440c12411412c80830480420d604280c0031c12881030c11800835ce0011c3bc122b0552000470440420c20400c10440c204010e0440c110114204c0450491820c12820834400c11c1246083068044d415400811c138608304d0400c360c0031c5e010652000475814400c11c11c50430c1a010773000c704a1c20c12820830a204f002047233041a81, 0, 0x1b0020c711234d34d34d34820820c0c13020830480420c53800c704a1c20c134a08304b2020c12420830460820c1a011420431c12c80830460820c43800c70471020c12c91830c6d411a605e3800c70810033011030460451013811412050830491020c12c20830470420ce3800c70451020c304b2020c12030830471420c30680458411080031c134408304c2870c30460020dd2000c704c0c20c11810830ef0500020c70410020c1a015ce0031c10c20801030400881c21010c00834000831c5cc10740020c704a2420c6d4107c046881, 0xa23800870c204010304408134114404f0450460020c12000835ce0c21c1a010a22000870471820c11020030c1a810a03010870491820c12410835810a03010870491820c110008360c0421c11840430c11440830ef045e01, 0x4000c11c12410830480c10040c1e000811c12c30430c8ac10a018004704a1c20c11400835810772000470470800c30481420c12461030d20419c60011c12071030c12870830460820c110008360c0021c11840430c11440830ef045e01, 0x28020421c11c40830491820c12460830461010c30450020c28c00c21c128a0430d00030870410020c1a016060021c12880030c11420830420420c11c60834000c21c5cc107400308704a2420c6d4107c046881, 0],
   [0, 0x2142040103, 0x2142040103, 0x2142040103, 0x820400c3, 0, 0x820400c3, 0x820400c3, 0x1080083, 0x1080083, 0, 0x1080083, 0x1400801c11c60830450020c11810830a22000c70451010c31610510030070880020c004b1000c40810840c10041000460450671820c704a1820c6ec110c0431c11430830ef0440810c70451020c690123405d3010c70450820c3dc1, 0x18000c11c12c708304c30b28514304b0c20c148a0801030490800c35400811c14c308304a0820c11c408316c0560030470491c20c12071830c598160c0031c10c20430c12c50c30850c8d015460811c12871830c12470830440420c1c414460c11c12040834400c11cd05f05d3000c70450820c3dc1, 0xa01800c704b1c20c12061030c11850830c92041040820480c10c00830461020040d50810870430020c10022011011430830c12840830430020c1c800c21c11000830e204e2000870482071001430400912c40c40461850801430400870440410020c1c800c21c38815800c21c12481c30c5e415410770010c704a1c60c30470420c59810780020c704b1c40c30420420c11030030c29400c21c308100414110308218110304a045041381143dc106000308704d1420c148a0830492030040d60560030870481c20c35414400c21df046ec10720030870410020c29000c21c5e41235043e81, 0],
   [0, 0x2ca1440c10001c3, 0x2ca1440c10001c3, 0x2ca1440c10001c3, 0x2ca1030810001c3, 0, 0x2ca1030810001c3, 0x2ca1030810001c3, 0x1e000801c11861030c11850c30c10c008374c0421c11430830450820c3dc1, 0x781820470451430c30451020c374c0021c11430830450820c3dc1, 0, 0x120020c70750020c70471820c11400830450820c4a01, 0x3000c01c12481000050c11010830481420c11c61030c11010030c1d400c01c12480830470020c11c40830461010c3128041e000c01c11c71430c12020430c330c1440c11830a618008704e1800c30741c20c72250418880021c22ca2471050c8dc10ef048d81, 0x3060c11c12ca2400050c11010830481420c11c61030c11c10030c1d460c11c12480830470020c11c40830471810c3128041e060c11c11c71430c11420430c330c1c50c11830a600108704e2400c30740420c72390418820421c22ca2471050c8e010f7047dc1, 0x1200308704b2c81c20060c1d400c21c12070830460020c118308304b2c81c50860c4a01, 0],
   [0, 0x860c00c3, 0x860c00c3, 0x860c00c3, 0x1180083, 0, 0x1180083, 0x1180083, 0x1f1820c704c0420c10020411020400cb0441413811414490820450c11400836cc0431c130a0830471c50c305030818114317305b1820c704b0020c20400cb0441413811412c908304a2060c30481420c59811000831c124008308100324110304c0450491c20c328a28a2461042031ad0530020070461420001434420c01c12880830480020c294144c0c01c12470830471400c3481581, 0xd3800470470020c20400c904414128114130a08304b2020c11830811030450020c11c10834c00811c11c404110316c041c820c11c11430830491c20d100304704b2420c11850430c32ca1c51450c4d410723030470440820c12060830f8045e01, 0, 0x30020c70430020c20400cc0441413c114130a08304b2470c30c20431c13880030c20400ce0441c144114138c0830933490c40c13881c30c12420831780530020c71ab0550810c70892010c30471030040c20400ca0440c13411414060430c12c51030c2cc15400831c20010c02871831012861411030420400c33400831c12c908304a2060c30420420c6a015813400831c130a08304b2040c30490420c12020030c33010c704c2820c12c80830471020c30470420c5e0154c0431c12470c30c12460830451020840c2cc1481, 0x1e8c0431c12c41010050c10023080431012470830471820c21c61040050db3010870440020c20400ce0441414411411030830492450c304c2000c360c0421c12800830430820c12c30c30c5e0160e0021c124408304c2820c12820830c8ec10a03010870490820c120008304b0820c10800835810730010c70503090c30533cf2cb0c11c30470020d83010870cf3cf3ce2c92480c130a0831a904b00100704d2c20c334a2080450c11c60835814c00c01c11030430c10810830743010870430800c304b2420c3bc10fd048e810793010c704d2c20c32070430c22810830492481840c12071c30c12071830d2047801, 0x4c00c11c124820010304a1c104114304e1800c30730800c704e38e1810460c24430030c20400cd0441414011412c80430c148e28210360c0021c110108308108204408100330110404f04504c1c10c31a905b3000870482010c30513491c114317305b1800470481020c128708304c1850c323c0428060011c11c10830460820c10800835810b405420004704e3020c134a08304a0c00c304a2020c11c00830470400c33400c11c130a08304b2040c30492020c12070830c5b010650030470481820c30471820c6d81481, 0x1e010831c11c50831080021c13061850050c10023c408100510130308304b2420c12880830c12460401030471820c1c410831c22871830c24091421030481820c32471c71c51430c32831e0045f01, 0],
   [0, 0x1140083, 0x1140083, 0x1140083, 0x1320308704c2030c304e0c30820860c12010830510400c36000401c12ca0830480420c11c60821030a00010070ae04290107f00300704510410014304008c2470c408138114138c0830530020c28000401dc0010070553030c304b1010c31380429011000401c20400c404408130114104e04504b2820dc00100704c2c20c12ca0c30c29015000401c10c00830ae0428810670010070740010070480c20c4e011a6043981, 0, 0x1d460831c110308304d1c20c30523090c304b1c50c30761800c704b0c20c130a0830470820ce0540010870470420c11000835000421c108008306f0010870bc0419c00421c68817000421c128908304a2420c4e011ec042901, 0x6c00431c13830c30c244b2cb2c30c30c308204d0c15460030db0010c704d0820c30481420c5b014080021c12420830480c20c304b2820c6d016000431c12ca08304d1040c40c39810a00010c70ae041dc00431c7bc10670010c74460c21c8f410722030870f8048e41, 0x1e880831c11810830480020c1fc20c01c13cd0830540020c28080811c138c0830a4042b815080811c134b0830450420c1ec134c0c01c12c90830a104d08300704a2020c6981, 0x1d4c0431c14060830c12410830542c20c400204708100314110204e0451c140114134c08304d1420d40020470ae04e0540020470861800c300f38b00410100204111800204704c2c20c1304083138046bc107400204704b2820c12c30830670020470ae0468811080011c12430830492020c14480831b10540020470470420c110008306f0020470410020d40020473817000811c128908304a2420c4e011ec042901, 0, 0x280c0031c12c90830440020c280e0031c4dc1, 0xa0003007, 0x5000c11c10810430c11430401037000c11c12ca08304a0c20c12c92421030481430440c4e0107534108709028a28a10410410408134304c2c00c30753410870490820c490107500204704a0c20c12ca0830470020c18010a00030470ae0428000c11d80030470492020c4e010e60418c1, 0x751c204704b1020c12c50430c12830030c28020c21c130a0830430020c28000c21c1bc1381, 0],
   [0, 0x850400c3, 0x850400c3, 0x850400c3, 0x1140083, 0, 0x1140083, 0x1140083, 0x6060831c138a2461030480c30440c288e0031c144d2030c8ac160c0431c14ca08305238e2490460c29c80031c11410830523890c323f0429c80031c11410830523890c37cc0431c5e011e3044d410a03010c70492000c30440420c19400801d205605700200704a1c714114304008204404008904404a1420c12051000050c10c10833cc0401c12050030c10c108323e05d1820c704c2071040c12cb1c60c31831a6041a41, 0xd00204704a0020c11000830850020c10022011014480830450400c354e0011c120408322e0419480011c12410030c6c414400c11c11c40430c11c30030d50020470440420c13420030d83000c70532820c5e011a90419480011d60510830470420020c10020c11011c20401030fd0429000c11c1100083069043ec1, 0, 0x5420431c130c0c30c12050830650020c70f80440020c704c2c20c10c00830740810c704c1030c304b2420c69811b505e3800c70470810c304a1840040c10021811012030830533410c30520c20400060db0020c711234d34d34d3471c71cc0c13010830a20428c00831c130c0030c1d000831c130b08307c0468815400831c1a011a705d0020c704b2460c30450820c11000830a10810c70440400c30400870440450820c12491031031a6041a41, 0x29ce0021c12c40830490c20c140c1c30c13c61850450c12030830670810070490c20c130b20110304d2020c1ec00c01c13050830502c20c154b2830c30c70c11440830471020c58410a030108704b2800c30460c20dc041dc20401c13060030c100220408404008904404a2460c30491420ce041e000801c8ac17cc0421c13070430c144d3482001830a72000870523890c360c0421c1489083178046a416820431c29410ef041f81, 0x28060011c114408304a2440c30430800c30793000c70553020c138908304d34d2040c60c130a1c30c14460834810773000870492030c304a1420c28817800c11c130708304b2450040c1d020c21c12c90831a6055003047068045b0160c0021c14890830450c20c12820833c00c11c10810833010a10030470451020440c12491031030f8045a81, 0x6c60021c10c10830c108404404008404408100310110308240110300248110604704510140114140f0830c144508305634c1040c144408010307b0030870573451450860c14040830513c40840c6d410a01800870471820c130b2001035810710420c704e0020c158808304f1c60c30543861440c13450830c5f0107708108704e0c20c14ca0830520c20c5cc10a01800870450020c12c50430c200208110204210110304f0450461420c14ca08307400308704e3840c304d3020c68815400c21c1a011a70550030870a30030871b50498010a01800870492050840c10400830a02000870491420c12071011030f805105d00308704a0820c11830830450420c12440837460021c140708304f3060c31a6041a41, 0],
   [0, 0x11c6100103, 0x11c6100103, 0x11c6100103, 0x471000c3, 0, 0x471000c3, 0x471000c3, 0x1100083, 0x1100083, 0, 0x1100083, 0xaa1820c704a0020c30400c30441013411412c50830481420c130a1c31030a93010c70450820c12400830420a83010c70460c20c11820830c32c40820450c98815800c01c12c30830c13c10030c1d020401c12ca08304a1c10c33410740810070450420c11400830ab08100704f3820c228208305230908214304b0820401430ab0810070491850040c100240908310100238110145008304b1420c30943c41030460c1ccc0431c118510110305438b10414323a05a3010c70532830c114322e05700300704c2020c1e810790570030070420420c12410430d700300710c0410040c12c30c30db0810070513820c140f0830440420c984164c0431c140d08304f0820c124208322c04d05c08100704c2c20c5e010a8051042d01581, 0x710810c704d2850c304c2c20c14030830490810c304e2010c30480820d82000470490820c13020830470800040c1ccc0031c120814514400020308100320110304a0450510c20c323a05718304704e3420c120408304b1c20c104008323f05718304704f3820c124508304c2020c12c108304a2870001430ab2000470481c40c304b2c80c305028708214317a0498c15800c11c12820430d718304704d3020c12c208304a28704114317205d2000470450c20dc20004704c2c20c128a1c30d6045e810a8042d01, 0x710020c704a1420c130608304b2020c13c20830492030440c13481c01035c00c21c12040830c12c708304a2870411435cc0c21c138a08304e2c20c148c2441050c12cb2020850c12c5083264041d410831c14481830c30870c12c80830851000c322c05608308704f3020c12820830c12010830430810c35c00c21c12cb2020850c1bc15cc0c21c138b08304d3030c304b2c808214304b2820440c99017480021c11420030c10022011012c50837880021dc38008704f3020c134d2830c134708304c2c10c316e056045e810a8042d01, 0],
   [0, 0x11850c0103, 0x11850c0103, 0x11850c0103, 0x460c00c3, 0, 0x460c00c3, 0x460c00c3, 0x10c0083, 0x10c0083, 0, 0x10c0083, 0x170030070430020dd0030070450c20c6d41, 0x5c60c11c12890830481420c11c40430d70030473417400c11dd18304704a2420c10800830471840c3172046d41, 0x5c20c21c12460835c00c21c1bc15cc0c21c12870830492050c30481c40440c99017420c21c124608374c0c21c12c80830430020c12481c510326405d00308706f046d41, 0],
   [0, 0x460c00c3, 0x460c00c3, 0x460c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x1cc60831c11c40830501830821437000801c14460830461400c30541861440c60c11c30830522881040860c11440837c00801c11440831b0052042ac00801c12081c30c14060c20850c10c20830a60440020070861861401436c00801c12870830461850c32660499410740020070451440c30451030c306005d0020070471020c114308304d1430440c11030830c1a41, 0x710810c708a0c00c304d2820c124208304820708214304b1c00c308f1420040de0020470f805b18204704c2420c13090830860c30c30060c11861430c238914410307104418204704b2020c11820830450810c30ab0020470451440c334126705d0020470471020c11430830450c10c37460811c12c81430c11840830480020c2348103103172041a41, 0, 0x6000831c18400831c11420837400831c11420830bb041a41, 0x644010c70471820d83830870461440c31f70419000431c12881c01030810850440400890440811411411440c30c6c416000c01c11020030c3981, 0x1b18304704e2c60c304d2820c12071450c31830461040c314308f2850c21430491c10c36000c11c108108334107118204709634a2880460c10020c110100228110118308304d2820c11c51430c50c11030801030410020c238914410307e18004704a1c20c21c71401030451440c316c0469810644000c70451020c6d01, 0x6000c21c18400c21c11850837400c21c11850830bb041a41, 0],
   [0, 0x1180083, 0x1180083, 0x1180083, 0x1d470801c118208308e1830040c1d460801c11430830460820c9a01, 0, 0x1c1830870481420c11030830c12820830450c30401430622000870c20820440c20401030440811c114504c04504c1020c11430430d90010871ef0581830870461020c2e410aa041f800421c3d41, 0x1c0810870922440440c10020411010021411011451030c11820836cc0421c12c81030c12060830461850c30450c20c1101083481, 0x7020c01c24c00830412440431010020411010021411011451030c11820836cc0c01c12c108304008204404008704404b1c20c11861430c11430830460820c2841, 0x10c0c11c12410830440820c1f800811c3d41, 0, 0x7060811c12060830430820c12010830430420d90020c71bb05b2000471145061810060c10020c11010021c11024491c60c50c21c71861401830440000c36800831d2049a41, 0x2b050401c11451030c23860c01030ac0c10070451440c30460820c2e41, 0x2b0d0021c11451030c11020830ac4000870451440c30440820c4e81, 0x1d470c11c11420830751830470440820c2e41, 0],
   [0, 0x1100083, 0x1100083, 0x1100083, 0x635410c704b2820c304a0020c12480801030400850440471840c30642c10c70491420c11c208308b0400c326a042b490021c12890030c10021811012061030c11850830460420c4e01, 0, 0x1900108704c0020c40c204014704410308b04410120114704a0451413411411c008304b2020040c12c90830440c20c18880021c12010430c1285083136041f800421c120008304c2c20c120408304b2420c110308304e0c10c30f5042b860c21c11851440050c10021c11011830821030480c20c9b416800421c11c20830ad042ac60c21c13060430c12c71030c12881830c11450811030480c20c1cc00421c12471430c120308326c0418460c21c12481030c12020430c11c208326b042e41, 0x172030870471c40c31430460800c37480c21c13481c51030471c40c31430460420c9b41, 0x18d70831c134c0830c114008304b2830040c10021c11012470830481c50c30644420c704b2420c12840830492030c308c2020040c9a016800801c11410030c1bc10ad2400470491440440c22051001030400850440471430c30451020c4e01, 0x6800811c22cb14304018360c0c11c12ca2471030460c20c12451420450c13440430c2acc0c11c11c408304a2870c30491c50c304d1010c30f504184c0c11c224924614018308108604404008604408110114230c1840c218326b044ac1, 0, 0x5c80c11c11c71030c50c10800837480c11c224614110304008204404008504404c1c61040c11860c20850c9b41, 0x1a0420070491420c11c41030c114108308d1850820460c1cc10801c118508308d1850400060c4d810b000300704c2cb2891430420420c128a1c204100020308e2471831430af5400c704c1420c304c2c10c30400810440400870440492460c326f042b000c01c12890830481020c11830c30c11820030c9b810ad042bc90011c11841001030012470831012071001030400840440460820c2e41, 0xac00304704a2420c12881830c12491851450c13440830c190b0011c12c70830461020c12050c30c13440830c9a816800c11c13030430c8c4106454004708a0400c30492080040c10021411010800830b13030870892490c10060c12492050050c204214110100214110004304512b049ac1, 0x6444008704c2820c12c71430c128918410304e2450c40c2b020c21c130b2830c12c91c30c128a1c61850c13830030c4d816820c21c12880830491420c134810210327005a00308706f0419170021c23010030c12ca2801030400870440491c20c11c50830c10800830b118304704c2c50040c12830430c10020411020421811010420450481820c11c30830b9049ac1, 0],
   [0, 0x850800c3, 0x850800c3, 0x850800c3, 0x1140083, 0, 0x1140083, 0x1140083, 0x160830070510020c12830830c13880430c11c30837000801c11830430c12420830470820c29016460831c18016860831c14880c30450c64104102481470c6d011000801c20410030c020704311205b00200726505d00200704a2420c22071030c10800830490820c1a41, 0x1b0020470480c10c30410020de0020470420020c3e011080011c11440831b10573030470840020c004c2c81041020420411020430450430820c11c00030c2ac00811c11820831ec0429c00811c12480830c11800030c8a810f905d00204704a2420c22071030c10800830490820c1a41, 0, 0x7800831c32840001031030820000060c10021c11031020810401836c00831c9c416c00831c21c20000001830a73010c708f2c10c30810870440810033011030450450430820c12c80830470420c28800831c20010c030b2031010021011024924924922891890c19011b40580020c74c106305d0020c708004300814300410124808304a2020c238e38e38e1850890c1a41, 0x18c20431c12450830481c20c11840830630c10c70451020c11c30830461020c3c416000c01c10810830630418d30431c120408308a2460c30450c20c42071030c50c6d010750420070450020c28800c01c20010c02891831012010001030f9041d400801c11010831ec0469810635810c70410020c21c60c30c40030070e6042841, 0x630000c70460820c11c50830471820c1d420421c11c608316c041d430421c11430430c49010750420470440420c7e0107104204709730c2071c70480c10020c11010022c11011850830d334a2430c60c12071c20850c24481810450c11440830634c00c708a2460c30450c20c42071030c50c29411b40418d60031c10400830871830c37800c11c3981481, 0x1e0030870cb0c00040c41040800001830400880440c50810400060da2000870881041011430810820440810840440400890440410811412810830a200308708004300d3090c40400830440891000c30640580030874c1063042a810831c214008300130b2061040810890440c11411412840830911830c21431081c40c314317c05b00308727105d0030870830020c00491c40801440812411412070830491c20c1a41, 0],
   [0, 0x491c00c3, 0x491c00c3, 0x491c00c3, 0x11c0083, 0, 0x11c0083, 0x11c0083, 0x1d000801c12430c3081000203074002007060041ec00801c12840832730428c20401c110208304b1820c9c817000801d10580020071af05d00200704b2820c12830830430820c1a41, 0x1c18204704e3020c12420830480820c12c40837000811cd05d00204704b2820c12830837460811c138d3030c13050830440020c11c2083172041a41, 0, 0x1000831c11000837000831c25040820050df3800c70461020c31b004698178e0031c12c00837800831c3e010a605e1820c708c1020440c1c416000831c18c17400831c12890830490820c1a41, 0x18c30431c14830820050c10021c11011010830710020070471020c12030c30c12450821030471010c31b30418cd0431c13010830753c008704d2c20c3e410640c10c704a1420c69010643010c704a0c20c3d01481, 0x19020031c11030830750c108704a2020c1201083124041d4d0421c12c90830643000c704a0c20c3d01481, 0x7c00c21c14c30c20411830621010c70541020c304b1c10c306005e0030870532430c01430ab0030870f10429816000c21c18c17000c21c6cc17400c21c12890830490820c1a41, 0],
   [0, 0x11c60c0103, 0x11c60c0103, 0x11c60c0103, 0x470c00c3, 0, 0x470c00c3, 0x470c00c3, 0x10c0083, 0x10c0083, 0, 0x10c0083, 0x7400c01c1289081103081084044081003241102c480031dd0030070450020dd00300704b2830040c2ccc0431c11400830010811012c30830ef049d011f1044082d020431c13080430c10c00830b33410c70810031820400c004414140114138b08304d0020c2d030431c13490831a4042ccc0431c20400c6081341143d011f105d0030070610030070481c20c4a015810b23010c70f7041b81, 0x1d18304708c0400c308100310110204218110204a04504a2420c12030837400c11c12410030cd05d18304704c2c20c12420837400c11cd0418400c11c120708306118304704c2c20c1207083172044a010b23000c70f7041b81, 0x1d30308704d0820c128008304b2ca1830001c374c0c21c13080830490020da05d08308704a1820c2a417400c21c1bc106108308704a1c60c306130308704c2c00c30c204010c0440c120114204b04504a1c60c32640418400c21c118508306f044a01, 0],
   [0, 0x860400c3, 0x860400c3, 0x860400c3, 0x2040083, 0, 0x2040083, 0x2040083, 0xa108100704c1840c30491c30c30440c20c12450430c11020830a508300704b1850c30461420c12460c30c12450830c11840835417800801c11000837400801c11850830471020c12030030c1102083069047c41, 0x28480011c12440c30c10c20830481c40440c11c30430de18204704b1c20c12850830491410c37800811cd05d0020470471820c12050830491841040c12071430dd18204704c1c60c30481420c12440030c12450c30c5c81069049d41, 0, 0x1e0020c70610020c70430820dd0020c70440c20c11c20830bb041a41, 0x7b0030070482070440c13071011030490c20c11c10830461020c2bc20401c12071430c12c308304a1820c11420830461020c6c410640810c70481820c19030431c12060830f10419100431c11c10830481420de0030070480420c39810a10419000431c11840831b1047c41, 0x1e0030470440c10c30af18004708b2060440c12400830470820c12061030c1c410644000c70460420c11c40837860c11c12c60830480820de0030473410e60419000031c11840831b1047c41, 0x1e0030870610030870460c20dd0030870471020c11c60830bb041a41, 0],
   [0, 0x3145103080183, 0x3145103080183, 0x3145103080183, 0x1100083, 0, 0x1100083, 0x1100083, 0x7c00801c10800837400801c128608304a1c00c30471020c10c00830461020c30420420c1a41, 0x1e0020470461420840c11840430c11030800001837400811c128608304a1c00c30471020c10c00830461020c30440c20410460c1a41, 0, 0x7c00831dd0020c70491420c11840c30c10c00830461020c30690418400831c11820830440c10440c4a01, 0x1f0030070440420c11c30830644010c70482061440c11c60831b40419030431c11420830470c20c11850830c6901, 0x753410870450820c11c61001030440020c2b4d0421c12050830471420c11861440c50c1a41, 0x7c00c21dd00308704a2420c12460c30c12000830471840c30690418400c21c11c60830461840c40c4a01, 0],
   [0, 0x1248180103, 0x1248180103, 0x1248180103, 0x491800c3, 0, 0x491800c3, 0x491800c3, 0x1180083, 0x1180083, 0, 0x1180083, 0x7e3010c70461400c304008f2c21010022c110140d08304a0820c10800837020401c138508304e2c30c317805b08100704f3020c134108304c1c10c326505700300704b2c600014307a05600300704f1c20c30530810c304c0c20dc08100704c0c20c2d0107408100734123a0428c00801c12030c30810412030491020c1d020401c114208334107b08100704b1020c11c3083276045841, 0x18060c11c11c40830530820c134c0c110304b1c20dc20004704c2020c304b2c60c30b405718304704e0420c134d2000050dc20004704e3890c304e34d18114317a05618304704d2420c10810832780560030473411660428c60811c134d34910410320308a0c20c30490020c128308307b20004704c3070c30481020c1283083277045a81, 0x5820c21c138b0830470820c30450420c12ca1811035c00c21c128a1410450c1bc10600830870503420c12c408305338a0801430470820c30470020d608308704e2c20c11c20830c11410831b905e20008706f045e81, 0],
   [0, 0x440c2040143, 0x440c2040143, 0x440c2040143, 0x1102040103, 0, 0x1102040103, 0x1102040103, 0x420400c3, 0x420400c3, 0, 0x420400c3, 0x18400c01c2c900431c3bc10b24010c70b44010c75811e8042c8d0431c1103083224042d500431c3dc1, 0x2d100031c2c900031c3bc10610030470611830470471820c5c810e6042d500031c3dc1, 0x610830870490820c2d0a0031c12890830491820c7ac10b22800c70481420c3bc10613830870481c00c3040084044001181141c4106100308706f042d4a0031c11850830450820c3f01, 0],
   [0, 0xc5103080143, 0xc5103080143, 0xc5103080143, 0x1d410801c12480830471420c11c50837480c21c12071830c11c60430c3bc10612030870460420c9ac1, 0, 0x7e1c00c70492070c30471420c11c61030c11840830a81c00c708004300c2c91041012880030c10020411012060830430410c307b0420c70451030c3279043bc1, 0x1c410831c250008304138b0431010021011010022011012ca0830491c20c12470830451440c308c1c41040c60c11400830612000870460420c9ac1, 0x750c10070481c50c30471420c10c00830612030470451030c37480c11c12071830c114304010326e043bc1, 0x7e30004704c2ca0c304b2420c12061030c12481830c11c50830430410c304b1c50c40c2ac30431c11850c30c4941, 0, 0x612000470420420c11440c30c2ac80011c11861430c12070830451030c35810620020c70620820c70481c20c11c508316e049e81, 0x2c0b0011c13030830c40c21411020021411040c21c11030810c70441012c11412480830481820c11040c30c11430830a91c20470451020c40c21811030400c604408008604410108a0440c100328110204228110404b0450491c20c11020830c11841030c11430831820620030075810620030070810020c20420811018800c01c2a4d0421c12c20830c108204408100308110308210110304b0450491c20c12071451030471840c30ef049ec1142, 0x1d440831c11c61430c11030830c1102083, 0x1d440431c11c61430c11030830c1102083, 0],
   [0, 0x7108308704d3020c12ca08304b2020c13c20830481c30440c13460030c19000011c10400830ad08308704a2420c124108327d049f01, 0x6308008704c2c20c12430830492020c12010030c11830030c1d400c11c12071430c2a41, 0x630000c704a0c00c30012880840480c10c30481c60440c1d400811c12071430c2a41, 0xb724008708004300c1400c404008e3050c40810810441011c11414480c30c12071821030451020c30b72400870440c00c304a2481040c12410830461430c30aa2c00c704c1420c14851030c12ca1841030500c20c2c8127f042c000401c12892471c718304f1820c18c00401c9f8107b0419000401c10400830b600100704818508214327d044c41, 0, 0x632010870492070c30430020c1d400c01c12071430c2a41, 0x631810c704008b0440412411412480830480420c11c20030c1d400801c12071430c2a41, 0x19000801c11840c30c114514308018307e30300704f38c0c305334c3020811c30520420c9c010630020070440810c31730418c00801c104008306308200716e041ec10643020070471420ca8410630c200704a2420c12891c30c12440832a0042c020801c12ca0830492081861860c13850830b00020070492081861860c138508306f049f41, 0x7108300704d3020c12ca08304b2020c13c60830c12030c110304d0800c30710830070514020c13ce08304f3020c114108304c2c71c11430512860040c19060811c11c10830fe0418c80811c130b2830c10400832a20418c80811c130b2830c10400830631820470450820c2a411730419000811cd042c81, 0, 0x7508100704c2c20c128908304a1c20c11010830643820c704a2400c304008a0440412011411840830710419000831c11850830481c61040c1bc1, 0x18c40c01c23cf1860050c03090031010022050c01040c110114118308304b2890c304a1c20c124408306310300704c2ca0c304b2020c104008306300300706304300704b2020ca9c12a604a9410b004300704c2420c12ca2491c71c70c13c60830b000300704a2491c71c60c13c60832a4042c040c01c130908304b1820c12892081861870c13850832a3049f41, 0x7110200704d30b0c304c2420c14030830480810c304e1c10c30480c20c1d440801c12ca2430c104008306404304704008b04408134114130b0830430820c18c60c11c12890832a4045c810ad10200727d042b01, 0x1d440401c12ca2430c12870830440420c190e0c21c12ca0430c20400c104404008a0440412011412060c30c1c410640030870451020c1bc1, 0],
   [0, 0x710830870800430103000c404008504404f3820c134c0830491420c13090830501020c12440c20850c13820430c11c60830c1c420c21c12ca0030c308100408110308210110704c0452413c114140f08304e3420c138b0830521820c12c30c21030502440c30492060c30640000470420420caa010b40000470492060c30470c20c4e010710419000011c108108304d1800c30b30000470c20031820400cd0440c110114504904504b2860c304a2070440c10c00830470c20c2d800011c12061400050c2b8127d044c41, 0x18c20021c11440830c11010830c008104410308110304408114114604a04504130114130b0830490c20c12480830440820c11c60830c1d400c11c12891c30c11020430c11820830a90418c00021c12020430c11c108306408008704c2c20c12890830430820c12070c30c5b810b30800870c20031813c80430c20400c10440c20030c110404504518128114134c08304b2820c12450830481040c40c12070c30c2b400c11c12890c30c11c308370127d049f01, 0x7108108704b2400c30013cd08404008404404d3020c12ca08304b2020c13ca0c30c124708110304d2060440c130008307500204704c1410c304b0020c100224110204b04504a2470c30470c20c19000031ca9010b60400c70491420c12840830b60000c704a1820c12892451450070c11420832a4042d840031c12c40030c004b2471441012840830492070c40ca8c127d04aa41, 0x18c00401c12400830410020c2c000401c108108304a1c51440c13c60830b72400870491420c12c708304a2491c71060c12440832aa049f410712030870510c10c308108504408100340110704c0450503ce0c30471820c138b0830521820c12c41030c21830501030c30492060c30640010070420420caa010b40010070480c20c4e010710419000401c10400830b30010070c20031820400cc0440c118114404804504a1420c12481c61850c11c50830c2d800401c12061400050c2b8127d044c41, 0, 0x2cc80421c30800c604e3410c30810030411030810042011010430451011c114130b2830c12430830c12471040850c12030830642010870440020c100228920210404a2480c30480c20c2b810ad0030070461440c304b2810c30420420c11010030c1d400c01c12481830ce042a410640010870461430c3341, 0x2d860431c12450030c004c2821010020411012480830481430c01430460c00c30640010c70440c10c30420400c307500200704a2470c33810642010c70480c20c11810832a1042b810641010c704a0020c004a2021012460830480c20c11c60430ca801, 0x6300200708108b0440c20032c11040470450c13011414040830c12000830b000200704b2420c310304010304404008b0440c208b0441030032c110404704508120114304c0450491c408014304f1820c9f410a94400c70c10860c20850440c204314110100234110804b04500130114134508304c2820c14890c30c12c70830491c51040c13c30830aa4400c704b1820c13081030c12c20830491440c304f0c20c2b812a40419020801c12ca0830492020c10810830640020070420420c1bc12a80419020801c12ca0830492020c10810830640020070420420c1bc10b30820070c20031820400c004414120114604a04504d3020c12ca0830491c20c12071861030481c50840c2d800801c12470830481c61811430b608200704b2820c11c60410050c5b8170127d044c41, 0xb14000c70481c60c30490c20c18c60811c10400830430420c19080811c12ca2430c12430810450c99010ae042c500031c118208304a2480c304b1420c2a900431c20422011010023c110804d04504c2c30c30522c20c12880830c12c508327e04190e0811c23820030c138d0830c10020811020421411020400c70440812c11412ca2430c11000830bc0428900431c20421011010022c110404904504a2481c40c124308307b04aac1064002047341, 0, 0xb63020c704c3060040c004c2821010020011012041040c30070c12071011030480820c190c0831c128a1001030012880840460420c12020837010640820c70640020c706f0419030831c12891c30c12481030c12020832a3042a41, 0x2c010c01c13ca1c010308100338d1c31012060030c104c2821040480450481020c12870830491c508014304d1020c18c40c01c134c2c30c13090830410020c13ca0c30c18c10c01c13090830502c40c30480820ca98106300300704f0c20c11c40801032a4049f810630430070490c10c30480820c18c40c01c114108304c2c40040c100224110204b04504a2480c32a30419000c01ca9010b600300704a2020c12892471c70070c11420830b60430070491c20c12860832a7042d840c01c12870030c004a2021012440c30050ca8c127d04aa41, 0x2d860c11c12860030c004d2c21010020411012890830492081861801c30471010c30461020c1d440801c130b2830c12c80830460020c19010c11c10022c110204d04504c2420c12c60830641830470480c20ca9011720419080c11c12030830460420ca8410ae0419040c11c12800830012880840491820c12030830410020ca801, 0x2d8c0c21c130c18010300130a0840400800440492081861801c30481c40440c11c61030c190c0c21c12490c01030012470840450020dc0419020c21c19000c21c1bc10640c30870492060c30481c30c32a3042a41, 0],
   [0, 0x460c00c3, 0x460c00c3, 0x460c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x29420c01c12820830440820c40c20811030800ca04410308110c0440811c114504a0451012c11412ca1030c114408354c0401c134a08304c2ca0c304b0c00c30480020c28415c00801c124808304d2020040c12000831f105130300704f1420c10c20830680419400801c1080083701, 0x153800470490020c308100434110604b0450813011412ca1030c12460030c1c8c0c11c13450c30c11840c30c14c908304c1c60c34480c11c12ca0430c12830030c13071830c6c410680553800470503420c118108304d34c0c40c13430830c114008304b0420d618204704e2c80c304d2890c40c130b1830c12c10832ac051041dcc0031c12871811030481c10c30a2041e0c0431c12870830440c10040d130304704f1420c1a0116c0419400811c19460811c12870830491020c12030430c5c81701, 0, 0x743800c70c20820440810031811040480450c12811412850830492070c30481c50c354c0431c12870830492070c304e1010c306805d0020c70492020c11010830440c00c354c0431c120008304008c2880c404008104404a1c20c12480c30c1a010650020c77800831c12481841031b505c042981, 0x1e820431c12492491861840090c100230b2831020450450891020c30511c20c120508307a0810c704c1820c14c908304a1c20c11830030c1ec00c01c130808304b2c30040c12460831b504ab810790810c704c1820c14c908304a1c20c12c92491c61870c140618110304f2c50c32ad0428020401c128708304f1420c11810834410790010c70532420c13091c30c12460830492450c30491c71c51041c304e0c20c13490c30c6c41, 0x650030470491020c30480c20de00304704a1430c304b2881840c12030831b50428080011c12c80830501820c11c20834410772000470481c20c304a1c20c12481c30c10400833810790000c70532420c13091c30c12460830492450c30491c71c51041c304e0c20c13490c30c6c41, 0x7c80021c12460830450c20c120208304e1861040060d820008704a2420c14470830481420c11020830470420c6a417400c21c12480830481830c35c00c21c12480830481830c30680582000870492020c12871831030491c508214317a0428080021c128708304f1420c1201083701441, 0],
   [0, 0x461000c3, 0x461000c3, 0x461000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x44c0c01c1080083, 0x44c0c11c18060811c134c2c30c12ca08304b2880c304a1c20c120208317204d38004704a2020c11410830410020dc0512030470481820c11c30430c6c41, 0, 0xcc0431c12c908304a2470c30460020c18000831c128608304b1800c30440820c12050832af0503010c704a2020c11810830471820c694134e0031c12470830440420c11c3083701, 0x2e000401c11830830491420c11c408307a0810c70490c20c12050830451010c30fd04d0030070471430c3441, 0x2e060011c12ca0030c10c10830492050c30a020004704c2820c128108304a2400c307a0800c704a1c20c11c30831a4043f410783010870481820c9d4134c0c21c12040430c11c5083701, 0x1c20008704c2c20c12c80830471020c11c30830492070c30471410c30471830c30710420c704b1c20c144a08304a2470c30492071840c12010830a02000870491c20c1201083701441, 0],
   [0, 0x840800c3, 0x840800c3, 0x840800c3, 0x781820070481820c12020430c11010830670010070470420c2b813880c21c10800830461420c19c00401d10419c00401c108008307800200704b2020c2e810640443810870471820c1103083138048901, 0, 0x4060c21c130a0830430020c11850830460820c12040830a318308704b2c50c30460820c12070831280419c00421c12020030c2b810670010870480800c30a20010870482040c30470c20c11c61430c4e010f904c0420c70492020c134a08304a2420c1e070831c12480830530c20d01830870571c20c108108304c2c20c31830870571c20c14092460850c10810831ec0551830870551420c11c51440450c7a411e8044dc10770010870510420c7bc107718008704a1c20c288107718008704b2020c12080c01030a000108704a2020c14830830461420c2b800421c11c614510313804ac01128041f01, 0x408108704b2480c30420020c1d400831c128908304b2020c11440830ba0419c00431c2ec14460c21c11440030c1d080021c134c1c70c30070c00481430c404d2c60440c148a10010307420008704b2480c304a2470c307e041e060831c12470830880c20c30bb047e010781820c704a2020c11840830461400c34460c21c7fc107b2000870491840c30451020c4a012b1044e01, 0x6708200704a1c20c110008306700200706f041e800831c11020801030012891811040470c20c19c60811c2b8107708200704d2820c130a0830512cb1420001c307708200704c2420c12c9083173045b813880c11c11810830461420c1e860831c10c1083137041ec20c01c12c90830451020c4a012b2045841, 0xa20020470470020c11420830461440c30a00020470481820c11c50830c11c40430c2b813420c11c134a0830520020c28000811c12880830471820c29010770020470491c20c12470430c7bc10670020471a20443800470471820c1103083138048901, 0, 0x1c420431c134b2830c148a0830491c60c30481c50840c11030830670820c704b2020c11400830a00020c70481820c114408306f042ec10742000470461400c304008a08210304b04504c2810440c14490c010307420004704a2070c30492060c307e0428000831c11c40830481820c11440830bb0428000831c11010830481820c114408307b2000470491c60c30451020c4a012b1044e01, 0xb934108704c2420c120608304a2070c30491c20c2e4f0021c114408304b2420c134a08304a2470c30471c60840c19c00c01c2ec10a62000470491820c234d0c01030461820c31610448c10b934108704c2420c120608304a2070c30491c20c1e870831c11400830a01830470460820c12c80830ae041e4a0831c12880830481c70c30481c60c30471820c6d01123041f01, 0x2b060011c12481831030d040b18618618614208c0c13c50430c22081c41041040802833030421c12c808304a2070c30491c20c1d400811c12890c30c12481c30c12810830451020c1c430421c14880830491c60c30451020c49012b404acc1, 0xc0420470471020c118508304a1c20c11c60830460020c28000c21c11c50830440c20c1d400c11c128908304b2020c108008307518304704a2420c12060830451020c8f41128041bc1, 0],
   [0, 0x1144080103, 0x1144080103, 0x1144080103, 0x450800c3, 0, 0x450800c3, 0x450800c3, 0x1080083, 0x1080083, 0, 0x1080083, 0x183010c70451020c19c60831c12890830461420c11010835814000801c12870830471420c11400830a72000c70451020c3bc11bc05d3010c70430820c3dc1, 0x280c0031c134a0830450420c12070830480420c12470030d10030470481c20c10810030d83000c70471820c3bc123405018204704a2470c30471420c11420830710500020470481420c114308316c05d3000c70430820c3dc1, 0xa01800c704b2820c12881030c12460830451020c11430830851040801430780020c70491820c10400830a01800c704b2820c12870830461420c11840835814400c21c11c60830420020c11000830a50030870461020c5e410f7043e81, 0],
   [0, 0x1185080103, 0x1185080103, 0x1185080103, 0x460800c3, 0, 0x460800c3, 0x460800c3, 0x1080083, 0x1080083, 0, 0x1080083, 0x4080031c12020830430420c32000c70490c20c11850830430420c58012020401c12890830491420c11c00831480031c5841781, 0x100810c70481020c30c20431c12040830c5a415cc0031c6e010690030470691830470492020c5c8106a3000c704a1820c10800834400c11cd045dc1781, 0x820008704d1810c30c20401020440810031411030422411010430450812011412891830d10030871bb0492000870492050c364106c3800870480020c12040830bc041a420c21c20400c80440c12c114404d0450450c20c12450830430020d120008706f043bc1, 0],
   [0, 0x1080083, 0x1080083, 0x1080083, 0x1a800401c114208304a0020c1b880031cad8106d2000c706f041ac80021cad412480c21c6a013800401c118408304a1820c124108304e0420c1a41, 0, 0x111830870461020c230b2cb1041040c90c12830833400421c23071c70c11830440820dc041a800421c12450830ae041a800421c110008306d1800c707e0570010870461020c12891861050c1242083069041e81, 0x6a0010c70450c10c35000431c12061030c12c81c310308d28a28618610408a0c11430831b5041d000431c20400c804408130114404e04504a2020c130b1c30d40010c704e3420c30553420c13800830ae04b0010c704b2800c31ea0482000870461020c1a014c80021c12ca1c30c12870830450c20cadc106f0492000870430420c6a010692030870490820d12030870481440c30491420c1dc1481, 0x1b8e0031c13890c30c11420430c128008320c0c01c13070430c288106c08300704b2020c698107f2030470502020c6d412480c11c12410831a80450810070481c20c30511c20c11851001030673010c70461420c3f413820801c12861430c13c2083069044e01, 0x44c0c11c114308308b2861861821c33400811c23071c70c11830440820dc041a800811c2b8106a0020470a03000c70481c20c11830830501820c4e015c00811c1185083049205143143069041e81, 0, 0x2080011c11020835020831c13cc0830481820c134b20710308d28a28618610404a0c11430030d40020c704b2890c30522820c114308306f046d412480011c10c10831a8041a480c11d120304704f1c20c1dc1481, 0x5000c01c130b2830c12c30830522820c12c308306a0030070410020c1a0106e20004704a0820cad8106d0810070491820c69810670810070471820c12450830440c20c4e01, 0x1a800c11d400304704a2430c30512420c11020831b504c0020470481c20c11430830491020c304920514314313805400304704a2430c30512420c128108306a0030470680419cc0021c12480830522010c33800c11c128908304d2420c14880830690450030470481c20c14470833811000c11c120708304b1c20c12070831b5044e01481, 0x700420470491820c1c000811c12840830c124608306c041b860011c1c070811c8ac13820c21c120208304c0c20c144b1c30c12860831020c21c11c108304b2420c304a1820c6d41069044dc1, 0],
   [0, 0x450800c3, 0x450800c3, 0x450800c3, 0x1080083, 0, 0x1080083, 0x1080083, 0x14e0021c11c50830420020c118308306a3010870461020c118308358106a3010870461020c11830834080021c114308316104ae01, 0x173000870450820c1ac60811c11c20830481420c120104100018306a3000870471420c11c40834060011c11c40830ef04ae41781, 0, 0x720830870430820c14090830481820c11c408314e0021c12870830430020c11c40830a2041ac00831c1a0106b0020c74400c21c134608307704ae01, 0x29c00421c12430830c118408308b1830c30771800870461020c11850832ba041c010801cc1c20c70481420c11840830461420c3bc1781, 0xa70000870430820c118408308b1830c30770010870471420c12020830461420caec10701c20470481420c1c010811cd041e060011c3bc1781, 0x1e060021c12020830c92491410410080c130c1421030ba18008704d3460c40cc1800870471420c11c408304d3460c40c3bc1781, 0],
   [0, 0x830800c3, 0x830800c3, 0x830800c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x1a000801c11c60830450420c12451450050c1a860831c10810830451020c1b000801d1051002007069046ec1, 0x2000811c11000830810031411030810042811030422c11020460450012811490020470430420df041b080011c11c60830451020c4d4106c00204716c0510020470451020c1a41, 0, 0xd0020c70481440c306c0020c77c10680020c70471020c12c71c70050d10020c71bb0560020c70481420c12881c30c12461030c1103083179041a41, 0x90030070a02000c704a1820c14410833400c01c12871830d10480030070451020df0550020070491c60c304f1810c3069046f41, 0x1b820431c12070830471010c304a0020c8003047166041fc00c11c14090831790490030470440c20c5d010670020c70461420c11440c30c1a41, 0xd0030870491850c306c0030877c12400c21c5d010670010c70461420c11440c30c1a41, 0],
   [0, 0x820400c3, 0x820400c3, 0x820400c3, 0x28080021c12880830c11010830481000c306d0010070671800870420020c19c80021c8dc116104af01, 0, 0x1dc00421c12070830491830c30451020c11c70430c13461001030670010870481c20c11c61430c1b800421c11420830e8041b810431c11010830eb04c1c00c70492020c12070c30c1c470031c128708304f1820c88810ef04af41, 0x3460021c12800830400830441011c11411810830503000c306e0010c707b041c010831c898106d0010c71ea041d800431c12480830451020c11c00830750020c70451030c30b9044a01, 0x19c60811c11c61430c12000832c00801c11850832be041b400801c3a0106718004708f2cb2cb28100000a0c19c80011c230c30010300128604310204b045237042e430431c12050830471440c31ee043bc1, 0x1c0d0421c11c20430c11c608306d0c10c70461020cafc106e0020470450c20c9a010670020470471820c11851030c88810670020470471820c11851030c1b400811c3a011ea05400004704d2000c304008e2430c404b2020c30481450440c13cb1001030b90800c70491840c3267042e430031c12050830471440c31ee043bc1, 0, 0x1d820431c12870830460c20c114408304e1c10c30481860040c1d800831c12040030c004e2c40c404a2420c11400830420020c1b400831c11010830bb041b000c11cd0030470502420cb8410a00800c70743000870491c60c3128043bc10a504b801, 0x1e8c0c21c10c10830481440c306d0420070e8041b400c01c2ec13060c11c11420830491820c12050c30c2e430421c12050830471440c31ee043bc1, 0xba1020c70450c20c12480830471020c2ec10011c7dc106e0030470461020c38c106d0030471ea041d820c21c12c80830471820c11430830470820c4a0106d0c10870430420cafc10b90000470430020c204204110100208110104604504a1c50c306d0030470470420c7a810b90400470481420c30481c40c3226042e430021c12050830471440c31ee043bc1, 0x780030470481420c1b400c21c3a010780430470480420c11c60830750030470451030c30b9044a01, 0],
   [0, 0x440c00c3, 0x440c00c3, 0x440c00c3, 0xa02000870450820c12040830460420c12060030c1b800401c114008306720008708b2cb2851060c11c308316104af01, 0, 0x1dc00421c12ca08304a1820c22050c30c11c60830471c30c114304d18608014306700108704a2420c12450830ca2082061821c30ba1c00c70e804c1c00c704a1420c12040830711c00c704b2820c124508304f2020c88810ef04af41, 0x3000831c14922c310304b2850c30700020c70e804c1800c704c1c20c144a0830c12891030c3bc12400c21c1244083074041a860021c12c60830420020c1b400431c12850831ea041a880021c11c6083221041ec10750020c704e1c20c11851030c4a01, 0xa02000470450820c12040830460420c12060030c1b400801c12450830491020c19c00801c12890830491420c12071830c888106720004708b2cb2851060c11c308316104af01, 0xc08108704a1440c304b1c20c12c60830502860c30492060840c1a820c11c120508304a2420c108108306a0030470491820c134808304a2420c10810831b1041b800811c184107b0419c00811c12480830481020c22471c71c50c70c88815000011c138a1c010304008f3040c404c2c30c304b1820c118508304f1400c30b90800c704a1420c1200083267042e430031c128608304a1420c12071030c11c71831031ee043bc1, 0, 0x3cc0c21c11c40830c11c60c30c120618618208200028306e0020c70440020c1b800831cd00304704c0800c30012470840512860c30670020c704b2820c230a28a2001830bb0488810a00800c70743000870490c20c1249205103128043bc10a504b801, 0x751820470450020c11c608306d00300704f2020c30480c20d6041e8c0c21c11420430c120718410306d0030070491020c2ec10b91800470481c40c3161041901, 0x760020470471820c13870830460020c1d820c21c11c00830810032c11030440450413411412c20830470820c12480830491420c1b800c11c11820830440400c30ba08308704b0420c7b810ba04204704a2420c8f410760420470492020c88810bb042ec00011c39c10b90000470481c40c30ef041901, 0x711c004704b2820c14090830481c20c306d00308704a1420c11410830e8041b800c21c19c00c21c124808308a2082060860c888158107500304704e1c20c11851030c4a01, 0],
   [0, 0x1140083, 0x1140083, 0x1140083, 0x28000401c11800830430020dc00100704c1c20c12890c30c12891c30c12070830450420cd18300704c0c20c11410830ae0428000401c12800830480400c34880021cb8c10a000100704d0020db00100704b2820c130b2830c12020831380428c13c80c21cb881223042841, 0, 0x1bc00421dd0010870481c60c30470820c1a41, 0x140010c70491c30c30482061860c20880c11c51450810470c11000834480c21c12840820450d20428000431c11c00830450020c28000431c12c00836000431c12481c30c4e010e60418c1, 0xa008200704b2820c12800830450c00c35020801c13ce08304e0420c11020830460820c11c00837020801c134808304b1c20c13830830c14cd08304c1c20c11410830690428020801c140f08304f2820440c12410030c28020801c140f08304b0020db0820070531020c138a0830513020c134808304a1020c1a412e405220004704b2420cb8c107708200704d3020c130708317304f2030470491c20cb881223042841, 0x1bc00811c11410837400811c12481c30c12030830450420c1a41, 0, 0x140820c704e3420c13420830461860c20860c11c51450810470c11840030d12030470492471421430481820d20428020831c130b08304b0020c11400830a00820c704c2c20c11c00836020831c12890830491c20c1a412e50418c1, 0x28000c01c12470830450020c1e890031c12470830c61040401430e60428000c01c13000830633410c704d2c80c30490c20c12470430c12881860850c4e0106f0030070491c10040c28810770030070481c20c11c60030c1e490031c12c908304a2050c30492070c34c12e704b981, 0xa00030470490020c1c4d0421c12c91830c12060c30c14491c30c11850830461440c40cad01, 0xa008308704a2420c11400830711c204704c1c20c13471030c148a08304b1820c12851431030471420c5f01, 0],
   [0, 0x440400c3, 0x440400c3, 0x440400c3, 0x1040083, 0, 0x1040083, 0x1040083, 0x1000421c22482081c61830a020008704a0820c12460830440420c12040030c1b800401c11c008306720008708b2cb2890c60c1205083161049bc1781, 0x700020470701820470481420c5c813060811c130908304a1c20c12071831030471830c33000811c12c80830502070c30471830c33412e90419c20421c12481c31030481420c134608316a04400008708a2492481c60c1d810831c12480830470820c12440830700020470430820cba010b90400c704c2820c12c808304a1830c304f30b2440c120308312c05e043bc1, 0, 0x20030870480810410001c30780020c70492020cd04c0020c70481c20d6041e000831d20020c7071041c010700020c72e8041b400431c11c508316c041d400831c13850830461030c30460420c4a01, 0x1d070831c118208304c2410c30c108a04408100334110004f0451c14011412c608304a2051040c22871430d01c20c70440c20c12c60830513450c30903490811431ff0429c10431c12851030c12010830891840c32eb04b2800c704b2420c124408308f2c90c30460c22050c30cba810771c00c70481820c11440832b6041b410401c100224110204a0450491c20c12050830700030072a404c1830870480c20c12880830471820c1c000c01d6042e470021c12c908304a1c20c12450c30c138b28810312c045841781, 0x6d00308704b2420c1c010c11c100230110104d04504c2820c1c060c11c12c80832a4045c813010c11c13460030c004f3821010020c110134b08304c2420c12c71c30c50c140d30a103128041b440431c12470832390419c40431c12ca1830c12c908304a1c20c13c80830881430c316a042ec00021cbb410770410c70481030c304a2020c11c608304e3850040d00420c70440020c20400cc04418138114504f0450513850c308a1c50c30760010872ec041d010831c12870830c40c20401420441030811030440c204328110104704510130114304d0450891840c32e9044d810700030470420420c2e410021c12c908304a1c20c12450830c138b28810312c05e043bc1, 0x751c00870481c20c10c20030cc0030870471820d6041c000c21cba010700030870780030870461420cba4134107500308704d1020c11430830c4a01, 0],
   [0, 0x481400c3, 0x481400c3, 0x481400c3, 0x1140083, 0, 0x1140083, 0x1140083, 0x710020070440420c11400837480c21c138c08304b2820dd38308704b2820cbb810640c10c704a0820c2f020431c79010710020070e8056041d0e0c21c128008306d049e81, 0x2b400811c110308304e0c30401430710020470491020c10c1083278042c000031c10810831fd041d460811c13090830420020c1d400811cd0488017000c11c11800830460420c11c50830c2f830431c128a2051030561c40c304d1010c30470c20c5c810bd3010870461010c30ef042b420421c13c00830410020c19020031c11c50c30c12c20835812f1041d420421c21410830840c30040c10022811013cd0830880820400060c18c00031c20c30801030400880441fd041c4c0421c134a08304c2030c32f0051041d4d0421c128708312104bbc1, 0, 0x7e2000c704b0020c100234614310100228110138b08304d0420c12020830470400c370e0021c138d1030c12030830450820c2ac16ce0021c11800830013ce08404e3840040c10021c11012c80830460420cbcc10b70020c704e3420c12c50c30c12041020820070c1ece0021cbc8174e0021c130b0830ef05c38008704d0820c10400830e805d3800870470820c108108304b2820c1d400831c88012bf041d0e0021c128008306d049e81, 0x10a0831c13020830503820c2c000421c11010830ef042c090021c59817470831c138c08322405d4820c704d2c20c6b410615020c70612820c71230488810ac2400874410634010870460020c19020421c16071450050c20423011020023c110304c04504f1820c13050830533c00c307100300704b1020cbd0107504300704f3420c134208304a0c20ca9c10643410870492020c7b81139048841, 0xad1410c70440420c104008307500304704a0420c11840030c18c00021c88010b00000870ef041d450431c13020831e1043a010634000870460020c18cc0021c10810030c2f0c0021c58410ac1c00470490000c317f042f870011c124108304d0820c788106420008704b1420c7f410643400870492020c7b81139048841, 0x10a0031c13cd0830430820c10c10831140031c140e0830440c20c11020830480c20c7ac17440831c128508304c2c90c30470820c37410831c14cb0830470820c31230489c10710030870540820c10c10830522830040c2b400c21c1081083132041d400c21c88012bf041d400c21c10820030c11400830750030870820020c10022011021c30c01036d40031c21c71c710410404028304008704404008d0440524020c140d0835c10831c14070c30c48c10be1c008704c0820c14500430c13c10831fa041d400c21c13850430cafc110a0031c144f0831140031c14900830510820c7ac10750030870460420cafc10ac1010870850c10c304008604404008c0440503420db5000c70524020c140d0832f7042b010421c13cc0831e40488411e104bd810b01c008704d3020c12880830c13030830b010108704b2820c13090831ee0488812f5042881, 0],
   [0, 0x51851040c0000203, 0x51851040c0000203, 0x51851040c0000203, 0x1142040103, 0, 0x1142040103, 0x1142040103, 0x420400c3, 0x420400c3, 0, 0x420400c3, 0x7d2000c704b0c20c305030c0c20860c13cb0430c13851410001830720030070440400c34400c01c124808306f04308100704f0020c12ca08304a1020c13020430c12c808316604d08100704c0020c120708304a2420d105c3010c704a2420c130908304b2070c304a2020c12430830ef04be814400c01c11830830481c20c10400830720030070490810c32f905308100704c2c20c12c51030c134408304c2c20c12c808304a0400c35420401c13400830492020c120508304a2420c6f412f805f3010c70481420c3bc11e305d3010c70430820c3dc1, 0x5480011c11030030c100230a0c31012480030c11440830440420c1c860c11c12ca0830490c10040d11830470471820c2a413480011c12ca0430c11020830461420d50510030470451020cd05f05d3000c70430820c3dc1, 0x1d1800c70460020c118008354e0021c13ce1c30c150e1830c13450c30c130a08304b0c20440c12020030c1c8c0c21c10c00832fb042e000431c10810830ef05108308704c1430c30480c20c12871830c1c800c21c11c208306f0428060031c12ca0830471820c12461430d6042dc10720030870420420c29020c21c11c5083179043dc1681, 0],
   [0, 0x1100083, 0x1100083, 0x1100083, 0x7e00100708c3010040c100230a0840400840440491c20c12061430c12051030c11c30830461020840c1142040103, 0, 0x7060c21c12c00830c20433cc0c31030821011020400c504420134114704e04504d2471040c13020830471420c30461440c310e1c20440c11c50837c60c21c12cb2870450c10420440810031c11020490450480c20cbf010622800c70430810c306f042ac60c21c12461430c22082060820070c11c50c31030460420c3d41, 0x1cc00431c12c41041030070c104a2000c40013891c31013480810410070df30108704b2000c304008b2421000420440491420c12030832fc05b30108704b2420c12ca2071030892060c40c12451440c50c12040811030440c20c5cc107e0010c704a2020c12471830c11c30430c12051030c11c30830461020840c3d41, 0xab3030070461420c21c61031030471c71430c60c11820830420400c3, 0x10c0c11c12c20830471820c12060831871861020460c11c308314b2cb2cb2c51040802c37cc0c11c12460030c10022470840010811011c308308b2c51020460cbf01, 0, 0x1cc00831c41820470450820c12871830c12060830881410c30420420df18204704a2891811430410811020400c60440812011410810832fc042f01, 0x7e00300704c2820c12c92030c12ca24710304a1c60c30430820c11840830c23051010450c1cc00c01c23071c51000070c48016800c01c11440830471430c40c22c61840c20870c9a41, 0x18c90011c12050830c11000830471830040c100218408408a2040c1143, 0xa21c20470491c20c12471451030481440c30410020c1cc00c21c1bc10aa1c204704e3400c308c3010040c100230a08404008304404a1830c30491850c30481c50440c11c50c31030461440840c5f01, 0],
   [0, 0x461000c3, 0x461000c3, 0x461000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x2a8e0031c12420830430420c12030c11030a81820c71030830441020840440810032011040c10042411010460451013011411c30c30c380e0031c12c908304a1c20c11420830b73800c70481040c307e04bf810a4042fc80031c11820830c11c3083135041d000801d6041d000801c20800830810850440800860440740020070a91820c70ef04bf411c2, 0x710810c70973820440c204210110100224110204230110704b0450450c20c13080830492080c304b1800c30460020c28400811c12820810450c11020430c11c208374e0011c120708304b2020c11c20830a5043bc107418204704c2c30040c10022011010810830491c20c1a8107418204704b2420c10810830481810c30740020473411a2041d430431c11c30830430820c4901, 0, 0x10e0031c12861030c10c20830451020c11010030dd3000c70491420c11030830470820c6b4174e0031c12c30030c10022011011850830480c20de2000c704b1810c30491420dc0020c70901c30040c10021c1105f815810ab0020c70f1042981, 0x1d400801c10c008374e0c21c12430030c10021811011030830460c20c3bc1, 0x2c000031c11c20830460820c2f400811c12c40030c10020011011c61830c5a810710020470942cb0801430013c71831010020811010022411011c30830c11c61830c11420030c598107518204708c2c40040c10022011012880830450020c1d400811cd04e041d430421c11c30830430820c4901, 0x1b00308704b1c20c23861861841040c30c000d0c124614310304e0810040c1d000c21c68810621010c70440820c29810431c11020830f404c80107c0420c704e1850840c138d14110304008204404008904409040b2c808208208200c0c128a1c00050c2bc20421c118108317e041f410831c10c10001037000c21c248914010304008904417e041d000c21c68810740030870830c00c300d1410c404008804407b0030872ff043bc15410ab0030870f1042981, 0],
   [0, 0x450c00c3, 0x450c00c3, 0x450c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x78e0c21c12851001030011820840490c20c30480020c19030431c11c30830490c20c7b8107500200722005d3830870491420c11840837480c21c12880830491420c11840831fa043bc1, 0x7420c21c12470830481020c11420830be0c10c704b1850c304a1851441060c14851030850c12010830470800c30710020470521420c12040830c14060c30c59810641800c70430020c20422891c3101002281100049045071042f400811c11840c30c11440c30c10400830b00800c70491020c1081083321041d460811c12c90830460020c1d400811cd0488012bf041d420421c13c708304a0c20c12020830750c108704f1c20c114008304d2020c484107e18004704e1820c120208304c1c20cbc010640000c704b1420c7f410ad1820470491c20c5a810ad0020470ef044981781, 0, 0x1d2000870460020c30810043011040490451812c114130a0830470c20c12860830471420c1d400831c12010030c88010710020c704f0c20c12050830c13430430d505f38008704e2420c148308200018370e0021c12c20030c12020030c38016ce0021c134b08304d3490840c10810400050cbcc178e0021c12c60830a605838008704a1420c2a817880021c12890430c12420831fa042b400831c12020830ef044c81, 0x1d400c01c1d410c01c204008300120510310004b2821012880830480420ca9c10640c10870450420c7b810b00c10870480c30c374a0831c1206083123043bc1, 0x7440831c12020430c12060830470c20c1d410c11c128408304b2420c13ca0830c12460401030710430470810840440400900441c144114140e08304f2c20c12450830c134814110305130b2441060c140b2830050c1d410c11c100230110304d04504c2820c140b0c30c9e8107518304704a2020c11c20832a4045c8107518304704008d0440813011412c90830460020c1d410c11c11030830c10810830750030472a404d0419030021c11c10831ee041d400c11c10c10830ad04304704a1820ca9c10ef04c881781, 0x1d1c00c70461010c30c10031011030810042811010470451012411412880830750030870490400c3220041c400c21c14040830491830c304e1020c35410750430870481000c304008904408128114124708304d0420c4b017940031c134b08304c1c20c12c30430c12860836140031c12c90830471400c32f005e2800c70491c20c48c10ad0030870ef044c81, 0],
   [0, 0x1100083, 0x1100083, 0x1100083, 0x6c60c21c138d0830481c71860c21c304c0020c14450801030e218008704e1820d90010870503c20c12481430c13860831ef042bc60021c114208304a1c710314323704384a0031c11c30830440c20c3e41135041d400401c11c20030c00490c10041012070830760010070ae05605c18308704d1420c13410830521820c11810830760010070460420d6041c400401c134c0830891850840c12cb2881050c12891c31030521020c1d800401c2b8107418308704b2020c3bc106a04bac1, 0, 0x1dc70031c120608304b2820c11c514110304f1030040c1c460021c14c70830521800c30a21c00c704d0c20c11850401030a50428070031c124708304c2c20c12c608358107100108704a2420c14860830481c61440c140208313804c8c1, 0xa020008704c1c20c11820830450020cb2000870471840040c1a810760410c70514020c158a0830490020dc1800870500820c14080830552420ca9016c60021c140f08304f34a2440c13860831ef0428060021c150808304d0420d6041d810431c13ce0830540820c11c00830760010c72a404c9010771800870491c20c304c2c20c12c10830a2041d410431c245040820820410000030300124614310128608304d3020c14860830750410c704b2820c134c0830521820c9e810750010c70481c20ca9011380439c1, 0x7e2000470491400c30532c71c414309238e30a0c60c11861450811830430020c1d820401c12c708304c2c20c14461421030902880400060d60418c90031c13c608304a0c20c15080830a000300704b1020c154908304e3420d105400300704b1020c13ce08304b0c00c30531c20c288107608100704c2020c134c0830520810c307b041d860811c1207083220041c460811c14040830ef04af41, 0xb930008708d3400c30071400c404008304404c2020c10c208304c2c20c11860801036000c11c12890830923491861860c80c1206182103138041e4c0011c11800830542020c244b2c71c71c70890c12471c31030491400c30491420c2e8107130008704d2420c138d0830531c20c1486080103076002047220042e450831c118308304b2440c304c2420c12071830c1d800811c88010b934008704b2440c304e3420c134b2030c11c61430c2b4158107100204704a2420c14860830481c61440c140708313804c8c1, 0, 0x1b18004704d3020c148618510304b2020c14040430c2e400831c12860830450420d60428060011c15cb0830503c20c11400830660830870503c20c154908313704d3030870542020c88413420c21c138d0830531c20cafc13400c11c134c0830430800c3061042e400831c12860830aa05c30008704c2c20c12461430c14040830ef041f41, 0x18c90021c13450830480420c14860830671c20470491c20c130b0830ae0428010801c130b0830511420d1041dc40801c130b0830491850c30501020c28010a21c204704c0820c1d460c11c4d410631c00870471020c130b0830511420c4b010b00c108704a2020c238c305104183138043bc1, 0x6334008704d2c20c12470830521820c11800830630c008704b2420c14450831e60428010811c128608304b2820c12850830ae041e040831c30400c10440810030811010470451013c11413070c30c1d800c11c238d040000183324042b030021c12461430c1a810b00c008704a2020c238c305104183138043bc1, 0x2e400c21c12050c01030400860440813411414810830480020c28070011c10c208304e3420c10c10030c11c308307804304706104a90107728004704c2c20c12071851030501020c4e810671c004704b2420c138d08304d1020c10800830781c30470490420c4dc10b900308704a1820c2a816120031c130b08304b2020c14040830ef041a81, 0],
   [0, 0x10c0083, 0x10c0083, 0x10c0083, 0x5800c21c114308304c2820c144d34b20118304a0c20c29c80021c12c40c30c12830832b50428000401c12040830c12c50830440020c1e000801c12c808304a0820c2e815813880c21c118408304b1420c12830831460c01c13830830471420c130608304b1400c30670010071a605104430108704a1020c12420830ef047901, 0, 0x140010870430020c20400c404414120114304d04504a1820c30520420c12c50830a000108704d1c20c11840830512c50c30a40419c00421c11020831a2041dc00421c12420831ef05000308704d2820c11830830c110208304a0c20c1d000c21c134a08304c1020c12480830502840c312804b00108704f2430c3062047a81, 0x770010c70470810440c13cb04010307408108708d24714014304c2820c14490c30c12881c30c12420831280510030870470c20c10c108304b1420cb0010c70450420c79c10a00010c704a1020d6041c460831c138d08304f2420c150c08304d2c20c130a2001030450420c28000431c13060830450420c2ec15800c21c12c908304a0c20c2e812e104c941, 0x14c0c01c11c50430c130908304b1420c12840030c308300704c2420c11450c30c22880811031a60562030470441020c30490c20c3bc16800831c11430830532010401436400831c12c00830440020cb9416c60811c130508304b0820c12430430c7bc15800c11c10c208304d2c20c148e38c2401830a72000472b50448410b93410c70461020c138b08304d2ca0c304a0c20c12c908307700200706f056042e4c0431c130308304a1420c12840836060811c12c808304a1020c3bc11ec046bc1, 0x5000811c10c00830810031411040480450c13411412870830c148108304b1420c28000811c130608304b1420c30a4041dc00811c7bc10670020470430420c688107b0830470451020c15091030c30c70c134b0830440420c12c50830770020471ef041e030431c10820401031e404b002047062047a81, 0, 0x770820c70491030c304b2020c128108304f2c904014307400204708a2061040c12c80830502880840c11c608312804b0820c704f3020c138508304d1c00c30670820c70451000c30810033c61431040c13c114138b0830440820d6041dc00831c1bc10720030470450420c39811480011c12840830a20562030470460c20c134914210304c2c80c30470820c1d060811c12ca0831bb041dc00831c2ec158e0c11c130a0830512c90c30bc05600304704a2020c2e812e104c941, 0x2f880011c11840030c100240e1831011450830c148e0430c12c10830711c204704d0c20c130908304b0c20cc9c10711820470513820c140a08304f2490440c13860836060c11c30020811030820c110308100414110404a0451c14811413cc08304e2020c18c10af20004704e0020c30810040c11030822011010470451013c1147d016c60c11c140a08304f3440c304c2c10c308f3cf3ce34d0802436c60c11c13c908304e1830c30470820c3a411ef041d470811c12c80831f80448c10671830470450020c1080083077003007231056042b060011c13cc0830542461821430533c50c304c1861040c18d50031c11c508304c1820c1b410b93410870491c20c138b08304d2ca0c304c2820c12c50835810b924004704d1c20c13090830491c20c12082040450c3e410b91c204704d1c50c304c2420c12480830440810c30ae3030870460420c12c908304a1020c3bc132604b841, 0x1e020c21c134a08304c1030440c12c30030c1d420c21c138c2c30c13471030c118308304b1420c4a012c00c11c11010831e7042e4d0021c130908304b2480c304a2020c12430835810a00030470450c20c12840830490c00c30780c1087060047901, 0xaf00308704e3430c30451010c30c204308110308220110308100430110104a0450813811412c908307800304704b2020c2ec13010811c130608304b2020c12070835813070811c12840830471820c8f413070811c124308307804204704a1020c1246083061047b01, 0],
   [0, 0x830800c3, 0x830800c3, 0x830800c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x280c0421c11c40830440420c11820830a22000870471820c12010030d73830870491420cbb8160c0421c12460830461420c12040830f405d2030870450420dd3830870481020cbb81128043bc1, 0x780020470490810c304a2020440cc00204704a1c20c128608304c3070c11430440020d604c00204704a1c20c12860830471850c30440020d83000870491820c11850830481020c3bc10f4041d810831d00030470470c30040c100210110114208323704c00204704a1c20c12860830471850440c11000835810740030470490800c30400840440491400c33000811c12c70830501820c11400835813000811c12c70830501820c11400830ae1800470491850c30ef04ca0112804bc01, 0, 0x1d400831c12840030c10021850840481c20c11c40c11030780020c70bb041e000831c1c400831c12ca08304a1820c13c90830482051040c11c71440c50c4a01541, 0x18880021c15101430c11c40821030492020c23c70030c2a860c21c13cb0830544040c40c13450830523030c308f2c70c3128042b080021c148e0c30c134b14110308e2860c312405c1c20c70481420cca4107500300704b2820c10800830461420c30780030070bb056041e000c01c1d400c01c12890830490c20c4a010ac00108704a1020c12060c30c23081030c3bc1267041c400c01c134c08304c2020c144b08304a2871840c12491c61450c11410830780030070bb0581c20c70ef04bc01, 0xb91c00470481c20c12450c30c12061421030430020c11830030d20030470450410040c1e000c11c5b013000c11c11c40835810750030470481c20c11c30831280439c1, 0x1d400c21c12840030c10021850840481c20c11c40c110307800308704d3430040c2ec107800308704d3430040c1c400c21c130b08304b1c20c328a2890850c124918510304820614414304d3470c40c4a01541, 0],
   [0, 0xad0020470450400c30c204011104414130114404e04504d0820c154208304d1020c1c430421c13c92080450c30821011030810044c110704e0451814011411410830514020c158f1830c138c0430c150d2c30ce041dc00c11c12810830420020c1e030421c13c30430c9a810750c108704f1c20c13ce08304d0400c32b4049b8107a00004704c2020c2e4d0021c140c08304f38b0c304e2ca0c304d2830c30ad049f810bd0c108704e1820c138d08304d0820c12c90030c12ca1830c1a41, 0x790000870461400c30460c20c13cf2cb2cb1070c12c41040c10470c138d1030c1e000c11c13cb08304d2490840cd041d400c11c134c08304f2c20c110008304a0810c326b041e000c11c14850030c100214110140c0830440820c1e010811c140c0830440820c9a010750420470521400c30400850440503c70c304f2c20c12c108317c042e440431c138d2830c13090030c9f81231041d460011c140c2c30c13840830430820c13030830021040810050c40c204014504410308010a04404114114004b04508134114138408304d1020c1d470011c144d1c30c13c508308e2441040c60c134408326e043ac10bd04204704e3450c304d30a0040c12c708317c044e01, 0x4000c11c22080030c04471440051020400c40810c41012c11413cb0830430820c1d060011c144d3030c11850830c12000830730000c70e50448010740830870514020c140d1830c110308309438e2880860c134c0c30c9b410630000c704c2c20c13820030c18c00031c134c0830553000c30630000c704f3cd1040060c2f830431ccac12eb041c410a018004704f3820c138a08304d3010c326e049f813c00c11c21430830502861840c11851030c138508360c0021c14480830501820c114208304f3850c30aa042f400811c134c08304f38c0040c134408326b05200204704f2860040c100208110110308304c2020cca810a100304704f3c51451011c304008104404008704404d30a0040c12c70832a1044e01, 0x1d470801c144c1801030810030c110005004504b1020c138308304b0820c2b460801c138308304d0810c3268041d480021c15090830532010c332c041d490021c118008304c0020c20400d00800c4001141141c490021c160d08305138c0c309641028814338107a18100704f3820c1c410b93c10870503020c13ce30b10304d2c30c312d04c24008704f38b0c304e34b2840c130a0830ca8810ae042f490021c134c0830c13091c30c12ca1830c1a41, 0, 0x1e460421c13c71830c140b08304f3cb2cb2c41c304b1020c22850c30c218304d0c20c1e400421c12491040850c14cd0830cd041e010801c144d0830450c20c12850430c1d410801c14901c30c144d0830502c514214304c0820c5f010790010870440820c13840830aa042e4a0031c138d08304d2420c9f81231041d410401c21450030c038508010408100324800310304404504c2820c307500100704c0810c3268042f410801c134c1030c130b24210317c044e01, 0x791810c70524420c11850830440820c30550c20c13030830c2f870831c145038610309140f3cd34d3412430430820c2f870831c14103cd1850c10c20833af049ac11080c21c110208304f30b0840c12410832c00401ccb8116c04d20308708f0c00c304008804404e34a0c304c2010040c2f400801c140f0830440820c140e1830c11000830670010070530420c14870830410020c1e000801c15510830410020c19c00401c14c808327e0583810870502820c13891430c4e0132f041d400801c140f0830523820c140508326b04e041e000801c20010c02c508310140c0832c00401ccb8116c04f0030070b904cb4106f0428480c21c13cf3841040470c10020411010021811013091c30c12ca1830c1a41, 0x6800801c40400c90441030811100440c114114404b04508134114130c2820050c13490030c1d490011c13c20430c134908326e041c490011c158b08304f30a0c309438e2892060c13080833810b94010c704e2820c13490430c13091c30c9f810bd24004704d3020c304c2470c304a1820c1a41, 0x1e030401c11030830ce3880440c1d430401c14080830503c20c138a2840850c12c20832b405a1820470532400c30471420c144a08305030b0840c12c108304e1c40c30750c10070512420c14500830440820c10c008326e041e400811cd042a810b94000c704e2820c13490430c13091c30c9f810bd0c100704d1420c134c08304c0420c12880430c1a41, 0, 0x1e800831c23890410050c12492430c20070c19c60811c13c10830420420c12490c20450c2b8107808100704a1020c138a08304a2810c30ad041e4c0831c25410030c20400c904408108c0441814c11412071030c144d0830501861450821c30553c20c138d1430cb08200704f2c20c13890c30ccd010790020c70480820c1bc1332041e020401c66cf3cf2081c70490c268e2492491c71c700b0c30020c11030400ce0440c130114504d0450513420c13c208307b0830070481820c144d08305138c0c304d34b0440cccc10790020c708004300f0810c4040088044332041d020c01c14d20830471420c144e3030c11030430c254f3cb2421830af0020070460420c20420811020400c60440810c114134c0430c13cc2830c1bc116e042f8f0031c11440830c148f14210305744e0840c140f0830420020cc0810070544c20c14cf0830511420c140f1030c13cb1821030710810070554910c30544c20c14860830583c20c140e1430c13cd30110326b04e042e4e0031c140c08304e2820c138d343041183331049f8168c0831c14cd08304c2470c306904cc01, 0x730030070480420c10c008307e5400c70503020c120208304e38a28a2821c30450820c1bc107e3c00870513420c118308304e2c50c30470c20c12c00830e224004704d2420c38c10aa042e500421c140c08304f2c30c304e3420c304d2880c304c2c70c327e042b050401c14090030c20400d02840c40810820441c13c114148e38710304e3440c305138c0c307304200704c1410c33350400513010401430c204010304410130114004e0450b014100705340f0c305238e1c40c14913cd3450c15cc08326e044e010ac0030070490810040c2b410b00030070503c20c13461030c138208305040d2810411c30552820da0420070562cb10214304e38a28a2831c312b045b810b94010870513420c140c0c30c13ce0830c138b2430c134c2030c9f810ac1410070c208504408008504404008f0441812c114504e0450491420c25c61441030502020c13cc2830c2b000c01c25490830c2b410b92820470514020c140c08304e0420c134908327e042e4a0811c14500830503020c138108304d2420da00300727d049fc1231049a41, 0x2e520831c208008304009018210100210110100220110138d2830c130b20210308c30b04014304a1860040c2f000c11c13460c30050c308100448110504d0450813c114138d0830440c20c108108304e0820c2e4c0c21c14060830511420c12c51030c13ce2830c19150011c2b4132f042e500021c144d0830503030c304f3820c304e2c90c304d3080c327e0400830c10040c30810040c11030810042c11000450450413811413cb0830b02c00470521c20c149144f34d18305740c0c304f2c20c9b816870811c144f1830c14090c30c13cd34208204120304e2820c99010b02400470511820c13040830503cf34b2c60c154e2830c13490830b905a2030470553820c138d2c010304c2020ca84113804cd81, 0x7a0030870450820c130c0c110304e3490c32c10801c23892492420000090cd04b10200704e2820c13480830c28010b94810c70870810c30810850440810031c11020422811040510450503cc0c30550820c124308304a2000c30790030870480820c1bc13320418cb0021c14480001030544000c30c20030811010021c110504d04518138114249134d1050c22c108304f2c20c1e450421c23020430c308218110004704404008a0440c100344110704f0452014011425133cf1850c14060830523820c144e3030c140c2c30ccdc107a14108704e1020c140c08304f0020c49410af0420070530c20c30810030c11030821011030810044c110604e0451014011411440c31030574420c13cb0430c13cc2830c2e470c11c154a2021030544020c13c40830460820c138c0430c13cb08307900308706f049b813320428120831c14451030c144d08304f0c20c18c00c21c13ce08305038410214304f0c20c9ac10b91010070501020c140f3030c138b0830c8c410b91410070513420c140f3030c154f08304e2c90c30bc049f8168c0c21c150e08304d2880c304c2c70c306904cc01, 0],
   [0, 0x1d430421c12c508304b1820c11830830491420c12050c30c1e030421c12440830430020c1ec10b00c00c704c2c90c304b1020c12871430c124918618410120304e1420c1d410811c11c00830491420c12050830eb044e01, 0x28000c21c12861030c12430830481830c30470800c307504204704c2030c304a1c20c12c81c30c12850830c12460830751800470481c50c30491820ce041d470011c12071430c12461430c12050830eb049f41, 0x7418004704a2470c304b2c82082041c304a1c20cf00304704b2081040c128708332d0590000c704a2000c30851430040c12491861860870c1ec107a0000c70480c208114327e0419c60011c12c60830460420c12410830481420d83000870481c20c12460830481430c327d042a81, 0x7a00100707524008704a1c40040c20422c91c51040c204010704404108114404804504a1c60c30491840c30751820070471840c33810751c20070471840c30481440c30eb049f41, 0, 0xa018308704a1420c11430830460c20c10800830710010070481c20c148308304b1820440c140a14110304f0c20c2b400401c12871430c1242083126041d410401c12461430c12040830eb044e01, 0x1e860431c12c60830c128508307400100704b2c82082041c304a1420c4e013c00c01c124618210332d041e800431cd041e800431c104008306700100704a1810c30491020c9f8160e0421c12881c30c12450830481430c3138042a81, 0x1c30300704c2c20c134a08304a2470c30481800c30901c70c11430491840c37cc0c01c1246083338042e500431c128708304b1c30c30481420c30491840c30451020c327e04280c0c01c12c70c30c12050830490420c12050c30d83030070471820c120508327d042a81, 0x1e030401c11c208307508100704a1420c13c91830c13880830750c100704a1420c12461430c120408312104ad01, 0, 0x28000801c12040830c10c108304a2050c30491000c30b800200704a2871c71431c30491840c327d041e800831c12051410050c6ec13020401c138908304d2440c304a1c20c12c208304a2410c30892491861861861012c306718204708f0810c30c20030811020021811020400cd0441012c114604c04504e2420c134a2430c448924924820820820410408f0c12c808307a0020c71112082080c30c10000000003c32e00419c60811c13ca08304b2860c40c108108304c2420c1e800831c12481011032e0041ec20c01c134a0830492060c304b2c82081c70c80c9b41333049f410790020c704a1c60c30471820c11c5083332043b01, 0xb94010870491820c12860c30c11c61030c11010030c11c40830c2b100421c12470830461400c30481430c30b00c100704c2c90c304b2060c304a2871c71450480c13c60830b014100704c2890c304b2070c304a2871c71851c304f1820c8981138049f41, 0x2e500021c12c80830451020c11c40830500820c11850030c12050c30c1e800c11cd042c090011c130a08304c1420c12c81830c128a2871c71450890c13c00830481420c2c0b0011c12ca08304c1420c12c81c30c128a2871c718520304f0020c1205083226044e01, 0x19c70811c12450830430020c29840401c12ca2030c12871c31030491020c12081451450470c4e0106704200704d2020c304c2420c12c70830632c008704d1850c40c11440c11030430420c124400010304b2070c327d041e800c21c12871c20001832e004b04200708618618404000024334107900308704a1c60c30471820c11c5083332043b01, 0],
   [0, 0x1080083, 0x1080083, 0x1080083, 0x85144080143, 0, 0x85144080143, 0x85144080143, 0xaa3800c704a2050411430470820c10400830611820c704a1c20c12492030cc04390e0031c12881861450c11c40430c12410830b73800c704b2ca0c30d04091c41040c80c11830830dc0429010bf2000c70471860c308e2c71440c12430830c4d410e33800c70440420c12061041030461450c30492070c40c32cb1440c30410490cce41, 0x1d0020470542470c304a2420c12060830440c20c130b1851030491400c30bd0810c70471420c108108327805d20004709138d2840c118408304b2851411430491020c6c410750810c70461020c238b1c51030440c20c59810750c10c70481820040c10022011011840830471430c40c234a1841030451030c30410480c4901, 0, 0x1d3800c704b1c10c30481861041001c30400860440460820c30470420c12cb2c5145103082283, 0x74e0c21c12860430c12051410050c10021411011861430c1185083, 0xb00000c70471420c30430020c2f420421c12c808304a1c60840c1a4107108108704a1020c248f2c91030510c20c11c20430c11851431033810ad08108708e2c71440cce410750810870491820c238b1c51030440c20c59810750c108704b2020040c10022011012460830482071440c234a1841030461861440c30c80c4901, 0x1ec00c21dd0030870460400c30400860440471c71841430471820c1a41, 0],
   [0, 0xb2c6144000183, 0xb2c6144000183, 0xb2c6144000183, 0xb2c5102000183, 0, 0xb2c5102000183, 0xb2c5102000183, 0x68c0431c11441030c10c20830491450c2143, 0x68c0031c11441030c10c20830491450c2143, 0, 0x2fc00831c12480830c20420811020020811020421c110604a0450482061451430471820c130c3061031830a70020c70492020c11851441050c11830830430820c2ec1, 0x68c0421c11030c30c1081083, 0x68c0021c11030c30c1081083, 0x1e0420c704b2010c30800830440810870441812811411c40830440c20c11850830450c20c3, 0],
   [0, 0x86143080143, 0x86143080143, 0x86143080143, 0x2143080103, 0, 0x2143080103, 0x2143080103, 0x1808100704c2480c304a2020c12810830420400c30430420c2ac20401c12c81c30c12810830471450c30430420c2b0107408100704c2480c304a2020c12061830c11c10830471810c30733010c733a048d81, 0x1f460811c14100430c20420811020400c90441413411412061430c11c51431030501030840c12860830491020c30ab20004704a1420040c12880c30c12cb2471c50c12860830491020c30ac05b20004704c2820c130b2481030461020c22061861801830492471451430451020c8f016c80011c140a2410450c100214110100234110134b08304d30a2440c22ca1c30c22471c71c018304a2880c31430461420c12071811030733000c733a048d81, 0, 0x29c00831c12030830461030c36080031c11850830471420c21850830c7dc1, 0x750420070481850c30480c20c11c30830851010c3, 0x640400c70882000c30070c00c40400850440851010c3, 0x7d00308704b0820440c100220110204220110204a0450420420c234d34614104020307e1c00c704a2020c22481430c12461430c11c51030cd0429c00c21c12440830471440c308c30c1c51030c80c6d01, 0],
   [0, 0x2040083, 0x2040083, 0x2040083, 0x2c060431c150914110304c2440c304a0c20c12890830492460c304f2020c1d480021c12050830a2041d490021c12060830471020c3901, 0, 0x7e0010870741830870800430050c20c40440800c304008404407b1830870491820c11c208333b044e01, 0x1e3010870481420c40810870470420c698174c0421c13c60030c10022011012c608304a2020c10c008304a2050c30471020c4e01, 0x1c0830070922440440c10020411010021411011c71010450c11c608378c0c01c11c6083481, 0x1f800811dd30304704e1400c304008704404a1420c12470830480020c12471030c4e01, 0, 0xab1820470491420c10c20830511c60001437060811c12450830490820c12410830e0041f800831c6ec16c80011c254614110304008304404008804404a1020c12481810450c11400030da0020c7481269041f800831c21040030c028508310118408010304008404407b1820470491820c120708333b044e01, 0x7e38308704b0c20c10c30401030460410c30502c50811430b05810c70543460c304c2420c12c82071030511c60c40c12470834810ac0c10070512460c31430461850c30470020c2b810ac0c10070461850c30ac1410070461850c3226042c030401c134b0830461420c30491820c1205144103138049941, 0x288d0421c12081c30c12870830631800470840020c10022011012040830490c20c690107e0420470aa041f800c11c8c410ac3400870460c30001430491820c2c060011c238914410304c2c20c12cb2030c144a0830b020004704c2420c12cb2030c144a083481138042fd30431c12c80830461450c30491861440c120608333c04ad01, 0x6c70811c11c50430c10020c11010021811012470830451440440c10c00030c2f080021c124808307e00308704a0c20c12000830751830470b904e0419090021c120308313a049a01, 0],
   [0, 0x471000c3, 0x471000c3, 0x471000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0xa03010c704a0420c11c30030c1c800c01c5ec14420c01c11010830a504d0020074414400c01c1a81, 0x1460811c138b08304d0420c12020830470c10c304a1020c307f38004704e0c20c134a0830460420c12c50c30c1c860c11c12c50c30c698117b04d00204716c04d0020474460c11c1244083172041801, 0, 0x660020c70410020cd0020c73413480031c12460830480c20c1a81, 0x663830870430020cd0030074413480c21c12460830480c20c1a81, 0x1fc00c11c11440c01030013ce24310150108304d2020c28060011c13c91030c120208304d1c50c30b404198c0c21c13471430c130908313505418004704c0820c11c30831660419860c11c12c808304a1020c30fd04d00304716c04d0830870480c20c1801, 0x671800870450420c12030830660030870440020cc0420c70471420ce041f01, 0],
   [0, 0x1100083, 0x1100083, 0x1100083, 0x1e000801c20400c20441012c114304c04504c2820c14420430c1e060801c14420430c1f810761c20c70470c20c12c90830460820c2ec13c00c01c12010830491400c34060c01c11420830461420c130b0830ae00100705554e0c40c13ce3430c13081430c4a016c00401c148f24310304c2050c30503c20c994107820008704c0820cbc416000401c138a08304e0c20c34c10a00010070ae05105518300705038e1421430543cd0c40c138108304d1030c37000401c170e1030c134c08304d3080c304d1020c1d016c00401c138e30c3030c70c130b1c30c138a08326505800100704d2420c6bc10a00010070460020c2b810670010070460020c1d000401c138d0830492040c31380469810e605c0010071030401040441010031011040800c40441020401040440c204010d04418138114704f0451414411413cb0830491420c12480830481c30c30550820c28000401c11400830ae041d860831c13c608304a1820ce04bb010a00010070420020c13400830670010070440820c114008360e0421c120708304c0c20c4e01224041e060801c1f810640419c00401c130a0430c1081083077001007231047bc107a0010c70420020c280c0421c134408307b0419c00401c118308304c0820d105e20308704a1c20c4a010ba042b01, 0, 0x1d410831c140b2030c110308304e3020c13440411030a00010873810750010c70471820c12ca0830460020c2e060021c11c20830f8044e017c00421c21040c20050c13060830541861410460c12840820050d40010870861420410460c10800837000421c134908304d1c20c13470830461850c3138041d0106f0010870461830040c2f014410670010870740010870491420c12400830481020c31380468816000421c11c30830741830870440c20c138c0c30c13440430c130b0836000421c12890831ec0429c00421c13080830430820c11020030c28c60c21c120508304c1820ccf414060c21c11c408304b1420c2ec1173047e010a000108704a0020c2e460031c130a0830461420c7b010ae046bc1, 0x1e060831c11420830460820c1d460831c130b0830520c20c14420430c4a0107420008704d2861440c13841041010410090c12c80830742000870c208104408100308110604d04510138114134a18510304c2420c1d400831c138d08304e3020c11810830ba0418010a00010c70bb042b810aa0010c70594040c30511c20c140808305034d2421430781820c704d0c20c2ec15860c21c14091030c13cf34d0c50c138e30c1821834414460c21c134b0430c7fc14460c21c10c20030c1d080021c13482030050c10021411014101430c13cc0830a70010c704f2c20c13c00830450810440c23490430c2ec10ae0010c704c2420ccfc12e1048c414c80021c11040c010308100300110704f0450491420c11010401036c00431c14c30c30c134708304f3010c30430820d02000870451020c12430830c13cb0831b40580010c704f2c20c13cb0c30c39815480021c128408304b1820c7a41223041c880c21c130308305138e0040d80010c704e3420c18c10740010c704d2420c120108306004bf810781820c71f80428c80021c120308304a2420c4a0133e041c460831c13c70830553820c138d08304d3090040c10810830a00010c70bb042b810a00010c70440420de20008704a1c20c4a010ba042b01, 0x2e000801c124108307a0820c70481020c134b0830430020c2f0106718204708a0400c30800840440810033411010460451412011412c410110307a0020c704b1020cb9412c20801c13cd0830d438e1c51450880c10c208316e041e800831c13460830420420c10c00830a018204704f1410c304e3020c2b8107b08300704d3020c4a012b204e041e880831c12440830420420c10c108378c0c01c11020830470820c4a010a00020070410020ce0428000801c10400830a008200704c2820c5b810ae051042e4d0431c12c908304a2480c30492020c7b81, 0x1d4d0431c138c0830490820c13c10830430020c28000811ce0419c00811c688170e0011c130b08304a2420c13092421031380440020470573871840c11810830490020c1d430431c138c0830490020c13090830c698107400204704d3020c130008304b1c10c31a205838004704b2820c6bc10a00020470460020c194c0c11c11010830f8042b81360041c4d0431c138c0830461420c154c08304b0c10c30532820c304b0820c280e0011c13430830c10c20030c2b810a00020470430400c30a700204704a2420c1241083138048a810f9042e4d0031c12c908304a2480c30492020c7b81, 0, 0x710810c704e0820c30821411030800c50440810031811090500452014411414503c30c13070830553820c134b2851030533010c30520c20c1d080011c130a24410304b2020c1f816080011c12870830aa0419c20831c130a08304c0820810001c30a00020c70510820c1bc10bb0552000470c20830440c108b0440c204011204418124114404d0450471410c305028a1021430490810c30491020c28000831c114108307b2000470481841040c13cd1030c4a013810721830470491020c30480020c39810a03800c704b0420c1d080011c138c0c30c13450830c4a0107e0428c80011c13840c30c120308304a2420c19ce0031c2ec10a105618304704f3430c304e38410214304d3450c30460c10c20835860c11c13c50830c13861011030440c20c18080c11c154e08304d1430c30f8048c413460811c7fc10ae04280c0031c13030830440420de20004704a1c20c4a010ba042b01, 0x790420c704f1c20c12cb1030c134d1c210304a2020c13070830632c00c704d2020c120108338106f30308704d1420c12030830440020c18c90031d3047fc10a01830470470820c130a0830ae0428000c01d1041e8b0031c11820830b938008704e3020c12020830491850840cb8810bc2c00c70491020c5841128042e4d0421c12c908304a2480c30492020c7b81, 0xac18004704e3050c310c14510314304a2400c30522410c30482010c30670030470440420c12490c21030710c108704d2c20c21410830542c20c130c28a0c50c12c91421032b404acc10750c108704c2820c12010830420020c1c430421c13cd0830573820c13450830c130b1030c11c008307134108704d2c20c154c08304c2c30c30f80510428000c11c2b810ac1800470513ce0c40c138d0030c15860810450c24513cc30c30a0090c1c4d0421c20800830400923470c40471400c304008704404d2c20c154c0833610418d20031c138d0830450420c130b0030c35142c41020002031b1042e4c0021c124108304d1820001430ae0428000c11c11000830ae00304704a1c20c4e0133f04b841231042e4d0021c12c908304a2480c30492020c7b81, 0x751830470c10030811040c20040c11040c20401480440c11c114104b04510134114130b0830430820c11420430c1c460c11c138d0830451020c14cc08304c2c20c12ca1c01034410751c204704c2470c304b1000c30a00420c73810bb042e430421c12c908304a2480c30492020c7b81, 0],
   [0, 0x450400c3, 0x450400c3, 0x450400c3, 0x1040083, 0, 0x1040083, 0x1040083, 0x613010c70450c30040c10020c110128a283081183, 0x613000c70450c30040c10020c110128a283081183, 0, 0x1d0020c70451020c424924514510410200000d0c11c50c30c114108304a28a2830811c3, 0x184c0421c11430c11030450800c3040082044, 0x184c0021c11430c11030450800c3040082044, 0x1d0030870450c20c13461441030471430c30451430c304a184081143, 0],
   [0, 0x850800c3, 0x850800c3, 0x850800c3, 0x1140083, 0, 0x1140083, 0x1140083, 0x5c20c01c11020835cc0c01c11020834815c00c01c10c108313505d3030070490c20dd00300704a1020dd08300704a1020c5f811a4044a01, 0x170830475cc0c11c3e015c00c11c6c417420c11dd0030471b105d3030470f8044a01, 0, 0x28800831c2a800831c12c708304a2020c12480830480820c4a01, 0xa20030070430020c2a800c01c130808304b2420c12880830c12430831280418d20431c11000830480820c6c41, 0x634c00c70470820c12860830490c20c2b0c0021c12450832f10418d20031c11000830480820c6c41, 0x1010831c11c1083, 0],
   [0, 0x1050c2040143, 0x1050c2040143, 0x1050c2040143, 0x3143040103, 0, 0x3143040103, 0x3143040103, 0xb72000c70480420c11c50830420420c32cb2450c50c28c00801d6042a880031c12060830430420c11830430c5e81, 0x1c420431c124708304a2020c11c50c30c11851030c12071411030ca2881021430a50030470440c20c11840c30c5a81, 0, 0x7080031c12070830481820c11440c110304b2cb1030801c37480031c12470830461020c11c208304b2cb1c71440c80c3bc1, 0x1c2030870471820c11440c11030461020dd2030870461020c11c00830461020c3bc1, 0x750020470440420c11000830461020c1d410811c11c00830451020c7e01, 0x39460021c10c108304d1850800060c2a860021c12460830c12850430c12440830492470c304d2492061460c5e810a300308704c2081c40060c98010e518008704c1440400060c38060021c12070c30c11820830c13082071441830ef042901, 0],
   [0, 0x72050c2040183, 0x72050c2040183, 0x72050c2040183, 0x72040c2040183, 0, 0x72040c2040183, 0x72040c2040183, 0x1080083, 0x1080083, 0, 0x1080083, 0x613010c70460020c11000830400820440482081440811c3, 0x613000c70460020c11000830400820440482081440811c3, 0x611800c70470420c11450030c10020c11012451440c21830482081440811c3, 0],
   [0, 0x460c00c3, 0x460c00c3, 0x460c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x840c00c3, 0x840c00c3, 0, 0x840c00c3, 0x39080031c12870830471820c30450020c184c0431c11850832340438c80031c12460830461420c32050810450cd881, 0x39020431c12870830471820c30450020c184c0031c11850832340438c20431c12460830461420c32050810450cd881, 0xbd0020c70460420c12470c01037480021c12070830461420c11830830471020c6f01, 0],
   [0, 0x105103080143, 0x105103080143, 0x105103080143, 0x1d2030870492070c30481820c307504200704a2020c11c60830481c20d605d0030870481c60c30470820cd8c10612030870460420c9ac1, 0, 0x1c0420c708004300f2870041010021411011850830471820c1184083001203081040183040088044001141141d010831c11440830492020c120608327a041ec10831c1144083279043bc1, 0x1c410831c20010c04ce2c110404008404404008804404b2420c12070830492020c11451030c11c40030c11000830612000870460420c9ac1, 0x750c10070481850c30471820c10c00830612030470461030c37480c11c12071830c118304010326e043bc1, 0x18800811c114108304b1c40c40c2ac30431c11840c30c2b01, 0, 0x182000470492070c30420420c11840c30c18480011c11840c30c9ac10620020c70a60820c70481c20c11c508316e049e81, 0xa91c20470c200318c0502021430420811030820c110100210110604d04504b2820c12880830450c30c30461450c30451020c2c110021c20022890840810800440451440c30471400c326e0429800c01d60429800c01c20400830810820440a60030070a93410870492020c12061451030471440c30ef049ec1142, 0x1d440831c11851030c10c2083, 0x1d440431c11851030c10c2083, 0],
   [0, 0x471400c3, 0x471400c3, 0x471400c3, 0x1140083, 0, 0x1140083, 0x1140083, 0x173030070440820d70830070440820c69015c00c01c10c108313505d3030070480c20dd0030070491020dd0830070491020c5f811a4044a01, 0x5c00c11d70830470460820c29415c60c11c11c308304b1420c12840830c5c810ac3000c72f1042b0c0031c11000837400c11dd1830470440020c12ca1430c5c817420c11c12891030c29411a6044a01, 0, 0xaa3800c70531840c30490c20c12ca08304b2890c30491420c2fc00831c12c708304a1c30c30491c20c29810a70020c70bb0428800831c2a800831c12c708304a2420c12460830480c20c4a01341, 0xaa00300704a1820c12480830481420c11c20830a20030070420020c2ec1, 0x18d30031c11820830491420c12030830ac3000870481020cbc410644800c70471020c6c41, 0x1010831c1181083, 0],
   [0, 0x461400c3, 0x461400c3, 0x461400c3, 0x1140083, 0, 0x1140083, 0x1140083, 0xe33010070471420c12480830471420c11010830440c10c3, 0x38ce0011c124808304b2820c12860830481820c11420830451030c30e03800470471820c12030830471420c1101083341, 0, 0x380e0031c124808304a2420c11820830481820c11420830e33010c70481820c12030830481820c11420833410a80020c70c20850440400870440c20032011000440450e03800c704a2420c12ca0830430820c12470830460c20c2dcc0431c11c50830481820cd04d9010a90020c70461020c8084f01, 0xb00c100708b2490401430810030811020421411030490450492020c11860c11030451020c30b60c10070492020c11860c30c11440830c2981, 0x380d0421c11c408304a2420c12481c30c12040830451420c30b62000470471420c11c60830471420c11440c30c4e41, 0x614820c70481c20c11840830a80030873810b62000870461020c11850830461020c4e41, 0],
   [0, 0x471000c3, 0x471000c3, 0x471000c3, 0x1100083, 0, 0x1100083, 0x1100083, 0x7420c01c12430830820400c304008704408108704408008a0440481820dd00300704a0c20c20810030c10022011020422011020022c11012470830491820c4d410e400200708108604408108704408008e04404d2820c11430830471020c208008304a1820c21000831af05d3030070460020c20022811012060830481c20c1040083481, 0x1d1830470490820c23830030c10021c11020022c11012470830491820dd0030470470020c20022c11012470830491820cd05d0830470460020c20022811012060830420020c29417460c11c12810830c20401040440c108d04400118114134308304a2020c12870830cf28a10214374e0c11c13c008304008904408008d04404b2420c130908304a2420c10c00830a505d3030470460020c20022811012060830481c20cd043e01, 0, 0xe03800c704b2c60040c20400cd2c21020420811020022811012891821030461410c30470400c30e03800c70490c20c11440c30c11c20830480020c39000831c24850c21030500420c30821411020422411030800ca0440c204010b0440c108b0440c130114128708304a1820cb9410aa0020c70460020c20c20430c120208304008704408108704408008a0440450020c38cc0431c11810830810860440800890440f804d043d41, 0xe63010870430020c20400cc1421012c208304b1000c30c20860440c10890440811c11412070430c39900421c12890830492460c30e63410870490820c40c21011030400c404410208d0441812c114404c04504b2820c10c20830492460c3139042c030401c11810830c20030811030422c110404904504b2020c11420001037012650439000c01c12450830850c20c30500820c20c20430c20421011010022011020422011020022c110128708304a1820c398c0421c12c208304b0020c1002141102002241112042d830401c12c80830482050c30471000c31ee042981, 0xaa0030470830810c304f0020c10022411020422411020023011010c10830460020c38cc0c21c138008304008804408108804408008b0440480420c3e010e638008704b0820c11810830c20401090440c1089044001281141c410b64800c70820400c30400860440810860440800890440481420c6c410e64000870471820c11860c30c4e81, 0xbf0030870c20401040441030431011040c22411040800ca04410208b0440c11011410c10030c18410831c12800830c108a04417c042d880021c40c00c50441030401050441020850441020032c11040c10cb0441011411413030830460c20c12020831260418440831c12800830c20032811018520831c13010831010030811040c10cb04408128114128808333c042d830421c30820c11030810042811030800cb04404c2420c12491830c29810a80030873811ee0439000c21c24050c21030491020c30821411020421c11030810042011030800c90440c10890440481420c12040832e5042c080021c20400c60441030031811020021811040c10c80440c20890441020032c110408230110304404504c0820c11820830460810c30a80030870c2003101103082181101002281107b810aa0030870840c20c304d0420c30800c50440810860440c20860440c10890440400890442e5042d080021c12ca08304a1c10c30410020c18410831c12c00830c108b04404008b044123042cc80021c23030430c20400c30440c20870440492020c110208010322a042cc90021c130b0430c004304404008c0440492020c22050030c12491c410313a041a41242, 0],
   [0, 0x21c5100103, 0x21c5100103, 0x21c5100103, 0x471000c3, 0, 0x471000c3, 0x471000c3, 0x1d08300704b2020c12c808304a1420dd00300704b2020c12c708304a1420c4d4174c0c01c128708304a1c20c12480834810b63010c70440020c4981, 0x7420c11c12460830491820dd30304704a1c20c12870830492020c3e017400c11c12050830481020c6c41, 0, 0xe43010c70840c20c12c80830481c20c22080401030451400c30e40020c70491410c30400830440400840440400850440481420c11c50830aa0020c70420020c39020431c12870831a604e044f41, 0x2c4e0021c120308304b1820c39820401c114008304008c2830c40400860440470820cbc410b00810070480c20c12c92030c12420430c99410e400300704b1c20c12050830471420cb9410b63010870440020c4981, 0xb64800c704a1420040c10021c50840470020c39000c11c12450830461020c5981, 0x18410831c12070837410831c1204083381, 0],
   [0, 0x860400c3, 0x860400c3, 0x860400c3, 0x2040083, 0, 0x2040083, 0x2040083, 0x38ce0031c11850830460410c30430820c2ac00801dd0020070451020c11830830440c20c1a41581, 0x1d420431c12070830481c60c30471830c37800811c11850830f8042ac00811c99c17860811c11c60830471820c12440830451010c3172042b4d0431c11420830470820c1a41, 0, 0xab0020c70610020c70430820dd0020c70440c20c11030830bb041a41, 0x643410c70820020c10021c11011c30830e33800870481c20c12010430c11440830ab3830870461420d6042fc10644010c70460820c6d01, 0x750020470492030c30471820c10810830461420c307534108704a1420c11820830f8042b400811c11440830451010c30ef042b4d0421c11c50830470820c1a41, 0x2ac00c21c39010831c11c60830491c20c12040830471440c30471830840c1a41, 0],
   [0, 0x1100083, 0x1100083, 0x1100083, 0x19140431c12c80830c12860030c2a880c21c12c608304e2c20c24cd1841040c70c130b08304b2420c12860830aa0418d40431c10400830634810c704a1c20c2e811ef04394b0031cd9410635410c70490020c11c3083481, 0, 0x1070831c12850830481020c40420c704b2420c12860430c12050830ba05f1c20c70480c20cbf01, 0x1d00308704a1830c30460820c13880830480420c2b000431c2c000431c12890830491420c120308326b042881, 0x635420c70440020c12860830635020c70430020c12860831a6042b000801c11820830491820c2a810634820c70491420c12050831ad0418d30831c13040030c004c2021012c208304a2020c12050830635c20c704b1820c12450830492040c3137045b81, 0x10d0431c12c908304a1420c12481030c40c10c704a2020c12050831a605f3410c70480c20cbf01, 0, 0xac0820c704a2020c12440830ac0020c706f05d18304704a2881c40c12450837400c11c12491c61030ba05d20304704f2420c12040830f8049b41, 0x2b000c01c11400830e600300704a2420c12450830c120508326b042b000c01c2c000c01c12890830491420c120308326b049941, 0x1d520831c1182083, 0x1d520431c1182083, 0],
   [0, 0x1080083, 0x1080083, 0x1080083, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x74e0c21c11830837480c21c12040830460c20c7e810613830870470420c11850c30c9ac1, 0x1d0830870490020c20400c904418128114304b0450481020c11840830450820c2b420421c12020830ad0c10870492020c48410ad0020470e8042d800031c11c40830470820c7f41781, 0, 0x74e0021c11c20830460c20c2b400831c3a010ad0020c70410020c2c400831c12071830c11c208326b044b01, 0xb30010870c20431820400c70441012011410490450450820c18540831c12470830492020c2c030421c12482030c3a010b60810870471020c79010b60010870460c20c7f41781, 0xb30000870c20431820400c70441012011410490450450820c2b450431c11c60830b60000870460c20c7f41781, 0x2b400c21c184a0031c12060830615000c70491c20c12480831eb0418520031c12070830481c20c6b41222042b400c21c10400830b10030870471850c326b044b01, 0],
   [0, 0x62851030c0183, 0x62851030c0183, 0x62851030c0183, 0x1140083, 0, 0x1140083, 0x1140083, 0x1d00200708204304c2c00c304008c2860c400b2840c404a1420c13881c710304d2860c114304c1400c30860c00c36860831c228a2080050c01c60031010021011013071851450c70c22cb2cb1c61470c6981, 0x1d00204708204304c2c00c304008c2860c400a1400c404a1420c12481c70850c12c91811030481c50040c32cb2c514410410300b0dd08304708c30a2810060c10020c11010021811012492071c714220308d3492071430451020c42cb2cb14510410410308d0c6981, 0, 0x610020c70490020c10022470c310120308304c1851440c22cb2cb2cb1850402830bf0810c70871850c30411c30482040c304c1c71851450c80c22cb2cb2cb1c61490c6981, 0xaa00300708b2cb1861851412430502892440c228a2890850c13892481c71470c11850830471810440c2f820401c138c3050850c20020c11030800c50440c204320110204504500124114108108304e1c70840c12071830c11c60411033660419050431c40400030c228a28a0050c01c60031010021011013051430450c11841030050c8901, 0x713410870ce38d08014304c2c700014304c30c2c61810480c12cb2890050c10022070840470420c12081c618018308c3061451011c308b2c50c00001c30aa00304704d2c70440c10021011010021c11012892080c50c32492492481432030482081c61840480c114408304b1c5104143701, 0x6100308704b2cb2890060c10022070840480020c100220608310130614510304b1861441031c36860021c22491c70401830400861421010020c11012c61441040870c6981, 0],
   [0, 0x2185100103, 0x2185100103, 0x2185100103, 0x1e2030870481c20c12071030c11010837480c21c12ca1c30c12440830491830c40c12020830440420c3bc1, 0, 0x7800c21c12460830450420c12070830af00108706105d0030870480c20c12050821030440420c1a41, 0x1e2000870481c20c12071030c11010837480021c12ca1c30c12440830491830c40c12020830440420c3bc1, 0x7480c11c12891830c12050c30c12040821030470c10c37880c11c11c60830471830c3581, 0x2bc00811dd0830470481c20c12050c30c12040821037820c11c11c60830481c40c30ae048f41, 0, 0x7480011c12891830c12050c30c12040821030470c10c37880011c11c60830471830c3581, 0xb11820470470820c12810830491c60c30e620004704a2460c30471800c31210439890011c12050830461830c30f9042b090011c12460830492020c11850830451420c3441, 0x2c400811c12030430c10800830810030c11060470450491c60c30ad1020c704b0020c20400c30441811c11413850430c2b810b000004704b0020c20400c30441811c11412050830450000c307b042d800011c12870830470410040c10810830b318004708100318404d04504a1c20c12070830491c71840c8f410640000470471020d604bc41, 0xb11800470470800c30810030c11060470450491c60c30ad1010c704b0020c20400c30441811c11413810830ae042c020021c12800830810030811050460450440000c33810ad00304704a1c20c12400830420420c2ccc0021c20400c60c13011412860001030471820c3e010640800870461420d604bc41, 0],
   [0, 0x1100083, 0x1100083, 0x1100083, 0x39d50431c13460030c20400ce04410128114504b0450521430c30492020c12881c70c50c11c40830c2c000401c128410210304f0420c1ec10b04810c704f3420c12860830471440c30491840c30e75010c70503820c13c50c30c13080c30c13490830491840c313704380a0831c140f08304d2c20c138c08304d2420c11030830481430c3365042d950431c12881c70c50c11c40830d2043d410b60010070430020c4c41, 0, 0x611c20c704a1420c30492060c30612820c704c2c20c12881c30c11c40830cd9c17410831c134c08304c1420c12c90830471020c374a0831c13ce08304e2c30c304d1420c304c2450440c12050c30dd1c20c704d2c20c130508304b2470c3331048f413810b60010870440420c13471030c4c41, 0x1d20308704c2461040c10c00830480c20c11830430c2c010431c134708304e3420c134b08304c1820c304b1c30c304a1c71040860c38080021c130a08304b2470c30481820c33680469817400c21c134c1c210304a1c20c12870830e70010c704a2020c12460831370439800431c1205083061042d810431c12ca08304a1820c13892051032a704aa41, 0xb008200704e3420c130a10110308f2c30c30001c30502820040c39820801c134c08304a1820c238a2491450820890c69810e600200704a1820c120208308d24820410104124306f042d960831c124308304f3020c13ce2030c138d2830c2d950831c12492491441070c35143471c40c70c138d2830c1bc10e74c20c704e2cb1040c138d1c30c134c2430c18010e75020c70524020c144508305038c0c304f2c20c138d2830c2d920831c140208304d24910114304e0800c31ad0439d50831c140408304c2c20c134d28a28a0c70c134c2430c3e011bb0439800801c11010830c20860440c204010c0440812811440500450450c20c13080830b00020070460c20c304a0810c3265042d800801c10c10831310439020c01c11c508304b1000c32a4042a810b60c200704a1c20c12891040850ca80136c042d800801c12000830482082020400080c39c20801c134a08304c30a2492421c304b2c82082011c30bc0439d70831c140908304f3020c118208304d2ca0c304d3090c30b65420c704a2840440c134c2430c1bc10e32400470491020cd94136b042d800801c10c00830490400c30e708200704d2820c130c2890850c12820830bc042fcc0c01cda813690439c30801c130b2830c12870830491c40c30492020c32a0042841, 0x7430431c244e38c30518304c2ca0c30481430c374d0431c13461451050c134c2c30c240d34b2c41830481430c30f8042c000811cdb410610c10c70491c20c11c40830c18500431c12480830481430c30613410c70491c20ccc410f804ad010b60020470430020c4c41, 0, 0xb00c20c704a1020c12ca2430c13c90830c228a2482080410402830481c51420801c37460c11c13880c30c134b08304a1c20c12470837480c11c124408304a1c20c12470830f805d00304704c2c60840c12c90830481420c2e810b60c20c704a1c20c12890c30c13892051032a304db01, 0xe73830870501c20c13cd0830450820c12c908304a1c20c39810c01c13cd08304e3080c304d2420c39800c01c130808304b2020ca9011ad0439840c01c138c08304d2c70c304c0c20c12c70832a30439820c01c12450830481420c2f010b604300704e2c00c30c204010304404114114204d04504c2020c39c10c01c13cd0830440820c134b2430c130808336e042d800c01c11c00830480420ca9010e62030470491c20c1205083331052042c040c01c138c0830440420c238c30c1020820002830502c10040c39840c01c134b08304c2860c308d2cb2c51430480ccc410b610300704b2870c304a1820caa410e710300704c2820c12ca1c30c12871030c12450830b204a801, 0xb00030470810033011020430450450420c11820830610c10870470020c20400cb04408128114304e04504b2420c12461030c2c010c11c138d08304d2c20c13040030c1ec10e700304704a2020c12470c30ca9011370439810c11c12c508304c2c20c12c908304a2040c30491420c18410e700304704a2020c12460830b648004704b1c20c2e810e60030470481420c18410b604304704a2420c12450832a704aa41, 0x2c030c21c128408304b2890c30890810c308d2482080c304104a0c11c51420801830b00030870810031c110004a0450b60030870470020c9f010e708308704e2c20c110308304c2c90c304a1c20c140a1c30c2f017410811c13070c30c11410830430020c39800c21c124608306f042e810b60c308704a1c20c124308304e2050c32a304db01, 0],
   [0, 0x1103040103, 0x1103040103, 0x1103040103, 0x430400c3, 0, 0x430400c3, 0x430400c3, 0xb44010c70430820c2c900431c10021811040470450430820c3bc1, 0xb44000c70430820c2c900031c10021811040470450430820c3bc1, 0, 0x2c400831c2d080031c12460830461420c12060830470420c2c880031c12820030c20400cb04418124114204a0450481820c11030830ef042801, 0x2d100421c11030830430420c2c900421c10021811040470450430820c3bc1, 0x2d100021c11030830430420c2c900021c10021811040470450430820c3bc1, 0x2c400c21c11800830b42800870481850c30450820c11020830b22800870461400c30810032811050480450412411411020830ef045f81, 0],
   [0, 0x1144080103, 0x1144080103, 0x1144080103, 0x450800c3, 0, 0x450800c3, 0x450800c3, 0x1080083, 0x1080083, 0, 0x1080083, 0xb20030070420020c2d400c01c11020830420420cdbc1, 0x2c860c11c12480830471020c11830430c2c800c11cd042d400c11c11020830b51830470461020c12070830460c20c317204dbc1, 0xb20830870481420c2c8c0c21c12870830492050c30481c40840c99010b200308706f042d400c21c11430830b50830870481430c316e042d4c0c21c12050c30c11c60c210326404dbc1, 0],
   [0, 0x450c00c3, 0x450c00c3, 0x450c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0x2c800801c10020c11020490450471020c12430830b30020070430420dc042cd50831c11430830450820c2cd40831c12850831a6042c950831c118308306904cc410b55020c70430820c12020830b25020c70480820dc043bc1, 0x18500431c12430830b218204704b2460c304b1420c12891021030b318204704008604008304408108404408008f04410138114134b08304c1c50c30470420c12ca0c11030b400204734170117204184d0431ccc410610c10c70470420c6981, 0, 0xb20020c70430020c00450440450820c2d400831c11830830480820cdbc10b30020c704c1c00c3701, 0x2cc00c01c10400830010c1102cc10c01c13850430c104204404008404408008a0441012c11412820830491020c2cc10c01c108108304a1420c2c810c01c11c408336f0428410b53830870440820c12400830b23830870491020cdc010ef044b01, 0x18500421c2c810c11c13450030c204e3421020420811010021411020460450481420c12881430c2cc60c11c10021810020c11020420c110200238110304d04504c2820c12ca1030c12830430c2d000c11c2d010c11ca9c1341370045c810613410873310418430421c6981, 0x2c800c21c10c00830011411011850830b50030870461420cdbc10b3003087701, 0],
   [0, 0x450c00c3, 0x450c00c3, 0x450c00c3, 0x10c0083, 0, 0x10c0083, 0x10c0083, 0xb14010c70460c20c1180083, 0xb14000c70460c20c1180083, 0, 0xb40020c704c1c00c30b20020c70810030411020470451012011411850830470420c1a41, 0x2c500421c1142083, 0x2c500021c1142083, 0x2d000c21c2c800c21c20400c20440411811430470450451020c1a41, 0],
   [0, 0x440c2040143, 0x440c2040143, 0x440c2040143, 0x1103040103, 0, 0x1103040103, 0x1103040103, 0x440400c3, 0x440400c3, 0, 0x440400c3, 0x1040083, 0x1040083, 0x1040083, 0],
   [0, 0x10c0083, 0x10c0083, 0x10c0083, 0x39d40431c10021c11030800cc04404d2020c12ca1430c12c61430c12840830492030c30e75410c70c20032c11012ca1430c12861451441830492441041031c30492030c34810b64810c70c20433011012840830491020c12070830c2e810b60010070c20830440c20031c11030810042011030810c80440aa0439d50431c134708304a1020c12cb28a28a0870c12ca1430c39d40431c30800c804404008804404f2820c134708304d2070c304c2820c12ca2430c69010b60010070420420c2a810b35410c70492020c130708304b2c618514304a18514414304a2440c30b35010c70c20433811011c608304b1850c304a2440c31a4044e010e74810c70c20433011012440c30c12440830480820c18410b60010070c20030811030810ca0440410020c2cc00401c00450440c20433011011c40830480c20c118308313804dc412820e74810c704b2830c304a1420c12430830481c20c30e75410c70c10030c11020423011030800cc0440cc3040c20860c12c718618218304a2851451411c304a2440c30e70010070400840440c20850440c20431c11020422811030800ca04404a0820c12050830aa042d940431c10420440400850440c20032811012c508304a1420c12480c30c690123d0439d40431c140b08304f1830c304e2480c304d2c20c130b1830c39d50431c138708304b1020c130c2cb2cb0870c130b1830d20439c00401c30821411030800c50440400850440c20431811020422411011810830aa042cd50431c128908304d2020c130c1c71450c12c71861050c12ca1430c2cd40431c120708304c1c60c304b2850c31a4044e010b64810c704b1420c12850830492030c30ba042d800401c10400830b30010070481420c12440830471020c4e0137104a082c920431c10022c11030490450480c20c12030830481c20c30b34810c704a2020c12440830481c20c30ae043bc1102, 0, 0x7470831c130b2c610304c1c20c12c508304a1440c30492030c37410831c130b08304b2420c12850830492030c30ba0418410831c12ca0830491440c30492030c30611c20c704a1451040c12451030c12480c30c8f4117c042cc00421c20400c60450020c20400c10441413011412870830450c20c11850830491020c2cc00421c20400c614130114128708304b2820c30491820c2c800421c12ca08304c2c60c304a1420c1a4112d042d800421c12030830ae0439800421c11c2083061042a81, 0x2c810431c13050030c100234608404c2c20c12480830491020c12480c30c2cc00431c20400c608100308110604c04504b2820c12c60830470c20c11440830b30410c708100318404a0450481420c12851030ca9c1370042d810431c130b08304b1420c128508304e2480440c2d800431ca9010ae0439800431c39810431c12ca08304a1420c12430830481c20c32a7041841, 0xe75c20c70810030c11010020c11040c10c904410200324110504d04504c1420c12850830461451440860c11041040c10470c12430830b65420c704a2892492441c30481440c40c124308306f0439d40831c138908304d1020c130a1c30c12c908304a1020c2d920831c30810ce04404c2820c12c608304a1020c6b410b64c20c70c20433411012ca1430c12891430c124308316e0469810b60820071030811040441030850441030431411040800c50441030832811010480450481c20c2d800801c30820811030810c904406f042a810e75020c70502c20c13c408304e3090c304d2c20c13060830e75420c704f1020c130b08304c30b2cb2c51c304c1820c3e010b65c20c704c30b2cb2c51c304b28a1c414304b1420c5b810e75820c70c10031011010021011020421c11040c10c90441020033011060500450503cb0c30471840c30533420c134c1c30c130b2830c39d30831c30400c30441020032c11040c20d00441013811412070c30c134c2030c130b1830c18010b64820c70800820440c20433c110134b08304c1c20c12ca2430c1bc11ad042cd70831c120708304a2861040c12461450c50c12840830b35820c70c20433811011c60830502820c12840831ad041a410b60820071030430c11040c21011040800c60441030832c11010490450420420c2d800801c30820811030810ca04406f042a810b60820071030431411040800c704410308330110204a04504a2420c10810830b60020070430820c12420030c1bc10b30820070011411030810cc04404a2420c11830830471830c306904dcc12420b24c20c70450c20c11030830490c20c2cd20831c130a08304b1820c12840830b34c20c704c2c60c304b2860c304a1020c5b817010e75420c704f1020c130b08304b2c71c414304c1820c39d40831c140b08304f1020c138c2430c134b08304c1820c69810b65c20c70c20032011011c71c71020870c128718310304b1420c5b810e74c20c70411011010021411030810c804404e34d1840c138d2430c130008304c1820c39d60831c40c20401440440811411020021411040c10cb04418140114140f2c30c12071430c14cd08304d3070c304c1820d2042d920831c134b08304c1c20c12c508306f046b410b60020070b60820070c20850440c20431411030800c604408108804404a2420c5b810aa042d970831c13cf38e38e1870c12851040450c13880830e75420c70510c20c138d08304e38d34d3451c304e2020c6ec10b65020c704f3420c138908304d1c20c69810b64c20c704f1020c13ce1030c138d2430c13470830e74820c704f38e1840c13ca08304e3020c134708306f042e810b35c20c704e1c40c30492020c12cb1c310304a1c618214304b1420c1a410b60820070420420c2d800801c1bc10aa0439c20801c13430831030811050440c20401050441030431c11010470441030831c11030822c110304d04504d3020c11c20830420420c2d800801c108108306f042cc20801c130b0830481420c12481430c1a41373049096042d800801c2d820801c134c0430c20400c40440011011010021c110124808316e042cc60811c12890030c00420440481c30c30ef04dc81102, 0x1d0c10c704a0420c12891430c124308374d0431c12ca28510304b2860c304a2440c30490c20c3e010613410c70491440c30481420c12430830610c10c70481420c12430831a604ad010b30020470810031811850430c20400c20440810860440c12c11412890830440420c12050830b60020470ae042cc00811c20400c608100304110304c04504b2820c10c20830491820c2d800811c2b810b20020470492020c1284083069044b410e6002047061042a81, 0, 0x612030470b24020c70502820c1284083375042d800831c124308306f05d2030470460c20cdd010b60020c70e60820c716e0439830831c12891430c12480c30c12020832a3041801, 0xb61030070810033011012840830c12440830b31030070c20401060c204334110104b0450481420c128208304e2420cdbc10b60430070810032c11012470830480c20ca9810b600300708108404408100320110a9010b604300704a2020c12440830b610300704f3830c30c20830440c204318110204224110100224110304b04504a1030440c12440832a3042d800c01ca9010b318304704a2450c30481c20c11010830b31c304704b0020c004104404a2450c30491c20c12030832a7043bc1102, 0xb204304704c2c20c12480830492020c13891c10050c2cc00c11c20400c60810030c110204d04504c2c20c130b0830491020c12892460c50c12050830b30430470c20431820020c11000450450412c11412890830480c20c12881430ca9c1370042d810c11c130b08304b2420c12850830b60030472a404184d0421c128708304a2420c18430421c12460831a60418500421c124808336704ad0116c0439800c11c39810c11c12890830491020c12060832a7041841, 0x2cc20c21c14104071860070c30824503831020400c608100304110304404504b0820c124208304b2870c304a2420c2d820c21c130c18010304008c0821010021c111c0439c20c21c118408304c2c80c30b60c308704d0c20c134c2030ca8c106128204704f3820c2d0c0c21c144408304c0420c13ce3430c138d083264042d850c21c13c508304f38a0c30530c00c312c0418470811c130b2030ccc4117c042c830c21c12ca2430c128908336f044dc10b240308704f2420c1207083375042d800c21c1bc10e60830870b600308706f0439830c21c12481030c11c20832a3041801, 0],
   [0, 0x1050800c3, 0x1050800c3, 0x1050800c3, 0x471800c3, 0, 0x471800c3, 0x471800c3, 0x7400c01c1081083, 0x7460c11c12c90830440c20c12450837400c11c10c2083341, 0, 0x38c00831c140b10208218304f0420c10c20830e30020c704b0420c10c10830e00020c704d3020c130b2430c12890830430420c5f810e40020c704b2470c30440c20cb941541, 0x39cd0421c11c408304b2820c11420430c12481830c11c60830e30030070430820c2981, 0xe73000870440020c10021c11012020830461020c38010811c12c80c30c12ca0830492460c304a1820c48410e408308704e3020c130b08304c2020c340b2491050c12882011030430820c38c1, 0xe71c008704a0c20c12890830470420c12050837410831c33891c70850c48c1, 0],
   [0, 0x1080083, 0x1080083, 0x1080083, 0x7cc0421c13c60410400070d72030870c204010a0441c12c114604c04504a0c00c31ee0562030870470820c12810030dc30108704c2820c12c208304a0820c790107405d3010870461440c30450820c4e01, 0, 0x2e000421dd0010870461440c30450820c1a41, 0x2c00431c130a2871850c11c10830461410040d50810870810c11030810c40440c20401060440c204010e0442c13c114a05004504e30c24814304d2c20c12c80830470820c11420831e9041c800c21c12c92461450c11430830410020c398107200308704b2491851430450c20c10400830a40030870492040c32e1041a41, 0x7c60811c12020830501c20820411c30460c20d72030470c204010b04420130114704d0450480420c11830831ee0562030470480c20c10810830460820dc18204704c2820c11c20830460820c7b0107405d1820470461020c12880830461430c30451020c1a41, 0xb800204704d1000c37400811c11850c30c11830830440420c1a41, 0, 0xb0820c704d2cb20714304c2820c12c10830450400c35400811c20430440c204310110308100414110308100434110a04e0452413c114134b2c81c50c130a08304b2820c11850830c7a4107200304704c28a1c61430460420c10810830450820c398107200304704c28a1c61430460420c10810830450820c29000c11c12891430c11850832e1041a41, 0x18d20031c138a0030c28860c11c30810042c110804c0451c13411412c10030c11820830461420c3a410642400c70451030c34c1, 0x1dc00c11c11830830810c11030810c304408100318110308100428110704b0451813011412882051050c12050830780c108704a2081441430491010c31e4041d430421c20400c20441c12c11411c61030c11840830470c20cad01, 0x1dc20c21c11c30830810c11030810c40440810031c11030810042c110804c0451c13411412c92461450c12880830492020c1e010811c130a2871850c12c90830461420c30461420c7b010750420470810030c110904d0450491820c118208304a2020c12040830451020c5f01, 0],
   [0, 0x1100083, 0x1100083, 0x1100083, 0x1d410801c11420401030520800c30762000870480c20c14830430c288107100100704b1c20c154508304c2451040c12030830c14880830760010070491420c2b810e804c00300704c0c308114304d0c20c1d470801c134610310308e30c0811430781c20070e8041f810711c20070471820040c10021c11012c50830513c20c158e08304f34d0840c150e30c0450c1e070801c10c10830e8042e400401c2b81376041e010801c10c10030c1c410801c12880830524020c15cf08305038e14114304f3cd3491060c1301083222041e400421c114408304f3420c138e3030c13430831b1042b400401c4e01161044981, 0, 0x1c1c20c70460c20c13cd0830543020c248d2c30c2b000421c130b08304d2c20c3f810b90010870480c10c304a2020c30e8041dca0031c14c40830450420c12040c01030561c40810460c250f3430c1dca0031c14500830430420c11820401033a50501c20c70530c20c12c708304d3070c309540e0c30741c20c70521c30c30571020c25503830c89c10a618008704f3020c140e1430c15461830820800090c888137b041d070831c13850c30c134a1430c24ce3030c29c10431c13490830513420c12c608304f1420c24ce3030c3a012a40501c20c70500c20c120408304a2440c309234b0c307b1c20c704f3420c138c1030c248d2c30c89c137a044e0107d0030870480020dc0420c704c1810c30573c20c1f870031c13cc083379041f400c21c11c20830973c61810410080c1f000c21c13c6182103378048f410a00580420c707c0438870031c4dc15470831c14410830471810c307100108704f3820c12871c30c11820830563020c38010771c00c704c1040040c2b810431c140e2471033770489c13060c21c11020430c138d0830ae04c00308704e0820c134c0830ba043a017810831c20400cc04410114114204d0450440820c134b0830b900108704f0c20c304b0810c304b1810c30e804b1c00c70503c20c110208304e0c10040c2e400421c12840830c13030030c2b810af2800c7222044ac113a044e41, 0x1ec60c21c11840c30c15851440820870c13c608304c1020c1dc80021c14481401030430020c1d060c21c14480830564020c9b412c80021cdfc106a0580010870492020ca9010741830870440c20c148e0830461010c30564020d800108704b1c20ca9016000421c13080834060c21c15050830534820c12c708309744c2082011c32a7041dc80021c2fc12200501830870534820c10c208304a1820c130b1030d800108704b1c20ca90107b1830870503020c134508326d04df810a61c00c705038b0c304d1020c138c1441030534cd2c40c9ac137d042b010431c140e3430c114208304e0c20c14d334b1037060c21c13ca2030c138308305334b0c323d0428080021c128208326e042b812c60021c14500830503000c30430810040c2b800421c14512061850c13891c30c13c608326d041d400431c12ca0830470c20ca9010750010c704a2420cf18308704e3420cdf012bf0428060021c138108304d3020c11410830ae05e0030870481000c304144f3861040810030011030500450450c20c13891c30c2e410431c145008304e1020c154f08304a0c00c326e042e400431c12c10832a404b1800870851450401430c20430c11030822411020400cf04414118114204c04504f3820c10c10830a018008704f3820c10800830ae042bc80021c13891c30c134408326b044d41221047981, 0x7608100704d0c20c13ce0830481c40440c12860c30c298e0021c13490830882010040c130c0030c1e430431c13c608304e1820c11c508304b1c20caac12f1042f110031c12c708304b0c20c244c2830c9ac10b90c100704f1c50c30503820c13ce08304e30b0c304d34b2cb2c01c30b92400470461420c140e08304f3820c138c2430c12c30830bf0428020c01c128208326e051041d800801c25060c110308e1861860801c30790420c70542420c13c70830524420c13460830481420c13cf1c30c138d1c30c13440832f10428000c01c138108304d3020c12010834410b900200704b1430820860c10c108304c30c3030c11c30a618204704f3020c138e14310304f1420c130c30c0c30470c88810792400c704f1420c12040830491020c13090c30c248d2c30cb9810011040c20410402030400860440a018304704f3820c11000830ae042bc20c01c13891c30c134908326b04798117e044d41, 0x1e480011c12060430c12c71450050c100220110120308304c0c20c12430c30c12060801030630c00c704f3020c11400836000c11c12ca0832a4042b800c11c13061830c12c308304e2820c9b410a00030470440c20c138208304d3020c2b810e80428030431c110108307b041c400811c134c0830451020c440f3c51041070c13830830c13492480820470c13081c10401830511c20c28020c11c1d4c0c21c138c0c30c9ac10713410870565020c16d10830544020c16533c30c14924101841832b4041e8e0011c11c008312b042b000811c140f0830513c20c22440830c3f810b900204704b1810c30450800040c3a0107530308705240f0c30510420c13810830a008304704e0420c9b810792000470522020c144f08304b1020c12420831b104e8410b91020c70503c20c13cd08304e2820c1344083135041c4d0421c138d2030c13c50430c158c08304f2c20c150e2830c12c00836860011c13490831e6044e013a0044e81, 0, 0x7a2000c704c2c514014300110204310130208307a2000c704e1020c110008307b1830470503020c134508326d04df810bc2000c705038b0c304d0c20c13040830534cd2c40c9ac10713010870513ce0c305640e0c304f2c20c150e2830c12c30830a020004704b0c20c9b810ae042e400831c14512c91030e8042e400831c114108304b0820c1e420031c13840c30c13cd2021030480c10c304c2c20c30e60020c704f3820c124208304f1420c305450e3040c1e0c0421c9b810ad0400450c20410401c30400860440b90020c70e8042bc80011c13891c30c134908326b044d41221047981, 0x2e4a0011c14071830c144e1c30c140e08304f3050840c138c1030c13490030c2f110021c12c708304d2c30c3161041e910021ce8c10b918304704a0800c30b91c304704f3050c30543820c10c208304c0810c32a7049b810760430070500c20c140f0830553c80440c13470c30c1e400c21c138508304d1820c140f08304f3cd2040c13470833a2042e400c01c12830030c28010801c13ce08304a0c20c3a014410b94c10c704d3020c13040830c12c20830480820c29410bc40108705038b1440c114108304e3020c30b90430070513050c30502c00c30430420c138a08010326e042e400c01c12c10030ca9010a01c204704f3820c138108304d0800c30af102007222044e410a0044ac1, 0x1d450431c13c408304e1020c118308304c2820c28030421c13050830c1ec106308008704d3090c30522020c11010831e4042e400c11c11c204010306334008704e2c20c12890c30c14c90830c2484081103138041c530431c40810041411040421411040810c504410308d04410308110d0440c20433811030450451011c11460530450521000c30573420c158c0c30c13cd0830754820c704f1420c30510c20c110208304f3420c1ec10b90430470503c20c154f08304e1c20c326e042e400c11ca9010714c10c70511820c158c08304d2ca0840c104008304d2c20da1c0047139044e013a4048841, 0x741c20470430420c13091030c2f0a0021c138b08304f3430c305428100014326b041ec70811c138c08304d2c30c337a041c520431c138d0830553420c13091021030430020c130a0830ae042e400c21c3a0107e1c004704f1860840c138b0830430820c2f800c21c128608304c0820c12010833a6041c440431c21c708110304c1800c30400820440400880440553420c130a0c30ce9410631400870481c30c30460820c5b810b90030870e805e04204708100330110404504508134114110208304d2c20c2e400c21c3a010b90030870af280047222044ac113a044e41, 0],
   [0, 0x10c0083, 0x10c0083, 0x10c0083, 0x1c070801c1040083, 0, 0x1b870031c10800833000421c128708304b2020c12c70830471810c30471420c10c208304d3470c40c4e01, 0x701c20c70761800c704b2820c11440830461020c12040830451020c4a01, 0x1a8c0c21c12870830471420c114008350c0c21c20400c50440c204010d0441c124114504e04504a2020c13070830512c20c10c20830491420c4a010a03800870481420c1204083161041b460811c11c40830470c20c1f81, 0x6a0030470461440040c10021c11040480450460820c12460830440820c1b4c0021c12870830471420c124508306d042e800811c4d813000811c128908304a1c20c128608304f1420c11840830450820c4e01, 0, 0x760020c70460020c10022030840812811412480830450c20c2e800831c2ec10ba0020c734c0c21c11c508304f2420c12040832e1048841, 0x7a2800c70461000c30420420c120714410306e0420070471420c11000830ae042e800c01c118008307e041d800c01c12ca0830471420c12450830450c00c30450820c4a01, 0x1d800c11c12890830461020c12040830ba0030470bb04c04204704a2420c12c70830491820c12480830481c60c30450820c4e01, 0x1d800c21c13820830c20030811020400c304408008704410118114304b04504a2420c118408304e3881040c2e800c21c138e1001030bb041b470011c12040830460c20c1f81, 0],
   [0, 0x1e010811c114408304e1c20c118308306d0830870481030c30471420c2b81, 0x700030470430820c1142083, 0x700020470430820c1142083, 0xbb0010070781c20070451020c13840030c2e400401c11c60830481850c304f1420c11c61041031830ae049f41, 0, 0x1c000c01c1081083, 0x1c000801c1081083, 0x2ec00801c19ce0c21c120708304a0820c12050830892071041041c30430820c9f41, 0xb918204704c1860040c10020c11011c60830491c20c13c10830471841040c60c118308306d0830070481030c30471420c2b81, 0, 0x673800870451030c304b0c20c12430830481420c22481c41041070c10c208306d0810070481030c30471420c2b81, 0x2ec00c01c2ec10c01c12470830480c20ca9c10765400c708c2ca1c71c71c30491820c11440830450020c11c30830ce9c1, 0x2e460c11c12c80030c004e34718410100210110120708304a2020c12061430c13c10830471841040c60c118308306d1020070491c20c11030830470820c2b81, 0xa05000c70461020c120708304a1020c12460830491c20c13840830470c20c306d1010070491c20c11030830470820c2b81, 0],
   [0, 0xb13000870471820c30491c60c30471820c30b40000470420420c11c20830b2042cc00011c20400c60810030011010450450461430c30460420c3f81, 0xad0030471030810052411030810ca0440811411410460450011c11412050830470820c1d400c11c12051030c11c20833810b60000870461420c12030830471020c11851040850c4c41, 0xe70000c70c20860440810033011000480450412411412850830491820c13861430c11c60830c10c2083045101000143, 0x39090021c138d0830c138c1c01030c20830440810033411070490450c128114120708304b1820c12071851030481420c11c30811030b40010070451020c2c810b30010070810031820400c00440811011411440830c3f81, 0, 0x2b400c01c40c20401480440c20432411010440450c11411400460450471020c1d400c01c11c40c30ce042d860421c11c40c30c11851040850c4c41, 0x39c60431c12890030c004c2c21010020c11013c90830471820c11c40c30c114408110304b1810c3, 0xb14010c70451020c11851030c1180083, 0xb14000c70451020c11851030c1180083, 0, 0x19000831c11030830451020c1180083, 0xe70030070c20860440810033011000480450412411412880830491820c13861430c11c61430c10c20830451030c1143, 0x39c60c11c12890030c004c2c21010020c11013c90830471820c11c40c30c11851040850c1143083, 0x640030870430820c1103083, 0],
   [0, 0x440400c3, 0x440400c3, 0x440400c3, 0x1040083, 0, 0x1040083, 0x1040083, 0x1d2030870480020c230c1c70401830400840440400860440481820c23081c40c50c11420830430c20c3, 0x1d08308704a1c00c308b2c61810060c10020c11010021411011c508308b1c60c21430430c20c3, 0, 0x1d2000870480020c230c1c70401830400840440400860440481820c23081c40c50c11420830430c20c3, 0x611c20c70461840040c100210111d1c20c70471420c3a010e62400870471020c11030c11030890c20040c3e41, 0x18410831c11860c11030471c50040c10021411013090430dd1020c70481410c30481820c13090430c3a010b30000870810031820400c10441412c11412451040850c10c10030c11030830c99c1, 0x2c460021c11010830471c50440c11020030c10021011011030830dd2800c70491430c30471020c11c50830460020c3a01, 0],
   [0, 0x46103040143, 0x46103040143, 0x46103040143, 0x1a3010870471020c12051030c2bc70831c11c50430c20420411010021811030440450461040840c4dc1, 0, 0xbe0010870430020c2bc70031c11c50430c20420411010021811030440450461040840c4dc1, 0x7400c21c118408304b2881040c12050821030491850c35c00c21c11430830481420840c11820833a504408108704b2880c304c2890c30480c20c11830830450420c118208306108108704b2870c30440400c30491850c326b044ac1, 0x19040831c12030830471820c3, 0x40830470492060c304a2070c30450420c11010030c2f800811c2b410e40c10c705040c30a0060c30823870c11040c208504404008e0441c120114104d0450460400c30470c20c22050030c13851430811830460c20c4e01, 0, 0x5c60c11c12481830c11820830481861440c12450830ac0020c70491c40440c11c40001030ad042b000831c138a18210308108404404008a0440810032811060470450501430c30450420c11c51441037460c11c12481830c140b0830481861440c124508323d049b41, 0x733410870491860c30450420c12461430da3410870480c20c12050821030491850c323d042bc10801c20420811010022011050460450461020c11c40830480c20c4ac1, 0xac00304704e1020c308108404404008a04408100328110604704504a2050040c11410830471041000060c19070011c12070830450820040da3400870490420c204208110100220110504604504a1c60c30aa048f410e40c108704b0020c100240f30b1040400840440400840440470400c30481020c14091c70c50c13c61840811830471020c12051030c4e01, 0x19040021c12030830471820c3, 0],
   [0, 0x860800c3, 0x860800c3, 0x860800c3, 0x2080083, 0, 0x2080083, 0x2080083, 0x74c0c01c12c92030c12450830480c20c11800837420c01c13000830810020c10020811010021c11012471830c11c30831a405d00300704c0020c20400830400830440400870440491c60c30481c50c30460820c4d41, 0x7420c11c12881c30c12040837400c11c12c92030c12891c30c12040831b105d30304704a2070c30481020c11c20830f805d38304704d1420c130a2430c12c70830491420c12030830481800c37460c11c134008308d3410040c10020c11010022011012881c30c12481830c11c30831a6045c81, 0, 0x2dc00831c22820430c20421011020422811020400cb0441411c114140b1830c318304f28a1420820480c12400830481420c3a000831c13840030c100228110120308304b2020c380e0031c138e2c41030491c20c12c70830501451030c01c333e04390c0431c13050030c20422811020400cb0441411c11412020830440420c9e810e40020c704a2870c30481020cb9415410e40020c70480c20c240b10310304f2820440c12020830e80020c70841000c30040800c40400870440491820c4c810bf0020c70481420ce0449c1, 0xb65810c70440420c10020411010021c11011c71830c12061430c39000c01c20810830400840440400840440400890440471020c12030830490810c30470c20cb9410e60010070810020c10020811010021c11012460830470c20c2c480021c228a0030c02450031010021811012050832e2044d41, 0x2d960031c11861430c11c51030c39020c21c24020030c13c20830400830440400830440400890440d01840840c128a1c10450c12040830e74c00c708004300c2000c40400890440440810c30480020c11820830a5042c420421c22cb28a0050c02450031010021811012050833a8046981, 0xb70030870890810c308108404408108904408100328110404604504f2850820860c13891010410070c12081430c3a000c21c10800830400870440450020c39000c21c128a1c30c12040832e5055043a000c21c11c10830450020c18410831c1207083123042fc00c21ce0449c1, 0],
   [0, 0x471800c3, 0x471800c3, 0x471800c3, 0x1180083, 0, 0x1180083, 0x1180083, 0x74c0c01c11c40830450820c10400837420c01c20421411020400ca0440450820c69010b13800c70460020dd3030070490820c11c40830430020dd0830070420400c30450420c69010e000200704c0420c10c00830810030411020421c1102ccd0431c13070830491820c23cc2051030b33010c704b1820c11440831e4043bc13a904bc41102, 0x398c0031c11c20830450820c23091421037420c11c11830830420420c6981, 0, 0xe40020c70830820c20400830400840440400870440400880440491020c11810830450820c30e30810c70480c20c134d2450850c6981, 0x39d30431c20422011020400cb0440460420c11420830e40030070892420440c20421411020422011020422411020400cc0440491020c21840830480800c32e50438000c01c1280083081003081102042101102042141102cd30431c21840830450820c3bc1102, 0x398c0021c11c20830450020c21430830e30830870470820c6981, 0xe40030870840c20c11c30830882020440c10020c11010021c11010022011012440830460c30c308d3450c40c38c40431c12850830440020c11830830e60810871e4041801, 0],
   [0, 0x46144040143, 0x46144040143, 0x46144040143, 0x1080c21c12892030c120408308d1c71440c60c11410837480c21c12481c30c23451031030450420c3bc1, 0, 0x38400421c11410830af00108704a0020c10021411020421411060470450481c60c30450420c4ac1, 0x1d410831c10021411070480450481c20c11c30830471420c22c3081103, 0x1d2030470492070c308d1440c40c11010831080c11c12892030c120408308d1c71440c60c1101083581, 0x38400811c11010830af00204704a0020c10021411020421411060470450481c60c30440420c4ac1, 0, 0x1d430431c10021011060470450471830c30471420c22c3081103, 0xb04800c70480c20c12892030c12000030c13451011030b02c004704c2c20c12851030c24081c61030491850040c13881850850c11c308306d042b0b0011c12480830491c20c11c71030c50c1182083441, 0x1d430c21c10021011060470450481820c23040c21030451010c3, 0x1d410c11c10021411070480450481c20c120608308c1030840c1141083, 0],
   [0, 0x85103040143, 0x85103040143, 0x85103040143, 0x1d400801c12070030c12070030c10021011011850830c1103083, 0, 0x1f410831c11830001030e200108707d0420c70cd1c71c71410080c1f010831c11c71861450cea8123d045b81, 0x1c20008704d3020c304c2ca0440c10021011010021c11012450830471840c30461420c11451040c50c2284103081183, 0x1c420401c13410830440020c134c0430c10021411010022011012460830481c20c120408310c3061840c30080c11451040c50c11030c1103, 0x1c08304704b0020c230c0401030400840440400870440481c20c12040830460c20c11450c30c2284103081183, 0, 0x1c20004704d3020c308c3010040c10021011010021c11012450830471840c30461420c11451040c50c2284103081183, 0x7e30308704d3000c304008904404a0820c12481011030480c20c12010830461420c38430401c12480030c20421411010021411000430452260418830401c11861030c11430030c4c81, 0x1c420c21c20010c04cd3040c510234b08010304c2cb2811430400830440400870440481420c12040830440410c308b1030800060c1103083, 0x1d400c11c12071c60050c10021011011850830c1103083, 0],
   [0, 0x3143080103, 0x3143080103, 0x3143080103, 0x461400c3, 0, 0x461400c3, 0x461400c3, 0x7400c01c120108308108304408108404408100320111d0030070471400c30420020c38020401c13010830440020c20400c20440810860440491c20c2ccd0431c12880830492470c308e2c81840c2ccc0431c20810830011011020421411020421811079010ef04ea41102, 0x7460c11c12820830810020c10021011010021411012060837400c11c1201083040083044040084044341, 0, 0x38c00831c118108304d3492451001c30e82000c70c10032411030822411030810cd0440c128114120208304f3cb2061430ea1820c704c0820c40c20401460441020031c11040c21c11020490450412c11413cf2c81850c1c410e30020c704e38a14014306a043a080031c13440430c20400c50440810890440430820c14102470850c39000831c13c00830810031411020421c11020422011012c90830cb9410e30020c70490420c14102070c00070c2fc80031c20400c40440810880440504091c21430ac0449c10e92000c704e38a1c51430ef044081b41, 0xb308108708100318c0c22811412cb1801030440420c2cc30421c20400c634408b0450491c20c12071830c11810831ee0438c00c01c20421011020421411020400c90440e30030070e92030870ef044081b41, 0x2a810811c12800830810870440810032c11011c10830461000c30b63000870810830440810032411079010e30420470491410c308108204408108804405030c1c30821c30450800c30451010c30e40420470870420c12060830440400c31660439c70011c11010830810031011020422011012470830460020c2d860011c12c908304a0420c2e410b34800c70810020c20421411020421811011c50830ef045fc1102, 0xe30030870410020c39840421c11c50831ee042d800421c20400830400840440400850440481420c9a01, 0],
   [0, 0x2205080103, 0x2205080103, 0x2205080103, 0x850800c3, 0, 0x850800c3, 0x850800c3, 0x1d0030070810850440810033011011c60837420c01c20421811020400cd0440481c20c11c408317e042d020431c10400830b13800c70b12000c7135042e417420c01c138b0430c12870830450420dd00300704a2420c11410831350439000801c11000830810030811020422011010c00830b33010c70ef04ea412f104408398c0431c11c3083481, 0x7400c11c12070837460c11c120708317205d0830470481c20c11c40830a504398c0031c11c3083481, 0, 0x39000831c30821011030821411030810041811030810c60440e30020c70481420c3a0e0031c20c00830492420c30481420c5f810e40020c70410020c10020c11030820c1103082141103082181103a000831c30820c11030810ca0440481420d2043fc10e30020c70471020c3a4e0031c12480830471020c5f810ef044083a000831c12081c41031030840441020401040441030831811040810c804410308804408128114304d0450470820c30481420c39000831cb9410e40020c70c20431811030821c110308220110100224110204228110004c0450e80020c70820020c12cb0430c12870830aa0020c70440020c20421011020400c704408108804404b1000c30e83800c704b2020c180113d043a080031c20422011010022c1104d415813410e90020c70481020c11c60c30c1a41242, 0x38000c01c10c20830810830440810860440810033411012050830470420c38c00c01c20421811020421c11020400cc0440471020c4d410e73010870850c10c30c20431411030800c50440c20860440c20870440412411411410830e40030072e5042d020421c10400830b12000870b9042ccc0421c11420832f1043a4e0c21c12890830481420c5f810ef04408398c0421c11c3083481, 0x39cc0021c13c50030c110108304008904404008a0440420020c12470c01030e408308704c2420c128308304d2820c30e30438c00c11c12c208304b0820c12490c00050c2d860011c218108304008804404008904404a0420d60449810e308308704a1c20c12460430c12020830a50438040831c12870833ab04398c0021c11c3083481, 0x1d0420c70610420c70470c20c5f01, 0],
   [0, 0x85103040143, 0x85103040143, 0x85103040143, 0x7120008704b1c30040c10021c11012461430c11830830450c20c11840c21030430400c30450400c3, 0, 0xaa00108704b1430c304b28a1040c11440830491020c11c60830480c30040c11c30830e50010870470c20c2b810e500108704c1030400060c38000421c12020430c11c70c11030470c20c11c3083138044c81, 0x1d080021c11420830451430c30450810c30450400c3, 0x7020c01c12481001030400850440460420c11830830460820c10c2083, 0x39400811dd0830470481c20c12061030c11850c30c11840430c4e01, 0, 0x1d080011c11c30830441020c30440c10c3, 0x29890011c11420830461840c30a62c00470481c50c30461840c32260439820401c12820830491c50c30482061841430451020c79010e610100704a2020c12020830471840c30461851431430440c20c6c41, 0x39400c11c39cd0021c12470830461420c11850c30c11840830c4e01, 0x41020c70471440c40c11030830440c10c3, 0],
   [0, 0x46144080143, 0x46144080143, 0x46144080143, 0x2c480021c13410830e60010070460c20c30480400c33a3042d920431c20400ca0440480820c11c60430caa410b64810c704a1020c11c50820450c12070830c39800401c1201083081081044081003041102a810e92030870490c20c12050830460420c3bc1102, 0, 0x1d0420c704b2820c12880830490c20c12050830471810c30610420c70492020c11c51030c11c60430c5f01, 0x2cc00431c12420030c004d3021020400c60411811412850830430820c228810110304d2440040dd0030870491c20c11c20833740439840431c12c008304008b1c21012880830491820c12010030c11c60430ca801, 0xe74820c70810031011030821411030400cd04414130114134b0830490c20c12871c310304a1c20c12450830ea2030470810032c110114108327c0439800801c20420811020400ca0440e60820070810840440810033011012890830481420c5b810aa042c480011ccb010b64c20c704c2420c12c10830902880440c11020430c39820801c30820c11030810c50440800880440812811412460830aa0439d20831c134b08304c2030c304b2020c12860830490c20c1bc10e60c200704d30b0440c00430440810031011012892030c12050830481c20c32a0043a480c11c12040830471020c3bc1102, 0x1d0c10c704a1c20c12892030c12480c30c12071430c11c10830610c10c70481420c11440830470420cad01, 0, 0x7400c11c11c508306100304704c1c20ceb01, 0xe60030070810840440810032411010c00830e60030070450820c10c00830e60030070450820c2cc60c11c11c408304a2470c30481420c3bc13ad044082a4a0811c40400c60490800c310204010204410308404410304328110504c04518138114134c08304c2820c12020830460820c12420030c38c50401c20420c11020400cf04404d3090c304c0c20c12c708304a2410c30480c20c9f010e600300708100324110a9010e604300704f3410c30410c11030810c50440c200320110204c04504b2420c128a0c30c39800c01ca9010e610300704e3010c30810830440810031011012c908304a2460c30490c10040ca8c10e92820470492020c12050830ef04408dc81, 0x7430421c12c808304b2890c30491020c12481830c11c00830610c10870461420c11c40832b40439840c11c128008304008a1821012470830481420c11c10030ca801, 0x1d04204704a2420c12470830481020c11c40830610420470481c20c11840c30c5f01, 0],
   [0, 0x1140083, 0x1140083, 0x1140083, 0xb300100708100318504d04504c2c20c12c708304a28a1860c60c12492481421830481820c39c00401c12460c20821830492492451421c30460020c2b810e75410c70810870440810033411013880830481c514214304c2860c30e75010c70810033c110140f08304f2420c134a18618318304d1420c130a1830c69010e75010c70514020c140a08304e2c50c40c138c08304d2c70c30e75410c704f2420c12c208304d2c70c34810b35410c704e2820c134d34924418304c30920314304d2c70c30b35010c704b1c20c12891030c134b1c30c690113804a0838c60c01c14020830491c30c304e2820c12480430c12040830e418300704f3820c13080830470c20c13080830a2042a810e41c20070501420c130408304e2890c40c134c08304c2820c11c30830e32400870491420c2b0136504dac1, 0, 0x1d2820c70481c50c304f2420c138d08304d2c20c130b2830c12c91430c184a0831c130c20510304d1c20c12891830c12c91430c5f010b41810870491420c120708317205d1c20c704d3020c130a08304b2890c30611c20c704a2450c317c0439890021c120708312d04dac1, 0x1d2030870481020dd18308704a2420c698106120308704b1c30840c12881c41030470c20ceb01, 0x2d950831c12cb1450c50c128718210304b0c20c39d40831c13ce08304e2830c304d30b0c304c2820c12c30831a60439860811c39880811c3e010aa043a910031c12470c30c2c81, 0xb400204704a2420c12450830470420c11000837430431c138d2030c11c008304c1020dd3410c70491451040c138d2030c11c008304c1020c3e010e700204704a0420c2a810610c10c70613410c70f80418500431c12c91430cd9c12b4045b01, 0, 0xb00020c70430020c10021011011410830451000c30b60020c70490420c9f01, 0xe61830470490820c11800830e70030070420420c128008326f04380a0811c138808304d3020c13070830c12010833650439c10c01c11c00830810032c110404f04504e1020c134b0c30c130a0830491c20c2d800c01c12470832a4049f010ea4400870470c20c2c81, 0x2d010c11c12ca08304c2860c30480820c12850430c2cc00c11c30810c608008404400114114204c04504b2820c12860830480820c12482040450ca9010e704304704e3420c134c0c30c130608304b2420c39c00c11ca90106134108704a1820c18430421c69810614010870491420cd9c12b4045b01, 0x2c000c21c10c00830400840440450420c11440030c2d800c21c9f01, 0],
   [0, 0x860800c3, 0x860800c3, 0x860800c3, 0x2080083, 0, 0x2080083, 0x2080083, 0xea0020070010411020400c90440480420c11820830ea0020070430420c11c00830e90020070471820c11430830491820c11c308306904909d3030070440c10c30440c20c11820830630438cc0401c12040830450420c6bc1, 0xea1820470c10032011030810cb0440813011412c908304a2040c30ea0020470810032811022cb0811033410ea18204704c2820c12c90430c3a800811c12430833410e90020470481c20c11020830471420c3a460811c120708304c2c80c304b2450c3172041a412420e63000c70480820c11030830630438cd0431c12450830450820c33ae0439900031c12050830450820c30471020c4e81, 0, 0xe80020c70810850440810031811011830830e80020c70471020c3a400831c11440830481820c11020830471020c1a41242, 0xb65810c70461840c30461430c3, 0xb65800c70461840c30461430c3, 0x3a000c21c20421011020400c50440e80030870e90030870481020c11c50830460c20c1a41242, 0],
   [0, 0x2144040103, 0x2144040103, 0x2144040103, 0x840400c3, 0, 0x840400c3, 0x840400c3, 0x1100083, 0x1100083, 0, 0x1100083, 0xb30c100704a0420c10800830011411011c30830b25810c70b35810c75810b24c10c70471820c6901123042d560431c11c00830010c1103dc1, 0x2cd60031c12800830411811020021811010480450410020c3a400c11cd042d560031c11c00830010c1103dc1, 0xb42400870490020c00450440b42000870480c10c30800810440411411010440451390418440831c18520831c124008300114110cf011bb0418410831c48c1, 0],
   [0, 0x3143040103, 0x3143040103, 0x3143040103, 0xc30400c3, 0, 0xc30400c3, 0xc30400c3, 0x3a800801c20400c60440450c20c3a800801c11000830e90020070451020c11840c30c110208306904909d3030070491c20c30461020c11830830450c20c18c1, 0x3a800811c20400c60440ea1820470810032411012470830481420c11c61030c5c810ea0020470ea18204704a2020c12460830481410c3172043a460811c11c608304a2020c12471441030481430c30e90020470451020c11840c30cd041a412420e63000c70450820c18c1, 0, 0x3a000831c20400c60440440c20c10c10830e80020c70451020c11020830e90020c70430820c11020430c1a41242, 0xb65810c70451020c10c1083, 0xb65800c70451020c10c1083, 0xe80030870451020c11020830610420c70450820c5f01, 0]]

def trT (ci : Nat) (i j : Fin 4) : Nd := (parse 29 ((TPdat.getD ci []).getD (4 * i.val + j.val) 0)).1

abbrev OKc (lo n : Nat) : Prop := ∀ c, c < n → ∀ i j : Fin 4, i ≠ j →
    chk TP i j (trT (lo + c) i j) (initL TP (lo + c) i) (initE TP (lo + c)) = true

theorem okStep (lo n : Nat) (h : OKc lo n) (ci : Nat) (h1 : lo ≤ ci) (h2 : ci < lo + n) :
    ∀ i j : Fin 4, i ≠ j → chk TP i j (trT ci i j) (initL TP ci i) (initE TP ci) = true := by
  have e := h (ci - lo) (by omega)
  rwa [show lo + (ci - lo) = ci by omega] at e

set_option maxHeartbeats 0 in
theorem okT : ∀ ci, ci < TP.cls.length → ∀ i j : Fin 4, i ≠ j →
    chk TP i j (trT ci i j) (initL TP ci i) (initE TP ci) = true := by
  intro ci hci
  have hl : TP.cls.length = 107 := rfl
  rw [hl] at hci
  have h0 : OKc 0 1 := by decide +kernel
  have h1 : OKc 1 1 := by decide +kernel
  have h2 : OKc 2 1 := by decide +kernel
  have h3 : OKc 3 1 := by decide +kernel
  have h4 : OKc 4 1 := by decide +kernel
  have h5 : OKc 5 1 := by decide +kernel
  have h6 : OKc 6 1 := by decide +kernel
  have h7 : OKc 7 1 := by decide +kernel
  have h8 : OKc 8 1 := by decide +kernel
  have h9 : OKc 9 1 := by decide +kernel
  have h10 : OKc 10 1 := by decide +kernel
  have h11 : OKc 11 1 := by decide +kernel
  have h12 : OKc 12 1 := by decide +kernel
  have h13 : OKc 13 1 := by decide +kernel
  have h14 : OKc 14 1 := by decide +kernel
  have h15 : OKc 15 1 := by decide +kernel
  have h16 : OKc 16 1 := by decide +kernel
  have h17 : OKc 17 1 := by decide +kernel
  have h18 : OKc 18 1 := by decide +kernel
  have h19 : OKc 19 1 := by decide +kernel
  have h20 : OKc 20 1 := by decide +kernel
  have h21 : OKc 21 1 := by decide +kernel
  have h22 : OKc 22 1 := by decide +kernel
  have h23 : OKc 23 1 := by decide +kernel
  have h24 : OKc 24 1 := by decide +kernel
  have h25 : OKc 25 1 := by decide +kernel
  have h26 : OKc 26 1 := by decide +kernel
  have h27 : OKc 27 1 := by decide +kernel
  have h28 : OKc 28 1 := by decide +kernel
  have h29 : OKc 29 1 := by decide +kernel
  have h30 : OKc 30 1 := by decide +kernel
  have h31 : OKc 31 1 := by decide +kernel
  have h32 : OKc 32 1 := by decide +kernel
  have h33 : OKc 33 1 := by decide +kernel
  have h34 : OKc 34 1 := by decide +kernel
  have h35 : OKc 35 1 := by decide +kernel
  have h36 : OKc 36 1 := by decide +kernel
  have h37 : OKc 37 1 := by decide +kernel
  have h38 : OKc 38 1 := by decide +kernel
  have h39 : OKc 39 1 := by decide +kernel
  have h40 : OKc 40 1 := by decide +kernel
  have h41 : OKc 41 1 := by decide +kernel
  have h42 : OKc 42 1 := by decide +kernel
  have h43 : OKc 43 1 := by decide +kernel
  have h44 : OKc 44 1 := by decide +kernel
  have h45 : OKc 45 1 := by decide +kernel
  have h46 : OKc 46 1 := by decide +kernel
  have h47 : OKc 47 1 := by decide +kernel
  have h48 : OKc 48 1 := by decide +kernel
  have h49 : OKc 49 1 := by decide +kernel
  have h50 : OKc 50 1 := by decide +kernel
  have h51 : OKc 51 1 := by decide +kernel
  have h52 : OKc 52 1 := by decide +kernel
  have h53 : OKc 53 1 := by decide +kernel
  have h54 : OKc 54 1 := by decide +kernel
  have h55 : OKc 55 1 := by decide +kernel
  have h56 : OKc 56 1 := by decide +kernel
  have h57 : OKc 57 1 := by decide +kernel
  have h58 : OKc 58 1 := by decide +kernel
  have h59 : OKc 59 1 := by decide +kernel
  have h60 : OKc 60 1 := by decide +kernel
  have h61 : OKc 61 1 := by decide +kernel
  have h62 : OKc 62 1 := by decide +kernel
  have h63 : OKc 63 1 := by decide +kernel
  have h64 : OKc 64 1 := by decide +kernel
  have h65 : OKc 65 1 := by decide +kernel
  have h66 : OKc 66 1 := by decide +kernel
  have h67 : OKc 67 1 := by decide +kernel
  have h68 : OKc 68 1 := by decide +kernel
  have h69 : OKc 69 1 := by decide +kernel
  have h70 : OKc 70 1 := by decide +kernel
  have h71 : OKc 71 1 := by decide +kernel
  have h72 : OKc 72 1 := by decide +kernel
  have h73 : OKc 73 1 := by decide +kernel
  have h74 : OKc 74 1 := by decide +kernel
  have h75 : OKc 75 1 := by decide +kernel
  have h76 : OKc 76 1 := by decide +kernel
  have h77 : OKc 77 1 := by decide +kernel
  have h78 : OKc 78 1 := by decide +kernel
  have h79 : OKc 79 1 := by decide +kernel
  have h80 : OKc 80 1 := by decide +kernel
  have h81 : OKc 81 1 := by decide +kernel
  have h82 : OKc 82 1 := by decide +kernel
  have h83 : OKc 83 1 := by decide +kernel
  have h84 : OKc 84 1 := by decide +kernel
  have h85 : OKc 85 1 := by decide +kernel
  have h86 : OKc 86 1 := by decide +kernel
  have h87 : OKc 87 1 := by decide +kernel
  have h88 : OKc 88 1 := by decide +kernel
  have h89 : OKc 89 1 := by decide +kernel
  have h90 : OKc 90 1 := by decide +kernel
  have h91 : OKc 91 1 := by decide +kernel
  have h92 : OKc 92 1 := by decide +kernel
  have h93 : OKc 93 1 := by decide +kernel
  have h94 : OKc 94 1 := by decide +kernel
  have h95 : OKc 95 1 := by decide +kernel
  have h96 : OKc 96 1 := by decide +kernel
  have h97 : OKc 97 1 := by decide +kernel
  have h98 : OKc 98 1 := by decide +kernel
  have h99 : OKc 99 1 := by decide +kernel
  have h100 : OKc 100 1 := by decide +kernel
  have h101 : OKc 101 1 := by decide +kernel
  have h102 : OKc 102 1 := by decide +kernel
  have h103 : OKc 103 1 := by decide +kernel
  have h104 : OKc 104 1 := by decide +kernel
  have h105 : OKc 105 1 := by decide +kernel
  have h106 : OKc 106 1 := by decide +kernel
  by_cases g0 : ci < 1
  · exact okStep 0 1 h0 ci (by omega) (by omega)
  by_cases g1 : ci < 2
  · exact okStep 1 1 h1 ci (by omega) (by omega)
  by_cases g2 : ci < 3
  · exact okStep 2 1 h2 ci (by omega) (by omega)
  by_cases g3 : ci < 4
  · exact okStep 3 1 h3 ci (by omega) (by omega)
  by_cases g4 : ci < 5
  · exact okStep 4 1 h4 ci (by omega) (by omega)
  by_cases g5 : ci < 6
  · exact okStep 5 1 h5 ci (by omega) (by omega)
  by_cases g6 : ci < 7
  · exact okStep 6 1 h6 ci (by omega) (by omega)
  by_cases g7 : ci < 8
  · exact okStep 7 1 h7 ci (by omega) (by omega)
  by_cases g8 : ci < 9
  · exact okStep 8 1 h8 ci (by omega) (by omega)
  by_cases g9 : ci < 10
  · exact okStep 9 1 h9 ci (by omega) (by omega)
  by_cases g10 : ci < 11
  · exact okStep 10 1 h10 ci (by omega) (by omega)
  by_cases g11 : ci < 12
  · exact okStep 11 1 h11 ci (by omega) (by omega)
  by_cases g12 : ci < 13
  · exact okStep 12 1 h12 ci (by omega) (by omega)
  by_cases g13 : ci < 14
  · exact okStep 13 1 h13 ci (by omega) (by omega)
  by_cases g14 : ci < 15
  · exact okStep 14 1 h14 ci (by omega) (by omega)
  by_cases g15 : ci < 16
  · exact okStep 15 1 h15 ci (by omega) (by omega)
  by_cases g16 : ci < 17
  · exact okStep 16 1 h16 ci (by omega) (by omega)
  by_cases g17 : ci < 18
  · exact okStep 17 1 h17 ci (by omega) (by omega)
  by_cases g18 : ci < 19
  · exact okStep 18 1 h18 ci (by omega) (by omega)
  by_cases g19 : ci < 20
  · exact okStep 19 1 h19 ci (by omega) (by omega)
  by_cases g20 : ci < 21
  · exact okStep 20 1 h20 ci (by omega) (by omega)
  by_cases g21 : ci < 22
  · exact okStep 21 1 h21 ci (by omega) (by omega)
  by_cases g22 : ci < 23
  · exact okStep 22 1 h22 ci (by omega) (by omega)
  by_cases g23 : ci < 24
  · exact okStep 23 1 h23 ci (by omega) (by omega)
  by_cases g24 : ci < 25
  · exact okStep 24 1 h24 ci (by omega) (by omega)
  by_cases g25 : ci < 26
  · exact okStep 25 1 h25 ci (by omega) (by omega)
  by_cases g26 : ci < 27
  · exact okStep 26 1 h26 ci (by omega) (by omega)
  by_cases g27 : ci < 28
  · exact okStep 27 1 h27 ci (by omega) (by omega)
  by_cases g28 : ci < 29
  · exact okStep 28 1 h28 ci (by omega) (by omega)
  by_cases g29 : ci < 30
  · exact okStep 29 1 h29 ci (by omega) (by omega)
  by_cases g30 : ci < 31
  · exact okStep 30 1 h30 ci (by omega) (by omega)
  by_cases g31 : ci < 32
  · exact okStep 31 1 h31 ci (by omega) (by omega)
  by_cases g32 : ci < 33
  · exact okStep 32 1 h32 ci (by omega) (by omega)
  by_cases g33 : ci < 34
  · exact okStep 33 1 h33 ci (by omega) (by omega)
  by_cases g34 : ci < 35
  · exact okStep 34 1 h34 ci (by omega) (by omega)
  by_cases g35 : ci < 36
  · exact okStep 35 1 h35 ci (by omega) (by omega)
  by_cases g36 : ci < 37
  · exact okStep 36 1 h36 ci (by omega) (by omega)
  by_cases g37 : ci < 38
  · exact okStep 37 1 h37 ci (by omega) (by omega)
  by_cases g38 : ci < 39
  · exact okStep 38 1 h38 ci (by omega) (by omega)
  by_cases g39 : ci < 40
  · exact okStep 39 1 h39 ci (by omega) (by omega)
  by_cases g40 : ci < 41
  · exact okStep 40 1 h40 ci (by omega) (by omega)
  by_cases g41 : ci < 42
  · exact okStep 41 1 h41 ci (by omega) (by omega)
  by_cases g42 : ci < 43
  · exact okStep 42 1 h42 ci (by omega) (by omega)
  by_cases g43 : ci < 44
  · exact okStep 43 1 h43 ci (by omega) (by omega)
  by_cases g44 : ci < 45
  · exact okStep 44 1 h44 ci (by omega) (by omega)
  by_cases g45 : ci < 46
  · exact okStep 45 1 h45 ci (by omega) (by omega)
  by_cases g46 : ci < 47
  · exact okStep 46 1 h46 ci (by omega) (by omega)
  by_cases g47 : ci < 48
  · exact okStep 47 1 h47 ci (by omega) (by omega)
  by_cases g48 : ci < 49
  · exact okStep 48 1 h48 ci (by omega) (by omega)
  by_cases g49 : ci < 50
  · exact okStep 49 1 h49 ci (by omega) (by omega)
  by_cases g50 : ci < 51
  · exact okStep 50 1 h50 ci (by omega) (by omega)
  by_cases g51 : ci < 52
  · exact okStep 51 1 h51 ci (by omega) (by omega)
  by_cases g52 : ci < 53
  · exact okStep 52 1 h52 ci (by omega) (by omega)
  by_cases g53 : ci < 54
  · exact okStep 53 1 h53 ci (by omega) (by omega)
  by_cases g54 : ci < 55
  · exact okStep 54 1 h54 ci (by omega) (by omega)
  by_cases g55 : ci < 56
  · exact okStep 55 1 h55 ci (by omega) (by omega)
  by_cases g56 : ci < 57
  · exact okStep 56 1 h56 ci (by omega) (by omega)
  by_cases g57 : ci < 58
  · exact okStep 57 1 h57 ci (by omega) (by omega)
  by_cases g58 : ci < 59
  · exact okStep 58 1 h58 ci (by omega) (by omega)
  by_cases g59 : ci < 60
  · exact okStep 59 1 h59 ci (by omega) (by omega)
  by_cases g60 : ci < 61
  · exact okStep 60 1 h60 ci (by omega) (by omega)
  by_cases g61 : ci < 62
  · exact okStep 61 1 h61 ci (by omega) (by omega)
  by_cases g62 : ci < 63
  · exact okStep 62 1 h62 ci (by omega) (by omega)
  by_cases g63 : ci < 64
  · exact okStep 63 1 h63 ci (by omega) (by omega)
  by_cases g64 : ci < 65
  · exact okStep 64 1 h64 ci (by omega) (by omega)
  by_cases g65 : ci < 66
  · exact okStep 65 1 h65 ci (by omega) (by omega)
  by_cases g66 : ci < 67
  · exact okStep 66 1 h66 ci (by omega) (by omega)
  by_cases g67 : ci < 68
  · exact okStep 67 1 h67 ci (by omega) (by omega)
  by_cases g68 : ci < 69
  · exact okStep 68 1 h68 ci (by omega) (by omega)
  by_cases g69 : ci < 70
  · exact okStep 69 1 h69 ci (by omega) (by omega)
  by_cases g70 : ci < 71
  · exact okStep 70 1 h70 ci (by omega) (by omega)
  by_cases g71 : ci < 72
  · exact okStep 71 1 h71 ci (by omega) (by omega)
  by_cases g72 : ci < 73
  · exact okStep 72 1 h72 ci (by omega) (by omega)
  by_cases g73 : ci < 74
  · exact okStep 73 1 h73 ci (by omega) (by omega)
  by_cases g74 : ci < 75
  · exact okStep 74 1 h74 ci (by omega) (by omega)
  by_cases g75 : ci < 76
  · exact okStep 75 1 h75 ci (by omega) (by omega)
  by_cases g76 : ci < 77
  · exact okStep 76 1 h76 ci (by omega) (by omega)
  by_cases g77 : ci < 78
  · exact okStep 77 1 h77 ci (by omega) (by omega)
  by_cases g78 : ci < 79
  · exact okStep 78 1 h78 ci (by omega) (by omega)
  by_cases g79 : ci < 80
  · exact okStep 79 1 h79 ci (by omega) (by omega)
  by_cases g80 : ci < 81
  · exact okStep 80 1 h80 ci (by omega) (by omega)
  by_cases g81 : ci < 82
  · exact okStep 81 1 h81 ci (by omega) (by omega)
  by_cases g82 : ci < 83
  · exact okStep 82 1 h82 ci (by omega) (by omega)
  by_cases g83 : ci < 84
  · exact okStep 83 1 h83 ci (by omega) (by omega)
  by_cases g84 : ci < 85
  · exact okStep 84 1 h84 ci (by omega) (by omega)
  by_cases g85 : ci < 86
  · exact okStep 85 1 h85 ci (by omega) (by omega)
  by_cases g86 : ci < 87
  · exact okStep 86 1 h86 ci (by omega) (by omega)
  by_cases g87 : ci < 88
  · exact okStep 87 1 h87 ci (by omega) (by omega)
  by_cases g88 : ci < 89
  · exact okStep 88 1 h88 ci (by omega) (by omega)
  by_cases g89 : ci < 90
  · exact okStep 89 1 h89 ci (by omega) (by omega)
  by_cases g90 : ci < 91
  · exact okStep 90 1 h90 ci (by omega) (by omega)
  by_cases g91 : ci < 92
  · exact okStep 91 1 h91 ci (by omega) (by omega)
  by_cases g92 : ci < 93
  · exact okStep 92 1 h92 ci (by omega) (by omega)
  by_cases g93 : ci < 94
  · exact okStep 93 1 h93 ci (by omega) (by omega)
  by_cases g94 : ci < 95
  · exact okStep 94 1 h94 ci (by omega) (by omega)
  by_cases g95 : ci < 96
  · exact okStep 95 1 h95 ci (by omega) (by omega)
  by_cases g96 : ci < 97
  · exact okStep 96 1 h96 ci (by omega) (by omega)
  by_cases g97 : ci < 98
  · exact okStep 97 1 h97 ci (by omega) (by omega)
  by_cases g98 : ci < 99
  · exact okStep 98 1 h98 ci (by omega) (by omega)
  by_cases g99 : ci < 100
  · exact okStep 99 1 h99 ci (by omega) (by omega)
  by_cases g100 : ci < 101
  · exact okStep 100 1 h100 ci (by omega) (by omega)
  by_cases g101 : ci < 102
  · exact okStep 101 1 h101 ci (by omega) (by omega)
  by_cases g102 : ci < 103
  · exact okStep 102 1 h102 ci (by omega) (by omega)
  by_cases g103 : ci < 104
  · exact okStep 103 1 h103 ci (by omega) (by omega)
  by_cases g104 : ci < 105
  · exact okStep 104 1 h104 ci (by omega) (by omega)
  by_cases g105 : ci < 106
  · exact okStep 105 1 h105 ci (by omega) (by omega)
  exact okStep 106 1 h106 ci (by omega) (by omega)

theorem clC1a : TP.cl 0 = ([⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0⟩, ⟨0, 0, 1, 0, -1, 0⟩, ⟨1, 1, 1, 1, -8, -5⟩, ⟨-1, -1, -1, -1, 8, 5⟩], [⟨1, 1, 1, 1, 0, 1⟩]) := rfl

theorem clC1b : TP.cl 1 = ([⟨1, -1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, -2, -1⟩, ⟨1, 1, 1, 1, -8, -5⟩, ⟨-1, -1, -1, -1, 8, 5⟩], [⟨1, 1, 1, 1, 0, 1⟩]) := rfl

abbrev HO (k : ℕ) : Prop := 7 ≤ k ∧ k % 2 = 1

def GO (k : ℕ) : Q := fun a b c d => Fam TP k a b c d ∨ TA k a b c d ∨ TB k a b c d

theorem hBO (hk : HO k) : ∀ w : Position, (∀ L ∈ TP.ble, ev L (fun v => (w v : Int)) k ≤ 0) ∧
    (∀ E ∈ TP.bev, (2 : Int) ∣ ev E (fun v => (w v : Int)) k) := by
  intro w
  obtain ⟨h7, h1⟩ := hk
  refine ⟨fun L hL => ?_, fun L hL => ?_⟩
  · simp only [TP, TPble, List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl <;> simp only [ev] <;> omega
  · simp only [TP, TPbev, List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl <;> simp only [ev] <;> omega

theorem iC1a : Inj (BA k) (GO k) := by
  intro x y z w h
  refine Or.inl ⟨0, by decide, ?_⟩
  simp only [Holds, clC1a]
  refine ⟨fun L hL => ?_, fun L hL => ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl <;> simp [ev] <;> omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl <;> simp [ev] <;> omega

theorem iC1b : Inj (BB k) (GO k) := by
  intro x y z w h
  refine Or.inl ⟨1, by decide, ?_⟩
  simp only [Holds, clC1b]
  refine ⟨fun L hL => ?_, fun L hL => ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ev] <;> omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl <;> simp [ev] <;> omega

theorem clO (hk : HO k) (a b c d : ℕ) (h : GO k a b c d) : St k (GO k) a b c d := by
  have hT : HT k := by obtain ⟨h7, _⟩ := hk; omega
  rcases h with h | h | h
  · intro i j hij hle
    exact R_mono k _ _ (fun x y z w h => Or.inl h) _ (tab_St TP trT okT k (hBO hk) a b c d h i j hij hle)
  · exact tTA iC1a iC1b (fun x y z w h => Or.inr (Or.inl h)) (fun x y z w h => Or.inr (Or.inr h)) hT a b c d h
  · exact tTB iC1a iC1b (fun x y z w h => Or.inr (Or.inl h)) (fun x y z w h => Or.inr (Or.inr h)) hT a b c d h

theorem big (hk : HO k) (m : ℕ) (hm : m % 2 = 1) (h8 : 8 * k + 5 ≤ m) :
    ∃ x : Position, (∑ i, x i) = m ∧ nextWins k x = false :=
  ⟨![0, 0, 0, m], by rw [sum4]; omega, loses_tuple k (GO k) (clO hk) 0 0 0 m
    (if h : m = 8 * k + 5 then iC1a _ _ _ _ (by omega) else Or.inr (Or.inl (by omega)))⟩

def N3 : ℕ := 0x294a449884514843148429084418c3598a3398a3314a32948391083410832108391c63998638986379863a1463914638146331463a90639906389063790636906329063b0c6380c6370c6360c6330c6320c639148281482714825148231482590825286299c62a186291862818627186261862a9462994628946279462694625946229462b1062a1062910628106271062610625106221062b8c6278c6268c6258c6228c6218c6252442a1c42a984299842898427984259842b1442a144291442814427144251442b9042790424904229042c0c42b0c4280c4270c4260c4240c4220c42c88427884218842318c141ca1598a1314a169c816188189481694812948121081524614a061a1c61a986199861b1461a14619146181461b906199061890616906129061c0c61b0c61a0c6170c6160c6120c614a441a9c41b1841a184191841718415184131841b9441a944199441894417944169441c1041b1041a10419104181041710416104151041c8c4198c4178c4158c4148c4118c41d084170841b1c2181c2161c21b9821a98217982159821c1421b142191421c9021b9021a9021890217902169021d0c21c0c21a0c2170c2160c2120c21d88215882118821e0421b042171cc0498c0618a0794a0494a081c807988061480314805908049080628605a4609206042060a9c6099c6039c60b1860a18609186081860b9460a946099460c106021060c8c60b8c6068c6058c6018c6062c408a0405a040b1c4081c40b9840898407984049840c1440c9040b9040a904069040d0c40c0c40b0c40a0c4070c4060c40d8840588406ac205ac2062820b9c20c18209182081820c94208942029420d1020c1020b102081020d8c20c8c20b8c20a8c2068c2048c2018c20e0820b0820a082070820e8420a8420484205a8005a000c1c00c980089800d140081400d9000a900079000e0c00d0c00c0c00b0c00a0c0070c0060c00e8800a8800988006880058800f0400a040050400f80009800048000

def M3 : ℕ := 0x8f0fa3c1d8c9323c3b8f02632288f05e3c068c81232438c88a320133061fcd67f3c8cc08743b5d0cc74398cc6e8daddd0c23303a36537e4adfd377f54c542c573b55ccc0a83036188da5c2a0d0d86636338f039230648c48c60848c1d23138c99cc66e8701232033183a1c018b33a2c6d8b0322ccb8422610288b19e1086840122c038408a10013648cd9333654d968d7435db22c65a39d07b6c83000000000000005d1b63b338ecdd428174b35428d50a098482509b00000000000000541e5c4d6621b540817135d408d50209507b501b0000000000000046aa51b0660a74e88d46c1dfa283a2391aab7e81000000000000008b03a101d32af62c0b84024ca9932accca9277010000000000000036984dac2369a41e8d2cb8482cc07a38b282209b000000000000002e1b4b8ce31a44188d27b34c6f3062389e6e31a4c0000000000000810fa041d73132043b81025cc288105e04067301000000000000008983a262e89a3a26837c205f02400000000000000000000000000088039f06d7c031f0e366a359a2c00000000000000000000000000087839ee6d7b831eee36da05b6240000000000000000000000000008e209ec6d7b031ece36d205b424000000000000000000000000000860396cce5b3b96ce351b8546c400000000000000000000000000085839e46d79032160b5138544c400000000000000000000000000085039e26d78832140b47bb51ecc0000000000000000000000000008403919064644a100b463b518cc00000000000000000000000000089a08b4ce2d3b8b4e31f3b47ccc00000000000000000000000000089208b2ce2cbb8b2e31ebb47acc00000000000000000000000000083038b0ce2c3b8b0e31e3b478cc00000000000000000000000000082838c2c630b8a0a0b233848cc400000000000000000000000000082038d8c23631a080b3630cd8c70000000000000000000000000008103849061244a040b1241c49130000000000000000000000000007c389f0817c090000000000000000000000000000000000000000072339c86d72030000000000000000000000000000000000000000071b39c66d71830000000000000000000000000000000000000000071339c46d71030000000000000000000000000000000000000000070b39c26d70830000000000000000000000000000000000000000070339c06d700300000000000000000000000000000000000000000261b5e40d5f030826959b84f82c261ac826e598100000000000000269a5e20d351b4428d47b350e2410a389a6b59010000000000000090209e00d5e830408d748245e8d10239d206179b000000000000008fa0940d6349b480695035cf22c3498c806e8d19c00000000000001c1e592495e03178e346334ca8946318707b7751c0000000000000738b9ce0d8bd4c76691db3434811db18766e0d20800000000000006612dbe1d5d071982e6f82574080000000000000000000000000007c039f02e88239f02766835560c00000000000000000000000000079839b80d5b031b8276ba05462400000000000000000000000000079039b60d793b9b6276b205442400000000000000000000000000078839b40d78bb9b4276aa051e2c00000000000000000000000000078039be095d021e0e36a20542240000000000000000000000000007406db20d5c861b227630351c2c0000000000000000000000000007603946ce5a03146c74eb84ee2c0000000000000000000000000007583944ce5983144c74e385600800000000000000000000000000075039aa0d5903164e34db84ec2c0000000000000000000000000007483942ce6109142c74d3850624000000000000000000000000000740394cc65c821d00b4cb855c080000000000000000000000000007106d40ce8d4dd40c744b34ea2c00000000000000000000000000056d499e1d568715af3678255a080000000000000000000000000007c09a02812b3b8ace36682450cc0000000000000000000000000007b89a00812abb8aae37b8ac4ecc0000000000000000000000000007b0988ece578308ec77b0ac4ccc000000000000000000000000000720388cce35b188cc735b0c62c400000000000000000000000000071839fc8157031c60b6582552080000000000000000000000000007103a3f032fb89c40b65024bee3000000000000000000000000000872088ad67ed9c8ac722b5c4acc00000000000000000000000000070039901d53871c00b640254e08000000000000000000000000000668b99a0d558300000000000000000000000000000000000000000658b9960d548300000000000000000000000000000000000000000650b9940d5403000000000000000000000000000000000000000008728e1d038741c0000000000000000000000000000000000000000640b9900d5383000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006306d4c6d5303132e24c9b5320c0000000000000000000000000006e039e62e79a39b80b519a546080000000000000000000000000006b839466d51831ae834ea053a240000000000000000000000000006b039446d51031ac834e20538240000000000000000000000000006a839aa2e6aa39aa834da0536240000000000000000000000000006a039426d50831a8834d20534240000000000000000000000000006506d406d50031a683449b5120c00000000000000000000000000080a093a6d4e8313ae340205002400000000000000000000000000080209386d4e03138e34b1a52c080000000000000000000000000007fa09366d4d83136e33fa04fe2400000000000000000000000000068839346d4d03134e34a1a528080000000000000000000000000006c86d326d4c83132e3499a5260800000000000000000000000000068039826160811a00b489a52208000000000000000000000000000668392e6d4b8319a0b798ade68b0000000000000000000000000006583896c625b89960b25b1c96e30000000000000000000000000006483978815e091920b461a51808000000000000000000000000000640385d0217419900b173845cc40000000000000000000000000006ba0946695182000000000000000000000000000000000000000006b2094469510200000000000000000000000000000000000000000630391c6d47030000000000000000000000000000000000000000069a0940695002000000000000000000000000000000000000000006806d1a6d46830000000000000000000000000000000000000000067a495a91568d0000000000000000000000000000000000000000062839166d4583000000000000000000000000000000000000000004eb893a814e890000000000000000000000000000000000000000044b39126d448300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000608f9821d22951823b608248a346085d82062286000000000000003c8662ed28bb58ea0d8bb04be243a838f21b8bb18000000000000043065724b7f3392681498b4962449a090c1b49a38000000000000038864e2365e1b578c3388dcca285e18ce21b3281000000000000001a9b574199006c62695d0de420b1a9ac626e84a1800000000000006189972197e339f8c3470b4cc0847098cc627439800000000000001b9a50e2e603890e273b0b580e33b0986e6b57b9800000000000006191d0c2e33030548157384542c15208546e0a83000000000000005dc895b415db3976c356b85772b5685d5a0656b98000000000000001aa4070629930068d01c1ca62801a3806ab2981000000000000004712d4c0d360515ce24c8355cee0000000000000000000000000003a92d044b2f8322e63490363e370000000000000000000000000005b0396c2e2e8316c2751824a20c0000000000000000000000000005a039460d2d03146274e8247c2c00000000000000000000000000059839440d2c83144274e0247a2c0000000000000000000000000008c189082e2b03108274bb84502c00000000000000000000000000058039380d2a83160e34b3844e2c00000000000000000000000000057839360d57bb95ee34ab844c2c0000000000000000000000000005f899062e3589106274a3846224000000000000000000000000000558392e0d2e821560b21384202c0000000000000000000000000008520864ce3389064c710b341c2c0000000000000000000000000005d06c62ce9089c62c7103341a2c00000000000000000000000000054039240d8f8dd500b20384a00800000000000000000000000000053d4838d629830a6e30e35d4f5b0000000000000000000000000005189946092883000000000000000000000000000000000000000005109944092c8900000000000000000000000000000000000000000478b91e0d2c0900000000000000000000000000000000000000000500994009280300000000000000000000000000000000000000000468b91a0d278300000000000000000000000000000000000000000458b9160d2703000000000000000000000000000000000000000004950e44023485124e29100cd20400000000000000000000000000051839682e76239460b3b8347c0c0000000000000000000000000004e839080d80b193a274002602c70000000000000000000000000004e039382e8031938274b20600c70000000000000000000000000004d839362e2383136273f825fec70000000000000000000000000004c839322e7f319322749a05fcc700000000000000000000000000060819fac222861a08348a05fac700000000000000000000000000067a899f0267c199e8367c0d9f070000000000000000000000000004b839000d4bbb900273ea0484080000000000000000000000000004b0397c61260212ce33e20482080000000000000000000000000004a838fe0d35010fe2737034422c0000000000000000000000000004a0397a614a3b928e33da04402c0000000000000000000000000004983986372582126e33d205f86b0000000000000000000000000004903a44033481124e33ca0480080000000000000000000000000005a098fa0d2103084e3163847c0800000000000000000000000000059898f80d2083082e315b847a08000000000000000000000000000478390e09248211e0b3b024780800000000000000000000000000074a085ece9009c5ec70eb34122c00000000000000000000000000047038ccc2330911c0b15384102c0000000000000000000000000005006cf20d2003080e33a82476080000000000000000000000000004683a3c338f0dd1a0b3a024740800000000000000000000000000046038cac232891180b32b0c0e2c0000000000000000000000000004e898ee0d1f03000000000000000000000000000000000000000004d099060923020000000000000000000000000000000000000000044838ea0d1d83000000000000000000000000000000000000000004606e11038441c000000000000000000000000000000000000000067a095a8156d9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040099000980b1c000000000000000000000000000000000000000048b8922817eb1c00000000000000000000000000000000000000004203a30c28c319080b141b4500c000000000000000000000000000418386a691a821060b189a462080000000000000000000000000003c86e2ec28bb19040b8bb0e2ec7000000000000000000000000000400392e2e4ba39000b2120484240000000000000000000000000005f1892c2e4b2392c8320a0482240000000000000000000000000004306d262e49a3926837e30df8c70000000000000000000000000003a06d222e48a3922830f9b43e0c0000000000000000000000000003e838fa2e3ea38fa831620458240000000000000000000000000003e038f82e3e238f88315a0456240000000000000000000000000003d8385e6d17830f6830e9b43a0c0000000000000000000000000003b838586d1603058e3141a4500800000000000000000000000000058208566d1583056e3139a44e080000000000000000000000000003b03980276020cec0b09a04262400000000000000000000000000057208546d1503054e302234082c0000000000000000000000000003a838c86132010ea0b0920424240000000000000000000000000003a038c66131810e80b129a44a080000000000000000000000000004ba08506d1403000000000000000000000000000000000000000004b2084e6d1383000000000000000000000000000000000000000004a208626918820000000000000000000000000000000000000000048a084a6d1283000000000000000000000000000000000000000003883a2cc38b31c000000000000000000000000000000000000000038038466d1183000000000000000000000000000000000000000003ea08848121090000000000000000000000000000000000000000056a8d5a4b56aac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001638858811609000000000000000000000000000000000000000000eb383a6d0e83000000000000000000000000000000000000000007d984c4367d9a4780d310ddec811e0388e0e7b2080000000000000348d8d2196248d948134825948d65208d2066523800000000000003312c96365c9e49627258dd1c8d47208cc064723800000000000001b0246c26612043a0d1b09d06810e8386c0b41a0800000000000008c88a320160a44e88131824e88d3a208c6063a238000000000000031184c409311a41c0d2c024b08107038b0622c208000000000000030984c209309a4120d723048c8104838c2632320800000000000000d064be092f9a42409543062e0b0d02c240e2f9ac000000000000003065c32156b384881120b4488d122080c1b1223800000000000002e184b8092e1a41881060b4188d06208180e0623800000000000008408a100132a441681058b4168d05a08160e05a3800000000000003083a3a028486c8c2623035c8ce0000000000000000000000000008204e36228206d52c22582552ce00000000000000000000000000036818980d858381e2e20834b2e20000000000000000000000000000612cc63627cac182e318dc9ece0000000000000000000000000002d038b42e89a08b4271f03626830000000000000000000000000002c838b22e89208b2271e83624830000000000000000000000000008184a063281a4a0603818ce06930000000000000000000000000002b039f0617c388ac0b66a05f0e30000000000000000000000000002a839ee617bb88aa0b7bb0deee30000000000000000000000000003106c8e0d7b3888e277b30dece3000000000000000000000000000358988c0d723388c27358adeae3000000000000000000000000000860096cc255b3956c3210256ce30000000000000000000000000008580898095533954c320826160b00000000000000000000000000033898642e8e20c6427108b6140b00000000000000000000000000028838840d28b38a2c31f384b4e3000000000000000000000000000274880036273389cc3000dc9d2b0000000000000000000000000001f0b87c0d89a0c00000000000000000000000000000000000000001e8b87a0d8920c00000000000000000000000000000000000000001d0b8740d8724c00000000000000000000000000000000000000008184e063381a4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000749cc6c0d749edc8621a825c86e000000000000000000000000000248386e09751b878e25798478ee0000000000000000000000000001d86cbe47711ec76e20d09876ee0000000000000000000000000007c188ac2e7c208ac2714035f083000000000000000000000000000230386a09721b88c0b18825ea83000000000000000000000000000799896c6166a399a8379b0db88300000000000000000000000000078188620d66239988310035e0c700000000000000000000000000077988962665a3996832589db2830000000000000000000000000004650ddcc24652d928346205dcc700000000000000000000000000021039686151b88840b1602546e30000000000000000000000000001f038580d1f3b87ce314384acc70000000000000000000000000001e838560d1ebb87ae313b84aac70000000000000000000000000001e0395e611e3b878e3133848ee30000000000000000000000000001d03a32231d3b874e312b848ae300000000000000000000000000066a08500d7c20c00000000000000000000000000000000000000007b98c4e0d7ba0c00000000000000000000000000000000000000007b18c4c0d7b20c00000000000000000000000000000000000000003581c62097aa0c00000000000000000000000000000000000000002286c4a0d8709c00000000000000000000000000000000000000001c038ca4b840dc00000000000000000000000000000000000000007998de6c36e20c0000000000000000000000000000000000000000709cdc2d370b5c00000000000000000000000000000000000000001786cc2716128c6a0b84889747b000000000000000000000000000549cc361d549ed52620d825526e0000000000000000000000000001506c360d571ed1c82743091c8e0000000000000000000000000005b188ba61559b95663080356c830000000000000000000000000005a188842e51a0884271f2054683000000000000000000000000000178382e0d50a085e0b04835428300000000000000000000000000033019d0c2472391c8304035d0c700000000000000000000000000016038582e3ba385827142050883000000000000000000000000000150382a0d573185427020355cc700000000000000000000000000039a88e70239c18e68339c0ce7070000000000000000000000000001403a3003143b850e308205566b00000000000000000000000000013838d02713bb84ee307a05546b00000000000000000000000000013038260d133b826270720464e300000000000000000000000000054188240d8b81c242700835506b00000000000000000000000000021098200d5b20c0000000000000000000000000000000000000000208981e0d8589c0000000000000000000000000000000000000000108381c0d8509c0000000000000000000000000000000000000000100381a0d8489c00000000000000000000000000000000000000003285c160d8409c00000000000000000000000000000000000000000e06d4f3353cdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160987c8151a0c00000000000000000000000000000000000000000e838120d50a0c000000000000000000000000000000000000000015098100d7431c00000000000000000000000000000000000000003281c0e0d4fa0c00000000000000000000000000000000000000001438850814220c0000000000000000000000000000000000000000020b8080d5731c000000000000000000000000000000000000000039a8ce70339c1c0000000000000000000000000000000000000000281cca01b281ec76821d8b8768e0000000000000000000000000000606c9e1b279ec1882060b8188e0000000000000000000000000002d188a20e289b8a2632d09cb4830000000000000000000000000002b1887c2e1f2387c832b02cac6b0000000000000000000000000000a838d8073618c2a0b71b0dc6c70000000000000000000000000003018c502e14238508355b0d56c700000000000000000000000000009038be0b2f9ac240b5430d50c700000000000000000000000000008038202e08238208328b0ca2c7000000000000000000000000000068381a2e06a381a830b89c2e8300000000000000000000000000006038182e06238188327b0c9ec70000000000000000000000000001f208b4272d20c00000000000000000000000000000000000000001ea08b2272ca0c00000000000000000000000000000000000000001e208b0272c20c00000000000000000000000000000000000000000483a0a038281c00000000000000000000000000000000000000000403a08038201c00000000000000000000000000000000000000000383a06038181c00000000000000000000000000000000000000000303a04038101c000000000000000000000000000000000000000014208ac0b2b1ac000000000000000000000000000000000000000002039c6c371b1c00000000000000000000000000000000000000000d02dc4c37131c000000000000000000000000000000000000000012209c2c370b1c000000000000000000000000000000000000000001839c0c37031c00000000000000000000000000000000000000000820956c355b1c00000000000000000000000000000000000000000083950c35431c000000000000000000000000000000000000000000039170345c1c00000000000000000000000000000000000000002898ca2c328b1c00000000000000000000000000000000000000002798c9ec327b1c000000000000000000000000000000000000000011a8c470311c1c0000000000000000000000000000000000000000

def X3 : ℕ := 0x8ac52230d8380000000000000000000000000000000000000000000000000000000000007d3e5e8ed7280000006f375b0d26731c00000000000000000000000000000000000000005c2dd6ab156000000052a913c9848228000044215027e3c1c8de000000000000000000002f16cae542900000002512088431f8e400001a0cc602d148883c000c8602c14088280a02

def P3 (n : ℕ) : Position := fun v => (N3 >>> (5 * (4 * n + v.val))) % 32

def H3 (n s : ℕ) : ℕ := (M3 >>> (18 * (12 * n + s))) % 262144

def I3 (a b c : ℕ) : ℕ := (X3 >>> (9 * ((a * 4 + b) * 8 + c))) % 512

abbrev OKn3 (lo m : ℕ) : Prop := ∀ c, c < m → okn 3 291 P3 H3 (lo + c)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
theorem cert3 : ∀ n, n < 291 → okn 3 291 P3 H3 n := by
  intro n hn
  have h0 : OKn3 0 128 := by decide +kernel
  have h1 : OKn3 128 128 := by decide +kernel
  have h2 : OKn3 256 35 := by decide +kernel
  by_cases g0 : n < 128
  · exact okStepN (fun n => okn 3 291 P3 H3 n) 0 128 h0 n (by omega) (by omega)
  by_cases g1 : n < 256
  · exact okStepN (fun n => okn 3 291 P3 H3 n) 128 128 h1 n (by omega) (by omega)
  exact okStepN (fun n => okn 3 291 P3 H3 n) 256 35 h2 n (by omega) (by omega)

set_option synthInstance.maxSize 4096 in
theorem mem3 : ∀ a, a < 4 → ∀ b, b < 4 → ∀ c, c < 8 → a ≤ b → b ≤ c →
    I3 a b c < 291 ∧ a = P3 (I3 a b c) 0 ∧ b = P3 (I3 a b c) 1 ∧ c = P3 (I3 a b c) 2 ∧
    31 - a - b - c = P3 (I3 a b c) 3 := by decide +kernel

inductive G3 : ℕ → ℕ → ℕ → ℕ → Prop
  | ct (a b c d : ℕ) : FC 291 P3 a b c d → G3 a b c d
  | TC (a b c d : ℕ) : TC 3 a b c d → G3 a b c d
  | TD (a b c d : ℕ) : TD 3 a b c d → G3 a b c d

theorem i3a : Inj (BC 3) G3 := by
  intro x y z w h
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem3 x (by omega) y (by omega) z (by omega) (by omega) (by omega)
  refine G3.ct _ _ _ _ ⟨_, h1, h2, h3, h4, ?_⟩
  rw [← h5]; omega

theorem i3b : Inj (BD 3) G3 := by
  intro x y z w h
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem3 x (by omega) y (by omega) z (by omega) (by omega) (by omega)
  refine G3.ct _ _ _ _ ⟨_, h1, h2, h3, h4, ?_⟩
  rw [← h5]; omega

theorem clG3 (a b c d : ℕ) (h : G3 a b c d) : St 3 G3 a b c d :=
  match h with
  | .ct _ _ _ _ h => fun i j hij hle => R_mono 3 _ _ G3.ct _ (cert_St 3 291 P3 H3 cert3 _ _ _ _ h i j hij hle)
  | .TC _ _ _ _ h => tTC i3a i3b G3.TC G3.TD (by decide) _ _ _ _ h
  | .TD _ _ _ _ h => tTD i3a i3b G3.TC G3.TD (by decide) _ _ _ _ h

theorem three (m : ℕ) (hm : m % 2 = 1) (h : 29 ≤ m) :
    ∃ x : Position, (∑ i, x i) = m ∧ nextWins 3 x = false :=
  if h29 : m = 29 then
    ⟨![0, 0, 3, 26], by rw [sum4]; omega, loses_tuple 3 G3 clG3 _ _ _ _
      (G3.ct _ _ _ _ ⟨16, by decide +kernel⟩)⟩
  else
    ⟨![0, 0, 0, m], by rw [sum4]; omega, loses_tuple 3 G3 clG3 0 0 0 m
      (if h' : m = 31 then i3a _ _ _ _ (by omega) else G3.TC _ _ _ _ (by omega))⟩

def N5 : ℕ := 0x2082072891c72071c72ca2062482062cb1c62c91c64081c62881c62081c62471c61c71c63ca18634a1862ca1863891862891863481865071863871862871862071862461861c618630a28530924528924544a1c52891c52c81c52481c53871c52871c52071c530c1852081852471851c718550618530618520618518618560b14564a1455ca1454ca1456891456091455891452891456c81456481455c81452481457071456871456071455071452871452071457461456c61456461455c61455461454c61452461451c614578514568514558514550514548514528514520514518514534c2842cb24430a24428a2443ca20430920424820440a1c44491c43c91c44081c43881c42881c43471c42471c444a1845091844891844091846481845c81844c81846871846071845871844871844071843871842871841c618464b14468a14460a14458a14450a14448a1446c91446491445c91445491444c91444491442491447081446881446081445881444081447471446c71446471445c71445471444c71442471441c71447861447061446861445861445061444861444061443861442061441861447c51445451444c51444451442451441c514414514448f10440f10468b1046ca10464a1047091046891046091045891047481046c81046481045c81045481043c81042481047871047071046071043871042071047c61047461046c61043461042461041c61048051046851045851043051042051041851048441046441041c41041441042892432cb20328a2032c920334a1c34891c35481c34c81c34481c32481c35491834c91834491836881836081835881835081834881834081832881835c718324718318618344c14368b1436ca14364a14354a1434ca14344a1437091436891436091435891435091434891437481436c81436481435c81435481434c81434481432481437871437071436871436071435871432071437c61437461436c61436461434c61432461431c61438051437051435051434851432051431851436cb10370a10368a10360a10350a10348a10340a10328a1037491036c91036491035c91035491034c91034491037881037081036881036081035881035081037c71037471036c71036471038061034861031861038451037451036c51034c51034451033451031c51031451038841035041034041031841033ce0c370b0c374a0c36ca0c37890c37090c36890c36090c35890c34890c34090c37c80c37480c36c80c36480c35c80c35480c34480c33c80c38070c37870c37070c33870c32070c38460c34c60c33460c31c60c38850c38050c35850c34850c33050c32050c31850c38c40c35c40c31c40c31440c39030c36030c31830c338a2422492422ca2022892022c82022482022c91c25081c24881c24081c22881c22081c22471c248b18244a1826091826c81826481825c81825481824c81822481827071826871825071824871824071822871822071824461821c61826cb14270a14268a14260a14258a14248a14240a1427491426c91426491425c91425491424491427881427081426881426081425881425081424881427c71427471426c71426471425c71425471424c71424471422471428061427861427061426861426061425061424061422061421861428451424c51424451421c51421451423cc10270b10274a1026ca10264a1025ca1023ca1027891027091026891026091025891025091027c81027481026c81026481025c81025481024c81028071027871027071026871026071025871025071028461026c61026461025461024c61028851026051025851025051024851021851028c410254410214410238e0c274b0c278a0c270a0c240a0c228a0c27c90c27490c26c90c26490c24490c23c90c22490c28080c27880c27080c26880c26080c25880c25080c24080c28470c27c70c27470c26c70c26470c25c70c25470c24c70c23c70c28860c26060c25860c24860c28c50c28450c27c50c27450c25c50c24c50c24450c23450c21c50c21450c29040c26040c24040c21840c29430c25c30c23c30c21430c244c08278b0827ca08274a0828090827890827090824890828480827c80827480826c80824480828870828070827870827070826870825070824070828c60827460826c60824c60823460821c60829050828850826850824850823050821850829440825c40825440821440829830829c20823cd3013cd28134a24138924134b20160a20158a2013882014cc1c130b1c14ca1c15891c15091c14891c12891c14c81c14481c12c81c12481c13871c12071c144d18150a1816491815c91815491814c91812491816881816081815881815081814881812881812081816c71815471814c71812471812061813ce14144c14170b14140b14174a1416ca14144a1413ca1417891417091416891416091415891417c81417481416481415c81415481414481418071417871417071416871415871414871412071418461417c61417461416c61416461415461414c61411c614188514178514158514150514148514118514174b1013cb10178a10170a10168a10128a1017c91017491016c91016491015c91015491018081016881016081015881015081018471017c71017471016471014c71018861018061017861017061016061014861014061018c51017451015c51015451014451013c51011451019041015041013ce0c148d0c144c0c178b0c140b0c17ca0c15ca0c13ca0c18090c17890c17090c14090c13890c18480c17c80c17480c16c80c13c80c18870c18070c17870c17070c16870c15070c18c60c18460c17c60c14c60c11c60c19050c18050c17850c15850c14850c11850c19440c15c40c11440c19830c15830c14830c160c0817cb08180a08178a08140a0818490817c90815c90813c90812490818880813880812080818c70818470817c70816c70816470815c70815470813c70819060818860818060817860817060815860815060819450817450816c50815c50814c50814450813450811450819840818040815840814040819c30815c30813c3081a0208188208158208148208138208155404149104145004148d04180b04148b04184a04144a0418890418c80418480417480416c80416480419070418870416870416070413870419460418c60418460417c60416460415c60415460414c60413460419850417850415850415050414850413050411850419c40416c4041444041144041a03041703041683041403041a420413c2041a8104130b2803ca28048c24048a24030a2403c924054a20044a2003c820048c1c02881c06471c03c71c01c71c044e18054c18060b1805ca1806091805891802891806481805c81805481802481806071805871804871804461803c61801c618049014044f1403cf14040e14038e1403cd14040c14030c14074b14064b1402cb14078a14070a14060a1407c91407491406c91406491405c91408081407881406081405881408471407c71407471405c71405471408861408061401861408c51407c51405451404c51404451401451403ce10064c10044c1003cc10034c10078b10060b10040b1007ca1003ca10034a1008091007891007091003891008481007c81006481005c81005481003c81008871005871005071008c61008461007c61005c61004c610090510088510080510078510058510048510094410044410038e0c064d0c060c0c058c0c040c0c038c0c07cb0c080a0c068a0c040a0c038a0c08490c02490c08880c08c70c06470c05c70c05470c09060c08860c08060c05860c05060c01860c09450c08c50c08450c07c50c05450c04c50c03c50c01450c09840c05840c09c30c04c30c04430c03c30c050f0803ce08060d08040d08038d0806cc08080b08068b08084a0806ca08064a0803ca0808890808090807890806890806090803890808c80803c80809070807070803870809460808c60808460805c60805460809850809050808850808050807850805850805050803850809c4080444080a03080583080a420808c20803c208045104049004044f0405cd04084b04064b04054b04088a04070a04068a04060a0408c90406c90406490405c90409080406880406080409470407c70406470401c70409860409060408860408060406060409c50409450408c50408450407c50405450404c5040145040a04040804040784040584040484040a430407c3040743040443040343040a82040882040782040402040ac10407c10403c10403410404d200051100049100045000040f00044e00058d00044c00088b0008ca00084a0006ca0009090006890009480006480009870006070009c60008460005c6000a05000985000905000885000805000785000585000505000a440008440007c40007440006440005440004c4000a83000803000783000703000483000ac20007c2000742000442000b01000881000781000401000b400008400007400003c0000340000

def M5 : ℕ := 0x86e3e86e1d476b186e3b86e094769186e1786e0647692860438602286001378487a5497a5283282c86269862083288e378ab852043282e3784b8520185cce85c6d85c0c85ccb848898482885c67848868480485c0384822848012004420048592b119a2c7610777ccc50c8e55aab5926c19a2e200472004b4b4a94b5064ceb1122241222c4cf13122081220c4ceb3122091220d1222e1d4481fe483ecb11d42c1fe2c3ec910c80c0c8183ec780c80d0c8191fe2e3b2a92403c83a0c1542c16e2c34e9134e823b2ab34e921542e8380216e2e7a92b23a347c7533fa695c0d756ccc0b40c0d2183d06c0b40d0d21921a0d1b8441b8485d0fe2300884a092fc912ce8e36cab2fc92836031b8471b84b85c0e8481d420bd85c0b8480942099420b34209282c04830138300282c018482e8480d4209d2708d8460982a282708e8460682a048300382a2282a018443e8441d8284c8443b84409828288441784406828048284382822828018540e7b6d67b6f28540b762ed762cc762e62060420668762c22066120609866b22482c2488d18a2c760ed760cc18a8e200142007818a2e20071200198520e75f0675f121b2241b2341b291062080620c1b292062090620d1b2368500e6dad66daf28500b692ed692cc692e62020420268692c220261202091884875d4975d2814a2c164341649114a8e188ab1649214a2e1884b16436212185a8d65a8f20f62c12434124910f68e2126e124920f62e2120e1243622c1886437864930ca240ca2c0ca8d0ca82068080ca8e0ca26068090ca2e5a32b5a9375a9530a02c3b2ed3b2cc0480c06018838970480d06019838338460e36b0636b1220e0836b0736b1382a6720e6e7fe0482a0320e0e7fe018440e8286d8280c8440b822698220882867822667fc0482803822027fc01822ce8226d8220c822cb7ee897ee28822677ee867ee04822037ee227ee01820ce8206d8200c820cb7ec897ec28820677ec867ec04820037ec227ec01207272072b2475370e8d762d77d62870e8e7627b7d604000000000000000203272032b23f535f48d692d7664cc5f48e6927b6646c000000000000000642a9643066fe9d6fef3643076fa896fe93642ab6fae60000000000000008004b843337cc0c3da69764cd7ca08764c63da6e7bc040000000000000007c35264106722483488164107348913488275d27348920000000000000003a67954ed67c20c2fc8154ed72fc8d2fc823a67b2fc8e000000000000000314a94a706334b12c48d4a7072f4912c48e314ab2f4920000000000000003ce793ced67c00c3b2693b2cd378cc3b2c63b26e3786c000000000000000360a9361064269d2668d361077a2282668e360ab7a2040000000000000002c2a92c3062dcb12648d2c3072dd132648e2c2ab2dcb3000000000000000856a21ff372487d856831fed62486924873248621bc780000000000000005a7527fc1d104b15a6f37fc0910491234b323492104920000000000000008220e7fc0d2349d0928d7ee09220990928e2209276e040000000000000008200e7ec1d7a01c8200b7ec097a0087ec177ec0676c0400000000000000020479204d686d070368d204d7762280368e2047b762040000000000000001f66d1f6ce20e910348d1c4cd20ef30348e1c46e20e930000000000000007ec2e7ec0d7a00c7ec2b7de0975a287ec077de0675a040000000000000007dc3e7dc1d7584c7dc3b7dc09758287dc177dc067580400000000000000081a0e81a2e81a8e81a8379a8179a240000000000000000000000000000008140e79a6d79a0c79ae374081740240000000000000000000000000000008120e7986d7980c798e378e6978e080000000000000000000000000000008001b7946d7940c794e378a6978a0800000000000000000000000000000080c0e6cace6caee6cae367ce167cc400000000000000000000000000000080a0e78e6d78e0c80a0b646ed646cc0000000000000000000000000000008181b6c8ce6c8ee6c8e3644ed644cc0000000000000000000000000000008080e67302673068080b672e1672c40000000000000000000000000000008040e59ace59aee59ae3542e1542c40000000000000000000000000000008020e598ce598ee598e3540e1540c400000000000000000000000000000083c82596ce596ee596e353ee153ec40000000000000000000000000000007fc0e4ed024ed067fc0b4ed034ed070000000000000000000000000000007f80e3e8ce3e8ee3e8e339ce139cc40000000000000000000000000000007f60e7766d7760c7f60b39ae139ac40000000000000000000000000000007f40e7746d7740c7f40b366ed366cc0000000000000000000000000000007f00e3f2d63f2f27f00b3f2d73f2f30000000000000000000000000000007ee0e35f0635f127ee0b35eed35ecc0000000000000000000000000000007ec0e76c6d76c0c7ec0b75a6975a0800000000000000000000000000000081a821f2ce1f2ee1f2e3184ed184cc0000000000000000000000000000007e80e7666d7660c7e80b182ed182cc000000000000000000000000000000818821f0ce1f0ee1f0e3180ed180cc0000000000000000000000000000007e60e208c6208e27e60b208c7208e30000000000000000000000000000007e40e206c6206e27e40b206c7206e30000000000000000000000000000007e20e200d6200f27e20b200d7200f30000000000000000000000000000007de0e13b0613b127de0b13b0713b130000000000000000000000000000007dc0e7586d7580c7dc0b74c6974c0800000000000000000000000000000079ae279a8179a24000000000000000000000000000000000000000000000796e27968179624000000000000000000000000000000000000000000000754ce7546d7540c000000000000000000000000000000000000000000000752ce7526d7520c000000000000000000000000000000000000000000000750ce7506d7500c00000000000000000000000000000000000000000000074ece74e6d74e0c00000000000000000000000000000000000000000000074cce74c6d74c0c00000000000000000000000000000000000000000000074ace74a6d74a0c0000000000000000000000000000000000000000000007caa17ca497caa9242c27b82d242ce7b8827caa37b88e0000000000000006747d7523683ece674697523783f2b6747b6746e6fc040000000000000001c1271c12b23f2b664817d0e16642c664826646e6648e0000000000000006367972c496fe1c6366d72c2d6fe086366e6367b6fa0400000000000000053079677375dcb1530817c8e15308d530825306e5308e00000000000000050a7964cd66f80c4e28164cd74e28d4e28250a7b4e26c0000000000000006ed726ed515d29d5d2f37be096ec285d2937be066ec040000000000000007c80e7d6d27c8ee38c817b6e138c8d38c8238c6e38c8e0000000000000007704b7885784137384696e6e16ee087b6073846e6e60400000000000000043c71664d643c9138269664d73568143c633826e3566800000000000000043e71548ce43e79548c750ccd4c0cc50cc643e7343e7b0000000000000007c00e86a91434913786950acd4becc50ac63786e434930000000000000007bf52718496ec0c2f4817a2092f48d2f482426822f48e00000000000000085ef285e9141c9136c6936ccd41cf336cc636c6e41c930000000000000006d5726d55141e9d41ef340ce140c8941e9340c8240ce60000000000000007624b7d8c27b6ee7b6e370e2d6e60870e26788066c4040000000000000007b00e78a0d6e80c19e696bae16de0878a0719e6e6ba04000000000000000854a37880d6e60c19c696b8e16dc087880719c6e6b8040000000000000001c06d674d623e6d19a69674d76da081c06b19a6e83e670000000000000007ac0e7800d5beee10e8158ce110e8d10e827760610e8e0000000000000007aa0e77e0d6e00c7aa0b58ae16d60877e077740658ae60000000000000007a80e7c6576dc0c10a81506cd10a8d10a827700610a8e0000000000000001be6d7760d414ee18c693dee1322cc1be6b18c6e3dee6000000000000000244617740d24469412e3366cd22489366c622482172680000000000000007bc1b7720d410ee08c8d3dae10bc8d08c8e222820bc8e0000000000000001bc797a65784cb30b881364cd0b88d0b88218a6e0b88e0000000000000001ba6d3a0ce240793a0c7362cd34ec41ba6b240731546c0000000000000001b86d5d1635d1671886975c09320cc1b86b1886e16c680000000000000001787970c4940cee40ce335ecd2208935ec61787b76f570000000000000007582e7580d6d20c7582b74c0968e287580774c0668e0400000000000000079a0e79a2e8148e79a27740096ca240000000000000000000000000000007900e7400d6ca0c7402773c8167c2400000000000000000000000000000078e0e7480978eee78ee373a816462c00000000000000000000000000000078c0e746096c80c78ce3738816442c00000000000000000000000000000078a0e7d2576c60c78ae37040d678240000000000000000000000000000007621b7d6616c40c788e37d6c3676240000000000000000000000000000007820e67cce6c00c67cc766ee15f62c0000000000000000000000000000007800e67ace6be0c67ac766ce16b20800000000000000000000000000000077e0e7380d6bc0c6bce366ae16b00800000000000000000000000000000078a1b678ce6ba0c678c7668e16ae080000000000000000000000000000007701b676ce6b80c676c7666e16ac080000000000000000000000000000007521b674ce83f37674c7664e15f42c0000000000000000000000000000006a95272a1d6a81c6a8f372a096a8080000000000000000000000000000007780e542ce58eee542c7538e14b0cc0000000000000000000000000000007760e540ce58cee540c7536e14aecc0000000000000000000000000000007740e53ece58aee53ec7534e14accc0000000000000000000000000000007720e72e0d588ee588e3532e169e0800000000000000000000000000000083a8253cd66fa2453cc74facd4eec40000000000000000000000000000007680e39cce3e0ee39cc7394e1698080000000000000000000000000000007660e39ace3deee39ac7392e131acc0000000000000000000000000000007da077240d3dcee3dce3390e1318cc0000000000000000000000000000007640e7ca813daee3dae338ee134ac40000000000000000000000000000007620e7c8813f2e27620b38ce13f2e30000000000000000000000000000007600e43ec243ec67600b43ec343ec7000000000000000000000000000000691527200d5f04875a0b71609690080000000000000000000000000000007580e7141d68e1c7580b7140968e0800000000000000000000000000000079a2671c0d1ecee1ece31a8e1144cc0000000000000000000000000000007982671a0d1eaee1eae31a6e1142cc000000000000000000000000000000796267ba811e8ee1e8e371009140cc0000000000000000000000000000007540e7b681204e27540b70e09204e30000000000000000000000000000007520e1c0d6202e27520b1c0d7202e30000000000000000000000000000007500e1bad6240c67500b1bad7240c7000000000000000000000000000000810821aed675d531aec71aed713ecc00000000000000000000000000000080892198d66d8341acc7198d713ccc00000000000000000000000000000074c0e7140d0e51274c0b70a090e51300000000000000000000000000000074a0e7081d6821c74a0b708096820800000000000000000000000000000074026740096ca240000000000000000000000000000000000000000000007d4477d44b6880c00000000000000000000000000000000000000000000083aa383b036860c000000000000000000000000000000000000000000000810a3811038110700000000000000000000000000000000000000000000070a2e70a0d6840c0000000000000000000000000000000000000000000007082e7080d6820c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007baa37ba4b7baab66ae266a6d66a0c0000000000000000000000000000007041b6787967818668e26686d6680c0000000000000000000000000000007400e7902e7908e7400b67c6967c0800000000000000000000000000000073c0e67c6d67c0c73c8366e8166e2400000000000000000000000000000073a0e67a6d67a0c73a8366c8166c240000000000000000000000000000007340e66e6d66e0c66ee362681626240000000000000000000000000000007320e66c6d66c0c66ce362481624240000000000000000000000000000007300e66a6d66a0c66ae3622816222400000000000000000000000000000072e0e6686d6680c668e362081620240000000000000000000000000000007260e538ce538ee538e34e8e14e8c40000000000000000000000000000007481b536ce536ee536e34e6e14e6c40000000000000000000000000000007240e534ce534ee534e34e4e14e4c40000000000000000000000000000007ca82532ce532ee532e37ca2b7ca8b0000000000000000000000000000007c882530ce530ee530e37c82b7c88b0000000000000000000000000000007220e5dac25dac67220b4e0e14e0c40000000000000000000000000000007200e4df024df067200b4dee14dec400000000000000000000000000000071c0e394ce394ee394e3344e1344c400000000000000000000000000000071a0e392ce392ee392e3342e1342c40000000000000000000000000000007b88238ece38eee38ee37b82b7b88b0000000000000000000000000000007180e6ec916ec347180b33ee133ec40000000000000000000000000000007140e2f3022f3067140b2f3032f307000000000000000000000000000000790821a8ce1a8ee1a8e37902b7908b00000000000000000000000000000078e821a6ce1a6ee1a6e364669646080000000000000000000000000000007100e6ea816ea247100b644696440800000000000000000000000000000070c0e40d6340d6770c0b63e6963e0800000000000000000000000000000070a0e15f0215f0670a0b15ee115ec40000000000000000000000000000007080e64a6d64a0c7080b63c6963c0800000000000000000000000000000073c8267c6967c080000000000000000000000000000000000000000000007040e67869678080000000000000000000000000000000000000000000007d46367469674080000000000000000000000000000000000000000000007169269091690340000000000000000000000000000000000000000000007020e63c6d63c0c0000000000000000000000000000000000000000000007000e63a6d63a0c00000000000000000000000000000000000000000000066ee266e8166e24000000000000000000000000000000000000000000000666e26668166624000000000000000000000000000000000000000000000632ce6326d6320c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cf327cf215da0c60c8160c2d4e02c60c8260c0e4e00c0000000000000004ee7d686365d81c4ee69686375d8084ee7b4ee6e838e60000000000000004e07d7c3415d61c4e0697c2e15d6084e07b4e06e7c2e60000000000000004a8795f2365d60c4ce815f2374ce2c4ce824a87b4ce8e00000000000000032879862a17c0f230e6d64c2d7c0f330e6e3287b862a70000000000000006ee0e6e60d6eeee6eee36dce1354816e6076dc062f66c0000000000000006f41b6de0d5ce0c32a695b6e146c2c6de0732a6e5b604000000000000000354796dc0d5cc0c5cce34b8cd424893546b3547b5b40400000000000000043a716aa5743a915cae34b6cd422894b6c64228243a93000000000000000306795fc495c60c2ee815b2e12ee8d2ee823067b2ee6c0000000000000006de0e6ba0d6deee6dee36aee15b6086ba076ae0610c6c0000000000000006dc0e6b80d6dcee6dce36ace14b82c6b8076ac0610a6c0000000000000006924b6fcc26daee6dae35f42d4b62c5f4266aa06586040000000000000001746d6b20d5ba0c5bae34aecd5ae081746b6a206580040000000000000006d60e6b00d5b80c5b8e34accd126814acc66a00612668000000000000000864826ae0d5b60c5b6e357ce14622c6ae0769e0657c040000000000000006dc1b6ac0d5b40c1586957ae15ac086ac071586e57a04000000000000000850a36aa0d850b3156694aacd5aa084aac61566e5780400000000000000064c4b4eed62386d154694eed712481238631546e124680000000000000006d40e49ad65b20c1048149ad71048d10482234821046c0000000000000001706d69e0d406ee406e33d2e10ce811706b21c820ce8200000000000000012e795f0493feee3fee3690092188969c0712e7b0fe6c0000000000000006823e6821d5544c6823b68209554286821768206554040000000000000006c4476c44b86cc61dee223ac21deee0000000000000000000000000000006ca0e6ca2e80c8e6ca2767c0959a240000000000000000000000000000006c00e67c0d59a0c67c2766e09542240000000000000000000000000000006be0e67a0d5980c67a2766c09540240000000000000000000000000000006ba0e6780d7d2c66782766809588080000000000000000000000000000006b80e6760d5940c67627666095062c0000000000000000000000000000006881b6740d5920c67427664095042c0000000000000000000000000000006b40e62a2e58e0c62a27660e14b02c0000000000000000000000000000006b20e66c0d58c0c6b2e365ee14ae2c0000000000000000000000000000006b00e66a0d58a0c6b0e365ce14ac2c0000000000000000000000000000006ae0e6680d5880c6aee365ae157c080000000000000000000000000000006ac0e630365dc246ace36303757a080000000000000000000000000000006921b6640d5860c6aae35e82d4aa2c0000000000000000000000000000006a40e4f0ce5820c4f0c752ce14582c0000000000000000000000000000006a20e65e0d5800c580e352ae1572080000000000000000000000000000006a00e65c0d57e0c57ee3528e15700800000000000000000000000000000069e0e65a0d57c0c57ce3526e156e080000000000000000000000000000006b81b6580d57a0c57ae3524e14562c0000000000000000000000000000006f6266f64b5780c578e349ccd56a080000000000000000000000000000006861b4eece5d8244eec75d8c35680800000000000000000000000000000069d52492d64a44869c0b492d74a5130000000000000000000000000000006980e438c23d6ee3d6e3438c32fec40000000000000000000000000000006960e436c2436c66960b436c3436c70000000000000000000000000000006940e6500d3d4ee3d4e3388e155e080000000000000000000000000000006d01b34ace3d2ee34ac7386e12cacc0000000000000000000000000000006c41b7c6813d0ee3d0e3384e12c8cc000000000000000000000000000000557522b1062c1123c0f32b1072c0cc0000000000000000000000000000006ca267b4811e2ee1e2e31a0e10f0cc00000000000000000000000000000068a0e7b2815600c68a0b646090eecc0000000000000000000000000000006c826166ce23cc6166c723cc30eccc0000000000000000000000000000006c6267b0811e0ee1e0e319ee10eacc0000000000000000000000000000006860e64c0d838ab6860b64209550080000000000000000000000000000006855212cd65560c6840b12cd70e4cc0000000000000000000000000000006820e64a0d5540c6820b63c0954c0800000000000000000000000000000067c2667c0959a240000000000000000000000000000000000000000000006442e6440d596240000000000000000000000000000000000000000000006422e6420d5500c0000000000000000000000000000000000000000000006402e6400d54e0c00000000000000000000000000000000000000000000063c2e63c0d54c0c00000000000000000000000000000000000000000000063a2e63a0d54a0c00000000000000000000000000000000000000000000067c0e6c02e7828e67c0b5f60d5420800000000000000000000000000000066e0e62a0d5420c66e27626095382400000000000000000000000000000066c0e66c2e5400c66c27624095362400000000000000000000000000000066a0e66a2e53e0c66a2762209534240000000000000000000000000000006581b630195dc046662765881530240000000000000000000000000000006640e6642e54818664275e80d7d0c70000000000000000000000000000006361b6fa6153c1872c8361c094fa0c00000000000000000000000000000072aa272b0272b0672a8372b0372b070000000000000000000000000000006600e6260d5380c62627618814e82400000000000000000000000000000065e0e6240d5360c62427616814e62400000000000000000000000000000065c0e6220d5340c62227614814e42400000000000000000000000000000065a0e6200d5320c6202761281526080000000000000000000000000000006580e630095300c658e361081524080000000000000000000000000000007c4a361e0d7c4ab61e275e00d49c2c0000000000000000000000000000006421b61c0d6f8c661c2760e814e2240000000000000000000000000000006540e4e8ce52c0c4e8c74dae1484240000000000000000000000000000006520e4e6ce52a0c4e6c74d8e1482240000000000000000000000000000006500e4e4ce5280c4e4c74d6e151a080000000000000000000000000000006f4266120d5260c526e34d4e1518080000000000000000000000000000006761b6100d5240c524e34d2e1516080000000000000000000000000000007c4824f6c65220c522e34d0e1514080000000000000000000000000000007b482344ce51e0c344c733ae12f8c40000000000000000000000000000007b282342ce51c0c342c7338e17b28b0000000000000000000000000000006ea266f281388ee388e3336e12bacc0000000000000000000000000000006e8266f081386ee386e36e82b50e080000000000000000000000000000006c0266e4811a0ee1a0e35f609110c40000000000000000000000000000006400e16cd61b8f26400b16cd71b8f300000000000000000000000000000063a0e5ec1d4fe1c63a0b5ec094fe0800000000000000000000000000000066e265f60d5420800000000000000000000000000000000000000000000066a266b08153e08000000000000000000000000000000000000000000000668266ae81588240000000000000000000000000000000000000000000007c2a35f20d5000c0000000000000000000000000000000000000000000006340e8090380907000000000000000000000000000000000000000000000720925f00d566340000000000000000000000000000000000000000000006320e5ec0d4fe0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006262662609538240000000000000000000000000000000000000000000007ce737ced37ced700000000000000000000000000000000000000000000072aa372b0372b070000000000000000000000000000000000000000000005e42e5e40d4f80c0000000000000000000000000000000000000000000005e01b4f66d4f60c4d0e24d06d4d00c00000000000000000000000000000062a0e6b42e6b48e62a0b4b06d4b00c0000000000000000000000000000006260e4f06d4f00c6260b4e8694e8080000000000000000000000000000006240e65e2e65e8e6240b4e6694e6080000000000000000000000000000006180e4e86d4e80c618834da814da240000000000000000000000000000006160e4e66d4e60c616834d8814d8240000000000000000000000000000006140e4e46d4e40c614834d6814d6240000000000000000000000000000006120e6122e6128e612834d4814d4240000000000000000000000000000006100e6102e6108e610834d2814d2240000000000000000000000000000005fe1b4e26d4e20c60e834946d4940c00000000000000000000000000000060c0e4e06d4e00c60c834ce814ce240000000000000000000000000000006080e4da6d4da0c4dae347c8147c240000000000000000000000000000006060e4d86d4d80c4d8e347a8147a240000000000000000000000000000006f2824d66d4d60c4d6e347881478240000000000000000000000000000006f0824d46d4d40c4d4e34c4694c4080000000000000000000000000000006ee824d26d4d20c4d2e34c2694c20800000000000000000000000000000061e1b4d06d4d00c4d0e34c0694c0080000000000000000000000000000005f21b4ce6d4ce0c4cee347681476240000000000000000000000000000006040e5d2615d2046040b4bc694bc080000000000000000000000000000006e48233ace33aee33ae36e42b6e48b0000000000000000000000000000006e282338ce338ee338e36e22b6e28b0000000000000000000000000000006e082336ce336ee336e36e02b6e08b0000000000000000000000000000005fc0e5c6815c6245fc0b2eee12eec40000000000000000000000000000005fa0e2ed022ed065fa0b2ece12ecc40000000000000000000000000000005f60e5bc815bc245f60b4b0694b0080000000000000000000000000000005f20e4b46d4b40c5f20b4a8694a8080000000000000000000000000000005f00e3ff633ff675f00b4a4694a4080000000000000000000000000000005ec0e07d0607d125ec0b07d0707d13000000000000000000000000000000660824b06d4b00c00000000000000000000000000000000000000000000065e824ae6d4ae0c0000000000000000000000000000000000000000000006fa634ee694ee080000000000000000000000000000000000000000000006d8a34a66d4a60c00000000000000000000000000000000000000000000012d2b55691556340000000000000000000000000000000000000000000005e60e4a26d4a20c0000000000000000000000000000000000000000000005e40e4a06d4a00c000000000000000000000000000000000000000000000618824e8694e80800000000000000000000000000000000000000000000060e824e2694e2080000000000000000000000000000000000000000000005de0e4986d4980c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dae24da814da24000000000000000000000000000000000000000000000494ce4946d4940c000000000000000000000000000000000000000000000490ce4906d4900c0000000000000000000000000000000000000000000004d0195223643e0c49c0d5222d43c0849c0e4d01b356180000000000000005d23e5d21d33e545d23b5d20933e345d2175d20633e180000000000000005d60e500367c2ce44a0d500375d06944a0e5d0622fc0c0000000000000005d20e7bf216ecce4bc814bc2d3342c4bc825c8622f40c00000000000000045419454365c86d468814543742028468824541b420040000000000000005c62e5c60d5c66d5c6c35c4c12ee2c5c6635c4622ee0c0000000000000002c4794a6364260c5c80b4a63742008426632c47b82b470000000000000005cc1b5b40d4240c2e2815ace12e22c2e2822e26e28a0c0000000000000005aa4b48e364220c2e08148e372e02c2e0822e06e29e080000000000000007c123862617c12b2de815a8e12de2c2de822de6e2de8e0000000000000005c40e5b20d41e0c2dc815a6e12dc2c2dc822dc6e2dc8e0000000000000002a87945e4941a1c2a86d45e2d41a082a86e2a87b3fe040000000000000005a42e5a40d41a0c280813f6e12802c280823f6822800c0000000000000005c00e8692382ee21d681594091d68d1d682594060d26800000000000000055a4b5920d24891194815042d1948d19482586060d0680000000000000005b80e58a0d244815b80b4ac2d172814ac2657e06172820000000000000005ae0e5800d40a0c5aee3572e1120815800757206120820000000000000001266d57e0d4080c0d86d570e1232690d86e232623d4040000000000000005c21b57c0d4060c1008156ee11008d100821006e0ce680000000000000005ac0e57a0d4040c5ace34562d3fa084562656c060b46c0000000000000005aa0e5780d4020c5aae356ae13f8085780756a060b26c0000000000000005a40e4a4493fe0c0fe81566e10fe8d0fe820fe6e0fe8e0000000000000001206d5720d3fc0c0f8693c8e127a2c1206b0f86e3c80400000000000000084e825700d2326d0ae813c6e10ae8d0ae8255e060ae6c00000000000000084c8256a0d3f80c0768d55a090ac8d0768e55a060ac6c0000000000000005a20e430c2430240f6692c6cd212892c6c60f66e3c20400000000000000084a822fcd62306d0f4692fcd72722c230630f46e832670000000000000000e0792b6d63f60c3f6e32b6d77a15b566070e07b76d470000000000000005a1524524922e6d5a00b2c0cd26e2c22e63452473c0040000000000000005582e5580d825530e8690e8cd05c810e8c60e86e05c82000000000000000074a90750620c9d0128d075073b0280128e074ab3b00400000000000000059a0e59a2e8048e59a27542093e82400000000000000000000000000000058e0e5420d3e80c542275380939c2400000000000000000000000000000058c0e5400d776ee540275360939a2400000000000000000000000000000058a0e53e0d774ee53e27534093662c0000000000000000000000000000005880e7cc61772ee5880b532093da0800000000000000000000000000000055a1b548193e60c5860b548373642c0000000000000000000000000000005024b53c193e41853c274fa0d3622c0000000000000000000000000000005820e4f02e3e00c4f02752c093d6080000000000000000000000000000005800e5360d3de0c5800b52a0931a2c00000000000000000000000000000057e0e5340d3dc0c57e0b528093182c00000000000000000000000000000057c0e5320d3da0c57c0b5260934a2400000000000000000000000000000057a0e5300d3f20857a0b524093d0080000000000000000000000000000005501b4ee2e83b374ee275d82b3162c0000000000000000000000000000005740e4882e3d60c4882751ee12fe240000000000000000000000000000005720e52a0d43624572e351ce13c8080000000000000000000000000000005700e5280d3d40c570e351ae13c60800000000000000000000000000000056e0e5260d3d20c56ee3518e12ca2c00000000000000000000000000000056c0e5240d3d00c56ce3516e12c82c00000000000000000000000000000056a0e5220d56aee56ae3514e18346b0000000000000000000000000000005680e863333ce0c568e344c2d2c62c0000000000000000000000000000005620e2fece3ca0c2fec737ee13bc080000000000000000000000000000005600e51c0d3c80c3c8e337ce13ba0800000000000000000000000000000055e0e51a0d3c60c3c6e32bacd3b80800000000000000000000000000000055c0e42ec242e2455c0b37ae126a2c0000000000000000000000000000005c0265160d3c40c3c4e35c02b3f0e300000000000000000000000000000055a0e5140d8703755a0b50c093b4080000000000000000000000000000005681b7c0613c20c3c2e3378e13b20800000000000000000000000000000054e1b2fcce833372fcc72b8cd2682c0000000000000000000000000000005560e2b0d63c00c3c0e32b0d768f5b00000000000000000000000000000059a267ae811daee1dae359a2b09ccc000000000000000000000000000000598267ac811d8ee1d8e35982b09acc00000000000000000000000000000059626118ce3b80c118c75962b098cc00000000000000000000000000000080082116ce3b60c116c712ac7096cc000000000000000000000000000000594267a8811d6ee1d6e3506090c0c40000000000000000000000000000005500e128d63b20c5500b128d73a8080000000000000000000000000000007fe82114d67a367114c7114d7094cc00000000000000000000000000000054d520d6d63b00c54c0b0d6d754d5b00000000000000000000000000000054a0e4fe1d3a41c54a0b4fe093a40800000000000000000000000000000054226542093e8240000000000000000000000000000000000000000000005002e5000d3a60c0000000000000000000000000000000000000000000007fea37ff037ff070000000000000000000000000000000000000000000004fe2e4fe0d3a40c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2474e2197a48e192e2128c6192ee0000000000000000000000000000005420e58e2e7788e5420b4b00d39c080000000000000000000000000000005380e4f00d39c0c538274e809394240000000000000000000000000000005360e5362e39a0c536274e609392240000000000000000000000000000005340e5342e7248e534274e409390240000000000000000000000000000005320e5322e7cac6532277cac338e240000000000000000000000000000004e0474e0197228e722834e0093580c00000000000000000000000000000052c0e4e80d3940c4e8274da093442400000000000000000000000000000052a0e4e60d3920c4e6274d809342240000000000000000000000000000005280e4e40d3900c4e4274d609388080000000000000000000000000000005260e6f46138e0c5260b4d409386080000000000000000000000000000005240e5dc3738c0c5240b4d209384080000000000000000000000000000005220e4f60943c045220b4d0093820800000000000000000000000000000051e0e4842e51eee484274cae12f82400000000000000000000000000000051c0e4822e51cee482274c8e137c0800000000000000000000000000000051a0e4d60d3880c51ae34c6e12ba2c0000000000000000000000000000005180e4d40d3860c518e34c4e137a080000000000000000000000000000005160e4d20d3840c516e34c2e12f6240000000000000000000000000000005140e4d00d3820c514e34c0e1548e30000000000000000000000000000007c0624802e7c07b480274bee1378080000000000000000000000000000007ae822f8ce37e0c2f8c7330e1374080000000000000000000000000000005be264c80d37c0c37ce332ee1372080000000000000000000000000000005100e42cc242c245100b32ce13700800000000000000000000000000000050e0e42ac237a0c37ae332ae142ac70000000000000000000000000000007a8822f6ce428242f6c7428c336e0800000000000000000000000000000050c0e4c00d8702750c0b4b60925c2c00000000000000000000000000000050a0e4be0d3780c378e3328e17a48b00000000000000000000000000000058e26110ce3740c110c74b0097788b0000000000000000000000000000005882610cce4102410cc75882b08ccc0000000000000000000000000000005060e10ace36e0c10ac7158e108acc0000000000000000000000000000005020e128c6192ee192e3128c71bae30000000000000000000000000000005000e122d61b8e25000b122d71b8e3000000000000000000000000000000538264b00d39c080000000000000000000000000000000000000000000005481b4aa0d3640c0000000000000000000000000000000000000000000004fa0e4ee093620c0000000000000000000000000000000000000000000005d6474a80d7c27b0000000000000000000000000000000000000000000007a2a34a60d3600c0000000000000000000000000000000000000000000004f80e4a00d35c0c0000000000000000000000000000000000000000000004e8264e809394240000000000000000000000000000000000000000000004e0264e0093580c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bf4387202434144bee287203434040000000000000000000000000000004f00e5822e6a48e4f00b4580d3d6240000000000000000000000000000004e80e4880d438044e80b48409344080000000000000000000000000000004e60e52a2e436044e60b48209342080000000000000000000000000000004e00e7c2c2348184e00b44a0d340080000000000000000000000000000004de0e72102721064de0b72103721070000000000000000000000000000004da0e4840d3440c4da2747c0933a240000000000000000000000000000004d80e4820d3420c4d82747a09338240000000000000000000000000000004d60e4d62e6f2c64d62747809336240000000000000000000000000000004d40e4d42e6f0c64d4274c4816f0c70000000000000000000000000000004a81b4ce2e3400c4ce27476093080c0000000000000000000000000000005d2066ecc233e18604834bc8133424000000000000000000000000000000602a260302603066028360303603070000000000000000000000000000004ca0e47c0d33a0c47c2747281330080000000000000000000000000000004c80e47a0d3380c47a274708132e080000000000000000000000000000004c60e4780d3360c4782746e8132c080000000000000000000000000000004c40e5ce614c4ee4c4e346c8132a080000000000000000000000000000004c20e5cc61354084c2e35ccc35ccc70000000000000000000000000000004c00e5ca614c0ee4c0e35cac35cac70000000000000000000000000000004be0e87203434044bee346a81328080000000000000000000000000000004bc0e5c8613340c4bce3468815c8c70000000000000000000000000000005bc264720d3300c330e32e8e1290240000000000000000000000000000005ba264700d32e0c32ee32e6e1322080000000000000000000000000000005b82646e0d32c0c32ce32accd28e240000000000000000000000000000005b62646c0d32a0c32ae32e4e128c240000000000000000000000000000004b80e424c2424244b80b2e2e128a240000000000000000000000000000004b60e422c2352084b60b2e0e12542c0000000000000000000000000000004e21b46a0d3280c328e32dee12522c0000000000000000000000000000004b40e86e3386e374b40b46009320080000000000000000000000000000005b2262eece41e242eec72dce141ec70000000000000000000000000000004b00e5b0813240c4b00b458096a48b0000000000000000000000000000004aa0e5aa81156ee156e35782b080cc0000000000000000000000000000004ee1b124c6154ee154e3124c716ee30000000000000000000000000000004a60e84903849074a60b454093140800000000000000000000000000000052c264580d3d62400000000000000000000000000000000000000000000052a265728131a0c00000000000000000000000000000000000000000000052826570813180c0000000000000000000000000000000000000000000005262656e8134a080000000000000000000000000000000000000000000005d807568813160c0000000000000000000000000000000000000000000004bc1b4540d3140c00000000000000000000000000000000000000000000049a0e7fd037fd070000000000000000000000000000000000000000000002b12b2c1373c0340000000000000000000000000000000000000000000004980e4500d3120c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004da2648409344080000000000000000000000000000000000000000000004940e44c0d30e0c0000000000000000000000000000000000000000000004920e72103721070000000000000000000000000000000000000000000004900e4480d30c0c00000000000000000000000000000000000000000000047c2647c0933a2400000000000000000000000000000000000000000000047626476093080c000000000000000000000000000000000000000000000602a36030360307000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000568a343071430145a8832d06d2d00c0000000000000000000000000000004880e5742e5748e4880b2fe692fe080000000000000000000000000000004840e2fe6d2fe0c4840b2f8692f8080000000000000000000000000000004820e51c2e51c8e4820b37c8137c2400000000000000000000000000000047c0e2f86d2f80c47c0b330813302400000000000000000000000000000047a0e4c82e4c88e47a0b32e8132e240000000000000000000000000000004780e42c6142c044780b32c8132c240000000000000000000000000000004601b85f2385f274760b2b26d2b20c0000000000000000000000000000004720e4722e4728e472832e8812e8240000000000000000000000000000004700e4702e4708e470832e6812e62400000000000000000000000000000046e0e46e2e46e8e46e832ac6d2ac0c00000000000000000000000000000046c0e46c2e46c8e46c832e4812e4240000000000000000000000000000004541b4206142004468832aa6d2aa0c0000000000000000000000000000005b0822e86d2e80c2e8e328681286240000000000000000000000000000005ae822e66d2e60c2e6e32d6692d6080000000000000000000000000000004640e30469304084640b2d4692d4080000000000000000000000000000004620e2e46d2e40c2e4e32d2692d2080000000000000000000000000000005ac822e26d2e20c2e2e328481284240000000000000000000000000000004600e41c6141c044600b2ce692ce080000000000000000000000000000005a6822dc6d2dc0c2dce35a62b5a68b0000000000000000000000000000004580e2d86d2d80c4580b5742b5748b00000000000000000000000000000056e82100ce100ee100e3078ed078cc0000000000000000000000000000004560e3fa813fa244560b2c8692c8080000000000000000000000000000004540e85cc385cc74540b2c4692c4080000000000000000000000000000004520e22ec222ec64520b22ec322ec70000000000000000000000000000004500e0ab020ab064500b0aae10aac400000000000000000000000000000051e822fe692fe0800000000000000000000000000000000000000000000051c823c8813c82400000000000000000000000000000000000000000000051482834c3834c70000000000000000000000000000000000000000000005a6a32c26d2c20c0000000000000000000000000000000000000000000000d72b3b0913b0340000000000000000000000000000000000000000000004480e2be6d2be0c0000000000000000000000000000000000000000000004ca822f8692f8080000000000000000000000000000000000000000000005d0632b86d2b80c0000000000000000000000000000000000000000000004bc822f4692f4080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004728233081330240000000000000000000000000000000000000000000002e8e22e8812e8240000000000000000000000000000000000000000000004121942c362444884e0142c3784e0d84e024121b84e0e00000000000000034a4b42a362424837a0d42a2d416ce37a0e38e1b7b87b00000000000000032819378362400c30e0d3783764c8d30e0e3281b64c8e00000000000000043436434196f8b15fe8143409176245fe8243406176080000000000000002de1929a575a8792c60d3c22d839132c60e2de1b12418000000000000000442474424b7b2ce7b2c337c2d5be6937c265be627acc6000000000000000440474404b23c0c2ba0d42c095108d2ba0e42c061180c00000000000000086022860015d4914608141c09122244608241c06122080000000000000002a20d418192360c216c2418372162c2a20b418734187b00000000000000027219824d2824d62680d824c11fc242680e2721b824c60000000000000004280e858017a8ce36e8136e2d36e8d36e8240e620c00c00000000000000042e1b4100d4106d28c0940609170244106328c0e0bc0c0000000000000004240e40e0d40e6d28a09404091582c40e6328a0e0ba0c0000000000000003f84b3523684c4b2540d352371562c2540e402620b80c00000000000000041e0e40c0d40c6d41e0b400092340840c63400622200400000000000000029e194020d4026d282093f8093f86929e0b2820e0b20c00000000000000029a193ce575a8ce2d0812d02d2d08d2d08229a1b2d08e000000000000000264192c2362340c5a6c32c2378292b400632641b8232700000000000000041a0e3fe0d3fe6d280093f6090fe2c3fe632800e21804000000000000000848228480142091270812702d2708d270822700e2708e0000000000000005a1325a12122e0c26e8126e2d26e8d26e8226e0e26e8e0000000000000000d27d8682286882214612a0262140c0d27b3f00605e0c0000000000000004041b3f21986cb308a6d762e18540b08a6e0ba6e762e60000000000000004080e3dc0d2240c4080b3182d21e082246321e621e80400000000000000022c613da0d2220c4060b3d20921c082226321c621e6040000000000000004040e3f2098541b0826d3d00921a080826e0b46e0500c0000000000000003f81b8665384c1b0806d43a2b8500b0806e0b26e692e60000000000000003fe0e691412181c3fe0b690e1218082187321862690e600000000000000084e023d40d21e0c0ae693c60911c2421e630ae6e11c820000000000000000ce6d3d20d21c0c0786d2ca2d216080786e216621e0040000000000000000d2793d00d21a0c3fa0b2c82d2140821a630d27b05e080000000000000003f80e43a4b8501b0766d55ae184c0b0766e0ac6e04c0c000000000000000430263ce0d5a2ce0f6812c62d0f62c0f682212620f68e000000000000000086792b6362180c3f60b2b6377a12b218630867b75b470000000000000005a1222c0495a0ce5a0c32c02d5a12b2c0262c047556e600000000000000022a613c60d22a080a2813b8e10a22c0a2820a26e0a28e0000000000000000d07986633866930706d3b4e10c8240706e0d07b0c8820000000000000004304729a2e2120c0a0813b2e10a02c0a0820a06e0480c00000000000000007e79250363f4ce3f4c3250376d32b3c00707e7b68f4700000000000000007479074d620c0c20cc3074d75556b20c630747b5554700000000000000043e46356572020c55ae23820d200080000000000000000000000000000003aa1b3e64b1fe0c3ec0b0d0c6856270000000000000000000000000000003e80e3e82e7f88e3e82739c091f2240000000000000000000000000000003624b3a00d75f4b3e4273620d1c80c0000000000000000000000000000003e00e39c0d1f20c39c27394091842c0000000000000000000000000000003de0e39a0d766ee39a27392091822c0000000000000000000000000000003a81b3a01975eee75ee33a03717e2c000000000000000000000000000000348473485775cee75ce33580d1ae240000000000000000000000000000003d60e3940d1ec0c3d60b4382b1442c000000000000000000000000000000436263920d1ea0c696e34362b1422c0000000000000000000000000000003d40e3900d1e80c3d40b388091402c0000000000000000000000000000003d20e34a2e1e60c34a27386091e0080000000000000000000000000000003d00e38c0d204083d00b384091de080000000000000000000000000000003ca0e2fe2e1e20c2fe2737e090f02c0000000000000000000000000000003c80e7b261560ee3c80b37c090ee2c00000000000000000000000000000042e263860d1e00c55ce337a090ea2c0000000000000000000000000000003c40e3840d1de0c3c40b5c0c31d60800000000000000000000000000000043e473820d2000855ae350ce11d4080000000000000000000000000000003a61b2fc2e558ee2fc272b82d0e82c0000000000000000000000000000003bc0e37e0d1da0c3bce3374e109c2c0000000000000000000000000000003ba0e37c0d1d80c3bae3372e109a2c0000000000000000000000000000003b80e7aa613b8ee3b8e3370e10982c0000000000000000000000000000003b60e37a0d3b6ee3b6e3416c30962c0000000000000000000000000000003b40e7a6611d40c3b4e325c2d3ece3000000000000000000000000000000824622962e1fc082962736ce18246b0000000000000000000000000000003b00e24c363b0ee3b0e324c375554b0000000000000000000000000000003e8263740d1d00c1d0e318ee103e2c0000000000000000000000000000003ac0e3720d1f8083ac0b18ce103c2c0000000000000000000000000000007f4820c4ce226240c4c7226c303a2c0000000000000000000000000000007f2820c2ce85a270c2c708ccd0382c0000000000000000000000000000007f0820c0ce858270c0c708acd0362c0000000000000000000000000000003a80e3a009852373a80b362091c8080000000000000000000000000000003a60e36c0d84a373a60b188e11c6080000000000000000000000000000003a55206ed61ce0c1cee306ed73a55b00000000000000000000000000000039c2639c091f2240000000000000000000000000000000000000000000003662e3660d1f0240000000000000000000000000000000000000000000003622e3620d1c80c00000000000000000000000000000000000000000000075ce275c811c60c0000000000000000000000000000000000000000000003602e3600d1c40c00000000000000000000000000000000000000000000035c2e35c0d1c20c00000000000000000000000000000000000000000000039c0e3e02e7688e39c0b698811840c000000000000000000000000000000340473401975c8e75c83348091ae080000000000000000000000000000003940e3942e71c8e39427344091a8240000000000000000000000000000003920e3922e71a8e39227342091a6240000000000000000000000000000003900e3902e7bac6390277bac37bac7000000000000000000000000000000716a271702717067168371703717070000000000000000000000000000007b4623440d1a80c3442733a091a0080000000000000000000000000000007b2623420d1a60c34227338097b26b0000000000000000000000000000003880e6ea616eac63880b336096eac70000000000000000000000000000003860e6e8616e8c63860b6e8c319e080000000000000000000000000000003840e6e6616e6c63840b6e6c319c080000000000000000000000000000003820e356091c0083820b3562719a0800000000000000000000000000000037e0e2f82e1a00c2f827330091102400000000000000000000000000000037a0e6de6119e0c37a0b32a0910c24000000000000000000000000000000428262f62e19c0c2f6274282b10a2400000000000000000000000000000043e1743e1b19a0c50ce34b6e1194080000000000000000000000000000003780e4343750aee3780b32809192080000000000000000000000000000003740e3300d374ee374e3324e118e080000000000000000000000000000003720e32e0d1be08372e3322e118c080000000000000000000000000000003700e32c0d370ee370e3412c3412c700000000000000000000000000000036e0e40ec236eee36ee340ec308a2c00000000000000000000000000000036c0e41c371b80836ce3320e1188080000000000000000000000000000003e0263240d18e0c18ee3150e1184080000000000000000000000000000003de263220d18c0c18ce314ee1182080000000000000000000000000000003660e224c21b4083660b224c3180080000000000000000000000000000003da260bcce222240bcc7222c302e2c0000000000000000000000000000003640e0b8ce18a0c0b8c7080cd02a2c0000000000000000000000000000003600e84633846373600b3140917c0800000000000000000000000000000035e0e220c22202435e0b220c30262c00000000000000000000000000000039426698811840c00000000000000000000000000000000000000000000038e2634a091e6240000000000000000000000000000000000000000000003a01b3160d17e0c0000000000000000000000000000000000000000000003580e348091ae0800000000000000000000000000000000000000000000035e1b7ef037ef0700000000000000000000000000000000000000000000071682690816916700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034426344091a82400000000000000000000000000000000000000000000033e2633e091a4240000000000000000000000000000000000000000000005fea34340e1760c4340786a03238040000000000000000000000000000003520e4024b850472542e29e261560c0000000000000000000000000000003161b3ce4b16e0c14ce22d00d14c0c000000000000000000000000000000438063d62e6988e3d6272fe091440c0000000000000000000000000000003480e2fc19164183480b2fc0913e0c0000000000000000000000000000003440e2fe0d7b4c63440b2f8091a0240000000000000000000000000000006e6623842e23a04384272f60919c24000000000000000000000000000000334472f4191620c33e0b2f4091982400000000000000000000000000000033a0e2f80d6e4c633a276e4c36e4c70000000000000000000000000000003380e3382e6e2c6338276e2c36e2c70000000000000000000000000000003360e3362e6e0c6336276e0c36e0c70000000000000000000000000000003340e2f40d16218334276d8c36d8c70000000000000000000000000000002ee472ee195b3275fc832ee091300c0000000000000000000000000000003300e5bc615bcc63300b2e8095bcc700000000000000000000000000000032e0e5ba611740832e0b2e6095bac700000000000000000000000000000032c0e5b8615b8c632c0b2ac0d5b8c700000000000000000000000000000032a0e5b6615b6c632a0b2e4095b6c70000000000000000000000000000003061b2ee0d5b2c62ee272dc09104240000000000000000000000000000003240e2902e324ee290272d8e1150080000000000000000000000000000003220e2e60d322ee322e32d6e114e080000000000000000000000000000004082628e2e1720828e272d4e1408c70000000000000000000000000000004062628c2e1700828c272d2e1406c70000000000000000000000000000004042628a2e1580c28a27404c30822c0000000000000000000000000000003200e8602316c08320e32cee114a080000000000000000000000000000003d6262d80d1500c150e30fae11440800000000000000000000000000000031a0e2d60d14e0c14ee30f8e1142080000000000000000000000000000003180e21ec221e243180b21ec3140080000000000000000000000000000003140e4204b848373140b2c40913c080000000000000000000000000000003135206cd61480c148e306cd73135b000000000000000000000000000000438072fe091440c0000000000000000000000000000000000000000000003882655e811400c000000000000000000000000000000000000000000000386262ca0d1e0240000000000000000000000000000000000000000000003481b2fc0913e0c000000000000000000000000000000000000000000000400472c20d822d700000000000000000000000000000000000000000000030c0e2be0d1380c00000000000000000000000000000000000000000000033a262f8091a0240000000000000000000000000000000000000000000003080e2b80d1340c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e4636e4c36e4c70000000000000000000000000000000000000000000006d8636d8c36d8c70000000000000000000000000000000000000000000003fe473fe4b12e0c0000000000000000000000000000000000000000000005c2622a20923604078ce216c2216240000000000000000000000000000002fe0e3ca2e5628e2fe0b3bc810f00c0000000000000000000000000000002f80e37e2e7aec62f80b37481110080000000000000000000000000000005be6237c2e7acc637c273728110e080000000000000000000000000000002f40e7a2c2114182f40b36a817a2c70000000000000000000000000000005bc623302e1100c33027290095bc6b0000000000000000000000000000005ba6232e2e10e0c32e27322815ba6b00000000000000000000000000000042206352264b68e4b6832540d156240000000000000000000000000000002ee0e40c61108182ee0b41e0b104080000000000000000000000000000002ec0e5fb025fb062ec0b5fb035fb070000000000000000000000000000002e80e2900d5b0c62e827286095b0c70000000000000000000000000000002a81b3fe6145e8e45e83280090fe2400000000000000000000000000000045ca245d0245d0645c8345d0345d070000000000000000000000000000002d80e2860d2d8ee2862727c810fa080000000000000000000000000000002d60e3fc61120082d6e327a810f8080000000000000000000000000000002d40e43227232042d4e3278810ae240000000000000000000000000000003fa262840d3fac6284273fac33fac70000000000000000000000000000003f8262820d3f8c628227276810762c0000000000000000000000000000002d00e430372d0ee2d0e3274810f6080000000000000000000000000000002ce0e85e03230042cee3272810f4080000000000000000000000000000003f6262800d0fe0c280273f6c33f6c70000000000000000000000000000003ca2627c0d0fa0c0fae30a6e10f0080000000000000000000000000000003c82627a0d0f80c0f8e30a4e10ee080000000000000000000000000000003c6260aece11c080aec70a2e10ec080000000000000000000000000000002ca0e216c2216242ca0b216c30ea080000000000000000000000000000002c80e214c2214242c80b214c3214c70000000000000000000000000000002fc1b2720d0f40c0f4e3268090e8080000000000000000000000000000002c40e2700d848272c40b266090e60800000000000000000000000000000037e263bc810f00c0000000000000000000000000000000000000000000005c0633f0271d62400000000000000000000000000000000000000000000050c823b4811d4240000000000000000000000000000000000000000000002b80e2680d0e80c0000000000000000000000000000000000000000000002dc1b2640d5a67b0000000000000000000000000000000000000000000002b60e7ed037ed0700000000000000000000000000000000000000000000024c4b2620d3b16700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033026374811100800000000000000000000000000000000000000000000032a2642a0b10c080000000000000000000000000000000000000000000004260736a817a2c70000000000000000000000000000000000000000000002b00e71503715070000000000000000000000000000000000000000000002e826290095bc6b0000000000000000000000000000000000000000000002aa0e4200b0dc0c0000000000000000000000000000000000000000000002a60e5fb035fb0700000000000000000000000000000000000000000000028626286095b0c70000000000000000000000000000000000000000000002d2e22d281100240000000000000000000000000000000000000000000005a6635a6c35a6c70000000000000000000000000000000000000000000005a0735a0d35a0d700000000000000000000000000000000000000000000045ca345d0345d07000000000000000000000000000000000000000000000414734141b4147b40a6240a0e40a6e0000000000000000000000000000002a00e0d46d0d40c2a00b0d2690d2080000000000000000000000000000003b4a30c8790c81825c0e0d0690d0080000000000000000000000000000002741b43026430822748221261212040000000000000000000000000000002a41b3bc2e3bc8e3bc8309c6d09c0c0000000000000000000000000000002721b824c2824c62960b824c3824c70000000000000000000000000000002a40b3742e3748e3748318e8118e240000000000000000000000000000002661b36a2e36a8e36a830886d0880c0000000000000000000000000000002900e3242e3248e2900b15081150240000000000000000000000000000002860e2d82e2d88e2860b0fa810fa240000000000000000000000000000003fc622d62e2d68e2d6830f8810f8240000000000000000000000000000002a21b0ce690ce082d2830786d0780c0000000000000000000000000000002840e0b46d0b40c2840b3fa0b3fa6b0000000000000000000000000000002820e0b26d0b20c2820b0766d0760c00000000000000000000000000000027c0e27c2e27c8e27c830a6810a62400000000000000000000000000000027a0e27a2e27a8e27a830a4810a4240000000000000000000000000000002760e0ac6d0ac0c276830706d0700c0000000000000000000000000000002740e2126121204274830a0810a02400000000000000000000000000000026e0e26e2e26e8e26e833f4c33f4c70000000000000000000000000000003bc820a66d0a60c0a6e309c6909c080000000000000000000000000000003ba820a46d0a40c0a4e309a6909a080000000000000000000000000000003b8820a26d0a20c0a2e3044810442400000000000000000000000000000026a0e0ca690ca0826a0b09669096080000000000000000000000000000003b2820a06d0a00c0a0e300c8d00c2c0000000000000000000000000000002680e21061210042680b04281042240000000000000000000000000000002660e20e6120e042660b09469094080000000000000000000000000000002640e84403844072640b09269092080000000000000000000000000000002620e20c6120c042620b20cc320cc70000000000000000000000000000003748209c6d09c0c00000000000000000000000000000000000000000000036e820c0690c00800000000000000000000000000000000000000000000036a820946d0940c000000000000000000000000000000000000000000000400730926d0920c00000000000000000000000000000000000000000000025a0e820c3820c700000000000000000000000000000000000000000000006f2b1ce811ce240000000000000000000000000000000000000000000002580e0906d0900c0000000000000000000000000000000000000000000003248218e8118e240000000000000000000000000000000000000000000002520e3a0273a0830000000000000000000000000000000000000000000002500e75903759070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d88215081150240000000000000000000000000000000000000000000002d08214c8114c240000000000000000000000000000000000000000000002ce8214a8114a2400000000000000000000000000000000000000000000024c0e64b0364b0700000000000000000000000000000000000000000000027c820fa810fa2400000000000000000000000000000000000000000000031ea331e4b31eab0000000000000000000000000000000000000000000000a6e20a6810a624000000000000000000000000000000000000000000000062470624b75e7917e0d240097506d17e0e240067506e0000000000000001c01d1c03e7d4a11c03723e097d5031c01b23e067d4a30000000000000001701922c2e6d0791e6c206a361e6ce21c261701b6d07b0000000000000008400223a0d6c46d788c319c2d6768119c266b8626768200000000000000014a191883675cd61340d188376408d1340e14a1b6408e0000000000000001760d1762e6fe9117627238096fef31760b238066fe9300000000000000012a19242577d2e210c09772c15886912a0b10c0e772c6000000000000000200472004b5926d504811942d5048d19426586625048e0000000000000001220d1222e5d69112227230095d6f31220b230065d6930000000000000000d40d82e013f0791d6c2066261d6ce0d40b3f0733f07b000000000000000086190e036566ce566c30e03776d2b218070861b75b270000000000000002162e2160d42e812162b3b6c126a8d216073b66226a8e00000000000000082a2282a01426912668120e092668d2668220e062668e00000000000000020c3e20c1d262a920c3b20c092628d20c1720c062628e0000000000000007f0432040d2046d05e091de0d1de6d1de6205e0e1de6e0000000000000000680d2081920879826037f20185a830680b208732087b00000000000000020a6120a0920a6903a0d1f0091f08103a0e1f0621f08200000000000000006819208092086902e0d1e6091e66902e0e0681b2086b00000000000000006a191e60d1e66d21c0b1e0091e0691e66306a1b242830000000000000002046120409204690200d1de091de690200e1de622046b0000000000000000241974f21690ce13a8113a2d13a8d13a820241b13a8e00000000000000006a091e00d1e06d0ea810ea2d0ea8d0ea8206a0b0ea8e00000000000000005e0d1de0d1de6d2140b1d6091d66905e0b0661b23a830000000000000002006120009200690160d1d4091d4690160e1d4622006b00000000000000001a1968521556ce0e4810e42d0e48d0e48201a1b0e48e000000000000000066090d2261d66d00e0d0d2270c08100e0e0660b0c082000000000000000064190c82e1d46d0c8273aac13ecc71d4630641b1fe6b00000000000000005c191fc091fc69042093a6c18240b05c0b0420e1fc6b0000000000000001f6611f6091f669034810342d0348d034820340e0348e0000000000000007ee227ee0122091032810322d0328d032820320e0328e00000000000000000a1900a361ce6d1cec300a373a53b1ce6300a1b3a5270000000000000002080e842027f21b2080b79461794e20000000000000000000000000000002040e206477e41b2040b6c4c26c4e20000000000000000000000000000002020e1c01d6892b2020b1c009688ce0000000000000000000000000000002000e1c00d7532b2000b19a0d592e200000000000000000000000000000055123128575512b550c212836550ce0000000000000000000000000000002404683a326872b3a8c21920d3a8ce00000000000000000000000000000017e4b1ba0d7512b1c8c2062261c8ce0000000000000000000000000000000344b20e361c52b0342e20e371c4ce0000000000000000000000000000001f20e1f22e81a821f2271840d81a830000000000000000000000000000001f00e1b40d818821f0271800d818830000000000000000000000000000007e0127e0327e0927e0037e0337e0930000000000000000000000000000001ec0e79a6179ae21ec0b1a80979ae30000000000000000000000000000001ea0e79861798e21ea0b1a609798e30000000000000000000000000000001e60e79461794e21e60b2422b794e30000000000000000000000000000001e20e1a80d6cae21e20b1a0096cae300000000000000000000000000000080a021a60d68ace68ac3646e180a0b00000000000000000000000000000023c261662e6c8e21662723c2b6c8e30000000000000000000000000000001e00e6c6c26c6e21e00b19e096c6e30000000000000000000000000000001de0e6c4c26c4e21de0b19c096c4e30000000000000000000000000000001da0e1a00d59ae21da0b59ac359ae30000000000000000000000000000001d80e598c2598e21d80b598c3598e30000000000000000000000000000001d60e19c0d594e21d60b506e1594e30000000000000000000000000000001d40e19a0d592e21d40b19409592e30000000000000000000000000000001d00e3e8c23e8e21d00b18e093e8e30000000000000000000000000000007f6021be093acce3acc318c097f60b000000000000000000000000000000226260c42e83c830c4272262b7f40b000000000000000000000000000000248170d0263aace3aac30d0273e6e3000000000000000000000000000000240471920d3a8ce3a8c3362e13e4e30000000000000000000000000000001f2260562e1f2e205627184e11f2e30000000000000000000000000000001ca0e18c0d1cace1cac3182e17e80b0000000000000000000000000000001c322002361c2ce1c2c3002371c32b0000000000000000000000000000001842e1840d81a830000000000000000000000000000000000000000000001802e1800d818830000000000000000000000000000000000000000000001ae261ae098109300000000000000000000000000000000000000000000017c2e17c0d7fe930000000000000000000000000000000000000000000007e0137e0337e093000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000643431760d6434b502e212826502ee0000000000000000000000000000001b40e1720d7da63180e21e8c2180ee00000000000000000000000000000017e1b16e0d7507b17ee20602617eee0000000000000000000000000000001344b16c0d6414b0282e14a0d1aee20000000000000000000000000000000884b82a323614b17ce282a3317cee00000000000000000000000000000079a621ec2e79a821ec271440d79a83000000000000000000000000000000242061e62e794821e6272420b794830000000000000000000000000000001ae0e16419810261ae0b13e0d810270000000000000000000000000000001a80e1a82e740821a827790c3740830000000000000000000000000000001a40e1620d673431a4271a437786c700000000000000000000000000000035f4376ed235f4b70c8363e8176ed70000000000000000000000000000001a00e6c06167ce21a00b5f68167ce3000000000000000000000000000000780626be61646ee646e36bec367ae300000000000000000000000000000077e626bc61644ee644e36bcc36bcc7000000000000000000000000000000108471085763eee63ee31300d6a8d7000000000000000000000000000000778621102e542e2110274b0e1542e30000000000000000000000000000007766210e2e540e210e274aee1540e30000000000000000000000000000007706210a2e506ee10a27158097706b0000000000000000000000000000001940e586c2504ee1940b15609586c70000000000000000000000000000001920e12826502ee1920b1282753ce300000000000000000000000000000063f431083663f4b108271083776e6b00000000000000000000000000000018e0e3e0c239ce218e0b1500939ce3000000000000000000000000000000240171540d362ee362e314c0975e6b0000000000000000000000000000001880e16c097c2931880b14a0975c6b0000000000000000000000000000001840e1500d184ee184e3144e11ecc70000000000000000000000000000001820e14e0d182ee182e3142e11eac70000000000000000000000000000001800e1e8c2180ee180e3140e11e8c700000000000000000000000000000017e0e0602617eee17ee301c2d7506b00000000000000000000000000000017c0e82a3317cee17ce313ce11ace30000000000000000000000000000001a8261440d79a830000000000000000000000000000000000000000000001a6261420d79883000000000000000000000000000000000000000000000710821400d79683000000000000000000000000000000000000000000000242072420b794830000000000000000000000000000000000000000000001ae1b13e0d810270000000000000000000000000000000000000000000001780e2204b7ee3700000000000000000000000000000000000000000000079063790c37408300000000000000000000000000000000000000000000074e7374ed374ed70000000000000000000000000000000000000000000004a9431221d4a94b4a8e2122094a8ee0000000000000000000000000000001720e1260d6a06e1720b3d4c2318ee0000000000000000000000000000001701b21c2e6d07b21c271e0c21e0c600000000000000000000000000000023a1721a2e6c47b0202e05e261dec60000000000000000000000000000001341b1b857640ab13ee20f40d13eee0000000000000000000000000000000dc4b82c224a74b13ce282c2313cee0000000000000000000000000000006ca621e22e6ca821e2270f00d6ca830000000000000000000000000000006c0621a02e67c821a0271100967c830000000000000000000000000000006ba621160d6788219e2710c0967883000000000000000000000000000000198471141967282198271ac376728300000000000000000000000000000010447104194ed4363e83108096a87b0000000000000000000000000000006b4621100d5f68e5f6834b08162a830000000000000000000000000000005eea25ef025ef065ee835ef035ef070000000000000000000000000000006a462582614b0ee4b0e3458814f0e30000000000000000000000000000001500e3d6c23d6c61500b0fa093d6c7000000000000000000000000000000692620b22e6f6830b2270762d6926b00000000000000000000000000000014c0e3cec2316ee14c0b0f6093cec700000000000000000000000000000014a0e83623348e214a0b0f409348e30000000000000000000000000000001440e0fa0d144ee144e30f0e11e2c70000000000000000000000000000001420e0f80d142ee142e30eee168a6b0000000000000000000000000000001400e11c09140ee140e30ece1166e300000000000000000000000000000013e0e0f40d13eee13ee30e8e1164e300000000000000000000000000000013c0e82c2313cee13ce30e6e1162e30000000000000000000000000000001394200036138ee138e3000371394b0000000000000000000000000000001a0260f00d6ca83000000000000000000000000000000000000000000000646820ee0d80a2700000000000000000000000000000000000000000000023c070ec0d6c88300000000000000000000000000000000000000000000019e260ea0d6c683000000000000000000000000000000000000000000000198260e60d80827000000000000000000000000000000000000000000000234472344b7fc3700000000000000000000000000000000000000000000012c1b0e40d685370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f6821100967c830000000000000000000000000000000000000000000001621b1ac37672830000000000000000000000000000000000000000000004b0e24b08162a830000000000000000000000000000000000000000000004a4e24a48169cd700000000000000000000000000000000000000000000068473684d3684d70000000000000000000000000000000000000000000005eea35ef035ef0700000000000000000000000000000000000000000000057a733f27157a7b158260ba0d5dc830000000000000000000000000000001220e16c474a8ab1220b836035d693000000000000000000000000000000236060ce0d56e6e0782e236272caee000000000000000000000000000000500a31b847500ab23007832032fce2000000000000000000000000000000454a383002454ab2c4e2830032c4ee00000000000000000000000000000011c0e22a2655e6e0ece20a20d0ecee00000000000000000000000000000059a621da2e59a821da2709c0d59a830000000000000000000000000000001160e0ca0d800261160b0960d800270000000000000000000000000000001100e3e861542821100b778c35428300000000000000000000000000000010c0e0c20d772c610c0b08c0d5886b00000000000000000000000000000010a0e0c00d5068e10a0b08a0d770c70000000000000000000000000000001080e76ec24eca31080b35e8176ec7000000000000000000000000000000582623e0614b08e4b0836a4c34f083000000000000000000000000000000580623de614ae8e4ae8331a815806b00000000000000000000000000000057e62172264ac8e4ac831722757e6b00000000000000000000000000000057a620ba0d5dc83158270820d57a6b000000000000000000000000000000578620b80d4aa8e156270800d5786b0000000000000000000000000000000fe470fe4b4a48e4a48369cc369cc7000000000000000000000000000000574623d6614588e45883574c3488830000000000000000000000000000000fe0e0fe2e4a4ab0fe27566c3566c70000000000000000000000000000000fa0e3ca612fee20fa0b0a6092fee3000000000000000000000000000000214263c4612c8ee2c8e32142b3c4c7000000000000000000000000000000452a33c0612c0ee2c0e33c0c33c0c70000000000000000000000000000000f00e0a60d0f0ee0f0e309ce11dac70000000000000000000000000000000ee0e0a40d0eeee0eee309ae11d8c70000000000000000000000000000000ec0e0a20d0ecee0ece3098e1118e30000000000000000000000000000000e80e05c260e8ee0e8e305c2754e6b0000000000000000000000000000000e60e82a230e6ee0e6e3094e1114e300000000000000000000000000000059a6309c0d59a830000000000000000000000000000000000000000000005986309a0d59883000000000000000000000000000000000000000000000596630980d5968300000000000000000000000000000000000000000000012a0b0960d80027000000000000000000000000000000000000000000000506820c009594830000000000000000000000000000000000000000000001141b0940d7fe270000000000000000000000000000000000000000000001041b0920d7fc270000000000000000000000000000000000000000000000d61b54d3354d370000000000000000000000000000000000000000000004b082778c3542830000000000000000000000000000000000000000000000e41b74cd374cd7000000000000000000000000000000000000000000000458826a4c34f083000000000000000000000000000000000000000000000234072340b4ec8300000000000000000000000000000000000000000000057463574c3488830000000000000000000000000000000000000000000000782e0780d56ec70000000000000000000000000000000000000000000004a2a34a3034a3070000000000000000000000000000000000000000000003aa730641d3aa7b3aa62064093aa6e0000000000000000000000000000000d00e0640d3b47b0d00b18a2e3648e0000000000000000000000000000003a8730620d3a87b14c26060093168e0000000000000000000000000000003f06205e0d3c46e214071d6613f06b0000000000000000000000000000003e8621d02e3e8821d02703e0d3e8830000000000000000000000000000000c00e7f0227f0260c00b0360d7f0270000000000000000000000000000003e462062193a86e3a8631c8613e4830000000000000000000000000000003e0620560d39c8218e271848139c830000000000000000000000000000000bc0e0540d764c60bc0b02e0d3da6b0000000000000000000000000000000ba0e762c23f27b0ba0b02c0d762c70000000000000000000000000000000b80e18a2e3648e0b80b02a0d760c70000000000000000000000000000003d6621502e698c615027144813d66b0000000000000000000000000000000b40e0500d3f26b0b40b0200d3d06b0000000000000000000000000000000b20e692c243e830b20b01e0d692c70000000000000000000000000000003ce62060093168e14c2701c0d3ce6b0000000000000000000000000000003ca620fa2e2fe820fa270f0812fe830000000000000000000000000000000ac0e04c0d55ac60ac0b0160d55ac7000000000000000000000000000000212060f62e2c68e0f6270140d3c26b0000000000000000000000000000000a60e0a62e3bcc60a62709c813bcc70000000000000000000000000000003b6620ca2626a8e26a83096813b6c70000000000000000000000000000000a00e0480d3b2c60a02700c0d3b2c7000000000000000000000000000000260a2261022610626083261032610700000000000000000000000000000009c0e1d06109cee09ce303e811d0c700000000000000000000000000000009a0e2282709aee09ae303c813ac6b0000000000000000000000000000000980e0440d098ee0442703a810c4e30000000000000000000000000000000960e82603096ee096e3038810c2e30000000000000000000000000000003a6620420d82407042270040d3a66b00000000000000000000000000000018e2603e0d3e88300000000000000000000000000000000000000000000018c2603c0d7f6270000000000000000000000000000000000000000000002260703a0d7f42700000000000000000000000000000000000000000000008c0e0380d7f22700000000000000000000000000000000000000000000008a0e0360d7f027000000000000000000000000000000000000000000000220170320d7ee270000000000000000000000000000000000000000000000860e7ec237ec27000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150261848139c830000000000000000000000000000000000000000000000820e02c0d762c70000000000000000000000000000000000000000000000800e02a0d760c7000000000000000000000000000000000000000000000220070260d3988300000000000000000000000000000000000000000000007e0e758c3758c70000000000000000000000000000000000000000000000fa26144813d66b0000000000000000000000000000000000000000000000760e01e0d692c70000000000000000000000000000000000000000000000f62601c0d3ce6b0000000000000000000000000000000000000000000000740e682d3682d700000000000000000000000000000000000000000000006c1b31363313670000000000000000000000000000000000000000000000a6260f0812fe83000000000000000000000000000000000000000000000214072140b3c46b0000000000000000000000000000000000000000000000a0260140d3c26b00000000000000000000000000000000000000000000006e0e4ff034ff0700000000000000000000000000000000000000000000009ce209c813bcc700000000000000000000000000000000000000000000000c2e00c0d3b2c7000000000000000000000000000000000000000000000148471484b31307000000000000000000000000000000000000000000000260a326103261070000000000000000000000000000000000000000000000660e1d61b1d67b0660b7f0027f0060000000000000000000000000000001de731de1b1de7b0360e2041b2047b0000000000000000000000000000000640e24806248620640b1fe1b1fe7b0000000000000000000000000000000620e1c81b1c87b0620b17e2e17e8e0000000000000000000000000000000281b1ae471aea313e8213e2e13e8e0000000000000000000000000000001c6731c61b1c67b0e8820e82e0e88e0000000000000000000000000000001fe621d40e1d46e1d4631fe0b1fe6b0000000000000000000000000000000341b1c41b1c47b034820342e0348e0000000000000000000000000000000560e1f2261f2820560b1f2271f2830000000000000000000000000000001ec621842e1848e184831ec0b1ec6b0000000000000000000000000000001ea621822e1828e182831ea0b1ea6b0000000000000000000000000000000500e2060b2066b0500b754c3754c70000000000000000000000000000001e2621442e1448e144831e20b1e26b00000000000000000000000000000004c0e2020b2026b04c0b688c3688c70000000000000000000000000000001da620f02e0f08e0f0831da0b1da6b0000000000000000000000000000000480e550c2550c60480b550c3550c70000000000000000000000000000001d06209c2e09c8e09c831d00b1d06b0000000000000000000000000000000420e1fc0b1fc6b0420b3a6c33a6c700000000000000000000000000000003e0e03e2e03e8e03e8305627056830000000000000000000000000000000380e0382e0388e0388305427054830000000000000000000000000000000340e0342e0348e034831c4c31c4c7000000000000000000000000000000184821f2271f283000000000000000000000000000000000000000000000182827e8037e807000000000000000000000000000000000000000000000180821f0271f08300000000000000000000000000000000000000000000002e0e7e6037e60700000000000000000000000000000000000000000000002c0e7e4037e40700000000000000000000000000000000000000000000002a0e7e2037e2070000000000000000000000000000000000000000000000260e7e0037e0070000000000000000000000000000000000000000000000240e7de037de07000000000000000000000000000000000000000000000144821ec0b1ec6b0000000000000000000000000000000000000000000000200e754c3754c700000000000000000000000000000000000000000000001e0e752c3752c700000000000000000000000000000000000000000000001c0e750c3750c700000000000000000000000000000000000000000000013c821ac271ac8300000000000000000000000000000000000000000000013a8274ec374ec700000000000000000000000000000000000000000000001a0e74cc374cc70000000000000000000000000000000000000000000000f0821e20b1e26b0000000000000000000000000000000000000000000000160e688c3688c70000000000000000000000000000000000000000000000140e686c3686c70000000000000000000000000000000000000000000000e88216427164830000000000000000000000000000000000000000000000120e682c3682c700000000000000000000000000000000000000000000009c821da0b1da6b00000000000000000000000000000000000000000000000c0e550c3550c700000000000000000000000000000000000000000000005c0b54ec354ec700000000000000000000000000000000000000000000000a0e54ac354ac700000000000000000000000000000000000000000000003e821d00b1d06b0000000000000000000000000000000000000000000000060e3aac33aac70000000000000000000000000000000000000000000000040e3a6c33a6c70000000000000000000000000000000000000000000000020e35d0335d070000000000000000000000000000000000000000000000560b05627056830000000000000000000000000000000000000000000001c8631c8c31c8c70000000000000000000000000000000000000000000001c4631c4c31c4c7000000000000000000000000000000000000000000000138a31390313907000000000000000000000000000000000000000000000090a30910309107000000000000000000000000000000000000000000000

def X5 : ℕ := 0x81f03a05c07806ff5fa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079ef39e4bc277aed5d580000000000000744e85cfb9b728e3dc4b83000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ced99b0b5b6a6d35a300000000000000680cfd9c331656c9d9231c0000000000062ec598a30d60ac017e2f55e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059eb39642c2576ac95480000000000000546a894ea97520a254227e000000000004f49e53aa6e4cc9752ca4f4960000000048c91521a3f4748cd16a27446888000000000000000000000000000000000000000000000000000000000000000000000003ee7d4f89ec3cc77ceb800000000000003a273ce59c53806ecda1ad00000000000350698d199e33264cc718830a00000000302600be9782ea5b4b315e2b455c0000029c530a51492884fc9b12f25649c928000000000000000000000000000000000001fa3e87b8f21dc3a473000000000000001b63606a8d1196320618bd0000000000016a2d0580ae15a2a45189b1320000000011e234448831021f83c8710de1b4000000cc18c2f85b0b0150278470840f41c80005a0b01482704a08c1001802203004004

def P5 (n : ℕ) : Position := fun v => (N5 >>> (6 * (4 * n + v.val))) % 64

def H5 (n s : ℕ) : ℕ := (M5 >>> (20 * (12 * n + s))) % 1048576

def I5 (a b c : ℕ) : ℕ := (X5 >>> (11 * ((a * 6 + b) * 12 + c))) % 2048

abbrev OKn5 (lo m : ℕ) : Prop := ∀ c, c < m → okn 5 1082 P5 H5 (lo + c)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
theorem cert5 : ∀ n, n < 1082 → okn 5 1082 P5 H5 n := by
  intro n hn
  have h0 : OKn5 0 128 := by decide +kernel
  have h1 : OKn5 128 128 := by decide +kernel
  have h2 : OKn5 256 128 := by decide +kernel
  have h3 : OKn5 384 128 := by decide +kernel
  have h4 : OKn5 512 128 := by decide +kernel
  have h5 : OKn5 640 128 := by decide +kernel
  have h6 : OKn5 768 128 := by decide +kernel
  have h7 : OKn5 896 128 := by decide +kernel
  have h8 : OKn5 1024 58 := by decide +kernel
  by_cases g0 : n < 128
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 0 128 h0 n (by omega) (by omega)
  by_cases g1 : n < 256
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 128 128 h1 n (by omega) (by omega)
  by_cases g2 : n < 384
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 256 128 h2 n (by omega) (by omega)
  by_cases g3 : n < 512
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 384 128 h3 n (by omega) (by omega)
  by_cases g4 : n < 640
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 512 128 h4 n (by omega) (by omega)
  by_cases g5 : n < 768
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 640 128 h5 n (by omega) (by omega)
  by_cases g6 : n < 896
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 768 128 h6 n (by omega) (by omega)
  by_cases g7 : n < 1024
  · exact okStepN (fun n => okn 5 1082 P5 H5 n) 896 128 h7 n (by omega) (by omega)
  exact okStepN (fun n => okn 5 1082 P5 H5 n) 1024 58 h8 n (by omega) (by omega)

set_option synthInstance.maxSize 4096 in
theorem mem5 : ∀ a, a < 6 → ∀ b, b < 6 → ∀ c, c < 12 → a ≤ b → b ≤ c →
    I5 a b c < 1082 ∧ a = P5 (I5 a b c) 0 ∧ b = P5 (I5 a b c) 1 ∧ c = P5 (I5 a b c) 2 ∧
    45 - a - b - c = P5 (I5 a b c) 3 := by decide +kernel

inductive G5 : ℕ → ℕ → ℕ → ℕ → Prop
  | ct (a b c d : ℕ) : FC 1082 P5 a b c d → G5 a b c d
  | TA (a b c d : ℕ) : TA 5 a b c d → G5 a b c d
  | TB (a b c d : ℕ) : TB 5 a b c d → G5 a b c d

theorem i5a : Inj (BA 5) G5 := by
  intro x y z w h
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem5 x (by omega) y (by omega) z (by omega) (by omega) (by omega)
  refine G5.ct _ _ _ _ ⟨_, h1, h2, h3, h4, ?_⟩
  rw [← h5]; omega

theorem i5b : Inj (BB 5) G5 := by
  intro x y z w h
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem5 x (by omega) y (by omega) z (by omega) (by omega) (by omega)
  refine G5.ct _ _ _ _ ⟨_, h1, h2, h3, h4, ?_⟩
  rw [← h5]; omega

theorem clG5 (a b c d : ℕ) (h : G5 a b c d) : St 5 G5 a b c d :=
  match h with
  | .ct _ _ _ _ h => fun i j hij hle => R_mono 5 _ _ G5.ct _ (cert_St 5 1082 P5 H5 cert5 _ _ _ _ h i j hij hle)
  | .TA _ _ _ _ h => tTA i5a i5b G5.TA G5.TB (by decide) _ _ _ _ h
  | .TB _ _ _ _ h => tTB i5a i5b G5.TA G5.TB (by decide) _ _ _ _ h

theorem five (m : ℕ) (hm : m % 2 = 1) (h : 45 ≤ m) :
    ∃ x : Position, (∑ i, x i) = m ∧ nextWins 5 x = false :=
  ⟨![0, 0, 0, m], by rw [sum4]; omega, loses_tuple 5 G5 clG5 0 0 0 m
      (if h' : m = 45 then i5a _ _ _ _ (by omega) else G5.TA _ _ _ _ (by omega))⟩

theorem main' (k : ℕ) (hodd : Odd k) (hk3 : 3 ≤ k) (m : ℕ) :
    ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false := by
  have hk1 : k % 2 = 1 := Nat.odd_iff.mp hodd
  rcases Nat.even_or_odd m with he | ho
  · exact even_case k m he
  have hm1 : m % 2 = 1 := Nat.odd_iff.mp ho
  by_cases h : m ≤ 8 * k + 3
  · exact upto ⟨hk3, hk1⟩ m h
  by_cases h7 : 7 ≤ k
  · exact big (by omega) m hm1 (by omega)
  have h35 : k = 3 ∨ k = 5 := by omega
  rcases h35 with rfl | rfl
  · exact three m hm1 (by omega)
  · exact five m hm1 (by omega)

end A347637

theorem OMA.solution : type_of% @OMA.S_oeis_a347637.main :=
  fun k hodd hk3 m _ => A347637.main' k hodd hk3 m
