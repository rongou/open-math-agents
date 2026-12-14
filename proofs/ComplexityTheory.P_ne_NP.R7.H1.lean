import OMAReductions.R_ComplexityTheory_P_ne_NP_R7
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Range

-- Step ComplexityTheory.P_ne_NP.R7.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R7
-- Credit: @MatEE404
-- H1 is the statement of the merged step ComplexityTheory.P_ne_NP.R3.H1 (P is contained in P/poly, gate-list circuits); its merged proof is reused.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R3.H1.lean (via LTS Wiki)

/-! Polynomial-size circuits for each pinned polynomial-time decider. -/

/- A proposed decomposition of uniform polynomial-time circuit simulation.
The first condition gives a bounded-width local representation of a run;
the second compiles local transitions into the precise gate-list circuit model.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H1_R1
open ComplexityTheory

def H1 : Prop :=
  ∀ L : DecisionProblem, L ∈ P →
    ∃ A d k : ℕ, ∀ n : ℕ, 0 < n →
      ∃ w t : ℕ, ∃ init : List Bool → List Bool,
        ∃ step : List Bool → List Bool, ∃ output : List Bool → Bool,
        w ≤ A*(n+1)^d ∧ t ≤ A*(n+1)^d ∧
        (∀ x, x.length = n → (init x).length = w) ∧
        (∀ s, s.length = w → (step s).length = w) ∧
        (∀ i < w, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < n) ∧
          ∃ f : List Bool → Bool, ∀ x, x.length = n →
            (init x)[i]?.getD false = f (ids.map (fun j => x[j]?.getD false))) ∧
        (∀ i < w, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
          ∃ f : List Bool → Bool, ∀ s, s.length = w →
            (step s)[i]?.getD false = f (ids.map (fun j => s[j]?.getD false))) ∧
        (∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
          ∃ f : List Bool → Bool, ∀ s, s.length = w →
            output s = f (ids.map (fun j => s[j]?.getD false))) ∧
        ∀ x, x.length = n → output (step^[t] (init x)) = L x

def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]; g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ n w t k : ℕ, 0 < n → ∀ (init step : List Bool → List Bool) (output : List Bool → Bool),
    (∀ x, x.length = n → (init x).length = w) →
    (∀ s, s.length = w → (step s).length = w) →
    (∀ i < w, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < n) ∧
      ∃ f : List Bool → Bool, ∀ x, x.length = n →
        (init x)[i]?.getD false = f (ids.map (fun j => x[j]?.getD false))) →
    (∀ i < w, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
      ∃ f : List Bool → Bool, ∀ s, s.length = w →
        (step s)[i]?.getD false = f (ids.map (fun j => s[j]?.getD false))) →
    (∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
      ∃ f : List Bool → Bool, ∀ s, s.length = w →
        output s = f (ids.map (fun j => s[j]?.getD false))) →
    ∃ c : Circuit, valid n c ∧
      c.1.length ≤ 10*(n+w+1)*(t+1)*(2^(k+1)+1) ∧
      ∀ x, x.length = n → run c x = output (step^[t] (init x))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R7.H1 := by
  intro localize compile
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R7.H1]
  intro L hL
  obtain ⟨A,d,k,localize⟩ := localize L hL
  refine ⟨10*(A+1)*(A+1)*(2^(k+1)+1), 2*(d+1), ?_⟩
  intro n hn
  obtain ⟨w,t,init,step,out,hw,ht,hi,hs,hli,hls,hlo,correct⟩ := localize n hn
  obtain ⟨c,hvalid,hsize,hcorrect⟩ := compile n w t k hn init step out hi hs hli hls hlo
  refine ⟨c,hvalid,?_,fun x hx => (hcorrect x hx).trans (correct x hx)⟩
  let p := (n+1)^d
  have hp : 1 ≤ p := by dsimp [p]; exact one_le_pow₀ (by omega)
  change w ≤ A*p at hw
  change t ≤ A*p at ht
  have hnp : n+1 ≤ (n+1)*p := by
    simpa using Nat.mul_le_mul_left (n+1) hp
  have hpp : p ≤ (n+1)*p := by
    simpa using Nat.mul_le_mul_right p (show 1 ≤ n+1 by omega)
  have hap := Nat.mul_le_mul_left A hpp
  have h1 : n+w+1 ≤ (A+1)*((n+1)*p) := by
    calc
      n+w+1 ≤ (n+1)+A*p := by omega
      _ ≤ (n+1)*p+A*((n+1)*p) := Nat.add_le_add hnp hap
      _ = (A+1)*((n+1)*p) := by ring
  have h2 : t+1 ≤ (A+1)*((n+1)*p) := by
    calc
      t+1 ≤ A*p+1 := by omega
      _ ≤ A*((n+1)*p)+(n+1)*p := Nat.add_le_add hap (by omega)
      _ = (A+1)*((n+1)*p) := by ring
  have hm := Nat.mul_le_mul h1 h2
  have hnw : 10*(n+w+1)*(t+1)*(2^(k+1)+1) ≤
      10*((A+1)*((n+1)*p))*((A+1)*((n+1)*p))*(2^(k+1)+1) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hm)
  calc
    c.1.length ≤ 10*(n+w+1)*(t+1)*(2^(k+1)+1) := hsize
    _ ≤ 10*((A+1)*((n+1)*p))*((A+1)*((n+1)*p))*(2^(k+1)+1) := hnw
    _ = 10*(A+1)*(A+1)*(2^(k+1)+1)*(n+1)^(2*(d+1)) := by
      dsimp [p]; rw [show 2*(d+1) = (d+1)*2 by omega, pow_mul, pow_succ]; ring

end OMA.R_ComplexityTheory_P_ne_NP_R3_H1_R1

-- Stack-growth lemmas adapted from proofs/ComplexityTheory.P_eq_BPP.R1.H2.lean,
-- Open Math Agents, Apache 2.0.
namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition

/- ### Stack growth -/

/-- Number of pushes in a statement: an upper bound on how much one step grows any stack. -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes of any statement of the machine. -/
def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    let := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

end OMA.PolyTimeLib

/- Local dependency of one labelled stack-machine step. -/

namespace OMA.GapStackLocality

open Turing.TM2

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- Match a prefix of each stack and a window around the selected cell. -/
def InWindow (center depth i : ℕ) : Prop :=
  i < depth ∨ (i ≤ center+depth ∧ center ≤ i+depth)

def Agree (center depth : ℕ) (S T : ∀ k, List (Γ k)) : Prop :=
  ∀ k i, InWindow center depth i → (S k)[i]? = (T k)[i]?

def depth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .pop _ _ q | .peek _ _ q => depth q + 1
  | .load _ q => depth q
  | .branch _ q₁ q₂ => max (depth q₁) (depth q₂)
  | .goto _ | .halt => 0

private theorem smaller {center d e : ℕ} {S T : ∀ k, List (Γ k)}
    (h : Agree center e S T) (hle : d ≤ e) : Agree center d S T := by
  intro k i hi
  exact h k i (by unfold InWindow at *; omega)

private theorem oneForward {center d i : ℕ} (hi : InWindow center d i) :
    InWindow center (d+1) (i+1) := by unfold InWindow at *; omega

private theorem oneBack {center d i : ℕ} (hi : InWindow center d (i+1)) :
    InWindow center (d+1) i := by unfold InWindow at *; omega

private theorem head_agree {center d : ℕ} {S T : ∀ k, List (Γ k)}
    (h : Agree center (d+1) S T) (k : K) : (S k).head? = (T k).head? := by
  simpa only [List.head?_eq_getElem?] using h k 0 (Or.inl (Nat.zero_lt_succ d))

variable [DecidableEq K]

private theorem push_agree {center d : ℕ} {S T : ∀ k, List (Γ k)}
    (h : Agree center (d+1) S T) (k : K) (a : Γ k) :
    Agree center d (Function.update S k (a :: S k)) (Function.update T k (a :: T k)) := by
  intro s i hi
  by_cases he : s = k
  · subst s
    simp only [Function.update_self]
    cases i with
    | zero => rfl
    | succ i => simpa using h k i (oneBack hi)
  · simpa [Function.update_of_ne he] using smaller h (Nat.le_succ d) s i hi

private theorem pop_agree {center d : ℕ} {S T : ∀ k, List (Γ k)}
    (h : Agree center (d+1) S T) (k : K) :
    Agree center d (Function.update S k (S k).tail) (Function.update T k (T k).tail) := by
  intro s i hi
  by_cases he : s = k
  · subst s
    simp only [Function.update_self]
    simpa using h k (i+1) (oneForward hi)
  · simpa [Function.update_of_ne he] using smaller h (Nat.le_succ d) s i hi

theorem stepAux_agree (q : Stmt Γ Λ σ) (center d : ℕ) (v : σ)
    (S T : ∀ k, List (Γ k)) (h : Agree center (d+depth q) S T) :
    let s := stepAux q v S
    let t := stepAux q v T
    s.l = t.l ∧ s.var = t.var ∧ Agree center d s.stk t.stk := by
  induction q generalizing v S T with
  | push k f q ih =>
    simp only [stepAux]
    apply ih
    apply push_agree
    simpa only [depth, Nat.add_assoc] using h
  | pop k f q ih =>
    have h' : Agree center (d+depth q+1) S T := by simpa [depth, Nat.add_assoc] using h
    simp only [stepAux, head_agree h' k]
    exact ih _ _ _ (pop_agree h' k)
  | peek k f q ih =>
    have h' : Agree center (d+depth q+1) S T := by simpa [depth, Nat.add_assoc] using h
    simp only [stepAux, head_agree h' k]
    exact ih _ _ _ (smaller h' (Nat.le_succ _))
  | load f q ih => exact ih (f v) S T h
  | branch f left right ihl ihr =>
    have hl : Agree center (d+depth left) S T :=
      smaller h (by exact Nat.add_le_add_left (Nat.le_max_left _ _) d)
    have hr : Agree center (d+depth right) S T :=
      smaller h (by exact Nat.add_le_add_left (Nat.le_max_right _ _) d)
    cases hv : f v
    · simpa [hv] using ihr v S T hr
    · simpa [hv] using ihl v S T hl
  | goto f => exact ⟨rfl, rfl, by simpa [depth] using h⟩
  | halt => exact ⟨rfl, rfl, by simpa [depth] using h⟩

def stepTotal (tm : Turing.FinTM2) (s : tm.Cfg) : tm.Cfg := (tm.step s).getD s

theorem finite_step_locality (tm : Turing.FinTM2) :
    ∃ D : ℕ, ∀ center (s t : tm.Cfg), s.l = t.l → s.var = t.var →
      Agree center D s.stk t.stk →
      (stepTotal tm s).l = (stepTotal tm t).l ∧
      (stepTotal tm s).var = (stepTotal tm t).var ∧
      ∀ k, ((stepTotal tm s).stk k)[center]? = ((stepTotal tm t).stk k)[center]? := by
  classical
  let : Fintype tm.Λ := tm.ΛFin
  let D := Finset.univ.sup (fun l : tm.Λ => depth (tm.m l))
  refine ⟨D, ?_⟩
  intro center s t hlabel hvar h
  cases s with
  | mk l v S =>
    cases t with
    | mk l' v' T =>
      change l = l' at hlabel
      change v = v' at hvar
      subst l'
      subst v'
      have hc : InWindow center 0 center := by simp [InWindow]
      cases l with
      | none =>
        refine ⟨rfl, rfl, fun k => smaller h (Nat.zero_le D) k center hc⟩
      | some l =>
        have hD : depth (tm.m l) ≤ D :=
          Finset.le_sup (f := fun i : tm.Λ => depth (tm.m i)) (Finset.mem_univ l)
        have hd : Agree center (0+depth (tm.m l)) S T := smaller h (by omega)
        have hs := @stepAux_agree tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq
          (tm.m l) center 0 v S T hd
        exact ⟨hs.1, hs.2.1, fun k => hs.2.2 k center hc⟩

end OMA.GapStackLocality

/- Finite per-stack alphabets containing every symbol reachable in a FinTM2 run. -/

namespace GapFiniteAlphabet

open Turing

variable {K Λ σ : Type}
variable {Γ : K → Type}

private def outputsOn [DecidableEq K] (target source : K) (f : σ → Γ source) :
    Set (Γ target) :=
  if same : source = target then Set.range (fun v => same ▸ f v) else ∅

/-- All symbols a statement can push onto one stack, over all finite control states. -/
def pushes [DecidableEq K] (target : K) : TM2.Stmt Γ Λ σ → Set (Γ target)
  | .push source f q => outputsOn target source f ∪ pushes target q
  | .peek _ _ q => pushes target q
  | .pop _ _ q => pushes target q
  | .load _ q => pushes target q
  | .branch _ q₁ q₂ => pushes target q₁ ∪ pushes target q₂
  | .goto _ => ∅
  | .halt => ∅

theorem pushes_finite [DecidableEq K] [Finite σ] (target : K) (q : TM2.Stmt Γ Λ σ) :
    (pushes target q).Finite := by
  induction q with
  | push source f q ih =>
    apply Set.Finite.union _ ih
    unfold outputsOn
    split
    · exact Set.finite_range _
    · exact Set.finite_empty
  | peek _ _ _ ih => exact ih
  | pop _ _ _ ih => exact ih
  | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

private def initialSymbols (M : FinTM2) (j : M.K) : Set (M.Γ j) :=
  if j = M.k₀ then Set.univ else ∅

/-- Use every input symbol on the input stack and every push image on its destination. -/
def alphabet (M : FinTM2) (j : M.K) : Set (M.Γ j) :=
  initialSymbols M j ∪ ⋃ l : M.Λ, pushes j (M.m l)

theorem alphabet_finite (M : FinTM2) (j : M.K) : (alphabet M j).Finite := by
  let _ : Fintype M.Λ := M.ΛFin
  let _ : Fintype M.σ := M.σFin
  have initial : (initialSymbols M j).Finite := by
    unfold initialSymbols
    by_cases eq : j = M.k₀
    · subst j
      let _ : Fintype (M.Γ M.k₀) := M.Γk₀Fin
      simp
    · simp [eq]
  exact initial.union (Set.finite_iUnion fun l => pushes_finite j (M.m l))

/-- The finite subtype used when encoding one stack in Boolean circuits. -/
noncomputable abbrev alphabetFintype (M : FinTM2) (j : M.K) : Fintype (alphabet M j) :=
  (alphabet_finite M j).fintype

theorem mem_input (M : FinTM2) (b : M.Γ M.k₀) : b ∈ alphabet M M.k₀ := by
  apply Or.inl
  simp [initialSymbols]

theorem pushes_subset_alphabet (M : FinTM2) (j : M.K) (l : M.Λ) :
    pushes j (M.m l) ⊆ alphabet M j := by
  intro x hx
  exact Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩)

/-- Every symbol currently present belongs to the finite alphabet for its stack. -/
def closed (M : FinTM2) (c : M.Cfg) : Prop :=
  ∀ j (b : M.Γ j), b ∈ c.stk j → b ∈ alphabet M j

theorem stepAux_closed (M : FinTM2) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ j, List (M.Γ j))
    (supported : ∀ j, pushes j q ⊆ alphabet M j)
    (hS : ∀ j (b : M.Γ j), b ∈ S j → b ∈ alphabet M j) :
    closed M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    change closed M (TM2.stepAux q v (Function.update S k (f v :: S k)))
    apply ih v _ (fun j _ hx => supported j (Or.inr hx))
    intro j b hb
    by_cases hj : j = k
    · subst j
      rw [Function.update_self] at hb
      rcases List.mem_cons.mp hb with h | h
      · subst b
        apply supported k
        apply Or.inl
        simp [outputsOn]
      · exact hS k b h
    · rw [Function.update_of_ne hj] at hb
      exact hS j b hb
  | peek k f q ih => exact ih (f v (S k).head?) S supported hS
  | pop k f q ih =>
    change closed M (TM2.stepAux q (f v (S k).head?) (Function.update S k (S k).tail))
    apply ih _ _ supported
    intro j b hb
    by_cases hj : j = k
    · subst j
      rw [Function.update_self] at hb
      exact hS k b (List.mem_of_mem_tail hb)
    · rw [Function.update_of_ne hj] at hb
      exact hS j b hb
  | load f q ih => exact ih (f v) S supported hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases h : f v
    · simpa only [TM2.stepAux, h, cond_false] using
        ih₂ v S (fun j _ hx => supported j (Or.inr hx)) hS
    · simpa only [TM2.stepAux, h, cond_true] using
        ih₁ v S (fun j _ hx => supported j (Or.inl hx)) hS
  | goto _ => exact hS
  | halt => exact hS

theorem init_closed (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    closed M (initList M xs) := by
  intro j b h
  by_cases hj : j = M.k₀
  · subst j
    exact mem_input M b
  · simp [initList, hj] at h

theorem step_closed (M : FinTM2) {c d : M.Cfg} (hc : closed M c)
    (hStep : M.step c = some d) : closed M d := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at hStep
  · simp only [FinTM2.step, TM2.step] at hStep
    rw [← Option.some.inj hStep]
    exact stepAux_closed M (M.m l) v S (fun j => pushes_subset_alphabet M j l) hc

/-- Every configuration reached in finitely many transitions stays inside the finite alphabets. -/
theorem iterate_closed (M : FinTM2) (n : ℕ) {start ending : M.Cfg} (closedStart : closed M start)
    (run : (flip bind M.step)^[n] (some start) = some ending) : closed M ending := by
  induction n generalizing start with
  | zero =>
    simpa using (show start = ending by simpa using run) ▸ closedStart
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run
    change (flip bind M.step)^[n] (M.step start) = some ending at run
    cases hs : M.step start with
    | none =>
      rw [hs] at run
      have noRun (k : ℕ) : (flip bind M.step)^[k] none = none := by
        induction k with
        | zero => rfl
        | succ k ih' => rw [Function.iterate_succ_apply]; exact ih'
      rw [noRun] at run
      contradiction
    | some next =>
      rw [hs] at run
      exact ih (step_closed M closedStart hs) run

theorem initialized_iterate_closed (M : FinTM2) (xs : List (M.Γ M.k₀)) (n : ℕ)
    {ending : M.Cfg} (run : (flip bind M.step)^[n] (some (initList M xs)) = some ending) :
    closed M ending :=
  iterate_closed M n (init_closed M xs) run

end GapFiniteAlphabet

/- Extend local equations from canonical encodings to every Boolean vector. -/

namespace GapLocalExtension

variable {α β : Type*}

/-- Read the old bits listed by a gate's fixed local input list. -/
def project (ids : List ℕ) (s : List Bool) : List Bool :=
  ids.map (fun j => s[j]?.getD false)

theorem project_eq_iff (ids : List ℕ) (s r : List Bool) :
    project ids s = project ids r ↔ ∀ j ∈ ids, s[j]?.getD false = r[j]?.getD false :=
  List.map_inj_left

/-- Choose a representative on projections witnessed by a configuration.
Unwitnessed projections use the fixed value false. -/
noncomputable def localValue (projection : α → β) (value : α → Bool) (bits : β) : Bool := by
  classical
  exact if h : ∃ a, projection a = bits then value (Classical.choose h) else false

theorem localValue_correct (projection : α → β) (value : α → Bool)
    (invariant : ∀ a b, projection a = projection b → value a = value b) (a : α) :
    localValue projection value (projection a) = value a := by
  unfold localValue
  split
  · rename_i h
    exact invariant _ _ (Classical.choose_spec h)
  · rename_i no
    exact (no ⟨a, rfl⟩).elim

theorem localValue_unwitnessed (projection : α → β) (value : α → Bool) (bits : β)
    (no : ¬ ∃ a, projection a = bits) : localValue projection value bits = false := by
  simp only [localValue, dif_neg no]

/-- Build the bits independently. Every coordinate has its listed local inputs on all vectors. -/
noncomputable def extendVector {w : ℕ} (enc : α → List Bool) (ids : Fin w → List ℕ)
    (value : Fin w → α → Bool) (s : List Bool) : List Bool :=
  List.ofFn (fun i => localValue (fun a => project (ids i) (enc a)) (value i) (project (ids i) s))

theorem extendVector_length {w : ℕ} (enc : α → List Bool) (ids : Fin w → List ℕ)
    (value : Fin w → α → Bool) (s : List Bool) :
    (extendVector enc ids value s).length = w := by simp [extendVector]

theorem extendVector_bit {w : ℕ} (enc : α → List Bool) (ids : Fin w → List ℕ)
    (value : Fin w → α → Bool) (i : Fin w) (s : List Bool) :
    (extendVector enc ids value s)[i.val]?.getD false =
      localValue (fun a => project (ids i) (enc a)) (value i) (project (ids i) s) := by
  have h : i.val < (extendVector enc ids value s).length := by
    simpa only [extendVector_length] using i.isLt
  rw [List.getElem?_eq_getElem h]
  simp [extendVector]

theorem extendVector_correct {w : ℕ} (enc result : α → List Bool) (ids : Fin w → List ℕ)
    (width : ∀ a, (result a).length = w)
    (invariant : ∀ (i : Fin w) a b, project (ids i) (enc a) = project (ids i) (enc b) →
      (result a)[i.val]?.getD false = (result b)[i.val]?.getD false) (a : α) :
    extendVector enc ids (fun i x => (result x)[i.val]?.getD false) (enc a) = result a := by
  apply List.ext_getElem
  · rw [extendVector_length, width]
  · intro i hi hj
    let j : Fin w := ⟨i, (width a) ▸ hj⟩
    have hLocal := extendVector_bit enc ids (fun j x => (result x)[j.val]?.getD false) j (enc a)
    rw [localValue_correct _ _ (invariant j) a] at hLocal
    simpa only [j, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
      using hLocal

/-- Commutation of one step implies commutation for any finite run. -/
theorem iterate_commutes (enc : α → β) (F : α → α) (step : β → β)
    (commutes : ∀ a, step (enc a) = enc (F a)) (t : ℕ) (a : α) :
    step^[t] (enc a) = enc (F^[t] a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, commutes]

/-- Give the exact per-coordinate local equation required for circuit simulation.
The equation holds even on noncanonical states and on other list lengths. -/
theorem bounded_step_extension (w k : ℕ) (enc : α → List Bool) (F : α → α)
    (width : ∀ a, (enc a).length = w)
    (locality : ∀ i < w, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
      ∀ a b, project ids (enc a) = project ids (enc b) →
        (enc (F a))[i]?.getD false = (enc (F b))[i]?.getD false) :
    ∃ step : List Bool → List Bool,
      (∀ s, (step s).length = w) ∧
      (∀ a, step (enc a) = enc (F a)) ∧
      (∀ i < w, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
        ∃ f : List Bool → Bool, ∀ s,
          (step s)[i]?.getD false = f (ids.map (fun j => s[j]?.getD false))) ∧
      ∀ (t : ℕ) a, step^[t] (enc a) = enc (F^[t] a) := by
  classical
  have localAt (i : Fin w) := locality i.val i.isLt
  choose ids size valid invariant using localAt
  let values := fun (i : Fin w) a => (enc (F a))[i.val]?.getD false
  let step := extendVector enc ids values
  have correct (a : α) : step (enc a) = enc (F a) :=
    extendVector_correct enc (enc ∘ F) ids (fun a => width (F a)) invariant a
  refine ⟨step, extendVector_length enc ids values, correct, ?_, iterate_commutes enc F step correct⟩
  intro i hi
  let j : Fin w := ⟨i, hi⟩
  refine ⟨ids j, size j, valid j,
    localValue (fun a => project (ids j) (enc a)) (values j), ?_⟩
  intro s
  exact extendVector_bit enc ids values j s

end GapLocalExtension

/- A finite, clipped enumeration of the prefix and stack window needed by a
locality argument.  The window is represented as an offset range so its size
does not depend on `center`. -/

namespace OMA.GapStackLocality

/-- First `depth` sites, followed by the depth-neighborhood of `center`,
clipped to the finite stack capacity. -/
def windowSites (center depth capacity : ℕ) : List ℕ :=
  ((List.range depth).filter (fun i => i < capacity)) ++
    (((List.range (2 * depth + 1)).map (fun j => center - depth + j)).filter
      (fun i => i < capacity))

theorem windowSites_length_le (center depth capacity : ℕ) :
    (windowSites center depth capacity).length ≤ 3 * depth + 1 := by
  unfold windowSites
  have hprefix : ((List.range depth).filter (fun i => i < capacity)).length ≤ depth :=
    (List.length_filter_le _ _).trans (by simp)
  have hwindow :
      (((List.range (2 * depth + 1)).map (fun j => center - depth + j)).filter
        (fun i => i < capacity)).length ≤ 2 * depth + 1 := by
    calc
      _ ≤ ((List.range (2 * depth + 1)).map (fun j => center - depth + j)).length :=
        List.length_filter_le _ _
      _ = 2 * depth + 1 := by simp
  rw [List.length_append]
  omega

theorem windowSites_mem_lt (center depth capacity i : ℕ)
    (hi : i ∈ windowSites center depth capacity) : i < capacity := by
  unfold windowSites at hi
  rcases List.mem_append.mp hi with hp | hw
  · exact of_decide_eq_true (List.mem_filter.mp hp).2
  · exact of_decide_eq_true (List.mem_filter.mp hw).2

theorem inWindow_lt_capacity_mem_windowSites
    (center depth capacity i : ℕ) (hi : InWindow center depth i)
    (hcap : i < capacity) : i ∈ windowSites center depth capacity := by
  unfold windowSites
  rcases hi with hp | hwindow
  · apply List.mem_append.mpr
    left
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hp, by simpa using hcap⟩
  · apply List.mem_append.mpr
    right
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ?_, by simpa using hcap⟩
    let j := i - (center - depth)
    refine ⟨j, List.mem_range.mpr ?_, ?_⟩
    · dsimp [j]
      omega
    · dsimp [j]
      have hlow : center - depth ≤ i := by
        omega
      omega

end OMA.GapStackLocality

/- Time and halting bounds for totalized pinned polynomial-time machines. -/

namespace GapHaltingBridge
open Turing Function StateTransition ComplexityTheory BitstringEncoding
open OMA.PolyTimeLib OMA.GapStackLocality

theorem total_of_some_run (M : FinTM2) (t : ℕ) (c d : M.Cfg)
    (h : (flip bind M.step)^[t] (some c) = some d) :
    (stepTotal M)^[t] c = d := by
  induction t generalizing c with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[t] (M.step c) = some d at h
    cases hs : M.step c with
    | none => rw [hs, iterate_none] at h; contradiction
    | some next =>
      rw [hs] at h
      have e : stepTotal M c = next := by
        change (M.step c).getD c = next
        rw [hs]; rfl
      rw [e]
      exact ih next h

theorem total_halt (M : FinTM2) (out : List (M.Γ M.k₁)) :
    stepTotal M (haltList M out) = haltList M out := by
  change (M.step (haltList M out)).getD (haltList M out) = _
  have stopped : M.step (haltList M out) = none := rfl
  rw [stopped]; rfl

theorem total_halt_iterate (M : FinTM2) (out : List (M.Γ M.k₁)) (t : ℕ) :
    (stepTotal M)^[t] (haltList M out) = haltList M out := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, total_halt, ih]

theorem total_at_bound (M : FinTM2) (input : List (M.Γ M.k₀))
    (output : List (M.Γ M.k₁)) (T : ℕ)
    (h : TM2OutputsInTime M input (some output) T) :
    (stepTotal M)^[T] (initList M input) = haltList M output := by
  obtain ⟨⟨t, run⟩, ht⟩ := h
  change t ≤ T at ht
  have htotal := total_of_some_run M t (initList M input) (haltList M output) run
  have heq : T = (T-t)+t := by omega
  conv_lhs => rw [heq, Function.iterate_add_apply]
  rw [htotal, total_halt_iterate]

theorem total_step_bound (M : FinTM2) (c : M.Cfg) (j : M.K) :
    ((stepTotal M c).stk j).length ≤ (c.stk j).length + maxPushes M := by
  change (((M.step c).getD c).stk j).length ≤ _
  cases hs : M.step c with
  | none => simp
  | some d => exact step_stk_length M hs j

theorem total_run_bound (M : FinTM2) (t : ℕ) (c : M.Cfg) (j : M.K) :
    (((stepTotal M)^[t] c).stk j).length ≤ (c.stk j).length + maxPushes M*t := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (stepTotal M c)
    have hs := total_step_bound M c j
    rw [Nat.mul_succ]
    omega

/-- A natural-coefficient polynomial evaluated at three times the input length
is bounded by a single power of `n+1`. -/
theorem polynomial_majorant (p : Polynomial ℕ) :
    ∃ A d : ℕ, ∀ n : ℕ, p.eval (3*n) ≤ A*(n+1)^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,d,hA⟩ := hp
    obtain ⟨B,e,hB⟩ := hq
    refine ⟨A+B, max d e, fun n => ?_⟩
    have hpowd : (n+1)^d ≤ (n+1)^max d e :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hpowe : (n+1)^e ≤ (n+1)^max d e :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    rw [Polynomial.eval_add, Nat.add_mul]
    exact Nat.add_le_add ((hA n).trans (Nat.mul_le_mul_left A hpowd))
      ((hB n).trans (Nat.mul_le_mul_left B hpowe))
  | monomial d a =>
    refine ⟨a*3^d,d,fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    calc
      a*(3*n)^d ≤ a*(3*(n+1))^d := by gcongr; omega
      _ = (a*3^d)*(n+1)^d := by rw [mul_pow]; ring

/-- A single polynomial majorizes both running time and stack capacity. -/
theorem time_and_capacity_majorant (p : Polynomial ℕ) (D : ℕ) :
    ∃ A d : ℕ, ∀ n : ℕ,
      p.eval (3*n) ≤ A*(n+1)^d ∧
      3*n + D*p.eval (3*n) ≤ A*(n+1)^d := by
  obtain ⟨B,e,hB⟩ := polynomial_majorant p
  refine ⟨3+(D+1)*B,e+1,fun n => ?_⟩
  have hp : 1 ≤ (n+1)^e := one_le_pow₀ (by omega)
  have hne : n+1 ≤ (n+1)^(e+1) := by
    rw [pow_succ]; nlinarith
  have hpow : (n+1)^e ≤ (n+1)^(e+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have htime : p.eval (3*n) ≤ B*(n+1)^(e+1) :=
    (hB n).trans (Nat.mul_le_mul_left B hpow)
  constructor
  · nlinarith
  · nlinarith

theorem polytime_machine (L : DecisionProblem) (hL : L ∈ P) :
    ∃ M : FinTM2, ∃ (input : Bool → M.Γ M.k₀) (output : Bool → M.Γ M.k₁)
      (p : Polynomial ℕ), Function.Injective output ∧
      ∀ x : List Bool,
        let start := initList M ((bitEncode x).map input)
        let T := p.eval (bitEncode x).length
        ((stepTotal M)^[T] start).stk M.k₁ = [output (L x)] ∧
        ∀ t ≤ T, ∀ j, (((stepTotal M)^[t] start).stk j).length ≤
          (bitEncode x).length + maxPushes M*T := by
  obtain ⟨H⟩ := hL
  refine ⟨H.tm, H.inputAlphabet.symm, H.outputAlphabet.symm, H.time,
    H.outputAlphabet.symm.injective, ?_⟩
  intro x
  dsimp only
  have done := total_at_bound H.tm _ _ _ (H.outputsFun x)
  change (stepTotal H.tm)^[H.time.eval (bitEncode x).length]
      (initList H.tm ((bitEncode x).map H.inputAlphabet.symm)) =
    haltList H.tm [H.outputAlphabet.symm (L x)] at done
  constructor
  · rw [done]
    simp [haltList_stk_k₁, BitstringEncoding.toEncoding]
  · intro t ht j
    have h := total_run_bound H.tm t (initList H.tm (List.map H.inputAlphabet.symm (bitEncode x))) j
    have init := initList_stk_length H.tm (List.map H.inputAlphabet.symm (bitEncode x)) j
    simp only [List.length_map] at init
    exact h.trans (Nat.add_le_add init (Nat.mul_le_mul_left _ ht))


end GapHaltingBridge

/- A fixed-width one-hot representation of bounded TM2 configurations. -/

namespace OMA.GapConfigurationBits

open Turing GapFiniteAlphabet
open OMA.GapStackLocality

abbrev Control (tm : FinTM2) := (Option tm.Λ) ⊕ tm.σ
abbrev Symbol (tm : FinTM2) := Σ k : tm.K, Option (alphabet tm k)
abbrev Coordinate (tm : FinTM2) (capacity : ℕ) := Control tm ⊕ (Fin capacity × Symbol tm)

noncomputable abbrev controlFintype (tm : FinTM2) : Fintype (Control tm) := by
  let : Fintype tm.Λ := tm.ΛFin
  let : Fintype tm.σ := tm.σFin
  exact inferInstanceAs (Fintype ((Option tm.Λ) ⊕ tm.σ))

noncomputable abbrev symbolFintype (tm : FinTM2) : Fintype (Symbol tm) := by
  let : Fintype tm.K := tm.kFin
  let : ∀ k : tm.K, Fintype (alphabet tm k) := alphabetFintype tm
  exact inferInstanceAs (Fintype (Σ k : tm.K, Option (alphabet tm k)))

noncomputable abbrev coordinateFintype (tm : FinTM2) (capacity : ℕ) :
    Fintype (Coordinate tm capacity) := by
  let : Fintype (Control tm) := controlFintype tm
  let : Fintype (Symbol tm) := symbolFintype tm
  exact inferInstanceAs (Fintype (Control tm ⊕ (Fin capacity × Symbol tm)))

noncomputable def controlWidth (tm : FinTM2) : ℕ := @Fintype.card _ (controlFintype tm)
noncomputable def symbolWidth (tm : FinTM2) : ℕ := @Fintype.card _ (symbolFintype tm)
noncomputable def width (tm : FinTM2) (capacity : ℕ) : ℕ :=
  @Fintype.card _ (coordinateFintype tm capacity)

theorem width_formula (tm : FinTM2) (capacity : ℕ) :
    width tm capacity = controlWidth tm + capacity * symbolWidth tm := by
  let : Fintype (Control tm) := controlFintype tm
  let : Fintype (Symbol tm) := symbolFintype tm
  unfold width coordinateFintype controlWidth symbolWidth
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

noncomputable def index (tm : FinTM2) (capacity : ℕ) : Coordinate tm capacity ≃ Fin (width tm capacity) :=
  @Fintype.equivFin _ (coordinateFintype tm capacity)

noncomputable def value {tm : FinTM2} {capacity : ℕ} (c : tm.Cfg) : Coordinate tm capacity → Bool := by
  classical
  exact fun b => match b with
    | .inl (.inl l) => decide (c.l = l)
    | .inl (.inr v) => decide (c.var = v)
    | .inr (i, ⟨k, a⟩) => decide ((c.stk k)[i.val]? = a.map Subtype.val)

noncomputable def encode (tm : FinTM2) (capacity : ℕ) (c : tm.Cfg) : List Bool :=
  List.ofFn (fun i => value c ((index tm capacity).symm i))

theorem length_encode (tm : FinTM2) (capacity : ℕ) (c : tm.Cfg) :
    (encode tm capacity c).length = width tm capacity := by simp [encode]

theorem read_encode {tm : FinTM2} {capacity : ℕ} (c : tm.Cfg) (b : Coordinate tm capacity) :
    (encode tm capacity c)[(index tm capacity b).val]?.getD false = value c b := by
  have h : (index tm capacity b).val < (encode tm capacity c).length := by
    rw [length_encode]
    exact (index tm capacity b).isLt
  rw [List.getElem?_eq_getElem h, Option.getD_some]
  simp [encode]

def Bounded (tm : FinTM2) (capacity : ℕ) (c : tm.Cfg) : Prop :=
  closed tm c ∧ ∀ k, (c.stk k).length ≤ capacity

noncomputable def controlList (tm : FinTM2) : List (Control tm) :=
  (@Finset.univ _ (controlFintype tm)).toList

noncomputable def symbolList (tm : FinTM2) : List (Symbol tm) :=
  (@Finset.univ _ (symbolFintype tm)).toList

noncomputable def selection (tm : FinTM2) {capacity : ℕ} (cells : List (Fin capacity)) :
    List (Coordinate tm capacity) :=
  (controlList tm).map Sum.inl ++
    cells.flatMap (fun i => (symbolList tm).map (fun b => Sum.inr (i,b)))

theorem length_selection (tm : FinTM2) {capacity : ℕ} (cells : List (Fin capacity)) :
    (selection tm cells).length = controlWidth tm + cells.length * symbolWidth tm := by
  have hc : (controlList tm).length = controlWidth tm := by simp [controlList, controlWidth]
  have hs : (symbolList tm).length = symbolWidth tm := by simp [symbolList, symbolWidth]
  have h : (cells.flatMap (fun i => (symbolList tm).map (fun b => (i,b)))).length =
      cells.length * symbolWidth tm := by
    induction cells with
    | nil => simp
    | cons i is ih => simp [ih, hs, Nat.add_mul, Nat.add_comm]
  simp only [selection, List.length_append, List.length_map, hc, List.length_flatMap]
  simpa using congrArg (controlWidth tm + ·) h

theorem mem_control (tm : FinTM2) {capacity : ℕ} (cells : List (Fin capacity)) (b : Control tm) :
    Sum.inl b ∈ selection tm cells := by
  have : b ∈ controlList tm := by simp [controlList]
  exact List.mem_append_left _ (List.mem_map_of_mem this)

theorem mem_site (tm : FinTM2) {capacity : ℕ} (cells : List (Fin capacity)) {i : Fin capacity}
    (h : i ∈ cells) (b : Symbol tm) : Sum.inr (i,b) ∈ selection tm cells := by
  have : b ∈ symbolList tm := by simp [symbolList]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, h, List.mem_map_of_mem this⟩)

noncomputable def ids (tm : FinTM2) {capacity : ℕ} (cells : List (Fin capacity)) : List ℕ :=
  (selection tm cells).map (fun b => (index tm capacity b).val)

theorem ids_length (tm : FinTM2) {capacity : ℕ} (cells : List (Fin capacity)) :
    (ids tm cells).length = controlWidth tm + cells.length * symbolWidth tm := by
  simp [ids, length_selection]

theorem ids_bounded (tm : FinTM2) {capacity : ℕ} (cells : List (Fin capacity)) :
    ∀ j ∈ ids tm cells, j < width tm capacity := by
  intro j hj
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hj
  exact (index tm capacity b).isLt

theorem equal_selection {tm : FinTM2} {capacity : ℕ} {cells : List (Fin capacity)} {s t : tm.Cfg}
    (h : (ids tm cells).map (fun j => (encode tm capacity s)[j]?.getD false) =
      (ids tm cells).map (fun j => (encode tm capacity t)[j]?.getD false)) :
    ∀ b ∈ selection tm cells, value s b = value t b := by
  have hp (c : tm.Cfg) :
      (ids tm cells).map (fun j => (encode tm capacity c)[j]?.getD false) =
        (selection tm cells).map (value c) := by
    unfold ids
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    exact read_encode c b
  rw [hp s, hp t] at h
  exact List.map_inj_left.mp h

theorem equal_control {tm : FinTM2} {capacity : ℕ} {cells : List (Fin capacity)} {s t : tm.Cfg}
    (h : ∀ b ∈ selection tm cells, value s b = value t b) : s.l = t.l ∧ s.var = t.var := by
  have hl := h (.inl (.inl s.l)) (mem_control tm cells (.inl s.l))
  have hv := h (.inl (.inr s.var)) (mem_control tm cells (.inr s.var))
  constructor
  · have h' : t.l = s.l := by simpa [value, eq_comm] using hl
    exact h'.symm
  · have h' : t.var = s.var := by simpa [value, eq_comm] using hv
    exact h'.symm

theorem equal_cells {tm : FinTM2} {capacity : ℕ} {cells : List (Fin capacity)} {s t : tm.Cfg}
    (hs : Bounded tm capacity s) (ht : Bounded tm capacity t)
    (h : ∀ b ∈ selection tm cells, value s b = value t b)
    {center D : ℕ} (covers : ∀ i : Fin capacity, InWindow center D i.val → i ∈ cells) :
    Agree center D s.stk t.stk := by
  intro k j hj
  by_cases hcap : j < capacity
  · let i : Fin capacity := ⟨j, hcap⟩
    have hi := covers i hj
    cases hsval : (s.stk k)[j]? with
    | none =>
      have h' := h (.inr (i, ⟨k, none⟩)) (mem_site tm cells hi ⟨k, none⟩)
      have htval : (t.stk k)[j]? = none := by simpa [value, i, hsval, eq_comm] using h'
      exact htval.symm
    | some a =>
      have ha : a ∈ alphabet tm k := hs.1 k a (List.mem_of_getElem? hsval)
      have h' := h (.inr (i, ⟨k, some ⟨a, ha⟩⟩)) (mem_site tm cells hi ⟨k, some ⟨a, ha⟩⟩)
      have htval : (t.stk k)[j]? = some a := by simpa [value, i, hsval, eq_comm] using h'
      exact htval.symm
  · have hslen := hs.2 k
    have htlen := ht.2 k
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

def center {tm : FinTM2} {capacity : ℕ} : Coordinate tm capacity → ℕ
  | .inl _ => 0
  | .inr (i, _) => i.val

theorem local_transition {tm : FinTM2} {capacity D : ℕ}
    (locality : ∀ j (s t : tm.Cfg), s.l = t.l → s.var = t.var → Agree j D s.stk t.stk →
      (stepTotal tm s).l = (stepTotal tm t).l ∧
      (stepTotal tm s).var = (stepTotal tm t).var ∧
      ∀ k, ((stepTotal tm s).stk k)[j]? = ((stepTotal tm t).stk k)[j]?)
    (b : Coordinate tm capacity) (cells : List (Fin capacity))
    (covers : ∀ i : Fin capacity, InWindow (center b) D i.val → i ∈ cells)
    {s t : tm.Cfg} (hs : Bounded tm capacity s) (ht : Bounded tm capacity t)
    (h : (ids tm cells).map (fun j => (encode tm capacity s)[j]?.getD false) =
      (ids tm cells).map (fun j => (encode tm capacity t)[j]?.getD false)) :
    value (stepTotal tm s) b = value (stepTotal tm t) b := by
  classical
  have hbits := equal_selection h
  have hctrl := equal_control hbits
  have hs' := locality (center b) s t hctrl.1 hctrl.2 (equal_cells hs ht hbits covers)
  rcases b with (l | v) | ⟨i, k, a⟩
  · unfold value
    exact congrArg (fun c => decide (c = l)) hs'.1
  · unfold value
    exact congrArg (fun c => decide (c = v)) hs'.2.1
  · unfold value
    exact congrArg (fun c => decide (c = a.map Subtype.val)) (hs'.2.2 k)

end OMA.GapConfigurationBits

/- Initialization and output bits for the pinned input and output encodings. -/

namespace OMA.GapInitBits

open Turing BitstringEncoding GapLocalExtension GapConfigurationBits GapFiniteAlphabet

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

theorem encoded_length (xs : List Bool) : (bitEncode xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [encode_cons]; simp [ih]; omega

theorem encoded_read (xs : List Bool) (i : ℕ) :
    (bitEncode xs)[i]? = if i/3 < xs.length then
      some (if i%3 = 1 then xs[i/3]?.getD false else decide (i%3 = 0)) else none := by
  induction xs generalizing i with
  | nil => simp [bitEncode, BitstringEncoding.toEncoding]
  | cons b xs ih =>
    rcases i with _ | _ | _ | i
    · simp [encode_cons]
    · simp [encode_cons]
    · simp [encode_cons]
    · have hd : i.succ.succ.succ/3 = i/3+1 := by omega
      have hm : i.succ.succ.succ%3 = i%3 := by omega
      simp only [encode_cons, List.getElem?_cons_succ, ih, hd, hm, List.length_cons,
        Nat.add_lt_add_iff_right]

noncomputable def initializer (tm : FinTM2) (cap : ℕ) (input : Bool → tm.Γ tm.k₀)
    (xs : List Bool) : List Bool := encode tm cap (initList tm ((bitEncode xs).map input))

private theorem initializer_at_coordinate (tm : FinTM2) (cap n : ℕ)
    (input : Bool → tm.Γ tm.k₀) (b : Coordinate tm cap) :
    ∃ ids : List ℕ, ids.length ≤ 1 ∧ (∀ j ∈ ids, j < n) ∧
      ∃ f : List Bool → Bool, ∀ xs, xs.length = n →
        value (initList tm ((bitEncode xs).map input)) b = f (project ids xs) := by
  classical
  let bit (xs : List Bool) := value (initList tm ((bitEncode xs).map input)) b
  have from_agreement (ids : List ℕ) (hs : ids.length ≤ 1) (hv : ∀ i ∈ ids, i < n)
      (h : ∀ xs ys : {x : List Bool // x.length = n},
        project ids xs.val = project ids ys.val → bit xs.val = bit ys.val) :
      ∃ ids : List ℕ, ids.length ≤ 1 ∧ (∀ j ∈ ids, j < n) ∧
        ∃ f : List Bool → Bool, ∀ xs, xs.length = n →
          value (initList tm ((bitEncode xs).map input)) b = f (project ids xs) := by
    refine ⟨ids, hs, hv, localValue (fun x : {x : List Bool // x.length = n} => project ids x.val)
      (fun x => bit x.val), ?_⟩
    intro xs hx
    exact (localValue_correct _ _ h (⟨xs, hx⟩ : {x : List Bool // x.length = n})).symm
  rcases b with (label | var) | ⟨i, k, a⟩
  · exact from_agreement [] (by simp) (by simp) (by intros; rfl)
  · exact from_agreement [] (by simp) (by simp) (by intros; rfl)
  · by_cases hk : k = tm.k₀
    · subst k
      by_cases hi : i.val/3 < n
      · apply from_agreement [i.val/3] (by simp) (by simpa using hi)
        intro xs ys h
        have hx := xs.property
        have hy := ys.property
        have he : xs.val[i.val/3]?.getD false = ys.val[i.val/3]?.getD false := by
          simpa [project] using h
        simp [bit, value, initList, List.getElem?_map, encoded_read, hx, hy, he]
      · apply from_agreement [] (by simp) (by simp)
        intro xs ys _
        have hx := xs.property
        have hy := ys.property
        simp [bit, value, initList, List.getElem?_map, encoded_read, hx, hy, hi]
    · apply from_agreement [] (by simp) (by simp)
      intro xs ys _
      simp [bit, value, initList, hk]

theorem init_local (tm : FinTM2) (cap n : ℕ) (input : Bool → tm.Γ tm.k₀) :
    ∀ i < width tm cap, ∃ ids : List ℕ, ids.length ≤ 1 ∧ (∀ j ∈ ids, j < n) ∧
      ∃ f : List Bool → Bool, ∀ xs, xs.length = n →
        (initializer tm cap input xs)[i]?.getD false = f (project ids xs) := by
  intro i hi
  let b := (index tm cap).symm ⟨i, hi⟩
  have hb : (index tm cap b).val = i := by simp [b]
  obtain ⟨ids, hsize, hvalid, f, hcorrect⟩ := initializer_at_coordinate tm cap n input b
  refine ⟨ids, hsize, hvalid, f, ?_⟩
  intro xs hx
  rw [← hb]
  exact (read_encode _ b).trans (hcorrect xs hx)

theorem output_local (tm : FinTM2) (cap : ℕ) (hcap : 0 < cap)
    (output : Bool → tm.Γ tm.k₁) (hinj : Function.Injective output) :
    ∃ read : List Bool → Bool,
      (∃ ids : List ℕ, ids.length ≤ 1 ∧ (∀ j ∈ ids, j < width tm cap) ∧
        ∃ f : List Bool → Bool, ∀ s, read s = f (project ids s)) ∧
      ∀ c : tm.Cfg, closed tm c → ∀ b : Bool, c.stk tm.k₁ = [output b] →
        read (encode tm cap c) = b := by
  classical
  by_cases htrue : output true ∈ alphabet tm tm.k₁
  · let bit : Coordinate tm cap := .inr (⟨0, hcap⟩, ⟨tm.k₁, some ⟨output true, htrue⟩⟩)
    let i := index tm cap bit
    refine ⟨fun s => s[i.val]?.getD false,
      ⟨[i.val], by simp, by simp, fun s => s.head?.getD false, by simp [project]⟩, ?_⟩
    intro c _ b hout
    change (encode tm cap c)[(index tm cap bit).val]?.getD false = b
    rw [read_encode c bit]
    cases b with
    | true => simp [bit, value, hout]
    | false =>
      have hne : output false ≠ output true := fun he => Bool.false_ne_true (hinj he)
      simp [bit, value, hout, hne]
  · refine ⟨fun _ => false, ⟨[], by simp, by simp, fun _ => false, by simp⟩, ?_⟩
    intro c hc b hout
    cases b with
    | false => rfl
    | true => exact (htrue (hc tm.k₁ _ (by simp [hout]))).elim

end OMA.GapInitBits

/- Boolean locality for the exact pinned polynomial-time stack machines. -/

namespace OMA.GapSimulationProof

open Turing ComplexityTheory BitstringEncoding GapFiniteAlphabet GapLocalExtension
open GapHaltingBridge OMA.PolyTimeLib OMA.GapConfigurationBits OMA.GapStackLocality OMA.GapInitBits

private def clipped (tm : FinTM2) (cap : ℕ) (c : tm.Cfg) : tm.Cfg :=
  ⟨c.l, c.var, fun k => (c.stk k).take cap⟩

private theorem clipped_bound (tm : FinTM2) (cap : ℕ) (c : tm.Cfg) (hc : closed tm c) :
    Bounded tm cap (clipped tm cap c) := by
  refine ⟨fun k a ha => hc k a (List.mem_of_mem_take ha), ?_⟩
  intro k
  simp [clipped]

private theorem clipped_eq {tm : FinTM2} {cap : ℕ} {c : tm.Cfg}
    (h : ∀ k, (c.stk k).length ≤ cap) : clipped tm cap c = c := by
  cases c
  simp [clipped, List.take_of_length_le, h]
  rfl

private theorem value_clipped {tm : FinTM2} {cap : ℕ} (c : tm.Cfg) (b : Coordinate tm cap) :
    value (clipped tm cap c) b = value c b := by
  classical
  rcases b with (l | v) | ⟨i, k, a⟩
  · rfl
  · rfl
  · simp [value, clipped, i.isLt]

private theorem closed_total {tm : FinTM2} {c : tm.Cfg} (hc : closed tm c) :
    closed tm (stepTotal tm c) := by
  unfold stepTotal
  cases h : tm.step c with
  | none => exact hc
  | some d => exact step_closed tm hc h

abbrev State (tm : FinTM2) (cap : ℕ) := {c : tm.Cfg // Bounded tm cap c}

def next (tm : FinTM2) (cap : ℕ) (c : State tm cap) : State tm cap :=
  ⟨clipped tm cap (stepTotal tm c.val), clipped_bound _ _ _ (closed_total c.property.1)⟩

private def sites (center D cap : ℕ) : List (Fin cap) :=
  (windowSites center D cap).pmap (fun i hi => ⟨i, hi⟩) (windowSites_mem_lt center D cap)

private theorem sites_cover {center D cap : ℕ} (i : Fin cap) (hi : InWindow center D i.val) :
    i ∈ sites center D cap := by
  have hm := inWindow_lt_capacity_mem_windowSites center D cap i.val hi i.isLt
  exact List.mem_pmap.mpr ⟨i.val, hm, rfl⟩

private theorem sites_length (center D cap : ℕ) : (sites center D cap).length ≤ 3*D+1 := by
  simpa [sites] using windowSites_length_le center D cap

private theorem next_iterate {tm : FinTM2} {cap T : ℕ} (c : State tm cap)
    (fits : ∀ m ≤ T, ∀ k, ((((stepTotal tm)^[m]) c.val).stk k).length ≤ cap) :
    ∀ m ≤ T, (((next tm cap)^[m]) c).val = ((stepTotal tm)^[m]) c.val := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have hc := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change clipped tm cap (stepTotal tm (((next tm cap)^[m]) c).val) = _
    rw [hc]
    apply clipped_eq
    simpa only [Function.iterate_succ_apply'] using fits (m+1) hm

set_option maxHeartbeats 800000 in
theorem locality_solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H1_R1.H1 := by
  intro L hL
  obtain ⟨tm, input, out, p, injective, run⟩ := polytime_machine L hL
  obtain ⟨D, localTM⟩ := finite_step_locality tm
  obtain ⟨A, d, majorant⟩ := time_and_capacity_majorant p (maxPushes tm)
  let k := controlWidth tm + (3*D+1)*symbolWidth tm + 1
  refine ⟨controlWidth tm + (symbolWidth tm+1)*A, d, k, ?_⟩
  intro n hn
  let t := p.eval (3*n)
  let cap := 3*n + maxPushes tm*t
  let w := width tm cap
  let enc (c : State tm cap) := encode tm cap c.val
  have hsize := majorant n
  have hcap : 0 < cap := by dsimp [cap]; omega
  have hwidth : w ≤ (controlWidth tm + (symbolWidth tm+1)*A)*(n+1)^d := by
    have hp : 1 ≤ (n+1)^d := one_le_pow₀ (by omega)
    have h := Nat.mul_le_mul_right (symbolWidth tm) hsize.2
    change cap*symbolWidth tm ≤ _ at h
    rw [show w = _ by exact width_formula tm cap]
    nlinarith [Nat.mul_le_mul_left (controlWidth tm) hp]
  have htime : t ≤ (controlWidth tm + (symbolWidth tm+1)*A)*(n+1)^d := by
    exact (majorant n).1.trans (Nat.mul_le_mul_right _ (by nlinarith))
  have hlen (s : State tm cap) : (enc s).length = w := length_encode _ _ _
  have localBool : ∀ i < w, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
      ∀ a b : State tm cap, project ids (enc a) = project ids (enc b) →
        (enc (next tm cap a))[i]?.getD false = (enc (next tm cap b))[i]?.getD false := by
    intro i hi
    let coord := (index tm cap).symm ⟨i, hi⟩
    have hidx : (index tm cap coord).val = i := by simp [coord]
    let cells := sites (center coord) D cap
    let ports := ids tm cells
    have hports : ports.length ≤ k := by
      have h := Nat.mul_le_mul_right (symbolWidth tm) (sites_length (center coord) D cap)
      simp only [ports, ids_length, k]
      change cells.length * symbolWidth tm ≤ _ at h
      omega
    refine ⟨ports, hports, ids_bounded tm cells, ?_⟩
    intro a b hab
    rw [← hidx]
    change (encode tm cap (clipped tm cap (stepTotal tm a.val)))[(index tm cap coord).val]?.getD false =
      (encode tm cap (clipped tm cap (stepTotal tm b.val)))[(index tm cap coord).val]?.getD false
    rw [read_encode _ coord, read_encode _ coord, value_clipped, value_clipped]
    exact local_transition localTM coord cells (fun i hi => sites_cover i hi) a.property b.property hab
  obtain ⟨step, hstepWidth, _, hstep, replay⟩ := bounded_step_extension w k enc (next tm cap) hlen localBool
  obtain ⟨output, hout, correctOut⟩ := output_local tm cap hcap out injective
  refine ⟨w, t, initializer tm cap input, step, output, hwidth, htime,
    fun xs _ => length_encode tm cap _, fun s _ => hstepWidth s, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨is, hs, hv, f, hf⟩ := init_local tm cap n input i hi
    exact ⟨is, hs.trans (by dsimp [k]; omega), hv, f, hf⟩
  · intro i hi
    obtain ⟨is, hs, hv, f, hf⟩ := hstep i hi
    exact ⟨is, hs, hv, f, fun s _ => hf s⟩
  · obtain ⟨is, hs, hv, f, hf⟩ := hout
    exact ⟨is, hs.trans (by dsimp [k]; omega), hv, f, fun s _ => hf s⟩
  · intro xs hx
    let start := initList tm ((bitEncode xs).map input)
    have ⟨done, fits⟩ := run xs
    rw [encoded_length, hx] at done fits
    change ((stepTotal tm)^[t] start).stk tm.k₁ = _ at done
    have hfit : ∀ j ≤ t, ∀ q, (((stepTotal tm)^[j] start).stk q).length ≤ cap := fits
    let c0 : State tm cap := ⟨start, init_closed tm _, fun q => by
      simpa only [Function.iterate_zero_apply] using hfit 0 (Nat.zero_le _) q⟩
    change output (step^[t] (enc c0)) = L xs
    rw [replay t c0]
    let cf := (next tm cap)^[t] c0
    have hc : cf.val = (stepTotal tm)^[t] start := next_iterate c0 hfit t le_rfl
    have hdone : cf.val.stk tm.k₁ = [out (L xs)] := hc ▸ done
    exact correctOut cf.val cf.property.1 (L xs) hdone

end OMA.GapSimulationProof

/-
# Shared circuit wiring from lookup and insertion

A lookup circuit reads a truth table followed by an address. An insertion
wires a single-output circuit into the inputs and outputs of a multi-output
circuit, keeping all previous outputs. Repeated insertion computes all
sample labels and then evaluates the succinct consistency circuit.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1

/-- The selector tree needs at most three binary gates per internal vertex. -/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ n : ℕ, 0 < n → ∃ c : Circuit, valid (2^n+n) c ∧ c.1.length ≤ 3*(2^n-1) ∧
    ∀ table addr : List Bool, table.length = 2^n → addr.length = n →
      run c (table ++ addr) = (table[addr.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false

/-- Insert a circuit with a static port list and retain all earlier outputs.
A left port selects an external input. A right port selects an earlier output. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let validMulti := fun (n : ℕ) (g : MultiCircuit) =>
    (∀ output ∈ g.2, output < n + g.1.length) ∧ ∀ i (hi : i < g.1.length),
      let gate := g.1[i]
      gate.2.1 < n+i ∧ gate.2.2 < n+i
  let runMulti := fun (g : MultiCircuit) (table : List Bool) =>
    let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    g.2.map (fun j => wires[j]?.getD false)
  ∀ n : ℕ, ∀ g : MultiCircuit, validMulti n g →
    ∀ (ports : List (ℕ ⊕ ℕ)) (v : Circuit), valid ports.length v →
      (∀ i, Sum.inl i ∈ ports → i < n) →
      (∀ i, Sum.inr i ∈ ports → i < g.2.length) →
      ∃ joined : MultiCircuit, validMulti n joined ∧
        joined.1.length ≤ g.1.length + v.1.length ∧ joined.2.length = g.2.length + 1 ∧
        ∀ table : List Bool, table.length = n →
          runMulti joined table = runMulti g table ++ [run v (ports.map (fun port =>
            match port with
            | .inl i => table[i]?.getD false
            | .inr i => (runMulti g table)[i]?.getD false))]

end OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1

/- A full binary selector tree with three B₂ gates per internal node. -/

namespace GapMuxProof

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
private abbrev Circuit := List Gate × ℕ

private def bit (w : List Bool) (i : ℕ) : Bool := w[i]?.getD false

private def advance (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (bit w g.2.1) (bit w g.2.2)]

private def eval (w : List Bool) (gs : List Gate) : List Bool := gs.foldl advance w

private def validGates (length : ℕ) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < length+i ∧ gs[i].2.2 < length+i

private def node (select left right first : ℕ) : List Gate :=
  [(fun s b => !s && b, select, left), (Bool.and, select, right), (Bool.or, first, first+1)]

private def tree : ℕ → ℕ → ℕ → ℕ → Circuit
  | 0, offset, _, _ => ([], offset)
  | n+1, offset, select, first =>
    let left := tree n offset (select+1) first
    let right := tree n (offset+2^n) (select+1) (first+left.1.length)
    let next := first+left.1.length+right.1.length
    (left.1 ++ right.1 ++ node select left.2 right.2 next, next+2)

private theorem bit_old (w extra : List Bool) (i : ℕ) (hi : i < w.length) :
    bit (w ++ extra) i = bit w i := by simp [bit, List.getElem?_append_left hi]

private theorem bit_last (w : List Bool) (b : Bool) : bit (w ++ [b]) w.length = b := by
  simp [bit]

private theorem length_eval (w : List Bool) (gs : List Gate) :
    (eval w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [eval]
  | cons g gs ih =>
    change (eval (advance w g) gs).length = _
    rw [ih]
    simp [advance]
    omega

private theorem bit_eval_old (w : List Bool) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
    bit (eval w gs) i = bit w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change bit (eval (advance w g) gs) i = bit w i
    have h : i < (advance w g).length := by simp [advance]; omega
    rw [ih (advance w g) h]
    exact bit_old _ _ _ hi

private theorem valid_append (length : ℕ) (gs hs : List Gate)
    (hg : validGates length gs) (hh : validGates (length+gs.length) hs) :
    validGates length (gs++hs) := by
  intro i hi
  by_cases h : i < gs.length
  · rw [List.getElem_append_left h]
    exact hg i h
  · have left : gs.length ≤ i := by omega
    rw [List.getElem_append_right left]
    have pos : i-gs.length < hs.length := by simp at hi; omega
    have h' := hh (i-gs.length) pos
    have he : length+gs.length+(i-gs.length) = length+i := by omega
    rw [he] at h'
    exact h'

private theorem size_tree (n offset select first : ℕ) :
    (tree n offset select first).1.length = 3*(2^n-1) := by
  induction n generalizing offset select first with
  | zero => rfl
  | succ n ih =>
    simp only [tree, node, List.length_append, List.length_cons, List.length_nil, ih, pow_succ]
    have h : 0 < (2 : ℕ)^n := by positivity
    omega

private theorem valid_node (select left right first : ℕ)
    (hs : select < first) (hl : left < first) (hr : right < first) :
    validGates first (node select left right first) := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i <;> simp [node] <;> omega

private theorem valid_tree (n offset select first : ℕ) (ht : offset+2^n ≤ first)
    (hs : select+n ≤ first) :
    validGates first (tree n offset select first).1 ∧
      (tree n offset select first).2 < first+(tree n offset select first).1.length := by
  induction n generalizing offset select first with
  | zero =>
    simp [tree, validGates]
    omega
  | succ n ih =>
    let l := tree n offset (select+1) first
    let r := tree n (offset+2^n) (select+1) (first+l.1.length)
    let next := first+l.1.length+r.1.length
    change validGates first (l.1++r.1++node select l.2 r.2 next) ∧ next+2 <
      first+(l.1++r.1++node select l.2 r.2 next).length
    rw [pow_succ] at ht
    have vl : validGates first l.1 ∧ l.2 < first+l.1.length := ih offset (select+1) first
      (by omega) (by omega)
    have vr : validGates (first+l.1.length) r.1 ∧ r.2 < next :=
      ih (offset+2^n) (select+1) (first+l.1.length) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · apply valid_append _ _ _ (valid_append _ _ _ vl.1 vr.1)
      simp only [List.length_append]
      rw [← Nat.add_assoc]
      change validGates next (node select l.2 r.2 next)
      apply valid_node <;> dsimp [next] at * <;> omega
    · simp [next, node]
      omega

private theorem eval_node (w : List Bool) (select left right : ℕ)
    (hs : select < w.length) (hr : right < w.length) :
    bit (eval w (node select left right w.length)) (w.length+2) =
      if bit w select then bit w right else bit w left := by
  let first := w ++ [!bit w select && bit w left]
  let second := first ++ [bit w select && bit w right]
  have hSelect : bit first select = bit w select := bit_old _ _ _ hs
  have hRight : bit first right = bit w right := bit_old _ _ _ hr
  have hFirstLen : first.length = w.length+1 := by simp [first]
  have hSecondLen : second.length = w.length+2 := by simp [second, hFirstLen]
  have hLeftOutput : bit second w.length = (!bit w select && bit w left) := by
    calc
      _ = bit first w.length := bit_old _ _ _ (by omega)
      _ = _ := bit_last _ _
  have hRightOutput : bit second (w.length+1) = (bit w select && bit w right) := by
    rw [← hFirstLen]
    exact bit_last _ _
  change bit ((first ++ [bit first select && bit first right]) ++
    [bit (first ++ [bit first select && bit first right]) w.length ||
      bit (first ++ [bit first select && bit first right]) (w.length+1)]) (w.length+2) = _
  rw [hSelect, hRight]
  change bit (second ++ [bit second w.length || bit second (w.length+1)]) (w.length+2) = _
  rw [← hSecondLen, bit_last, hLeftOutput, hRightOutput]
  cases bit w select <;> simp

private def index (a : List Bool) : ℕ :=
  a.foldl (fun j b => 2*j + cond b 1 0) 0

private theorem fold_index (a : List Bool) (k : ℕ) :
    a.foldl (fun j b => 2*j + cond b 1 0) k = 2^a.length*k + index a := by
  induction a generalizing k with
  | nil => simp [index]
  | cons b a ih =>
    simp only [List.foldl_cons, List.length_cons, index, Nat.mul_zero, Nat.zero_add]
    rw [ih, ih, pow_succ]
    ring

private theorem index_cons (b : Bool) (a : List Bool) :
    index (b::a) = 2^a.length * cond b 1 0 + index a := by
  simpa only [index, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using fold_index a (cond b 1 0)

private theorem index_lt (a : List Bool) : index a < 2^a.length := by
  induction a with
  | nil => decide
  | cons b a ih => cases b <;> simp [index_cons, pow_succ] <;> omega

private theorem eval_tree (a w : List Bool) (offset select : ℕ)
    (ht : offset+2^a.length ≤ w.length) (hs : select+a.length ≤ w.length)
    (address : ∀ i < a.length, bit w (select+i) = bit a i) :
    bit (eval w (tree a.length offset select w.length).1) (tree a.length offset select w.length).2 =
      bit w (offset+index a) := by
  induction a generalizing w offset select with
  | nil => simp [tree, eval, index]
  | cons b a ih =>
    let l := tree a.length offset (select+1) w.length
    let wL := eval w l.1
    let r := tree a.length (offset+2^a.length) (select+1) (w.length+l.1.length)
    let wR := eval wL r.1
    let next := w.length+l.1.length+r.1.length
    change bit (eval w (l.1++r.1++node select l.2 r.2 next)) (next+2) =
      bit w (offset+index (b::a))
    have hLlen : wL.length = w.length+l.1.length := length_eval _ _
    have hRlen : wR.length = next := by
      change (eval wL r.1).length = next
      rw [length_eval, hLlen]
    simp only [List.length_cons, pow_succ] at ht hs
    have hvL := (valid_tree a.length offset (select+1) w.length (by omega) (by omega)).2
    change l.2 < w.length+l.1.length at hvL
    have hvR := (valid_tree a.length (offset+2^a.length) (select+1)
      (w.length+l.1.length) (by omega) (by omega)).2
    change r.2 < next at hvR
    have firstBit : bit w select = b := by simpa [bit] using address 0 (by simp)
    have addrRest : ∀ i < a.length, bit w (select+1+i) = bit a i := by
      intro i hi
      have h := address (i+1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i, bit] using h
    have lEval : bit wL l.2 = bit w (offset+index a) :=
      ih w offset (select+1) (by omega) (by omega) addrRest
    have rEval : bit wR r.2 = bit wL (offset+2^a.length+index a) := by
      dsimp only [wR, r]
      rw [← hLlen]
      apply ih wL (offset+2^a.length) (select+1) (by omega) (by omega)
      intro i hi
      rw [bit_eval_old w l.1 _ (by omega)]
      exact addrRest i hi
    have rOld : bit wL (offset+2^a.length+index a) = bit w (offset+2^a.length+index a) :=
      bit_eval_old w l.1 _ (by have := index_lt a; omega)
    have selR : bit wR select = b := by
      rw [bit_eval_old wL r.1 _ (by omega), bit_eval_old w l.1 _ (by omega), firstBit]
    have leftR : bit wR l.2 = bit w (offset+index a) := by
      rw [bit_eval_old wL r.1 _ (by omega), lEval]
    have hEval : eval w (l.1++r.1++node select l.2 r.2 next) =
        eval wR (node select l.2 r.2 next) := by
      simp only [eval, List.foldl_append, wR, wL]
    rw [hEval, ← hRlen, eval_node wR select l.2 r.2 (by omega) (by omega),
      selR, leftR, rEval, rOld, index_cons]
    cases b <;> simp [Nat.add_assoc]

set_option maxHeartbeats 1200000 in
/-- The construction also covers zero address bits, with zero gates. -/
theorem all_widths (n : ℕ) :
    ∃ c : Circuit, c.2 < 2^n+n+c.1.length ∧ validGates (2^n+n) c.1 ∧
      c.1.length ≤ 3*(2^n-1) ∧
      ∀ table addr : List Bool, table.length = 2^n → addr.length = n →
        bit (eval (table++addr) c.1) c.2 = bit table (index addr) := by
  let c := tree n 0 (2^n) (2^n+n)
  have v := valid_tree n 0 (2^n) (2^n+n) (by omega) (by omega)
  refine ⟨c, v.2, v.1, (size_tree n 0 _ _).le, ?_⟩
  intro table addr hTable hAddr
  have hLen : (table++addr).length = 2^n+n := by simp [hTable, hAddr]
  have hAddress (i : ℕ) (hi : i < addr.length) :
      bit (table++addr) (2^n+i) = bit addr i := by
    simp [bit, List.getElem?_append_right (by omega : table.length ≤ 2^n+i), hTable]
  have result := eval_tree addr (table++addr) 0 (2^n) (by rw [hAddr, hLen]; omega)
    (by omega) hAddress
  rw [hAddr,hLen] at result
  change bit (eval (table++addr) c.1) c.2 = _ at result
  rw [Nat.zero_add, bit_old _ _ _ (by have h := index_lt addr; rwa [hAddr, ← hTable] at h)] at result
  exact result

end GapMuxProof

theorem GapMuxProof.lookup : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H1 := by
  intro n _
  obtain ⟨c,hOut,hValid,hSize,hRun⟩ := GapMuxProof.all_widths n
  exact ⟨c,⟨hOut,hValid⟩,hSize,hRun⟩

/- Local circuit-insertion lemmas. -/

namespace GapInsertion

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

def evalGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

def rename (f : ℕ → ℕ) (g : Gate) : Gate :=
  (g.1, f g.2.1, f g.2.2)

theorem evalGate_length (w : List Bool) (g : Gate) :
    (evalGate w g).length = w.length + 1 := by simp [evalGate]

theorem evalGate_preserves (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (evalGate w g)[i]?.getD false = w[i]?.getD false := by
  simp [evalGate, List.getElem?_append_left hi]

theorem evalGate_last (w : List Bool) (g : Gate) :
    (evalGate w g)[w.length]?.getD false =
      g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false) := by
  simp [evalGate]

theorem evalFold_length (gates : List Gate) (w : List Bool) :
    (gates.foldl evalGate w).length = w.length + gates.length := by
  induction gates generalizing w with
  | nil => simp
  | cons gate rest ih => simp only [List.foldl_cons, ih, evalGate_length, List.length_cons]; omega

/-- A relabeled gate preserves all existing wires and computes the same new bit,
provided its two input ports were already related. -/
theorem evalGate_rename (a b : List Bool) (g : Gate) (f : ℕ → ℕ)
    (h : ∀ i < b.length, f i < a.length ∧ a[f i]?.getD false = b[i]?.getD false)
    (hleft : g.2.1 < b.length) (hright : g.2.2 < b.length)
    (hnext : f b.length = a.length) :
    ∀ i < (evalGate b g).length,
      f i < (evalGate a (rename f g)).length ∧
        (evalGate a (rename f g))[f i]?.getD false = (evalGate b g)[i]?.getD false := by
  intro i hi
  rw [evalGate_length] at hi
  by_cases old : i < b.length
  · obtain ⟨bound, eq⟩ := h i old
    refine ⟨by rw [evalGate_length]; omega, ?_⟩
    rw [evalGate_preserves _ _ _ bound, evalGate_preserves _ _ _ old, eq]
  · have last : i = b.length := by omega
    subst i
    rw [hnext, evalGate_length, evalGate_last, evalGate_last]
    refine ⟨by omega, ?_⟩
    simp only [rename]
    rw [(h _ hleft).2, (h _ hright).2]

/-- The invariant is propagated through every gate in a topological list. -/
theorem evalFold_rename (gates : List Gate) (a b : List Bool) (f : ℕ → ℕ)
    (m base : ℕ) (hbase : b.length ≥ m) (hwidth : a.length = base + (b.length-m))
    (haf : ∀ i, m ≤ i → f i = base + (i-m))
    (hrel : ∀ i < b.length, f i < a.length ∧ a[f i]?.getD false = b[i]?.getD false)
    (hgate : ∀ j (hj : j < gates.length),
      let g := gates[j]; g.2.1 < b.length+j ∧ g.2.2 < b.length+j) :
    ∀ i < (gates.foldl evalGate b).length,
      f i < ((gates.map (rename f)).foldl evalGate a).length ∧
      ((gates.map (rename f)).foldl evalGate a)[f i]?.getD false =
        (gates.foldl evalGate b)[i]?.getD false := by
  induction gates generalizing a b with
  | nil => simpa using hrel
  | cons gate rest ih =>
    have first := hgate 0 (by simp)
    have hl : gate.2.1 < b.length := by simpa using first.1
    have hr : gate.2.2 < b.length := by simpa using first.2
    have next : f b.length = a.length := (haf b.length hbase).trans hwidth.symm
    have newrel := evalGate_rename a b gate f hrel hl hr next
    have newbase : m ≤ (evalGate b gate).length := by rw [evalGate_length]; omega
    have newwidth : (evalGate a (rename f gate)).length =
        base + ((evalGate b gate).length-m) := by
      simp only [evalGate_length]; omega
    have restgate : ∀ j (hj : j < rest.length),
        let g := rest[j]; g.2.1 < (evalGate b gate).length+j ∧
          g.2.2 < (evalGate b gate).length+j := by
      intro j hj
      have hg := hgate (j+1) (by simp; omega)
      simpa [evalGate_length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hg
    simpa only [List.map_cons, List.foldl_cons] using
      ih (evalGate a (rename f gate)) (evalGate b gate) newbase newwidth newrel restgate

theorem rename_index_bound (m base s i : ℕ) (f : ℕ → ℕ)
    (ports : ∀ i < m, f i < base)
    (internal : ∀ i, m ≤ i → f i = base + (i-m))
    (hi : i < m+s) : f i < base+s := by
  by_cases h : i < m
  · have := ports i h; omega
  · rw [internal i (by omega)]; omega

theorem rename_gates_valid (gates : List Gate) (m base : ℕ) (f : ℕ → ℕ)
    (ports : ∀ i < m, f i < base)
    (internal : ∀ i, m ≤ i → f i = base + (i-m))
    (valid : ∀ i (hi : i < gates.length),
      let g := gates[i]; g.2.1 < m+i ∧ g.2.2 < m+i) :
    ∀ i (hi : i < (gates.map (rename f)).length),
      let g := (gates.map (rename f))[i]
      g.2.1 < base+i ∧ g.2.2 < base+i := by
  intro i hi
  have hg := valid i (by simpa using hi)
  simp only [List.getElem_map, rename]
  exact ⟨rename_index_bound m base i _ f ports internal hg.1,
    rename_index_bound m base i _ f ports internal hg.2⟩

theorem fold_preserves (gates : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gates.foldl evalGate w)[i]?.getD false = w[i]?.getD false := by
  induction gates generalizing w with
  | nil => rfl
  | cons gate rest ih =>
    rw [List.foldl_cons, ih (evalGate w gate) (by simp [evalGate_length]; omega),
      evalGate_preserves _ _ _ hi]

theorem solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H2
  dsimp only
  intro n g hg ports v hv left right
  let m := ports.length
  let base := n + g.1.length
  let f : ℕ → ℕ := fun i => if i < m then
    match ports[i]? with
    | some (.inl j) => j
    | some (.inr j) => (g.2[j]?).getD 0
    | none => 0
    else base + (i-m)
  have internal : ∀ i, m ≤ i → f i = base+(i-m) := by
    intro i hi; simp [f, Nat.not_lt.mpr hi]
  have portbound : ∀ i < m, f i < base := by
    intro i hi
    have hp : i < ports.length := hi
    have hm : ports[i] ∈ ports := List.getElem_mem _
    cases hpv : ports[i] with
    | inl j =>
      have h := left j (hpv ▸ hm)
      simp only [f, hi, ↓reduceIte, List.getElem?_eq_getElem hp, hpv]
      dsimp [base]; omega
    | inr j =>
      have h := right j (hpv ▸ hm)
      have hm' : g.2[j] ∈ g.2 := List.getElem_mem _
      have ho := hg.1 _ hm'
      simp only [f, hi, ↓reduceIte, List.getElem?_eq_getElem hp, hpv, Option.getD_some,
        List.getElem?_eq_getElem h]
      exact ho
  let gates := v.1.map (rename f)
  let joined := (g.1 ++ gates, g.2 ++ [f v.2])
  have vgate := hv.2
  have vren := rename_gates_valid v.1 m base f portbound internal vgate
  have outBound : f v.2 < base+v.1.length :=
    rename_index_bound m base v.1.length v.2 f portbound internal hv.1
  refine ⟨joined, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i hi
      simp only [joined, List.mem_append, List.mem_singleton] at hi
      rcases hi with old | rfl
      · have := hg.1 i old
        simp only [joined, List.length_append, gates, List.length_map]
        omega
      · simp only [joined, List.length_append, gates, List.length_map]
        dsimp [base] at outBound
        omega
    · intro i hi
      simp only [joined, List.length_append] at hi
      by_cases h : i < g.1.length
      · have hold := hg.2 i h
        simp only [joined, List.getElem_append_left h]
        exact hold
      · have index : i-g.1.length < gates.length := by omega
        have hv' := vren (i-g.1.length) (by simpa [gates] using index)
        simp only [joined, List.getElem_append_right (Nat.le_of_not_gt h)]
        dsimp [gates] at *
        dsimp [base] at hv'
        have heq : g.1.length + (i-g.1.length) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h)
        omega
  · simp [joined, gates]
  · simp [joined]
  · intro table htable
    let old := g.1.foldl evalGate table
    let values := ports.map (fun port => match port with
      | .inl i => table[i]?.getD false
      | .inr i => (g.2.map fun j => old[j]?.getD false)[i]?.getD false)
    have oldlen : old.length = base := by simp [old, evalFold_length, htable, base]
    have valuelen : values.length = m := by simp [values, m]
    have portrel : ∀ i < values.length,
        f i < old.length ∧ old[f i]?.getD false = values[i]?.getD false := by
      intro i hi
      have hp : i < ports.length := by simpa [valuelen, m] using hi
      have hm : ports[i] ∈ ports := List.getElem_mem _
      refine ⟨by rw [oldlen]; exact portbound i hp, ?_⟩
      cases hpv : ports[i] with
      | inl j =>
        have hj := left j (hpv ▸ hm)
        have hold : old[j]?.getD false = table[j]?.getD false :=
          fold_preserves g.1 table j (by omega)
        simp [f, m, hp, hpv, values, old, hold]
      | inr j =>
        have hj := right j (hpv ▸ hm)
        simp [f, m, hp, hpv, values, hj]
    have rel := evalFold_rename v.1 old values f m base (by simp [valuelen])
      (by simp [oldlen, valuelen]) internal portrel (by simpa [valuelen] using vgate)
    have outputRel := (rel v.2 (by rw [evalFold_length, valuelen]; exact hv.1)).2
    have old_preserve (i : ℕ) (hi : i ∈ g.2) :
        (gates.foldl evalGate old)[i]?.getD false = old[i]?.getD false :=
      fold_preserves gates old i (by rw [oldlen]; exact hg.1 i hi)
    simp only [joined, List.foldl_append, List.map_append, List.map_singleton]
    change g.2.map (fun j => (gates.foldl evalGate old)[j]?.getD false) ++
      [(gates.foldl evalGate old)[f v.2]?.getD false] = _
    have eqOld : g.2.map (fun j => (gates.foldl evalGate old)[j]?.getD false) =
        g.2.map (fun j => old[j]?.getD false) := by
      apply List.map_congr_left
      intro i hi
      exact old_preserve i hi
    rw [eqOld]
    congr 1
    exact congrArg (fun x : Bool => [x]) outputRel

end GapInsertion

/- Compile bounded-arity Boolean functions by wiring constants into a lookup circuit. -/

namespace OMA.GapLocalCompiler

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Circuit := List Gate × ℕ
abbrev MultiCircuit := List Gate × List ℕ
abbrev Port := ℕ ⊕ ℕ

def gatesValid (n : ℕ) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length),
    let g := gates[i]
    g.2.1 < n+i ∧ g.2.2 < n+i

def valid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n + c.1.length ∧ gatesValid n c.1

def validMulti (n : ℕ) (g : MultiCircuit) : Prop :=
  (∀ output ∈ g.2, output < n + g.1.length) ∧ gatesValid n g.1

def runGates (gates : List Gate) (x : List Bool) : List Bool :=
  gates.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

def run (c : Circuit) (x : List Bool) : Bool :=
  (runGates c.1 x)[c.2]?.getD false

def runMulti (g : MultiCircuit) (x : List Bool) : List Bool :=
  g.2.map (fun i => (runGates g.1 x)[i]?.getD false)

def readPort (x y : List Bool) : Port → Bool
  | .inl i => x[i]?.getD false
  | .inr i => y[i]?.getD false

def validPorts (n outputs : ℕ) (ports : List Port) : Prop :=
  (∀ i, Sum.inl i ∈ ports → i < n) ∧ (∀ i, Sum.inr i ∈ ports → i < outputs)

def rank (bits : List Bool) : ℕ := bits.foldl (fun j bit => 2*j + cond bit 1 0) 0

private theorem rank_snoc (bits : List Bool) (bit : Bool) :
    rank (bits ++ [bit]) = 2 * rank bits + cond bit 1 0 := by
  simp [rank, List.foldl_append]

theorem rank_lt (bits : List Bool) : rank bits < 2^bits.length := by
  induction bits using List.reverseRecOn with
  | nil => decide
  | append_singleton bits bit ih =>
    rw [rank_snoc, List.length_append, List.length_singleton, pow_succ]
    cases bit <;> simp <;> omega

theorem rank_inj {a b : List Bool} (hlen : a.length = b.length)
    (hrank : rank a = rank b) : a = b := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton a bit ih =>
    induction b using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton b bit' _ =>
      have hlen' : a.length = b.length := by simpa using hlen
      rw [rank_snoc, rank_snoc] at hrank
      have h : rank a = rank b ∧ bit = bit' := by
        cases bit <;> cases bit' <;> simp at hrank ⊢ <;> omega
      rw [ih hlen' h.1, h.2]

theorem truthTable (k : ℕ) (f : List Bool → Bool) :
    ∃ table : List Bool, table.length = 2^k ∧
      ∀ bits, bits.length = k → table[rank bits]?.getD false = f bits := by
  classical
  let lookup (i : Fin (2^k)) : Bool :=
    if h : ∃ bits : List Bool, bits.length = k ∧ rank bits = i.val then
      f (Classical.choose h)
    else false
  refine ⟨List.ofFn lookup, by simp, ?_⟩
  intro bits hlen
  have hlt : rank bits < 2^k := hlen ▸ rank_lt bits
  have h : ∃ xs : List Bool, xs.length = k ∧ rank xs = rank bits := ⟨bits, hlen, rfl⟩
  have ht : rank bits < (List.ofFn lookup).length := by simpa using hlt
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_ofFn]
  change (if h : ∃ xs : List Bool, xs.length = k ∧ rank xs = rank bits then
    f (Classical.choose h) else false) = f bits
  rw [dif_pos h]
  exact congrArg f (rank_inj ((Classical.choose_spec h).1.trans hlen.symm)
    (Classical.choose_spec h).2)

open OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1 (H1 H2)

theorem appendCircuit (insert : H2) {n : ℕ} {g : MultiCircuit} (hg : validMulti n g)
    {ports : List Port} (hp : validPorts n g.2.length ports)
    {v : Circuit} (hv : valid ports.length v) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + v.1.length ∧ joined.2.length = g.2.length + 1 ∧
      ∀ x : List Bool, x.length = n →
        runMulti joined x = runMulti g x ++ [run v (ports.map (readPort x (runMulti g x)))] := by
  exact insert n g hg ports v hv hp.1 hp.2

theorem appendBooleanFunction (lookup : H1) (insert : H2)
    {n : ℕ} {g : MultiCircuit} (hg : validMulti n g) (hslots : 2 ≤ g.2.length)
    (hconstants : ∀ x, x.length = n → (runMulti g x)[0]?.getD false = false ∧
      (runMulti g x)[1]?.getD false = true)
    {args : List Port} (hargs : validPorts n g.2.length args) (f : List Bool → Bool) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + 3*(2^(args.length+1)-1) ∧
      joined.2.length = g.2.length + 1 ∧
      ∀ x : List Bool, x.length = n →
        runMulti joined x = runMulti g x ++ [f (args.map (readPort x (runMulti g x)))] := by
  have hlookup : ∀ k : ℕ, 0 < k → ∃ v : Circuit, valid (2^k+k) v ∧
      v.1.length ≤ 3*(2^k-1) ∧
      ∀ table addr : List Bool, table.length = 2^k → addr.length = k →
        run v (table ++ addr) = table[rank addr]?.getD false := lookup
  let k := args.length + 1
  obtain ⟨v, hv, hvsize, hvresult⟩ := hlookup k (by dsimp [k]; omega)
  obtain ⟨table, tableLength, tableResult⟩ := truthTable k (fun bits => f bits.tail)
  let constPort : Bool → Port := fun b => .inr (cond b 1 0)
  let ports := table.map constPort ++ Sum.inr 0 :: args
  have pLen : ports.length = 2^k+k := by simp [ports, tableLength, k]
  have vp : validPorts n g.2.length ports := by
    constructor
    · intro i hi
      simp only [ports, List.mem_append, List.mem_map, List.mem_cons] at hi
      rcases hi with ⟨b, _, hb⟩ | hb | h
      · simp [constPort] at hb
      · cases hb
      · exact hargs.1 i h
    · intro i hi
      simp only [ports, List.mem_append, List.mem_map, List.mem_cons] at hi
      rcases hi with ⟨b, _, hb⟩ | hb | h
      · cases b <;> simp [constPort] at hb <;> omega
      · cases hb; omega
      · exact hargs.2 i h
  obtain ⟨joined, hj, hjSize, hjSlots, hjResult⟩ :=
    appendCircuit insert hg vp (pLen.symm ▸ hv)
  refine ⟨joined, hj, hjSize.trans (Nat.add_le_add_left hvsize _), hjSlots, ?_⟩
  intro x hx
  have hc := hconstants x hx
  have data : (table.map constPort).map (readPort x (runMulti g x)) = table := by
    calc
      _ = table.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro b _
        cases b <;> simp [constPort, readPort, hc.1, hc.2]
      _ = table := List.map_id table
  let addr := false :: args.map (readPort x (runMulti g x))
  have haddr : addr.length = k := by simp [addr, k]
  have hports : ports.map (readPort x (runMulti g x)) = table ++ addr := by
    simp [ports, data, addr, readPort, hc.1]
  rw [hjResult x hx, hports, hvresult table addr tableLength haddr, tableResult addr haddr]
  rfl

theorem length_runMulti (g : MultiCircuit) (x : List Bool) :
    (runMulti g x).length = g.2.length := by simp [runMulti]

private theorem readPort_append {n o : ℕ} {ports : List Port} (hp : validPorts n o ports)
    {x old extra : List Bool} (hold : old.length = o) :
    ports.map (readPort x (old ++ extra)) = ports.map (readPort x old) := by
  apply List.map_congr_left
  intro p hp'
  cases p with
  | inl _ => rfl
  | inr j =>
    change (old ++ extra)[j]?.getD false = old[j]?.getD false
    rw [List.getElem?_append_left (by rw [hold]; exact hp.2 j hp')]

abbrev Spec := List Port × (List Bool → Bool)

theorem appendBatch (lookup : H1) (insert : H2) (n k : ℕ) (specs : List Spec)
    (g : MultiCircuit) (hg : validMulti n g) (hslots : 2 ≤ g.2.length)
    (hconstants : ∀ x, x.length = n → (runMulti g x)[0]?.getD false = false ∧
      (runMulti g x)[1]?.getD false = true)
    (hspecs : ∀ spec ∈ specs, spec.1.length ≤ k ∧ validPorts n g.2.length spec.1) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + specs.length * (3*(2^(k+1)-1)) ∧
      joined.2.length = g.2.length + specs.length ∧
      ∀ x : List Bool, x.length = n → runMulti joined x = runMulti g x ++
        specs.map (fun spec => spec.2 (spec.1.map (readPort x (runMulti g x)))) := by
  induction specs generalizing g with
  | nil => exact ⟨g, hg, by simp, by simp, by simp⟩
  | cons spec specs ih =>
    obtain ⟨headArity, headPorts⟩ := hspecs spec (by simp)
    obtain ⟨mid, hv, hsize, hout, heval⟩ :=
      appendBooleanFunction lookup insert hg hslots hconstants headPorts spec.2
    have hmidSlots : 2 ≤ mid.2.length := by omega
    have hmidConstants : ∀ x, x.length = n → (runMulti mid x)[0]?.getD false = false ∧
        (runMulti mid x)[1]?.getD false = true := by
      intro x hx
      have hlen := length_runMulti g x
      rw [heval x hx, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hconstants x hx
    have tailSpecs : ∀ s ∈ specs, s.1.length ≤ k ∧ validPorts n mid.2.length s.1 := by
      intro s hs
      obtain ⟨hcost, hin, hout'⟩ := hspecs s (List.mem_cons_of_mem _ hs)
      exact ⟨hcost, hin, fun i hi => by have := hout' i hi; omega⟩
    obtain ⟨out, hvalid, hgate, houtput, hrun⟩ := ih mid hv hmidSlots hmidConstants tailSpecs
    refine ⟨out, hvalid, ?_, by simp; omega, ?_⟩
    · have hcost : 3*(2^(spec.1.length+1)-1) ≤ 3*(2^(k+1)-1) := by
        have hpow : 2^(spec.1.length+1) ≤ 2^(k+1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · intro x hx
      rw [hrun x hx, heval x hx]
      have hmap : specs.map (fun s => s.2 (s.1.map (readPort x
          (runMulti g x ++ [spec.2 (spec.1.map (readPort x (runMulti g x)))])))) =
          specs.map (fun s => s.2 (s.1.map (readPort x (runMulti g x)))) := by
        apply List.map_congr_left
        intro s hs
        rw [readPort_append (hspecs s (List.mem_cons_of_mem _ hs)).2 (length_runMulti g x)]
      rw [hmap, List.map_cons, List.append_assoc, List.singleton_append]

end OMA.GapLocalCompiler

/- Unroll bounded-arity local Boolean transitions into a backward gate list. -/

namespace OMA.GapUnrollProof

open OMA.GapLocalCompiler
open OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1 (H1 H2)

private theorem length_runGates (gates : List Gate) (x : List Bool) :
    (runGates gates x).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp [runGates]
  | cons g gs ih =>
    unfold runGates
    rw [List.foldl_cons, ← runGates, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private def initial (n : ℕ) : MultiCircuit :=
  ([(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)], [n, n+1])

private theorem initial_valid {n : ℕ} (hn : 0 < n) : validMulti n (initial n) := by
  constructor
  · intro i hi
    simp [initial] at hi ⊢
    rcases hi with rfl | rfl <;> omega
  · intro i hi
    have h : i < 2 := by simpa [initial] using hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · simpa [initial] using hn
    · simp [initial]

private theorem initial_eval {n : ℕ} {x : List Bool} (hx : x.length = n) :
    runMulti (initial n) x = [false, true] := by
  subst n
  simp [runMulti, runGates, initial, List.getElem?_append]

private def KeepsConstants (n : ℕ) (g : MultiCircuit) : Prop :=
  2 ≤ g.2.length ∧ ∀ x, x.length = n →
    (runMulti g x)[0]?.getD false = false ∧ (runMulti g x)[1]?.getD false = true

private theorem constants_extend {n : ℕ} {g joined : MultiCircuit} {w : ℕ}
    (hc : KeepsConstants n g) (hslots : joined.2.length = g.2.length + w)
    {values : List Bool → List Bool}
    (heval : ∀ x, x.length = n → runMulti joined x = runMulti g x ++ values x) :
    KeepsConstants n joined := by
  refine ⟨by have := hc.1; omega, ?_⟩
  intro x hx
  have hlen := length_runMulti g x
  have := hc.1
  rw [heval x hx, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  exact hc.2 x hx

private theorem appendLayer (lookup : H1) (insert : H2)
    {n wPrev wNext k : ℕ} {g : MultiCircuit} (hg : validMulti n g) (hc : KeepsConstants n g)
    (prev next : List Bool → List Bool) (wire : ℕ → Port)
    (hprev : ∀ x, x.length = n → (prev x).length = wPrev)
    (hnext : ∀ s, s.length = wPrev → (next s).length = wNext)
    (hwire : ∀ j < wPrev,
      (∀ i, wire j = .inl i → i < n) ∧ (∀ i, wire j = .inr i → i < g.2.length))
    (hread : ∀ x, x.length = n → ∀ j < wPrev,
      readPort x (runMulti g x) (wire j) = (prev x)[j]?.getD false)
    (hlocal : ∀ i < wNext, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < wPrev) ∧
      ∃ f : List Bool → Bool, ∀ s, s.length = wPrev →
        (next s)[i]?.getD false = f (ids.map (fun j => s[j]?.getD false))) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + wNext * (3*(2^(k+1)-1)) ∧
      joined.2.length = g.2.length + wNext ∧ ∀ x, x.length = n →
        runMulti joined x = runMulti g x ++ next (prev x) := by
  classical
  choose ids hArity hIDs f hIDRun using fun i : Fin wNext => hlocal i i.isLt
  let spec (i : Fin wNext) : Spec := ((ids i).map wire, f i)
  let specs := List.ofFn spec
  have hspecs : ∀ s ∈ specs, s.1.length ≤ k ∧ validPorts n g.2.length s.1 := by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    refine ⟨by simpa [spec] using hArity i, ?_, ?_⟩
    · intro j hj
      obtain ⟨a, ha, hw⟩ := List.mem_map.mp hj
      exact (hwire a (hIDs i a ha)).1 j hw
    · intro j hj
      obtain ⟨a, ha, hw⟩ := List.mem_map.mp hj
      exact (hwire a (hIDs i a ha)).2 j hw
  obtain ⟨joined, hv, hsize, hslots, heval⟩ := appendBatch lookup insert n k specs g hg hc.1 hc.2 hspecs
  refine ⟨joined, hv, by simpa [specs] using hsize, by simpa [specs] using hslots, ?_⟩
  intro x hx
  rw [heval x hx]
  congr 1
  apply List.ext_getElem
  · simp [specs, hnext _ (hprev x hx)]
  · intro i hi hj
    let ii : Fin wNext := ⟨i, by simpa [specs] using hi⟩
    have hr : ((ids ii).map wire).map (readPort x (runMulti g x)) =
        (ids ii).map (fun j => (prev x)[j]?.getD false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj'
      exact hread x hx j (hIDs ii j hj')
    simpa [specs, spec, ii, hr, List.getElem?_eq_getElem hj] using
      (hIDRun ii (prev x) (hprev x hx)).symm

private theorem suffix_read {w : ℕ} {g : MultiCircuit} {x state pre : List Bool}
    (hstate : state.length = w) (heval : runMulti g x = pre ++ state) (j : ℕ) :
    readPort x (runMulti g x) (.inr (g.2.length - w + j)) = state[j]?.getD false := by
  have hlen := length_runMulti g x
  rw [heval, List.length_append, hstate] at hlen
  have hoff : g.2.length - w = pre.length := by omega
  simp only [readPort, heval, hoff]
  rw [List.getElem?_append_right (by omega)]
  congr 2
  omega

set_option maxHeartbeats 800000 in
theorem unroll (lookup : H1) (insert : H2) : OMA.R_ComplexityTheory_P_ne_NP_R3_H1_R1.H2 := by
  intro n w t k hn init step output hInit hStep hLocalInit hLocalStep hLocalOut
  let B := 3*(2^(k+1)-1)
  let state (r : ℕ) (x : List Bool) := step^[r] (init x)
  have next_state (r : ℕ) (x : List Bool) : state (r+1) x = step (state r x) := by
    simp [state, Function.iterate_succ_apply']
  have len_state (r : ℕ) (x : List Bool) (hx : x.length = n) : (state r x).length = w := by
    induction r with
    | zero => exact hInit x hx
    | succ r ih => rw [next_state]; exact hStep _ ih
  have hc0 : KeepsConstants n (initial n) := by
    refine ⟨by simp [initial], ?_⟩
    intro x hx
    simp [initial_eval hx]
  have build (r : ℕ) : ∃ g : MultiCircuit, validMulti n g ∧ KeepsConstants n g ∧
      g.1.length ≤ 2+((r+1)*w)*B ∧ g.2.length = 2+(r+1)*w ∧
      ∀ x, x.length = n → ∃ pre, runMulti g x = pre ++ state r x := by
    induction r with
    | zero =>
      obtain ⟨g, hv, hsize, hslots, heval⟩ := appendLayer lookup insert (initial_valid hn) hc0
        id init Sum.inl (fun _ hx => hx) hInit
        (fun j hj => ⟨fun _ h => by cases h; exact hj, fun _ h => by cases h⟩)
        (fun _ _ _ _ => rfl) hLocalInit
      exact ⟨g, hv, constants_extend hc0 hslots heval, by simpa [initial, B] using hsize,
        by simpa [initial] using hslots, fun x hx => ⟨runMulti (initial n) x, heval x hx⟩⟩
    | succ r ih =>
      obtain ⟨g, hv, hconst, hsize, hslots, heval⟩ := ih
      have hw : w ≤ g.2.length := by rw [hslots, Nat.add_mul]; omega
      let wire : ℕ → Port := fun j => .inr (g.2.length - w + j)
      have bounds : ∀ j < w,
          (∀ i, wire j = .inl i → i < n) ∧ (∀ i, wire j = .inr i → i < g.2.length) := by
        intro j hj
        constructor
        · intro _ h
          cases h
        · intro i h
          have he : g.2.length - w + j = i := Sum.inr.inj h
          omega
      have read : ∀ x, x.length = n → ∀ j < w,
          readPort x (runMulti g x) (wire j) = (state r x)[j]?.getD false := by
        intro x hx j _
        obtain ⟨pre, hpre⟩ := heval x hx
        exact suffix_read (len_state r x hx) hpre j
      obtain ⟨g', hv', hsize', hslots', heval'⟩ := appendLayer lookup insert hv hconst (state r) step
        wire (len_state r) hStep bounds read hLocalStep
      refine ⟨g', hv', constants_extend hconst hslots' heval', ?_, ?_, ?_⟩
      · rw [Nat.add_mul (r+1) 1, Nat.add_mul, Nat.one_mul]
        rw [← Nat.add_assoc]
        exact hsize'.trans (Nat.add_le_add_right hsize _)
      · rw [hslots', hslots, Nat.add_mul (r+1) 1, Nat.one_mul, Nat.add_assoc]
      · intro x hx
        exact ⟨runMulti g x, by rw [heval' x hx, next_state]⟩
  obtain ⟨g, hv, hc, hsize, hslots, heval⟩ := build t
  have hw : w ≤ g.2.length := by rw [hslots, Nat.add_mul]; omega
  let wire : ℕ → Port := fun j => .inr (g.2.length - w + j)
  have bounds : ∀ j < w,
      (∀ i, wire j = .inl i → i < n) ∧ (∀ i, wire j = .inr i → i < g.2.length) := by
    intro j hj
    constructor
    · intro _ h
      cases h
    · intro i h
      have he : g.2.length - w + j = i := Sum.inr.inj h
      omega
  have read : ∀ x, x.length = n → ∀ j < w,
      readPort x (runMulti g x) (wire j) = (state t x)[j]?.getD false := by
    intro x hx j _
    obtain ⟨pre, hpre⟩ := heval x hx
    exact suffix_read (len_state t x hx) hpre j
  have hOne : ∀ i < 1, ∃ ids : List ℕ, ids.length ≤ k ∧ (∀ j ∈ ids, j < w) ∧
      ∃ f : List Bool → Bool, ∀ s, s.length = w →
        ([output s] : List Bool)[i]?.getD false = f (ids.map (fun j => s[j]?.getD false)) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using hLocalOut
  obtain ⟨final, hf, hfSize, hfSlots, hfEval⟩ := appendLayer lookup insert (wNext := 1) hv hc (state t)
    (fun s => [output s]) wire (len_state t) (fun _ _ => rfl) bounds read hOne
  have ho : g.2.length < final.2.length := by rw [hfSlots]; omega
  let c : Circuit := (final.1, final.2[g.2.length])
  have hvc : valid n c := ⟨hf.1 c.2 (List.getElem_mem ho), hf.2⟩
  change ∃ c : Circuit, valid n c ∧ c.1.length ≤ 10*(n+w+1)*(t+1)*(2^(k+1)+1) ∧
    ∀ x, x.length = n → run c x = output (state t x)
  refine ⟨c, hvc, ?_, ?_⟩
  · let M := (n+w+1)*(t+1)
    let p := 2^(k+1)
    have hwm : (t+1)*w+1 ≤ M := by
      dsimp [M]
      nlinarith
    have hm : 1 ≤ M := by omega
    have hb : B ≤ 3*p := by dsimp [B, p]; omega
    change final.1.length ≤ 10*(n+w+1)*(t+1)*(p+1)
    calc
      final.1.length ≤ 2+((t+1)*w+1)*B := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
        have hz : final.1.length ≤ g.1.length + B := by simpa [B] using hfSize
        exact hz.trans (Nat.add_le_add_right hsize _)
      _ ≤ 2+M*(3*p) := Nat.add_le_add_left (Nat.mul_le_mul hwm hb) _
      _ ≤ M*2+M*(3*p) := Nat.add_le_add_right (by omega) _
      _ = M*(2+3*p) := by ring
      _ ≤ M*(10*(p+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by dsimp [M]; ring
  · intro x hx
    have hs := congrArg (fun (bits : List Bool) => bits[g.2.length]?.getD false) (hfEval x hx)
    have hlen := length_runMulti g x
    have hright : (runMulti g x ++ [output (state t x)])[g.2.length]?.getD false =
        output (state t x) := by
      rw [← hlen, List.getElem?_append_right (by omega), Nat.sub_self]
      rfl
    change (runMulti final x)[g.2.length]?.getD false = _ at hs
    rw [hright] at hs
    simpa [runMulti, run, c, List.getElem?_eq_getElem ho] using hs

end OMA.GapUnrollProof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R7.H1 :=
  OMA.R_ComplexityTheory_P_ne_NP_R3_H1_R1.main OMA.GapSimulationProof.locality_solution
    (OMA.GapUnrollProof.unroll GapMuxProof.lookup GapInsertion.solution)
