import OMAStatements.S_mo_403416
import Mathlib

open OMA.S_mo_403416

namespace OMA.Aux403416

/-- the generated set -/
abbrev SS (bases : List ℕ) (rules : List (ℕ × ℕ)) : Set ℕ := ⋃ k : ℕ, stage bases rules k

/-- admissibility of rules -/
def Adm (rules : List (ℕ × ℕ)) : Prop := ∀ r ∈ rules, (∃ k : ℕ, r.1 = 2 ^ k) ∧ r.2 < r.1

/-- word pairs: (P, c) = affine map X ↦ X * P + c of a rule sequence -/
inductive WS (rules : List (ℕ × ℕ)) : ℕ → ℕ → Prop
  | nil : WS rules 1 0
  | snoc {P c : ℕ} (r : ℕ × ℕ) : r ∈ rules → WS rules P c → WS rules (P * r.1) (c * r.1 + r.2)

/-- Good pair: all X ≥ 1 give X * 2^L + c ∈ S -/
def Good (bases : List ℕ) (rules : List (ℕ × ℕ)) (L c : ℕ) : Prop :=
  ∀ X : ℕ, 1 ≤ X → X * 2 ^ L + c ∈ SS bases rules

abbrev Item := ℕ × ℕ × ℕ

def bv (b : Bool) : ℕ := if b then 1 else 0

def stepI (bases : List ℕ) (rules : List (ℕ × ℕ)) (b : Bool) (it : Item) : List Item :=
  if it.1 = 1 then (if it.2.1 % 2 = bv b then [(1, it.2.1 / 2, 0)] else [])
  else if 2 ≤ it.2.2 then (if it.2.1 % 2 = bv b then [(2, it.2.1 / 2, it.2.2 / 2)] else [])
  else ((bases.filter (fun c => c % 2 = bv b)).map (fun c => ((1 : ℕ), c / 2, (0 : ℕ)))) ++
       ((rules.filter (fun r => 2 ≤ r.1 ∧ r.2 % 2 = bv b)).map (fun r => ((2 : ℕ), r.2 / 2, r.1 / 2)))

def stepL (bases : List ℕ) (rules : List (ℕ × ℕ)) (φ : List Item) (b : Bool) : List Item :=
  φ.flatMap (stepI bases rules b)

def runL (bases : List ℕ) (rules : List (ℕ × ℕ)) (φ : List Item) (r : List Bool) : List Item :=
  r.foldl (stepL bases rules) φ

def initL : List Item := [(2, 0, 1)]

def acc0I (bases : List ℕ) (it : Item) : Bool :=
  if it.1 = 1 then decide (it.2.1 = 0)
  else if 2 ≤ it.2.2 then decide (it.2.1 = 0) && decide (0 ∈ bases)
  else decide (0 ∈ bases)

def acc0L (bases : List ℕ) (φ : List Item) : Bool := φ.any (acc0I bases)

def acc1L (bases : List ℕ) (rules : List (ℕ × ℕ)) (φ : List Item) : Bool :=
  acc0L bases (stepL bases rules φ true)

/-- semantics of an item -/
def QI (bases : List ℕ) (rules : List (ℕ × ℕ)) (it : Item) : Set ℕ :=
  if it.1 = 1 then {it.2.1}
  else if 2 ≤ it.2.2 then {n | ∃ m ∈ SS bases rules, n = m * it.2.2 + it.2.1}
  else SS bases rules

def QL (bases : List ℕ) (rules : List (ℕ × ℕ)) (φ : List Item) : Set ℕ :=
  {n | ∃ it ∈ φ, n ∈ QI bases rules it}

/-- LSB-first value of a bit list -/
def valB : List Bool → ℕ
  | [] => 0
  | b :: r => bv b + 2 * valB r

/-- all bool lists of length ≤ n -/
def allL : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: (allL n).flatMap (fun l => [false :: l, true :: l])

/-- size bound for coordinates -/
def bnd (bases : List ℕ) (rules : List (ℕ × ℕ)) : ℕ :=
  bases.sum + (rules.map (fun r => r.1 + r.2)).sum + 1

def NN (bases : List ℕ) (rules : List (ℕ × ℕ)) : ℕ :=
  2 ^ (3 * (bnd bases rules + 1) * (bnd bases rules + 1))

/-- the decider -/
def decider (bases : List ℕ) (rules : List (ℕ × ℕ)) : Bool :=
  (allL (NN bases rules)).any (fun r =>
    (allL (NN bases rules)).all (fun r' => acc1L bases rules (runL bases rules initL (r ++ r'))))

end OMA.Aux403416

namespace OMA.Aux403416

open Primrec

theorem pA_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem pA_any_eq {β : Type} (l : List β) (p : β → Bool) :
    l.any p = l.foldr (fun x acc => p x || acc) false := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.any_cons, ih]

theorem pA_all_eq {β : Type} (l : List β) (p : β → Bool) :
    l.all p = l.foldr (fun x acc => p x && acc) true := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.all_cons, ih]

theorem pA_any {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).any (p a) := by
  have h := list_foldr (σ := Bool) hf (const false)
    (Primrec.or.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  exact h.of_eq fun a => by dsimp only; exact (pA_any_eq _ _).symm

theorem pA_all {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).all (p a) := by
  have h := list_foldr (σ := Bool) hf (const true)
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  exact h.of_eq fun a => by dsimp only; exact (pA_all_eq _ _).symm

theorem pA_sum_eq (l : List ℕ) : l.sum = l.foldr (fun x acc => x + acc) 0 := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [ih]

theorem pA_sum {α : Type} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).sum := by
  have h := list_foldr (σ := ℕ) hf (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂
  exact h.of_eq fun a => by dsimp only; exact (pA_sum_eq _).symm

end OMA.Aux403416

namespace OMA.Aux403416

open Primrec

abbrev InA := (List ℕ × List (ℕ × ℕ)) × (Bool × Item)

theorem pA_filter_map {β γ : Type} (l : List β) (q : β → Bool) (g : β → γ) :
    (l.filter q).map g = l.flatMap (fun x => if q x then [g x] else []) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    by_cases h : q x <;> simp [h, ih]

def stepI' (bases : List ℕ) (rules : List (ℕ × ℕ)) (b : Bool) (it : Item) : List Item :=
  if it.1 = 1 then (if it.2.1 % 2 = bv b then [(1, it.2.1 / 2, 0)] else [])
  else if 2 ≤ it.2.2 then (if it.2.1 % 2 = bv b then [(2, it.2.1 / 2, it.2.2 / 2)] else [])
  else bases.flatMap (fun c => if c % 2 = bv b then [((1 : ℕ), c / 2, (0 : ℕ))] else []) ++
       rules.flatMap (fun r => if 2 ≤ r.1 ∧ r.2 % 2 = bv b then [((2 : ℕ), r.2 / 2, r.1 / 2)] else [])

theorem stepI_eq : stepI = stepI' := by
  funext bases rules b it
  unfold stepI stepI'
  rw [pA_filter_map, pA_filter_map]
  simp only [decide_eq_true_eq]

theorem pA_bv : Primrec bv := Primrec.dom_bool _

theorem pA_stepI' : Primrec (fun p : InA => stepI' p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hit : Primrec (fun p : InA => p.2.2) := snd.comp snd
  have h1 : Primrec (fun p : InA => p.2.2.1) := fst.comp hit
  have hx : Primrec (fun p : InA => p.2.2.2.1) := fst.comp (snd.comp hit)
  have hy : Primrec (fun p : InA => p.2.2.2.2) := snd.comp (snd.comp hit)
  have hb : Primrec (fun p : InA => bv p.2.1) := pA_bv.comp (fst.comp snd)
  have hcx : PrimrecPred (fun p : InA => p.2.2.2.1 % 2 = bv p.2.1) :=
    Primrec.eq.comp (nat_mod.comp hx (const 2)) hb
  have hbase : Primrec (fun p : InA =>
      (p.1.1.flatMap (fun c => if c % 2 = bv p.2.1 then [((1 : ℕ), c / 2, (0 : ℕ))] else []))) := by
    refine list_flatMap (fst.comp fst) ?_
    have hc : Primrec (fun q : InA × ℕ => q.2) := snd
    refine Primrec.ite (Primrec.eq.comp (nat_mod.comp hc (const 2)) (hb.comp fst)) ?_ (const [])
    exact list_cons.comp (Primrec.pair (const 1) (Primrec.pair (nat_div.comp hc (const 2)) (const 0)))
      (const [])
  have hrule : Primrec (fun p : InA =>
      (p.1.2.flatMap (fun r => if 2 ≤ r.1 ∧ r.2 % 2 = bv p.2.1 then
        [((2 : ℕ), r.2 / 2, r.1 / 2)] else []))) := by
    refine list_flatMap (snd.comp fst) ?_
    have hr1 : Primrec (fun q : InA × (ℕ × ℕ) => q.2.1) := fst.comp snd
    have hr2 : Primrec (fun q : InA × (ℕ × ℕ) => q.2.2) := snd.comp snd
    refine Primrec.ite (PrimrecPred.and (nat_le.comp (const 2) hr1)
      (Primrec.eq.comp (nat_mod.comp hr2 (const 2)) (hb.comp fst))) ?_ (const [])
    exact list_cons.comp (Primrec.pair (const 2) (Primrec.pair (nat_div.comp hr2 (const 2))
      (nat_div.comp hr1 (const 2)))) (const [])
  unfold stepI'
  refine Primrec.ite (Primrec.eq.comp h1 (const 1)) ?_ ?_
  · exact Primrec.ite hcx (list_cons.comp (Primrec.pair (const 1)
      (Primrec.pair (nat_div.comp hx (const 2)) (const 0))) (const [])) (const [])
  · refine Primrec.ite (nat_le.comp (const 2) hy) ?_ (list_append.comp hbase hrule)
    exact Primrec.ite hcx (list_cons.comp (Primrec.pair (const 2)
      (Primrec.pair (nat_div.comp hx (const 2)) (nat_div.comp hy (const 2)))) (const [])) (const [])

end OMA.Aux403416

namespace OMA.Aux403416

open Primrec

abbrev InD := List ℕ × List (ℕ × ℕ)

theorem pA_stepL : Primrec (fun q : InD × (List Item × Bool) => stepL q.1.1 q.1.2 q.2.1 q.2.2) := by
  have h : Primrec₂ (fun (q : InD × (List Item × Bool)) (it : Item) => stepI' q.1.1 q.1.2 q.2.2 it) :=
    pA_stepI'.comp (Primrec.pair (fst.comp fst) (Primrec.pair (snd.comp (snd.comp fst)) snd))
  refine (list_flatMap (fst.comp snd) h).of_eq ?_
  intro q
  simp only [stepL, stepI_eq]

theorem pA_runL : Primrec (fun q : InD × (List Item × List Bool) => runL q.1.1 q.1.2 q.2.1 q.2.2) := by
  have h : Primrec₂ (fun (q : InD × (List Item × List Bool)) (sb : List Item × Bool) =>
      stepL q.1.1 q.1.2 sb.1 sb.2) :=
    pA_stepL.comp (Primrec.pair (fst.comp fst) snd)
  exact (list_foldl (snd.comp snd) (fst.comp snd) h).of_eq fun q => rfl

theorem pA_mem0_eq (l : List ℕ) : decide (0 ∈ l) = l.any (fun c => decide (c = 0)) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    by_cases h : x = 0
    · subst h; simp
    · simp [h, ih, eq_comm]

theorem pA_mem0 : Primrec (fun l : List ℕ => decide (0 ∈ l)) := by
  have h : Primrec₂ (fun (_ : List ℕ) (c : ℕ) => decide (c = 0)) :=
    (Primrec.eq.comp snd (const 0)).decide
  exact (pA_any Primrec.id h).of_eq fun l => (pA_mem0_eq l).symm

theorem pA_acc0I : Primrec (fun p : List ℕ × Item => acc0I p.1 p.2) := by
  have hx : Primrec (fun p : List ℕ × Item => p.2.2.1) := fst.comp (snd.comp snd)
  have hy : Primrec (fun p : List ℕ × Item => p.2.2.2) := snd.comp (snd.comp snd)
  have hm : Primrec (fun p : List ℕ × Item => decide (0 ∈ p.1)) := pA_mem0.comp fst
  have hx0 : Primrec (fun p : List ℕ × Item => decide (p.2.2.1 = 0)) :=
    (Primrec.eq.comp hx (const 0)).decide
  unfold acc0I
  refine Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 1)) hx0 ?_
  exact Primrec.ite (nat_le.comp (const 2) hy) (Primrec.and.comp hx0 hm) hm

theorem pA_acc0L : Primrec (fun p : List ℕ × List Item => acc0L p.1 p.2) := by
  have h : Primrec₂ (fun (p : List ℕ × List Item) (it : Item) => acc0I p.1 it) :=
    pA_acc0I.comp (Primrec.pair (fst.comp fst) snd)
  exact (pA_any snd h).of_eq fun p => rfl

theorem pA_acc1L : Primrec (fun q : InD × List Item => acc1L q.1.1 q.1.2 q.2) := by
  have hs : Primrec (fun q : InD × List Item => stepL q.1.1 q.1.2 q.2 true) :=
    pA_stepL.comp (Primrec.pair fst (Primrec.pair snd (const true)))
  exact (pA_acc0L.comp (Primrec.pair (fst.comp fst) hs)).of_eq fun q => rfl

def allF (L : List (List Bool)) : List (List Bool) :=
  [] :: L.flatMap (fun l => [false :: l, true :: l])

theorem allL_eq (n : ℕ) : allL n = allF^[n] [[]] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem pA_allF : Primrec allF := by
  have h : Primrec₂ (fun (_ : List (List Bool)) (l : List Bool) => [false :: l, true :: l]) :=
    list_cons.comp (list_cons.comp (const false) snd)
      (list_cons.comp (list_cons.comp (const true) snd) (const []))
  exact (list_cons.comp (const []) (list_flatMap Primrec.id h)).of_eq fun L => rfl

theorem pA_allL : Primrec allL := by
  have h := nat_iterate (h := fun (_ : ℕ) => allF) Primrec.id (const [[]]) (pA_allF.comp snd).to₂
  exact h.of_eq fun n => (allL_eq n).symm

theorem pA_bnd : Primrec (fun d : InD => bnd d.1 d.2) := by
  have h1 : Primrec (fun d : InD => d.1.sum) := pA_sum fst
  have h2 : Primrec (fun d : InD => (d.2.map (fun r => r.1 + r.2)).sum) :=
    pA_sum (list_map snd (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact (nat_add.comp (nat_add.comp h1 h2) (const 1)).of_eq fun d => rfl

theorem pA_NN : Primrec (fun d : InD => NN d.1 d.2) := by
  have hb := pA_bnd
  have h : Primrec (fun d : InD => 3 * (bnd d.1 d.2 + 1) * (bnd d.1 d.2 + 1)) :=
    nat_mul.comp (nat_mul.comp (const 3) (nat_add.comp hb (const 1))) (nat_add.comp hb (const 1))
  exact (pA_pow.comp (const 2) h).of_eq fun d => rfl

theorem decider_primrec : Primrec₂ decider := by
  have hA : Primrec (fun d : InD => allL (NN d.1 d.2)) := pA_allL.comp pA_NN
  have hin : Primrec₂ (fun (q : InD × List Bool) (r' : List Bool) =>
      acc1L q.1.1 q.1.2 (runL q.1.1 q.1.2 initL (q.2 ++ r'))) := by
    have hrun : Primrec (fun z : (InD × List Bool) × List Bool =>
        runL z.1.1.1 z.1.1.2 initL (z.1.2 ++ z.2)) :=
      pA_runL.comp (Primrec.pair (fst.comp fst) (Primrec.pair (const initL)
        (list_append.comp (snd.comp fst) snd)))
    exact pA_acc1L.comp (Primrec.pair (fst.comp fst) hrun)
  have hout : Primrec₂ (fun (d : InD) (r : List Bool) =>
      (allL (NN d.1 d.2)).all (fun r' => acc1L d.1 d.2 (runL d.1 d.2 initL (r ++ r')))) :=
    pA_all (hA.comp fst) hin
  exact (pA_any hA hout).of_eq fun d => rfl

theorem decider_computable : Computable₂ decider := decider_primrec.to_comp

end OMA.Aux403416
namespace OMA.Aux403416

theorem ss_closed {bases : List ℕ} {rules : List (ℕ × ℕ)} {x : ℕ}
    (hx : x ∈ SS bases rules) {r : ℕ × ℕ} (hr : r ∈ rules) :
    x * r.1 + r.2 ∈ SS bases rules := by
  simp only [SS, Set.mem_iUnion] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + 1, Or.inr ⟨x, hk, r, hr, rfl⟩⟩

theorem ss_base {bases : List ℕ} {rules : List (ℕ × ℕ)} {x : ℕ} (hx : x ∈ bases) :
    x ∈ SS bases rules := by
  simp only [SS, Set.mem_iUnion]
  exact ⟨0, hx⟩

theorem ss_unfold {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) (n : ℕ) :
    n ∈ SS bases rules ↔ n ∈ bases ∨ ∃ r ∈ rules, 2 ≤ r.1 ∧ ∃ m ∈ SS bases rules, n = m * r.1 + r.2 := by
  constructor
  · intro hn
    simp only [SS, Set.mem_iUnion] at hn
    obtain ⟨k, hk⟩ := hn
    induction k generalizing n with
    | zero => exact Or.inl hk
    | succ k ih =>
      rcases hk with hk | ⟨x, hx, r, hr, rfl⟩
      · exact ih n hk
      · by_cases h2 : 2 ≤ r.1
        · exact Or.inr ⟨r, hr, h2, x, by simp only [SS, Set.mem_iUnion]; exact ⟨k, hx⟩, rfl⟩
        · obtain ⟨⟨j, hj⟩, hlt⟩ := hadm r hr
          have h1 : r.1 = 1 := by
            rcases j with _ | j
            · simpa using hj
            · rw [hj] at h2; exfalso; apply h2
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h0 : r.2 = 0 := by omega
          rw [h1, h0]; simpa using ih x hx
  · rintro (h | ⟨r, hr, _, m, hm, rfl⟩)
    · exact ss_base h
    · exact ss_closed hm hr

theorem zero_mem_iff {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) :
    0 ∈ SS bases rules ↔ 0 ∈ bases := by
  constructor
  · intro hn
    simp only [SS, Set.mem_iUnion] at hn
    obtain ⟨k, hk⟩ := hn
    induction k with
    | zero => exact hk
    | succ k ih =>
      rcases hk with hk | ⟨x, hx, r, hr, hxr⟩
      · exact ih hk
      · have hpos : 0 < r.1 := by
          obtain ⟨⟨j, hj⟩, _⟩ := hadm r hr; rw [hj]; positivity
        have : x = 0 := by
          rcases Nat.eq_zero_or_pos x with h | h
          · exact h
          · exfalso; have := Nat.mul_pos h hpos; omega
        exact ih (this ▸ hx)
  · exact ss_base

end OMA.Aux403416
namespace OMA.Aux403416

def ValidI (it : Item) : Prop := it.1 = 1 ∨ (∃ j : ℕ, it.2.2 = 2 ^ j ∧ it.2.1 < it.2.2)

theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

theorem pow2_half {P : ℕ} (j : ℕ) (hP : P = 2 ^ j) (h2 : 2 ≤ P) :
    P = 2 * (P / 2) ∧ P / 2 = 2 ^ (j - 1) := by
  rcases j with _ | j
  · simp at hP; omega
  · subst hP; simp only [Nat.add_sub_cancel, pow_succ]; omega

theorem half_eq {P q m σ X : ℕ} (b : Bool) (hPe : P = 2 * q) :
    2 * X + bv b = m * P + σ ↔ σ % 2 = bv b ∧ X = m * q + σ / 2 := by
  have hb := bv_le b
  subst hPe
  have : m * (2 * q) = 2 * (m * q) := by ring
  rw [this]; omega

/-- semantics for word-type item with P ≥ 1 power of two -/
theorem QI_word {bases : List ℕ} {rules : List (ℕ × ℕ)} (t σ P : ℕ) (ht : t ≠ 1) (j : ℕ)
    (hP : P = 2 ^ j) (hσ : σ < P) (X : ℕ) :
    X ∈ QI bases rules (t, σ, P) ↔ ∃ m ∈ SS bases rules, X = m * P + σ := by
  unfold QI
  simp only [ht, if_false]
  split_ifs with h2
  · rfl
  · have hP1 : P = 1 := by
      have : 0 < P := by rw [hP]; positivity
      omega
    have : σ = 0 := by omega
    subst this; rw [hP1]; simp

theorem step_item {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules)
    (b : Bool) (it : Item) (hv : ValidI it) (X : ℕ) :
    (2 * X + bv b ∈ QI bases rules it ↔ ∃ it' ∈ stepI bases rules b it, X ∈ QI bases rules it') ∧
    (∀ it' ∈ stepI bases rules b it, ValidI it') := by
  obtain ⟨t, σ, P⟩ := it
  dsimp only [ValidI] at hv ⊢
  have hb := bv_le b
  by_cases ht : t = 1
  · subst ht
    simp only [stepI, QI, if_true]
    split_ifs with hc
    · simp only [List.mem_singleton, exists_eq_left, Set.mem_singleton_iff, if_true]
      refine ⟨by omega, ?_⟩
      rintro _ rfl; left; rfl
    · simp only [List.not_mem_nil, false_and, exists_false, iff_false, Set.mem_singleton_iff,
        false_imp_iff, imp_true_iff, and_true]
      omega
  · rcases hv with hv | ⟨j, hP, hσ⟩
    · exact absurd hv ht
    by_cases h2 : 2 ≤ P
    · obtain ⟨hPe, hPh⟩ := pow2_half j hP h2
      rw [QI_word t σ P ht j hP hσ]
      simp only [stepI, ht, if_false, h2, if_true]
      split_ifs with hc
      · simp only [List.mem_singleton, exists_eq_left]
        rw [QI_word 2 (σ / 2) (P / 2) (by norm_num) (j - 1) hPh (by omega)]
        refine ⟨⟨fun ⟨m, hm, he⟩ => ⟨m, hm, ((half_eq b hPe).1 he).2⟩,
          fun ⟨m, hm, he⟩ => ⟨m, hm, (half_eq b hPe).2 ⟨hc, he⟩⟩⟩, ?_⟩
        · rintro _ rfl; right; exact ⟨j - 1, hPh, by simp; omega⟩
      · simp only [List.not_mem_nil, false_and, exists_false, iff_false,
          false_imp_iff, imp_true_iff, and_true]
        rintro ⟨m, hm, he⟩
        exact hc ((half_eq b hPe).1 he).1
    · have hQ : QI bases rules (t, σ, P) = SS bases rules := by
        simp [QI, ht, h2]
      rw [hQ, ss_unfold hadm]
      simp only [stepI, ht, if_false, h2, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro (hB | ⟨r, hr, hr2, m, hm, he⟩)
        · refine ⟨(1, (2 * X + bv b) / 2, 0), Or.inl ⟨_, ⟨hB, by omega⟩, rfl⟩, ?_⟩
          simp [QI]; omega
        · obtain ⟨⟨k, hk⟩, hlt⟩ := hadm r hr
          obtain ⟨hre, hrh⟩ := pow2_half k hk hr2
          have hpar : r.2 % 2 = bv b := ((half_eq b hre).1 he).1
          refine ⟨(2, r.2 / 2, r.1 / 2), Or.inr ⟨r, ⟨hr, hr2, hpar⟩, rfl⟩, ?_⟩
          rw [QI_word 2 (r.2 / 2) (r.1 / 2) (by norm_num) (k - 1) hrh (by omega)]
          exact ⟨m, hm, ((half_eq b hre).1 he).2⟩
      · rintro ⟨it', (⟨c, ⟨hc, hcb⟩, rfl⟩ | ⟨r, ⟨hr, hr2, hpar⟩, rfl⟩), hX⟩
        · left; simp [QI] at hX; convert hc using 1; omega
        · right
          obtain ⟨⟨k, hk⟩, hlt⟩ := hadm r hr
          obtain ⟨hre, hrh⟩ := pow2_half k hk hr2
          rw [QI_word 2 (r.2 / 2) (r.1 / 2) (by norm_num) (k - 1) hrh (by omega)] at hX
          obtain ⟨m, hm, he⟩ := hX
          exact ⟨r, hr, hr2, m, hm, (half_eq b hre).2 ⟨hpar, he⟩⟩
      · rintro it' (⟨c, _, rfl⟩ | ⟨r, ⟨hr, hr2, _⟩, rfl⟩)
        · left; rfl
        · right
          obtain ⟨⟨k, hk⟩, hlt⟩ := hadm r hr
          obtain ⟨hre, hrh⟩ := pow2_half k hk hr2
          exact ⟨k - 1, hrh, by simp; omega⟩

end OMA.Aux403416
namespace OMA.Aux403416

def ValidL (φ : List Item) : Prop := ∀ it ∈ φ, ValidI it

theorem stepL_sem {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules)
    (b : Bool) (φ : List Item) (hv : ValidL φ) (X : ℕ) :
    (2 * X + bv b ∈ QL bases rules φ ↔ X ∈ QL bases rules (stepL bases rules φ b)) ∧
    ValidL (stepL bases rules φ b) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨it, hit, hX⟩
    obtain ⟨it', h1, h2⟩ := ((step_item hadm b it (hv it hit) X).1).1 hX
    exact ⟨it', List.mem_flatMap.2 ⟨it, hit, h1⟩, h2⟩
  · rintro ⟨it', hit', hX⟩
    obtain ⟨it, hit, h1⟩ := List.mem_flatMap.1 hit'
    exact ⟨it, hit, ((step_item hadm b it (hv it hit) X).1).2 ⟨it', h1, hX⟩⟩
  · intro it' hit'
    obtain ⟨it, hit, h1⟩ := List.mem_flatMap.1 hit'
    exact (step_item hadm b it (hv it hit) 0).2 it' h1

theorem runL_cons (bases : List ℕ) (rules : List (ℕ × ℕ)) (φ : List Item) (b : Bool)
    (r : List Bool) : runL bases rules φ (b :: r) = runL bases rules (stepL bases rules φ b) r := rfl

theorem runL_append (bases : List ℕ) (rules : List (ℕ × ℕ)) (φ : List Item)
    (r r' : List Bool) : runL bases rules φ (r ++ r') = runL bases rules (runL bases rules φ r) r' := by
  simp [runL, List.foldl_append]

theorem run_sem {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) (r : List Bool) :
    ∀ (φ : List Item), ValidL φ → ∀ X : ℕ,
      (X * 2 ^ r.length + valB r ∈ QL bases rules φ ↔ X ∈ QL bases rules (runL bases rules φ r)) ∧
      ValidL (runL bases rules φ r) := by
  induction r with
  | nil => intro φ hv X; simp [runL, valB]; exact hv
  | cons b r ih =>
    intro φ hv X
    obtain ⟨h1, h2⟩ := stepL_sem hadm b φ hv (X * 2 ^ r.length + valB r)
    obtain ⟨h3, h4⟩ := ih (stepL bases rules φ b) h2 X
    rw [runL_cons]
    refine ⟨?_, h4⟩
    have : X * 2 ^ (b :: r).length + valB (b :: r) = 2 * (X * 2 ^ r.length + valB r) + bv b := by
      simp only [List.length_cons, valB, pow_succ]; ring
    rw [this, h1, h3]

theorem acc0_sem {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules)
    (ψ : List Item) (hv : ValidL ψ) : 0 ∈ QL bases rules ψ ↔ acc0L bases ψ = true := by
  unfold acc0L
  rw [List.any_eq_true]
  apply exists_congr; intro it
  apply and_congr_right; intro hit
  obtain ⟨t, σ, P⟩ := it
  have hvi := hv _ hit
  dsimp only [ValidI] at hvi
  by_cases ht : t = 1
  · subst ht; simp [QI, acc0I, eq_comm]
  · rcases hvi with hvi | ⟨j, hP, hσ⟩
    · exact absurd hvi ht
    by_cases h2 : 2 ≤ P
    · simp only [QI, acc0I, ht, h2, if_false, if_true, Set.mem_setOf_eq, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm, he⟩
        have hm0 : m = 0 := by
          rcases Nat.eq_zero_or_pos m with h | h
          · exact h
          · exfalso; have := Nat.mul_pos h (by omega : 0 < P); omega
        subst hm0
        exact ⟨by omega, (zero_mem_iff hadm).1 hm⟩
      · rintro ⟨hs, h0⟩
        exact ⟨0, (zero_mem_iff hadm).2 h0, by simp [hs]⟩
    · simp only [QI, acc0I, ht, h2, if_false, decide_eq_true_eq]
      exact zero_mem_iff hadm

theorem acc1_sem {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules)
    (ψ : List Item) (hv : ValidL ψ) : 1 ∈ QL bases rules ψ ↔ acc1L bases rules ψ = true := by
  obtain ⟨h1, h2⟩ := stepL_sem (bases := bases) hadm true ψ hv 0
  unfold acc1L
  rw [← acc0_sem hadm _ h2, ← h1]
  simp [bv]

theorem exists_bits (X : ℕ) (hX : 1 ≤ X) : ∃ r : List Bool, X = 2 ^ r.length + valB r := by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    by_cases h1 : X = 1
    · exact ⟨[], by simp [h1, valB]⟩
    · obtain ⟨r, hr⟩ := ih (X / 2) (by omega) (by omega)
      refine ⟨decide (X % 2 = 1) :: r, ?_⟩
      have : bv (decide (X % 2 = 1)) = X % 2 := by
        by_cases h : X % 2 = 1 <;> simp [bv, h] <;> omega
      simp only [List.length_cons, valB, pow_succ, this]
      omega

theorem bits_of_lt (L c : ℕ) (hc : c < 2 ^ L) : ∃ r : List Bool, r.length = L ∧ valB r = c := by
  induction L generalizing c with
  | zero => exact ⟨[], rfl, by simp at hc; simp [valB, hc]⟩
  | succ L ih =>
    obtain ⟨r, hl, hv⟩ := ih (c / 2) (by rw [pow_succ] at hc; omega)
    refine ⟨decide (c % 2 = 1) :: r, by simp [hl], ?_⟩
    have : bv (decide (c % 2 = 1)) = c % 2 := by
      by_cases h : c % 2 = 1 <;> simp [bv, h] <;> omega
    simp only [valB, this, hv]; omega

theorem valB_lt (r : List Bool) : valB r < 2 ^ r.length := by
  induction r with
  | nil => simp [valB]
  | cons b r ih => have := bv_le b; simp only [valB, List.length_cons, pow_succ]; omega

theorem allX_sem {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules)
    (φ : List Item) (hv : ValidL φ) :
    (∀ X : ℕ, 1 ≤ X → X ∈ QL bases rules φ) ↔
      ∀ r' : List Bool, acc1L bases rules (runL bases rules φ r') = true := by
  constructor
  · intro h r'
    obtain ⟨h1, h2⟩ := run_sem (bases := bases) hadm r' φ hv 1
    rw [← acc1_sem hadm _ h2, ← h1]
    exact h _ (by have := Nat.one_le_two_pow (n := r'.length); omega)
  · intro h X hX
    obtain ⟨r', hr'⟩ := exists_bits X hX
    obtain ⟨h1, h2⟩ := run_sem (bases := bases) hadm r' φ hv 1
    rw [hr', ← one_mul (2 ^ r'.length), h1, acc1_sem hadm _ h2]
    exact h r'

theorem valid_init : ValidL initL := by
  intro it hit; simp [initL] at hit; subst hit; right; exact ⟨0, rfl, by norm_num⟩

theorem QL_init (bases : List ℕ) (rules : List (ℕ × ℕ)) (n : ℕ) :
    n ∈ QL bases rules initL ↔ n ∈ SS bases rules := by
  simp [QL, initL, QI]

def GG (bases : List ℕ) (rules : List (ℕ × ℕ)) : Prop :=
  ∃ r : List Bool, ∀ r' : List Bool, acc1L bases rules (runL bases rules initL (r ++ r')) = true

theorem GG_iff {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) :
    GG bases rules ↔ ∃ L c : ℕ, c < 2 ^ L ∧ Good bases rules L c := by
  have key : ∀ r : List Bool, (Good bases rules r.length (valB r) ↔
      ∀ r' : List Bool, acc1L bases rules (runL bases rules initL (r ++ r')) = true) := by
    intro r
    obtain ⟨_, hv⟩ := run_sem (bases := bases) hadm r initL valid_init 0
    simp only [runL_append]
    rw [← allX_sem hadm _ hv]
    unfold Good
    apply forall_congr'; intro X; apply imp_congr_right; intro _
    rw [← (run_sem (bases := bases) hadm r initL valid_init X).1, QL_init]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.length, valB r, valB_lt r, (key r).2 hr⟩
  · rintro ⟨L, c, hc, hg⟩
    obtain ⟨r, hl, hv⟩ := bits_of_lt L c hc
    subst hl hv
    exact ⟨r, (key r).1 hg⟩

end OMA.Aux403416
namespace OMA.Aux403416

def SetEq (φ ψ : List Item) : Prop := ∀ x, x ∈ φ ↔ x ∈ ψ

theorem stepL_congr {bases : List ℕ} {rules : List (ℕ × ℕ)} {φ ψ : List Item} (h : SetEq φ ψ)
    (b : Bool) : SetEq (stepL bases rules φ b) (stepL bases rules ψ b) := by
  intro x; simp only [stepL, List.mem_flatMap]
  exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, (h a).1 ha, hx⟩, fun ⟨a, ha, hx⟩ => ⟨a, (h a).2 ha, hx⟩⟩

theorem runL_congr {bases : List ℕ} {rules : List (ℕ × ℕ)} (r : List Bool) :
    ∀ {φ ψ : List Item}, SetEq φ ψ → SetEq (runL bases rules φ r) (runL bases rules ψ r) := by
  induction r with
  | nil => intro φ ψ h; exact h
  | cons b r ih => intro φ ψ h; rw [runL_cons, runL_cons]; exact ih (stepL_congr h b)

theorem acc1L_congr {bases : List ℕ} {rules : List (ℕ × ℕ)} {φ ψ : List Item} (h : SetEq φ ψ) :
    acc1L bases rules φ = acc1L bases rules ψ := by
  have h' := stepL_congr (bases := bases) (rules := rules) h true
  unfold acc1L acc0L
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, (h' a).1 ha, hx⟩, fun ⟨a, ha, hx⟩ => ⟨a, (h' a).2 ha, hx⟩⟩

theorem mem_allL (n : ℕ) (r : List Bool) : r ∈ allL n ↔ r.length ≤ n := by
  induction n generalizing r with
  | zero => cases r <;> simp [allL]
  | succ n ih =>
    cases r with
    | nil => simp [allL]
    | cons b r =>
      simp only [allL, List.mem_cons, List.mem_flatMap, List.length_cons]
      constructor
      · rintro (h | ⟨l, hl, h⟩)
        · cases h
        · rw [ih] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> (injection h with _ h2; subst h2; omega)
      · intro hle
        right; refine ⟨r, (ih r).2 (by omega), ?_⟩
        cases b <;> simp

def InU (K : ℕ) (it : Item) : Prop := it.1 ≤ 2 ∧ it.2.1 ≤ K ∧ it.2.2 ≤ K

theorem bases_le {bases : List ℕ} {rules : List (ℕ × ℕ)} {c : ℕ} (hc : c ∈ bases) :
    c ≤ bnd bases rules := by
  have := List.le_sum_of_mem hc; unfold bnd; omega

theorem rules_le {bases : List ℕ} {rules : List (ℕ × ℕ)} {r : ℕ × ℕ} (hr : r ∈ rules) :
    r.1 ≤ bnd bases rules ∧ r.2 ≤ bnd bases rules := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : ℕ × ℕ => r.1 + r.2) hr)
  unfold bnd; omega

theorem stepI_U {bases : List ℕ} {rules : List (ℕ × ℕ)} (b : Bool) (it : Item)
    (h : InU (bnd bases rules) it) : ∀ it' ∈ stepI bases rules b it, InU (bnd bases rules) it' := by
  obtain ⟨t, σ, P⟩ := it
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  intro it' hit
  unfold stepI at hit
  split_ifs at hit
  · simp at hit; subst hit; refine ⟨by simp, by simp; omega, by simp⟩
  · simp at hit
  · simp at hit; subst hit; refine ⟨by simp, by simp; omega, by simp; omega⟩
  · simp at hit
  · simp only [List.mem_append, List.mem_map, List.mem_filter] at hit
    rcases hit with ⟨c, ⟨hc, _⟩, rfl⟩ | ⟨r, ⟨hr, _⟩, rfl⟩
    · have := bases_le (rules := rules) hc
      refine ⟨by simp, by simp; omega, by simp⟩
    · have := rules_le (bases := bases) hr
      refine ⟨by simp, by simp; omega, by simp; omega⟩

theorem runL_U {bases : List ℕ} {rules : List (ℕ × ℕ)} (r : List Bool) :
    ∀ {φ : List Item}, (∀ it ∈ φ, InU (bnd bases rules) it) →
      ∀ it ∈ runL bases rules φ r, InU (bnd bases rules) it := by
  induction r with
  | nil => intro φ h; exact h
  | cons b r ih =>
    intro φ h; rw [runL_cons]; apply ih
    intro it' hit'
    obtain ⟨it, hit, h1⟩ := List.mem_flatMap.1 hit'
    exact stepI_U b it (h it hit) it' h1

def UF (K : ℕ) : Finset Item := Finset.range 3 ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1)

theorem UF_card (K : ℕ) : (UF K).card = 3 * (K + 1) * (K + 1) := by
  simp [UF, Finset.card_product]; ring

theorem pump {bases : List ℕ} {rules : List (ℕ × ℕ)} (φ : List Item)
    (hφ : ∀ it ∈ φ, InU (bnd bases rules) it) (n : ℕ) : ∀ r : List Bool, r.length ≤ n →
    ∃ r0 : List Bool, r0.length ≤ NN bases rules ∧
      SetEq (runL bases rules φ r0) (runL bases rules φ r) := by
  induction n with
  | zero => intro r hr; exact ⟨r, by omega, fun _ => Iff.rfl⟩
  | succ n ih =>
    intro r hr
    by_cases hle : r.length ≤ NN bases rules
    · exact ⟨r, hle, fun _ => Iff.rfl⟩
    · have hcard : (UF (bnd bases rules)).powerset.card < (Finset.range (r.length + 1)).card := by
        rw [Finset.card_powerset, UF_card, Finset.card_range]; unfold NN at hle; omega
      have hmaps : ∀ i ∈ Finset.range (r.length + 1),
          (runL bases rules φ (r.take i)).toFinset ∈ (UF (bnd bases rules)).powerset := by
        intro i _
        rw [Finset.mem_powerset]
        intro it hit
        rw [List.mem_toFinset] at hit
        obtain ⟨h1, h2, h3⟩ := runL_U (r.take i) hφ it hit
        simp only [UF, Finset.mem_product, Finset.mem_range]; omega
      obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      simp only [Finset.mem_range] at hi hj
      have key : ∀ a b : ℕ, a < b → b ≤ r.length →
          (runL bases rules φ (r.take a)).toFinset = (runL bases rules φ (r.take b)).toFinset →
          ∃ r0 : List Bool, r0.length ≤ NN bases rules ∧
            SetEq (runL bases rules φ r0) (runL bases rules φ r) := by
        intro a b hab hb he
        have hse : SetEq (runL bases rules φ (r.take a)) (runL bases rules φ (r.take b)) := by
          intro x; rw [← List.mem_toFinset, he, List.mem_toFinset]
        obtain ⟨r0, h0, h0e⟩ := ih (r.take a ++ r.drop b) (by simp; omega)
        refine ⟨r0, h0, fun x => (h0e x).trans ?_⟩
        rw [runL_append, ← List.take_append_drop b r, runL_append, List.take_append_drop]
        exact runL_congr _ hse x
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact key i j h (by omega) heq
      · exact key j i h (by omega) heq.symm

theorem init_U (bases : List ℕ) (rules : List (ℕ × ℕ)) :
    ∀ it ∈ initL, InU (bnd bases rules) it := by
  intro it hit; simp [initL] at hit; subst hit
  refine ⟨by simp, by simp, by simp [bnd]⟩

theorem decider_iff (bases : List ℕ) (rules : List (ℕ × ℕ)) :
    decider bases rules = true ↔ GG bases rules := by
  unfold decider GG
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, _, hr⟩
    refine ⟨r, fun r' => ?_⟩
    rw [List.all_eq_true] at hr
    have hU := runL_U (bases := bases) (rules := rules) r (init_U bases rules)
    obtain ⟨r0, h0, he⟩ := pump (runL bases rules initL r) hU r'.length r' le_rfl
    rw [runL_append, ← acc1L_congr he, ← runL_append]
    exact hr r0 ((mem_allL _ _).2 h0)
  · rintro ⟨r, hr⟩
    obtain ⟨r0, h0, he⟩ := pump initL (init_U bases rules) r.length r le_rfl
    refine ⟨r0, (mem_allL _ _).2 h0, ?_⟩
    rw [List.all_eq_true]
    intro r' _
    rw [runL_append, acc1L_congr (runL_congr r' he), ← runL_append]
    exact hr r'

end OMA.Aux403416

namespace OMA.Aux403416

theorem ss_rule {bases : List ℕ} {rules : List (ℕ × ℕ)} {x : ℕ}
    (hx : x ∈ SS bases rules) {r : ℕ × ℕ} (hr : r ∈ rules) :
    x * r.1 + r.2 ∈ SS bases rules := by
  simp only [SS, Set.mem_iUnion] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + 1, Or.inr ⟨x, hk, r, hr, rfl⟩⟩

theorem ws_closure {bases : List ℕ} {rules : List (ℕ × ℕ)} {P c : ℕ}
    (hw : WS rules P c) : ∀ {m : ℕ}, m ∈ SS bases rules → m * P + c ∈ SS bases rules := by
  induction hw with
  | nil => intro m hm; simpa using hm
  | @snoc P0 c0 r hr hw ih =>
    intro m hm
    have := ss_rule (ih hm) hr
    have e : (m * P0 + c0) * r.1 + r.2 = m * (P0 * r.1) + (c0 * r.1 + r.2) := by ring
    rw [e] at this; exact this

theorem ws_comp {rules : List (ℕ × ℕ)} {P1 c1 : ℕ} (h1 : WS rules P1 c1) {P2 c2 : ℕ}
    (h2 : WS rules P2 c2) : WS rules (P1 * P2) (c1 * P2 + c2) := by
  induction h2 with
  | nil => simpa using h1
  | @snoc P0 c0 r hr hw ih =>
    have := WS.snoc r hr ih
    have e1 : P1 * P0 * r.1 = P1 * (P0 * r.1) := by ring
    have e2 : (c1 * P0 + c0) * r.1 + r.2 = c1 * (P0 * r.1) + (c0 * r.1 + r.2) := by ring
    rw [e1, e2] at this; exact this

theorem ws_inv {rules : List (ℕ × ℕ)} (hadm : Adm rules) {P c : ℕ} (hw : WS rules P c) :
    (∃ j : ℕ, P = 2 ^ j) ∧ c < P := by
  induction hw with
  | nil => exact ⟨⟨0, rfl⟩, by norm_num⟩
  | @snoc P0 c0 r hr hw ih =>
    obtain ⟨⟨j, hj⟩, hc⟩ := ih
    obtain ⟨⟨k, hk⟩, hr2⟩ := hadm r hr
    refine ⟨⟨j + k, by rw [hj, hk, pow_add]⟩, ?_⟩
    have h1 : c0 + 1 ≤ P0 := hc
    nlinarith

theorem ws_one {rules : List (ℕ × ℕ)} {r : ℕ × ℕ} (hr : r ∈ rules) : WS rules r.1 r.2 := by
  have := WS.snoc r hr (WS.nil (rules := rules))
  simpa using this

theorem pow_dvd_of_le {a b : ℕ} (h : 2 ^ a ≤ 2 ^ b) : 2 ^ a ∣ 2 ^ b :=
  Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).mp h)

/-- R = product of rule multipliers -/
def RR (rules : List (ℕ × ℕ)) : ℕ := (rules.map Prod.fst).prod

theorem RR_pow {rules : List (ℕ × ℕ)} (hadm : Adm rules) : ∃ ρ : ℕ, RR rules = 2 ^ ρ := by
  induction rules with
  | nil => exact ⟨0, rfl⟩
  | cons r rs ih =>
    have h' : Adm rs := fun x hx => hadm x (List.mem_cons_of_mem _ hx)
    obtain ⟨ρ, hρ⟩ := ih h'
    obtain ⟨⟨k, hk⟩, _⟩ := hadm r (by simp)
    refine ⟨k + ρ, ?_⟩
    simp only [RR, List.map_cons, List.prod_cons] at hρ ⊢
    rw [hρ, hk, pow_add]

theorem le_RR {rules : List (ℕ × ℕ)} (hadm : Adm rules) {r : ℕ × ℕ} (hr : r ∈ rules) :
    r.1 ≤ RR rules := by
  obtain ⟨ρ, hρ⟩ := RR_pow hadm
  apply Nat.le_of_dvd (by rw [hρ]; positivity)
  exact List.dvd_prod (List.mem_map_of_mem hr)

theorem cut_lemma {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) :
    ∀ k n, n ∈ stage bases rules k → ∀ t, (bases.sum + 1) * 2 ^ t ≤ n →
      ∃ m ∈ SS bases rules, ∃ P c, WS rules P c ∧ n = m * P + c ∧ 2 ^ t ≤ P ∧
        P ≤ 2 ^ t * RR rules := by
  intro k
  induction k with
  | zero =>
    intro n hn t ht
    have h1 : n ≤ bases.sum := List.le_sum_of_mem hn
    have h2 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    nlinarith
  | succ k ih =>
    intro n hn t ht
    rcases hn with hn | ⟨x, hx, r, hr, rfl⟩
    · exact ih n hn t ht
    · obtain ⟨⟨κ, hκ⟩, hr2⟩ := hadm r hr
      have hxS : x ∈ SS bases rules := by
        simp only [SS, Set.mem_iUnion]; exact ⟨k, hx⟩
      by_cases hle : 2 ^ t ≤ r.1
      · refine ⟨x, hxS, r.1, r.2, ws_one hr, rfl, hle, ?_⟩
        have := le_RR hadm hr
        have h2 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        nlinarith
      · rw [not_le] at hle
        rw [hκ] at hle
        have hκt : κ < t := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hle
        have hsplit : 2 ^ t = 2 ^ (t - κ) * 2 ^ κ := by
          rw [← pow_add]; congr 1; omega
        have hxbig : (bases.sum + 1) * 2 ^ (t - κ) ≤ x := by
          by_contra hcon
          rw [not_le] at hcon
          have hpos : 0 < 2 ^ κ := by positivity
          rw [hκ] at hr2 ht
          rw [hsplit] at ht
          have : (x + 1) * 2 ^ κ ≤ (bases.sum + 1) * 2 ^ (t - κ) * 2 ^ κ :=
            Nat.mul_le_mul_right _ hcon
          nlinarith
        obtain ⟨m, hm, P', c', hw, hxe, hP1, hP2⟩ := ih x hx (t - κ) hxbig
        refine ⟨m, hm, P' * r.1, c' * r.1 + r.2, WS.snoc r hr hw, ?_, ?_, ?_⟩
        · rw [hxe]; ring
        · rw [hsplit, hκ]; exact Nat.mul_le_mul_right _ hP1
        · rw [hsplit, hκ]
          calc P' * 2 ^ κ ≤ 2 ^ (t - κ) * RR rules * 2 ^ κ := Nat.mul_le_mul_right _ hP2
            _ = 2 ^ (t - κ) * 2 ^ κ * RR rules := by ring



theorem ap_mem {bases : List ℕ} {rules : List (ℕ × ℕ)} {s d : ℕ}
    (hAP : ∀ j : ℕ, s + j * d ∈ SS bases rules) {F : ℕ} (hle : s ≤ F) (hF : F ≡ s [MOD d]) :
    F ∈ SS bases rules := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp hF.symm
  have : F = s + j * d := by rw [mul_comm]; omega
  rw [this]; exact hAP j

theorem step1 {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) {s d e o : ℕ}
    (hAP : ∀ j : ℕ, s + j * d ∈ SS bases rules) (hde : d = 2 ^ e * o) (ho : Odd o)
    (c t : ℕ) (hc : c ≡ s [MOD 2 ^ e]) (hct : c < 2 ^ t) (het : e ≤ t) :
    ∃ P, WS rules P c ∧ 2 ^ t ≤ P := by
  obtain ⟨ρ, hρ⟩ := RR_pow hadm
  have hcop : Nat.Coprime (2 ^ (t + ρ)) o := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
  have hcop2 : Nat.Coprime (2 ^ e) o := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
  obtain ⟨n0, hn0a, hn0b⟩ := Nat.chineseRemainder hcop c s
  have hopos : 0 < o := ho.pos
  set K := s + (bases.sum + 1) * 2 ^ t with hK
  set M := 2 ^ (t + ρ) with hM
  have hMpos : 0 < M := by positivity
  have hn1 : n0 + K * o * M ≡ c [MOD M] := by
    unfold Nat.ModEq; rw [Nat.add_mul_mod_self_right]; exact hn0a
  have hn2 : n0 + K * o * M ≡ s [MOD o] := by
    have e1 : K * o * M = K * M * o := by ring
    unfold Nat.ModEq; rw [e1, Nat.add_mul_mod_self_right]; exact hn0b
  have hdvd : 2 ^ e ∣ M := Nat.pow_dvd_pow 2 (by omega)
  have hne : n0 + K * o * M ≡ s [MOD 2 ^ e] := (Nat.ModEq.of_dvd hdvd hn1).trans hc
  have hnd : n0 + K * o * M ≡ s [MOD d] := by
    rw [hde]; exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨hne, hn2⟩
  have hbig : K ≤ n0 + K * o * M := by
    have : K ≤ K * o * M := by
      calc K = K * 1 * 1 := by ring
        _ ≤ K * o * M := by gcongr <;> omega
    omega
  have hnS := ap_mem hAP (by omega) hnd
  simp only [SS, Set.mem_iUnion] at hnS
  obtain ⟨k, hk⟩ := hnS
  obtain ⟨m, hm, P, c', hw, hneq, hP1, hP2⟩ :=
    cut_lemma hadm k _ hk t (by omega)
  obtain ⟨⟨a, ha⟩, hc'P⟩ := ws_inv hadm hw
  have hPM : P ∣ M := by
    rw [ha]; apply pow_dvd_of_le; rw [← ha, pow_add, ← hρ]; exact hP2
  have h1 : (n0 + K * o * M) % P = c' := by
    rw [hneq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc'P]
  have h2 : (n0 + K * o * M) % P = c := by
    rw [Nat.ModEq.of_dvd hPM hn1]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨P, ?_, hP1⟩
  rw [← h2, h1]; exact hw

theorem ws_iter {rules : List (ℕ × ℕ)} {P1 c1 : ℕ} (hw : WS rules P1 c1) :
    ∀ n : ℕ, ∃ Pn cn, WS rules Pn cn ∧ ∀ X, (fun Y => Y * P1 + c1)^[n] X = X * Pn + cn := by
  intro n
  induction n with
  | zero => exact ⟨1, 0, WS.nil, fun X => by simp⟩
  | succ n ih =>
    obtain ⟨Pn, cn, h, hX⟩ := ih
    refine ⟨Pn * P1, cn * P1 + c1, ws_comp h hw, fun X => ?_⟩
    rw [Function.iterate_succ_apply', hX]; ring

theorem iter_modEq (P1 c1 o : ℕ) :
    ∀ n X X', X ≡ X' [MOD o] → (fun Y => Y * P1 + c1)^[n] X ≡ (fun Y => Y * P1 + c1)^[n] X' [MOD o] := by
  intro n
  induction n with
  | zero => intro X X' h; simpa using h
  | succ n ih =>
    intro X X' h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((ih X X' h).mul_right P1).add_right c1

theorem iter_inj (P1 c1 o : ℕ) (hcop : Nat.Coprime o P1) :
    ∀ n X X', (fun Y => Y * P1 + c1)^[n] X ≡ (fun Y => Y * P1 + c1)^[n] X' [MOD o] → X ≡ X' [MOD o] := by
  intro n
  induction n with
  | zero => intro X X' h; simpa using h
  | succ n ih =>
    intro X X' h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have h' := ih _ _ h
    exact Nat.ModEq.cancel_right_of_coprime hcop (Nat.ModEq.add_right_cancel' c1 h')

theorem exists_period (P1 c1 o : ℕ) (hcop : Nat.Coprime o P1) (hopos : 0 < o) :
    ∃ N, 1 ≤ N ∧ (fun Y => Y * P1 + c1)^[N] 0 ≡ 0 [MOD o] := by
  have key : ∀ x y, x < y → (fun Y => Y * P1 + c1)^[x] 0 % o = (fun Y => Y * P1 + c1)^[y] 0 % o →
      ∃ N, 1 ≤ N ∧ (fun Y => Y * P1 + c1)^[N] 0 ≡ 0 [MOD o] := by
    intro x y hxy hf
    refine ⟨y - x, by omega, ?_⟩
    have e : y = x + (y - x) := by omega
    rw [e, Function.iterate_add_apply] at hf
    exact (iter_inj P1 c1 o hcop x _ _ hf.symm)
  obtain ⟨x, hx, y, hy, hne, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (o + 1)) (t := Finset.range o)
    (f := fun i => (fun Y => Y * P1 + c1)^[i] 0 % o) (by simp)
    (fun i _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt _ hopos)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x y h hf
  · exact key y x h hf.symm

theorem step2 {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) {s d e o : ℕ}
    (hAP : ∀ j : ℕ, s + j * d ∈ SS bases rules) (hde : d = 2 ^ e * o) (ho : Odd o) (ρ0 : ℕ) :
    ∃ P c, WS rules P c ∧ ∀ Y, 1 ≤ Y → Y ≡ ρ0 [MOD d] → s ≤ Y * P + c ∧ Y * P + c ≡ s [MOD d] := by
  have hcop2 : Nat.Coprime (2 ^ e) o := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
  have hopos : 0 < o := ho.pos
  obtain ⟨c1, hc1a, hc1b⟩ := Nat.chineseRemainder hcop2 s ρ0
  have hc1t : c1 < 2 ^ (c1 + e + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨P1, hw1, hP1⟩ := step1 hadm hAP hde ho c1 (c1 + e + 1) hc1a hc1t (by omega)
  obtain ⟨⟨a, ha⟩, _⟩ := ws_inv hadm hw1
  have hcopP : Nat.Coprime o P1 := by
    rw [ha]; exact (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr ho)).symm
  obtain ⟨N, hN1, hN⟩ := exists_period P1 c1 o hcopP hopos
  obtain ⟨PN, cN, hwN, hiter⟩ := ws_iter hw1 (N - 1)
  have hc2 : s % d ≡ s [MOD 2 ^ e] := by
    unfold Nat.ModEq; exact Nat.mod_mod_of_dvd s (by rw [hde]; exact dvd_mul_right _ _)
  have hst : s % d < 2 ^ (s + e + 1) :=
    lt_of_le_of_lt (Nat.mod_le s d)
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨P2, hw2, hP2⟩ := step1 hadm hAP hde ho (s % d) (s + e + 1) hc2 hst (by omega)
  obtain ⟨⟨a2, ha2⟩, _⟩ := ws_inv hadm hw2
  obtain ⟨⟨aN, haN⟩, _⟩ := ws_inv hadm hwN
  refine ⟨PN * P2, cN * P2 + s % d, ws_comp hwN hw2, ?_⟩
  intro Y hY hYρ
  have hre : Y * (PN * P2) + (cN * P2 + s % d) = (Y * PN + cN) * P2 + s % d := by ring
  rw [hre]
  have hod : o ∣ d := by rw [hde]; exact dvd_mul_left _ _
  have hZo : Y * PN + cN ≡ 0 [MOD o] := by
    rw [← hiter]
    have h1 := iter_modEq P1 c1 o (N - 1) Y ρ0 (Nat.ModEq.of_dvd hod hYρ)
    have h2 := iter_modEq P1 c1 o (N - 1) ρ0 c1 hc1b.symm
    have h3 : (fun Y => Y * P1 + c1)^[N - 1] c1 = (fun Y => Y * P1 + c1)^[N] 0 := by
      have e : N = N - 1 + 1 := by omega
      conv_rhs => rw [e, Function.iterate_succ_apply]
      simp
    rw [h3] at h2
    exact (h1.trans h2).trans hN
  have hFo : (Y * PN + cN) * P2 + s % d ≡ s % d [MOD o] := by
    have := (hZo.mul_right P2).add_right (s % d)
    simpa using this
  have h2e : 2 ^ e ∣ P2 := by
    rw [ha2]; apply pow_dvd_of_le; rw [← ha2]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hP2
  have hFe : (Y * PN + cN) * P2 + s % d ≡ s % d [MOD 2 ^ e] := by
    have := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h2e (Y * PN + cN))).add_right (s % d)
    simpa using this
  have hFd : (Y * PN + cN) * P2 + s % d ≡ s % d [MOD d] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨hFe, hFo⟩
    rwa [← hde] at this
  refine ⟨?_, hFd.trans (Nat.mod_modEq s d)⟩
  have hPN : 1 ≤ PN := by rw [haN]; exact Nat.one_le_two_pow
  have hZ : 1 ≤ Y * PN + cN := by nlinarith
  have hs : s < 2 ^ (s + e + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have : P2 ≤ (Y * PN + cN) * P2 := Nat.le_mul_of_pos_left _ hZ
  omega

theorem step3 {bases : List ℕ} {rules : List (ℕ × ℕ)} (hadm : Adm rules) {s d e o : ℕ}
    (hAP : ∀ j : ℕ, s + j * d ∈ SS bases rules) (hde : d = 2 ^ e * o) (ho : Odd o) :
    ∀ l : List ℕ, ∃ P c, WS rules P c ∧ ∀ X, 1 ≤ X → X % d ∈ l → X * P + c ∈ SS bases rules := by
  intro l
  induction l with
  | nil => exact ⟨1, 0, WS.nil, fun X _ h => by simp at h⟩
  | cons ρ l ih =>
    obtain ⟨P', c', hw', hall⟩ := ih
    obtain ⟨P2, c2, hw2, hgood⟩ := step2 hadm hAP hde ho (ρ * P' + c')
    obtain ⟨⟨a', ha'⟩, _⟩ := ws_inv hadm hw'
    refine ⟨P' * P2, c' * P2 + c2, ws_comp hw' hw2, ?_⟩
    intro X hX hmem
    have hre : X * (P' * P2) + (c' * P2 + c2) = (X * P' + c') * P2 + c2 := by ring
    rw [hre]
    rcases List.mem_cons.mp hmem with h | h
    · have hXρ : X ≡ ρ [MOD d] := by
        unfold Nat.ModEq; rw [← h, Nat.mod_mod]
      have hP' : 1 ≤ P' := by rw [ha']; exact Nat.one_le_two_pow
      obtain ⟨g1, g2⟩ := hgood (X * P' + c') (by nlinarith) ((hXρ.mul_right P').add_right c')
      exact ap_mem hAP g1 g2
    · exact ws_closure hw2 (hall X hX h)

theorem H1 (bases : List ℕ) (rules : List (ℕ × ℕ)) (hadm : Adm rules)
    (h : HasInfiniteProgression bases rules) : ∃ L c : ℕ, c < 2 ^ L ∧ Good bases rules L c := by
  obtain ⟨s, d, hd, hAP⟩ := h
  obtain ⟨e, o, ho, hde⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨P, c, hw, hall⟩ := step3 hadm (bases := bases) (s := s) (d := d) hAP hde ho (List.range d)
  obtain ⟨⟨L, hL⟩, hcP⟩ := ws_inv hadm hw
  refine ⟨L, c, hL ▸ hcP, fun X hX => ?_⟩
  rw [← hL]
  exact hall X hX (List.mem_range.mpr (Nat.mod_lt _ hd))

end OMA.Aux403416
namespace OMA.Aux403416

theorem good_has {bases : List ℕ} {rules : List (ℕ × ℕ)} {L c : ℕ} (hg : Good bases rules L c) :
    HasInfiniteProgression bases rules :=
  ⟨1 * 2 ^ L + c, 2 ^ L, by positivity, fun j => by
    have := hg (1 + j) (by omega)
    have e : 1 * 2 ^ L + c + j * 2 ^ L = (1 + j) * 2 ^ L + c := by ring
    rw [e]; exact this⟩

end OMA.Aux403416

theorem OMA.solution : type_of% @OMA.S_mo_403416.main := by
  refine ⟨OMA.Aux403416.decider, OMA.Aux403416.decider_computable, ?_⟩
  intro bases rules hadm
  rw [OMA.Aux403416.decider_iff, OMA.Aux403416.GG_iff hadm]
  constructor
  · rintro ⟨L, c, _, hg⟩
    exact OMA.Aux403416.good_has hg
  · intro h
    exact OMA.Aux403416.H1 bases rules hadm h
