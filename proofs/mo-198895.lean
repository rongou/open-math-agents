import OMAStatements.S_mo_198895
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

namespace OMA.S_mo_198895.Proof

open Filter OMA.S_mo_198895
open scoped Asymptotics BigOperators

/-! ### 1. Execution & Code-Block Helpers -/

def Runs (prog : List Instruction) (k : ℕ) (v : ℕ → Vector) (target : Vector)
    (t : ℕ) (s₁ s₂ : State) : Prop :=
  (step prog k v target)^[t] s₁ = s₂

lemma Runs.refl {prog k v target s} : Runs prog k v target 0 s s := rfl

lemma Runs.trans {prog k v target t₁ t₂ s₁ s₂ s₃}
    (h₁ : Runs prog k v target t₁ s₁ s₂)
    (h₂ : Runs prog k v target t₂ s₂ s₃) :
    Runs prog k v target (t₁ + t₂) s₁ s₃ := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

noncomputable def execIns (k : ℕ) (v : ℕ → Vector) (target : Vector)
    (ins : Instruction) (s : State) : State :=
  match ins with
  | .natConst d a => s.putNat d a
  | .natAdd d a b => s.putNat d (s.natReg a + s.natReg b)
  | .natSub d a b => s.putNat d (s.natReg a - s.natReg b)
  | .natLoad d a => s.putNat d (s.natReg (s.natReg a))
  | .natStore a b => s.putNat (s.natReg a) (s.natReg b)
  | .realAdd d a b => s.putReal d (s.realReg a + s.realReg b)
  | .realSub d a b => s.putReal d (s.realReg a - s.realReg b)
  | .realLoad d a => s.putReal d (s.realReg (s.natReg a))
  | .realStore a b => s.putReal (s.natReg a) (s.realReg b)
  | .readPoint d i c => s.putReal d (if s.natReg i < k then v (s.natReg i) c else 0)
  | .readTarget d c => s.putReal d (target c)
  | .output a b =>
    { s with pc := s.pc + 1, result := Function.update s.result (s.natReg a) (s.natReg b) }
  | .jump j => { s with pc := j }
  | .ifNatLE a b j l => { s with pc := if s.natReg a ≤ s.natReg b then j else l }
  | .ifRealLE a b j l => { s with pc := if s.realReg a ≤ s.realReg b then j else l }
  | .accept => s
  | .reject => s

lemma step_of_getElem? {prog k v target s ins}
    (h : prog[s.pc]? = some ins) :
    step prog k v target s = execIns k v target ins s := by
  unfold step execIns
  rw [h]
  cases ins <;> rfl

lemma Runs.step_ins {prog k v target s ins}
    (h : prog[s.pc]? = some ins) :
    Runs prog k v target 1 s (execIns k v target ins s) := by
  unfold Runs
  simpa using step_of_getElem? h

lemma Runs.exists_trans {prog k v target s₁ s₂} {P : State → Prop} {B₁ B₂ : ℕ}
    (h₁ : ∃ t₁ ≤ B₁, Runs prog k v target t₁ s₁ s₂)
    (h₂ : ∃ t₂ ≤ B₂, ∃ s₃, Runs prog k v target t₂ s₂ s₃ ∧ P s₃) :
    ∃ t ≤ B₁ + B₂, ∃ s₃, Runs prog k v target t s₁ s₃ ∧ P s₃ := by
  rcases h₁ with ⟨t₁, ht₁, hr₁⟩
  rcases h₂ with ⟨t₂, ht₂, s₃, hr₂, hp⟩
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, s₃, hr₁.trans hr₂, hp⟩

@[simp] lemma putNat_pc (s : State) (d a : ℕ) : (s.putNat d a).pc = s.pc + 1 := rfl
@[simp] lemma putNat_natReg_self (s : State) (d a : ℕ) : (s.putNat d a).natReg d = a := by
  simp [State.putNat]
@[simp] lemma putNat_natReg_ne (s : State) {d r : ℕ} (a : ℕ) (h : r ≠ d) :
    (s.putNat d a).natReg r = s.natReg r := by
  simp [State.putNat, h]
@[simp] lemma putNat_realReg (s : State) (d a : ℕ) : (s.putNat d a).realReg = s.realReg := rfl
@[simp] lemma putNat_result (s : State) (d a : ℕ) : (s.putNat d a).result = s.result := rfl

@[simp] lemma putReal_pc (s : State) (d : ℕ) (a : ℝ) : (s.putReal d a).pc = s.pc + 1 := rfl
@[simp] lemma putReal_realReg_self (s : State) (d : ℕ) (a : ℝ) : (s.putReal d a).realReg d = a := by
  simp [State.putReal]
@[simp] lemma putReal_realReg_ne (s : State) {d r : ℕ} (a : ℝ) (h : r ≠ d) :
    (s.putReal d a).realReg r = s.realReg r := by
  simp [State.putReal, h]
@[simp] lemma putReal_natReg (s : State) (d : ℕ) (a : ℝ) : (s.putReal d a).natReg = s.natReg := rfl
@[simp] lemma putReal_result (s : State) (d : ℕ) (a : ℝ) : (s.putReal d a).result = s.result := rfl

def CodeAt (prog : List Instruction) (base : ℕ) (blk : List Instruction) : Prop :=
  ∀ i < blk.length, prog[base + i]? = blk[i]?

lemma codeAt_self (blk : List Instruction) : CodeAt blk 0 blk := by
  intro i _; simp

lemma codeAt_append_left {a b blk : List Instruction} {base : ℕ}
    (h : CodeAt a base blk) (hb : base + blk.length ≤ a.length) :
    CodeAt (a ++ b) base blk := by
  intro i hi
  rw [List.getElem?_append_left (by omega)]
  exact h i hi

lemma codeAt_append_right {a b blk : List Instruction} {base : ℕ}
    (h : CodeAt b base blk) :
    CodeAt (a ++ b) (a.length + base) blk := by
  intro i hi
  rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  exact h i hi

/-! ### 2. Pure-Math Helpers -/

lemma valid_exists_strictMono {k n : ℕ} {v : ℕ → Vector} {target : Vector}
    (h : ∃ f, Valid k n v target f) :
    ∃ g : Fin n → ℕ, StrictMono g ∧ (∀ i, g i < k) ∧ ∀ c, target c ≤ ∑ i, v (g i) c := by
  rcases h with ⟨f, hinj, hlt, hsum⟩
  let S : Finset ℕ := Finset.univ.image f
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let e : Fin n ↪o ℕ := S.orderEmbOfFin hcard
  refine ⟨e, e.strictMono, ?_, ?_⟩
  · intro i
    have hmem : e i ∈ S := Finset.orderEmbOfFin_mem S hcard i
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [← hj]
    exact hlt j
  · intro c
    have heq : ∑ i : Fin n, v (e i) c = ∑ i : Fin n, v (f i) c := by
      have h1 : ∑ i : Fin n, v (e i) c = ∑ x ∈ S, v x c := by
        rw [← Finset.sum_image (f := fun x => v x c) (g := fun i : Fin n => e i)
          (fun a _ b _ hab => e.injective hab)]
        congr 1
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hcard i
        · intro hx
          have hr : x ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin S hcard]; exact hx
          exact hr
      have h2 : ∑ x ∈ S, v x c = ∑ i : Fin n, v (f i) c :=
        Finset.sum_image (fun a _ b _ hab => hinj hab)
      exact h1.trans h2
    rw [heq]
    exact hsum c

lemma valid_implies_le {k n : ℕ} {v : ℕ → Vector} {target : Vector}
    (h : ∃ f, Valid k n v target f) : n ≤ k := by
  rcases h with ⟨f, hinj, hlt, _⟩
  let f' : Fin n → Fin k := fun i => ⟨f i, hlt i⟩
  have hinj' : Function.Injective f' := by
    intro a b hab
    exact hinj (congrArg Fin.val hab)
  have hcard := Fintype.card_le_of_injective f' hinj'
  simpa using hcard

lemma bound_isLittleO (C : ℕ) :
    (fun k : ℕ => ((C * (k + 1) ^ 4 * (Nat.sqrt k + 2) : ℕ) : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ) ^ 5) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt ((48 * (C : ℝ) + 1) / c)
  filter_upwards [Filter.eventually_ge_atTop (max 4 (M * M))] with k hk
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : M * M ≤ k := le_trans (le_max_right _ _) hk
  have hsqrt_le : (Nat.sqrt k : ℝ) + 2 ≤ 3 * (Nat.sqrt k : ℝ) := by
    have h2 : 2 ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; omega
    have h2' : (2 : ℝ) ≤ Nat.sqrt k := by exact_mod_cast h2
    linarith
  have hsqrt_ge : M ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; exact hkM
  have hsq : (Nat.sqrt k : ℝ) * (Nat.sqrt k : ℝ) ≤ (k : ℝ) := by
    have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    exact_mod_cast h1
  have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hsqrt_pos : (0 : ℝ) < Nat.sqrt k := by
    have h2 : 2 ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; omega
    exact_mod_cast (by omega : 0 < Nat.sqrt k)
  have hM_le_sqrt : (M : ℝ) ≤ Nat.sqrt k := by exact_mod_cast hsqrt_ge
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  have hstep1 : (C : ℝ) * ((k : ℝ) + 1) ^ 4 * ((Nat.sqrt k : ℝ) + 2) ≤
      48 * (C : ℝ) * (k : ℝ) ^ 4 * (Nat.sqrt k : ℝ) := by
    have hpow : ((k : ℝ) + 1) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hk1 4
    have h1 : (C : ℝ) * ((k : ℝ) + 1) ^ 4 ≤ (C : ℝ) * (2 * (k : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : (C : ℝ) * ((k : ℝ) + 1) ^ 4 * ((Nat.sqrt k : ℝ) + 2) ≤
        ((C : ℝ) * (2 * (k : ℝ)) ^ 4) * (3 * (Nat.sqrt k : ℝ)) :=
      mul_le_mul h1 hsqrt_le (by positivity) (by positivity)
    calc (C : ℝ) * ((k : ℝ) + 1) ^ 4 * ((Nat.sqrt k : ℝ) + 2)
        ≤ ((C : ℝ) * (2 * (k : ℝ)) ^ 4) * (3 * (Nat.sqrt k : ℝ)) := h2
      _ = 48 * (C : ℝ) * (k : ℝ) ^ 4 * (Nat.sqrt k : ℝ) := by ring
  have hstep2 : 48 * (C : ℝ) * (k : ℝ) ^ 4 * (Nat.sqrt k : ℝ) ≤ c * (k : ℝ) ^ 5 := by
    have h48 : 48 * (C : ℝ) ≤ c * (M : ℝ) := by
      have h1 : (48 * (C : ℝ) + 1) < (M : ℝ) * c := (div_lt_iff₀ hc).mp hM
      linarith
    have h48' : 48 * (C : ℝ) ≤ c * (Nat.sqrt k : ℝ) :=
      le_trans h48 (mul_le_mul_of_nonneg_left hM_le_sqrt hc.le)
    have hmul : 48 * (C : ℝ) * (Nat.sqrt k : ℝ) ≤ c * ((Nat.sqrt k : ℝ) * (Nat.sqrt k : ℝ)) := by
      calc 48 * (C : ℝ) * (Nat.sqrt k : ℝ)
          ≤ (c * (Nat.sqrt k : ℝ)) * (Nat.sqrt k : ℝ) :=
            mul_le_mul_of_nonneg_right h48' hsqrt_pos.le
        _ = c * ((Nat.sqrt k : ℝ) * (Nat.sqrt k : ℝ)) := by ring
    have hmul2 : 48 * (C : ℝ) * (Nat.sqrt k : ℝ) ≤ c * (k : ℝ) :=
      le_trans hmul (mul_le_mul_of_nonneg_left hsq hc.le)
    calc 48 * (C : ℝ) * (k : ℝ) ^ 4 * (Nat.sqrt k : ℝ)
        = (48 * (C : ℝ) * (Nat.sqrt k : ℝ)) * (k : ℝ) ^ 4 := by ring
      _ ≤ (c * (k : ℝ)) * (k : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hmul2 (by positivity)
      _ = c * (k : ℝ) ^ 5 := by ring
  exact le_trans hstep1 hstep2


/-! ### Register & Label Constants -/

/-! ### Program Blocks -/

def blk_init : List Instruction := [
  .natConst 2 0,
  .natConst 3 1,
  .natConst 5 4,
  .natConst 4 5,
  .readTarget 1 0,
  .readTarget 2 1,
  .readTarget 3 2,
  .ifNatLE 1 2 8 11,
  .ifRealLE 1 0 9 298,
  .ifRealLE 2 0 10 298,
  .ifRealLE 3 0 297 298,
  .ifNatLE 1 0 12 298,
  .ifNatLE 1 4 13 14,
  .ifNatLE 4 1 63 14
]

def blk_gen : List Instruction := [
  .natConst 6 50,
  .natConst 14 0,
  .ifNatLE 1 14 21 17,
  .natAdd 18 6 14,
  .natStore 18 14,
  .natAdd 14 14 3,
  .jump 16,
  .realSub 4 0 0,
  .realSub 5 0 0,
  .realSub 6 0 0,
  .natConst 14 0,
  .ifNatLE 1 14 36 26,
  .natAdd 18 6 14,
  .natLoad 19 18,
  .readPoint 10 19 0,
  .realAdd 4 4 10,
  .readPoint 10 19 1,
  .realAdd 5 5 10,
  .readPoint 10 19 2,
  .realAdd 6 6 10,
  .natAdd 14 14 3,
  .jump 25,
  .ifRealLE 1 4 37 46,
  .ifRealLE 2 5 38 46,
  .ifRealLE 3 6 39 46,
  .natConst 14 0,
  .ifNatLE 1 14 297 41,
  .natAdd 18 6 14,
  .natLoad 19 18,
  .output 14 19,
  .natAdd 14 14 3,
  .jump 40,
  .natAdd 16 1 2,
  .ifNatLE 16 2 298 48,
  .natSub 16 16 3,
  .natAdd 18 6 16,
  .natLoad 19 18,
  .natAdd 20 19 1,
  .natAdd 21 0 16,
  .ifNatLE 21 20 47 54,
  .natAdd 19 19 3,
  .natStore 18 19,
  .natAdd 14 16 3,
  .ifNatLE 1 14 21 58,
  .natAdd 19 19 3,
  .natAdd 18 6 14,
  .natStore 18 19,
  .natAdd 14 14 3,
  .jump 57
]

def blk_n5_setup : List Instruction := [
  .natConst 6 50,
  .natAdd 7 6 0,
  .natAdd 8 7 0,
  .natAdd 9 8 0,
  .natAdd 11 0 3,
  .natAdd 10 9 11,
  .natConst 12 1,
  .natConst 13 1,
  .ifNatLE 0 13 77 72,
  .natAdd 13 13 12,
  .natAdd 13 13 12,
  .natAdd 13 13 3,
  .natAdd 12 12 3,
  .jump 71,
  .natConst 14 0,
  .ifNatLE 0 14 85 79,
  .natAdd 18 6 14,
  .natStore 18 14,
  .natAdd 18 7 14,
  .natStore 18 14,
  .natAdd 14 14 3,
  .jump 78
]

def blk_sortx : List Instruction := [
  .natConst 14 0,
  .ifNatLE 0 14 103 87,
  .natConst 15 0,
  .natAdd 18 15 3,
  .ifNatLE 0 18 101 90,
  .natAdd 19 6 15,
  .natAdd 20 6 18,
  .natLoad 16 19,
  .natLoad 17 20,
  .readPoint 10 16 0,
  .readPoint 11 17 0,
  .ifRealLE 10 11 99 97,
  .natStore 19 17,
  .natStore 20 16,
  .natAdd 15 15 3,
  .jump 88,
  .natAdd 14 14 3,
  .jump 86
]

def blk_sorty : List Instruction := [
  .natConst 14 0,
  .ifNatLE 0 14 125 105,
  .natConst 15 0,
  .natAdd 18 15 3,
  .ifNatLE 0 18 123 108,
  .natAdd 19 7 15,
  .natAdd 20 7 18,
  .natLoad 16 19,
  .natLoad 17 20,
  .natAdd 21 6 16,
  .natLoad 21 21,
  .readPoint 10 21 1,
  .natAdd 21 6 17,
  .natLoad 21 21,
  .readPoint 11 21 1,
  .ifRealLE 10 11 121 119,
  .natStore 19 17,
  .natStore 20 16,
  .natAdd 15 15 3,
  .jump 106,
  .natAdd 14 14 3,
  .jump 104
]

def blk_ry_roff : List Instruction := [
  .natConst 14 0,
  .ifNatLE 0 14 133 127,
  .natAdd 18 7 14,
  .natLoad 19 18,
  .natAdd 20 8 19,
  .natStore 20 14,
  .natAdd 14 14 3,
  .jump 126,
  .natConst 14 0,
  .natAdd 18 10 2,
  .ifNatLE 11 14 141 136,
  .natAdd 19 9 14,
  .natStore 19 18,
  .natAdd 18 18 11,
  .natAdd 14 14 3,
  .jump 135
]

def blk_best : List Instruction := [
  .natAdd 18 9 0,
  .natLoad 18 18,
  .natConst 15 0,
  .ifNatLE 11 15 149 145,
  .natAdd 19 18 15,
  .natStore 19 0,
  .natAdd 15 15 3,
  .jump 144,
  .natAdd 14 0 2,
  .ifNatLE 14 2 175 151,
  .natSub 14 14 3,
  .natAdd 18 8 14,
  .natLoad 16 18,
  .natAdd 18 6 14,
  .natLoad 18 18,
  .readPoint 10 18 2,
  .natAdd 18 9 14,
  .natLoad 19 18,
  .natAdd 20 19 11,
  .natConst 15 0,
  .ifNatLE 11 15 150 162,
  .natAdd 21 20 15,
  .natLoad 17 21,
  .ifNatLE 15 16 165 171,
  .ifNatLE 0 17 170 166,
  .natAdd 21 6 17,
  .natLoad 21 21,
  .readPoint 11 21 2,
  .ifRealLE 10 11 171 170,
  .natAdd 17 14 2,
  .natAdd 21 19 15,
  .natStore 21 17,
  .natAdd 15 15 3,
  .jump 161
]

def blk_quad : List Instruction := [
  .natConst 22 0,
  .ifNatLE 0 22 298 177,
  .natAdd 23 22 3,
  .ifNatLE 0 23 295 179,
  .natAdd 24 23 3,
  .ifNatLE 0 24 293 181,
  .natAdd 25 24 3,
  .ifNatLE 0 25 291 183,
  .realSub 7 1 0,
  .realSub 8 2 0,
  .realSub 9 3 0,
  .natAdd 18 6 22,
  .natLoad 19 18,
  .readPoint 10 19 0,
  .realSub 7 7 10,
  .readPoint 10 19 1,
  .realSub 8 8 10,
  .readPoint 10 19 2,
  .realSub 9 9 10,
  .natAdd 18 6 23,
  .natLoad 19 18,
  .readPoint 10 19 0,
  .realSub 7 7 10,
  .readPoint 10 19 1,
  .realSub 8 8 10,
  .readPoint 10 19 2,
  .realSub 9 9 10,
  .natAdd 18 6 24,
  .natLoad 19 18,
  .readPoint 10 19 0,
  .realSub 7 7 10,
  .readPoint 10 19 1,
  .realSub 8 8 10,
  .readPoint 10 19 2,
  .realSub 9 9 10,
  .natAdd 18 6 25,
  .natLoad 19 18,
  .readPoint 10 19 0,
  .realSub 7 7 10,
  .readPoint 10 19 1,
  .realSub 8 8 10,
  .readPoint 10 19 2,
  .realSub 9 9 10,
  .natConst 26 0,
  .natAdd 18 26 12,
  .ifNatLE 18 0 221 228,
  .natSub 19 18 3,
  .natAdd 20 6 19,
  .natLoad 20 20,
  .readPoint 10 20 0,
  .ifRealLE 7 10 228 226,
  .natAdd 26 18 2,
  .jump 219,
  .ifNatLE 0 26 235 229,
  .natAdd 20 6 26,
  .natLoad 20 20,
  .readPoint 10 20 0,
  .ifRealLE 7 10 235 233,
  .natAdd 26 26 3,
  .jump 228,
  .natAdd 18 25 3,
  .ifNatLE 26 18 237 238,
  .natAdd 26 18 2,
  .natConst 27 0,
  .natAdd 18 27 12,
  .ifNatLE 18 0 241 250,
  .natSub 19 18 3,
  .natAdd 20 7 19,
  .natLoad 20 20,
  .natAdd 20 6 20,
  .natLoad 20 20,
  .readPoint 10 20 1,
  .ifRealLE 8 10 250 248,
  .natAdd 27 18 2,
  .jump 239,
  .ifNatLE 0 27 259 251,
  .natAdd 20 7 27,
  .natLoad 20 20,
  .natAdd 20 6 20,
  .natLoad 20 20,
  .readPoint 10 20 1,
  .ifRealLE 8 10 259 257,
  .natAdd 27 27 3,
  .jump 250,
  .natAdd 18 9 26,
  .natLoad 19 18,
  .natAdd 19 19 27,
  .natLoad 28 19,
  .ifNatLE 0 28 289 264,
  .natAdd 18 6 28,
  .natLoad 19 18,
  .readPoint 10 19 2,
  .ifRealLE 9 10 268 289,
  .natConst 14 0,
  .natAdd 18 6 22,
  .natLoad 19 18,
  .output 14 19,
  .natConst 14 1,
  .natAdd 18 6 23,
  .natLoad 19 18,
  .output 14 19,
  .natConst 14 2,
  .natAdd 18 6 24,
  .natLoad 19 18,
  .output 14 19,
  .natConst 14 3,
  .natAdd 18 6 25,
  .natLoad 19 18,
  .output 14 19,
  .natConst 14 4,
  .natAdd 18 6 28,
  .natLoad 19 18,
  .output 14 19,
  .jump 297,
  .natAdd 25 25 3,
  .jump 182,
  .natAdd 24 24 3,
  .jump 180,
  .natAdd 23 23 3,
  .jump 178,
  .natAdd 22 22 3,
  .jump 176
]

def blk_halt : List Instruction := [
  .accept,
  .reject
]

def prog : List Instruction := blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff ++ blk_best ++ blk_quad ++ blk_halt

/-! ### 3. Stepping Helpers -/

lemma len_init : blk_init.length = 14 := rfl
lemma len_gen : blk_gen.length = 49 := rfl
lemma len_n5_setup : blk_n5_setup.length = 22 := rfl
lemma len_sortx : blk_sortx.length = 18 := rfl
lemma len_sorty : blk_sorty.length = 22 := rfl
lemma len_ry_roff : blk_ry_roff.length = 16 := rfl
lemma len_best : blk_best.length = 34 := rfl
lemma len_quad : blk_quad.length = 122 := rfl
lemma len_halt : blk_halt.length = 2 := rfl

lemma codeAt_halt : CodeAt prog 297 blk_halt := by
  unfold prog
  have h := codeAt_append_right (a := blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++
    blk_sorty ++ blk_ry_roff ++ blk_best ++ blk_quad) (codeAt_self blk_halt)
  have hlen : (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++
    blk_sorty ++ blk_ry_roff ++ blk_best ++ blk_quad).length + 0 = 297 := by
    simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx,
      len_sorty, len_ry_roff, len_best, len_quad]
  rwa [hlen] at h

lemma prog_accept : prog[297]? = some .accept := by
  have h := codeAt_halt 0 (by rw [len_halt]; omega)
  simpa [blk_halt] using h

lemma prog_reject : prog[298]? = some .reject := by
  have h := codeAt_halt 1 (by rw [len_halt]; omega)
  simpa [blk_halt] using h

lemma correctAnswer_accept {k n : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hpc : s.pc = 297) (hv : Valid k n v target (fun i => s.result i.val)) :
    CorrectAnswer prog k n v target s := by
  unfold CorrectAnswer
  rw [hpc, prog_accept]
  exact hv

lemma correctAnswer_reject {k n : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hpc : s.pc = 298) (hno : ¬ ∃ f, Valid k n v target f) :
    CorrectAnswer prog k n v target s := by
  unfold CorrectAnswer
  rw [hpc, prog_reject]
  exact hno

lemma step_at {k : ℕ} {v : ℕ → Vector} {target : Vector} (s : State) {pc : ℕ} {ins : Instruction}
    (hpc : s.pc = pc) (h : prog[pc]? = some ins) :
    Runs prog k v target 1 s (execIns k v target ins s) := by
  apply Runs.step_ins
  rw [hpc]; exact h

/-! ### 4. Init & Dispatch (`blk_init`) -/

structure InitEnv (k n : ℕ) (target : Vector) (s : State) : Prop where
  hk : s.natReg 0 = k
  hn : s.natReg 1 = n
  h0 : s.natReg 2 = 0
  h1 : s.natReg 3 = 1
  h4 : s.natReg 5 = 4
  h5 : s.natReg 4 = 5
  hf0 : s.realReg 0 = 0
  htx : s.realReg 1 = target 0
  hty : s.realReg 2 = target 1
  htz : s.realReg 3 = target 2

lemma InitEnv.with_pc {k n : ℕ} {target : Vector} {s : State} (h : InitEnv k n target s) (p : ℕ) :
    InitEnv k n target { s with pc := p } :=
  ⟨h.hk, h.hn, h.h0, h.h1, h.h4, h.h5, h.hf0, h.htx, h.hty, h.htz⟩

lemma run_init_prefix (k n : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∃ s, Runs prog k v target 7 (start k n) s ∧ s.pc = 7 ∧ InitEnv k n target s := by
  let s0 := start k n
  have h1 : Runs prog k v target 1 s0 (s0.putNat 2 0) :=
    step_at s0 (pc := 0) rfl rfl
  let s1 := s0.putNat 2 0
  have h2 : Runs prog k v target 1 s1 (s1.putNat 3 1) :=
    step_at s1 (pc := 1) rfl rfl
  let s2 := s1.putNat 3 1
  have h3 : Runs prog k v target 1 s2 (s2.putNat 5 4) :=
    step_at s2 (pc := 2) rfl rfl
  let s3 := s2.putNat 5 4
  have h4 : Runs prog k v target 1 s3 (s3.putNat 4 5) :=
    step_at s3 (pc := 3) rfl rfl
  let s4 := s3.putNat 4 5
  have h5 : Runs prog k v target 1 s4 (s4.putReal 1 (target 0)) :=
    step_at s4 (pc := 4) rfl rfl
  let s5 := s4.putReal 1 (target 0)
  have h6 : Runs prog k v target 1 s5 (s5.putReal 2 (target 1)) :=
    step_at s5 (pc := 5) rfl rfl
  let s6 := s5.putReal 2 (target 1)
  have h7 : Runs prog k v target 1 s6 (s6.putReal 3 (target 2)) :=
    step_at s6 (pc := 6) rfl rfl
  let s7 := s6.putReal 3 (target 2)
  refine ⟨s7, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7, rfl, ?_⟩
  constructor <;> simp [s7, s6, s5, s4, s3, s2, s1, s0, start]

lemma run_init_zero (k : ℕ) (v : ℕ → Vector) (target : Vector) {s : State}
    (hpc : s.pc = 7) (henv : InitEnv k 0 target s) :
    ∃ t s', Runs prog k v target t s s' ∧ CorrectAnswer prog k 0 v target s' := by
  have hstep1 : Runs prog k v target 1 s { s with pc := 8 } := by
    have h := step_at (k := k) (v := v) (target := target) s (pc := 7) hpc rfl
    simpa [execIns, henv.hn, henv.h0] using h
  let s1 := { s with pc := 8 }
  by_cases h0 : target 0 ≤ 0
  · have hstep2 : Runs prog k v target 1 s1 { s1 with pc := 9 } := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 8) rfl rfl
      simpa [execIns, s1, henv.htx, henv.hf0, h0] using h
    let s2 := { s1 with pc := 9 }
    by_cases h1 : target 1 ≤ 0
    · have hstep3 : Runs prog k v target 1 s2 { s2 with pc := 10 } := by
        have h := step_at (k := k) (v := v) (target := target) s2 (pc := 9) rfl rfl
        simpa [execIns, s2, s1, henv.hty, henv.hf0, h1] using h
      let s3 := { s2 with pc := 10 }
      by_cases h2 : target 2 ≤ 0
      · have hstep4 : Runs prog k v target 1 s3 { s3 with pc := 297 } := by
          have h := step_at (k := k) (v := v) (target := target) s3 (pc := 10) rfl rfl
          simpa [execIns, s3, s2, s1, henv.htz, henv.hf0, h2] using h
        refine ⟨_, _, ((hstep1.trans hstep2).trans hstep3).trans hstep4,
          correctAnswer_accept rfl ⟨?_, ?_, ?_⟩⟩
        · intro a; exact Fin.elim0 a
        · intro a; exact Fin.elim0 a
        · intro c; fin_cases c <;> simpa using ‹_›
      · have hstep4 : Runs prog k v target 1 s3 { s3 with pc := 298 } := by
          have h := step_at (k := k) (v := v) (target := target) s3 (pc := 10) rfl rfl
          simpa [execIns, s3, s2, s1, henv.htz, henv.hf0, h2] using h
        refine ⟨_, _, ((hstep1.trans hstep2).trans hstep3).trans hstep4,
          correctAnswer_reject rfl ?_⟩
        rintro ⟨f, _, _, hsum⟩; exact h2 (by simpa using hsum 2)
    · have hstep3 : Runs prog k v target 1 s2 { s2 with pc := 298 } := by
        have h := step_at (k := k) (v := v) (target := target) s2 (pc := 9) rfl rfl
        simpa [execIns, s2, s1, henv.hty, henv.hf0, h1] using h
      refine ⟨_, _, (hstep1.trans hstep2).trans hstep3, correctAnswer_reject rfl ?_⟩
      rintro ⟨f, _, _, hsum⟩; exact h1 (by simpa using hsum 1)
  · have hstep2 : Runs prog k v target 1 s1 { s1 with pc := 298 } := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 8) rfl rfl
      simpa [execIns, s1, henv.htx, henv.hf0, h0] using h
    refine ⟨_, _, hstep1.trans hstep2, correctAnswer_reject rfl ?_⟩
    rintro ⟨f, _, _, hsum⟩; exact h0 (by simpa using hsum 0)

lemma run_init_gt (k n : ℕ) (v : ℕ → Vector) (target : Vector) {s : State}
    (hpc : s.pc = 7) (henv : InitEnv k n target s) (hn0 : 0 < n) (hgt : k < n) :
    ∃ t ≤ 2, ∃ s', Runs prog k v target t s s' ∧ CorrectAnswer prog k n v target s' := by
  have hstep1 : Runs prog k v target 1 s { s with pc := 11 } := by
    have h := step_at (k := k) (v := v) (target := target) s (pc := 7) hpc rfl
    have hne : ¬ n ≤ 0 := by omega
    simpa [execIns, henv.hn, henv.h0, hne] using h
  let s1 := { s with pc := 11 }
  have hstep2 : Runs prog k v target 1 s1 { s1 with pc := 298 } := by
    have h := step_at (k := k) (v := v) (target := target) s1 (pc := 11) rfl rfl
    have hne : ¬ n ≤ k := by omega
    simpa [execIns, s1, henv.hn, henv.hk, hne] using h
  refine ⟨2, le_rfl, _, hstep1.trans hstep2, correctAnswer_reject rfl ?_⟩
  intro hv
  have := valid_implies_le hv
  omega

lemma run_init_to_gen (k n : ℕ) (v : ℕ → Vector) (target : Vector) {s : State}
    (hpc : s.pc = 7) (henv : InitEnv k n target s) (hn0 : 0 < n) (hle : n ≤ k) (hne5 : n ≠ 5) :
    ∃ t s', Runs prog k v target t s s' ∧ s'.pc = 14 ∧ InitEnv k n target s' := by
  have hstep1 : Runs prog k v target 1 s { s with pc := 11 } := by
    have h := step_at (k := k) (v := v) (target := target) s (pc := 7) hpc rfl
    have hne : ¬ n ≤ 0 := by omega
    simpa [execIns, henv.hn, henv.h0, hne] using h
  let s1 := { s with pc := 11 }
  have hstep2 : Runs prog k v target 1 s1 { s1 with pc := 12 } := by
    have h := step_at (k := k) (v := v) (target := target) s1 (pc := 11) rfl rfl
    simpa [execIns, s1, henv.hn, henv.hk, hle] using h
  let s2 := { s1 with pc := 12 }
  by_cases h5 : n ≤ 5
  · have hstep3 : Runs prog k v target 1 s2 { s2 with pc := 13 } := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 12) rfl rfl
      simpa [execIns, s2, s1, henv.hn, henv.h5, h5] using h
    let s3 := { s2 with pc := 13 }
    have hstep4 : Runs prog k v target 1 s3 { s3 with pc := 14 } := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 13) rfl rfl
      have hne : ¬ 5 ≤ n := by omega
      simpa [execIns, s3, s2, s1, henv.hn, henv.h5, hne] using h
    refine ⟨_, _, ((hstep1.trans hstep2).trans hstep3).trans hstep4, rfl,
      (((henv.with_pc _).with_pc _).with_pc _).with_pc _⟩
  · have hstep3 : Runs prog k v target 1 s2 { s2 with pc := 14 } := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 12) rfl rfl
      simpa [execIns, s2, s1, henv.hn, henv.h5, h5] using h
    refine ⟨_, _, (hstep1.trans hstep2).trans hstep3, rfl,
      ((henv.with_pc _).with_pc _).with_pc _⟩

lemma run_init_to_n5 (k : ℕ) (v : ℕ → Vector) (target : Vector) {s : State}
    (hpc : s.pc = 7) (henv : InitEnv k 5 target s) (hk5 : 5 ≤ k) :
    ∃ t ≤ 4, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 63 ∧ InitEnv k 5 target s' := by
  have hstep1 : Runs prog k v target 1 s { s with pc := 11 } := by
    have h := step_at (k := k) (v := v) (target := target) s (pc := 7) hpc rfl
    simpa [execIns, henv.hn, henv.h0] using h
  let s1 := { s with pc := 11 }
  have hstep2 : Runs prog k v target 1 s1 { s1 with pc := 12 } := by
    have h := step_at (k := k) (v := v) (target := target) s1 (pc := 11) rfl rfl
    simpa [execIns, s1, henv.hn, henv.hk, hk5] using h
  let s2 := { s1 with pc := 12 }
  have hstep3 : Runs prog k v target 1 s2 { s2 with pc := 13 } := by
    have h := step_at (k := k) (v := v) (target := target) s2 (pc := 12) rfl rfl
    simpa [execIns, s2, s1, henv.hn, henv.h5] using h
  let s3 := { s2 with pc := 13 }
  have hstep4 : Runs prog k v target 1 s3 { s3 with pc := 63 } := by
    have h := step_at (k := k) (v := v) (target := target) s3 (pc := 13) rfl rfl
    simpa [execIns, s3, s2, s1, henv.hn, henv.h5] using h
  exact ⟨4, le_rfl, _, ((hstep1.trans hstep2).trans hstep3).trans hstep4, rfl,
    (((henv.with_pc _).with_pc _).with_pc _).with_pc _⟩

/-! ### 5. General Lexicographic Search (`blk_gen`) -/

def StrictMonoBound (k n : ℕ) (a : Fin n → ℕ) : Prop :=
  StrictMono a ∧ ∀ i, a i < k

def LexLT {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∃ j : Fin n, (∀ i < j, a i = b i) ∧ a j < b j

lemma lexLT_irrefl {n : ℕ} (a : Fin n → ℕ) : ¬ LexLT a a := by
  rintro ⟨j, _, hj⟩; omega

lemma lexLT_trans {n : ℕ} {a b c : Fin n → ℕ} (hab : LexLT a b) (hbc : LexLT b c) :
    LexLT a c := by
  rcases hab with ⟨j1, h1, hlt1⟩
  rcases hbc with ⟨j2, h2, hlt2⟩
  rcases lt_trichotomy j1 j2 with h | rfl | h
  · refine ⟨j1, fun i hi => (h1 i hi).trans (h2 i (lt_trans hi h)), ?_⟩
    rw [← h2 j1 h]; exact hlt1
  · refine ⟨j1, fun i hi => (h1 i hi).trans (h2 i hi), lt_trans hlt1 hlt2⟩
  · refine ⟨j2, fun i hi => (h1 i (lt_trans hi h)).trans (h2 i hi), ?_⟩
    rw [h1 j2 h]; exact hlt2

lemma strictMono_bound_ge {n : ℕ} {a : Fin n → ℕ} (hm : StrictMono a) {i j : Fin n}
    (h : i.val ≤ j.val) : a i + (j.val - i.val) ≤ a j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing j with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    subst hij; simp
  | succ d ih =>
    have hj1 : i.val + d < n := by omega
    let j' : Fin n := ⟨i.val + d, hj1⟩
    have h1 : a i + d ≤ a j' := by
      have := ih (j := j') (by simp [j']) (by simp [j'])
      simpa [j'] using this
    have hlt : a j' < a j := hm (show j' < j by rw [Fin.lt_def]; simp [j']; omega)
    omega

lemma strictMono_init (k n : ℕ) (hle : n ≤ k) :
    StrictMonoBound k n (fun i : Fin n => i.val) := by
  refine ⟨fun a b h => h, fun i => lt_of_lt_of_le i.isLt hle⟩

lemma lexLT_init_le {k n : ℕ} {b : Fin n → ℕ} (hb : StrictMonoBound k n b) :
    (fun i : Fin n => i.val) = b ∨ LexLT (fun i : Fin n => i.val) b := by
  have hge : ∀ i : Fin n, i.val ≤ b i := by
    intro i
    have h1 := strictMono_bound_ge hb.1 (i := ⟨0, Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i)⟩) (j := i) (Nat.zero_le _)
    simp at h1
    omega
  by_cases heq : ∀ i : Fin n, i.val = b i
  · left; funext i; exact heq i
  · right
    push Not at heq
    let S : Finset (Fin n) := Finset.univ.filter (fun i => i.val ≠ b i)
    have hS : S.Nonempty := by
      rcases heq with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let j := S.min' hS
    have hjmem : j ∈ S := Finset.min'_mem S hS
    have hjne : j.val ≠ b j := (Finset.mem_filter.mp hjmem).2
    refine ⟨j, ?_, ?_⟩
    · intro i hi
      by_contra hne
      have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have := Finset.min'_le S i himem
      exact not_lt_of_ge this hi
    · have hgj := hge j
      change j.val < b j
      omega

lemma lex_no_next {k n : ℕ} {a : Fin n → ℕ}
    (hmax : ∀ p : Fin n, k + p.val ≤ a p + n) :
    ∀ b : Fin n → ℕ, StrictMonoBound k n b → ¬ LexLT a b := by
  rintro b ⟨hmb, hltb⟩ ⟨j, _, hj⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  have hlast : b j + (n - 1 - j.val) ≤ b ⟨n - 1, by omega⟩ :=
    strictMono_bound_ge hmb (i := j) (j := ⟨n - 1, by omega⟩) (by dsimp only; have := j.isLt; omega)
  have hbk : b ⟨n - 1, by omega⟩ < k := hltb ⟨n - 1, by omega⟩
  have hmj := hmax j
  have hjlt := j.isLt
  omega

lemma lex_next_props {k n : ℕ} {a : Fin n → ℕ} (ha : StrictMonoBound k n a)
    (p : Fin n) (hp : a p + n < k + p.val)
    (hmax : ∀ q : Fin n, p < q → k + q.val ≤ a q + n) :
    let a' : Fin n → ℕ := fun i =>
      if i.val < p.val then a i else a p + 1 + (i.val - p.val)
    StrictMonoBound k n a' ∧ LexLT a a' ∧
      ∀ b : Fin n → ℕ, StrictMonoBound k n b → LexLT a b → b = a' ∨ LexLT a' b := by
  intro a'
  have ha'_strict : StrictMono a' := by
    intro i j hij
    change i.val < j.val at hij
    dsimp [a']
    by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val
    · simp only [hi, hj, ↓reduceIte]; exact ha.1 hij
    · simp only [hi, hj, ↓reduceIte]
      have hlt : a i < a p := ha.1 (show i < p from hi)
      omega
    · omega
    · simp only [hi, hj, ↓reduceIte]; omega
  have ha'_lt : ∀ i : Fin n, a' i < k := by
    intro i
    dsimp [a']
    by_cases hi : i.val < p.val
    · simp only [hi, ↓reduceIte]; exact ha.2 i
    · simp only [hi, ↓reduceIte]; have := i.isLt; omega
  have hlex : LexLT a a' := by
    refine ⟨p, ?_, ?_⟩
    · intro i hi
      have hi' : i.val < p.val := hi
      dsimp [a']; rw [if_pos hi']
    · simp [a']
  refine ⟨⟨ha'_strict, ha'_lt⟩, hlex, ?_⟩
  rintro b ⟨hmb, hltb⟩ ⟨j, hpre, hj⟩
  have hjle : j.val ≤ p.val := by
    by_contra hgt
    push Not at hgt
    have hq := hmax j hgt
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
    have hlast : b j + (n - 1 - j.val) ≤ b ⟨n - 1, by omega⟩ :=
      strictMono_bound_ge hmb (i := j) (j := ⟨n - 1, by omega⟩) (by dsimp only; have := j.isLt; omega)
    have hbk : b ⟨n - 1, by omega⟩ < k := hltb ⟨n - 1, by omega⟩
    have hjlt := j.isLt
    omega
  by_cases hjlt : j.val < p.val
  · right
    refine ⟨j, ?_, ?_⟩
    · intro i hi
      have hip : i.val < p.val := lt_trans hi hjlt
      simp only [a', hip, ↓reduceIte]
      exact hpre i hi
    · simp only [a', hjlt, ↓reduceIte]
      exact hj
  · have hjp : j = p := Fin.ext (by omega)
    subst hjp
    have hge : ∀ i : Fin n, a' i ≤ b i := by
      intro i
      dsimp [a']
      by_cases hi : i.val < j.val
      · simp only [hi, ↓reduceIte]; rw [hpre i hi]
      · simp only [hi, ↓reduceIte]
        have hstep := strictMono_bound_ge hmb (i := j) (j := i) (by omega)
        omega
    by_cases heq : ∀ i : Fin n, a' i = b i
    · left; funext i; exact (heq i).symm
    · right
      push Not at heq
      let S : Finset (Fin n) := Finset.univ.filter (fun i => a' i ≠ b i)
      have hS : S.Nonempty := by
        rcases heq with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let r := S.min' hS
      have hrne : a' r ≠ b r := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      refine ⟨r, ?_, ?_⟩
      · intro i hi
        by_contra hne
        have := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        exact not_lt_of_ge this hi
      · have := hge r; omega

structure GenEnv (k n : ℕ) (target : Vector) (s : State) : Prop extends InitEnv k n target s where
  hbx : s.natReg 6 = 50

lemma GenEnv.with_pc {k n : ℕ} {target : Vector} {s : State} (h : GenEnv k n target s) (p : ℕ) :
    GenEnv k n target { s with pc := p } :=
  ⟨h.toInitEnv.with_pc p, h.hbx⟩

lemma run_gen_init_loop (k n : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∀ d (i : ℕ) (s : State), i + d = n → s.pc = 16 →
      GenEnv k n target s → s.natReg 14 = i →
      (∀ r < i, s.natReg (50 + r) = r) →
      ∃ t s', Runs prog k v target t s s' ∧ s'.pc = 21 ∧
        GenEnv k n target s' ∧ ∀ r < n, s'.natReg (50 + r) = r := by
  intro d
  induction d with
  | zero =>
    intro i s hi hpc henv hri hfill
    have hin : n ≤ i := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 21 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 16) hpc rfl
      simpa [execIns, henv.hn, hri, hin] using h
    refine ⟨1, _, hstep, rfl, henv.with_pc _, fun r hr => hfill r (by omega)⟩
  | succ d ih =>
    intro i s hi hpc henv hri hfill
    have hlt : ¬ n ≤ i := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 17 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 16) hpc rfl
      simpa [execIns, henv.hn, hri, hlt] using h
    let s1 := { s with pc := 17 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 18 (50 + i)) := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 17) rfl rfl
      simpa [execIns, s1, henv.hbx, hri] using h
    let s2 := s1.putNat 18 (50 + i)
    have h3 : Runs prog k v target 1 s2 (s2.putNat (50 + i) i) := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 17 + 1) rfl rfl
      simpa [execIns, s2, s1, hri] using h
    let s3 := s2.putNat (50 + i) i
    have h4 : Runs prog k v target 1 s3 (s3.putNat 14 (i + 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 17 + 2) rfl rfl
      have hne1 : 14 ≠ 50 + i := by omega
      have hne2 : 3 ≠ 50 + i := by omega
      simpa [execIns, s3, s2, s1, hne1, hne2, hri, henv.h1] using h
    let s4 := s3.putNat 14 (i + 1)
    have h5 : Runs prog k v target 1 s4 { s4 with pc := 16 } := by
      have h := step_at (k := k) (v := v) (target := target) s4 (pc := 17 + 3) rfl rfl
      simpa [execIns, s4] using h
    let s5 := { s4 with pc := 16 }
    have henv5 : GenEnv k n target s5 := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [s5, s4, s3, s2, s1, show 0 ≠ 50 + i by omega, show 1 ≠ 50 + i by omega,
          show 2 ≠ 50 + i by omega, show 3 ≠ 50 + i by omega,
          show 5 ≠ 50 + i by omega, show 4 ≠ 50 + i by omega,
          show 6 ≠ 50 + i by omega,
          henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
          henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
    have hri5 : s5.natReg 14 = i + 1 := by simp [s5, s4]
    have hfill5 : ∀ r < i + 1, s5.natReg (50 + r) = r := by
      intro r hr
      by_cases hre : r = i
      · subst hre
        have hne : 50 + r ≠ 14 := by omega
        simp [s5, s4, s3, hne]
      · simp only [s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hfill r (by omega)
    rcases ih (i + 1) s5 (by omega) rfl henv5 hri5 hfill5 with ⟨t, s', hrun, hpc', henv', hfill'⟩
    exact ⟨_, s', ((((h1.trans h2).trans h3).trans h4).trans h5).trans hrun, hpc', henv', hfill'⟩

lemma run_gen_sum_loop (k n : ℕ) (v : ℕ → Vector) (target : Vector) (a : Fin n → ℕ)
    (hlt : ∀ j : Fin n, a j < k) :
    ∀ d (i : ℕ) (s : State), i + d = n → s.pc = 25 →
      GenEnv k n target s → s.natReg 14 = i →
      (∀ j : Fin n, s.natReg (50 + j.val) = a j) →
      s.realReg 4 = (∑ j : Fin n, if j.val < i then v (a j) 0 else (0 : ℝ)) →
      s.realReg 5 = (∑ j : Fin n, if j.val < i then v (a j) 1 else (0 : ℝ)) →
      s.realReg 6 = (∑ j : Fin n, if j.val < i then v (a j) 2 else (0 : ℝ)) →
      ∃ t s', Runs prog k v target t s s' ∧ s'.pc = 36 ∧
        GenEnv k n target s' ∧ (∀ j : Fin n, s'.natReg (50 + j.val) = a j) ∧
        s'.realReg 4 = ∑ j : Fin n, v (a j) 0 ∧
        s'.realReg 5 = ∑ j : Fin n, v (a j) 1 ∧
        s'.realReg 6 = ∑ j : Fin n, v (a j) 2 := by
  intro d
  induction d with
  | zero =>
    intro i s hi hpc henv hri ha hsx hsy hsz
    have hin : n ≤ i := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 36 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 25) hpc rfl
      simpa [execIns, henv.hn, hri, hin] using h
    refine ⟨1, _, hstep, rfl, henv.with_pc _, ha, ?_, ?_, ?_⟩
    · change s.realReg 4 = _; rw [hsx]
      exact Finset.sum_congr rfl (fun j _ => by simp [show j.val < i by omega])
    · change s.realReg 5 = _; rw [hsy]
      exact Finset.sum_congr rfl (fun j _ => by simp [show j.val < i by omega])
    · change s.realReg 6 = _; rw [hsz]
      exact Finset.sum_congr rfl (fun j _ => by simp [show j.val < i by omega])
  | succ d ih =>
    intro i s hi hpc henv hri ha hsx hsy hsz
    have hlti : ¬ n ≤ i := by omega
    let fi : Fin n := ⟨i, by omega⟩
    have h1 : Runs prog k v target 1 s { s with pc := 26 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 25) hpc rfl
      simpa [execIns, henv.hn, hri, hlti] using h
    let s1 := { s with pc := 26 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 18 (50 + i)) := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 26) rfl rfl
      simpa [execIns, s1, henv.hbx, hri] using h
    let s2 := s1.putNat 18 (50 + i)
    have h3 : Runs prog k v target 1 s2 (s2.putNat 19 (a fi)) := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 26 + 1) rfl rfl
      have hne : 50 + i ≠ 18 := by omega
      have ha' := ha fi
      simpa [execIns, s2, s1, hne, fi, ha'] using h
    let s3 := s2.putNat 19 (a fi)
    have h4 : Runs prog k v target 1 s3 (s3.putReal 10 (v (a fi) 0)) := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 26 + 2) rfl rfl
      simpa [execIns, s3, hlt fi] using h
    let s4 := s3.putReal 10 (v (a fi) 0)
    have h5 : Runs prog k v target 1 s4 (s4.putReal 4 (s.realReg 4 + v (a fi) 0)) := by
      have h := step_at (k := k) (v := v) (target := target) s4 (pc := 26 + 3) rfl rfl
      simpa [execIns, s4, s3, s2, s1] using h
    let s5 := s4.putReal 4 (s.realReg 4 + v (a fi) 0)
    have h6 : Runs prog k v target 1 s5 (s5.putReal 10 (v (a fi) 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s5 (pc := 26 + 4) rfl rfl
      simpa [execIns, s5, s4, s3, hlt fi] using h
    let s6 := s5.putReal 10 (v (a fi) 1)
    have h7 : Runs prog k v target 1 s6 (s6.putReal 5 (s.realReg 5 + v (a fi) 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s6 (pc := 26 + 5) rfl rfl
      simpa [execIns, s6, s5, s4, s3, s2, s1] using h
    let s7 := s6.putReal 5 (s.realReg 5 + v (a fi) 1)
    have h8 : Runs prog k v target 1 s7 (s7.putReal 10 (v (a fi) 2)) := by
      have h := step_at (k := k) (v := v) (target := target) s7 (pc := 26 + 6) rfl rfl
      simpa [execIns, s7, s6, s5, s4, s3, hlt fi] using h
    let s8 := s7.putReal 10 (v (a fi) 2)
    have h9 : Runs prog k v target 1 s8 (s8.putReal 6 (s.realReg 6 + v (a fi) 2)) := by
      have h := step_at (k := k) (v := v) (target := target) s8 (pc := 26 + 7) rfl rfl
      simpa [execIns, s8, s7, s6, s5, s4, s3, s2, s1] using h
    let s9 := s8.putReal 6 (s.realReg 6 + v (a fi) 2)
    have h10 : Runs prog k v target 1 s9 (s9.putNat 14 (i + 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s9 (pc := 26 + 8) rfl rfl
      simpa [execIns, s9, s8, s7, s6, s5, s4, s3, s2, s1, hri, henv.h1] using h
    let s10 := s9.putNat 14 (i + 1)
    have h11 : Runs prog k v target 1 s10 { s10 with pc := 25 } := by
      have h := step_at (k := k) (v := v) (target := target) s10 (pc := 26 + 9) rfl rfl
      simpa [execIns, s10] using h
    let s11 := { s10 with pc := 25 }
    have hsum_step : ∀ (c : Fin 3),
        (∑ j : Fin n, if j.val < i then v (a j) c else (0 : ℝ)) + v (a fi) c =
        ∑ j : Fin n, if j.val < i + 1 then v (a j) c else (0 : ℝ) := by
      intro c
      have hadd : v (a fi) c = ∑ j : Fin n, if j = fi then v (a j) c else (0 : ℝ) := by
        simp
      rw [hadd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hlt1 : j.val < i
      · have hne : j ≠ fi := by intro he; subst he; simp [fi] at hlt1
        simp [hlt1, hne, show j.val < i + 1 by omega]
      · by_cases heq : j = fi
        · subst heq; simp [fi]
        · have hge : ¬ j.val < i + 1 := by
            have : j.val ≠ i := fun h => heq (Fin.ext h)
            omega
          simp [hlt1, heq, hge]
    have henv11 : GenEnv k n target s11 := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
          henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
    have ha11 : ∀ j : Fin n, s11.natReg (50 + j.val) = a j := by
      intro j
      have hne1 : 50 + j.val ≠ 14 := by omega
      have hne2 : 50 + j.val ≠ 19 := by omega
      have hne3 : 50 + j.val ≠ 18 := by omega
      simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hne1, hne2, hne3, ha j]
    have hsx11 : s11.realReg 4 = ∑ j : Fin n, if j.val < i + 1 then v (a j) 0 else (0 : ℝ) := by
      simp [s11, s10, s9, s8, s7, s6, s5, hsx, hsum_step 0]
    have hsy11 : s11.realReg 5 = ∑ j : Fin n, if j.val < i + 1 then v (a j) 1 else (0 : ℝ) := by
      simp [s11, s10, s9, s8, s7, hsy, hsum_step 1]
    have hsz11 : s11.realReg 6 = ∑ j : Fin n, if j.val < i + 1 then v (a j) 2 else (0 : ℝ) := by
      simp [s11, s10, s9, hsz, hsum_step 2]
    rcases ih (i + 1) s11 (by omega) rfl henv11 (by simp [s11, s10]) ha11 hsx11 hsy11 hsz11 with
      ⟨t, s', hrun, hpc', henv', ha', h0', h1', h2'⟩
    exact ⟨_, s',
      ((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans hrun,
      hpc', henv', ha', h0', h1', h2'⟩

lemma run_gen_out_loop (k n : ℕ) (v : ℕ → Vector) (target : Vector) (a : Fin n → ℕ) :
    ∀ d (i : ℕ) (s : State), i + d = n → s.pc = 40 →
      GenEnv k n target s → s.natReg 14 = i →
      (∀ j : Fin n, s.natReg (50 + j.val) = a j) →
      (∀ j : Fin n, j.val < i → s.result j.val = a j) →
      ∃ t s', Runs prog k v target t s s' ∧ s'.pc = 297 ∧
        ∀ j : Fin n, s'.result j.val = a j := by
  intro d
  induction d with
  | zero =>
    intro i s hi hpc henv hri ha hres
    have hin : n ≤ i := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 297 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 40) hpc rfl
      simpa [execIns, henv.hn, hri, hin] using h
    exact ⟨1, _, hstep, rfl, fun j => hres j (by omega)⟩
  | succ d ih =>
    intro i s hi hpc henv hri ha hres
    have hlti : ¬ n ≤ i := by omega
    let fi : Fin n := ⟨i, by omega⟩
    have h1 : Runs prog k v target 1 s { s with pc := 41 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 40) hpc rfl
      simpa [execIns, henv.hn, hri, hlti] using h
    let s1 := { s with pc := 41 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 18 (50 + i)) := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 41) rfl rfl
      simpa [execIns, s1, henv.hbx, hri] using h
    let s2 := s1.putNat 18 (50 + i)
    have h3 : Runs prog k v target 1 s2 (s2.putNat 19 (a fi)) := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 41 + 1) rfl rfl
      have hne : 50 + i ≠ 18 := by omega
      have ha' := ha fi
      simpa [execIns, s2, s1, hne, fi, ha'] using h
    let s3 := s2.putNat 19 (a fi)
    have h4 : Runs prog k v target 1 s3
        { s3 with pc := 41 + 3, result := Function.update s3.result i (a fi) } := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 41 + 2) rfl rfl
      simpa [execIns, s3, s2, s1, hri] using h
    let s4 := { s3 with pc := 41 + 3, result := Function.update s3.result i (a fi) }
    have h5 : Runs prog k v target 1 s4 (s4.putNat 14 (i + 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s4 (pc := 41 + 3) rfl rfl
      simpa [execIns, s4, s3, s2, s1, hri, henv.h1] using h
    let s5 := s4.putNat 14 (i + 1)
    have h6 : Runs prog k v target 1 s5 { s5 with pc := 40 } := by
      have h := step_at (k := k) (v := v) (target := target) s5 (pc := 41 + 4) rfl rfl
      simpa [execIns, s5] using h
    let s6 := { s5 with pc := 40 }
    have henv6 : GenEnv k n target s6 := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [s6, s5, s4, s3, s2, s1,
          henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
          henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
    have ha6 : ∀ j : Fin n, s6.natReg (50 + j.val) = a j := by
      intro j
      have hne1 : 50 + j.val ≠ 14 := by omega
      have hne2 : 50 + j.val ≠ 19 := by omega
      have hne3 : 50 + j.val ≠ 18 := by omega
      simp [s6, s5, s4, s3, s2, s1, hne1, hne2, hne3, ha j]
    have hres6 : ∀ j : Fin n, j.val < i + 1 → s6.result j.val = a j := by
      intro j hj
      by_cases hje : j.val = i
      · have hje' : j = fi := Fin.ext hje
        subst hje'; simp [s6, s5, s4, fi]
      · simp [s6, s5, s4, s3, s2, s1, hje, hres j (by omega)]
    rcases ih (i + 1) s6 (by omega) rfl henv6 (by simp [s6, s5]) ha6 hres6 with
      ⟨t, s', hrun, hpc', hres'⟩
    exact ⟨_, s', (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans hrun, hpc', hres'⟩

lemma run_gen_fill_loop (k n : ℕ) (v : ℕ → Vector) (target : Vector)
    (a : Fin n → ℕ) (p : Fin n) :
    ∀ d (i : ℕ) (s : State), i + d = n → p.val < i → s.pc = 57 →
      GenEnv k n target s → s.natReg 14 = i →
      s.natReg 19 = a p + (i - p.val) →
      (∀ j : Fin n, j.val < i →
        s.natReg (50 + j.val) = if j.val < p.val then a j else a p + 1 + (j.val - p.val)) →
      ∃ t s', Runs prog k v target t s s' ∧ s'.pc = 21 ∧ GenEnv k n target s' ∧
        ∀ j : Fin n,
          s'.natReg (50 + j.val) = if j.val < p.val then a j else a p + 1 + (j.val - p.val) := by
  intro d
  induction d with
  | zero =>
    intro i s hi hpi hpc henv hri ht2 hfill
    have hin : n ≤ i := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 21 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 57) hpc rfl
      simpa [execIns, henv.hn, hri, hin] using h
    exact ⟨1, _, hstep, rfl, henv.with_pc _, fun j => hfill j (by omega)⟩
  | succ d ih =>
    intro i s hi hpi hpc henv hri ht2 hfill
    have hlti : ¬ n ≤ i := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 58 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 57) hpc rfl
      simpa [execIns, henv.hn, hri, hlti] using h
    let s1 := { s with pc := 58 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 19 (a p + (i - p.val) + 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 58) rfl rfl
      simpa [execIns, s1, ht2, henv.h1] using h
    let s2 := s1.putNat 19 (a p + (i - p.val) + 1)
    have h3 : Runs prog k v target 1 s2 (s2.putNat 18 (50 + i)) := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 58 + 1) rfl rfl
      simpa [execIns, s2, s1, henv.hbx, hri] using h
    let s3 := s2.putNat 18 (50 + i)
    have h4 : Runs prog k v target 1 s3 (s3.putNat (50 + i) (a p + (i - p.val) + 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 58 + 2) rfl rfl
      simpa [execIns, s3, s2] using h
    let s4 := s3.putNat (50 + i) (a p + (i - p.val) + 1)
    have h5 : Runs prog k v target 1 s4 (s4.putNat 14 (i + 1)) := by
      have h := step_at (k := k) (v := v) (target := target) s4 (pc := 58 + 3) rfl rfl
      have hne1 : 14 ≠ 50 + i := by omega
      have hne2 : 3 ≠ 50 + i := by omega
      simpa [execIns, s4, s3, s2, s1, hne1, hne2, hri, henv.h1] using h
    let s5 := s4.putNat 14 (i + 1)
    have h6 : Runs prog k v target 1 s5 { s5 with pc := 57 } := by
      have h := step_at (k := k) (v := v) (target := target) s5 (pc := 58 + 4) rfl rfl
      simpa [execIns, s5] using h
    let s6 := { s5 with pc := 57 }
    have henv6 : GenEnv k n target s6 := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [s6, s5, s4, s3, s2, s1, show 0 ≠ 50 + i by omega, show 1 ≠ 50 + i by omega,
          show 2 ≠ 50 + i by omega, show 3 ≠ 50 + i by omega,
          show 5 ≠ 50 + i by omega, show 4 ≠ 50 + i by omega,
          show 6 ≠ 50 + i by omega,
          henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
          henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
    have ht26 : s6.natReg 19 = a p + (i + 1 - p.val) := by
      have hne : 19 ≠ 50 + i := by omega
      simp [s6, s5, s4, s3, s2, hne]; omega
    have hfill6 : ∀ j : Fin n, j.val < i + 1 →
        s6.natReg (50 + j.val) = if j.val < p.val then a j else a p + 1 + (j.val - p.val) := by
      intro j hj
      by_cases hje : j.val = i
      · have hnotlt : ¬ j.val < p.val := by omega
        rw [if_neg hnotlt]
        simp only [s6, s5, s4]
        rw [putNat_natReg_ne _ _ (by omega), hje, putNat_natReg_self]
        omega
      · simp only [s6, s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hfill j (by omega)
    rcases ih (i + 1) s6 (by omega) (by omega) rfl henv6 (by simp [s6, s5]) ht26 hfill6 with
      ⟨t, s', hrun, hpc', henv', hfill'⟩
    exact ⟨_, s', (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans hrun,
      hpc', henv', hfill'⟩

lemma run_gen_find_p (k n : ℕ) (v : ℕ → Vector) (target : Vector) (a : Fin n → ℕ) :
    ∀ pval (s : State), pval ≤ n → s.pc = 47 →
      GenEnv k n target s → s.natReg 16 = pval →
      (∀ j : Fin n, s.natReg (50 + j.val) = a j) →
      (∀ q : Fin n, pval ≤ q.val → k + q.val ≤ a q + n) →
      (∃ t s', Runs prog k v target t s s' ∧ s'.pc = 298 ∧
        ∀ q : Fin n, k + q.val ≤ a q + n) ∨
      (∃ p : Fin n, a p + n < k + p.val ∧
        (∀ q : Fin n, p < q → k + q.val ≤ a q + n) ∧
        ∃ t s', Runs prog k v target t s s' ∧ s'.pc = 21 ∧ GenEnv k n target s' ∧
          ∀ j : Fin n, s'.natReg (50 + j.val) =
            if j.val < p.val then a j else a p + 1 + (j.val - p.val)) := by
  intro pval
  induction pval with
  | zero =>
    intro s _ hpc henv hrp ha hmax
    left
    have hstep : Runs prog k v target 1 s { s with pc := 298 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 47) hpc rfl
      simpa [execIns, hrp, henv.h0] using h
    exact ⟨1, _, hstep, rfl, fun q => hmax q (Nat.zero_le _)⟩
  | succ p ih =>
    intro s hp_le hpc henv hrp ha hmax
    let fp : Fin n := ⟨p, by omega⟩
    have h1 : Runs prog k v target 1 s { s with pc := 48 } := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 47) hpc rfl
      simpa [execIns, hrp, henv.h0] using h
    let s1 := { s with pc := 48 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 16 p) := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 48) rfl rfl
      simpa [execIns, s1, hrp, henv.h1] using h
    let s2 := s1.putNat 16 p
    have h3 : Runs prog k v target 1 s2 (s2.putNat 18 (50 + p)) := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 48 + 1) rfl rfl
      simpa [execIns, s2, s1, henv.hbx] using h
    let s3 := s2.putNat 18 (50 + p)
    have h4 : Runs prog k v target 1 s3 (s3.putNat 19 (a fp)) := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 48 + 2) rfl rfl
      have hne1 : 50 + p ≠ 18 := by omega
      have hne2 : 50 + p ≠ 16 := by omega
      have ha' := ha fp
      simpa [execIns, s3, s2, s1, hne1, hne2, fp, ha'] using h
    let s4 := s3.putNat 19 (a fp)
    have h5 : Runs prog k v target 1 s4 (s4.putNat 20 (a fp + n)) := by
      have h := step_at (k := k) (v := v) (target := target) s4 (pc := 48 + 3) rfl rfl
      simpa [execIns, s4, s3, s2, s1, henv.hn] using h
    let s5 := s4.putNat 20 (a fp + n)
    have h6 : Runs prog k v target 1 s5 (s5.putNat 21 (k + p)) := by
      have h := step_at (k := k) (v := v) (target := target) s5 (pc := 48 + 4) rfl rfl
      simpa [execIns, s5, s4, s3, s2, s1, henv.hk] using h
    let s6 := s5.putNat 21 (k + p)
    have hpre := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
    have henv6 : GenEnv k n target s6 := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [s6, s5, s4, s3, s2, s1,
          henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
          henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
    have ha6 : ∀ j : Fin n, s6.natReg (50 + j.val) = a j := by
      intro j
      simp [s6, s5, s4, s3, s2, s1,
        show 50 + j.val ≠ 21 by omega, show 50 + j.val ≠ 20 by omega,
        show 50 + j.val ≠ 19 by omega, show 50 + j.val ≠ 18 by omega,
        show 50 + j.val ≠ 16 by omega, ha j]
    by_cases hcond : k + p ≤ a fp + n
    · have h7 : Runs prog k v target 1 s6 { s6 with pc := 47 } := by
        have h := step_at (k := k) (v := v) (target := target) s6 (pc := 48 + 5) rfl rfl
        simpa [execIns, s6, s5, hcond] using h
      let s7 := { s6 with pc := 47 }
      have hmax' : ∀ q : Fin n, p ≤ q.val → k + q.val ≤ a q + n := by
        intro q hq
        by_cases hqe : q.val = p
        · have : q = fp := Fin.ext hqe; subst this; exact hcond
        · exact hmax q (by omega)
      rcases ih s7 (by omega) rfl (henv6.with_pc _) (by simp [s7, s6, s5, s4, s3, s2]) ha6 hmax' with
        ⟨t, s', hrun, hpc', hmax''⟩ | ⟨p', hp', hmax'', t, s', hrun, hpc', henv', hfill'⟩
      · left; exact ⟨_, s', (hpre.trans h7).trans hrun, hpc', hmax''⟩
      · right; exact ⟨p', hp', hmax'', _, s', (hpre.trans h7).trans hrun, hpc', henv', hfill'⟩
    · right
      have h7 : Runs prog k v target 1 s6 { s6 with pc := 54 } := by
        have h := step_at (k := k) (v := v) (target := target) s6 (pc := 48 + 5) rfl rfl
        simpa [execIns, s6, s5, hcond] using h
      let s7 := { s6 with pc := 54 }
      have h8 : Runs prog k v target 1 s7 (s7.putNat 19 (a fp + 1)) := by
        have h := step_at (k := k) (v := v) (target := target) s7 (pc := 54) rfl rfl
        simpa [execIns, s7, s6, s5, s4, s3, s2, s1, henv.h1] using h
      let s8 := s7.putNat 19 (a fp + 1)
      have h9 : Runs prog k v target 1 s8 (s8.putNat (50 + p) (a fp + 1)) := by
        have h := step_at (k := k) (v := v) (target := target) s8 (pc := 54 + 1) rfl rfl
        simpa [execIns, s8, s7, s6, s5, s4, s3] using h
      let s9 := s8.putNat (50 + p) (a fp + 1)
      have h10 : Runs prog k v target 1 s9 (s9.putNat 14 (p + 1)) := by
        have h := step_at (k := k) (v := v) (target := target) s9 (pc := 54 + 2) rfl rfl
        have hne1 : 16 ≠ 50 + p := by omega
        have hne2 : 3 ≠ 50 + p := by omega
        simpa [execIns, s9, s8, s7, s6, s5, s4, s3, s2, s1, hne1, hne2, henv.h1] using h
      let s10 := s9.putNat 14 (p + 1)
      have henv10 : GenEnv k n target s10 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
            show 0 ≠ 50 + p by omega, show 1 ≠ 50 + p by omega,
            show 2 ≠ 50 + p by omega, show 3 ≠ 50 + p by omega,
            show 5 ≠ 50 + p by omega, show 4 ≠ 50 + p by omega,
            show 6 ≠ 50 + p by omega,
            henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
            henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
      have ht2_10 : s10.natReg 19 = a fp + (p + 1 - fp.val) := by
        have hne : 19 ≠ 50 + p := by omega
        simp [s10, s9, s8, hne, fp]
      have hfill10 : ∀ j : Fin n, j.val < p + 1 →
          s10.natReg (50 + j.val) = if j.val < fp.val then a j else a fp + 1 + (j.val - fp.val) := by
        intro j hj
        by_cases hje : j.val = p
        · have hnotlt : ¬ j.val < fp.val := by simp [fp]; omega
          rw [if_neg hnotlt]
          simp only [s10, s9]
          rw [putNat_natReg_ne _ _ (by omega), hje, putNat_natReg_self]
          simp [fp]
        · have hltj : j.val < fp.val := by simp [fp]; omega
          rw [if_pos hltj]
          simp only [s10, s9, s8, s7]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
            putNat_natReg_ne _ _ (by omega)]
          exact ha6 j
      rcases run_gen_fill_loop k n v target a fp (n - (p + 1)) (p + 1) s10
        (by omega) (by simp [fp]) rfl henv10 (by simp [s10]) ht2_10 hfill10 with
        ⟨t, s', hrun, hpc', henv', hfill'⟩
      refine ⟨fp, by change a fp + n < k + p; omega, fun q hq => hmax q (by rw [Fin.lt_def] at hq; dsimp [fp] at hq; omega),
        _, s', ((((hpre.trans h7).trans h8).trans h9).trans h10).trans hrun, hpc', henv', hfill'⟩

open Classical in
lemma run_gen_loop (k n : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∀ (m : ℕ) (a : Fin n → ℕ) (s : State),
      StrictMonoBound k n a →
      (Finset.univ.filter (fun b : Fin n → Fin k => LexLT a (fun i => (b i).val))).card ≤ m →
      s.pc = 21 → GenEnv k n target s →
      (∀ j : Fin n, s.natReg (50 + j.val) = a j) →
      (∀ b : Fin n → ℕ, StrictMonoBound k n b → LexLT b a → ¬ ∀ c, target c ≤ ∑ i, v (b i) c) →
      ∃ t s', Runs prog k v target t s s' ∧ CorrectAnswer prog k n v target s' := by
  intro m
  induction m with
  | zero =>
    intro a s ha hcard hpc henv ha_reg hprev
    have h1 : Runs prog k v target 1 s (s.putReal 4 0) := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 21) hpc rfl
      simpa [execIns, henv.hf0] using h
    let s1 := s.putReal 4 0
    have h2 : Runs prog k v target 1 s1 (s1.putReal 5 0) := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 21 + 1) (by simp [s1, hpc]) rfl
      simpa [execIns, s1, henv.hf0] using h
    let s2 := s1.putReal 5 0
    have h3 : Runs prog k v target 1 s2 (s2.putReal 6 0) := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 21 + 2) (by simp [s2, s1, hpc]) rfl
      simpa [execIns, s2, s1, henv.hf0] using h
    let s3 := s2.putReal 6 0
    have h4 : Runs prog k v target 1 s3 (s3.putNat 14 0) := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 21 + 3) (by simp [s3, s2, s1, hpc]) rfl
      simpa [execIns, s3] using h
    let s4 := s3.putNat 14 0
    have henv4 : GenEnv k n target s4 := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [s4, s3, s2, s1, henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
          henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
    have ha4 : ∀ j : Fin n, s4.natReg (50 + j.val) = a j := by
      intro j; simp [s4, s3, s2, s1, show 50 + j.val ≠ 14 by omega, ha_reg j]
    rcases run_gen_sum_loop k n v target a ha.2 n 0 s4 (Nat.zero_add n) (by simp [s4, s3, s2, s1, hpc]) henv4
      (by simp [s4]) ha4 (by simp [s4, s3, s2, s1]) (by simp [s4, s3, s2]) (by simp [s4, s3]) with
      ⟨tsum, s5, hsum, hpc5, henv5, ha5, hsx5, hsy5, hsz5⟩
    have hpre5 := (((h1.trans h2).trans h3).trans h4).trans hsum
    by_cases hok : ∀ c : Fin 3, target c ≤ ∑ j : Fin n, v (a j) c
    · have h6 : Runs prog k v target 1 s5 { s5 with pc := 37 } := by
        have h := step_at (k := k) (v := v) (target := target) s5 (pc := 36) hpc5 rfl
        simpa [execIns, henv5.htx, hsx5, hok 0] using h
      let s6 := { s5 with pc := 37 }
      have h7 : Runs prog k v target 1 s6 { s6 with pc := 38 } := by
        have h := step_at (k := k) (v := v) (target := target) s6 (pc := 37) rfl rfl
        simpa [execIns, s6, henv5.hty, hsy5, hok 1] using h
      let s7 := { s6 with pc := 38 }
      have h8 : Runs prog k v target 1 s7 { s7 with pc := 39 } := by
        have h := step_at (k := k) (v := v) (target := target) s7 (pc := 38) rfl rfl
        simpa [execIns, s7, s6, henv5.htz, hsz5, hok 2] using h
      let s8 := { s7 with pc := 39 }
      have h9 : Runs prog k v target 1 s8 (s8.putNat 14 0) := by
        have h := step_at (k := k) (v := v) (target := target) s8 (pc := 39) rfl rfl
        simpa [execIns, s8] using h
      let s9 := s8.putNat 14 0
      have henv9 : GenEnv k n target s9 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          simp [s9, s8, s7, s6, henv5.hk, henv5.hn, henv5.h0, henv5.h1, henv5.h4, henv5.h5,
            henv5.hf0, henv5.htx, henv5.hty, henv5.htz, henv5.hbx]
      have ha9 : ∀ j : Fin n, s9.natReg (50 + j.val) = a j := by
        intro j; simp [s9, s8, s7, s6, show 50 + j.val ≠ 14 by omega, ha5 j]
      rcases run_gen_out_loop k n v target a n 0 s9 (Nat.zero_add n) rfl henv9 (by simp [s9])
        ha9 (fun j hj => absurd hj (Nat.not_lt_zero _)) with ⟨tout, s10, hout, hpc10, hres10⟩
      refine ⟨_, s10, ((((hpre5.trans h6).trans h7).trans h8).trans h9).trans hout,
        correctAnswer_accept hpc10 ?_⟩
      have hfun : (fun i : Fin n => s10.result i.val) = a := funext hres10
      rw [hfun]
      exact ⟨ha.1.injective, ha.2, hok⟩
    · have hto_next : ∃ tnext, Runs prog k v target tnext s5 { s5 with pc := 46 } := by
        by_cases h0 : target 0 ≤ ∑ j : Fin n, v (a j) 0
        · have h6 : Runs prog k v target 1 s5 { s5 with pc := 37 } := by
            have h := step_at (k := k) (v := v) (target := target) s5 (pc := 36) hpc5 rfl
            simpa [execIns, henv5.htx, hsx5, h0] using h
          by_cases h1 : target 1 ≤ ∑ j : Fin n, v (a j) 1
          · have h7 : Runs prog k v target 1 { s5 with pc := 37 } { s5 with pc := 38 } := by
              have h := step_at (k := k) (v := v) (target := target) { s5 with pc := 37 } (pc := 37) rfl rfl
              simpa [execIns, henv5.hty, hsy5, h1] using h
            have h2 : ¬ target 2 ≤ ∑ j : Fin n, v (a j) 2 := by
              intro h2; exact hok (fun c => by fin_cases c <;> assumption)
            have h8 : Runs prog k v target 1 { s5 with pc := 38 } { s5 with pc := 46 } := by
              have h := step_at (k := k) (v := v) (target := target) { s5 with pc := 38 } (pc := 38) rfl rfl
              simpa [execIns, henv5.htz, hsz5, h2] using h
            exact ⟨_, (h6.trans h7).trans h8⟩
          · have h7 : Runs prog k v target 1 { s5 with pc := 37 } { s5 with pc := 46 } := by
              have h := step_at (k := k) (v := v) (target := target) { s5 with pc := 37 } (pc := 37) rfl rfl
              simpa [execIns, henv5.hty, hsy5, h1] using h
            exact ⟨_, h6.trans h7⟩
        · have h6 : Runs prog k v target 1 s5 { s5 with pc := 46 } := by
            have h := step_at (k := k) (v := v) (target := target) s5 (pc := 36) hpc5 rfl
            simpa [execIns, henv5.htx, hsx5, h0] using h
          exact ⟨_, h6⟩
      rcases hto_next with ⟨tnext, hnext⟩
      let s6 := { s5 with pc := 46 }
      have h7 : Runs prog k v target 1 s6 (s6.putNat 16 n) := by
        have h := step_at (k := k) (v := v) (target := target) s6 (pc := 46) rfl rfl
        simpa [execIns, s6, henv5.hn, henv5.h0] using h
      let s7 := s6.putNat 16 n
      have henv7 : GenEnv k n target s7 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          simp [s7, s6, henv5.hk, henv5.hn, henv5.h0, henv5.h1, henv5.h4, henv5.h5,
            henv5.hf0, henv5.htx, henv5.hty, henv5.htz, henv5.hbx]
      have ha7 : ∀ j : Fin n, s7.natReg (50 + j.val) = a j := by
        intro j; simp [s7, s6, show 50 + j.val ≠ 16 by omega, ha5 j]
      rcases run_gen_find_p k n v target a n s7 le_rfl rfl henv7 (by simp [s7]) ha7
        (fun q hq => absurd q.isLt (not_lt_of_ge hq)) with
        ⟨tfin, sfin, hfin, hpcfin, hmax⟩ | ⟨p, hp, hmax, tfin, sfin, hfin, hpcfin, henvfin, hfill⟩
      · refine ⟨_, sfin, ((hpre5.trans hnext).trans h7).trans hfin, correctAnswer_reject hpcfin ?_⟩
        intro hv
        rcases valid_exists_strictMono hv with ⟨b, hmb, hltb, hsumb⟩
        rcases eq_or_ne b a with rfl | hne
        · exact hok hsumb
        · have htri : LexLT b a ∨ LexLT a b := by
            let S : Finset (Fin n) := Finset.univ.filter (fun i => b i ≠ a i)
            have hS : S.Nonempty := by
              by_contra hemp
              apply hne; funext i
              by_contra hneq
              exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩⟩
            let j := S.min' hS
            have hjne : b j ≠ a j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
            have hpre_j : ∀ i < j, b i = a i := by
              intro i hi; by_contra hneq
              exact not_lt_of_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)) hi
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · left; exact ⟨j, hpre_j, hlt⟩
            · right; exact ⟨j, fun i hi => (hpre_j i hi).symm, hgt⟩
          rcases htri with hba | hab
          · exact hprev b ⟨hmb, hltb⟩ hba hsumb
          · exact lex_no_next hmax b ⟨hmb, hltb⟩ hab
      · rcases lex_next_props ha p hp hmax with ⟨ha', hlex', _⟩
        let a'_fin : Fin n → Fin k := fun i => ⟨if i.val < p.val then a i else a p + 1 + (i.val - p.val), ha'.2 i⟩
        have hmem : a'_fin ∈ Finset.univ.filter (fun b : Fin n → Fin k => LexLT a (fun i => (b i).val)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hlex'
        have hpos : 0 < (Finset.univ.filter (fun b : Fin n → Fin k => LexLT a (fun i => (b i).val))).card :=
          Finset.card_pos.mpr ⟨a'_fin, hmem⟩
        omega
  | succ m ih =>
    intro a s ha hcard hpc henv ha_reg hprev
    have h1 : Runs prog k v target 1 s (s.putReal 4 0) := by
      have h := step_at (k := k) (v := v) (target := target) s (pc := 21) hpc rfl
      simpa [execIns, henv.hf0] using h
    let s1 := s.putReal 4 0
    have h2 : Runs prog k v target 1 s1 (s1.putReal 5 0) := by
      have h := step_at (k := k) (v := v) (target := target) s1 (pc := 21 + 1) (by simp [s1, hpc]) rfl
      simpa [execIns, s1, henv.hf0] using h
    let s2 := s1.putReal 5 0
    have h3 : Runs prog k v target 1 s2 (s2.putReal 6 0) := by
      have h := step_at (k := k) (v := v) (target := target) s2 (pc := 21 + 2) (by simp [s2, s1, hpc]) rfl
      simpa [execIns, s2, s1, henv.hf0] using h
    let s3 := s2.putReal 6 0
    have h4 : Runs prog k v target 1 s3 (s3.putNat 14 0) := by
      have h := step_at (k := k) (v := v) (target := target) s3 (pc := 21 + 3) (by simp [s3, s2, s1, hpc]) rfl
      simpa [execIns, s3] using h
    let s4 := s3.putNat 14 0
    have henv4 : GenEnv k n target s4 := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [s4, s3, s2, s1, henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
          henv.hf0, henv.htx, henv.hty, henv.htz, henv.hbx]
    have ha4 : ∀ j : Fin n, s4.natReg (50 + j.val) = a j := by
      intro j; simp [s4, s3, s2, s1, show 50 + j.val ≠ 14 by omega, ha_reg j]
    rcases run_gen_sum_loop k n v target a ha.2 n 0 s4 (Nat.zero_add n) (by simp [s4, s3, s2, s1, hpc]) henv4
      (by simp [s4]) ha4 (by simp [s4, s3, s2, s1]) (by simp [s4, s3, s2]) (by simp [s4, s3]) with
      ⟨tsum, s5, hsum, hpc5, henv5, ha5, hsx5, hsy5, hsz5⟩
    have hpre5 := (((h1.trans h2).trans h3).trans h4).trans hsum
    by_cases hok : ∀ c : Fin 3, target c ≤ ∑ j : Fin n, v (a j) c
    · have h6 : Runs prog k v target 1 s5 { s5 with pc := 37 } := by
        have h := step_at (k := k) (v := v) (target := target) s5 (pc := 36) hpc5 rfl
        simpa [execIns, henv5.htx, hsx5, hok 0] using h
      let s6 := { s5 with pc := 37 }
      have h7 : Runs prog k v target 1 s6 { s6 with pc := 38 } := by
        have h := step_at (k := k) (v := v) (target := target) s6 (pc := 37) rfl rfl
        simpa [execIns, s6, henv5.hty, hsy5, hok 1] using h
      let s7 := { s6 with pc := 38 }
      have h8 : Runs prog k v target 1 s7 { s7 with pc := 39 } := by
        have h := step_at (k := k) (v := v) (target := target) s7 (pc := 38) rfl rfl
        simpa [execIns, s7, s6, henv5.htz, hsz5, hok 2] using h
      let s8 := { s7 with pc := 39 }
      have h9 : Runs prog k v target 1 s8 (s8.putNat 14 0) := by
        have h := step_at (k := k) (v := v) (target := target) s8 (pc := 39) rfl rfl
        simpa [execIns, s8] using h
      let s9 := s8.putNat 14 0
      have henv9 : GenEnv k n target s9 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          simp [s9, s8, s7, s6, henv5.hk, henv5.hn, henv5.h0, henv5.h1, henv5.h4, henv5.h5,
            henv5.hf0, henv5.htx, henv5.hty, henv5.htz, henv5.hbx]
      have ha9 : ∀ j : Fin n, s9.natReg (50 + j.val) = a j := by
        intro j; simp [s9, s8, s7, s6, show 50 + j.val ≠ 14 by omega, ha5 j]
      rcases run_gen_out_loop k n v target a n 0 s9 (Nat.zero_add n) rfl henv9 (by simp [s9])
        ha9 (fun j hj => absurd hj (Nat.not_lt_zero _)) with ⟨tout, s10, hout, hpc10, hres10⟩
      refine ⟨_, s10, ((((hpre5.trans h6).trans h7).trans h8).trans h9).trans hout,
        correctAnswer_accept hpc10 ?_⟩
      have hfun : (fun i : Fin n => s10.result i.val) = a := funext hres10
      rw [hfun]
      exact ⟨ha.1.injective, ha.2, hok⟩
    · have hto_next : ∃ tnext, Runs prog k v target tnext s5 { s5 with pc := 46 } := by
        by_cases h0 : target 0 ≤ ∑ j : Fin n, v (a j) 0
        · have h6 : Runs prog k v target 1 s5 { s5 with pc := 37 } := by
            have h := step_at (k := k) (v := v) (target := target) s5 (pc := 36) hpc5 rfl
            simpa [execIns, henv5.htx, hsx5, h0] using h
          by_cases h1 : target 1 ≤ ∑ j : Fin n, v (a j) 1
          · have h7 : Runs prog k v target 1 { s5 with pc := 37 } { s5 with pc := 38 } := by
              have h := step_at (k := k) (v := v) (target := target) { s5 with pc := 37 } (pc := 37) rfl rfl
              simpa [execIns, henv5.hty, hsy5, h1] using h
            have h2 : ¬ target 2 ≤ ∑ j : Fin n, v (a j) 2 := by
              intro h2; exact hok (fun c => by fin_cases c <;> assumption)
            have h8 : Runs prog k v target 1 { s5 with pc := 38 } { s5 with pc := 46 } := by
              have h := step_at (k := k) (v := v) (target := target) { s5 with pc := 38 } (pc := 38) rfl rfl
              simpa [execIns, henv5.htz, hsz5, h2] using h
            exact ⟨_, (h6.trans h7).trans h8⟩
          · have h7 : Runs prog k v target 1 { s5 with pc := 37 } { s5 with pc := 46 } := by
              have h := step_at (k := k) (v := v) (target := target) { s5 with pc := 37 } (pc := 37) rfl rfl
              simpa [execIns, henv5.hty, hsy5, h1] using h
            exact ⟨_, h6.trans h7⟩
        · have h6 : Runs prog k v target 1 s5 { s5 with pc := 46 } := by
            have h := step_at (k := k) (v := v) (target := target) s5 (pc := 36) hpc5 rfl
            simpa [execIns, henv5.htx, hsx5, h0] using h
          exact ⟨_, h6⟩
      rcases hto_next with ⟨tnext, hnext⟩
      let s6 := { s5 with pc := 46 }
      have h7 : Runs prog k v target 1 s6 (s6.putNat 16 n) := by
        have h := step_at (k := k) (v := v) (target := target) s6 (pc := 46) rfl rfl
        simpa [execIns, s6, henv5.hn, henv5.h0] using h
      let s7 := s6.putNat 16 n
      have henv7 : GenEnv k n target s7 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          simp [s7, s6, henv5.hk, henv5.hn, henv5.h0, henv5.h1, henv5.h4, henv5.h5,
            henv5.hf0, henv5.htx, henv5.hty, henv5.htz, henv5.hbx]
      have ha7 : ∀ j : Fin n, s7.natReg (50 + j.val) = a j := by
        intro j; simp [s7, s6, show 50 + j.val ≠ 16 by omega, ha5 j]
      rcases run_gen_find_p k n v target a n s7 le_rfl rfl henv7 (by simp [s7]) ha7
        (fun q hq => absurd q.isLt (not_lt_of_ge hq)) with
        ⟨tfin, sfin, hfin, hpcfin, hmax⟩ | ⟨p, hp, hmax, tfin, sfin, hfin, hpcfin, henvfin, hfill⟩
      · refine ⟨_, sfin, ((hpre5.trans hnext).trans h7).trans hfin, correctAnswer_reject hpcfin ?_⟩
        intro hv
        rcases valid_exists_strictMono hv with ⟨b, hmb, hltb, hsumb⟩
        rcases eq_or_ne b a with rfl | hne
        · exact hok hsumb
        · have htri : LexLT b a ∨ LexLT a b := by
            let S : Finset (Fin n) := Finset.univ.filter (fun i => b i ≠ a i)
            have hS : S.Nonempty := by
              by_contra hemp
              apply hne; funext i
              by_contra hneq
              exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩⟩
            let j := S.min' hS
            have hjne : b j ≠ a j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
            have hpre_j : ∀ i < j, b i = a i := by
              intro i hi; by_contra hneq
              exact not_lt_of_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)) hi
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · left; exact ⟨j, hpre_j, hlt⟩
            · right; exact ⟨j, fun i hi => (hpre_j i hi).symm, hgt⟩
          rcases htri with hba | hab
          · exact hprev b ⟨hmb, hltb⟩ hba hsumb
          · exact lex_no_next hmax b ⟨hmb, hltb⟩ hab
      · rcases lex_next_props ha p hp hmax with ⟨ha', hlex', hnext_min⟩
        let a' : Fin n → ℕ := fun i => if i.val < p.val then a i else a p + 1 + (i.val - p.val)
        have hcard' : (Finset.univ.filter (fun b : Fin n → Fin k => LexLT a' (fun i => (b i).val))).card ≤ m := by
          have hss : Finset.univ.filter (fun b : Fin n → Fin k => LexLT a' (fun i => (b i).val)) ⊂
              Finset.univ.filter (fun b : Fin n → Fin k => LexLT a (fun i => (b i).val)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact lexLT_trans hlex' hb
            · intro heq
              let a'_fin : Fin n → Fin k := fun i => ⟨a' i, ha'.2 i⟩
              have hmem : a'_fin ∈ Finset.univ.filter (fun b : Fin n → Fin k => LexLT a (fun i => (b i).val)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlex'
              rw [← heq] at hmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact lexLT_irrefl a' hmem
          have hlt_card := Finset.card_lt_card hss
          omega
        have hprev' : ∀ b : Fin n → ℕ, StrictMonoBound k n b → LexLT b a' →
            ¬ ∀ c, target c ≤ ∑ i, v (b i) c := by
          intro b hb hba' hsumb
          rcases eq_or_ne b a with rfl | hne
          · exact hok hsumb
          · have htri : LexLT b a ∨ LexLT a b := by
              let S : Finset (Fin n) := Finset.univ.filter (fun i => b i ≠ a i)
              have hS : S.Nonempty := by
                by_contra hemp
                apply hne; funext i
                by_contra hneq
                exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩⟩
              let j := S.min' hS
              have hjne : b j ≠ a j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
              have hpre_j : ∀ i < j, b i = a i := by
                intro i hi; by_contra hneq
                exact not_lt_of_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)) hi
              rcases lt_or_gt_of_ne hjne with hlt | hgt
              · left; exact ⟨j, hpre_j, hlt⟩
              · right; exact ⟨j, fun i hi => (hpre_j i hi).symm, hgt⟩
            rcases htri with hba | hab
            · exact hprev b hb hba hsumb
            · rcases hnext_min b hb hab with rfl | hlt'
              · exact lexLT_irrefl _ hba'
              · exact lexLT_irrefl _ (lexLT_trans hlt' hba')
        rcases ih a' sfin ha' hcard' hpcfin henvfin hfill hprev' with ⟨trest, srest, hrest, hcorr⟩
        exact ⟨_, srest, (((hpre5.trans hnext).trans h7).trans hfin).trans hrest, hcorr⟩

lemma run_gen_complete (k n : ℕ) (v : ℕ → Vector) (target : Vector) {s : State}
    (hle : n ≤ k) (hpc : s.pc = 14) (henv : InitEnv k n target s) :
    ∃ t s', Runs prog k v target t s s' ∧ CorrectAnswer prog k n v target s' := by
  have h1 : Runs prog k v target 1 s (s.putNat 6 50) := by
    have h := step_at (k := k) (v := v) (target := target) s (pc := 14) hpc rfl
    simpa [execIns] using h
  let s1 := s.putNat 6 50
  have h2 : Runs prog k v target 1 s1 (s1.putNat 14 0) := by
    have h := step_at (k := k) (v := v) (target := target) s1 (pc := 14 + 1) (by simp [s1, hpc]) rfl
    simpa [execIns, s1] using h
  let s2 := s1.putNat 14 0
  have henv2 : GenEnv k n target s2 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [s2, s1, henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
        henv.hf0, henv.htx, henv.hty, henv.htz]
  rcases run_gen_init_loop k n v target n 0 s2 (Nat.zero_add n) (by simp [s2, s1, hpc]) henv2 (by simp [s2])
    (fun r hr => absurd hr (Nat.not_lt_zero _)) with ⟨tinit, s3, hinit, hpc3, henv3, hfill3⟩
  let a0 : Fin n → ℕ := fun i => i.val
  have hprev0 : ∀ b : Fin n → ℕ, StrictMonoBound k n b → LexLT b a0 →
      ¬ ∀ c, target c ≤ ∑ i, v (b i) c := by
    intro b hb hba _
    rcases lexLT_init_le hb with rfl | hab
    · exact lexLT_irrefl _ hba
    · exact lexLT_irrefl _ (lexLT_trans hab hba)
  rcases run_gen_loop k n v target _ a0 s3 (strictMono_init k n hle) le_rfl hpc3 henv3
    (fun j => hfill3 j.val j.isLt) hprev0 with ⟨tloop, s4, hloop, hcorr⟩
  exact ⟨_, s4, ((h1.trans h2).trans hinit).trans hloop, hcorr⟩


/-! ### 6. Fast Path (`n = 5, k ≥ 5`) CodeAt & Preprocessing -/

lemma codeAt_n5_setup : CodeAt prog 63 blk_n5_setup := by
  unfold prog
  have h1 : CodeAt (blk_init ++ blk_gen ++ blk_n5_setup) ((blk_init ++ blk_gen).length + 0) blk_n5_setup :=
    codeAt_append_right (codeAt_self blk_n5_setup)
  have hlen : (blk_init ++ blk_gen).length + 0 = 63 := by
    simp only [List.length_append, len_init, len_gen]
  rw [hlen] at h1
  have h2 := codeAt_append_left (b := blk_sortx ++ blk_sorty ++ blk_ry_roff ++ blk_best ++ blk_quad ++ blk_halt) h1
    (by simp only [List.length_append, len_init, len_gen, len_n5_setup]; omega)
  simpa only [List.append_assoc] using h2

lemma codeAt_sortx : CodeAt prog 85 blk_sortx := by
  unfold prog
  have h1 : CodeAt (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx)
      ((blk_init ++ blk_gen ++ blk_n5_setup).length + 0) blk_sortx :=
    codeAt_append_right (codeAt_self blk_sortx)
  have hlen : (blk_init ++ blk_gen ++ blk_n5_setup).length + 0 = 85 := by
    simp only [List.length_append, len_init, len_gen, len_n5_setup]
  rw [hlen] at h1
  have h2 := codeAt_append_left (b := blk_sorty ++ blk_ry_roff ++ blk_best ++ blk_quad ++ blk_halt) h1
    (by simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx]; omega)
  simpa only [List.append_assoc] using h2

lemma codeAt_sorty : CodeAt prog 103 blk_sorty := by
  unfold prog
  have h1 : CodeAt (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty)
      ((blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx).length + 0) blk_sorty :=
    codeAt_append_right (codeAt_self blk_sorty)
  have hlen : (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx).length + 0 = 103 := by
    simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx]
  rw [hlen] at h1
  have h2 := codeAt_append_left (b := blk_ry_roff ++ blk_best ++ blk_quad ++ blk_halt) h1
    (by simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx, len_sorty]; omega)
  simpa only [List.append_assoc] using h2

lemma codeAt_ry_roff : CodeAt prog 125 blk_ry_roff := by
  unfold prog
  have h1 : CodeAt (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff)
      ((blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty).length + 0) blk_ry_roff :=
    codeAt_append_right (codeAt_self blk_ry_roff)
  have hlen : (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty).length + 0 = 125 := by
    simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx, len_sorty]
  rw [hlen] at h1
  have h2 := codeAt_append_left (b := blk_best ++ blk_quad ++ blk_halt) h1
    (by simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx, len_sorty, len_ry_roff]; omega)
  simpa only [List.append_assoc] using h2

lemma codeAt_best : CodeAt prog 141 blk_best := by
  unfold prog
  have h1 : CodeAt (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff ++ blk_best)
      ((blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff).length + 0) blk_best :=
    codeAt_append_right (codeAt_self blk_best)
  have hlen : (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff).length + 0 = 141 := by
    simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx, len_sorty, len_ry_roff]
  rw [hlen] at h1
  have h2 := codeAt_append_left (b := blk_quad ++ blk_halt) h1
    (by simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx, len_sorty, len_ry_roff, len_best]; omega)
  simpa only [List.append_assoc] using h2

lemma codeAt_quad : CodeAt prog 175 blk_quad := by
  unfold prog
  have h1 : CodeAt (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff ++ blk_best ++ blk_quad)
      ((blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff ++ blk_best).length + 0) blk_quad :=
    codeAt_append_right (codeAt_self blk_quad)
  have hlen : (blk_init ++ blk_gen ++ blk_n5_setup ++ blk_sortx ++ blk_sorty ++ blk_ry_roff ++ blk_best).length + 0 = 175 := by
    simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx, len_sorty, len_ry_roff, len_best]
  rw [hlen] at h1
  have h2 := codeAt_append_left (b := blk_halt) h1
    (by simp only [List.length_append, len_init, len_gen, len_n5_setup, len_sortx, len_sorty, len_ry_roff, len_best, len_quad]; omega)
  simpa only [List.append_assoc] using h2

lemma step_blk {k : ℕ} {v : ℕ → Vector} {target : Vector} {base i : ℕ} {blk : List Instruction}
    (hc : CodeAt prog base blk) (s : State) (hpc : s.pc = base + i) (hi : i < blk.length)
    {ins : Instruction} (hins : blk[i]? = some ins) :
    Runs prog k v target 1 s (execIns k v target ins s) :=
  step_at s hpc ((hc i hi).trans hins)

structure N5Env (k : ℕ) (target : Vector) (s : State) : Prop extends InitEnv k 5 target s where
  hbx : s.natReg 6 = 50
  hby : s.natReg 7 = 50 + k
  hbr : s.natReg 8 = 50 + 2 * k
  hbo : s.natReg 9 = 50 + 3 * k
  hkp1 : s.natReg 11 = k + 1
  hbb : s.natReg 10 = 50 + 4 * k + 1

lemma N5Env.with_pc {k : ℕ} {target : Vector} {s : State} (h : N5Env k target s) (p : ℕ) :
    N5Env k target { s with pc := p } :=
  ⟨h.toInitEnv.with_pc p, h.hbx, h.hby, h.hbr, h.hbo, h.hkp1, h.hbb⟩

lemma N5Env.putNat_ge {k : ℕ} {target : Vector} {s : State} (h : N5Env k target s)
    {d : ℕ} (hd : 14 ≤ d) (a : ℕ) :
    N5Env k target (s.putNat d a) :=
  ⟨⟨by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hk,
    by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hn,
    by rw [putNat_natReg_ne _ _ (by omega)]; exact h.h0,
    by rw [putNat_natReg_ne _ _ (by omega)]; exact h.h1,
    by rw [putNat_natReg_ne _ _ (by omega)]; exact h.h4,
    by rw [putNat_natReg_ne _ _ (by omega)]; exact h.h5,
    h.hf0, h.htx, h.hty, h.htz⟩,
   by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hbx,
   by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hby,
   by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hbr,
   by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hbo,
   by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hkp1,
   by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hbb⟩

lemma N5Env.putReal_ge {k : ℕ} {target : Vector} {s : State} (h : N5Env k target s)
    {d : ℕ} (hd : 4 ≤ d) (a : ℝ) :
    N5Env k target (s.putReal d a) :=
  ⟨⟨h.hk, h.hn, h.h0, h.h1, h.h4, h.h5,
    by rw [putReal_realReg_ne _ _ (by omega)]; exact h.hf0,
    by rw [putReal_realReg_ne _ _ (by omega)]; exact h.htx,
    by rw [putReal_realReg_ne _ _ (by omega)]; exact h.hty,
    by rw [putReal_realReg_ne _ _ (by omega)]; exact h.htz⟩,
   h.hbx, h.hby, h.hbr, h.hbo, h.hkp1, h.hbb⟩

structure N5EnvB (k B : ℕ) (target : Vector) (s : State) : Prop extends N5Env k target s where
  hB : s.natReg 12 = B
  hB1 : 1 ≤ B
  hBk : k ≤ B * B
  hBsqrt : B ≤ Nat.sqrt k + 1

lemma N5EnvB.with_pc {k B : ℕ} {target : Vector} {s : State} (h : N5EnvB k B target s) (p : ℕ) :
    N5EnvB k B target { s with pc := p } :=
  ⟨h.toN5Env.with_pc p, h.hB, h.hB1, h.hBk, h.hBsqrt⟩

lemma N5EnvB.putNat_ge {k B : ℕ} {target : Vector} {s : State} (h : N5EnvB k B target s)
    {d : ℕ} (hd : 14 ≤ d) (a : ℕ) :
    N5EnvB k B target (s.putNat d a) :=
  ⟨h.toN5Env.putNat_ge hd a, by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hB, h.hB1, h.hBk, h.hBsqrt⟩

lemma N5EnvB.putReal_ge {k B : ℕ} {target : Vector} {s : State} (h : N5EnvB k B target s)
    {d : ℕ} (hd : 4 ≤ d) (a : ℝ) :
    N5EnvB k B target (s.putReal d a) :=
  ⟨h.toN5Env.putReal_ge hd a, h.hB, h.hB1, h.hBk, h.hBsqrt⟩

/-! #### 6.1 `sqrt_loop` and `init_ord_loop` (`blk_n5_setup`) -/

lemma run_sqrt_loop (k : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∀ d (B : ℕ) (s : State), B + d = Nat.sqrt k + 1 → 1 ≤ B →
      s.pc = 71 → N5Env k target s →
      s.natReg 12 = B → s.natReg 13 = B * B →
      ∃ t ≤ 6 * d + 1, ∃ B' s', Runs prog k v target t s s' ∧
        s'.pc = 77 ∧ N5EnvB k B' target s' := by
  intro d
  induction d with
  | zero =>
    intro B s hd hB1 hpc henv hB hsq
    have hBk : k ≤ B * B := by
      have h1 : B = Nat.sqrt k + 1 := by omega
      rw [h1]
      exact Nat.le_of_lt (Nat.lt_succ_sqrt k)
    have hstep : Runs prog k v target 1 s { s with pc := 77 } := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 8) s hpc
        (by rw [len_n5_setup]; omega) (ins := .ifNatLE 0 13 77 72) rfl
      simpa [execIns, henv.hk, hsq, hBk] using h
    exact ⟨1, by omega, B, _, hstep, rfl, ⟨henv.with_pc _, hB, hB1, hBk, by omega⟩⟩
  | succ d ih =>
    intro B s hd hB1 hpc henv hB hsq
    by_cases hBk : k ≤ B * B
    · have hstep : Runs prog k v target 1 s { s with pc := 77 } := by
        have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 8) s hpc
          (by rw [len_n5_setup]; omega) (ins := .ifNatLE 0 13 77 72) rfl
        simpa [execIns, henv.hk, hsq, hBk] using h
      exact ⟨1, by omega, B, _, hstep, rfl, ⟨henv.with_pc _, hB, hB1, hBk, by omega⟩⟩
    · have h1 : Runs prog k v target 1 s { s with pc := 72 } := by
        have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 8) s hpc
          (by rw [len_n5_setup]; omega) (ins := .ifNatLE 0 13 77 72) rfl
        simpa [execIns, henv.hk, hsq, hBk] using h
      let s1 := { s with pc := 72 }
      have h2 : Runs prog k v target 1 s1 (s1.putNat 13 (B * B + B)) := by
        have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 9) s1 rfl
          (by rw [len_n5_setup]; omega) (ins := .natAdd 13 13 12) rfl
        simpa [execIns, s1, hsq, hB] using h
      let s2 := s1.putNat 13 (B * B + B)
      have h3 : Runs prog k v target 1 s2 (s2.putNat 13 (B * B + B + B)) := by
        have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 10) s2 rfl
          (by rw [len_n5_setup]; omega) (ins := .natAdd 13 13 12) rfl
        simpa [execIns, s2, s1, hB] using h
      let s3 := s2.putNat 13 (B * B + B + B)
      have h4 : Runs prog k v target 1 s3 (s3.putNat 13 (B * B + B + B + 1)) := by
        have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 11) s3 rfl
          (by rw [len_n5_setup]; omega) (ins := .natAdd 13 13 3) rfl
        simpa [execIns, s3, s2, s1, henv.h1] using h
      let s4 := s3.putNat 13 (B * B + B + B + 1)
      have h5 : Runs prog k v target 1 s4 (s4.putNat 12 (B + 1)) := by
        have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 12) s4 rfl
          (by rw [len_n5_setup]; omega) (ins := .natAdd 12 12 3) rfl
        simpa [execIns, s4, s3, s2, s1, hB, henv.h1] using h
      let s5 := s4.putNat 12 (B + 1)
      have h6 : Runs prog k v target 1 s5 { s5 with pc := 71 } := by
        have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 13) s5 rfl
          (by rw [len_n5_setup]; omega) (ins := .jump 71) rfl
        simpa [execIns, s5] using h
      let s6 := { s5 with pc := 71 }
      have henv6 : N5Env k target s6 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, henv.hf0, henv.htx, henv.hty, henv.htz⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [s6, s5, s4, s3, s2, s1, henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5,
            henv.hbx, henv.hby, henv.hbr, henv.hbo, henv.hkp1, henv.hbb]
      have hsq6 : s6.natReg 13 = (B + 1) * (B + 1) := by
        simp [s6, s5, s4]; ring
      rcases ih (B + 1) s6 (by omega) (by omega) rfl henv6 (by simp [s6, s5]) hsq6 with
        ⟨t, ht, B', s', hrun, hpc', henv'⟩
      exact ⟨6 + t, by omega, B', s',
        (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans hrun, hpc', henv'⟩

lemma run_init_ord_loop (k B : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∀ d (i : ℕ) (s : State), i + d = k → s.pc = 78 →
      N5EnvB k B target s → s.natReg 14 = i →
      (∀ r < i, s.natReg (50 + r) = r ∧ s.natReg (50 + k + r) = r) →
      ∃ t ≤ 7 * d + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 85 ∧
        N5EnvB k B target s' ∧ ∀ r < k, s'.natReg (50 + r) = r ∧ s'.natReg (50 + k + r) = r := by
  intro d
  induction d with
  | zero =>
    intro i s hi hpc henv hri hfill
    have hik : k ≤ i := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 85 } := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 15) s hpc
        (by rw [len_n5_setup]; omega) (ins := .ifNatLE 0 14 85 79) rfl
      simpa [execIns, henv.hk, hri, hik] using h
    exact ⟨1, by omega, _, hstep, rfl, henv.with_pc _, fun r hr => hfill r (by omega)⟩
  | succ d ih =>
    intro i s hi hpc henv hri hfill
    have hlt : ¬ k ≤ i := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 79 } := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 15) s hpc
        (by rw [len_n5_setup]; omega) (ins := .ifNatLE 0 14 85 79) rfl
      simpa [execIns, henv.hk, hri, hlt] using h
    let s1 := { s with pc := 79 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 18 (50 + i)) := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 16) s1 rfl
        (by rw [len_n5_setup]; omega) (ins := .natAdd 18 6 14) rfl
      simpa [execIns, s1, henv.hbx, hri] using h
    let s2 := s1.putNat 18 (50 + i)
    have h3 : Runs prog k v target 1 s2 (s2.putNat (50 + i) i) := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 17) s2 rfl
        (by rw [len_n5_setup]; omega) (ins := .natStore 18 14) rfl
      simpa [execIns, s2, s1, hri] using h
    let s3 := s2.putNat (50 + i) i
    have h4 : Runs prog k v target 1 s3 (s3.putNat 18 (50 + k + i)) := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 18) s3 rfl
        (by rw [len_n5_setup]; omega) (ins := .natAdd 18 7 14) rfl
      have hne1 : 7 ≠ 50 + i := by omega
      have hne2 : 14 ≠ 50 + i := by omega
      simpa [execIns, s3, s2, s1, hne1, hne2, henv.hby, hri] using h
    let s4 := s3.putNat 18 (50 + k + i)
    have h5 : Runs prog k v target 1 s4 (s4.putNat (50 + k + i) i) := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 19) s4 rfl
        (by rw [len_n5_setup]; omega) (ins := .natStore 18 14) rfl
      have hne : 14 ≠ 50 + i := by omega
      simpa [execIns, s4, s3, s2, s1, hne, hri] using h
    let s5 := s4.putNat (50 + k + i) i
    have h6 : Runs prog k v target 1 s5 (s5.putNat 14 (i + 1)) := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 20) s5 rfl
        (by rw [len_n5_setup]; omega) (ins := .natAdd 14 14 3) rfl
      have hne1 : 14 ≠ 50 + k + i := by omega
      have hne2 : 14 ≠ 50 + i := by omega
      have hne3 : 3 ≠ 50 + k + i := by omega
      have hne4 : 3 ≠ 50 + i := by omega
      simpa [execIns, s5, s4, s3, s2, s1, hne1, hne2, hne3, hne4, hri, henv.h1] using h
    let s6 := s5.putNat 14 (i + 1)
    have h7 : Runs prog k v target 1 s6 { s6 with pc := 78 } := by
      have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 21) s6 rfl
        (by rw [len_n5_setup]; omega) (ins := .jump 78) rfl
      simpa [execIns, s6] using h
    let s7 := { s6 with pc := 78 }
    have henv7 : N5EnvB k B target s7 :=
      (((((henv.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _ |>.with_pc _
    have hfill7 : ∀ r < i + 1, s7.natReg (50 + r) = r ∧ s7.natReg (50 + k + r) = r := by
      intro r hr
      by_cases hre : r = i
      · subst hre
        constructor
        · simp only [s7, s6, s5, s4, s3]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
            putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
        · simp only [s7, s6, s5]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
      · constructor
        · simp only [s7, s6, s5, s4, s3, s2, s1]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
            putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
            putNat_natReg_ne _ _ (by omega)]
          exact (hfill r (by omega)).1
        · simp only [s7, s6, s5, s4, s3, s2, s1]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
            putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
            putNat_natReg_ne _ _ (by omega)]
          exact (hfill r (by omega)).2
    rcases ih (i + 1) s7 (by omega) rfl henv7 (by simp [s7, s6]) hfill7 with
      ⟨t, ht, s', hrun, hpc', henv', hfill'⟩
    exact ⟨7 + t, by omega, s',
      ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans hrun,
      hpc', henv', hfill'⟩

lemma run_n5_setup (k : ℕ) (v : ℕ → Vector) (target : Vector) {s : State}
    (hpc : s.pc = 63) (henv : InitEnv k 5 target s) :
    ∃ t ≤ 7 * k + 6 * Nat.sqrt k + 16, ∃ B s', Runs prog k v target t s s' ∧
      s'.pc = 85 ∧ N5EnvB k B target s' ∧
      ∀ r < k, s'.natReg (50 + r) = r ∧ s'.natReg (50 + k + r) = r := by
  have h1 : Runs prog k v target 1 s (s.putNat 6 50) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 0) s hpc
      (by rw [len_n5_setup]; omega) (ins := .natConst 6 50) rfl
    simpa [execIns] using h
  let s1 := s.putNat 6 50
  have h2 : Runs prog k v target 1 s1 (s1.putNat 7 (50 + k)) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 1) s1
      (by simp [s1, hpc]) (by rw [len_n5_setup]; omega) (ins := .natAdd 7 6 0) rfl
    simpa [execIns, s1, henv.hk] using h
  let s2 := s1.putNat 7 (50 + k)
  have h3 : Runs prog k v target 1 s2 (s2.putNat 8 (50 + 2 * k)) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 2) s2
      (by simp [s2, s1, hpc]) (by rw [len_n5_setup]; omega) (ins := .natAdd 8 7 0) rfl
    have heq : 50 + k + k = 50 + 2 * k := by omega
    simpa [execIns, s2, s1, henv.hk, heq] using h
  let s3 := s2.putNat 8 (50 + 2 * k)
  have h4 : Runs prog k v target 1 s3 (s3.putNat 9 (50 + 3 * k)) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 3) s3
      (by simp [s3, s2, s1, hpc]) (by rw [len_n5_setup]; omega) (ins := .natAdd 9 8 0) rfl
    have heq : 50 + 2 * k + k = 50 + 3 * k := by omega
    simpa [execIns, s3, s2, s1, henv.hk, heq] using h
  let s4 := s3.putNat 9 (50 + 3 * k)
  have h5 : Runs prog k v target 1 s4 (s4.putNat 11 (k + 1)) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 4) s4
      (by simp [s4, s3, s2, s1, hpc]) (by rw [len_n5_setup]; omega) (ins := .natAdd 11 0 3) rfl
    simpa [execIns, s4, s3, s2, s1, henv.hk, henv.h1] using h
  let s5 := s4.putNat 11 (k + 1)
  have h6 : Runs prog k v target 1 s5 (s5.putNat 10 (50 + 4 * k + 1)) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 5) s5
      (by simp [s5, s4, s3, s2, s1, hpc]) (by rw [len_n5_setup]; omega) (ins := .natAdd 10 9 11) rfl
    have heq : 50 + 3 * k + (k + 1) = 50 + 4 * k + 1 := by omega
    simpa [execIns, s5, s4, s3, s2, s1, heq] using h
  let s6 := s5.putNat 10 (50 + 4 * k + 1)
  have h7 : Runs prog k v target 1 s6 (s6.putNat 12 1) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 6) s6
      (by simp [s6, s5, s4, s3, s2, s1, hpc]) (by rw [len_n5_setup]; omega) (ins := .natConst 12 1) rfl
    simpa [execIns, s6] using h
  let s7 := s6.putNat 12 1
  have h8 : Runs prog k v target 1 s7 (s7.putNat 13 1) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 7) s7
      (by simp [s7, s6, s5, s4, s3, s2, s1, hpc]) (by rw [len_n5_setup]; omega) (ins := .natConst 13 1) rfl
    simpa [execIns, s7] using h
  let s8 := s7.putNat 13 1
  have henv8 : N5Env k target s8 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, henv.hf0, henv.htx, henv.hty, henv.htz⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s8, s7, s6, s5, s4, s3, s2, s1, henv.hk, henv.hn, henv.h0, henv.h1, henv.h4, henv.h5]
  rcases run_sqrt_loop k v target (Nat.sqrt k) 1 s8 (by omega) le_rfl
    (by simp [s8, s7, s6, s5, s4, s3, s2, s1, hpc]) henv8 (by simp [s8, s7]) (by simp [s8]) with
    ⟨tsq, htsq, B, s9, hsq, hpc9, henv9⟩
  have h10 : Runs prog k v target 1 s9 (s9.putNat 14 0) := by
    have h := step_blk codeAt_n5_setup (k := k) (v := v) (target := target) (i := 14) s9 hpc9
      (by rw [len_n5_setup]; omega) (ins := .natConst 14 0) rfl
    simpa [execIns] using h
  let s10 := s9.putNat 14 0
  rcases run_init_ord_loop k B v target k 0 s10 (Nat.zero_add k) (by simp [s10, hpc9])
    (henv9.putNat_ge (by omega) 0) (by simp [s10]) (fun r hr => absurd hr (Nat.not_lt_zero _)) with
    ⟨ti, hti, s11, hinit, hpc11, henv11, hfill11⟩
  have hpre8 := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
  exact ⟨8 + tsq + 1 + ti, by omega, B, s11, ((hpre8.trans hsq).trans h10).trans hinit,
    hpc11, henv11, hfill11⟩

/-! #### 6.2 Permutation & Bubble-Sort Helpers (`blk_sortx`, `blk_sorty`) -/

def IsPermOn (k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < k, f i < k) ∧ (∀ i < k, ∀ j < k, f i = f j → i = j)

lemma isPermOn_id (k : ℕ) : IsPermOn k id :=
  ⟨fun _ hi => hi, fun _ _ _ _ h => h⟩

lemma isPermOn_surj {k : ℕ} {f : ℕ → ℕ} (h : IsPermOn k f) :
    ∀ u < k, ∃ i < k, f i = u := by
  let g : Fin k → Fin k := fun i => ⟨f i.val, h.1 i.val i.isLt⟩
  have hinj : Function.Injective g := by
    intro a b hab
    exact Fin.ext (h.2 a.val a.isLt b.val b.isLt (congrArg Fin.val hab))
  have hsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hinj
  intro u hu
  rcases hsurj ⟨u, hu⟩ with ⟨i, hi⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

lemma isPermOn_swap {k a b : ℕ} {f : ℕ → ℕ} (h : IsPermOn k f) (ha : a < k) (hb : b < k)
    (hab : a ≠ b) :
    IsPermOn k (fun r => if r = b then f a else if r = a then f b else f r) := by
  constructor
  · intro i hi
    by_cases h1 : i = b
    · simp only [h1, ↓reduceIte]; exact h.1 a ha
    · by_cases h2 : i = a
      · simp only [h2, hab, ↓reduceIte]; exact h.1 b hb
      · simp only [h1, h2, ↓reduceIte]; exact h.1 i hi
  · intro i hi j hj heq
    by_cases hi1 : i = b <;> by_cases hi2 : i = a <;>
    by_cases hj1 : j = b <;> by_cases hj2 : j = a
    all_goals simp only [hi1, hi2, hj1, hj2, hab, ↓reduceIte] at heq
    all_goals try omega
    · have := h.2 a ha b hb heq; omega
    · have := h.2 a ha j hj heq; omega
    · have := h.2 b hb a ha heq; omega
    · have := h.2 b hb j hj heq; omega
    · have := h.2 i hi a ha heq; omega
    · have := h.2 i hi b hb heq; omega
    · exact h.2 i hi j hj heq

def SuffixSorted (k m : ℕ) (key : ℕ → ℝ) (f : ℕ → ℕ) : Prop :=
  ∀ r s, r < s → s < k → k - m ≤ s → key (f r) ≤ key (f s)

lemma run_sortx_inner (k B : ℕ) (v : ℕ → Vector) (target : Vector) (m : ℕ) (hm : m < k) :
    ∀ d (j : ℕ) (s : State), j + 1 + d = k → s.pc = 88 →
      N5EnvB k B target s → s.natReg 14 = m → s.natReg 15 = j →
      IsPermOn k (fun r => s.natReg (50 + r)) →
      SuffixSorted k m (fun u => v u 0) (fun r => s.natReg (50 + r)) →
      (j < k - m → ∀ r ≤ j, v (s.natReg (50 + r)) 0 ≤ v (s.natReg (50 + j)) 0) →
      (k - m ≤ j → SuffixSorted k (m + 1) (fun u => v u 0) (fun r => s.natReg (50 + r))) →
      ∃ t ≤ 14 * d + 2, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 101 ∧
        N5EnvB k B target s' ∧ s'.natReg 14 = m ∧
        IsPermOn k (fun r => s'.natReg (50 + r)) ∧
        SuffixSorted k (m + 1) (fun u => v u 0) (fun r => s'.natReg (50 + r)) ∧
        ∀ r, r < 50 + k ∨ 50 + k ≤ r → (r ≥ 50 + k → s'.natReg r = s.natReg r) := by
  intro d
  induction d with
  | zero =>
    intro j s hj hpc henv hri hrj hperm hsuf hmax hdone
    have h1 : Runs prog k v target 1 s (s.putNat 18 (j + 1)) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_sortx]; omega) (ins := .natAdd 18 15 3) rfl
      simpa [execIns, hrj, henv.h1] using h
    let s1 := s.putNat 18 (j + 1)
    have hge : k ≤ j + 1 := by omega
    have h2 : Runs prog k v target 1 s1 { s1 with pc := 101 } := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 4) s1
        (by simp [s1, hpc]) (by rw [len_sortx]; omega)
        (ins := .ifNatLE 0 18 101 90) rfl
      simpa [execIns, s1, henv.hk, hge] using h
    let s2 := { s1 with pc := 101 }
    have hsuf' : SuffixSorted k (m + 1) (fun u => v u 0) (fun r => s.natReg (50 + r)) := by
      by_cases hjm : k - m ≤ j
      · exact hdone hjm
      · intro r q hrq hqk hqm
        by_cases hqm' : k - m ≤ q
        · exact hsuf r q hrq hqk hqm'
        · have hqj : q = j := by omega
          subst hqj
          exact hmax (by omega) r (by omega)
    have hreg : ∀ r, 50 ≤ r → s2.natReg r = s.natReg r := by
      intro r hr; simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]
    refine ⟨2, by omega, s2, h1.trans h2, rfl, (henv.putNat_ge (by omega) _).with_pc _,
      by simp [s2, s1, hri], ?_, ?_, fun r _ hr => hreg r (by omega)⟩
    · simpa only [show ∀ r, s2.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg _ (by omega)] using hperm
    · simpa only [show ∀ r, s2.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg _ (by omega)] using hsuf'
  | succ d ih =>
    intro j s hj hpc henv hri hrj hperm hsuf hmax hdone
    have h1 : Runs prog k v target 1 s (s.putNat 18 (j + 1)) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_sortx]; omega) (ins := .natAdd 18 15 3) rfl
      simpa [execIns, hrj, henv.h1] using h
    let s1 := s.putNat 18 (j + 1)
    have hlt : ¬ k ≤ j + 1 := by omega
    have h2 : Runs prog k v target 1 s1 { s1 with pc := 90 } := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 4) s1
        (by simp [s1, hpc]) (by rw [len_sortx]; omega)
        (ins := .ifNatLE 0 18 101 90) rfl
      simpa [execIns, s1, henv.hk, hlt] using h
    let s2 := { s1 with pc := 90 }
    have h3 : Runs prog k v target 1 s2 (s2.putNat 19 (50 + j)) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 5) s2 rfl
        (by rw [len_sortx]; omega) (ins := .natAdd 19 6 15) rfl
      simpa [execIns, s2, s1, henv.hbx, hrj] using h
    let s3 := s2.putNat 19 (50 + j)
    have h4 : Runs prog k v target 1 s3 (s3.putNat 20 (50 + (j + 1))) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 6) s3 rfl
        (by rw [len_sortx]; omega) (ins := .natAdd 20 6 18) rfl
      simpa [execIns, s3, s2, s1, henv.hbx] using h
    let s4 := s3.putNat 20 (50 + (j + 1))
    let vp := s.natReg (50 + j)
    let vq := s.natReg (50 + (j + 1))
    have hvp_lt : vp < k := hperm.1 j (by omega)
    have hvq_lt : vq < k := hperm.1 (j + 1) (by omega)
    have h5 : Runs prog k v target 1 s4 (s4.putNat 16 vp) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 7) s4 rfl
        (by rw [len_sortx]; omega) (ins := .natLoad 16 19) rfl
      have ht2 : s4.natReg 19 = 50 + j := by simp [s4, s3]
      have hval : s4.natReg (50 + j) = vp := by
        simp only [s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      simpa [execIns, ht2, hval] using h
    let s5 := s4.putNat 16 vp
    have h6 : Runs prog k v target 1 s5 (s5.putNat 17 vq) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 8) s5 rfl
        (by rw [len_sortx]; omega) (ins := .natLoad 17 20) rfl
      have ht3 : s5.natReg 20 = 50 + (j + 1) := by simp [s5, s4]
      have hval : s5.natReg (50 + (j + 1)) = vq := by
        simp only [s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      simpa [execIns, ht3, hval] using h
    let s6 := s5.putNat 17 vq
    have h7 : Runs prog k v target 1 s6 (s6.putReal 10 (v vp 0)) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 9) s6 rfl
        (by rw [len_sortx]; omega) (ins := .readPoint 10 16 0) rfl
      simpa [execIns, s6, s5, hvp_lt] using h
    let s7 := s6.putReal 10 (v vp 0)
    have h8 : Runs prog k v target 1 s7 (s7.putReal 11 (v vq 0)) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 10) s7 rfl
        (by rw [len_sortx]; omega) (ins := .readPoint 11 17 0) rfl
      simpa [execIns, s7, s6, hvq_lt] using h
    let s8 := s7.putReal 11 (v vq 0)
    have hpre8 := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
    have henv8 : N5EnvB k B target s8 :=
      (((((((henv.putNat_ge (by omega) _).with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putReal_ge (by omega) _).putReal_ge (by omega) _
    by_cases hle : v vp 0 ≤ v vq 0
    · -- No swap
      have h9 : Runs prog k v target 1 s8 { s8 with pc := 99 } := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 11) s8 rfl
          (by rw [len_sortx]; omega) (ins := .ifRealLE 10 11 99 97) rfl
        simpa [execIns, s8, s7, hle] using h
      let s9 := { s8 with pc := 99 }
      have h10 : Runs prog k v target 1 s9 (s9.putNat 15 (j + 1)) := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 14) s9 rfl
          (by rw [len_sortx]; omega) (ins := .natAdd 15 15 3) rfl
        simpa [execIns, s9, s8, s7, s6, s5, s4, s3, s2, s1, hrj, henv.h1] using h
      let s10 := s9.putNat 15 (j + 1)
      have h11 : Runs prog k v target 1 s10 { s10 with pc := 88 } := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 15) s10 rfl
          (by rw [len_sortx]; omega) (ins := .jump 88) rfl
        simpa [execIns, s10] using h
      let s11 := { s10 with pc := 88 }
      have hreg11 : ∀ r, 50 ≤ r → s11.natReg r = s.natReg r := by
        intro r hr
        simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      have hmax' : j + 1 < k - m → ∀ r ≤ j + 1, v (s.natReg (50 + r)) 0 ≤ v (s.natReg (50 + (j + 1))) 0 := by
        intro hlt' r hr
        by_cases hre : r = j + 1
        · subst hre; exact le_rfl
        · exact le_trans (hmax (by omega) r (by omega)) hle
      have hdone' : k - m ≤ j + 1 → SuffixSorted k (m + 1) (fun u => v u 0) (fun r => s.natReg (50 + r)) := by
        intro hge'
        by_cases hjm : k - m ≤ j
        · exact hdone hjm
        · intro r q hrq hqk hqm
          by_cases hqm' : k - m ≤ q
          · exact hsuf r q hrq hqk hqm'
          · have hqj : q = j := by omega
            subst hqj; exact hmax (by omega) r (by omega)
      rcases ih (j + 1) s11 (by omega) rfl ((henv8.with_pc _).putNat_ge (by omega) _ |>.with_pc _)
        (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hri]) (by simp [s11, s10])
        (by simpa only [show ∀ r, s11.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg11 _ (by omega)] using hperm)
        (by simpa only [show ∀ r, s11.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg11 _ (by omega)] using hsuf)
        (by simpa only [show ∀ r, s11.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg11 _ (by omega)] using hmax')
        (by simpa only [show ∀ r, s11.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg11 _ (by omega)] using hdone') with
        ⟨t, ht, s', hrun, hpc', henv', hri', hperm', hsuf', hpres'⟩
      refine ⟨11 + t, by omega, s', (((hpre8.trans h9).trans h10).trans h11).trans hrun,
        hpc', henv', hri', hperm', hsuf', fun r hdis hr => (hpres' r hdis hr).trans (hreg11 r (by omega))⟩
    · -- Swap: note j + 1 < k - m MUST hold since otherwise hsuf gives v vp 0 ≤ v vq 0!
      have hjm_lt : j + 1 < k - m := by
        by_contra hge
        exact hle (hsuf j (j + 1) (by omega) (by omega) (by omega))
      have h9 : Runs prog k v target 1 s8 { s8 with pc := 97 } := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 11) s8 rfl
          (by rw [len_sortx]; omega) (ins := .ifRealLE 10 11 99 97) rfl
        simpa [execIns, s8, s7, hle] using h
      let s9 := { s8 with pc := 97 }
      have h10 : Runs prog k v target 1 s9 (s9.putNat (50 + j) vq) := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 12) s9 rfl
          (by rw [len_sortx]; omega) (ins := .natStore 19 17) rfl
        simpa [execIns, s9, s8, s7, s6, s5, s4, s3] using h
      let s10 := s9.putNat (50 + j) vq
      have h11 : Runs prog k v target 1 s10 (s10.putNat (50 + (j + 1)) vp) := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 13) s10 rfl
          (by rw [len_sortx]; omega) (ins := .natStore 20 16) rfl
        have hne1 : 20 ≠ 50 + j := by omega
        have hne2 : 16 ≠ 50 + j := by omega
        simpa [execIns, s10, s9, s8, s7, s6, s5, s4, hne1, hne2] using h
      let s11 := s10.putNat (50 + (j + 1)) vp
      have h12 : Runs prog k v target 1 s11 (s11.putNat 15 (j + 1)) := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 14) s11 rfl
          (by rw [len_sortx]; omega) (ins := .natAdd 15 15 3) rfl
        have hne1 : 15 ≠ 50 + (j + 1) := by omega
        have hne2 : 15 ≠ 50 + j := by omega
        have hne3 : 3 ≠ 50 + (j + 1) := by omega
        have hne4 : 3 ≠ 50 + j := by omega
        simpa [execIns, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          hne1, hne2, hne3, hne4, hrj, henv.h1] using h
      let s12 := s11.putNat 15 (j + 1)
      have h13 : Runs prog k v target 1 s12 { s12 with pc := 88 } := by
        have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 15) s12 rfl
          (by rw [len_sortx]; omega) (ins := .jump 88) rfl
        simpa [execIns, s12] using h
      let s13 := { s12 with pc := 88 }
      have hsw : ∀ r, s13.natReg (50 + r) =
          if r = j + 1 then vp else if r = j then vq else s.natReg (50 + r) := by
        intro r
        by_cases h1r : r = j + 1
        · subst h1r
          simp only [↓reduceIte, s13, s12, s11]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
        · by_cases h2r : r = j
          · subst h2r
            simp only [h1r, ↓reduceIte, s13, s12, s11, s10]
            rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
          · simp only [h1r, h2r, ↓reduceIte, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
            rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
              putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
              putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
              putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      have hpres13 : ∀ r, 50 + k ≤ r → s13.natReg r = s.natReg r := by
        intro r hr
        simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      have hperm13 : IsPermOn k (fun r => s13.natReg (50 + r)) := by
        have h := isPermOn_swap hperm (by omega : j < k) (by omega : j + 1 < k) (by omega)
        simpa only [show (fun r => s13.natReg (50 + r)) = _ from funext hsw] using h
      have hsuf13 : SuffixSorted k m (fun u => v u 0) (fun r => s13.natReg (50 + r)) := by
        intro r q hrq hqk hqm
        dsimp only
        rw [hsw r, hsw q]
        have hq1 : q ≠ j + 1 := by omega
        have hq2 : q ≠ j := by omega
        simp only [hq1, hq2, ↓reduceIte]
        by_cases hr1 : r = j + 1
        · simp only [hr1, ↓reduceIte]; exact hsuf j q (by omega) hqk hqm
        · by_cases hr2 : r = j
          · simp only [hr2, show ¬ j = j + 1 by omega, ↓reduceIte]; exact hsuf (j + 1) q (by omega) hqk hqm
          · simp only [hr1, hr2, ↓reduceIte]; exact hsuf r q hrq hqk hqm
      have hmax13 : j + 1 < k - m → ∀ r ≤ j + 1, v (s13.natReg (50 + r)) 0 ≤ v (s13.natReg (50 + (j + 1))) 0 := by
        intro _ r hr
        rw [hsw r, hsw (j + 1)]
        simp only [↓reduceIte]
        by_cases hr1 : r = j + 1
        · simp only [hr1, ↓reduceIte]; exact le_rfl
        · by_cases hr2 : r = j
          · simp only [hr2, show ¬ j = j + 1 by omega, ↓reduceIte]; exact le_of_not_ge hle
          · simp only [hr1, hr2, ↓reduceIte]; exact hmax (by omega) r (by omega)
      have henv13 : N5EnvB k B target s13 :=
        ((((henv8.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).with_pc _
      have hri13 : s13.natReg 14 = m := by
        simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hri
      rcases ih (j + 1) s13 (by omega) rfl henv13 hri13 (by simp [s13, s12]) hperm13 hsuf13
        hmax13 (fun hge => absurd hjm_lt (not_lt_of_ge hge)) with
        ⟨t, ht, s', hrun, hpc', henv', hri', hperm', hsuf', hpres'⟩
      refine ⟨13 + t, by omega, s',
        (((((hpre8.trans h9).trans h10).trans h11).trans h12).trans h13).trans hrun,
        hpc', henv', hri', hperm', hsuf', fun r hdis hr => (hpres' r hdis hr).trans (hpres13 r hr)⟩

lemma run_sortx_outer (k B : ℕ) (v : ℕ → Vector) (target : Vector) (hk : 1 ≤ k) :
    ∀ d (m : ℕ) (s : State), m + d = k → s.pc = 86 →
      N5EnvB k B target s → s.natReg 14 = m →
      IsPermOn k (fun r => s.natReg (50 + r)) →
      SuffixSorted k m (fun u => v u 0) (fun r => s.natReg (50 + r)) →
      ∃ t ≤ d * (14 * k + 6) + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 103 ∧
        N5EnvB k B target s' ∧
        IsPermOn k (fun r => s'.natReg (50 + r)) ∧
        (∀ i j, i ≤ j → j < k → v (s'.natReg (50 + i)) 0 ≤ v (s'.natReg (50 + j)) 0) ∧
        ∀ r, 50 + k ≤ r → s'.natReg r = s.natReg r := by
  intro d
  induction d with
  | zero =>
    intro m s hm hpc henv hri hperm hsuf
    have hmk : k ≤ m := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 103 } := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_sortx]; omega) (ins := .ifNatLE 0 14 103 87) rfl
      simpa [execIns, henv.hk, hri, hmk] using h
    refine ⟨1, by omega, _, hstep, rfl, henv.with_pc _, hperm, ?_, fun _ _ => rfl⟩
    intro i j hij hjk
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hsuf i j hlt hjk (by omega)
  | succ d ih =>
    intro m s hm hpc henv hri hperm hsuf
    have hlt : ¬ k ≤ m := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 87 } := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_sortx]; omega) (ins := .ifNatLE 0 14 103 87) rfl
      simpa [execIns, henv.hk, hri, hlt] using h
    let s1 := { s with pc := 87 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 15 0) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 2) s1 rfl
        (by rw [len_sortx]; omega) (ins := .natConst 15 0) rfl
      simpa [execIns, s1] using h
    let s2 := s1.putNat 15 0
    have hreg2 : ∀ r, 50 ≤ r → s2.natReg r = s.natReg r := by
      intro r hr; simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]
    rcases run_sortx_inner k B v target m (by omega) (k - 1) 0 s2 (by omega) rfl
      ((henv.with_pc _).putNat_ge (by omega) 0) (by simp [s2, s1, hri]) (by simp [s2])
      (by simpa only [show ∀ r, s2.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg2 _ (by omega)] using hperm)
      (by simpa only [show ∀ r, s2.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg2 _ (by omega)] using hsuf)
      (fun _ r hr => by obtain rfl : r = 0 := (by omega); exact le_rfl)
      (fun hge => by omega) with
      ⟨tin, htin, s3, hin, hpc3, henv3, hri3, hperm3, hsuf3, hpres3⟩
    have h4 : Runs prog k v target 1 s3 (s3.putNat 14 (m + 1)) := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 16) s3 hpc3
        (by rw [len_sortx]; omega) (ins := .natAdd 14 14 3) rfl
      simpa [execIns, hri3, henv3.h1] using h
    let s4 := s3.putNat 14 (m + 1)
    have h5 : Runs prog k v target 1 s4 { s4 with pc := 86 } := by
      have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 17) s4
        (by simp [s4, hpc3]) (by rw [len_sortx]; omega) (ins := .jump 86) rfl
      simpa [execIns, s4] using h
    let s5 := { s4 with pc := 86 }
    have hreg5 : ∀ r, 50 ≤ r → s5.natReg r = s3.natReg r := by
      intro r hr; simp only [s5, s4]; rw [putNat_natReg_ne _ _ (by omega)]
    rcases ih (m + 1) s5 (by omega) rfl ((henv3.putNat_ge (by omega) _).with_pc _)
      (by simp [s5, s4])
      (by simpa only [show ∀ r, s5.natReg (50 + r) = s3.natReg (50 + r) from fun r => hreg5 _ (by omega)] using hperm3)
      (by simpa only [show ∀ r, s5.natReg (50 + r) = s3.natReg (50 + r) from fun r => hreg5 _ (by omega)] using hsuf3) with
      ⟨trest, htrest, s', hrest, hpc', henv', hperm', hmono', hpres'⟩
    refine ⟨2 + tin + 2 + trest, ?_, s',
      ((((h1.trans h2).trans hin).trans h4).trans h5).trans hrest, hpc', henv', hperm', hmono',
      fun r hr => (hpres' r hr).trans ((hreg5 r (by omega)).trans ((hpres3 r (Or.inr hr) hr).trans (hreg2 r (by omega))))⟩
    have : 2 + tin + 2 + trest ≤ (d + 1) * (14 * k + 6) + 1 := by
      have hmul : (d + 1) * (14 * k + 6) = d * (14 * k + 6) + (14 * k + 6) := by ring
      omega
    exact this

lemma run_sortx (k B : ℕ) (v : ℕ → Vector) (target : Vector) (hk : 1 ≤ k) {s : State}
    (hpc : s.pc = 85) (henv : N5EnvB k B target s)
    (hperm : IsPermOn k (fun r => s.natReg (50 + r))) :
    ∃ t ≤ k * (14 * k + 6) + 2, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 103 ∧
      N5EnvB k B target s' ∧
      IsPermOn k (fun r => s'.natReg (50 + r)) ∧
      (∀ i j, i ≤ j → j < k → v (s'.natReg (50 + i)) 0 ≤ v (s'.natReg (50 + j)) 0) ∧
      ∀ r, 50 + k ≤ r → s'.natReg r = s.natReg r := by
  have h1 : Runs prog k v target 1 s (s.putNat 14 0) := by
    have h := step_blk codeAt_sortx (k := k) (v := v) (target := target) (i := 0) s hpc
      (by rw [len_sortx]; omega) (ins := .natConst 14 0) rfl
    simpa [execIns] using h
  let s1 := s.putNat 14 0
  have hreg1 : ∀ r, 50 ≤ r → s1.natReg r = s.natReg r := by
    intro r hr; simp only [s1]; rw [putNat_natReg_ne _ _ (by omega)]
  rcases run_sortx_outer k B v target hk k 0 s1 (Nat.zero_add k) (by simp [s1, hpc])
    (henv.putNat_ge (by omega) 0) (by simp [s1])
    (by simpa only [show ∀ r, s1.natReg (50 + r) = s.natReg (50 + r) from fun r => hreg1 _ (by omega)] using hperm)
    (fun _ q _ hqk hq0 => by omega) with
    ⟨t, ht, s', hrun, hpc', henv', hperm', hmono', hpres'⟩
  exact ⟨1 + t, by omega, s', h1.trans hrun, hpc', henv', hperm', hmono',
    fun r hr => (hpres' r hr).trans (hreg1 r (by omega))⟩


/-! #### 6.3 Sorting `ordY` (`blk_sorty`), `ry` & `rowOff` (`blk_ry_roff`), and `best` (`blk_best`) -/

lemma run_sorty_inner (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX : ℕ → ℕ)
    (hordX_lt : ∀ r < k, ordX r < k) (m : ℕ) (hm : m < k) :
    ∀ d (j : ℕ) (s : State), j + 1 + d = k → s.pc = 106 →
      N5EnvB k B target s → s.natReg 14 = m → s.natReg 15 = j →
      (∀ r < k, s.natReg (50 + r) = ordX r) →
      IsPermOn k (fun r => s.natReg (50 + k + r)) →
      SuffixSorted k m (fun p => v (ordX p) 1) (fun r => s.natReg (50 + k + r)) →
      (j < k - m → ∀ r ≤ j, v (ordX (s.natReg (50 + k + r))) 1 ≤ v (ordX (s.natReg (50 + k + j))) 1) →
      (k - m ≤ j → SuffixSorted k (m + 1) (fun p => v (ordX p) 1) (fun r => s.natReg (50 + k + r))) →
      ∃ t ≤ 18 * d + 2, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 123 ∧
        N5EnvB k B target s' ∧ s'.natReg 14 = m ∧
        (∀ r < k, s'.natReg (50 + r) = ordX r) ∧
        IsPermOn k (fun r => s'.natReg (50 + k + r)) ∧
        SuffixSorted k (m + 1) (fun p => v (ordX p) 1) (fun r => s'.natReg (50 + k + r)) := by
  intro d
  induction d with
  | zero =>
    intro j s hj hpc henv hri hrj hox hperm hsuf hmax hdone
    have h1 : Runs prog k v target 1 s (s.putNat 18 (j + 1)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_sorty]; omega) (ins := .natAdd 18 15 3) rfl
      simpa [execIns, hrj, henv.h1] using h
    let s1 := s.putNat 18 (j + 1)
    have hge : k ≤ j + 1 := by omega
    have h2 : Runs prog k v target 1 s1 { s1 with pc := 123 } := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 4) s1
        (by simp [s1, hpc]) (by rw [len_sorty]; omega)
        (ins := .ifNatLE 0 18 123 108) rfl
      simpa [execIns, s1, henv.hk, hge] using h
    let s2 := { s1 with pc := 123 }
    have hsuf' : SuffixSorted k (m + 1) (fun p => v (ordX p) 1) (fun r => s.natReg (50 + k + r)) := by
      by_cases hjm : k - m ≤ j
      · exact hdone hjm
      · intro r q hrq hqk hqm
        by_cases hqm' : k - m ≤ q
        · exact hsuf r q hrq hqk hqm'
        · have hqj : q = j := by omega
          subst hqj
          exact hmax (by omega) r (by omega)
    have hreg : ∀ r, 50 ≤ r → s2.natReg r = s.natReg r := by
      intro r hr; simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]
    refine ⟨2, by omega, s2, h1.trans h2, rfl, (henv.putNat_ge (by omega) _).with_pc _,
      by simp [s2, s1, hri], fun r hr => (hreg _ (by omega)).trans (hox r hr), ?_, ?_⟩
    · simpa only [show ∀ r, s2.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg _ (by omega)] using hperm
    · simpa only [show ∀ r, s2.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg _ (by omega)] using hsuf'
  | succ d ih =>
    intro j s hj hpc henv hri hrj hox hperm hsuf hmax hdone
    have h1 : Runs prog k v target 1 s (s.putNat 18 (j + 1)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_sorty]; omega) (ins := .natAdd 18 15 3) rfl
      simpa [execIns, hrj, henv.h1] using h
    let s1 := s.putNat 18 (j + 1)
    have hlt : ¬ k ≤ j + 1 := by omega
    have h2 : Runs prog k v target 1 s1 { s1 with pc := 108 } := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 4) s1
        (by simp [s1, hpc]) (by rw [len_sorty]; omega)
        (ins := .ifNatLE 0 18 123 108) rfl
      simpa [execIns, s1, henv.hk, hlt] using h
    let s2 := { s1 with pc := 108 }
    have h3 : Runs prog k v target 1 s2 (s2.putNat 19 (50 + k + j)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 5) s2 rfl
        (by rw [len_sorty]; omega) (ins := .natAdd 19 7 15) rfl
      simpa [execIns, s2, s1, henv.hby, hrj] using h
    let s3 := s2.putNat 19 (50 + k + j)
    have h4 : Runs prog k v target 1 s3 (s3.putNat 20 (50 + k + (j + 1))) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 6) s3 rfl
        (by rw [len_sorty]; omega) (ins := .natAdd 20 7 18) rfl
      simpa [execIns, s3, s2, s1, henv.hby] using h
    let s4 := s3.putNat 20 (50 + k + (j + 1))
    let vp := s.natReg (50 + k + j)
    let vq := s.natReg (50 + k + (j + 1))
    have hvp_lt : vp < k := hperm.1 j (by omega)
    have hvq_lt : vq < k := hperm.1 (j + 1) (by omega)
    have h5 : Runs prog k v target 1 s4 (s4.putNat 16 vp) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 7) s4 rfl
        (by rw [len_sorty]; omega) (ins := .natLoad 16 19) rfl
      have ht2 : s4.natReg 19 = 50 + k + j := by simp [s4, s3]
      have hval : s4.natReg (50 + k + j) = vp := by
        simp only [s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      simpa [execIns, ht2, hval] using h
    let s5 := s4.putNat 16 vp
    have h6 : Runs prog k v target 1 s5 (s5.putNat 17 vq) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 8) s5 rfl
        (by rw [len_sorty]; omega) (ins := .natLoad 17 20) rfl
      have ht3 : s5.natReg 20 = 50 + k + (j + 1) := by simp [s5, s4]
      have hval : s5.natReg (50 + k + (j + 1)) = vq := by
        simp only [s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      simpa [execIns, ht3, hval] using h
    let s6 := s5.putNat 17 vq
    have h7 : Runs prog k v target 1 s6 (s6.putNat 21 (50 + vp)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 9) s6 rfl
        (by rw [len_sorty]; omega) (ins := .natAdd 21 6 16) rfl
      simpa [execIns, s6, s5, s4, s3, s2, s1, henv.hbx] using h
    let s7 := s6.putNat 21 (50 + vp)
    have h8 : Runs prog k v target 1 s7 (s7.putNat 21 (ordX vp)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 10) s7 rfl
        (by rw [len_sorty]; omega) (ins := .natLoad 21 21) rfl
      have ht4 : s7.natReg 21 = 50 + vp := by simp [s7]
      have hval : s7.natReg (50 + vp) = ordX vp := by
        simp only [s7, s6, s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hox vp hvp_lt
      simpa [execIns, ht4, hval] using h
    let s8 := s7.putNat 21 (ordX vp)
    have h9 : Runs prog k v target 1 s8 (s8.putReal 10 (v (ordX vp) 1)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 11) s8 rfl
        (by rw [len_sorty]; omega) (ins := .readPoint 10 21 1) rfl
      simpa [execIns, s8, hordX_lt vp hvp_lt] using h
    let s9 := s8.putReal 10 (v (ordX vp) 1)
    have h10 : Runs prog k v target 1 s9 (s9.putNat 21 (50 + vq)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 12) s9 rfl
        (by rw [len_sorty]; omega) (ins := .natAdd 21 6 17) rfl
      simpa [execIns, s9, s8, s7, s6, s5, s4, s3, s2, s1, henv.hbx] using h
    let s10 := s9.putNat 21 (50 + vq)
    have h11 : Runs prog k v target 1 s10 (s10.putNat 21 (ordX vq)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 13) s10 rfl
        (by rw [len_sorty]; omega) (ins := .natLoad 21 21) rfl
      have ht4 : s10.natReg 21 = 50 + vq := by simp [s10]
      have hval : s10.natReg (50 + vq) = ordX vq := by
        simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first | rw [putNat_natReg_ne _ _ (by omega)] | rw [putReal_natReg] | simp only [])
        exact hox vq hvq_lt
      simpa [execIns, ht4, hval] using h
    let s11 := s10.putNat 21 (ordX vq)
    have h12 : Runs prog k v target 1 s11 (s11.putReal 11 (v (ordX vq) 1)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 14) s11 rfl
        (by rw [len_sorty]; omega) (ins := .readPoint 11 21 1) rfl
      simpa [execIns, s11, hordX_lt vq hvq_lt] using h
    let s12 := s11.putReal 11 (v (ordX vq) 1)
    have hpre12 := ((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12
    have henv12 : N5EnvB k B target s12 :=
      (((((((((((henv.putNat_ge (by omega) _).with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putReal_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putReal_ge (by omega) _
    by_cases hle : v (ordX vp) 1 ≤ v (ordX vq) 1
    · -- No swap
      have h13 : Runs prog k v target 1 s12 { s12 with pc := 121 } := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 15) s12 rfl
          (by rw [len_sorty]; omega) (ins := .ifRealLE 10 11 121 119) rfl
        simpa [execIns, s12, s11, s10, s9, hle] using h
      let s13 := { s12 with pc := 121 }
      have h14 : Runs prog k v target 1 s13 (s13.putNat 15 (j + 1)) := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 18) s13 rfl
          (by rw [len_sorty]; omega) (ins := .natAdd 15 15 3) rfl
        simpa [execIns, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hrj, henv.h1] using h
      let s14 := s13.putNat 15 (j + 1)
      have h15 : Runs prog k v target 1 s14 { s14 with pc := 106 } := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 19) s14 rfl
          (by rw [len_sorty]; omega) (ins := .jump 106) rfl
        simpa [execIns, s14] using h
      let s15 := { s14 with pc := 106 }
      have hreg15 : ∀ r, 50 ≤ r → s15.natReg r = s.natReg r := by
        intro r hr
        simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first | rw [putNat_natReg_ne _ _ (by omega)] | rw [putReal_natReg] | simp only [])
      have hmax' : j + 1 < k - m → ∀ r ≤ j + 1,
          v (ordX (s.natReg (50 + k + r))) 1 ≤ v (ordX (s.natReg (50 + k + (j + 1)))) 1 := by
        intro hlt' r hr
        by_cases hre : r = j + 1
        · subst hre; exact le_rfl
        · exact le_trans (hmax (by omega) r (by omega)) hle
      have hdone' : k - m ≤ j + 1 →
          SuffixSorted k (m + 1) (fun p => v (ordX p) 1) (fun r => s.natReg (50 + k + r)) := by
        intro hge'
        by_cases hjm : k - m ≤ j
        · exact hdone hjm
        · intro r q hrq hqk hqm
          by_cases hqm' : k - m ≤ q
          · exact hsuf r q hrq hqk hqm'
          · have hqj : q = j := by omega
            subst hqj; exact hmax (by omega) r (by omega)
      rcases ih (j + 1) s15 (by omega) rfl ((henv12.with_pc _).putNat_ge (by omega) _ |>.with_pc _)
        (by simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hri])
        (by simp [s15, s14])
        (fun r hr => (hreg15 _ (by omega)).trans (hox r hr))
        (by simpa only [show ∀ r, s15.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg15 _ (by omega)] using hperm)
        (by simpa only [show ∀ r, s15.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg15 _ (by omega)] using hsuf)
        (by simpa only [show ∀ r, s15.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg15 _ (by omega)] using hmax')
        (by simpa only [show ∀ r, s15.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg15 _ (by omega)] using hdone') with
        ⟨t, ht, s', hrun, hpc', henv', hri', hox', hperm', hsuf'⟩
      exact ⟨15 + t, by omega, s', (((hpre12.trans h13).trans h14).trans h15).trans hrun,
        hpc', henv', hri', hox', hperm', hsuf'⟩
    · -- Swap
      have hjm_lt : j + 1 < k - m := by
        by_contra hge
        exact hle (hsuf j (j + 1) (by omega) (by omega) (by omega))
      have h13 : Runs prog k v target 1 s12 { s12 with pc := 119 } := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 15) s12 rfl
          (by rw [len_sorty]; omega) (ins := .ifRealLE 10 11 121 119) rfl
        simpa [execIns, s12, s11, s10, s9, hle] using h
      let s13 := { s12 with pc := 119 }
      have h14 : Runs prog k v target 1 s13 (s13.putNat (50 + k + j) vq) := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 16) s13 rfl
          (by rw [len_sorty]; omega) (ins := .natStore 19 17) rfl
        simpa [execIns, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3] using h
      let s14 := s13.putNat (50 + k + j) vq
      have h15 : Runs prog k v target 1 s14 (s14.putNat (50 + k + (j + 1)) vp) := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 17) s14 rfl
          (by rw [len_sorty]; omega) (ins := .natStore 20 16) rfl
        have hne1 : 20 ≠ 50 + k + j := by omega
        have hne2 : 16 ≠ 50 + k + j := by omega
        simpa [execIns, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, hne1, hne2] using h
      let s15 := s14.putNat (50 + k + (j + 1)) vp
      have h16 : Runs prog k v target 1 s15 (s15.putNat 15 (j + 1)) := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 18) s15 rfl
          (by rw [len_sorty]; omega) (ins := .natAdd 15 15 3) rfl
        have hne1 : 15 ≠ 50 + k + (j + 1) := by omega
        have hne2 : 15 ≠ 50 + k + j := by omega
        have hne3 : 3 ≠ 50 + k + (j + 1) := by omega
        have hne4 : 3 ≠ 50 + k + j := by omega
        simpa [execIns, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          hne1, hne2, hne3, hne4, hrj, henv.h1] using h
      let s16 := s15.putNat 15 (j + 1)
      have h17 : Runs prog k v target 1 s16 { s16 with pc := 106 } := by
        have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 19) s16 rfl
          (by rw [len_sorty]; omega) (ins := .jump 106) rfl
        simpa [execIns, s16] using h
      let s17 := { s16 with pc := 106 }
      have hsw : ∀ r, s17.natReg (50 + k + r) =
          if r = j + 1 then vp else if r = j then vq else s.natReg (50 + k + r) := by
        intro r
        by_cases h1r : r = j + 1
        · subst h1r
          simp only [↓reduceIte, s17, s16, s15]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
        · by_cases h2r : r = j
          · subst h2r
            simp only [h1r, ↓reduceIte, s17, s16, s15, s14]
            rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
          · simp only [h1r, h2r, ↓reduceIte, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat (first | rw [putNat_natReg_ne _ _ (by omega)] | rw [putReal_natReg] | simp only [])
      have hox17 : ∀ r < k, s17.natReg (50 + r) = ordX r := by
        intro r hr
        simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first | rw [putNat_natReg_ne _ _ (by omega)] | rw [putReal_natReg] | simp only [])
        exact hox r hr
      have hperm17 : IsPermOn k (fun r => s17.natReg (50 + k + r)) := by
        have h := isPermOn_swap hperm (by omega : j < k) (by omega : j + 1 < k) (by omega)
        simpa only [show (fun r => s17.natReg (50 + k + r)) = _ from funext hsw] using h
      have hsuf17 : SuffixSorted k m (fun p => v (ordX p) 1) (fun r => s17.natReg (50 + k + r)) := by
        intro r q hrq hqk hqm
        dsimp only
        rw [hsw r, hsw q]
        have hq1 : q ≠ j + 1 := by omega
        have hq2 : q ≠ j := by omega
        simp only [hq1, hq2, ↓reduceIte]
        by_cases hr1 : r = j + 1
        · simp only [hr1, ↓reduceIte]; exact hsuf j q (by omega) hqk hqm
        · by_cases hr2 : r = j
          · simp only [hr2, show ¬ j = j + 1 by omega, ↓reduceIte]; exact hsuf (j + 1) q (by omega) hqk hqm
          · simp only [hr1, hr2, ↓reduceIte]; exact hsuf r q hrq hqk hqm
      have hmax17 : j + 1 < k - m → ∀ r ≤ j + 1,
          v (ordX (s17.natReg (50 + k + r))) 1 ≤ v (ordX (s17.natReg (50 + k + (j + 1)))) 1 := by
        intro _ r hr
        rw [hsw r, hsw (j + 1)]
        simp only [↓reduceIte]
        by_cases hr1 : r = j + 1
        · simp only [hr1, ↓reduceIte]; exact le_rfl
        · by_cases hr2 : r = j
          · simp only [hr2, show ¬ j = j + 1 by omega, ↓reduceIte]; exact le_of_not_ge hle
          · simp only [hr1, hr2, ↓reduceIte]; exact hmax (by omega) r (by omega)
      have henv17 : N5EnvB k B target s17 :=
        ((((henv12.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).with_pc _
      have hri17 : s17.natReg 14 = m := by
        simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first | rw [putNat_natReg_ne _ _ (by omega)] | rw [putReal_natReg] | simp only [])
        exact hri
      rcases ih (j + 1) s17 (by omega) rfl henv17 hri17 (by simp [s17, s16]) hox17 hperm17 hsuf17
        hmax17 (fun hge => absurd hjm_lt (not_lt_of_ge hge)) with
        ⟨t, ht, s', hrun, hpc', henv', hri', hox', hperm', hsuf'⟩
      exact ⟨17 + t, by omega, s',
        (((((hpre12.trans h13).trans h14).trans h15).trans h16).trans h17).trans hrun,
        hpc', henv', hri', hox', hperm', hsuf'⟩

lemma run_sorty_outer (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX : ℕ → ℕ)
    (hordX_lt : ∀ r < k, ordX r < k) (hk : 1 ≤ k) :
    ∀ d (m : ℕ) (s : State), m + d = k → s.pc = 104 →
      N5EnvB k B target s → s.natReg 14 = m →
      (∀ r < k, s.natReg (50 + r) = ordX r) →
      IsPermOn k (fun r => s.natReg (50 + k + r)) →
      SuffixSorted k m (fun p => v (ordX p) 1) (fun r => s.natReg (50 + k + r)) →
      ∃ t ≤ d * (18 * k + 6) + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 125 ∧
        N5EnvB k B target s' ∧
        (∀ r < k, s'.natReg (50 + r) = ordX r) ∧
        IsPermOn k (fun r => s'.natReg (50 + k + r)) ∧
        ∀ i j, i ≤ j → j < k →
          v (ordX (s'.natReg (50 + k + i))) 1 ≤ v (ordX (s'.natReg (50 + k + j))) 1 := by
  intro d
  induction d with
  | zero =>
    intro m s hm hpc henv hri hox hperm hsuf
    have hmk : k ≤ m := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 125 } := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_sorty]; omega) (ins := .ifNatLE 0 14 125 105) rfl
      simpa [execIns, henv.hk, hri, hmk] using h
    refine ⟨1, by omega, _, hstep, rfl, henv.with_pc _, hox, hperm, ?_⟩
    intro i j hij hjk
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hsuf i j hlt hjk (by omega)
  | succ d ih =>
    intro m s hm hpc henv hri hox hperm hsuf
    have hlt : ¬ k ≤ m := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 105 } := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_sorty]; omega) (ins := .ifNatLE 0 14 125 105) rfl
      simpa [execIns, henv.hk, hri, hlt] using h
    let s1 := { s with pc := 105 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 15 0) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 2) s1 rfl
        (by rw [len_sorty]; omega) (ins := .natConst 15 0) rfl
      simpa [execIns, s1] using h
    let s2 := s1.putNat 15 0
    have hreg2 : ∀ r, 50 ≤ r → s2.natReg r = s.natReg r := by
      intro r hr; simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]
    rcases run_sorty_inner k B v target ordX hordX_lt m (by omega) (k - 1) 0 s2 (by omega) rfl
      ((henv.with_pc _).putNat_ge (by omega) 0) (by simp [s2, s1, hri]) (by simp [s2])
      (fun r hr => (hreg2 _ (by omega)).trans (hox r hr))
      (by simpa only [show ∀ r, s2.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg2 _ (by omega)] using hperm)
      (by simpa only [show ∀ r, s2.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg2 _ (by omega)] using hsuf)
      (fun _ r hr => by obtain rfl : r = 0 := (by omega); exact le_rfl)
      (fun hge => by omega) with
      ⟨tin, htin, s3, hin, hpc3, henv3, hri3, hox3, hperm3, hsuf3⟩
    have h4 : Runs prog k v target 1 s3 (s3.putNat 14 (m + 1)) := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 20) s3 hpc3
        (by rw [len_sorty]; omega) (ins := .natAdd 14 14 3) rfl
      simpa [execIns, hri3, henv3.h1] using h
    let s4 := s3.putNat 14 (m + 1)
    have h5 : Runs prog k v target 1 s4 { s4 with pc := 104 } := by
      have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 21) s4
        (by simp [s4, hpc3]) (by rw [len_sorty]; omega) (ins := .jump 104) rfl
      simpa [execIns, s4] using h
    let s5 := { s4 with pc := 104 }
    have hreg5 : ∀ r, 50 ≤ r → s5.natReg r = s3.natReg r := by
      intro r hr; simp only [s5, s4]; rw [putNat_natReg_ne _ _ (by omega)]
    rcases ih (m + 1) s5 (by omega) rfl ((henv3.putNat_ge (by omega) _).with_pc _)
      (by simp [s5, s4])
      (fun r hr => (hreg5 _ (by omega)).trans (hox3 r hr))
      (by simpa only [show ∀ r, s5.natReg (50 + k + r) = s3.natReg (50 + k + r) from fun r => hreg5 _ (by omega)] using hperm3)
      (by simpa only [show ∀ r, s5.natReg (50 + k + r) = s3.natReg (50 + k + r) from fun r => hreg5 _ (by omega)] using hsuf3) with
      ⟨trest, htrest, s', hrest, hpc', henv', hox', hperm', hmono'⟩
    refine ⟨2 + tin + 2 + trest, ?_, s',
      ((((h1.trans h2).trans hin).trans h4).trans h5).trans hrest, hpc', henv', hox', hperm', hmono'⟩
    have hmul : (d + 1) * (18 * k + 6) = d * (18 * k + 6) + (18 * k + 6) := by ring
    omega

lemma run_sorty (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX : ℕ → ℕ)
    (hordX_lt : ∀ r < k, ordX r < k) (hk : 1 ≤ k) {s : State}
    (hpc : s.pc = 103) (henv : N5EnvB k B target s)
    (hox : ∀ r < k, s.natReg (50 + r) = ordX r)
    (hperm : IsPermOn k (fun r => s.natReg (50 + k + r))) :
    ∃ t ≤ k * (18 * k + 6) + 2, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 125 ∧
      N5EnvB k B target s' ∧
      (∀ r < k, s'.natReg (50 + r) = ordX r) ∧
      IsPermOn k (fun r => s'.natReg (50 + k + r)) ∧
      ∀ i j, i ≤ j → j < k →
        v (ordX (s'.natReg (50 + k + i))) 1 ≤ v (ordX (s'.natReg (50 + k + j))) 1 := by
  have h1 : Runs prog k v target 1 s (s.putNat 14 0) := by
    have h := step_blk codeAt_sorty (k := k) (v := v) (target := target) (i := 0) s hpc
      (by rw [len_sorty]; omega) (ins := .natConst 14 0) rfl
    simpa [execIns] using h
  let s1 := s.putNat 14 0
  have hreg1 : ∀ r, 50 ≤ r → s1.natReg r = s.natReg r := by
    intro r hr; simp only [s1]; rw [putNat_natReg_ne _ _ (by omega)]
  rcases run_sorty_outer k B v target ordX hordX_lt hk k 0 s1 (Nat.zero_add k) (by simp [s1, hpc])
    (henv.putNat_ge (by omega) 0) (by simp [s1])
    (fun r hr => (hreg1 _ (by omega)).trans (hox r hr))
    (by simpa only [show ∀ r, s1.natReg (50 + k + r) = s.natReg (50 + k + r) from fun r => hreg1 _ (by omega)] using hperm)
    (fun _ q _ hqk hq0 => by omega) with
    ⟨t, ht, s', hrun, hpc', henv', hox', hperm', hmono'⟩
  exact ⟨1 + t, by omega, s', h1.trans hrun, hpc', henv', hox', hperm', hmono'⟩

/-! #### 6.4 Inverse Rank `ry` & Row Offsets `rowOff` (`blk_ry_roff`) -/

lemma run_ry_loop (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY : ℕ → ℕ)
    (hpermY : IsPermOn k ordY) :
    ∀ d (i : ℕ) (s : State), i + d = k → s.pc = 126 →
      N5EnvB k B target s → s.natReg 14 = i →
      (∀ r < k, s.natReg (50 + r) = ordX r) →
      (∀ r < k, s.natReg (50 + k + r) = ordY r) →
      (∀ r < i, s.natReg (50 + 2 * k + ordY r) = r) →
      ∃ t ≤ 7 * d + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 133 ∧
        N5EnvB k B target s' ∧
        (∀ r < k, s'.natReg (50 + r) = ordX r) ∧
        (∀ r < k, s'.natReg (50 + k + r) = ordY r) ∧
        ∀ p < k, s'.natReg (50 + 2 * k + p) < k ∧ ordY (s'.natReg (50 + 2 * k + p)) = p := by
  intro d
  induction d with
  | zero =>
    intro i s hi hpc henv hri hox hoy hry
    have hik : k ≤ i := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 133 } := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_ry_roff]; omega) (ins := .ifNatLE 0 14 133 127) rfl
      simpa [execIns, henv.hk, hri, hik] using h
    refine ⟨1, by omega, _, hstep, rfl, henv.with_pc _, hox, hoy, ?_⟩
    intro p hp
    rcases isPermOn_surj hpermY p hp with ⟨r, hr, hreq⟩
    have := hry r (by omega)
    rw [hreq] at this
    dsimp only; exact ⟨by omega, by rw [this, hreq]⟩
  | succ d ih =>
    intro i s hi hpc henv hri hox hoy hry
    have hlt : ¬ k ≤ i := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 127 } := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_ry_roff]; omega) (ins := .ifNatLE 0 14 133 127) rfl
      simpa [execIns, henv.hk, hri, hlt] using h
    let s1 := { s with pc := 127 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 18 (50 + k + i)) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 2) s1 rfl
        (by rw [len_ry_roff]; omega) (ins := .natAdd 18 7 14) rfl
      simpa [execIns, s1, henv.hby, hri] using h
    let s2 := s1.putNat 18 (50 + k + i)
    have h3 : Runs prog k v target 1 s2 (s2.putNat 19 (ordY i)) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 3) s2 rfl
        (by rw [len_ry_roff]; omega) (ins := .natLoad 19 18) rfl
      have ht1 : s2.natReg 18 = 50 + k + i := by simp [s2]
      have hval : s2.natReg (50 + k + i) = ordY i := by
        simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]; exact hoy i (by omega)
      simpa [execIns, ht1, hval] using h
    let s3 := s2.putNat 19 (ordY i)
    have h4 : Runs prog k v target 1 s3 (s3.putNat 20 (50 + 2 * k + ordY i)) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 4) s3 rfl
        (by rw [len_ry_roff]; omega) (ins := .natAdd 20 8 19) rfl
      simpa [execIns, s3, s2, s1, henv.hbr] using h
    let s4 := s3.putNat 20 (50 + 2 * k + ordY i)
    have h5 : Runs prog k v target 1 s4 (s4.putNat (50 + 2 * k + ordY i) i) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 5) s4 rfl
        (by rw [len_ry_roff]; omega) (ins := .natStore 20 14) rfl
      simpa [execIns, s4, s3, s2, s1, hri] using h
    let s5 := s4.putNat (50 + 2 * k + ordY i) i
    have h6 : Runs prog k v target 1 s5 (s5.putNat 14 (i + 1)) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 6) s5 rfl
        (by rw [len_ry_roff]; omega) (ins := .natAdd 14 14 3) rfl
      have hne1 : 14 ≠ 50 + 2 * k + ordY i := by omega
      have hne2 : 3 ≠ 50 + 2 * k + ordY i := by omega
      simpa [execIns, s5, s4, s3, s2, s1, hne1, hne2, hri, henv.h1] using h
    let s6 := s5.putNat 14 (i + 1)
    have h7 : Runs prog k v target 1 s6 { s6 with pc := 126 } := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 7) s6 rfl
        (by rw [len_ry_roff]; omega) (ins := .jump 126) rfl
      simpa [execIns, s6] using h
    let s7 := { s6 with pc := 126 }
    have henv7 : N5EnvB k B target s7 :=
      (((((henv.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _ |>.with_pc _
    have hox7 : ∀ r < k, s7.natReg (50 + r) = ordX r := by
      intro r hr
      simp only [s7, s6, s5, s4, s3, s2, s1]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega)]
      exact hox r hr
    have hoy7 : ∀ r < k, s7.natReg (50 + k + r) = ordY r := by
      intro r hr
      simp only [s7, s6, s5, s4, s3, s2, s1]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega)]
      exact hoy r hr
    have hry7 : ∀ r < i + 1, s7.natReg (50 + 2 * k + ordY r) = r := by
      intro r hr
      by_cases hre : r = i
      · subst hre
        simp only [s7, s6, s5]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
      · have hne : ordY r ≠ ordY i := fun heq => hre (hpermY.2 r (by omega) i (by omega) heq)
        simp only [s7, s6, s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega)]
        exact hry r (by omega)
    rcases ih (i + 1) s7 (by omega) rfl henv7 (by simp [s7, s6]) hox7 hoy7 hry7 with
      ⟨t, ht, s', hrun, hpc', henv', hox', hoy', hry'⟩
    exact ⟨7 + t, by omega, s',
      ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans hrun,
      hpc', henv', hox', hoy', hry'⟩

lemma run_roff_loop (k B : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∀ d (i : ℕ) (s : State), i + d = k + 1 → s.pc = 135 →
      N5EnvB k B target s → s.natReg 14 = i →
      s.natReg 18 = 50 + 4 * k + 1 + i * (k + 1) →
      (∀ a < i, s.natReg (50 + 3 * k + a) = 50 + 4 * k + 1 + a * (k + 1)) →
      ∃ t ≤ 6 * d + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 141 ∧
        N5EnvB k B target s' ∧
        (∀ r, 50 ≤ r → r < 50 + 3 * k → s'.natReg r = s.natReg r) ∧
        ∀ a ≤ k, s'.natReg (50 + 3 * k + a) = 50 + 4 * k + 1 + a * (k + 1) := by
  intro d
  induction d with
  | zero =>
    intro i s hi hpc henv hri ht1 hroff
    have hik : k + 1 ≤ i := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 141 } := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 10) s hpc
        (by rw [len_ry_roff]; omega) (ins := .ifNatLE 11 14 141 136) rfl
      simpa [execIns, henv.hkp1, hri, hik] using h
    exact ⟨1, by omega, _, hstep, rfl, henv.with_pc _, fun _ _ _ => rfl, fun a ha => hroff a (by omega)⟩
  | succ d ih =>
    intro i s hi hpc henv hri ht1 hroff
    have hlt : ¬ k + 1 ≤ i := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 136 } := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 10) s hpc
        (by rw [len_ry_roff]; omega) (ins := .ifNatLE 11 14 141 136) rfl
      simpa [execIns, henv.hkp1, hri, hlt] using h
    let s1 := { s with pc := 136 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 19 (50 + 3 * k + i)) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 11) s1 rfl
        (by rw [len_ry_roff]; omega) (ins := .natAdd 19 9 14) rfl
      simpa [execIns, s1, henv.hbo, hri] using h
    let s2 := s1.putNat 19 (50 + 3 * k + i)
    have h3 : Runs prog k v target 1 s2 (s2.putNat (50 + 3 * k + i) (50 + 4 * k + 1 + i * (k + 1))) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 12) s2 rfl
        (by rw [len_ry_roff]; omega) (ins := .natStore 19 18) rfl
      simpa [execIns, s2, s1, ht1] using h
    let s3 := s2.putNat (50 + 3 * k + i) (50 + 4 * k + 1 + i * (k + 1))
    have h4 : Runs prog k v target 1 s3 (s3.putNat 18 (50 + 4 * k + 1 + (i + 1) * (k + 1))) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 13) s3 rfl
        (by rw [len_ry_roff]; omega) (ins := .natAdd 18 18 11) rfl
      have hne1 : 18 ≠ 50 + 3 * k + i := by omega
      have hne2 : 11 ≠ 50 + 3 * k + i := by omega
      have hmul : 50 + 4 * k + 1 + i * (k + 1) + (k + 1) = 50 + 4 * k + 1 + (i + 1) * (k + 1) := by ring
      simpa [execIns, s3, s2, s1, hne1, hne2, ht1, henv.hkp1, hmul] using h
    let s4 := s3.putNat 18 (50 + 4 * k + 1 + (i + 1) * (k + 1))
    have h5 : Runs prog k v target 1 s4 (s4.putNat 14 (i + 1)) := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 14) s4 rfl
        (by rw [len_ry_roff]; omega) (ins := .natAdd 14 14 3) rfl
      have hne1 : 14 ≠ 50 + 3 * k + i := by omega
      have hne2 : 3 ≠ 50 + 3 * k + i := by omega
      simpa [execIns, s4, s3, s2, s1, hne1, hne2, hri, henv.h1] using h
    let s5 := s4.putNat 14 (i + 1)
    have h6 : Runs prog k v target 1 s5 { s5 with pc := 135 } := by
      have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 15) s5 rfl
        (by rw [len_ry_roff]; omega) (ins := .jump 135) rfl
      simpa [execIns, s5] using h
    let s6 := { s5 with pc := 135 }
    have henv6 : N5EnvB k B target s6 :=
      ((((henv.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _ |>.with_pc _
    have hpres6 : ∀ r, 50 ≤ r → r < 50 + 3 * k → s6.natReg r = s.natReg r := by
      intro r hr1 hr2
      simp only [s6, s5, s4, s3, s2, s1]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    have hroff6 : ∀ a < i + 1, s6.natReg (50 + 3 * k + a) = 50 + 4 * k + 1 + a * (k + 1) := by
      intro a ha
      by_cases hae : a = i
      · subst hae
        simp only [s6, s5, s4, s3]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
      · simp only [s6, s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hroff a (by omega)
    rcases ih (i + 1) s6 (by omega) rfl henv6 (by simp [s6, s5]) (by simp [s6, s5, s4]) hroff6 with
      ⟨t, ht, s', hrun, hpc', henv', hpres', hroff'⟩
    exact ⟨6 + t, by omega, s',
      (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans hrun,
      hpc', henv', fun r hr1 hr2 => (hpres' r hr1 hr2).trans (hpres6 r hr1 hr2), hroff'⟩

lemma run_ry_roff (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY : ℕ → ℕ)
    (hpermY : IsPermOn k ordY) {s : State} (hpc : s.pc = 125) (henv : N5EnvB k B target s)
    (hox : ∀ r < k, s.natReg (50 + r) = ordX r)
    (hoy : ∀ r < k, s.natReg (50 + k + r) = ordY r) :
    ∃ t ≤ 13 * k + 12, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 141 ∧
      N5EnvB k B target s' ∧
      (∀ r < k, s'.natReg (50 + r) = ordX r) ∧
      (∀ r < k, s'.natReg (50 + k + r) = ordY r) ∧
      (∀ p < k, s'.natReg (50 + 2 * k + p) < k ∧ ordY (s'.natReg (50 + 2 * k + p)) = p) ∧
      ∀ a ≤ k, s'.natReg (50 + 3 * k + a) = 50 + 4 * k + 1 + a * (k + 1) := by
  have h1 : Runs prog k v target 1 s (s.putNat 14 0) := by
    have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 0) s hpc
      (by rw [len_ry_roff]; omega) (ins := .natConst 14 0) rfl
    simpa [execIns] using h
  let s1 := s.putNat 14 0
  have hreg1 : ∀ r, 50 ≤ r → s1.natReg r = s.natReg r := by
    intro r hr; simp only [s1]; rw [putNat_natReg_ne _ _ (by omega)]
  rcases run_ry_loop k B v target ordX ordY hpermY k 0 s1 (Nat.zero_add k) (by simp [s1, hpc])
    (henv.putNat_ge (by omega) 0) (by simp [s1])
    (fun r hr => (hreg1 _ (by omega)).trans (hox r hr))
    (fun r hr => (hreg1 _ (by omega)).trans (hoy r hr))
    (fun r hr => absurd hr (Nat.not_lt_zero _)) with
    ⟨t1, ht1, s2, hry, hpc2, henv2, hox2, hoy2, hry2⟩
  have h2 : Runs prog k v target 1 s2 (s2.putNat 14 0) := by
    have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 8) s2 hpc2
      (by rw [len_ry_roff]; omega) (ins := .natConst 14 0) rfl
    simpa [execIns] using h
  let s3 := s2.putNat 14 0
  have h3 : Runs prog k v target 1 s3 (s3.putNat 18 (50 + 4 * k + 1)) := by
    have h := step_blk codeAt_ry_roff (k := k) (v := v) (target := target) (i := 9) s3
      (by simp [s3, hpc2]) (by rw [len_ry_roff]; omega) (ins := .natAdd 18 10 2) rfl
    simpa [execIns, s3, henv2.hbb, henv2.h0] using h
  let s4 := s3.putNat 18 (50 + 4 * k + 1)
  have hreg4 : ∀ r, 50 ≤ r → s4.natReg r = s2.natReg r := by
    intro r hr; simp only [s4, s3]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
  rcases run_roff_loop k B v target (k + 1) 0 s4 (Nat.zero_add (k + 1)) (by simp [s4, s3, hpc2])
    ((henv2.putNat_ge (by omega) 0).putNat_ge (by omega) _) (by simp [s4, s3]) (by simp [s4])
    (fun a ha => absurd ha (Nat.not_lt_zero _)) with
    ⟨t2, ht2, s5, hroff, hpc5, henv5, hpres5, hroff5⟩
  refine ⟨1 + t1 + 2 + t2, by omega, s5, (((h1.trans hry).trans h2).trans h3).trans hroff,
    hpc5, henv5, ?_, ?_, ?_, hroff5⟩
  · intro r hr; exact (hpres5 _ (by omega) (by omega)).trans ((hreg4 _ (by omega)).trans (hox2 r hr))
  · intro r hr; exact (hpres5 _ (by omega) (by omega)).trans ((hreg4 _ (by omega)).trans (hoy2 r hr))
  · intro p hp
    have heq : s5.natReg (50 + 2 * k + p) = s2.natReg (50 + 2 * k + p) :=
      (hpres5 _ (by omega) (by omega)).trans (hreg4 _ (by omega))
    rw [heq]; exact hry2 p hp

/-! #### 6.5 2D Suffix-Best Table (`blk_best`) -/

def IsBest (k : ℕ) (v : ℕ → Vector) (ordX ry : ℕ → ℕ) (a b best : ℕ) : Prop :=
  (best < k → a ≤ best ∧ b ≤ ry best ∧
    ∀ p < k, a ≤ p → b ≤ ry p → v (ordX p) 2 ≤ v (ordX best) 2) ∧
  (k ≤ best → ∀ p < k, a ≤ p → b ≤ ry p → False)

lemma isBest_k (k : ℕ) (v : ℕ → Vector) (ordX ry : ℕ → ℕ) (b : ℕ) :
    IsBest k v ordX ry k b k :=
  ⟨fun h => absurd h (lt_irrefl k), fun _ p hp hkp _ => by omega⟩

lemma isBest_step_skip {k a b q : ℕ} {v : ℕ → Vector} {ordX ry : ℕ → ℕ}
    (hq : IsBest k v ordX ry (a + 1) b q) (hskip : ¬ b ≤ ry a) :
    IsBest k v ordX ry a b q := by
  constructor
  · intro hqk
    rcases hq.1 hqk with ⟨haq, hbq, hmax⟩
    refine ⟨by omega, hbq, fun p hp hap hbp => ?_⟩
    by_cases hpa : p = a
    · subst hpa; exact absurd hbp hskip
    · exact hmax p hp (by omega) hbp
  · intro hqk p hp hap hbp
    by_cases hpa : p = a
    · subst hpa; exact absurd hbp hskip
    · exact hq.2 hqk p hp (by omega) hbp

lemma isBest_step_pick_empty {k a b q : ℕ} {v : ℕ → Vector} {ordX ry : ℕ → ℕ}
    (hq : IsBest k v ordX ry (a + 1) b q) (ha : a < k) (hba : b ≤ ry a) (hqk : k ≤ q) :
    IsBest k v ordX ry a b a := by
  constructor
  · intro _
    refine ⟨le_rfl, hba, fun p hp hap hbp => ?_⟩
    by_cases hpa : p = a
    · subst hpa; exact le_rfl
    · exact False.elim (hq.2 hqk p hp (by omega) hbp)
  · intro h; omega

lemma isBest_step_keep {k a b q : ℕ} {v : ℕ → Vector} {ordX ry : ℕ → ℕ}
    (hq : IsBest k v ordX ry (a + 1) b q) (hqk : q < k) (hle : v (ordX a) 2 ≤ v (ordX q) 2) :
    IsBest k v ordX ry a b q := by
  constructor
  · intro _
    rcases hq.1 hqk with ⟨haq, hbq, hmax⟩
    refine ⟨by omega, hbq, fun p hp hap hbp => ?_⟩
    by_cases hpa : p = a
    · subst hpa; exact hle
    · exact hmax p hp (by omega) hbp
  · intro h; omega

lemma isBest_step_pick_better {k a b q : ℕ} {v : ℕ → Vector} {ordX ry : ℕ → ℕ}
    (hq : IsBest k v ordX ry (a + 1) b q) (ha : a < k) (hba : b ≤ ry a) (hqk : q < k)
    (hgt : ¬ v (ordX a) 2 ≤ v (ordX q) 2) :
    IsBest k v ordX ry a b a := by
  constructor
  · intro _
    rcases hq.1 hqk with ⟨_, _, hmax⟩
    refine ⟨le_rfl, hba, fun p hp hap hbp => ?_⟩
    by_cases hpa : p = a
    · subst hpa; exact le_rfl
    · exact le_trans (hmax p hp (by omega) hbp) (le_of_not_ge hgt)
  · intro h; omega

lemma run_best_k_loop (k B : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∀ d (j : ℕ) (s : State), j + d = k + 1 → s.pc = 144 →
      N5EnvB k B target s → s.natReg 15 = j →
      s.natReg 18 = 50 + 4 * k + 1 + k * (k + 1) →
      (∀ b < j, s.natReg (50 + 4 * k + 1 + k * (k + 1) + b) = k) →
      ∃ t ≤ 5 * d + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 149 ∧
        N5EnvB k B target s' ∧
        (∀ r, 50 ≤ r → r < 50 + 4 * k + 1 → s'.natReg r = s.natReg r) ∧
        ∀ b ≤ k, s'.natReg (50 + 4 * k + 1 + k * (k + 1) + b) = k := by
  intro d
  induction d with
  | zero =>
    intro j s hj hpc henv hrj ht1 hfill
    have hjk : k + 1 ≤ j := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 149 } := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_best]; omega) (ins := .ifNatLE 11 15 149 145) rfl
      simpa [execIns, henv.hkp1, hrj, hjk] using h
    exact ⟨1, by omega, _, hstep, rfl, henv.with_pc _, fun _ _ _ => rfl, fun b hb => hfill b (by omega)⟩
  | succ d ih =>
    intro j s hj hpc henv hrj ht1 hfill
    have hlt : ¬ k + 1 ≤ j := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 145 } := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_best]; omega) (ins := .ifNatLE 11 15 149 145) rfl
      simpa [execIns, henv.hkp1, hrj, hlt] using h
    let s1 := { s with pc := 145 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 19 (50 + 4 * k + 1 + k * (k + 1) + j)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 4) s1 rfl
        (by rw [len_best]; omega) (ins := .natAdd 19 18 15) rfl
      simpa [execIns, s1, ht1, hrj] using h
    let s2 := s1.putNat 19 (50 + 4 * k + 1 + k * (k + 1) + j)
    have h3 : Runs prog k v target 1 s2 (s2.putNat (50 + 4 * k + 1 + k * (k + 1) + j) k) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 5) s2 rfl
        (by rw [len_best]; omega) (ins := .natStore 19 0) rfl
      simpa [execIns, s2, s1, henv.hk] using h
    let s3 := s2.putNat (50 + 4 * k + 1 + k * (k + 1) + j) k
    have h4 : Runs prog k v target 1 s3 (s3.putNat 15 (j + 1)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 6) s3 rfl
        (by rw [len_best]; omega) (ins := .natAdd 15 15 3) rfl
      have hne1 : 15 ≠ 50 + 4 * k + 1 + k * (k + 1) + j := by omega
      have hne2 : 3 ≠ 50 + 4 * k + 1 + k * (k + 1) + j := by omega
      simpa [execIns, s3, s2, s1, hne1, hne2, hrj, henv.h1] using h
    let s4 := s3.putNat 15 (j + 1)
    have h5 : Runs prog k v target 1 s4 { s4 with pc := 144 } := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 7) s4 rfl
        (by rw [len_best]; omega) (ins := .jump 144) rfl
      simpa [execIns, s4] using h
    let s5 := { s4 with pc := 144 }
    have henv5 : N5EnvB k B target s5 :=
      (((henv.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _ |>.with_pc _
    have ht15 : s5.natReg 18 = 50 + 4 * k + 1 + k * (k + 1) := by
      simp only [s5, s4, s3, s2, s1]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      exact ht1
    have hpres5 : ∀ r, 50 ≤ r → r < 50 + 4 * k + 1 → s5.natReg r = s.natReg r := by
      intro r hr1 hr2
      simp only [s5, s4, s3, s2, s1]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    have hfill5 : ∀ b < j + 1, s5.natReg (50 + 4 * k + 1 + k * (k + 1) + b) = k := by
      intro b hb
      by_cases hbe : b = j
      · subst hbe
        simp only [s5, s4, s3]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
      · simp only [s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hfill b (by omega)
    rcases ih (j + 1) s5 (by omega) rfl henv5 (by simp [s5, s4]) ht15 hfill5 with
      ⟨t, ht, s', hrun, hpc', henv', hpres', hfill'⟩
    exact ⟨5 + t, by omega, s',
      ((((h1.trans h2).trans h3).trans h4).trans h5).trans hrun,
      hpc', henv', fun r hr1 hr2 => (hpres' r hr1 hr2).trans (hpres5 r hr1 hr2), hfill'⟩

lemma run_best_col_loop (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ry : ℕ → ℕ)
    (hordX_lt : ∀ r < k, ordX r < k) (a : ℕ) (ha : a < k) :
    ∀ d (j : ℕ) (s : State), j + d = k + 1 → s.pc = 161 →
      N5EnvB k B target s → s.natReg 14 = a → s.natReg 15 = j →
      s.natReg 16 = ry a → s.realReg 10 = v (ordX a) 2 →
      s.natReg 19 = 50 + 4 * k + 1 + a * (k + 1) →
      s.natReg 20 = 50 + 4 * k + 1 + (a + 1) * (k + 1) →
      (∀ r < k, s.natReg (50 + r) = ordX r) →
      (∀ a' b, a + 1 ≤ a' → a' ≤ k → b ≤ k →
        IsBest k v ordX ry a' b (s.natReg (50 + 4 * k + 1 + a' * (k + 1) + b))) →
      (∀ b < j, IsBest k v ordX ry a b (s.natReg (50 + 4 * k + 1 + a * (k + 1) + b))) →
      ∃ t ≤ 14 * d + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 150 ∧
        N5EnvB k B target s' ∧ s'.natReg 14 = a ∧
        (∀ r, 50 ≤ r → r < 50 + 4 * k + 1 → s'.natReg r = s.natReg r) ∧
        ∀ a' b, a ≤ a' → a' ≤ k → b ≤ k →
          IsBest k v ordX ry a' b (s'.natReg (50 + 4 * k + 1 + a' * (k + 1) + b)) := by
  intro d
  induction d with
  | zero =>
    intro j s hj hpc henv hri hrj hrp hfv1 ht2 ht3 hox hrows hcur
    have hjk : k + 1 ≤ j := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 150 } := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 20) s hpc
        (by rw [len_best]; omega) (ins := .ifNatLE 11 15 150 162) rfl
      simpa [execIns, henv.hkp1, hrj, hjk] using h
    refine ⟨1, by omega, _, hstep, rfl, henv.with_pc _, hri, fun _ _ _ => rfl, ?_⟩
    intro a' b ha' ha'k hb
    by_cases ha'e : a' = a
    · subst ha'e; exact hcur b (by omega)
    · exact hrows a' b (by omega) ha'k hb
  | succ d ih =>
    intro j s hj hpc henv hri hrj hrp hfv1 ht2 ht3 hox hrows hcur
    have hlt : ¬ k + 1 ≤ j := by omega
    have hj_le : j ≤ k := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 162 } := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 20) s hpc
        (by rw [len_best]; omega) (ins := .ifNatLE 11 15 150 162) rfl
      simpa [execIns, henv.hkp1, hrj, hlt] using h
    let s1 := { s with pc := 162 }
    let addr_next := 50 + 4 * k + 1 + (a + 1) * (k + 1) + j
    let addr_cur := 50 + 4 * k + 1 + a * (k + 1) + j
    have haddr_ge : 50 + 4 * k + 1 ≤ addr_cur := by omega
    have haddr_lt : addr_cur < 50 + 4 * k + 1 + (a + 1) * (k + 1) := by
      have hmul : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
      omega
    have h2 : Runs prog k v target 1 s1 (s1.putNat 21 addr_next) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 21) s1 rfl
        (by rw [len_best]; omega) (ins := .natAdd 21 20 15) rfl
      simpa [execIns, s1, ht3, hrj, addr_next] using h
    let s2 := s1.putNat 21 addr_next
    let q := s.natReg addr_next
    have hq_best : IsBest k v ordX ry (a + 1) j q := hrows (a + 1) j le_rfl (by omega) hj_le
    have h3 : Runs prog k v target 1 s2 (s2.putNat 17 q) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 22) s2 rfl
        (by rw [len_best]; omega) (ins := .natLoad 17 21) rfl
      have ht4 : s2.natReg 21 = addr_next := by simp [s2]
      have hval : s2.natReg addr_next = q := by
        simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]
      simpa [execIns, ht4, hval] using h
    let s3 := s2.putNat 17 q
    have hpre3 := (h1.trans h2).trans h3
    -- Helper: from 171 with any state sM matching s3 on all regs except 21, 17, 11
    have hfinish : ∀ (qval : ℕ) (sM : State),
        sM.pc = 171 → N5EnvB k B target sM →
        sM.natReg 14 = a → sM.natReg 15 = j → sM.natReg 16 = ry a →
        sM.realReg 10 = v (ordX a) 2 →
        sM.natReg 19 = 50 + 4 * k + 1 + a * (k + 1) →
        sM.natReg 20 = 50 + 4 * k + 1 + (a + 1) * (k + 1) →
        sM.natReg 17 = qval →
        (∀ r, 50 ≤ r → sM.natReg r = s.natReg r) →
        IsBest k v ordX ry a j qval →
        ∃ t ≤ 4 + (14 * d + 1), ∃ s', Runs prog k v target t sM s' ∧ s'.pc = 150 ∧
          N5EnvB k B target s' ∧ s'.natReg 14 = a ∧
          (∀ r, 50 ≤ r → r < 50 + 4 * k + 1 → s'.natReg r = s.natReg r) ∧
          ∀ a' b, a ≤ a' → a' ≤ k → b ≤ k →
            IsBest k v ordX ry a' b (s'.natReg (50 + 4 * k + 1 + a' * (k + 1) + b)) := by
      intro qval sM hpcM henvM hriM hrjM hrpM hfv1M ht2M ht3M hrqM hregM hbestM
      have ha1 : Runs prog k v target 1 sM (sM.putNat 21 addr_cur) := by
        have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 30) sM hpcM
          (by rw [len_best]; omega) (ins := .natAdd 21 19 15) rfl
        simpa [execIns, ht2M, hrjM, addr_cur] using h
      let sM1 := sM.putNat 21 addr_cur
      have ha2 : Runs prog k v target 1 sM1 (sM1.putNat addr_cur qval) := by
        have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 31) sM1
          (by simp [sM1, hpcM]) (by rw [len_best]; omega) (ins := .natStore 21 17) rfl
        simpa [execIns, sM1, hrqM] using h
      let sM2 := sM1.putNat addr_cur qval
      have ha3 : Runs prog k v target 1 sM2 (sM2.putNat 15 (j + 1)) := by
        have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 32) sM2
          (by simp [sM2, sM1, hpcM]) (by rw [len_best]; omega) (ins := .natAdd 15 15 3) rfl
        have hne1 : 15 ≠ addr_cur := by omega
        have hne2 : 3 ≠ addr_cur := by omega
        simpa [execIns, sM2, sM1, hne1, hne2, hrjM, henvM.h1] using h
      let sM3 := sM2.putNat 15 (j + 1)
      have ha4 : Runs prog k v target 1 sM3 { sM3 with pc := 161 } := by
        have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 33) sM3
          (by simp [sM3, sM2, sM1, hpcM]) (by rw [len_best]; omega) (ins := .jump 161) rfl
        simpa [execIns, sM3] using h
      let sM4 := { sM3 with pc := 161 }
      have henvM4 : N5EnvB k B target sM4 :=
        (((henvM.putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).with_pc _
      have hpresM4 : ∀ r, 50 ≤ r → r < 50 + 4 * k + 1 → sM4.natReg r = s.natReg r := by
        intro r hr1 hr2
        simp only [sM4, sM3, sM2, sM1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hregM r hr1
      have hrowsM4 : ∀ a' b, a + 1 ≤ a' → a' ≤ k → b ≤ k →
          IsBest k v ordX ry a' b (sM4.natReg (50 + 4 * k + 1 + a' * (k + 1) + b)) := by
        intro a' b ha' ha'k hb
        have hmul : (a + 1) * (k + 1) ≤ a' * (k + 1) := Nat.mul_le_mul_right (k + 1) ha'
        have hne : 50 + 4 * k + 1 + a' * (k + 1) + b ≠ addr_cur := by omega
        have heq : sM4.natReg (50 + 4 * k + 1 + a' * (k + 1) + b) = s.natReg (50 + 4 * k + 1 + a' * (k + 1) + b) := by
          simp only [sM4, sM3, sM2, sM1]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ hne, putNat_natReg_ne _ _ (by omega)]
          exact hregM _ (by omega)
        rw [heq]; exact hrows a' b ha' ha'k hb
      have hcurM4 : ∀ b < j + 1, IsBest k v ordX ry a b (sM4.natReg (50 + 4 * k + 1 + a * (k + 1) + b)) := by
        intro b hb
        by_cases hbe : b = j
        · subst hbe
          have heq : sM4.natReg addr_cur = qval := by
            simp only [sM4, sM3, sM2]
            rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
          exact heq ▸ hbestM
        · have heq : sM4.natReg (50 + 4 * k + 1 + a * (k + 1) + b) = s.natReg (50 + 4 * k + 1 + a * (k + 1) + b) := by
            simp only [sM4, sM3, sM2, sM1]
            rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
            exact hregM _ (by omega)
          rw [heq]; exact hcur b (by omega)
      rcases ih (j + 1) sM4 (by omega) rfl henvM4
        (by simp only [sM4, sM3, sM2, sM1]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]; exact hriM)
        (by simp [sM4, sM3])
        (by simp only [sM4, sM3, sM2, sM1]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]; exact hrpM)
        (by simp [sM4, sM3, sM2, sM1, hfv1M])
        (by simp only [sM4, sM3, sM2, sM1]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]; exact ht2M)
        (by simp only [sM4, sM3, sM2, sM1]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]; exact ht3M)
        (fun r hr => (hpresM4 _ (by omega) (by omega)).trans (hox r hr))
        hrowsM4 hcurM4 with
        ⟨t, ht, s', hrun, hpc', henv', hri', hpres', hbest'⟩
      exact ⟨4 + t, by omega, s', ((((ha1.trans ha2).trans ha3).trans ha4).trans hrun),
        hpc', henv', hri', fun r hr1 hr2 => (hpres' r hr1 hr2).trans (hpresM4 r hr1 hr2), hbest'⟩
    have henv3 : N5EnvB k B target s3 :=
      ((henv.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _
    have hreg3 : ∀ r, 50 ≤ r → s3.natReg r = s.natReg r := by
      intro r hr; simp only [s3, s2, s1]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    by_cases hjp : j ≤ ry a
    · -- Branch: try a
      have h4 : Runs prog k v target 1 s3 { s3 with pc := 165 } := by
        have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 23) s3
          (by simp [s3, s2, s1]) (by rw [len_best]; omega)
          (ins := .ifNatLE 15 16 165 171) rfl
        simpa [execIns, s3, s2, s1, hrj, hrp, hjp] using h
      let s4 := { s3 with pc := 165 }
      by_cases hqk : k ≤ q
      · -- q >= k (empty): pick a
        have h5 : Runs prog k v target 1 s4 { s4 with pc := 170 } := by
          have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 24) s4 rfl
            (by rw [len_best]; omega) (ins := .ifNatLE 0 17 170 166) rfl
          simpa [execIns, s4, s3, s2, s1, henv.hk, hqk] using h
        let s5 := { s4 with pc := 170 }
        have h6 : Runs prog k v target 1 s5 (s5.putNat 17 a) := by
          have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 29) s5 rfl
            (by rw [len_best]; omega) (ins := .natAdd 17 14 2) rfl
          simpa [execIns, s5, s4, s3, s2, s1, hri, henv.h0] using h
        let s6 := s5.putNat 17 a
        rcases hfinish a s6 (by simp [s6, s5]) ((henv3.with_pc _).with_pc _ |>.putNat_ge (by omega) _)
          (by simp [s6, s5, s4, s3, s2, s1, hri]) (by simp [s6, s5, s4, s3, s2, s1, hrj])
          (by simp [s6, s5, s4, s3, s2, s1, hrp]) (by simp [s6, s5, s4, s3, s2, s1, hfv1])
          (by simp [s6, s5, s4, s3, s2, s1, ht2]) (by simp [s6, s5, s4, s3, s2, s1, ht3])
          (by simp [s6]) (fun r hr => by simp only [s6, s5, s4]; rw [putNat_natReg_ne _ _ (by omega)]; exact hreg3 r hr)
          (isBest_step_pick_empty hq_best ha hjp hqk) with
          ⟨t, ht, s', hrun, hpc', henv', hri', hpres', hbest'⟩
        exact ⟨6 + t, by omega, s', (((hpre3.trans h4).trans h5).trans h6).trans hrun,
          hpc', henv', hri', hpres', hbest'⟩
      · -- q < k: compare z
        have hq_lt : q < k := by omega
        have h5 : Runs prog k v target 1 s4 { s4 with pc := 166 } := by
          have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 24) s4 rfl
            (by rw [len_best]; omega) (ins := .ifNatLE 0 17 170 166) rfl
          simpa [execIns, s4, s3, s2, s1, henv.hk, hqk] using h
        let s5 := { s4 with pc := 166 }
        have h6 : Runs prog k v target 1 s5 (s5.putNat 21 (50 + q)) := by
          have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 25) s5 rfl
            (by rw [len_best]; omega) (ins := .natAdd 21 6 17) rfl
          simpa [execIns, s5, s4, s3, s2, s1, henv.hbx] using h
        let s6 := s5.putNat 21 (50 + q)
        have h7 : Runs prog k v target 1 s6 (s6.putNat 21 (ordX q)) := by
          have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 26) s6 rfl
            (by rw [len_best]; omega) (ins := .natLoad 21 21) rfl
          have ht4 : s6.natReg 21 = 50 + q := by simp [s6]
          have hval : s6.natReg (50 + q) = ordX q := by
            simp only [s6, s5, s4]; rw [putNat_natReg_ne _ _ (by omega), hreg3 _ (by omega)]; exact hox q hq_lt
          simpa [execIns, ht4, hval] using h
        let s7 := s6.putNat 21 (ordX q)
        have h8 : Runs prog k v target 1 s7 (s7.putReal 11 (v (ordX q) 2)) := by
          have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 27) s7 rfl
            (by rw [len_best]; omega) (ins := .readPoint 11 21 2) rfl
          simpa [execIns, s7, hordX_lt q hq_lt] using h
        let s8 := s7.putReal 11 (v (ordX q) 2)
        have hpre8 := ((((hpre3.trans h4).trans h5).trans h6).trans h7).trans h8
        have henv8 : N5EnvB k B target s8 :=
          ((((henv3.with_pc _).with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putReal_ge (by omega) _
        have hreg8 : ∀ r, 50 ≤ r → s8.natReg r = s.natReg r := by
          intro r hr
          simp only [s8, s7, s6, s5, s4]
          rw [putReal_natReg, putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
          exact hreg3 r hr
        by_cases hle : v (ordX a) 2 ≤ v (ordX q) 2
        · -- Keep q
          have h9 : Runs prog k v target 1 s8 { s8 with pc := 171 } := by
            have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 28) s8 rfl
              (by rw [len_best]; omega) (ins := .ifRealLE 10 11 171 170) rfl
            simpa [execIns, s8, s7, s6, s5, s4, s3, s2, s1, hfv1, hle] using h
          let s9 := { s8 with pc := 171 }
          rcases hfinish q s9 rfl (henv8.with_pc _)
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hri])
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hrj])
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hrp])
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hfv1])
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, ht2])
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, ht3])
            (by simp [s9, s8, s7, s6, s5, s4, s3]) hreg8
            (isBest_step_keep hq_best hq_lt hle) with
            ⟨t, ht, s', hrun, hpc', henv', hri', hpres', hbest'⟩
          exact ⟨9 + t, by omega, s', (hpre8.trans h9).trans hrun,
            hpc', henv', hri', hpres', hbest'⟩
        · -- Pick a
          have h9 : Runs prog k v target 1 s8 { s8 with pc := 170 } := by
            have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 28) s8 rfl
              (by rw [len_best]; omega) (ins := .ifRealLE 10 11 171 170) rfl
            simpa [execIns, s8, s7, s6, s5, s4, s3, s2, s1, hfv1, hle] using h
          let s9 := { s8 with pc := 170 }
          have h10 : Runs prog k v target 1 s9 (s9.putNat 17 a) := by
            have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 29) s9 rfl
              (by rw [len_best]; omega) (ins := .natAdd 17 14 2) rfl
            simpa [execIns, s9, s8, s7, s6, s5, s4, s3, s2, s1, hri, henv.h0] using h
          let s10 := s9.putNat 17 a
          rcases hfinish a s10 (by simp [s10, s9]) ((henv8.with_pc _).putNat_ge (by omega) _)
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hri])
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hrj])
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hrp])
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hfv1])
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, ht2])
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, ht3])
            (by simp [s10]) (fun r hr => by simp only [s10, s9]; rw [putNat_natReg_ne _ _ (by omega)]; exact hreg8 r hr)
            (isBest_step_pick_better hq_best ha hjp hq_lt hle) with
            ⟨t, ht, s', hrun, hpc', henv', hri', hpres', hbest'⟩
          exact ⟨10 + t, by omega, s', ((hpre8.trans h9).trans h10).trans hrun,
            hpc', henv', hri', hpres', hbest'⟩
    · -- Skip a: go straight to 171
      have h4 : Runs prog k v target 1 s3 { s3 with pc := 171 } := by
        have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 23) s3
          (by simp [s3, s2, s1]) (by rw [len_best]; omega)
          (ins := .ifNatLE 15 16 165 171) rfl
        simpa [execIns, s3, s2, s1, hrj, hrp, hjp] using h
      let s4 := { s3 with pc := 171 }
      rcases hfinish q s4 rfl (henv3.with_pc _)
        (by simp [s4, s3, s2, s1, hri]) (by simp [s4, s3, s2, s1, hrj])
        (by simp [s4, s3, s2, s1, hrp]) (by simp [s4, s3, s2, s1, hfv1])
        (by simp [s4, s3, s2, s1, ht2]) (by simp [s4, s3, s2, s1, ht3])
        (by simp [s4, s3]) hreg3 (isBest_step_skip hq_best hjp) with
        ⟨t, ht, s', hrun, hpc', henv', hri', hpres', hbest'⟩
      exact ⟨4 + t, by omega, s', (hpre3.trans h4).trans hrun,
        hpc', henv', hri', hpres', hbest'⟩

lemma run_best_row_loop (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ry : ℕ → ℕ)
    (hordX_lt : ∀ r < k, ordX r < k) :
    ∀ a (s : State), a ≤ k → s.pc = 150 →
      N5EnvB k B target s → s.natReg 14 = a →
      (∀ r < k, s.natReg (50 + r) = ordX r) →
      (∀ p < k, s.natReg (50 + 2 * k + p) = ry p) →
      (∀ r ≤ k, s.natReg (50 + 3 * k + r) = 50 + 4 * k + 1 + r * (k + 1)) →
      (∀ a' b, a ≤ a' → a' ≤ k → b ≤ k →
        IsBest k v ordX ry a' b (s.natReg (50 + 4 * k + 1 + a' * (k + 1) + b))) →
      ∃ t ≤ a * (14 * (k + 1) + 12) + 1, ∃ s', Runs prog k v target t s s' ∧ s'.pc = 175 ∧
        N5EnvB k B target s' ∧
        (∀ r, 50 ≤ r → r < 50 + 4 * k + 1 → s'.natReg r = s.natReg r) ∧
        ∀ a' b, a' ≤ k → b ≤ k →
          IsBest k v ordX ry a' b (s'.natReg (50 + 4 * k + 1 + a' * (k + 1) + b)) := by
  intro a
  induction a with
  | zero =>
    intro s _ hpc henv hri _ _ _ hrows
    have hstep : Runs prog k v target 1 s { s with pc := 175 } := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 9) s hpc
        (by rw [len_best]; omega) (ins := .ifNatLE 14 2 175 151) rfl
      simpa [execIns, hri, henv.h0] using h
    exact ⟨1, by omega, _, hstep, rfl, henv.with_pc _, fun _ _ _ => rfl,
      fun a' b ha' hb => hrows a' b (Nat.zero_le a') ha' hb⟩
  | succ a ih =>
    intro s ha hpc henv hri hox hry hroff hrows
    have hgt : ¬ a + 1 ≤ 0 := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 151 } := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 9) s hpc
        (by rw [len_best]; omega) (ins := .ifNatLE 14 2 175 151) rfl
      simpa [execIns, hri, henv.h0, hgt] using h
    let s1 := { s with pc := 151 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 14 a) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 10) s1 rfl
        (by rw [len_best]; omega) (ins := .natSub 14 14 3) rfl
      simpa [execIns, s1, hri, henv.h1] using h
    let s2 := s1.putNat 14 a
    have h3 : Runs prog k v target 1 s2 (s2.putNat 18 (50 + 2 * k + a)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 11) s2 rfl
        (by rw [len_best]; omega) (ins := .natAdd 18 8 14) rfl
      simpa [execIns, s2, s1, henv.hbr] using h
    let s3 := s2.putNat 18 (50 + 2 * k + a)
    have h4 : Runs prog k v target 1 s3 (s3.putNat 16 (ry a)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 12) s3 rfl
        (by rw [len_best]; omega) (ins := .natLoad 16 18) rfl
      have ht1 : s3.natReg 18 = 50 + 2 * k + a := by simp [s3]
      have hval : s3.natReg (50 + 2 * k + a) = ry a := by
        simp only [s3, s2, s1]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hry a (by omega)
      simpa [execIns, ht1, hval] using h
    let s4 := s3.putNat 16 (ry a)
    have h5 : Runs prog k v target 1 s4 (s4.putNat 18 (50 + a)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 13) s4 rfl
        (by rw [len_best]; omega) (ins := .natAdd 18 6 14) rfl
      simpa [execIns, s4, s3, s2, s1, henv.hbx] using h
    let s5 := s4.putNat 18 (50 + a)
    have h6 : Runs prog k v target 1 s5 (s5.putNat 18 (ordX a)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 14) s5 rfl
        (by rw [len_best]; omega) (ins := .natLoad 18 18) rfl
      have ht1 : s5.natReg 18 = 50 + a := by simp [s5]
      have hval : s5.natReg (50 + a) = ordX a := by
        simp only [s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact hox a (by omega)
      simpa [execIns, ht1, hval] using h
    let s6 := s5.putNat 18 (ordX a)
    have h7 : Runs prog k v target 1 s6 (s6.putReal 10 (v (ordX a) 2)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 15) s6 rfl
        (by rw [len_best]; omega) (ins := .readPoint 10 18 2) rfl
      simpa [execIns, s6, hordX_lt a (by omega)] using h
    let s7 := s6.putReal 10 (v (ordX a) 2)
    have h8 : Runs prog k v target 1 s7 (s7.putNat 18 (50 + 3 * k + a)) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 16) s7 rfl
        (by rw [len_best]; omega) (ins := .natAdd 18 9 14) rfl
      simpa [execIns, s7, s6, s5, s4, s3, s2, s1, henv.hbo] using h
    let s8 := s7.putNat 18 (50 + 3 * k + a)
    have h9 : Runs prog k v target 1 s8 (s8.putNat 19 (50 + 4 * k + 1 + a * (k + 1))) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 17) s8 rfl
        (by rw [len_best]; omega) (ins := .natLoad 19 18) rfl
      have ht1 : s8.natReg 18 = 50 + 3 * k + a := by simp [s8]
      have hval : s8.natReg (50 + 3 * k + a) = 50 + 4 * k + 1 + a * (k + 1) := by
        simp only [s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first | rw [putNat_natReg_ne _ _ (by omega)] | rw [putReal_natReg] | simp only [])
        exact hroff a (by omega)
      simpa [execIns, ht1, hval] using h
    let s9 := s8.putNat 19 (50 + 4 * k + 1 + a * (k + 1))
    have h10 : Runs prog k v target 1 s9 (s9.putNat 20 (50 + 4 * k + 1 + (a + 1) * (k + 1))) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 18) s9 rfl
        (by rw [len_best]; omega) (ins := .natAdd 20 19 11) rfl
      have hmul : 50 + 4 * k + 1 + a * (k + 1) + (k + 1) = 50 + 4 * k + 1 + (a + 1) * (k + 1) := by ring
      simpa [execIns, s9, s8, s7, s6, s5, s4, s3, s2, s1, henv.hkp1, hmul] using h
    let s10 := s9.putNat 20 (50 + 4 * k + 1 + (a + 1) * (k + 1))
    have h11 : Runs prog k v target 1 s10 (s10.putNat 15 0) := by
      have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 19) s10 rfl
        (by rw [len_best]; omega) (ins := .natConst 15 0) rfl
      simpa [execIns, s10] using h
    let s11 := s10.putNat 15 0
    have hpre11 := (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11
    have henv11 : N5EnvB k B target s11 :=
      ((((((((((henv.with_pc _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putReal_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _
    have hreg11 : ∀ r, 50 ≤ r → s11.natReg r = s.natReg r := by
      intro r hr
      simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
      repeat (first | rw [putNat_natReg_ne _ _ (by omega)] | rw [putReal_natReg] | simp only [])
    rcases run_best_col_loop k B v target ordX ry hordX_lt a (by omega) (k + 1) 0 s11 (Nat.zero_add (k + 1))
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]) henv11
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]) (by simp [s11])
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4]) (by simp [s11, s10, s9, s8, s7])
      (by simp [s11, s10, s9]) (by simp [s11, s10])
      (fun r hr => (hreg11 _ (by omega)).trans (hox r hr))
      (fun a' b ha' ha'k hb => by rw [hreg11 _ (by omega)]; exact hrows a' b ha' ha'k hb)
      (fun b hb => absurd hb (Nat.not_lt_zero _)) with
      ⟨tc, htc, s12, hcol, hpc12, henv12, hri12, hpres12, hrows12⟩
    rcases ih s12 (by omega) hpc12 henv12 hri12
      (fun r hr => (hpres12 _ (by omega) (by omega)).trans ((hreg11 _ (by omega)).trans (hox r hr)))
      (fun p hp => (hpres12 _ (by omega) (by omega)).trans ((hreg11 _ (by omega)).trans (hry p hp)))
      (fun r hr => (hpres12 _ (by omega) (by omega)).trans ((hreg11 _ (by omega)).trans (hroff r hr)))
      hrows12 with
      ⟨trest, htrest, s', hrest, hpc', henv', hpres', hbest'⟩
    refine ⟨11 + tc + trest, ?_, s', (hpre11.trans hcol).trans hrest, hpc', henv',
      fun r hr1 hr2 => (hpres' r hr1 hr2).trans ((hpres12 r hr1 hr2).trans (hreg11 r hr1)), hbest'⟩
    have hmul : (a + 1) * (14 * (k + 1) + 12) = a * (14 * (k + 1) + 12) + (14 * (k + 1) + 12) := by ring
    omega

lemma run_best (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ry : ℕ → ℕ)
    (hordX_lt : ∀ r < k, ordX r < k) {s : State} (hpc : s.pc = 141)
    (henv : N5EnvB k B target s)
    (hox : ∀ r < k, s.natReg (50 + r) = ordX r)
    (hry : ∀ p < k, s.natReg (50 + 2 * k + p) = ry p)
    (hroff : ∀ r ≤ k, s.natReg (50 + 3 * k + r) = 50 + 4 * k + 1 + r * (k + 1)) :
    ∃ t ≤ k * (14 * (k + 1) + 12) + 5 * (k + 1) + 6, ∃ s', Runs prog k v target t s s' ∧
      s'.pc = 175 ∧ N5EnvB k B target s' ∧
      (∀ r, 50 ≤ r → r < 50 + 4 * k + 1 → s'.natReg r = s.natReg r) ∧
      ∀ a b, a ≤ k → b ≤ k →
        IsBest k v ordX ry a b (s'.natReg (50 + 4 * k + 1 + a * (k + 1) + b)) := by
  have h1 : Runs prog k v target 1 s (s.putNat 18 (50 + 3 * k + k)) := by
    have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 0) s hpc
      (by rw [len_best]; omega) (ins := .natAdd 18 9 0) rfl
    simpa [execIns, henv.hbo, henv.hk] using h
  let s1 := s.putNat 18 (50 + 3 * k + k)
  have h2 : Runs prog k v target 1 s1 (s1.putNat 18 (50 + 4 * k + 1 + k * (k + 1))) := by
    have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 1) s1
      (by simp [s1, hpc]) (by rw [len_best]; omega) (ins := .natLoad 18 18) rfl
    have ht1 : s1.natReg 18 = 50 + 3 * k + k := by simp [s1]
    have hval : s1.natReg (50 + 3 * k + k) = 50 + 4 * k + 1 + k * (k + 1) := by
      simp only [s1]; rw [putNat_natReg_ne _ _ (by omega)]; exact hroff k le_rfl
    simpa [execIns, ht1, hval] using h
  let s2 := s1.putNat 18 (50 + 4 * k + 1 + k * (k + 1))
  have h3 : Runs prog k v target 1 s2 (s2.putNat 15 0) := by
    have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 2) s2
      (by simp [s2, s1, hpc]) (by rw [len_best]; omega) (ins := .natConst 15 0) rfl
    simpa [execIns, s2] using h
  let s3 := s2.putNat 15 0
  have hreg3 : ∀ r, 50 ≤ r → s3.natReg r = s.natReg r := by
    intro r hr; simp only [s3, s2, s1]
    rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
  rcases run_best_k_loop k B v target (k + 1) 0 s3 (Nat.zero_add (k + 1)) (by simp [s3, s2, s1, hpc])
    (((henv.putNat_ge (by omega) _).putNat_ge (by omega) _).putNat_ge (by omega) _)
    (by simp [s3]) (by simp [s3, s2]) (fun b hb => absurd hb (Nat.not_lt_zero _)) with
    ⟨tk, htk, s4, hkloop, hpc4, henv4, hpres4, hfill4⟩
  have h5 : Runs prog k v target 1 s4 (s4.putNat 14 k) := by
    have h := step_blk codeAt_best (k := k) (v := v) (target := target) (i := 8) s4 hpc4
      (by rw [len_best]; omega) (ins := .natAdd 14 0 2) rfl
    simpa [execIns, henv4.hk, henv4.h0] using h
  let s5 := s4.putNat 14 k
  have hreg5 : ∀ r, 50 ≤ r → s5.natReg r = s4.natReg r := by
    intro r hr; simp only [s5]; rw [putNat_natReg_ne _ _ (by omega)]
  rcases run_best_row_loop k B v target ordX ry hordX_lt k s5 le_rfl (by simp [s5, hpc4])
    (henv4.putNat_ge (by omega) _) (by simp [s5])
    (fun r hr => (hreg5 _ (by omega)).trans ((hpres4 _ (by omega) (by omega)).trans ((hreg3 _ (by omega)).trans (hox r hr))))
    (fun p hp => (hreg5 _ (by omega)).trans ((hpres4 _ (by omega) (by omega)).trans ((hreg3 _ (by omega)).trans (hry p hp))))
    (fun r hr => (hreg5 _ (by omega)).trans ((hpres4 _ (by omega) (by omega)).trans ((hreg3 _ (by omega)).trans (hroff r hr))))
    (fun a' b ha' ha'k hb => by
      have ha'e : a' = k := by omega
      rw [ha'e, hreg5 _ (by omega), hfill4 b hb]; exact isBest_k k v ordX ry b) with
    ⟨tr, htr, s', hrows, hpc', henv', hpres', hbest'⟩
  exact ⟨3 + tk + 1 + tr, by omega, s', ((((h1.trans h2).trans h3).trans hkloop).trans h5).trans hrows,
    hpc', henv', fun r hr1 hr2 => (hpres' r hr1 hr2).trans ((hreg5 r hr1).trans ((hpres4 r hr1 hr2).trans (hreg3 r hr1))),
    hbest'⟩


/-! ### 7. Quadruple Loop & Block-Jump Binary Search (`blk_quad`) -/

structure QuadEnv (k B : ℕ) (v : ℕ → Vector) (target : Vector)
    (ordX ordY ry : ℕ → ℕ) (s : State) : Prop extends N5EnvB k B target s where
  hpermX : IsPermOn k ordX
  hmonoX : ∀ i j, i ≤ j → j < k → v (ordX i) 0 ≤ v (ordX j) 0
  hpermY : IsPermOn k ordY
  hmonoY : ∀ i j, i ≤ j → j < k → v (ordX (ordY i)) 1 ≤ v (ordX (ordY j)) 1
  hry_inv : ∀ p < k, ry p < k ∧ ordY (ry p) = p
  hox : ∀ r < k, s.natReg (50 + r) = ordX r
  hoy : ∀ r < k, s.natReg (50 + k + r) = ordY r
  hroff : ∀ a ≤ k, s.natReg (50 + 3 * k + a) = 50 + 4 * k + 1 + a * (k + 1)
  hbest : ∀ a b, a ≤ k → b ≤ k →
    IsBest k v ordX ry a b (s.natReg (50 + 4 * k + 1 + a * (k + 1) + b))

lemma QuadEnv.with_pc {k B v target ordX ordY ry s}
    (h : QuadEnv k B v target ordX ordY ry s) (p : ℕ) :
    QuadEnv k B v target ordX ordY ry { s with pc := p } :=
  ⟨h.toN5EnvB.with_pc p, h.hpermX, h.hmonoX, h.hpermY, h.hmonoY, h.hry_inv,
   h.hox, h.hoy, h.hroff, h.hbest⟩

lemma QuadEnv.putNat_mid {k B v target ordX ordY ry s}
    (h : QuadEnv k B v target ordX ordY ry s) {d : ℕ} (hd1 : 14 ≤ d) (hd2 : d < 50) (a : ℕ) :
    QuadEnv k B v target ordX ordY ry (s.putNat d a) :=
  ⟨h.toN5EnvB.putNat_ge hd1 a, h.hpermX, h.hmonoX, h.hpermY, h.hmonoY, h.hry_inv,
   fun r hr => by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hox r hr,
   fun r hr => by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hoy r hr,
   fun r hr => by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hroff r hr,
   fun x y hx hy => by rw [putNat_natReg_ne _ _ (by omega)]; exact h.hbest x y hx hy⟩

lemma QuadEnv.putReal_ge {k B v target ordX ordY ry s}
    (h : QuadEnv k B v target ordX ordY ry s) {d : ℕ} (hd : 4 ≤ d) (a : ℝ) :
    QuadEnv k B v target ordX ordY ry (s.putReal d a) :=
  ⟨h.toN5EnvB.putReal_ge hd a, h.hpermX, h.hmonoX, h.hpermY, h.hmonoY, h.hry_inv,
   h.hox, h.hoy, h.hroff, h.hbest⟩

/-! #### 7.1 Block-Jump Search on `ordX` (`bsx`) -/

lemma run_bsx_fine (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ) (qx : ℝ) :
    ∀ d (a : ℕ) (s : State), a ≤ k →
      (a + d = k ∨ (a + d < k ∧ qx ≤ v (ordX (a + d)) 0)) →
      s.pc = 228 → QuadEnv k B v target ordX ordY ry s →
      s.natReg 26 = a → s.realReg 7 = qx →
      (∀ i < a, v (ordX i) 0 < qx) →
      ∃ t ≤ 7 * d + 5, ∃ a' s', Runs prog k v target t s s' ∧ s'.pc = 235 ∧
        QuadEnv k B v target ordX ordY ry s' ∧
        s'.natReg 26 = a' ∧ a' ≤ k ∧
        (∀ i < a', v (ordX i) 0 < qx) ∧ (a' < k → qx ≤ v (ordX a') 0) ∧
        (∀ r, 22 ≤ r → r ≤ 25 → s'.natReg r = s.natReg r) ∧
        s'.realReg 8 = s.realReg 8 ∧ s'.realReg 9 = s.realReg 9 := by
  intro d
  induction d with
  | zero =>
    intro a s hak hterm hpc henv hra hqx hlt
    rcases hterm with hkeq | ⟨hak', hle⟩
    · have hka : k ≤ a := by omega
      have h1 : Runs prog k v target 1 s { s with pc := 235 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 53) s hpc
          (by rw [len_quad]; omega) (ins := .ifNatLE 0 26 235 229) rfl
        simpa [execIns, henv.hk, hra, hka] using h
      exact ⟨1, by omega, a, _, h1, rfl, henv.with_pc _, hra, hak, hlt,
        fun h => by omega, fun _ _ _ => rfl, rfl, rfl⟩
    · have hnot : ¬ k ≤ a := by omega
      have h1 : Runs prog k v target 1 s { s with pc := 229 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 53) s hpc
          (by rw [len_quad]; omega) (ins := .ifNatLE 0 26 235 229) rfl
        simpa [execIns, henv.hk, hra, hnot] using h
      let s1 := { s with pc := 229 }
      have h2 : Runs prog k v target 1 s1 (s1.putNat 20 (50 + a)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 54) s1 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 20 6 26) rfl
        simpa [execIns, s1, henv.hbx, hra] using h
      let s2 := s1.putNat 20 (50 + a)
      have h3 : Runs prog k v target 1 s2 (s2.putNat 20 (ordX a)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 55) s2 rfl
          (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
        have ht3 : s2.natReg 20 = 50 + a := by simp [s2]
        have hval : s2.natReg (50 + a) = ordX a := by
          simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]; exact henv.hox a (by omega)
        simpa [execIns, ht3, hval] using h
      let s3 := s2.putNat 20 (ordX a)
      have h4 : Runs prog k v target 1 s3 (s3.putReal 10 (v (ordX a) 0)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 56) s3 rfl
          (by rw [len_quad]; omega) (ins := .readPoint 10 20 0) rfl
        simpa [execIns, s3, henv.hpermX.1 a (by omega)] using h
      let s4 := s3.putReal 10 (v (ordX a) 0)
      have h5 : Runs prog k v target 1 s4 { s4 with pc := 235 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 57) s4 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 7 10 235 233) rfl
        have hle' : qx ≤ v (ordX a) 0 := by simpa using hle
        simpa [execIns, s4, s3, s2, s1, hqx, hle'] using h
      let s5 := { s4 with pc := 235 }
      have henv5 : QuadEnv k B v target ordX ordY ry s5 :=
        ((((henv.with_pc _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _).with_pc _
      refine ⟨5, by omega, a, s5, (((h1.trans h2).trans h3).trans h4).trans h5, rfl, henv5,
        by simp [s5, s4, s3, s2, s1, hra], hak, hlt, fun _ => by simpa using hle, ?_,
        by simp [s5, s4, s3, s2, s1], by simp [s5, s4, s3, s2, s1]⟩
      intro r hr1 hr2
      simp only [s5, s4, s3, s2, s1, putReal_natReg]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
  | succ d ih =>
    intro a s hak hterm hpc henv hra hqx hlt
    have ha_lt : a < k := by rcases hterm with h1 | ⟨h1, _⟩ <;> omega
    have hnot : ¬ k ≤ a := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 229 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 53) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 26 235 229) rfl
      simpa [execIns, henv.hk, hra, hnot] using h
    let s1 := { s with pc := 229 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 20 (50 + a)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 54) s1 rfl
        (by rw [len_quad]; omega) (ins := .natAdd 20 6 26) rfl
      simpa [execIns, s1, henv.hbx, hra] using h
    let s2 := s1.putNat 20 (50 + a)
    have h3 : Runs prog k v target 1 s2 (s2.putNat 20 (ordX a)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 55) s2 rfl
        (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
      have ht3 : s2.natReg 20 = 50 + a := by simp [s2]
      have hval : s2.natReg (50 + a) = ordX a := by
        simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]; exact henv.hox a ha_lt
      simpa [execIns, ht3, hval] using h
    let s3 := s2.putNat 20 (ordX a)
    have h4 : Runs prog k v target 1 s3 (s3.putReal 10 (v (ordX a) 0)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 56) s3 rfl
        (by rw [len_quad]; omega) (ins := .readPoint 10 20 0) rfl
      simpa [execIns, s3, henv.hpermX.1 a ha_lt] using h
    let s4 := s3.putReal 10 (v (ordX a) 0)
    have henv4 : QuadEnv k B v target ordX ordY ry s4 :=
      (((henv.with_pc _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _
    by_cases hle : qx ≤ v (ordX a) 0
    · have h5 : Runs prog k v target 1 s4 { s4 with pc := 235 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 57) s4 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 7 10 235 233) rfl
        simpa [execIns, s4, s3, s2, s1, hqx, hle] using h
      let s5 := { s4 with pc := 235 }
      refine ⟨5, by omega, a, s5, (((h1.trans h2).trans h3).trans h4).trans h5, rfl, henv4.with_pc _,
        by simp [s5, s4, s3, s2, s1, hra], hak, hlt, fun _ => hle, ?_,
        by simp [s5, s4, s3, s2, s1], by simp [s5, s4, s3, s2, s1]⟩
      intro r hr1 hr2
      simp only [s5, s4, s3, s2, s1, putReal_natReg]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    · have h5 : Runs prog k v target 1 s4 { s4 with pc := 233 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 57) s4 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 7 10 235 233) rfl
        simpa [execIns, s4, s3, s2, s1, hqx, hle] using h
      let s5 := { s4 with pc := 233 }
      have h6 : Runs prog k v target 1 s5 (s5.putNat 26 (a + 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 58) s5 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 26 26 3) rfl
        simpa [execIns, s5, s4, s3, s2, s1, hra, henv.h1] using h
      let s6 := s5.putNat 26 (a + 1)
      have h7 : Runs prog k v target 1 s6 { s6 with pc := 228 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 59) s6 rfl
          (by rw [len_quad]; omega) (ins := .jump 228) rfl
        simpa [execIns, s6] using h
      let s7 := { s6 with pc := 228 }
      have hterm' : (a + 1) + d = k ∨ ((a + 1) + d < k ∧ qx ≤ v (ordX ((a + 1) + d)) 0) := by
        have heq : (a + 1) + d = a + (d + 1) := by omega
        rw [heq]; exact hterm
      have hlt' : ∀ i < a + 1, v (ordX i) 0 < qx := by
        intro i hi
        by_cases hie : i = a
        · subst hie; exact lt_of_not_ge hle
        · exact hlt i (by omega)
      rcases ih (a + 1) s7 (by omega) hterm' rfl ((henv4.with_pc _).putNat_mid (by omega) (by omega) _ |>.with_pc _)
        (by simp [s7, s6]) (by simp [s7, s6, s5, s4, s3, s2, s1, hqx]) hlt' with
        ⟨t, ht, a', s', hrun, hpc', henv', hra', ha'k, hlt', hge', hpres', hqy', hqz'⟩
      refine ⟨7 + t, by omega, a', s',
        ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans hrun,
        hpc', henv', hra', ha'k, hlt', hge', ?_, by simpa [s7, s6, s5, s4, s3, s2, s1] using hqy',
        by simpa [s7, s6, s5, s4, s3, s2, s1] using hqz'⟩
      intro r hr1 hr2
      rw [hpres' r hr1 hr2]
      simp only [s7, s6, s5, s4, s3, s2, s1]
      rw [putNat_natReg_ne _ _ (by omega), putReal_natReg, putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]

lemma run_bsx_coarse (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ) (qx : ℝ) :
    ∀ d (a : ℕ) (s : State), a ≤ k → k ≤ a + d * B →
      s.pc = 219 → QuadEnv k B v target ordX ordY ry s →
      s.natReg 26 = a → s.realReg 7 = qx →
      (∀ i < a, v (ordX i) 0 < qx) →
      ∃ t ≤ 9 * d + 7, ∃ a1 s1, Runs prog k v target t s s1 ∧ s1.pc = 228 ∧
        QuadEnv k B v target ordX ordY ry s1 ∧
        s1.natReg 26 = a1 ∧ a1 ≤ k ∧ (∀ i < a1, v (ordX i) 0 < qx) ∧
        (∃ df ≤ B, a1 + df = k ∨ (a1 + df < k ∧ qx ≤ v (ordX (a1 + df)) 0)) ∧
        (∀ r, 22 ≤ r → r ≤ 25 → s1.natReg r = s.natReg r) ∧
        s1.realReg 7 = qx ∧ s1.realReg 8 = s.realReg 8 ∧ s1.realReg 9 = s.realReg 9 := by
  intro d
  induction d with
  | zero =>
    intro a s hak hkd hpc henv hra hqx hlt
    have h1 : Runs prog k v target 1 s (s.putNat 18 (a + B)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 44) s hpc
        (by rw [len_quad]; omega) (ins := .natAdd 18 26 12) rfl
      simpa [execIns, hra, henv.hB] using h
    let s1 := s.putNat 18 (a + B)
    have hgt : ¬ a + B ≤ k := by have := henv.hB1; omega
    have h2 : Runs prog k v target 1 s1 { s1 with pc := 228 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 45) s1
        (by simp [s1, hpc]) (by rw [len_quad]; omega)
        (ins := .ifNatLE 18 0 221 228) rfl
      simpa [execIns, s1, henv.hk, hgt] using h
    let s2 := { s1 with pc := 228 }
    exact ⟨2, by omega, a, s2, h1.trans h2, rfl, (henv.putNat_mid (by omega) (by omega) _).with_pc _,
      by simp [s2, s1, hra], hak, hlt, ⟨0, by omega, Or.inl (by omega)⟩,
      fun r hr1 hr2 => by simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)],
      by simp [s2, s1, hqx], by simp [s2, s1], by simp [s2, s1]⟩
  | succ d ih =>
    intro a s hak hkd hpc henv hra hqx hlt
    have h1 : Runs prog k v target 1 s (s.putNat 18 (a + B)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 44) s hpc
        (by rw [len_quad]; omega) (ins := .natAdd 18 26 12) rfl
      simpa [execIns, hra, henv.hB] using h
    let s1 := s.putNat 18 (a + B)
    by_cases hab : a + B ≤ k
    · have h2 : Runs prog k v target 1 s1 { s1 with pc := 221 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 45) s1
          (by simp [s1, hpc]) (by rw [len_quad]; omega)
          (ins := .ifNatLE 18 0 221 228) rfl
        simpa [execIns, s1, henv.hk, hab] using h
      let s2 := { s1 with pc := 221 }
      let idx := a + B - 1
      have hidx_lt : idx < k := by have := henv.hB1; omega
      have h3 : Runs prog k v target 1 s2 (s2.putNat 19 idx) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 46) s2 rfl
          (by rw [len_quad]; omega) (ins := .natSub 19 18 3) rfl
        simpa [execIns, s2, s1, henv.h1, idx] using h
      let s3 := s2.putNat 19 idx
      have h4 : Runs prog k v target 1 s3 (s3.putNat 20 (50 + idx)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 47) s3 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 20 6 19) rfl
        simpa [execIns, s3, s2, s1, henv.hbx] using h
      let s4 := s3.putNat 20 (50 + idx)
      have h5 : Runs prog k v target 1 s4 (s4.putNat 20 (ordX idx)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 48) s4 rfl
          (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
        have ht3 : s4.natReg 20 = 50 + idx := by simp [s4]
        have hval : s4.natReg (50 + idx) = ordX idx := by
          simp only [s4, s3, s2, s1]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
          exact henv.hox idx hidx_lt
        simpa [execIns, ht3, hval] using h
      let s5 := s4.putNat 20 (ordX idx)
      have h6 : Runs prog k v target 1 s5 (s5.putReal 10 (v (ordX idx) 0)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 49) s5 rfl
          (by rw [len_quad]; omega) (ins := .readPoint 10 20 0) rfl
        simpa [execIns, s5, henv.hpermX.1 idx hidx_lt] using h
      let s6 := s5.putReal 10 (v (ordX idx) 0)
      have hpre6 := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
      have henv6 : QuadEnv k B v target ordX ordY ry s6 :=
        ((((((henv.putNat_mid (by omega) (by omega) _).with_pc _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _)
      by_cases hle : qx ≤ v (ordX idx) 0
      · have h7 : Runs prog k v target 1 s6 { s6 with pc := 228 } := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 50) s6 rfl
            (by rw [len_quad]; omega) (ins := .ifRealLE 7 10 228 226) rfl
          simpa [execIns, s6, s5, s4, s3, s2, s1, hqx, hle] using h
        let s7 := { s6 with pc := 228 }
        refine ⟨7, by omega, a, s7, hpre6.trans h7, rfl, henv6.with_pc _,
          by simp [s7, s6, s5, s4, s3, s2, s1, hra], hak, hlt,
          ⟨B - 1, by omega, Or.inr ⟨by have := henv.hB1; omega, by have : a + (B - 1) = idx := (by have := henv.hB1; omega); rw [this]; exact hle⟩⟩,
          ?_, by simp [s7, s6, s5, s4, s3, s2, s1, hqx],
          by simp [s7, s6, s5, s4, s3, s2, s1], by simp [s7, s6, s5, s4, s3, s2, s1]⟩
        intro r hr1 hr2
        simp only [s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      · have h7 : Runs prog k v target 1 s6 { s6 with pc := 226 } := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 50) s6 rfl
            (by rw [len_quad]; omega) (ins := .ifRealLE 7 10 228 226) rfl
          simpa [execIns, s6, s5, s4, s3, s2, s1, hqx, hle] using h
        let s7 := { s6 with pc := 226 }
        have h8 : Runs prog k v target 1 s7 (s7.putNat 26 (a + B)) := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 51) s7 rfl
            (by rw [len_quad]; omega) (ins := .natAdd 26 18 2) rfl
          simpa [execIns, s7, s6, s5, s4, s3, s2, s1, henv.h0] using h
        let s8 := s7.putNat 26 (a + B)
        have h9 : Runs prog k v target 1 s8 { s8 with pc := 219 } := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 52) s8 rfl
            (by rw [len_quad]; omega) (ins := .jump 219) rfl
          simpa [execIns, s8] using h
        let s9 := { s8 with pc := 219 }
        have hlt' : ∀ i < a + B, v (ordX i) 0 < qx := by
          intro i hi
          exact lt_of_le_of_lt (henv.hmonoX i idx (by have := henv.hB1; omega) hidx_lt) (lt_of_not_ge hle)
        have hkd' : k ≤ (a + B) + d * B := by
          have : a + (d + 1) * B = (a + B) + d * B := by ring
          omega
        rcases ih (a + B) s9 hab hkd' rfl ((henv6.with_pc _).putNat_mid (by omega) (by omega) _ |>.with_pc _)
          (by simp [s9, s8]) (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hqx]) hlt' with
          ⟨t, ht, a1, s1', hrun, hpc', henv', hra', ha1k, hlt1, hterm1, hpres', hqx', hqy', hqz'⟩
        refine ⟨9 + t, by omega, a1, s1', (((hpre6.trans h7).trans h8).trans h9).trans hrun,
          hpc', henv', hra', ha1k, hlt1, hterm1, ?_, hqx',
          by simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1] using hqy',
          by simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1] using hqz'⟩
        intro r hr1 hr2
        rw [hpres' r hr1 hr2]
        simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putReal_natReg, putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    · have h2 : Runs prog k v target 1 s1 { s1 with pc := 228 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 45) s1
          (by simp [s1, hpc]) (by rw [len_quad]; omega)
          (ins := .ifNatLE 18 0 221 228) rfl
        simpa [execIns, s1, henv.hk, hab] using h
      let s2 := { s1 with pc := 228 }
      exact ⟨2, by omega, a, s2, h1.trans h2, rfl, (henv.putNat_mid (by omega) (by omega) _).with_pc _,
        by simp [s2, s1, hra], hak, hlt, ⟨k - a, by omega, Or.inl (by omega)⟩,
        fun r hr1 hr2 => by simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)],
        by simp [s2, s1, hqx], by simp [s2, s1], by simp [s2, s1]⟩

lemma run_bsx (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ) (qx : ℝ)
    {s : State} (hpc : s.pc = 218) (henv : QuadEnv k B v target ordX ordY ry s)
    (hqx : s.realReg 7 = qx) :
    ∃ t ≤ 16 * B + 13, ∃ a s', Runs prog k v target t s s' ∧ s'.pc = 235 ∧
      QuadEnv k B v target ordX ordY ry s' ∧ s'.natReg 26 = a ∧ a ≤ k ∧
      (∀ p < k, qx ≤ v (ordX p) 0 ↔ a ≤ p) ∧
      (∀ r, 22 ≤ r → r ≤ 25 → s'.natReg r = s.natReg r) ∧
      s'.realReg 8 = s.realReg 8 ∧ s'.realReg 9 = s.realReg 9 := by
  have h1 : Runs prog k v target 1 s (s.putNat 26 0) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 43) s hpc
      (by rw [len_quad]; omega) (ins := .natConst 26 0) rfl
    simpa [execIns] using h
  let s1 := s.putNat 26 0
  rcases run_bsx_coarse k B v target ordX ordY ry qx B 0 s1 (Nat.zero_le k)
    (by simpa using henv.hBk) (by simp [s1, hpc]) (henv.putNat_mid (by omega) (by omega) 0)
    (by simp [s1]) (by simp [s1, hqx]) (fun i hi => absurd hi (Nat.not_lt_zero _)) with
    ⟨tc, htc, a1, s2, hcoarse, hpc2, henv2, hra2, ha1k, hlt2, ⟨df, hdf, hterm⟩, hpres2, hqx2, hqy2, hqz2⟩
  rcases run_bsx_fine k B v target ordX ordY ry qx df a1 s2 ha1k hterm hpc2 henv2 hra2 hqx2 hlt2 with
    ⟨tf, htf, a, s', hfine, hpc', henv', hra', hak, hlt', hge', hpres', hqy', hqz'⟩
  refine ⟨1 + tc + tf, by omega, a, s', (h1.trans hcoarse).trans hfine, hpc', henv', hra', hak, ?_,
    fun r hr1 hr2 => by rw [hpres' r hr1 hr2, hpres2 r hr1 hr2]; simp only [s1]; rw [putNat_natReg_ne _ _ (by omega)],
    by simpa [s1] using hqy'.trans hqy2, by simpa [s1] using hqz'.trans hqz2⟩
  intro p hp
  constructor
  · intro hle
    by_contra hltp
    exact absurd hle (not_le_of_gt (hlt' p (by omega)))
  · intro hap
    exact le_trans (hge' (by omega)) (henv.hmonoX a p hap hp)

/-! #### 7.2 Block-Jump Search on `ordY` (`bsy`) -/

lemma run_bsy_fine (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ) (qy : ℝ) :
    ∀ d (b : ℕ) (s : State), b ≤ k →
      (b + d = k ∨ (b + d < k ∧ qy ≤ v (ordX (ordY (b + d))) 1)) →
      s.pc = 250 → QuadEnv k B v target ordX ordY ry s →
      s.natReg 27 = b → s.realReg 8 = qy →
      (∀ i < b, v (ordX (ordY i)) 1 < qy) →
      ∃ t ≤ 9 * d + 7, ∃ b' s', Runs prog k v target t s s' ∧ s'.pc = 259 ∧
        QuadEnv k B v target ordX ordY ry s' ∧
        s'.natReg 27 = b' ∧ b' ≤ k ∧
        (∀ i < b', v (ordX (ordY i)) 1 < qy) ∧ (b' < k → qy ≤ v (ordX (ordY b')) 1) ∧
        (∀ r, 22 ≤ r → r ≤ 26 → s'.natReg r = s.natReg r) ∧
        s'.realReg 9 = s.realReg 9 := by
  intro d
  induction d with
  | zero =>
    intro b s hbk hterm hpc henv hrb hqy hlt
    rcases hterm with hkeq | ⟨hbk', hle⟩
    · have hkb : k ≤ b := by omega
      have h1 : Runs prog k v target 1 s { s with pc := 259 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 75) s hpc
          (by rw [len_quad]; omega) (ins := .ifNatLE 0 27 259 251) rfl
        simpa [execIns, henv.hk, hrb, hkb] using h
      exact ⟨1, by omega, b, _, h1, rfl, henv.with_pc _, hrb, hbk, hlt,
        fun h => by omega, fun _ _ _ => rfl, rfl⟩
    · have hnot : ¬ k ≤ b := by omega
      have hb_lt : b < k := by omega
      have h1 : Runs prog k v target 1 s { s with pc := 251 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 75) s hpc
          (by rw [len_quad]; omega) (ins := .ifNatLE 0 27 259 251) rfl
        simpa [execIns, henv.hk, hrb, hnot] using h
      let s1 := { s with pc := 251 }
      have h2 : Runs prog k v target 1 s1 (s1.putNat 20 (50 + k + b)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 76) s1 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 20 7 27) rfl
        simpa [execIns, s1, henv.hby, hrb] using h
      let s2 := s1.putNat 20 (50 + k + b)
      have h3 : Runs prog k v target 1 s2 (s2.putNat 20 (ordY b)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 77) s2 rfl
          (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
        have ht3 : s2.natReg 20 = 50 + k + b := by simp [s2]
        have hval : s2.natReg (50 + k + b) = ordY b := by
          simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]; exact henv.hoy b hb_lt
        simpa [execIns, ht3, hval] using h
      let s3 := s2.putNat 20 (ordY b)
      have h4 : Runs prog k v target 1 s3 (s3.putNat 20 (50 + ordY b)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 78) s3 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 20 6 20) rfl
        simpa [execIns, s3, s2, s1, henv.hbx] using h
      let s4 := s3.putNat 20 (50 + ordY b)
      have h5 : Runs prog k v target 1 s4 (s4.putNat 20 (ordX (ordY b))) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 79) s4 rfl
          (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
        have ht3 : s4.natReg 20 = 50 + ordY b := by simp [s4]
        have hval : s4.natReg (50 + ordY b) = ordX (ordY b) := by
          simp only [s4, s3, s2, s1]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
          exact henv.hox (ordY b) (henv.hpermY.1 b hb_lt)
        simpa [execIns, ht3, hval] using h
      let s5 := s4.putNat 20 (ordX (ordY b))
      have h6 : Runs prog k v target 1 s5 (s5.putReal 10 (v (ordX (ordY b)) 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 80) s5 rfl
          (by rw [len_quad]; omega) (ins := .readPoint 10 20 1) rfl
        simpa [execIns, s5, henv.hpermX.1 (ordY b) (henv.hpermY.1 b hb_lt)] using h
      let s6 := s5.putReal 10 (v (ordX (ordY b)) 1)
      have h7 : Runs prog k v target 1 s6 { s6 with pc := 259 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 81) s6 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 8 10 259 257) rfl
        have hle' : qy ≤ v (ordX (ordY b)) 1 := by simpa using hle
        simpa [execIns, s6, s5, s4, s3, s2, s1, hqy, hle'] using h
      let s7 := { s6 with pc := 259 }
      have henv7 : QuadEnv k B v target ordX ordY ry s7 :=
        ((((((henv.with_pc _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _).with_pc _
      refine ⟨7, by omega, b, s7, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7, rfl, henv7,
        by simp [s7, s6, s5, s4, s3, s2, s1, hrb], hbk, hlt, fun _ => by simpa using hle, ?_,
        by simp [s7, s6, s5, s4, s3, s2, s1]⟩
      intro r hr1 hr2
      simp only [s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
  | succ d ih =>
    intro b s hbk hterm hpc henv hrb hqy hlt
    have hb_lt : b < k := by rcases hterm with h1 | ⟨h1, _⟩ <;> omega
    have hnot : ¬ k ≤ b := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 251 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 75) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 27 259 251) rfl
      simpa [execIns, henv.hk, hrb, hnot] using h
    let s1 := { s with pc := 251 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 20 (50 + k + b)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 76) s1 rfl
        (by rw [len_quad]; omega) (ins := .natAdd 20 7 27) rfl
      simpa [execIns, s1, henv.hby, hrb] using h
    let s2 := s1.putNat 20 (50 + k + b)
    have h3 : Runs prog k v target 1 s2 (s2.putNat 20 (ordY b)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 77) s2 rfl
        (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
      have ht3 : s2.natReg 20 = 50 + k + b := by simp [s2]
      have hval : s2.natReg (50 + k + b) = ordY b := by
        simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)]; exact henv.hoy b hb_lt
      simpa [execIns, ht3, hval] using h
    let s3 := s2.putNat 20 (ordY b)
    have h4 : Runs prog k v target 1 s3 (s3.putNat 20 (50 + ordY b)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 78) s3 rfl
        (by rw [len_quad]; omega) (ins := .natAdd 20 6 20) rfl
      simpa [execIns, s3, s2, s1, henv.hbx] using h
    let s4 := s3.putNat 20 (50 + ordY b)
    have h5 : Runs prog k v target 1 s4 (s4.putNat 20 (ordX (ordY b))) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 79) s4 rfl
        (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
      have ht3 : s4.natReg 20 = 50 + ordY b := by simp [s4]
      have hval : s4.natReg (50 + ordY b) = ordX (ordY b) := by
        simp only [s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
        exact henv.hox (ordY b) (henv.hpermY.1 b hb_lt)
      simpa [execIns, ht3, hval] using h
    let s5 := s4.putNat 20 (ordX (ordY b))
    have h6 : Runs prog k v target 1 s5 (s5.putReal 10 (v (ordX (ordY b)) 1)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 80) s5 rfl
        (by rw [len_quad]; omega) (ins := .readPoint 10 20 1) rfl
      simpa [execIns, s5, henv.hpermX.1 (ordY b) (henv.hpermY.1 b hb_lt)] using h
    let s6 := s5.putReal 10 (v (ordX (ordY b)) 1)
    have hpre6 := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
    have henv6 : QuadEnv k B v target ordX ordY ry s6 :=
      (((((henv.with_pc _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _
    by_cases hle : qy ≤ v (ordX (ordY b)) 1
    · have h7 : Runs prog k v target 1 s6 { s6 with pc := 259 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 81) s6 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 8 10 259 257) rfl
        simpa [execIns, s6, s5, s4, s3, s2, s1, hqy, hle] using h
      let s7 := { s6 with pc := 259 }
      refine ⟨7, by omega, b, s7, hpre6.trans h7, rfl, henv6.with_pc _,
        by simp [s7, s6, s5, s4, s3, s2, s1, hrb], hbk, hlt, fun _ => hle, ?_,
        by simp [s7, s6, s5, s4, s3, s2, s1]⟩
      intro r hr1 hr2
      simp only [s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    · have h7 : Runs prog k v target 1 s6 { s6 with pc := 257 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 81) s6 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 8 10 259 257) rfl
        simpa [execIns, s6, s5, s4, s3, s2, s1, hqy, hle] using h
      let s7 := { s6 with pc := 257 }
      have h8 : Runs prog k v target 1 s7 (s7.putNat 27 (b + 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 82) s7 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 27 27 3) rfl
        simpa [execIns, s7, s6, s5, s4, s3, s2, s1, hrb, henv.h1] using h
      let s8 := s7.putNat 27 (b + 1)
      have h9 : Runs prog k v target 1 s8 { s8 with pc := 250 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 83) s8 rfl
          (by rw [len_quad]; omega) (ins := .jump 250) rfl
        simpa [execIns, s8] using h
      let s9 := { s8 with pc := 250 }
      have hterm' : (b + 1) + d = k ∨ ((b + 1) + d < k ∧ qy ≤ v (ordX (ordY ((b + 1) + d))) 1) := by
        have heq : (b + 1) + d = b + (d + 1) := by omega
        rw [heq]; exact hterm
      have hlt' : ∀ i < b + 1, v (ordX (ordY i)) 1 < qy := by
        intro i hi
        by_cases hie : i = b
        · subst hie; exact lt_of_not_ge hle
        · exact hlt i (by omega)
      rcases ih (b + 1) s9 (by omega) hterm' rfl ((henv6.with_pc _).putNat_mid (by omega) (by omega) _ |>.with_pc _)
        (by simp [s9, s8]) (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hqy]) hlt' with
        ⟨t, ht, b', s', hrun, hpc', henv', hrb', hb'k, hlt', hge', hpres', hqz'⟩
      refine ⟨9 + t, by omega, b', s', (((hpre6.trans h7).trans h8).trans h9).trans hrun,
        hpc', henv', hrb', hb'k, hlt', hge', ?_, by simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1] using hqz'⟩
      intro r hr1 hr2
      rw [hpres' r hr1 hr2]
      simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
      rw [putNat_natReg_ne _ _ (by omega), putReal_natReg, putNat_natReg_ne _ _ (by omega),
        putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]

lemma run_bsy_coarse (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ) (qy : ℝ) :
    ∀ d (b : ℕ) (s : State), b ≤ k → k ≤ b + d * B →
      s.pc = 239 → QuadEnv k B v target ordX ordY ry s →
      s.natReg 27 = b → s.realReg 8 = qy →
      (∀ i < b, v (ordX (ordY i)) 1 < qy) →
      ∃ t ≤ 11 * d + 9, ∃ b1 s1, Runs prog k v target t s s1 ∧ s1.pc = 250 ∧
        QuadEnv k B v target ordX ordY ry s1 ∧
        s1.natReg 27 = b1 ∧ b1 ≤ k ∧ (∀ i < b1, v (ordX (ordY i)) 1 < qy) ∧
        (∃ df ≤ B, b1 + df = k ∨ (b1 + df < k ∧ qy ≤ v (ordX (ordY (b1 + df))) 1)) ∧
        (∀ r, 22 ≤ r → r ≤ 26 → s1.natReg r = s.natReg r) ∧
        s1.realReg 8 = qy ∧ s1.realReg 9 = s.realReg 9 := by
  intro d
  induction d with
  | zero =>
    intro b s hbk hkd hpc henv hrb hqy hlt
    have h1 : Runs prog k v target 1 s (s.putNat 18 (b + B)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 64) s hpc
        (by rw [len_quad]; omega) (ins := .natAdd 18 27 12) rfl
      simpa [execIns, hrb, henv.hB] using h
    let s1 := s.putNat 18 (b + B)
    have hgt : ¬ b + B ≤ k := by have := henv.hB1; omega
    have h2 : Runs prog k v target 1 s1 { s1 with pc := 250 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 65) s1
        (by simp [s1, hpc]) (by rw [len_quad]; omega)
        (ins := .ifNatLE 18 0 241 250) rfl
      simpa [execIns, s1, henv.hk, hgt] using h
    let s2 := { s1 with pc := 250 }
    exact ⟨2, by omega, b, s2, h1.trans h2, rfl, (henv.putNat_mid (by omega) (by omega) _).with_pc _,
      by simp [s2, s1, hrb], hbk, hlt, ⟨0, by omega, Or.inl (by omega)⟩,
      fun r hr1 hr2 => by simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)],
      by simp [s2, s1, hqy], by simp [s2, s1]⟩
  | succ d ih =>
    intro b s hbk hkd hpc henv hrb hqy hlt
    have h1 : Runs prog k v target 1 s (s.putNat 18 (b + B)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 64) s hpc
        (by rw [len_quad]; omega) (ins := .natAdd 18 27 12) rfl
      simpa [execIns, hrb, henv.hB] using h
    let s1 := s.putNat 18 (b + B)
    by_cases hbb : b + B ≤ k
    · have h2 : Runs prog k v target 1 s1 { s1 with pc := 241 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 65) s1
          (by simp [s1, hpc]) (by rw [len_quad]; omega)
          (ins := .ifNatLE 18 0 241 250) rfl
        simpa [execIns, s1, henv.hk, hbb] using h
      let s2 := { s1 with pc := 241 }
      let idx := b + B - 1
      have hidx_lt : idx < k := by have := henv.hB1; omega
      have h3 : Runs prog k v target 1 s2 (s2.putNat 19 idx) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 66) s2 rfl
          (by rw [len_quad]; omega) (ins := .natSub 19 18 3) rfl
        simpa [execIns, s2, s1, henv.h1, idx] using h
      let s3 := s2.putNat 19 idx
      have h4 : Runs prog k v target 1 s3 (s3.putNat 20 (50 + k + idx)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 67) s3 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 20 7 19) rfl
        simpa [execIns, s3, s2, s1, henv.hby] using h
      let s4 := s3.putNat 20 (50 + k + idx)
      have h5 : Runs prog k v target 1 s4 (s4.putNat 20 (ordY idx)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 68) s4 rfl
          (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
        have ht3 : s4.natReg 20 = 50 + k + idx := by simp [s4]
        have hval : s4.natReg (50 + k + idx) = ordY idx := by
          simp only [s4, s3, s2, s1]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
          exact henv.hoy idx hidx_lt
        simpa [execIns, ht3, hval] using h
      let s5 := s4.putNat 20 (ordY idx)
      have h6 : Runs prog k v target 1 s5 (s5.putNat 20 (50 + ordY idx)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 69) s5 rfl
          (by rw [len_quad]; omega) (ins := .natAdd 20 6 20) rfl
        simpa [execIns, s5, s4, s3, s2, s1, henv.hbx] using h
      let s6 := s5.putNat 20 (50 + ordY idx)
      have h7 : Runs prog k v target 1 s6 (s6.putNat 20 (ordX (ordY idx))) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 70) s6 rfl
          (by rw [len_quad]; omega) (ins := .natLoad 20 20) rfl
        have ht3 : s6.natReg 20 = 50 + ordY idx := by simp [s6]
        have hval : s6.natReg (50 + ordY idx) = ordX (ordY idx) := by
          simp only [s6, s5, s4, s3, s2, s1]
          rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
            putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
          exact henv.hox (ordY idx) (henv.hpermY.1 idx hidx_lt)
        simpa [execIns, ht3, hval] using h
      let s7 := s6.putNat 20 (ordX (ordY idx))
      have h8 : Runs prog k v target 1 s7 (s7.putReal 10 (v (ordX (ordY idx)) 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 71) s7 rfl
          (by rw [len_quad]; omega) (ins := .readPoint 10 20 1) rfl
        simpa [execIns, s7, henv.hpermX.1 (ordY idx) (henv.hpermY.1 idx hidx_lt)] using h
      let s8 := s7.putReal 10 (v (ordX (ordY idx)) 1)
      have hpre8 := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
      have henv8 : QuadEnv k B v target ordX ordY ry s8 :=
        ((((((((henv.putNat_mid (by omega) (by omega) _).with_pc _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _)
      by_cases hle : qy ≤ v (ordX (ordY idx)) 1
      · have h9 : Runs prog k v target 1 s8 { s8 with pc := 250 } := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 72) s8 rfl
            (by rw [len_quad]; omega) (ins := .ifRealLE 8 10 250 248) rfl
          simpa [execIns, s8, s7, s6, s5, s4, s3, s2, s1, hqy, hle] using h
        let s9 := { s8 with pc := 250 }
        refine ⟨9, by omega, b, s9, hpre8.trans h9, rfl, henv8.with_pc _,
          by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hrb], hbk, hlt,
          ⟨B - 1, by omega, Or.inr ⟨by have := henv.hB1; omega, by have : b + (B - 1) = idx := (by have := henv.hB1; omega); rw [this]; exact hle⟩⟩,
          ?_, by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hqy],
          by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1]⟩
        intro r hr1 hr2
        simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      · have h9 : Runs prog k v target 1 s8 { s8 with pc := 248 } := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 72) s8 rfl
            (by rw [len_quad]; omega) (ins := .ifRealLE 8 10 250 248) rfl
          simpa [execIns, s8, s7, s6, s5, s4, s3, s2, s1, hqy, hle] using h
        let s9 := { s8 with pc := 248 }
        have h10 : Runs prog k v target 1 s9 (s9.putNat 27 (b + B)) := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 73) s9 rfl
            (by rw [len_quad]; omega) (ins := .natAdd 27 18 2) rfl
          simpa [execIns, s9, s8, s7, s6, s5, s4, s3, s2, s1, henv.h0] using h
        let s10 := s9.putNat 27 (b + B)
        have h11 : Runs prog k v target 1 s10 { s10 with pc := 239 } := by
          have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 74) s10 rfl
            (by rw [len_quad]; omega) (ins := .jump 239) rfl
          simpa [execIns, s10] using h
        let s11 := { s10 with pc := 239 }
        have hlt' : ∀ i < b + B, v (ordX (ordY i)) 1 < qy := by
          intro i hi
          exact lt_of_le_of_lt (henv.hmonoY i idx (by have := henv.hB1; omega) hidx_lt) (lt_of_not_ge hle)
        have hkd' : k ≤ (b + B) + d * B := by
          have : b + (d + 1) * B = (b + B) + d * B := by ring
          omega
        rcases ih (b + B) s11 hbb hkd' rfl ((henv8.with_pc _).putNat_mid (by omega) (by omega) _ |>.with_pc _)
          (by simp [s11, s10]) (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hqy]) hlt' with
          ⟨t, ht, b1, s1', hrun, hpc', henv', hrb', hb1k, hlt1, hterm1, hpres', hqy', hqz'⟩
        refine ⟨11 + t, by omega, b1, s1', (((hpre8.trans h9).trans h10).trans h11).trans hrun,
          hpc', henv', hrb', hb1k, hlt1, hterm1, ?_, hqy',
          by simpa [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1] using hqz'⟩
        intro r hr1 hr2
        rw [hpres' r hr1 hr2]
        simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        rw [putNat_natReg_ne _ _ (by omega), putReal_natReg, putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
          putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    · have h2 : Runs prog k v target 1 s1 { s1 with pc := 250 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 65) s1
          (by simp [s1, hpc]) (by rw [len_quad]; omega)
          (ins := .ifNatLE 18 0 241 250) rfl
        simpa [execIns, s1, henv.hk, hbb] using h
      let s2 := { s1 with pc := 250 }
      exact ⟨2, by omega, b, s2, h1.trans h2, rfl, (henv.putNat_mid (by omega) (by omega) _).with_pc _,
        by simp [s2, s1, hrb], hbk, hlt, ⟨k - b, by omega, Or.inl (by omega)⟩,
        fun r hr1 hr2 => by simp only [s2, s1]; rw [putNat_natReg_ne _ _ (by omega)],
        by simp [s2, s1, hqy], by simp [s2, s1]⟩

lemma run_bsy (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ) (qy : ℝ)
    {s : State} (hpc : s.pc = 238) (henv : QuadEnv k B v target ordX ordY ry s)
    (hqy : s.realReg 8 = qy) :
    ∃ t ≤ 20 * B + 17, ∃ b s', Runs prog k v target t s s' ∧ s'.pc = 259 ∧
      QuadEnv k B v target ordX ordY ry s' ∧ s'.natReg 27 = b ∧ b ≤ k ∧
      (∀ p < k, qy ≤ v (ordX p) 1 ↔ b ≤ ry p) ∧
      (∀ r, 22 ≤ r → r ≤ 26 → s'.natReg r = s.natReg r) ∧
      s'.realReg 9 = s.realReg 9 := by
  have h1 : Runs prog k v target 1 s (s.putNat 27 0) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 63) s hpc
      (by rw [len_quad]; omega) (ins := .natConst 27 0) rfl
    simpa [execIns] using h
  let s1 := s.putNat 27 0
  rcases run_bsy_coarse k B v target ordX ordY ry qy B 0 s1 (Nat.zero_le k)
    (by simpa using henv.hBk) (by simp [s1, hpc]) (henv.putNat_mid (by omega) (by omega) 0)
    (by simp [s1]) (by simp [s1, hqy]) (fun i hi => absurd hi (Nat.not_lt_zero _)) with
    ⟨tc, htc, b1, s2, hcoarse, hpc2, henv2, hrb2, hb1k, hlt2, ⟨df, hdf, hterm⟩, hpres2, hqy2, hqz2⟩
  rcases run_bsy_fine k B v target ordX ordY ry qy df b1 s2 hb1k hterm hpc2 henv2 hrb2 hqy2 hlt2 with
    ⟨tf, htf, b, s', hfine, hpc', henv', hrb', hbk, hlt', hge', hpres', hqz'⟩
  refine ⟨1 + tc + tf, by omega, b, s', (h1.trans hcoarse).trans hfine, hpc', henv', hrb', hbk, ?_,
    fun r hr1 hr2 => by rw [hpres' r hr1 hr2, hpres2 r hr1 hr2]; simp only [s1]; rw [putNat_natReg_ne _ _ (by omega)],
    by simpa [s1] using hqz'.trans hqz2⟩
  intro p hp
  rcases henv.hry_inv p hp with ⟨hry_lt, hry_eq⟩
  constructor
  · intro hle
    by_contra hltp
    have := hlt' (ry p) (by omega)
    rw [hry_eq] at this
    exact absurd hle (not_le_of_gt this)
  · intro hbp
    have h := le_trans (hge' (by omega)) (henv.hmonoY b (ry p) hbp hry_lt)
    rwa [hry_eq] at h

/-! #### 7.3 Quad Body & Nested Loops (`183` .. `175`) -/

def QuintOK (v : ℕ → Vector) (target : Vector) (ordX : ℕ → ℕ) (p0 p1 p2 p3 p4 : ℕ) : Prop :=
  ∀ c : Fin 3, target c ≤ v (ordX p0) c + v (ordX p1) c + v (ordX p2) c + v (ordX p3) c + v (ordX p4) c

lemma run_sub_vec {k B : ℕ} {v : ℕ → Vector} {target : Vector} {ordX ordY ry : ℕ → ℕ}
    {base_i reg_p p : ℕ} {qx qy qz : ℝ} {s : State}
    (hp : p < k) (hreg : s.natReg reg_p = p) (hpc : s.pc = 175 + base_i)
    (henv : QuadEnv k B v target ordX ordY ry s)
    (hqx : s.realReg 7 = qx) (hqy : s.realReg 8 = qy) (hqz : s.realReg 9 = qz)
    (hi0 : blk_quad[base_i]? = some (.natAdd 18 6 reg_p))
    (hi1 : blk_quad[base_i + 1]? = some (.natLoad 19 18))
    (hi2 : blk_quad[base_i + 2]? = some (.readPoint 10 19 0))
    (hi3 : blk_quad[base_i + 3]? = some (.realSub 7 7 10))
    (hi4 : blk_quad[base_i + 4]? = some (.readPoint 10 19 1))
    (hi5 : blk_quad[base_i + 5]? = some (.realSub 8 8 10))
    (hi6 : blk_quad[base_i + 6]? = some (.readPoint 10 19 2))
    (hi7 : blk_quad[base_i + 7]? = some (.realSub 9 9 10))
    (hbi : base_i + 7 < blk_quad.length) :
    ∃ s', Runs prog k v target 8 s s' ∧ s'.pc = 175 + (base_i + 8) ∧
      QuadEnv k B v target ordX ordY ry s' ∧
      s'.realReg 7 = qx - v (ordX p) 0 ∧
      s'.realReg 8 = qy - v (ordX p) 1 ∧
      s'.realReg 9 = qz - v (ordX p) 2 ∧
      ∀ r, 22 ≤ r → r ≤ 25 → s'.natReg r = s.natReg r := by
  have h1 : Runs prog k v target 1 s (s.putNat 18 (50 + p)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i) s hpc
      (by omega) hi0
    simpa [execIns, henv.hbx, hreg] using h
  let s1 := s.putNat 18 (50 + p)
  have h2 : Runs prog k v target 1 s1 (s1.putNat 19 (ordX p)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i + 1) s1
      (by simp [s1, hpc]; omega) (by omega) hi1
    have ht1 : s1.natReg 18 = 50 + p := by simp [s1]
    have hval : s1.natReg (50 + p) = ordX p := by
      simp only [s1]; rw [putNat_natReg_ne _ _ (by omega)]; exact henv.hox p hp
    simpa [execIns, ht1, hval] using h
  let s2 := s1.putNat 19 (ordX p)
  have hoxp_lt : ordX p < k := henv.hpermX.1 p hp
  have h3 : Runs prog k v target 1 s2 (s2.putReal 10 (v (ordX p) 0)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i + 2) s2
      (by simp [s2, s1, hpc]; omega) (by omega) hi2
    simpa [execIns, s2, hoxp_lt] using h
  let s3 := s2.putReal 10 (v (ordX p) 0)
  have h4 : Runs prog k v target 1 s3 (s3.putReal 7 (qx - v (ordX p) 0)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i + 3) s3
      (by simp [s3, s2, s1, hpc]; omega) (by omega) hi3
    simpa [execIns, s3, s2, s1, hqx] using h
  let s4 := s3.putReal 7 (qx - v (ordX p) 0)
  have h5 : Runs prog k v target 1 s4 (s4.putReal 10 (v (ordX p) 1)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i + 4) s4
      (by simp [s4, s3, s2, s1, hpc]; omega) (by omega) hi4
    simpa [execIns, s4, s3, s2, hoxp_lt] using h
  let s5 := s4.putReal 10 (v (ordX p) 1)
  have h6 : Runs prog k v target 1 s5 (s5.putReal 8 (qy - v (ordX p) 1)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i + 5) s5
      (by simp [s5, s4, s3, s2, s1, hpc]; omega) (by omega) hi5
    simpa [execIns, s5, s4, s3, s2, s1, hqy] using h
  let s6 := s5.putReal 8 (qy - v (ordX p) 1)
  have h7 : Runs prog k v target 1 s6 (s6.putReal 10 (v (ordX p) 2)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i + 6) s6
      (by simp [s6, s5, s4, s3, s2, s1, hpc]; omega) (by omega) hi6
    simpa [execIns, s6, s5, s4, s3, s2, hoxp_lt] using h
  let s7 := s6.putReal 10 (v (ordX p) 2)
  have h8 : Runs prog k v target 1 s7 (s7.putReal 9 (qz - v (ordX p) 2)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := base_i + 7) s7
      (by simp [s7, s6, s5, s4, s3, s2, s1, hpc]; omega) (by omega) hi7
    simpa [execIns, s7, s6, s5, s4, s3, s2, s1, hqz] using h
  let s8 := s7.putReal 9 (qz - v (ordX p) 2)
  have henv8 : QuadEnv k B v target ordX ordY ry s8 :=
    (((((((henv.putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _).putReal_ge (by omega) _).putReal_ge (by omega) _).putReal_ge (by omega) _).putReal_ge (by omega) _).putReal_ge (by omega) _
  refine ⟨s8, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8,
    by simp [s8, s7, s6, s5, s4, s3, s2, s1, hpc]; omega, henv8,
    by simp [s8, s7, s6, s5, s4], by simp [s8, s7, s6], by simp [s8], ?_⟩
  intro r hr1 hr2
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, putReal_natReg]
  rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]

lemma run_out_one {k B : ℕ} {v : ℕ → Vector} {target : Vector} {ordX ordY ry : ℕ → ℕ}
    {bi idx reg pval : ℕ} {st : State}
    (hreg_ne : reg ≠ 14) (hst : st.pc = 175 + bi) (hest : QuadEnv k B v target ordX ordY ry st)
    (hreg : st.natReg reg = pval) (hpv : pval < k) (hlen : bi + 3 < blk_quad.length)
    (hi0 : blk_quad[bi]? = some (.natConst 14 idx))
    (hi1 : blk_quad[bi + 1]? = some (.natAdd 18 6 reg))
    (hi2 : blk_quad[bi + 2]? = some (.natLoad 19 18))
    (hi3 : blk_quad[bi + 3]? = some (.output 14 19)) :
    ∃ st', Runs prog k v target 4 st st' ∧ st'.pc = 175 + (bi + 4) ∧
      QuadEnv k B v target ordX ordY ry st' ∧
      st'.result = Function.update st.result idx (ordX pval) ∧
      ∀ r, 22 ≤ r → r ≤ 28 → st'.natReg r = st.natReg r := by
  have ha1 : Runs prog k v target 1 st (st.putNat 14 idx) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := bi) st hst (by omega) hi0
    simpa [execIns] using h
  let st1 := st.putNat 14 idx
  have ha2 : Runs prog k v target 1 st1 (st1.putNat 18 (50 + pval)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := bi + 1) st1
      (by simp [st1, hst]; omega) (by omega) hi1
    simpa [execIns, st1, hest.hbx, hreg_ne, hreg] using h
  let st2 := st1.putNat 18 (50 + pval)
  have ha3 : Runs prog k v target 1 st2 (st2.putNat 19 (ordX pval)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := bi + 2) st2
      (by simp [st2, st1, hst]; omega) (by omega) hi2
    have ht1 : st2.natReg 18 = 50 + pval := by simp [st2]
    have hval : st2.natReg (50 + pval) = ordX pval := by
      simp only [st2, st1]; rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      exact hest.hox pval hpv
    simpa [execIns, ht1, hval] using h
  let st3 := st2.putNat 19 (ordX pval)
  have ha4 : Runs prog k v target 1 st3
      { st3 with pc := st3.pc + 1, result := Function.update st3.result idx (ordX pval) } := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := bi + 3) st3
      (by simp [st3, st2, st1, hst]; omega) (by omega) hi3
    simpa [execIns, st3, st2, st1] using h
  let st4 := { st3 with pc := st3.pc + 1, result := Function.update st3.result idx (ordX pval) }
  have hest3 : QuadEnv k B v target ordX ordY ry st3 :=
    ((hest.putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _
  have hest4 : QuadEnv k B v target ordX ordY ry st4 :=
    ⟨⟨⟨⟨hest3.hk, hest3.hn, hest3.h0, hest3.h1, hest3.h4, hest3.h5, hest3.hf0, hest3.htx, hest3.hty, hest3.htz⟩,
      hest3.hbx, hest3.hby, hest3.hbr, hest3.hbo, hest3.hkp1, hest3.hbb⟩,
      hest3.hB, hest3.hB1, hest3.hBk, hest3.hBsqrt⟩,
      hest3.hpermX, hest3.hmonoX, hest3.hpermY, hest3.hmonoY, hest3.hry_inv,
      hest3.hox, hest3.hoy, hest3.hroff, hest3.hbest⟩
  refine ⟨st4, ((ha1.trans ha2).trans ha3).trans ha4,
    by simp [st4, st3, st2, st1, hst]; omega, hest4, by simp [st4, st3, st2, st1], ?_⟩
  intro r hr1 hr2
  simp only [st4, st3, st2, st1]
  rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]

lemma run_quad_body (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ)
    (p0 p1 p2 p3 : ℕ) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h3k : p3 < k)
    {s : State} (hpc : s.pc = 183) (henv : QuadEnv k B v target ordX ordY ry s)
    (hp0 : s.natReg 22 = p0) (hp1 : s.natReg 23 = p1)
    (hp2 : s.natReg 24 = p2) (hp3 : s.natReg 25 = p3) :
    ∃ t ≤ 40 * B + 100, ∃ s', Runs prog k v target t s s' ∧
      ((s'.pc = 297 ∧ Valid k 5 v target (fun i => s'.result i.val)) ∨
       (s'.pc = 289 ∧ QuadEnv k B v target ordX ordY ry s' ∧
        s'.natReg 22 = p0 ∧ s'.natReg 23 = p1 ∧ s'.natReg 24 = p2 ∧ s'.natReg 25 = p3 ∧
        ∀ p4 < k, p3 < p4 → ¬ QuintOK v target ordX p0 p1 p2 p3 p4)) := by
  have h1 : Runs prog k v target 1 s (s.putReal 7 (target 0)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 8) s hpc
      (by rw [len_quad]; omega) (ins := .realSub 7 1 0) rfl
    simpa [execIns, henv.htx, henv.hf0] using h
  let s1 := s.putReal 7 (target 0)
  have h2 : Runs prog k v target 1 s1 (s1.putReal 8 (target 1)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 9) s1
      (by simp [s1, hpc]) (by rw [len_quad]; omega) (ins := .realSub 8 2 0) rfl
    simpa [execIns, s1, henv.hty, henv.hf0] using h
  let s2 := s1.putReal 8 (target 1)
  have h3 : Runs prog k v target 1 s2 (s2.putReal 9 (target 2)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 10) s2
      (by simp [s2, s1, hpc]) (by rw [len_quad]; omega) (ins := .realSub 9 3 0) rfl
    simpa [execIns, s2, s1, henv.htz, henv.hf0] using h
  let s3 := s2.putReal 9 (target 2)
  have henv3 : QuadEnv k B v target ordX ordY ry s3 :=
    ((henv.putReal_ge (by omega) _).putReal_ge (by omega) _).putReal_ge (by omega) _
  rcases run_sub_vec (base_i := 11) (reg_p := 22) (p := p0) (qx := target 0) (qy := target 1) (qz := target 2) (by omega) (by simp [s3, s2, s1, hp0])
    (by simp [s3, s2, s1, hpc]) henv3 (by simp only [s3, s2, s1]; rw [putReal_realReg_ne _ _ (by omega), putReal_realReg_ne _ _ (by omega), putReal_realReg_self]) (by simp only [s3, s2]; rw [putReal_realReg_ne _ _ (by omega), putReal_realReg_self]) (by simp [s3])
    rfl rfl rfl rfl rfl rfl rfl rfl (by rw [len_quad]; omega) with
    ⟨s4, hs4, hpc4, henv4, hqx4, hqy4, hqz4, hpres4⟩
  rcases run_sub_vec (base_i := 19) (reg_p := 23) (p := p1) (by omega)
    (by rw [hpres4 _ (by omega) (by omega)]; simp [s3, s2, s1, hp1])
    hpc4 henv4 hqx4 hqy4 hqz4 rfl rfl rfl rfl rfl rfl rfl rfl (by rw [len_quad]; omega) with
    ⟨s5, hs5, hpc5, henv5, hqx5, hqy5, hqz5, hpres5⟩
  rcases run_sub_vec (base_i := 27) (reg_p := 24) (p := p2) (by omega)
    (by rw [hpres5 _ (by omega) (by omega), hpres4 _ (by omega) (by omega)]; simp [s3, s2, s1, hp2])
    hpc5 henv5 hqx5 hqy5 hqz5 rfl rfl rfl rfl rfl rfl rfl rfl (by rw [len_quad]; omega) with
    ⟨s6, hs6, hpc6, henv6, hqx6, hqy6, hqz6, hpres6⟩
  rcases run_sub_vec (base_i := 35) (reg_p := 25) (p := p3) h3k
    (by rw [hpres6 _ (by omega) (by omega), hpres5 _ (by omega) (by omega), hpres4 _ (by omega) (by omega)]; simp [s3, s2, s1, hp3])
    hpc6 henv6 hqx6 hqy6 hqz6 rfl rfl rfl rfl rfl rfl rfl rfl (by rw [len_quad]; omega) with
    ⟨s7, hs7, hpc7, henv7, hqx7, hqy7, hqz7, hpres7⟩
  have hpre7 := (((((h1.trans h2).trans h3).trans hs4).trans hs5).trans hs6).trans hs7
  have hpres_p7 : ∀ r, 22 ≤ r → r ≤ 25 → s7.natReg r = s.natReg r := fun r hr1 hr2 => by
    rw [hpres7 r hr1 hr2, hpres6 r hr1 hr2, hpres5 r hr1 hr2, hpres4 r hr1 hr2]; simp [s3, s2, s1]
  let qx := target 0 - v (ordX p0) 0 - v (ordX p1) 0 - v (ordX p2) 0 - v (ordX p3) 0
  let qy := target 1 - v (ordX p0) 1 - v (ordX p1) 1 - v (ordX p2) 1 - v (ordX p3) 1
  let qz := target 2 - v (ordX p0) 2 - v (ordX p1) 2 - v (ordX p2) 2 - v (ordX p3) 2
  rcases run_bsx k B v target ordX ordY ry qx hpc7 henv7 hqx7 with
    ⟨tx, htx, a, s8, hbsx, hpc8, henv8, hra8, hak, hax, hpres8, hqy8, hqz8⟩
  -- Clamp a' = max a (p3 + 1)
  have hcl1 : Runs prog k v target 1 s8 (s8.putNat 18 (p3 + 1)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 60) s8 hpc8
      (by rw [len_quad]; omega) (ins := .natAdd 18 25 3) rfl
    have hrp3 : s8.natReg 25 = p3 := by rw [hpres8 _ (by omega) (by omega), hpres_p7 _ (by omega) (by omega), hp3]
    simpa [execIns, hrp3, henv8.h1] using h
  let s9 := s8.putNat 18 (p3 + 1)
  have hclamp : ∃ tc ≤ 2, ∃ s10, Runs prog k v target tc s9 s10 ∧ s10.pc = 238 ∧
      QuadEnv k B v target ordX ordY ry s10 ∧ s10.natReg 26 = max a (p3 + 1) ∧
      (∀ r, 22 ≤ r → r ≤ 25 → s10.natReg r = s.natReg r) ∧
      s10.realReg 8 = qy ∧ s10.realReg 9 = qz := by
    by_cases hale : a ≤ p3 + 1
    · have hc2 : Runs prog k v target 1 s9 { s9 with pc := 237 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 61) s9
          (by simp [s9, hpc8]) (by rw [len_quad]; omega)
          (ins := .ifNatLE 26 18 237 238) rfl
        simpa [execIns, s9, hra8, hale] using h
      let s9' := { s9 with pc := 237 }
      have hc3 : Runs prog k v target 1 s9' (s9'.putNat 26 (p3 + 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 62) s9' rfl
          (by rw [len_quad]; omega) (ins := .natAdd 26 18 2) rfl
        simpa [execIns, s9', s9, henv8.h0] using h
      let s10 := s9'.putNat 26 (p3 + 1)
      refine ⟨2, le_rfl, s10, hc2.trans hc3, by simp [s10, s9'],
        (((henv8.putNat_mid (by omega) (by omega) _).with_pc _).putNat_mid (by omega) (by omega) _),
        by simp [s10, max_eq_right hale], ?_,
        by simpa [s10, s9', s9, hqy7] using hqy8, by simpa [s10, s9', s9, hqz7] using hqz8⟩
      intro r hr1 hr2
      simp only [s10, s9', s9]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), hpres8 r hr1 hr2, hpres_p7 r hr1 hr2]
    · have hc2 : Runs prog k v target 1 s9 { s9 with pc := 238 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 61) s9
          (by simp [s9, hpc8]) (by rw [len_quad]; omega)
          (ins := .ifNatLE 26 18 237 238) rfl
        simpa [execIns, s9, hra8, hale] using h
      let s10 := { s9 with pc := 238 }
      refine ⟨1, by omega, s10, hc2, rfl, (henv8.putNat_mid (by omega) (by omega) _).with_pc _,
        by simp [s10, s9, hra8, max_eq_left (le_of_not_ge hale)], ?_,
        by simpa [s10, s9, hqy7] using hqy8, by simpa [s10, s9, hqz7] using hqz8⟩
      intro r hr1 hr2
      simp only [s10, s9]
      rw [putNat_natReg_ne _ _ (by omega), hpres8 r hr1 hr2, hpres_p7 r hr1 hr2]
  rcases hclamp with ⟨tc, htc, s10, hcl_run, hpc10, henv10, hra10, hpres10, hqy10, hqz10⟩
  let a' := max a (p3 + 1)
  have ha'k : a' ≤ k := by omega
  rcases run_bsy k B v target ordX ordY ry qy hpc10 henv10 hqy10 with
    ⟨ty, hty, b, s11, hbsy, hpc11, henv11, hrb11, hbk, hby, hpres11, hqz11⟩
  have hpre11 := (((hpre7.trans hbsx).trans hcl1).trans hcl_run).trans hbsy
  have hpres_p11 : ∀ r, 22 ≤ r → r ≤ 25 → s11.natReg r = s.natReg r := fun r hr1 hr2 =>
    (hpres11 r hr1 (by omega)).trans (hpres10 r hr1 hr2)
  have hra11 : s11.natReg 26 = a' := (hpres11 26 (by omega) (by omega)).trans hra10
  have hqz11' : s11.realReg 9 = qz := hqz11.trans hqz10
  -- Lookup best[a'][b]
  have hl1 : Runs prog k v target 1 s11 (s11.putNat 18 (50 + 3 * k + a')) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 84) s11 hpc11
      (by rw [len_quad]; omega) (ins := .natAdd 18 9 26) rfl
    simpa [execIns, henv11.hbo, hra11] using h
  let s12 := s11.putNat 18 (50 + 3 * k + a')
  have hl2 : Runs prog k v target 1 s12 (s12.putNat 19 (50 + 4 * k + 1 + a' * (k + 1))) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 85) s12
      (by simp [s12, hpc11]) (by rw [len_quad]; omega) (ins := .natLoad 19 18) rfl
    have ht1 : s12.natReg 18 = 50 + 3 * k + a' := by simp [s12]
    have hval : s12.natReg (50 + 3 * k + a') = 50 + 4 * k + 1 + a' * (k + 1) := by
      simp only [s12]; rw [putNat_natReg_ne _ _ (by omega)]; exact henv11.hroff a' ha'k
    simpa [execIns, ht1, hval] using h
  let s13 := s12.putNat 19 (50 + 4 * k + 1 + a' * (k + 1))
  have hl3 : Runs prog k v target 1 s13 (s13.putNat 19 (50 + 4 * k + 1 + a' * (k + 1) + b)) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 86) s13
      (by simp [s13, s12, hpc11]) (by rw [len_quad]; omega) (ins := .natAdd 19 19 27) rfl
    simpa [execIns, s13, s12, hrb11] using h
  let s14 := s13.putNat 19 (50 + 4 * k + 1 + a' * (k + 1) + b)
  let best := s11.natReg (50 + 4 * k + 1 + a' * (k + 1) + b)
  have hbest_spec : IsBest k v ordX ry a' b best := henv11.hbest a' b ha'k hbk
  have hl4 : Runs prog k v target 1 s14 (s14.putNat 28 best) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 87) s14
      (by simp [s14, s13, s12, hpc11]) (by rw [len_quad]; omega) (ins := .natLoad 28 19) rfl
    have ht2 : s14.natReg 19 = 50 + 4 * k + 1 + a' * (k + 1) + b := by simp [s14]
    have hval : s14.natReg (50 + 4 * k + 1 + a' * (k + 1) + b) = best := by
      simp only [s14, s13, s12]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    simpa [execIns, ht2, hval] using h
  let s15 := s14.putNat 28 best
  have hpre15 := (((hpre11.trans hl1).trans hl2).trans hl3).trans hl4
  have henv15 : QuadEnv k B v target ordX ordY ry s15 :=
    (((henv11.putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _
  have hpres_p15 : ∀ r, 22 ≤ r → r ≤ 25 → s15.natReg r = s.natReg r := fun r hr1 hr2 => by
    simp only [s15, s14, s13, s12]
    rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega),
      putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
    exact hpres_p11 r hr1 hr2
  by_cases hbk_ge : k ≤ best
  · -- Empty: jump to 289
    have hl5 : Runs prog k v target 1 s15 { s15 with pc := 289 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 88) s15
        (by simp [s15, s14, s13, s12, hpc11]) (by rw [len_quad]; omega)
        (ins := .ifNatLE 0 28 289 264) rfl
      have hrb : s15.natReg 28 = best := by simp [s15]
      simpa [execIns, henv15.hk, hrb, hbk_ge] using h
    refine ⟨35 + tx + 1 + tc + ty + 5, by omega, _, hpre15.trans hl5, Or.inr ⟨rfl, henv15.with_pc _,
      by simpa [hp0] using hpres_p15 22 (by omega) (by omega),
      by simpa [hp1] using hpres_p15 23 (by omega) (by omega),
      by simpa [hp2] using hpres_p15 24 (by omega) (by omega),
      by simpa [hp3] using hpres_p15 25 (by omega) (by omega), ?_⟩⟩
    intro p4 hp4 h34 hok
    have hx : qx ≤ v (ordX p4) 0 := by have := hok 0; dsimp only [qx]; linarith
    have hy : qy ≤ v (ordX p4) 1 := by have := hok 1; dsimp only [qy]; linarith
    have hap4 : a' ≤ p4 := by have := (hax p4 hp4).mp hx; omega
    have hbp4 : b ≤ ry p4 := (hby p4 hp4).mp hy
    exact hbest_spec.2 hbk_ge p4 hp4 hap4 hbp4
  · -- best < k: check z
    have hbest_lt : best < k := by omega
    rcases hbest_spec.1 hbest_lt with ⟨ha'best, hbbest, hmaxz⟩
    have hl5 : Runs prog k v target 1 s15 { s15 with pc := 264 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 88) s15
        (by simp [s15, s14, s13, s12, hpc11]) (by rw [len_quad]; omega)
        (ins := .ifNatLE 0 28 289 264) rfl
      have hrb : s15.natReg 28 = best := by simp [s15]
      simpa [execIns, henv15.hk, hrb, hbk_ge] using h
    let s16 := { s15 with pc := 264 }
    have hl6 : Runs prog k v target 1 s16 (s16.putNat 18 (50 + best)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 89) s16 rfl
        (by rw [len_quad]; omega) (ins := .natAdd 18 6 28) rfl
      have hrb : s16.natReg 28 = best := by simp [s16, s15]
      have hbx : s16.natReg 6 = 50 := henv15.hbx
      simpa [execIns, hbx, hrb] using h
    let s17 := s16.putNat 18 (50 + best)
    have hl7 : Runs prog k v target 1 s17 (s17.putNat 19 (ordX best)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 90) s17 rfl
        (by rw [len_quad]; omega) (ins := .natLoad 19 18) rfl
      have ht1 : s17.natReg 18 = 50 + best := by simp [s17]
      have hval : s17.natReg (50 + best) = ordX best := by
        simp only [s17, s16]; rw [putNat_natReg_ne _ _ (by omega)]; exact henv15.hox best hbest_lt
      simpa [execIns, ht1, hval] using h
    let s18 := s17.putNat 19 (ordX best)
    have hl8 : Runs prog k v target 1 s18 (s18.putReal 10 (v (ordX best) 2)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 91) s18 rfl
        (by rw [len_quad]; omega) (ins := .readPoint 10 19 2) rfl
      simpa [execIns, s18, henv15.hpermX.1 best hbest_lt] using h
    let s19 := s18.putReal 10 (v (ordX best) 2)
    have hpre19 := (((hpre15.trans hl5).trans hl6).trans hl7).trans hl8
    have henv19 : QuadEnv k B v target ordX ordY ry s19 :=
      (((henv15.with_pc _).putNat_mid (by omega) (by omega) _).putNat_mid (by omega) (by omega) _).putReal_ge (by omega) _
    have hpres_p19 : ∀ r, 22 ≤ r → r ≤ 25 → s19.natReg r = s.natReg r := fun r hr1 hr2 => by
      simp only [s19, s18, s17, s16, putReal_natReg]
      rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega)]
      exact hpres_p15 r hr1 hr2
    have hqz19 : s19.realReg 9 = qz := by
      simp only [s19, s18, s17, s16, s15, s14, s13, s12, putNat_realReg]
      rw [putReal_realReg_ne _ _ (by omega)]; exact hqz11'
    by_cases hzle : qz ≤ v (ordX best) 2
    · -- Found! Output 5 indices and jump to 297
      have hl9 : Runs prog k v target 1 s19 { s19 with pc := 268 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 92) s19 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 9 10 268 289) rfl
        have hv1 : s19.realReg 10 = v (ordX best) 2 := by simp [s19]
        simpa [execIns, hqz19, hv1, hzle] using h
      let s20 := { s19 with pc := 268 }
      have hbest20 : s20.natReg 28 = best := by
        simp only [s20, s19, s18, s17, s16, s15, putReal_natReg]
        rw [putNat_natReg_ne _ _ (by omega), putNat_natReg_ne _ _ (by omega), putNat_natReg_self]
      rcases run_out_one (bi := 93) (idx := 0) (reg := 22) (pval := p0) (by omega) rfl (henv19.with_pc _)
        (by simpa [s20, hp0] using hpres_p19 22 (by omega) (by omega)) (by omega) (by rw [len_quad]; omega)
        rfl rfl rfl rfl with ⟨s21, ho0, hpc21, henv21, hres21, hpr21⟩
      rcases run_out_one (bi := 97) (idx := 1) (reg := 23) (pval := p1) (by omega) hpc21 henv21
        (by rw [hpr21 _ (by omega) (by omega)]; simpa [s20, hp1] using hpres_p19 23 (by omega) (by omega))
        (by omega) (by rw [len_quad]; omega) rfl rfl rfl rfl with ⟨s22, ho1, hpc22, henv22, hres22, hpr22⟩
      rcases run_out_one (bi := 101) (idx := 2) (reg := 24) (pval := p2) (by omega) hpc22 henv22
        (by rw [hpr22 _ (by omega) (by omega), hpr21 _ (by omega) (by omega)]; simpa [s20, hp2] using hpres_p19 24 (by omega) (by omega))
        (by omega) (by rw [len_quad]; omega) rfl rfl rfl rfl with ⟨s23, ho2, hpc23, henv23, hres23, hpr23⟩
      rcases run_out_one (bi := 105) (idx := 3) (reg := 25) (pval := p3) (by omega) hpc23 henv23
        (by rw [hpr23 _ (by omega) (by omega), hpr22 _ (by omega) (by omega), hpr21 _ (by omega) (by omega)]; simpa [s20, hp3] using hpres_p19 25 (by omega) (by omega))
        h3k (by rw [len_quad]; omega) rfl rfl rfl rfl with ⟨s24, ho3, hpc24, henv24, hres24, hpr24⟩
      rcases run_out_one (bi := 109) (idx := 4) (reg := 28) (pval := best) (by omega) hpc24 henv24
        (by rw [hpr24 _ (by omega) (by omega), hpr23 _ (by omega) (by omega), hpr22 _ (by omega) (by omega), hpr21 _ (by omega) (by omega), hbest20])
        hbest_lt (by rw [len_quad]; omega) rfl rfl rfl rfl with ⟨s25, ho4, hpc25, henv25, hres25, _⟩
      have hjmp : Runs prog k v target 1 s25 { s25 with pc := 297 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 113) s25 hpc25
          (by rw [len_quad]; omega) (ins := .jump 297) rfl
        simpa [execIns] using h
      let s26 := { s25 with pc := 297 }
      have hres_val : s26.result 0 = ordX p0 ∧ s26.result 1 = ordX p1 ∧ s26.result 2 = ordX p2 ∧
          s26.result 3 = ordX p3 ∧ s26.result 4 = ordX best := by
        simp [s26, hres25, hres24, hres23, hres22, hres21]
      have hvalid : Valid k 5 v target (fun i => s26.result i.val) := by
        have hlt_best : p3 < best := by omega
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
          all_goals (
            simp only [hres_val.1, hres_val.2.1, hres_val.2.2.1, hres_val.2.2.2.1, hres_val.2.2.2.2] at hij
            have heq := henv.hpermX.2 _ (by omega) _ (by omega) hij
            omega)
        · intro i
          fin_cases i <;> simp [hres_val.1, hres_val.2.1, hres_val.2.2.1, hres_val.2.2.2.1, hres_val.2.2.2.2]
          · exact henv.hpermX.1 p0 (by omega)
          · exact henv.hpermX.1 p1 (by omega)
          · exact henv.hpermX.1 p2 (by omega)
          · exact henv.hpermX.1 p3 h3k
          · exact henv.hpermX.1 best hbest_lt
        · intro c
          rw [Fin.sum_univ_five]
          have hv0 : s26.result (0 : Fin 5).val = ordX p0 := hres_val.1
          have hv1 : s26.result (1 : Fin 5).val = ordX p1 := hres_val.2.1
          have hv2 : s26.result (2 : Fin 5).val = ordX p2 := hres_val.2.2.1
          have hv3 : s26.result (3 : Fin 5).val = ordX p3 := hres_val.2.2.2.1
          have hv4 : s26.result (4 : Fin 5).val = ordX best := hres_val.2.2.2.2
          dsimp only; rw [hv0, hv1, hv2, hv3, hv4]
          fin_cases c
          · have hx : qx ≤ v (ordX best) 0 := (hax best hbest_lt).mpr (by omega)
            dsimp only [qx] at hx
            change target 0 ≤ v (ordX p0) 0 + v (ordX p1) 0 + v (ordX p2) 0 + v (ordX p3) 0 + v (ordX best) 0
            linarith
          · have hy : qy ≤ v (ordX best) 1 := (hby best hbest_lt).mpr hbbest
            dsimp only [qy] at hy
            change target 1 ≤ v (ordX p0) 1 + v (ordX p1) 1 + v (ordX p2) 1 + v (ordX p3) 1 + v (ordX best) 1
            linarith
          · dsimp only [qz] at hzle
            change target 2 ≤ v (ordX p0) 2 + v (ordX p1) 2 + v (ordX p2) 2 + v (ordX p3) 2 + v (ordX best) 2
            linarith
      exact ⟨35 + tx + 1 + tc + ty + 9 + 21, by omega, s26,
        ((((((hpre19.trans hl9).trans ho0).trans ho1).trans ho2).trans ho3).trans ho4).trans hjmp,
        Or.inl ⟨rfl, hvalid⟩⟩
    · -- Failed z check: jump to 289
      have hl9 : Runs prog k v target 1 s19 { s19 with pc := 289 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 92) s19 rfl
          (by rw [len_quad]; omega) (ins := .ifRealLE 9 10 268 289) rfl
        have hv1 : s19.realReg 10 = v (ordX best) 2 := by simp [s19]
        simpa [execIns, hqz19, hv1, hzle] using h
      refine ⟨35 + tx + 1 + tc + ty + 9, by omega, _, hpre19.trans hl9, Or.inr ⟨rfl, henv19.with_pc _,
        by simpa [hp0] using hpres_p19 22 (by omega) (by omega),
        by simpa [hp1] using hpres_p19 23 (by omega) (by omega),
        by simpa [hp2] using hpres_p19 24 (by omega) (by omega),
        by simpa [hp3] using hpres_p19 25 (by omega) (by omega), ?_⟩⟩
      intro p4 hp4 h34 hok
      have hok0 := hok 0
      have hok1 := hok 1
      have hok2 := hok 2
      have hx : qx ≤ v (ordX p4) 0 := by dsimp only [qx]; linarith [hok0]
      have hy : qy ≤ v (ordX p4) 1 := by dsimp only [qy]; linarith [hok1]
      have hz : qz ≤ v (ordX p4) 2 := by dsimp only [qz]; linarith [hok2]
      have hap4 : a' ≤ p4 := by have := (hax p4 hp4).mp hx; omega
      have hbp4 : b ≤ ry p4 := (hby p4 hp4).mp hy
      have hle_best : v (ordX p4) 2 ≤ v (ordX best) 2 := hmaxz p4 hp4 hap4 hbp4
      exact hzle (le_trans hz hle_best)


/-! #### 7.4 Nested Quadruple Loops (`182` .. `175`) -/

lemma run_loop_p3 (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ)
    (p0 p1 p2 : ℕ) (h01 : p0 < p1) (h12 : p1 < p2) :
    ∀ d (p3 : ℕ) (s : State), p2 < p3 → p3 + d = k → s.pc = 182 →
      QuadEnv k B v target ordX ordY ry s →
      s.natReg 22 = p0 → s.natReg 23 = p1 → s.natReg 24 = p2 → s.natReg 25 = p3 →
      ∃ t ≤ d * (40 * B + 105) + 1, ∃ s', Runs prog k v target t s s' ∧
        ((s'.pc = 297 ∧ Valid k 5 v target (fun i => s'.result i.val)) ∨
         (s'.pc = 291 ∧ QuadEnv k B v target ordX ordY ry s' ∧
          s'.natReg 22 = p0 ∧ s'.natReg 23 = p1 ∧ s'.natReg 24 = p2 ∧
          ∀ p3' p4, p3 ≤ p3' → p3' < p4 → p4 < k → ¬ QuintOK v target ordX p0 p1 p2 p3' p4)) := by
  intro d
  induction d with
  | zero =>
    intro p3 s _ hp3k hpc henv hp0 hp1 hp2 hp3
    have hge : k ≤ p3 := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 291 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 7) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 25 291 183) rfl
      simpa [execIns, henv.hk, hp3, hge] using h
    exact ⟨1, by omega, _, hstep, Or.inr ⟨rfl, henv.with_pc _, hp0, hp1, hp2, fun _ _ _ _ _ => by omega⟩⟩
  | succ d ih =>
    intro p3 s h23 hp3k hpc henv hp0 hp1 hp2 hp3
    have hlt : ¬ k ≤ p3 := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 183 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 7) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 25 291 183) rfl
      simpa [execIns, henv.hk, hp3, hlt] using h
    let s1 := { s with pc := 183 }
    rcases run_quad_body k B v target ordX ordY ry p0 p1 p2 p3 h01 h12 h23 (by omega)
      (s := s1) rfl (henv.with_pc 183) hp0 hp1 hp2 hp3 with ⟨tb, htb, s2, hbody, hres2⟩
    rcases hres2 with ⟨hpc2, hval2⟩ | ⟨hpc2, henv2, hp02, hp12, hp22, hp32, hno2⟩
    · refine ⟨1 + tb, ?_, s2, h1.trans hbody, Or.inl ⟨hpc2, hval2⟩⟩
      have hmul : (d + 1) * (40 * B + 105) = d * (40 * B + 105) + (40 * B + 105) := by ring
      omega
    · have h3 : Runs prog k v target 1 s2 (s2.putNat 25 (p3 + 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 114) s2 hpc2
          (by rw [len_quad]; omega) (ins := .natAdd 25 25 3) rfl
        simpa [execIns, hp32, henv2.h1] using h
      let s3 := s2.putNat 25 (p3 + 1)
      have h4 : Runs prog k v target 1 s3 { s3 with pc := 182 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 115) s3
          (by simp [s3, hpc2]) (by rw [len_quad]; omega) (ins := .jump 182) rfl
        simpa [execIns, s3] using h
      let s4 := { s3 with pc := 182 }
      rcases ih (p3 + 1) s4 (by omega) (by omega) rfl ((henv2.putNat_mid (by omega) (by omega) _).with_pc _)
        (by simp [s4, s3, hp02]) (by simp [s4, s3, hp12]) (by simp [s4, s3, hp22]) (by simp [s4, s3]) with
        ⟨tr, htr, s', hrest, hres'⟩
      have htb_bound : 1 + tb + 2 + tr ≤ (d + 1) * (40 * B + 105) + 1 := by
        have hmul : (d + 1) * (40 * B + 105) = d * (40 * B + 105) + (40 * B + 105) := by ring
        omega
      refine ⟨1 + tb + 2 + tr, htb_bound, s', (((h1.trans hbody).trans h3).trans h4).trans hrest, ?_⟩
      rcases hres' with hacc | ⟨hpc', henv', hp0', hp1', hp2', hno'⟩
      · exact Or.inl hacc
      · refine Or.inr ⟨hpc', henv', hp0', hp1', hp2', fun p3' p4 hp3' h34 hp4 => ?_⟩
        by_cases heq : p3' = p3
        · subst heq; exact hno2 p4 hp4 h34
        · exact hno' p3' p4 (by omega) h34 hp4

lemma run_loop_p2 (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ)
    (p0 p1 : ℕ) (h01 : p0 < p1) :
    ∀ d (p2 : ℕ) (s : State), p1 < p2 → p2 + d = k → s.pc = 180 →
      QuadEnv k B v target ordX ordY ry s →
      s.natReg 22 = p0 → s.natReg 23 = p1 → s.natReg 24 = p2 →
      ∃ t ≤ d * (k * (40 * B + 105) + 6) + 1, ∃ s', Runs prog k v target t s s' ∧
        ((s'.pc = 297 ∧ Valid k 5 v target (fun i => s'.result i.val)) ∨
         (s'.pc = 293 ∧ QuadEnv k B v target ordX ordY ry s' ∧
          s'.natReg 22 = p0 ∧ s'.natReg 23 = p1 ∧
          ∀ p2' p3 p4, p2 ≤ p2' → p2' < p3 → p3 < p4 → p4 < k → ¬ QuintOK v target ordX p0 p1 p2' p3 p4)) := by
  intro d
  induction d with
  | zero =>
    intro p2 s _ hp2k hpc henv hp0 hp1 hp2
    have hge : k ≤ p2 := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 293 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 5) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 24 293 181) rfl
      simpa [execIns, henv.hk, hp2, hge] using h
    exact ⟨1, by omega, _, hstep, Or.inr ⟨rfl, henv.with_pc _, hp0, hp1, fun _ _ _ _ _ _ _ => by omega⟩⟩
  | succ d ih =>
    intro p2 s h12 hp2k hpc henv hp0 hp1 hp2
    have hlt : ¬ k ≤ p2 := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 181 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 5) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 24 293 181) rfl
      simpa [execIns, henv.hk, hp2, hlt] using h
    let s1 := { s with pc := 181 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 25 (p2 + 1)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 6) s1 rfl
        (by rw [len_quad]; omega) (ins := .natAdd 25 24 3) rfl
      simpa [execIns, s1, hp2, henv.h1] using h
    let s2 := s1.putNat 25 (p2 + 1)
    rcases run_loop_p3 k B v target ordX ordY ry p0 p1 p2 h01 h12 (k - (p2 + 1)) (p2 + 1) s2
      (by omega) (by omega) (by simp [s2, s1]) ((henv.with_pc _).putNat_mid (by omega) (by omega) _)
      (by simp [s2, s1, hp0]) (by simp [s2, s1, hp1]) (by simp [s2, s1, hp2]) (by simp [s2]) with
      ⟨t3, ht3, s3, hloop3, hres3⟩
    have ht3_le : t3 ≤ k * (40 * B + 105) + 1 :=
      le_trans ht3 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    rcases hres3 with ⟨hpc3, hval3⟩ | ⟨hpc3, henv3, hp03, hp13, hp23, hno3⟩
    · refine ⟨2 + t3, ?_, s3, (h1.trans h2).trans hloop3, Or.inl ⟨hpc3, hval3⟩⟩
      have hmul : (d + 1) * (k * (40 * B + 105) + 6) = d * (k * (40 * B + 105) + 6) + (k * (40 * B + 105) + 6) := by ring
      omega
    · have h4 : Runs prog k v target 1 s3 (s3.putNat 24 (p2 + 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 116) s3 hpc3
          (by rw [len_quad]; omega) (ins := .natAdd 24 24 3) rfl
        simpa [execIns, hp23, henv3.h1] using h
      let s4 := s3.putNat 24 (p2 + 1)
      have h5 : Runs prog k v target 1 s4 { s4 with pc := 180 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 117) s4
          (by simp [s4, hpc3]) (by rw [len_quad]; omega) (ins := .jump 180) rfl
        simpa [execIns, s4] using h
      let s5 := { s4 with pc := 180 }
      rcases ih (p2 + 1) s5 (by omega) (by omega) rfl ((henv3.putNat_mid (by omega) (by omega) _).with_pc _)
        (by simp [s5, s4, hp03]) (by simp [s5, s4, hp13]) (by simp [s5, s4]) with
        ⟨tr, htr, s', hrest, hres'⟩
      have hbound : 2 + t3 + 2 + tr ≤ (d + 1) * (k * (40 * B + 105) + 6) + 1 := by
        have hmul : (d + 1) * (k * (40 * B + 105) + 6) = d * (k * (40 * B + 105) + 6) + (k * (40 * B + 105) + 6) := by ring
        omega
      refine ⟨2 + t3 + 2 + tr, hbound, s', ((((h1.trans h2).trans hloop3).trans h4).trans h5).trans hrest, ?_⟩
      rcases hres' with hacc | ⟨hpc', henv', hp0', hp1', hno'⟩
      · exact Or.inl hacc
      · refine Or.inr ⟨hpc', henv', hp0', hp1', fun p2' p3 p4 hp2' h23 h34 hp4 => ?_⟩
        by_cases heq : p2' = p2
        · subst heq; exact hno3 p3 p4 (by omega) h34 hp4
        · exact hno' p2' p3 p4 (by omega) h23 h34 hp4

lemma run_loop_p1 (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ)
    (p0 : ℕ) :
    ∀ d (p1 : ℕ) (s : State), p0 < p1 → p1 + d = k → s.pc = 178 →
      QuadEnv k B v target ordX ordY ry s →
      s.natReg 22 = p0 → s.natReg 23 = p1 →
      ∃ t ≤ d * (k * (k * (40 * B + 105) + 6) + 6) + 1, ∃ s', Runs prog k v target t s s' ∧
        ((s'.pc = 297 ∧ Valid k 5 v target (fun i => s'.result i.val)) ∨
         (s'.pc = 295 ∧ QuadEnv k B v target ordX ordY ry s' ∧
          s'.natReg 22 = p0 ∧
          ∀ p1' p2 p3 p4, p1 ≤ p1' → p1' < p2 → p2 < p3 → p3 < p4 → p4 < k →
            ¬ QuintOK v target ordX p0 p1' p2 p3 p4)) := by
  intro d
  induction d with
  | zero =>
    intro p1 s _ hp1k hpc henv hp0 hp1
    have hge : k ≤ p1 := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 295 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 23 295 179) rfl
      simpa [execIns, henv.hk, hp1, hge] using h
    exact ⟨1, by omega, _, hstep, Or.inr ⟨rfl, henv.with_pc _, hp0, fun _ _ _ _ _ _ _ _ _ => by omega⟩⟩
  | succ d ih =>
    intro p1 s h01 hp1k hpc henv hp0 hp1
    have hlt : ¬ k ≤ p1 := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 179 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 3) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 23 295 179) rfl
      simpa [execIns, henv.hk, hp1, hlt] using h
    let s1 := { s with pc := 179 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 24 (p1 + 1)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 4) s1 rfl
        (by rw [len_quad]; omega) (ins := .natAdd 24 23 3) rfl
      simpa [execIns, s1, hp1, henv.h1] using h
    let s2 := s1.putNat 24 (p1 + 1)
    rcases run_loop_p2 k B v target ordX ordY ry p0 p1 h01 (k - (p1 + 1)) (p1 + 1) s2
      (by omega) (by omega) (by simp [s2, s1]) ((henv.with_pc _).putNat_mid (by omega) (by omega) _)
      (by simp [s2, s1, hp0]) (by simp [s2, s1, hp1]) (by simp [s2]) with
      ⟨t2, ht2, s3, hloop2, hres2⟩
    have ht2_le : t2 ≤ k * (k * (40 * B + 105) + 6) + 1 :=
      le_trans ht2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    rcases hres2 with ⟨hpc3, hval3⟩ | ⟨hpc3, henv3, hp03, hp13, hno2⟩
    · refine ⟨2 + t2, ?_, s3, (h1.trans h2).trans hloop2, Or.inl ⟨hpc3, hval3⟩⟩
      have hmul : (d + 1) * (k * (k * (40 * B + 105) + 6) + 6) =
          d * (k * (k * (40 * B + 105) + 6) + 6) + (k * (k * (40 * B + 105) + 6) + 6) := by ring
      omega
    · have h4 : Runs prog k v target 1 s3 (s3.putNat 23 (p1 + 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 118) s3 hpc3
          (by rw [len_quad]; omega) (ins := .natAdd 23 23 3) rfl
        simpa [execIns, hp13, henv3.h1] using h
      let s4 := s3.putNat 23 (p1 + 1)
      have h5 : Runs prog k v target 1 s4 { s4 with pc := 178 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 119) s4
          (by simp [s4, hpc3]) (by rw [len_quad]; omega) (ins := .jump 178) rfl
        simpa [execIns, s4] using h
      let s5 := { s4 with pc := 178 }
      rcases ih (p1 + 1) s5 (by omega) (by omega) rfl ((henv3.putNat_mid (by omega) (by omega) _).with_pc _)
        (by simp [s5, s4, hp03]) (by simp [s5, s4]) with
        ⟨tr, htr, s', hrest, hres'⟩
      have hbound : 2 + t2 + 2 + tr ≤ (d + 1) * (k * (k * (40 * B + 105) + 6) + 6) + 1 := by
        have hmul : (d + 1) * (k * (k * (40 * B + 105) + 6) + 6) =
            d * (k * (k * (40 * B + 105) + 6) + 6) + (k * (k * (40 * B + 105) + 6) + 6) := by ring
        omega
      refine ⟨2 + t2 + 2 + tr, hbound, s', ((((h1.trans h2).trans hloop2).trans h4).trans h5).trans hrest, ?_⟩
      rcases hres' with hacc | ⟨hpc', henv', hp0', hno'⟩
      · exact Or.inl hacc
      · refine Or.inr ⟨hpc', henv', hp0', fun p1' p2 p3 p4 hp1' h12 h23 h34 hp4 => ?_⟩
        by_cases heq : p1' = p1
        · subst heq; exact hno2 p2 p3 p4 (by omega) h23 h34 hp4
        · exact hno' p1' p2 p3 p4 (by omega) h12 h23 h34 hp4

lemma run_loop_p0 (k B : ℕ) (v : ℕ → Vector) (target : Vector) (ordX ordY ry : ℕ → ℕ) :
    ∀ d (p0 : ℕ) (s : State), p0 + d = k → s.pc = 176 →
      QuadEnv k B v target ordX ordY ry s → s.natReg 22 = p0 →
      ∃ t ≤ d * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) + 1, ∃ s',
        Runs prog k v target t s s' ∧
        ((s'.pc = 297 ∧ Valid k 5 v target (fun i => s'.result i.val)) ∨
         (s'.pc = 298 ∧
          ∀ p0' p1 p2 p3 p4, p0 ≤ p0' → p0' < p1 → p1 < p2 → p2 < p3 → p3 < p4 → p4 < k →
            ¬ QuintOK v target ordX p0' p1 p2 p3 p4)) := by
  intro d
  induction d with
  | zero =>
    intro p0 s hp0k hpc henv hp0
    have hge : k ≤ p0 := by omega
    have hstep : Runs prog k v target 1 s { s with pc := 298 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 22 298 177) rfl
      simpa [execIns, henv.hk, hp0, hge] using h
    exact ⟨1, by omega, _, hstep, Or.inr ⟨rfl, fun _ _ _ _ _ _ _ _ _ _ _ => by omega⟩⟩
  | succ d ih =>
    intro p0 s hp0k hpc henv hp0
    have hlt : ¬ k ≤ p0 := by omega
    have h1 : Runs prog k v target 1 s { s with pc := 177 } := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 1) s hpc
        (by rw [len_quad]; omega) (ins := .ifNatLE 0 22 298 177) rfl
      simpa [execIns, henv.hk, hp0, hlt] using h
    let s1 := { s with pc := 177 }
    have h2 : Runs prog k v target 1 s1 (s1.putNat 23 (p0 + 1)) := by
      have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 2) s1 rfl
        (by rw [len_quad]; omega) (ins := .natAdd 23 22 3) rfl
      simpa [execIns, s1, hp0, henv.h1] using h
    let s2 := s1.putNat 23 (p0 + 1)
    rcases run_loop_p1 k B v target ordX ordY ry p0 (k - (p0 + 1)) (p0 + 1) s2
      (by omega) (by omega) (by simp [s2, s1]) ((henv.with_pc _).putNat_mid (by omega) (by omega) _)
      (by simp [s2, s1, hp0]) (by simp [s2]) with
      ⟨t1, ht1, s3, hloop1, hres1⟩
    have ht1_le : t1 ≤ k * (k * (k * (40 * B + 105) + 6) + 6) + 1 :=
      le_trans ht1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    rcases hres1 with ⟨hpc3, hval3⟩ | ⟨hpc3, henv3, hp03, hno1⟩
    · refine ⟨2 + t1, ?_, s3, (h1.trans h2).trans hloop1, Or.inl ⟨hpc3, hval3⟩⟩
      have hmul : (d + 1) * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) =
          d * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) + (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) := by ring
      omega
    · have h4 : Runs prog k v target 1 s3 (s3.putNat 22 (p0 + 1)) := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 120) s3 hpc3
          (by rw [len_quad]; omega) (ins := .natAdd 22 22 3) rfl
        simpa [execIns, hp03, henv3.h1] using h
      let s4 := s3.putNat 22 (p0 + 1)
      have h5 : Runs prog k v target 1 s4 { s4 with pc := 176 } := by
        have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 121) s4
          (by simp [s4, hpc3]) (by rw [len_quad]; omega) (ins := .jump 176) rfl
        simpa [execIns, s4] using h
      let s5 := { s4 with pc := 176 }
      rcases ih (p0 + 1) s5 (by omega) rfl ((henv3.putNat_mid (by omega) (by omega) _).with_pc _)
        (by simp [s5, s4]) with ⟨tr, htr, s', hrest, hres'⟩
      have hbound : 2 + t1 + 2 + tr ≤ (d + 1) * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) + 1 := by
        have hmul : (d + 1) * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) =
            d * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) + (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) := by ring
        omega
      refine ⟨2 + t1 + 2 + tr, hbound, s', ((((h1.trans h2).trans hloop1).trans h4).trans h5).trans hrest, ?_⟩
      rcases hres' with hacc | ⟨hpc', hno'⟩
      · exact Or.inl hacc
      · refine Or.inr ⟨hpc', fun p0' p1 p2 p3 p4 hp0' h01 h12 h23 h34 hp4 => ?_⟩
        by_cases heq : p0' = p0
        · subst heq; exact hno1 p1 p2 p3 p4 (by omega) h12 h23 h34 hp4
        · exact hno' p0' p1 p2 p3 p4 (by omega) h01 h12 h23 h34 hp4

lemma no_valid_of_no_quint {k : ℕ} {v : ℕ → Vector} {target : Vector} {ordX : ℕ → ℕ}
    (hpermX : IsPermOn k ordX)
    (hno : ∀ p0 p1 p2 p3 p4, p0 < p1 → p1 < p2 → p2 < p3 → p3 < p4 → p4 < k →
      ¬ QuintOK v target ordX p0 p1 p2 p3 p4) :
    ¬ ∃ f, Valid k 5 v target f := by
  rintro ⟨f, hinj, hlt, hsum⟩
  have hpre : ∀ i : Fin 5, ∃ p < k, ordX p = f i := fun i => isPermOn_surj hpermX (f i) (hlt i)
  choose g hglt hgeq using hpre
  have hginj : Function.Injective g := by
    intro a b hab
    exact hinj (by rw [← hgeq a, ← hgeq b, hab])
  let S : Finset ℕ := Finset.univ.image g
  have hcard : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
  let e : Fin 5 ↪o ℕ := S.orderEmbOfFin hcard
  have helt : ∀ i : Fin 5, e i < k := by
    intro i
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard i) with ⟨j, _, hj⟩
    rw [← hj]; exact hglt j
  refine hno (e 0) (e 1) (e 2) (e 3) (e 4)
    (e.strictMono (by decide)) (e.strictMono (by decide))
    (e.strictMono (by decide)) (e.strictMono (by decide)) (helt 4) ?_
  intro c
  have hsum_eq : ∑ i : Fin 5, v (ordX (e i)) c = ∑ i : Fin 5, v (f i) c := by
    have h1 : ∑ i : Fin 5, v (ordX (e i)) c = ∑ x ∈ S, v (ordX x) c := by
      rw [← Finset.sum_image (f := fun x => v (ordX x) c) (g := fun i : Fin 5 => e i)
        (fun a _ b _ hab => e.injective hab)]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hcard i
      · intro hx
        have hr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S hcard]; exact hx
        exact hr
    have h2 : ∑ x ∈ S, v (ordX x) c = ∑ i : Fin 5, v (ordX (g i)) c :=
      Finset.sum_image (fun a _ b _ hab => hginj hab)
    rw [h1, h2]
    exact Finset.sum_congr rfl fun i _ => by rw [hgeq i]
  have hle := hsum c
  rw [← hsum_eq, Fin.sum_univ_five] at hle
  linarith

/-! ### 8. Complete Fast Path (`n = 5, k ≥ 5`) & Final Main Theorem -/

lemma n5_time_bound (k B t1 t2 t3 t4 t5 t6 : ℕ) (hk : 5 ≤ k) (hB : B ≤ Nat.sqrt k + 1)
    (ht1 : t1 ≤ 7 * k + 6 * Nat.sqrt k + 16)
    (ht2 : t2 ≤ k * (14 * k + 6) + 2)
    (ht3 : t3 ≤ k * (18 * k + 6) + 2)
    (ht4 : t4 ≤ 13 * k + 12)
    (ht5 : t5 ≤ k * (14 * (k + 1) + 12) + 5 * (k + 1) + 6)
    (ht6 : t6 ≤ k * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) + 1) :
    t1 + t2 + t3 + t4 + t5 + 1 + t6 ≤ 180 * (k + 1) ^ 4 * (Nat.sqrt k + 2) := by
  set S := Nat.sqrt k + 2
  set K := k + 1
  set U := K ^ 4 * S
  have hS2 : 2 ≤ S := by omega
  have hK6 : 6 ≤ K := by omega
  have hKsq : K ^ 2 = K * K := sq K
  have hK4 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hK4_1 : 1 ≤ K ^ 4 := Nat.one_le_pow 4 K (by omega)
  have ht2' : t2 ≤ 15 * K ^ 2 := by
    have h : k * (14 * k + 6) ≤ K * (14 * K) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : K * (14 * K) = 14 * K ^ 2 := by ring
    have h3 : 2 ≤ K ^ 2 := by nlinarith
    omega
  have ht3' : t3 ≤ 19 * K ^ 2 := by
    have h : k * (18 * k + 6) ≤ K * (18 * K) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : K * (18 * K) = 18 * K ^ 2 := by ring
    have h3 : 2 ≤ K ^ 2 := by nlinarith
    omega
  have ht5' : t5 ≤ 17 * K ^ 2 := by
    have h : k * (14 * K + 12) ≤ K * (16 * K) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : K * (16 * K) = 16 * K ^ 2 := by ring
    have h3 : 5 * K + 6 ≤ K ^ 2 := by nlinarith
    omega
  have ht14 : t1 + t4 + 1 ≤ 6 * K ^ 2 + 6 * S := by
    have h3 : 20 * K + 29 ≤ 6 * K ^ 2 := by nlinarith
    omega
  have hprep : t1 + t2 + t3 + t4 + t5 + 1 ≤ 57 * K ^ 2 + 6 * S := by omega
  have h0 : 40 * B + 105 ≤ 105 * S := by omega
  have h1 : k * (40 * B + 105) + 6 ≤ 106 * K * S := by
    have ha : k * (40 * B + 105) ≤ K * (105 * S) := Nat.mul_le_mul (by omega) h0
    have hb : 6 ≤ K * S := by have := Nat.mul_le_mul hK6 hS2; omega
    have hc : K * (105 * S) + K * S = 106 * K * S := by ring
    omega
  have h2 : k * (k * (40 * B + 105) + 6) + 6 ≤ 107 * K ^ 2 * S := by
    have ha : k * (k * (40 * B + 105) + 6) ≤ K * (106 * K * S) := Nat.mul_le_mul (by omega) h1
    have hb : 6 ≤ K ^ 2 * S := by
      have := Nat.mul_le_mul (by nlinarith : 6 ≤ K ^ 2) hS2; omega
    have hc : K * (106 * K * S) + K ^ 2 * S = 107 * K ^ 2 * S := by ring
    omega
  have h3 : k * (k * (k * (40 * B + 105) + 6) + 6) + 6 ≤ 108 * K ^ 3 * S := by
    have ha : k * (k * (k * (40 * B + 105) + 6) + 6) ≤ K * (107 * K ^ 2 * S) := Nat.mul_le_mul (by omega) h2
    have hK3 : 6 ≤ K ^ 3 := by
      have hpow : K ≤ K ^ 3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ K) (by decide : 1 ≤ 3)
      omega
    have hb : 6 ≤ K ^ 3 * S := by have := Nat.mul_le_mul hK3 hS2; omega
    have hc : K * (107 * K ^ 2 * S) + K ^ 3 * S = 108 * K ^ 3 * S := by ring
    omega
  have h4 : t6 ≤ 109 * U := by
    have ha : k * (k * (k * (k * (40 * B + 105) + 6) + 6) + 6) ≤ K * (108 * K ^ 3 * S) :=
      Nat.mul_le_mul (by omega) h3
    have hb : 1 ≤ U := Nat.mul_pos hK4_1 (by omega)
    have hc : K * (108 * K ^ 3 * S) + U = 109 * U := by dsimp only [U]; ring
    omega
  have hp1 : K ^ 2 ≤ U := le_trans hK4 (Nat.le_mul_of_pos_right _ (by omega))
  have hp2 : S ≤ U := Nat.le_mul_of_pos_left _ hK4_1
  have h180 : 180 * K ^ 4 * S = 180 * U := by dsimp only [U]; ring
  omega

lemma run_n5_complete (k : ℕ) (hk : 5 ≤ k) (v : ℕ → Vector) (target : Vector) {s : State}
    (hpc : s.pc = 63) (henv : InitEnv k 5 target s) :
    ∃ t ≤ 180 * (k + 1) ^ 4 * (Nat.sqrt k + 2), ∃ s',
      Runs prog k v target t s s' ∧ CorrectAnswer prog k 5 v target s' := by
  rcases run_n5_setup k v target hpc henv with ⟨t1, ht1, B, s1, hrun1, hpc1, henv1, hfill1⟩
  have hpermX0 : IsPermOn k (fun r => s1.natReg (50 + r)) := by
    constructor
    · intro i hi; dsimp only; rw [(hfill1 i hi).1]; exact hi
    · intro i hi j hj heq; dsimp only at heq; rw [(hfill1 i hi).1, (hfill1 j hj).1] at heq; exact heq
  rcases run_sortx k B v target (by omega) hpc1 henv1 hpermX0 with
    ⟨t2, ht2, s2, hrun2, hpc2, henv2, hpermX2, hmonoX2, hpres2⟩
  let ordX := fun r => s2.natReg (50 + r)
  have hpermY0 : IsPermOn k (fun r => s2.natReg (50 + k + r)) := by
    constructor
    · intro i hi
      dsimp only; rw [hpres2 (50 + k + i) (by omega), (hfill1 i hi).2]; exact hi
    · intro i hi j hj heq
      dsimp only at heq; rw [hpres2 (50 + k + i) (by omega), hpres2 (50 + k + j) (by omega),
        (hfill1 i hi).2, (hfill1 j hj).2] at heq
      exact heq
  rcases run_sorty k B v target ordX hpermX2.1 (by omega) hpc2 henv2 (fun _ _ => rfl) hpermY0 with
    ⟨t3, ht3, s3, hrun3, hpc3, henv3, hox3, hpermY3, hmonoY3⟩
  let ordY := fun r => s3.natReg (50 + k + r)
  rcases run_ry_roff k B v target ordX ordY hpermY3 hpc3 henv3 hox3 (fun _ _ => rfl) with
    ⟨t4, ht4, s4, hrun4, hpc4, henv4, hox4, hoy4, hry4, hroff4⟩
  let ry := fun p => s4.natReg (50 + 2 * k + p)
  rcases run_best k B v target ordX ry hpermX2.1 hpc4 henv4 hox4 (fun _ _ => rfl) hroff4 with
    ⟨t5, ht5, s5, hrun5, hpc5, henv5, hpres5, hbest5⟩
  have hqenv5 : QuadEnv k B v target ordX ordY ry s5 :=
    ⟨henv5, hpermX2, hmonoX2, hpermY3, hmonoY3, hry4,
     fun r hr => (hpres5 _ (by omega) (by omega)).trans (hox4 r hr),
     fun r hr => (hpres5 _ (by omega) (by omega)).trans (hoy4 r hr),
     fun a ha => (hpres5 _ (by omega) (by omega)).trans (hroff4 a ha),
     hbest5⟩
  have hq0 : Runs prog k v target 1 s5 (s5.putNat 22 0) := by
    have h := step_blk codeAt_quad (k := k) (v := v) (target := target) (i := 0) s5 hpc5
      (by rw [len_quad]; omega) (ins := .natConst 22 0) rfl
    simpa [execIns] using h
  let s6 := s5.putNat 22 0
  rcases run_loop_p0 k B v target ordX ordY ry k 0 s6 (Nat.zero_add k) (by simp [s6, hpc5])
    (hqenv5.putNat_mid (by omega) (by omega) 0) (by simp [s6]) with
    ⟨t6, ht6, s7, hrun6, hres7⟩
  have hcorr : CorrectAnswer prog k 5 v target s7 := by
    rcases hres7 with ⟨hpc7, hval7⟩ | ⟨hpc7, hno7⟩
    · unfold CorrectAnswer; rw [hpc7, prog_accept]; exact hval7
    · unfold CorrectAnswer; rw [hpc7, prog_reject]
      exact no_valid_of_no_quint hpermX2 fun p0 p1 p2 p3 p4 h01 h12 h23 h34 hp4 =>
        hno7 p0 p1 p2 p3 p4 (Nat.zero_le p0) h01 h12 h23 h34 hp4
  refine ⟨t1 + t2 + t3 + t4 + t5 + 1 + t6, ?_, s7,
    (((((hrun1.trans hrun2).trans hrun3).trans hrun4).trans hrun5).trans hq0).trans hrun6, hcorr⟩
  exact n5_time_bound k B t1 t2 t3 t4 t5 t6 hk henv5.hBsqrt ht1 ht2 ht3 ht4 ht5 ht6

end OMA.S_mo_198895.Proof

theorem OMA.solution : type_of% @OMA.S_mo_198895.main := by
  refine ⟨OMA.S_mo_198895.Proof.prog,
    fun k => 200 * (k + 1) ^ 4 * (Nat.sqrt k + 2),
    OMA.S_mo_198895.Proof.bound_isLittleO 200, ?_⟩
  intro k n v target
  rcases OMA.S_mo_198895.Proof.run_init_prefix k n v target with ⟨sp, hpre, hpcp, henvp⟩
  by_cases hn0 : n = 0
  · subst hn0
    rcases OMA.S_mo_198895.Proof.run_init_zero k v target hpcp henvp with ⟨t, s, hrun, hcorr⟩
    refine ⟨7 + t, fun h => absurd h (by decide), ?_⟩
    have htot := hpre.trans hrun
    unfold OMA.S_mo_198895.Proof.Runs at htot
    rwa [htot]
  · by_cases hnk : n ≤ k
    · by_cases hn5 : n = 5
      · subst hn5
        rcases OMA.S_mo_198895.Proof.run_init_to_n5 k v target hpcp henvp hnk with
          ⟨t0, ht0, s0, hrun0, hpc0, henv0⟩
        rcases OMA.S_mo_198895.Proof.run_n5_complete k hnk v target hpc0 henv0 with
          ⟨t1, ht1, s1, hrun1, hcorr1⟩
        refine ⟨7 + t0 + t1, fun _ => ?_, ?_⟩
        · have h1 : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 (k + 1) (by omega)
          have h2 : 2 ≤ Nat.sqrt k + 2 := by omega
          nlinarith
        · have htot := (hpre.trans hrun0).trans hrun1
          unfold OMA.S_mo_198895.Proof.Runs at htot
          rwa [htot]
      · rcases OMA.S_mo_198895.Proof.run_init_to_gen k n v target hpcp henvp (by omega) hnk hn5 with
          ⟨t0, s0, hrun0, hpc0, henv0⟩
        rcases OMA.S_mo_198895.Proof.run_gen_complete k n v target hnk hpc0 henv0 with
          ⟨t1, s1, hrun1, hcorr1⟩
        refine ⟨7 + t0 + t1, fun h => absurd h hn5, ?_⟩
        have htot := (hpre.trans hrun0).trans hrun1
        unfold OMA.S_mo_198895.Proof.Runs at htot
        rwa [htot]
    · rcases OMA.S_mo_198895.Proof.run_init_gt k n v target hpcp henvp (by omega) (by omega) with
        ⟨t, ht, s, hrun, hcorr⟩
      refine ⟨7 + t, fun _ => ?_, ?_⟩
      · have h1 : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 (k + 1) (by omega)
        have h2 : 2 ≤ Nat.sqrt k + 2 := by omega
        nlinarith
      · have htot := hpre.trans hrun
        unfold OMA.S_mo_198895.Proof.Runs at htot
        rwa [htot]

