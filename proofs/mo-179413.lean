import OMAStatements.S_mo_179413
-- Credit: @dynamicwebpaige
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Computability.Halting
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.VecNotation

namespace MO179413

inductive RMInstr (r m : ℕ) where
  | inc (reg : Fin (r + 1)) (next : Fin (m + 1))
  | decJz (reg : Fin (r + 1)) (onZero : Fin (m + 1)) (onPos : Fin (m + 1))

def rmStep {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ)) : Fin (m + 1) × (Fin (r + 1) → ℕ) :=
  if h : cfg.1.val < m then
    match prog ⟨cfg.1.val, h⟩ with
    | .inc reg next => (next, Function.update cfg.2 reg (cfg.2 reg + 1))
    | .decJz reg z p =>
      if cfg.2 reg = 0 then (z, cfg.2)
      else (p, Function.update cfg.2 reg (cfg.2 reg - 1))
  else cfg

def rmInit (r m n : ℕ) : Fin (m + 1) × (Fin (r + 1) → ℕ) :=
  (⟨0, Nat.zero_lt_succ m⟩, fun i => if i.val = 0 then n else 0)

def rmHalts {r m : ℕ} (prog : Fin m → RMInstr r m) (n : ℕ) : Prop :=
  ∃ t : ℕ, ((rmStep prog)^[t] (rmInit r m n)).1 = Fin.last m

section RMRelocation

private theorem rmStep_last {r m : ℕ} (prog : Fin m → RMInstr r m)
    (regs : Fin (r + 1) → ℕ) :
    rmStep prog (Fin.last m, regs) = (Fin.last m, regs) := by
  unfold rmStep
  simp [Fin.last]

private theorem rmStep_iterate_last {r m : ℕ} (prog : Fin m → RMInstr r m)
    (t : ℕ) (regs : Fin (r + 1) → ℕ) :
    (rmStep prog)^[t] (Fin.last m, regs) = (Fin.last m, regs) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, rmStep_last, ih]

private def RMInstr.mapTargets {r m₁ m₂ : ℕ} (f : Fin (m₁ + 1) → Fin (m₂ + 1)) :
    RMInstr r m₁ → RMInstr r m₂
  | .inc reg next => .inc reg (f next)
  | .decJz reg z p => .decJz reg (f z) (f p)

private theorem rmStep_reloc_step {r m₁ m : ℕ}
    (sub : Fin m₁ → RMInstr r m₁) (big : Fin m → RMInstr r m)
    (emb : Fin (m₁ + 1) → Fin (m + 1))
    (h_in : ∀ i : Fin m₁, (emb i.castSucc).val < m)
    (h_eq : ∀ i : Fin m₁, big ⟨(emb i.castSucc).val, h_in i⟩ = (sub i).mapTargets emb)
    {pc : Fin (m₁ + 1)} (hpc : pc.val < m₁) (regs : Fin (r + 1) → ℕ) :
    rmStep big (emb pc, regs) =
      ((emb (rmStep sub (pc, regs)).1), (rmStep sub (pc, regs)).2) := by
  let i : Fin m₁ := ⟨pc.val, hpc⟩
  have hpc_eq : pc = i.castSucc := Fin.ext rfl
  rw [hpc_eq]
  unfold rmStep
  have hi : i.castSucc.val < m₁ := hpc
  have hbi : (emb i.castSucc).val < m := h_in i
  simp only [hi, hbi, dite_true]
  have hsub : (⟨i.castSucc.val, hi⟩ : Fin m₁) = i := Fin.ext rfl
  rw [hsub, h_eq i]
  cases h : sub i with
  | inc reg next =>
    simp [RMInstr.mapTargets]
  | decJz reg z p =>
    by_cases hz : regs reg = 0 <;> simp [RMInstr.mapTargets, hz]

private theorem rmStep_reloc_enter {r m₁ m : ℕ}
    (sub : Fin m₁ → RMInstr r m₁) (big : Fin m → RMInstr r m)
    (emb : Fin (m₁ + 1) → Fin (m + 1))
    (h_in : ∀ i : Fin m₁, (emb i.castSucc).val < m)
    (h_eq : ∀ i : Fin m₁, big ⟨(emb i.castSucc).val, h_in i⟩ = (sub i).mapTargets emb)
    {t : ℕ} {pc : Fin (m₁ + 1)} {regs regs' : Fin (r + 1) → ℕ}
    (h_run : (rmStep sub)^[t] (pc, regs) = (Fin.last m₁, regs')) :
    ∃ t', (rmStep big)^[t'] (emb pc, regs) = (emb (Fin.last m₁), regs') := by
  induction t generalizing pc regs with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at h_run
    rcases h_run with ⟨rfl, rfl⟩
    exact ⟨0, rfl⟩
  | succ t ih =>
    by_cases hpc : pc.val < m₁
    · rw [Function.iterate_succ_apply] at h_run
      obtain ⟨t', ht'⟩ := ih h_run
      refine ⟨t' + 1, ?_⟩
      rw [Function.iterate_succ_apply, rmStep_reloc_step sub big emb h_in h_eq hpc regs]
      exact ht'
    · have hlast : pc = Fin.last m₁ := Fin.ext (by simp [Fin.last]; omega)
      subst hlast
      rw [rmStep_iterate_last] at h_run
      rcases Prod.mk.inj h_run with ⟨_, rfl⟩
      exact ⟨0, rfl⟩

private theorem rmStep_reloc_exit {r m₁ m : ℕ}
    (sub : Fin m₁ → RMInstr r m₁) (big : Fin m → RMInstr r m)
    (emb : Fin (m₁ + 1) → Fin (m + 1))
    (h_in : ∀ i : Fin m₁, (emb i.castSucc).val < m)
    (h_eq : ∀ i : Fin m₁, big ⟨(emb i.castSucc).val, h_in i⟩ = (sub i).mapTargets emb)
    {t : ℕ} {pc : Fin (m₁ + 1)} {regs : Fin (r + 1) → ℕ}
    {pc_end : Fin (m + 1)} {regs_end : Fin (r + 1) → ℕ}
    (h_not_in : ∀ i : Fin m₁, pc_end ≠ emb i.castSucc)
    (h_run : (rmStep big)^[t] (emb pc, regs) = (pc_end, regs_end)) :
    ∃ k ≤ t, ∃ regs_mid,
      (rmStep sub)^[k] (pc, regs) = (Fin.last m₁, regs_mid) ∧
      (rmStep big)^[t - k] (emb (Fin.last m₁), regs_mid) = (pc_end, regs_end) := by
  induction t generalizing pc regs with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at h_run
    rcases h_run with ⟨hpc_end, rfl⟩
    have hnotlt : ¬ pc.val < m₁ := by
      intro hlt
      have : pc = (⟨pc.val, hlt⟩ : Fin m₁).castSucc := Fin.ext rfl
      rw [this] at hpc_end
      exact h_not_in ⟨pc.val, hlt⟩ hpc_end.symm
    have hlast : pc = Fin.last m₁ := Fin.ext (by simp [Fin.last]; omega)
    subst hlast
    exact ⟨0, Nat.le_refl 0, regs, rfl, Prod.ext hpc_end rfl⟩
  | succ t ih =>
    by_cases hpc : pc.val < m₁
    · rw [Function.iterate_succ_apply, rmStep_reloc_step sub big emb h_in h_eq hpc regs] at h_run
      obtain ⟨k, hkt, regs_mid, hsub, hbig⟩ := ih h_run
      refine ⟨k + 1, Nat.succ_le_succ hkt, regs_mid, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        exact hsub
      · simpa [Nat.succ_sub_succ] using hbig
    · have hlast : pc = Fin.last m₁ := Fin.ext (by simp [Fin.last]; omega)
      subst hlast
      exact ⟨0, Nat.zero_le _, regs, rfl, h_run⟩

end RMRelocation

section RProgDef

private inductive RProg where
  | nop : RProg
  | inc (reg : ℕ) : RProg
  | seq (p₁ p₂ : RProg) : RProg
  | loop (reg : ℕ) (body : RProg) : RProg

private def RProg.maxReg : RProg → ℕ
  | .nop => 0
  | .inc reg => reg
  | .seq p₁ p₂ => max p₁.maxReg p₂.maxReg
  | .loop reg body => max reg body.maxReg

private def RProg.len : RProg → ℕ
  | .nop => 0
  | .inc _ => 1
  | .seq p₁ p₂ => p₁.len + p₂.len
  | .loop _ body => 1 + body.len

private def RProg.shift (k : ℕ) : RProg → RProg
  | .nop => .nop
  | .inc reg => .inc (reg + k)
  | .seq p₁ p₂ => .seq (p₁.shift k) (p₂.shift k)
  | .loop reg body => .loop (reg + k) (body.shift k)

private inductive RProg.Runs : RProg → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | nop (s : ℕ → ℕ) : RProg.Runs .nop s s
  | inc (reg : ℕ) (s : ℕ → ℕ) :
      RProg.Runs (.inc reg) s (Function.update s reg (s reg + 1))
  | seq {p₁ p₂ : RProg} {s₁ s₂ s₃ : ℕ → ℕ} :
      RProg.Runs p₁ s₁ s₂ → RProg.Runs p₂ s₂ s₃ → RProg.Runs (.seq p₁ p₂) s₁ s₃
  | loop_zero {reg : ℕ} {body : RProg} {s : ℕ → ℕ} (h : s reg = 0) :
      RProg.Runs (.loop reg body) s s
  | loop_succ {reg : ℕ} {body : RProg} {s s' s'' : ℕ → ℕ} {k : ℕ} (h : s reg = k + 1) :
      RProg.Runs body (Function.update s reg k) s' →
      RProg.Runs (.loop reg body) s' s'' →
      RProg.Runs (.loop reg body) s s''

private theorem RProg.Runs.det {p : RProg} {s s₁ s₂ : ℕ → ℕ}
    (h₁ : RProg.Runs p s s₁) (h₂ : RProg.Runs p s s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nop => cases h₂; rfl
  | inc => cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      cases ih₁ h₁'
      exact ih₂ h₂'
  | loop_zero hz =>
    cases h₂ with
    | loop_zero => rfl
    | loop_succ hs => omega
  | loop_succ hs _ _ ihb ihl =>
    cases h₂ with
    | loop_zero hz => omega
    | loop_succ hs' hb' hl' =>
      have hk : _ = _ := Nat.succ.inj (hs.symm.trans hs')
      subst hk
      cases ihb hb'
      exact ihl hl'

private theorem RProg.Runs.frame {p : RProg} {s s' : ℕ → ℕ}
    (h : RProg.Runs p s s') : ∀ i : ℕ, p.maxReg < i → s' i = s i := by
  induction h with
  | nop => intro _ _; rfl
  | inc reg s =>
    intro i hi
    exact Function.update_of_ne (by dsimp [RProg.maxReg] at hi; omega) _ s
  | seq _ _ ih₁ ih₂ =>
    intro i hi
    have h1 : _ < i := lt_of_le_of_lt (Nat.le_max_left _ _) hi
    have h2 : _ < i := lt_of_le_of_lt (Nat.le_max_right _ _) hi
    exact (ih₂ i h2).trans (ih₁ i h1)
  | loop_zero => intro _ _; rfl
  | loop_succ _ _ _ ihb ihl =>
    intro i hi
    have hreg : _ < i := lt_of_le_of_lt (Nat.le_max_left _ _) hi
    have hbody : _ < i := lt_of_le_of_lt (Nat.le_max_right _ _) hi
    calc _ = _ := ihl i hi
      _ = _ := ihb i hbody
      _ = _ := Function.update_of_ne (by omega) _ _

private theorem RProg.Runs.seq_iff {p₁ p₂ : RProg} {s₁ s₃ : ℕ → ℕ} :
    RProg.Runs (.seq p₁ p₂) s₁ s₃ ↔ ∃ s₂, RProg.Runs p₁ s₁ s₂ ∧ RProg.Runs p₂ s₂ s₃ :=
  ⟨fun h => by cases h with | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ => .seq h₁ h₂⟩

private theorem RProg.Runs.seq_of_left {p₁ p₂ : RProg} {s₁ s₂ s₃ : ℕ → ℕ}
    (h₁ : RProg.Runs p₁ s₁ s₂) :
    RProg.Runs (.seq p₁ p₂) s₁ s₃ ↔ RProg.Runs p₂ s₂ s₃ :=
  ⟨fun h => by
    cases h with
    | seq h₁' h₂' =>
      cases RProg.Runs.det h₁' h₁
      exact h₂',
   fun h₂ => .seq h₁ h₂⟩

private theorem RProg.Runs.shift_mp {k : ℕ} {p : RProg} {s s' : ℕ → ℕ}
    (h : RProg.Runs (p.shift k) s s') :
    (∀ i < k, s' i = s i) ∧ RProg.Runs p (fun i => s (i + k)) (fun i => s' (i + k)) := by
  generalize hq : p.shift k = q at h
  induction h generalizing p with
  | nop s =>
    cases p <;> simp [RProg.shift] at hq
    exact ⟨fun _ _ => rfl, .nop _⟩
  | inc r s =>
    cases p with
    | inc r₀ =>
      simp only [RProg.shift, RProg.inc.injEq] at hq
      subst hq
      refine ⟨fun i hi => Function.update_of_ne (by omega) _ s, ?_⟩
      have hupd : (fun i => Function.update s (r₀ + k) (s (r₀ + k) + 1) (i + k)) =
          Function.update (fun i => s (i + k)) r₀ (s (r₀ + k) + 1) := by
        funext i
        by_cases hEq : i = r₀
        · subst hEq; simp
        · have hne : i + k ≠ r₀ + k := by omega
          simp [Function.update_of_ne hEq, Function.update_of_ne hne]
      rw [hupd]
      exact .inc r₀ _
    | _ => simp [RProg.shift] at hq
  | seq _ _ ih₁ ih₂ =>
    cases p with
    | seq p₁ p₂ =>
      simp only [RProg.shift, RProg.seq.injEq] at hq
      obtain ⟨hpres₁, hr₁⟩ := ih₁ hq.1
      obtain ⟨hpres₂, hr₂⟩ := ih₂ hq.2
      exact ⟨fun i hi => (hpres₂ i hi).trans (hpres₁ i hi), .seq hr₁ hr₂⟩
    | _ => simp [RProg.shift] at hq
  | loop_zero hz =>
    cases p with
    | loop r₀ b₀ =>
      simp only [RProg.shift, RProg.loop.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      exact ⟨fun _ _ => rfl, .loop_zero hz⟩
    | _ => simp [RProg.shift] at hq
  | @loop_succ r' b' s_init s_mid s_end m hs _ _ ihb ihl =>
    cases p with
    | loop r₀ b₀ =>
      simp only [RProg.shift, RProg.loop.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      obtain ⟨hpresb, hrb⟩ := ihb (p := b₀) rfl
      obtain ⟨hpresl, hrl⟩ := ihl (p := .loop r₀ b₀) rfl
      refine ⟨fun i hi => ?_, ?_⟩
      · calc s_end i = s_mid i := hpresl i hi
          _ = Function.update s_init (r₀ + k) m i := hpresb i hi
          _ = s_init i := Function.update_of_ne (by omega) m s_init
      · have hupd : (fun i => Function.update s_init (r₀ + k) m (i + k)) =
            Function.update (fun i => s_init (i + k)) r₀ m := by
          funext i
          by_cases hEq : i = r₀
          · subst hEq; simp
          · have hne : i + k ≠ r₀ + k := by omega
            simp [Function.update_of_ne hEq, Function.update_of_ne hne]
        rw [hupd] at hrb
        exact .loop_succ hs hrb hrl
    | _ => simp [RProg.shift] at hq

private theorem RProg.Runs.shift_mpr {k : ℕ} {p : RProg} {s₁ s₂ : ℕ → ℕ}
    (h : RProg.Runs p s₁ s₂) :
    ∀ s : ℕ → ℕ, (∀ i, s (i + k) = s₁ i) →
      RProg.Runs (p.shift k) s (fun j => if j < k then s j else s₂ (j - k)) := by
  induction h with
  | nop s₁ =>
    intro s hs
    have heq : (fun j => if j < k then s j else s₁ (j - k)) = s := by
      funext j
      by_cases hj : j < k
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        have : j - k + k = j := Nat.sub_add_cancel (Nat.le_of_not_lt hj)
        rw [← hs (j - k), this]
    rw [heq]
    exact .nop s
  | inc reg s₁ =>
    intro s hs
    have heq : (fun j => if j < k then s j else Function.update s₁ reg (s₁ reg + 1) (j - k)) =
        Function.update s (reg + k) (s (reg + k) + 1) := by
      funext j
      by_cases hj : j < k
      · have hne : j ≠ reg + k := by omega
        simp [hj, Function.update_of_ne hne]
      · simp only [hj, ↓reduceIte]
        by_cases hEq : j = reg + k
        · subst hEq
          simp [hs reg]
        · have hne : j - k ≠ reg := by omega
          have hsub : j - k + k = j := Nat.sub_add_cancel (Nat.le_of_not_lt hj)
          rw [Function.update_of_ne hne, Function.update_of_ne hEq, ← hs (j - k), hsub]
    rw [heq]
    exact .inc (reg + k) s
  | seq _ _ ih₁ ih₂ =>
    intro s hs
    rename_i p₁ p₂ t₁ t₂ t₃ _ _
    let mid : ℕ → ℕ := fun j => if j < k then s j else t₂ (j - k)
    have h₁ : RProg.Runs (p₁.shift k) s mid := ih₁ s hs
    have hmid : ∀ i, mid (i + k) = t₂ i := by
      intro i
      have hlt : ¬ (i + k < k) := by omega
      simp [mid, hlt]
    have h₂ : RProg.Runs (p₂.shift k) mid (fun j => if j < k then mid j else t₃ (j - k)) :=
      ih₂ mid hmid
    have heq : (fun j => if j < k then mid j else t₃ (j - k)) =
        (fun j => if j < k then s j else t₃ (j - k)) := by
      funext j
      by_cases hj : j < k <;> simp [mid, hj]
    rw [heq] at h₂
    exact .seq h₁ h₂
  | loop_zero hz =>
    intro s hs
    rename_i reg body s₁
    have hz' : s (reg + k) = 0 := by rw [hs reg, hz]
    have heq : (fun j => if j < k then s j else s₁ (j - k)) = s := by
      funext j
      by_cases hj : j < k
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        rw [← hs (j - k), Nat.sub_add_cancel (Nat.le_of_not_lt hj)]
    rw [heq]
    exact .loop_zero hz'
  | loop_succ hs_eq _ _ ihb ihl =>
    intro s hs
    rename_i reg body t₁ t₂ t₃ m _ _
    have hs' : s (reg + k) = m + 1 := by rw [hs reg, hs_eq]
    let s_dec := Function.update s (reg + k) m
    have hs_dec : ∀ i, s_dec (i + k) = Function.update t₁ reg m i := by
      intro i
      by_cases hEq : i = reg
      · subst hEq; simp [s_dec]
      · have hne : i + k ≠ reg + k := by omega
        simp [s_dec, Function.update_of_ne hEq, Function.update_of_ne hne, hs i]
    let mid : ℕ → ℕ := fun j => if j < k then s_dec j else t₂ (j - k)
    have hbody : RProg.Runs (body.shift k) s_dec mid := ihb s_dec hs_dec
    have hmid : ∀ i, mid (i + k) = t₂ i := by
      intro i
      have hlt : ¬ (i + k < k) := by omega
      simp [mid, hlt]
    have hloop : RProg.Runs ((RProg.loop reg body).shift k) mid
        (fun j => if j < k then mid j else t₃ (j - k)) := ihl mid hmid
    have heq : (fun j => if j < k then mid j else t₃ (j - k)) =
        (fun j => if j < k then s j else t₃ (j - k)) := by
      funext j
      by_cases hj : j < k
      · have hne : j ≠ reg + k := by omega
        simp [mid, s_dec, hj, Function.update_of_ne hne]
      · simp [mid, hj]
    rw [heq] at hloop
    exact .loop_succ hs' hbody hloop

private def regExtend {r : ℕ} (regs : Fin (r + 1) → ℕ) : ℕ → ℕ :=
  fun i => if h : i < r + 1 then regs ⟨i, h⟩ else 0

private def regRestrict (r : ℕ) (s : ℕ → ℕ) : Fin (r + 1) → ℕ :=
  fun i => s i.val

private theorem regExtend_injective {r : ℕ} {a b : Fin (r + 1) → ℕ}
    (h : regExtend a = regExtend b) : a = b := by
  funext i
  have hi := congrFun h i.val
  simpa [regExtend, i.isLt] using hi

private theorem regExtend_update {r : ℕ} (regs : Fin (r + 1) → ℕ)
    (reg : Fin (r + 1)) (v : ℕ) :
    regExtend (Function.update regs reg v) = Function.update (regExtend regs) reg.val v := by
  funext i
  by_cases hEq : i = reg.val
  · subst hEq
    simp [regExtend, reg.isLt]
  · rw [Function.update_of_ne hEq]
    by_cases hi : i < r + 1
    · have hne : (⟨i, hi⟩ : Fin (r + 1)) ≠ reg := fun h => hEq (congrArg Fin.val h)
      simp [regExtend, hi, Function.update_of_ne hne]
    · simp [regExtend, hi]

private theorem regExtend_restrict_of_frame {r : ℕ} {p : RProg} (hr : p.maxReg ≤ r)
    {regs : Fin (r + 1) → ℕ} {s' : ℕ → ℕ} (h : RProg.Runs p (regExtend regs) s') :
    regExtend (regRestrict r s') = s' := by
  funext i
  by_cases hi : i < r + 1
  · simp [regExtend, regRestrict, hi]
  · simp only [regExtend, hi, ↓reduceDIte]
    have hgt : p.maxReg < i := by omega
    rw [RProg.Runs.frame h i hgt]
    simp [regExtend, hi]

private def loopEmb (m : ℕ) (t : Fin (m + 1)) : Fin (1 + m + 1) :=
  if h : t.val < m then ⟨1 + t.val, by omega⟩ else ⟨0, Nat.zero_lt_succ (1 + m)⟩

private def RProg.compile (r : ℕ) : (p : RProg) → p.maxReg ≤ r → Fin p.len → RMInstr r p.len
  | .nop, _, i => i.elim0
  | .inc reg, hr, _ =>
    .inc ⟨reg, Nat.lt_succ_of_le hr⟩ (Fin.last 1)
  | .seq p₁ p₂, hr, i =>
    let hr₁ : p₁.maxReg ≤ r := le_trans (Nat.le_max_left _ _) hr
    let hr₂ : p₂.maxReg ≤ r := le_trans (Nat.le_max_right _ _) hr
    if h : i.val < p₁.len then
      (p₁.compile r hr₁ ⟨i.val, h⟩).mapTargets (Fin.castLE (by dsimp [RProg.len]; omega))
    else
      (p₂.compile r hr₂ ⟨i.val - p₁.len, by
          have hi := i.isLt; dsimp [RProg.len] at hi; omega⟩).mapTargets
        (fun t => ⟨p₁.len + t.val, by dsimp [RProg.len]; omega⟩)
  | .loop reg body, hr, i =>
    let hr_reg : reg ≤ r := le_trans (Nat.le_max_left _ _) hr
    let hr_b : body.maxReg ≤ r := le_trans (Nat.le_max_right _ _) hr
    if h0 : i.val = 0 then
      .decJz ⟨reg, Nat.lt_succ_of_le hr_reg⟩ (Fin.last (1 + body.len))
        (loopEmb body.len ⟨0, Nat.zero_lt_succ body.len⟩)
    else
      (body.compile r hr_b ⟨i.val - 1, by
          have hi := i.isLt; dsimp [RProg.len] at hi; omega⟩).mapTargets
        (loopEmb body.len)

private theorem RProg.compile_fwd {p : RProg} {s s' : ℕ → ℕ} (h : RProg.Runs p s s') :
    ∀ (r : ℕ) (hr : p.maxReg ≤ r) (regs regs' : Fin (r + 1) → ℕ),
      s = regExtend regs → s' = regExtend regs' →
      ∃ t, (rmStep (p.compile r hr))^[t] (⟨0, Nat.zero_lt_succ p.len⟩, regs) =
        (Fin.last p.len, regs') := by
  induction h with
  | nop s =>
    intro r hr regs regs' hs hs'
    have heq : regs = regs' := regExtend_injective (hs.symm.trans hs')
    subst heq
    exact ⟨0, rfl⟩
  | inc reg s =>
    intro r hr regs regs' hs hs'
    subst hs
    have hreg : reg < r + 1 := Nat.lt_succ_of_le hr
    have heq : regs' = Function.update regs ⟨reg, hreg⟩ (regs ⟨reg, hreg⟩ + 1) := by
      apply regExtend_injective
      rw [← hs', regExtend_update]
      simp [regExtend, hreg]
    subst heq
    refine ⟨1, ?_⟩
    simp [rmStep, RProg.compile, RProg.len]
  | seq h₁ h₂ ih₁ ih₂ =>
    rename_i p₁ p₂ s₁ s₂ s₃
    intro r hr regs regs' hs₁ hs₃
    subst hs₁; subst hs₃
    let big : Fin (p₁.len + p₂.len) → RMInstr r (p₁.len + p₂.len) := (RProg.seq p₁ p₂).compile r hr
    change ∃ t, (rmStep big)^[t] (⟨0, Nat.zero_lt_succ (p₁.len + p₂.len)⟩, regs) =
      (Fin.last (p₁.len + p₂.len), regs')
    have hr₁ : p₁.maxReg ≤ r := le_trans (Nat.le_max_left _ _) hr
    have hr₂ : p₂.maxReg ≤ r := le_trans (Nat.le_max_right _ _) hr
    let regs₂ : Fin (r + 1) → ℕ := regRestrict r s₂
    have hs₂ : s₂ = regExtend regs₂ := (regExtend_restrict_of_frame hr₁ h₁).symm
    obtain ⟨t₁, ht₁⟩ := ih₁ r hr₁ regs regs₂ rfl hs₂
    obtain ⟨t₂, ht₂⟩ := ih₂ r hr₂ regs₂ regs' hs₂ rfl
    let emb₁ : Fin (p₁.len + 1) → Fin (p₁.len + p₂.len + 1) :=
      Fin.castLE (by omega)
    let emb₂ : Fin (p₂.len + 1) → Fin (p₁.len + p₂.len + 1) :=
      fun t => ⟨p₁.len + t.val, by omega⟩
    have hin₁ : ∀ i : Fin p₁.len, (emb₁ i.castSucc).val < p₁.len + p₂.len := by
      intro i; dsimp [emb₁]; omega
    have heq₁ : ∀ i : Fin p₁.len,
        big ⟨(emb₁ i.castSucc).val, hin₁ i⟩ =
          (p₁.compile r hr₁ i).mapTargets emb₁ := by
      intro i
      simp [big, RProg.compile, emb₁, i.isLt]
      rfl
    have hin₂ : ∀ i : Fin p₂.len, (emb₂ i.castSucc).val < p₁.len + p₂.len := by
      intro i; dsimp [emb₂]; omega
    have heq₂ : ∀ i : Fin p₂.len,
        big ⟨(emb₂ i.castSucc).val, hin₂ i⟩ =
          (p₂.compile r hr₂ i).mapTargets emb₂ := by
      intro i
      have hnotlt : ¬ (p₁.len + i.val < p₁.len) := by omega
      simp [big, RProg.compile, emb₂, hnotlt]
      rfl
    obtain ⟨t₁', ht₁'⟩ := rmStep_reloc_enter (p₁.compile r hr₁) big emb₁ hin₁ heq₁ ht₁
    obtain ⟨t₂', ht₂'⟩ := rmStep_reloc_enter (p₂.compile r hr₂) big emb₂ hin₂ heq₂ ht₂
    have hmid : emb₁ (Fin.last p₁.len) = emb₂ ⟨0, Nat.zero_lt_succ p₂.len⟩ :=
      Fin.ext (by simp [emb₁, emb₂, Fin.last])
    have hend : emb₂ (Fin.last p₂.len) = Fin.last (p₁.len + p₂.len) :=
      Fin.ext (by simp [emb₂, Fin.last])
    have hstart : emb₁ ⟨0, Nat.zero_lt_succ p₁.len⟩ = ⟨0, Nat.zero_lt_succ (p₁.len + p₂.len)⟩ :=
      Fin.ext rfl
    refine ⟨t₂' + t₁', ?_⟩
    rw [Function.iterate_add_apply, ← hstart, ht₁', hmid, ht₂', hend]
  | loop_zero hz =>
    rename_i reg body s
    intro r hr regs regs' hs hs'
    have heq : regs = regs' := regExtend_injective (hs.symm.trans hs')
    subst heq; subst hs
    have hreg : reg < r + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) hr)
    have hz' : regs ⟨reg, hreg⟩ = 0 := by simpa [regExtend, hreg] using hz
    refine ⟨1, ?_⟩
    simp [rmStep, RProg.compile, RProg.len, hz']
  | loop_succ hs_eq hbody hloop ihb ihl =>
    rename_i reg body s s_mid s_end k
    intro r hr regs regs' hs hs'
    subst hs; subst hs'
    let big : Fin (1 + body.len) → RMInstr r (1 + body.len) := (RProg.loop reg body).compile r hr
    change ∃ t, (rmStep big)^[t] (⟨0, Nat.zero_lt_succ (1 + body.len)⟩, regs) =
      (Fin.last (1 + body.len), regs')
    have hreg : reg < r + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) hr)
    have hr_b : body.maxReg ≤ r := le_trans (Nat.le_max_right _ _) hr
    have hval : regs ⟨reg, hreg⟩ = k + 1 := by simpa [regExtend, hreg] using hs_eq
    let regs₁ : Fin (r + 1) → ℕ := Function.update regs ⟨reg, hreg⟩ k
    have hs₁ : Function.update (regExtend regs) reg k = regExtend regs₁ :=
      (regExtend_update regs ⟨reg, hreg⟩ k).symm
    let regs₂ : Fin (r + 1) → ℕ := regRestrict r s_mid
    have hs₂ : s_mid = regExtend regs₂ := by
      rw [hs₁] at hbody
      exact (regExtend_restrict_of_frame hr_b hbody).symm
    obtain ⟨tb, htb⟩ := ihb r hr_b regs₁ regs₂ hs₁ hs₂
    obtain ⟨tl, htl⟩ := ihl r hr regs₂ regs' hs₂ rfl
    change (rmStep big)^[tl] (⟨0, Nat.zero_lt_succ (1 + body.len)⟩, regs₂) =
      (Fin.last (1 + body.len), regs') at htl
    have hin : ∀ i : Fin body.len, (loopEmb body.len i.castSucc).val < 1 + body.len := by
      intro i; simp [loopEmb, i.isLt]
    have heq : ∀ i : Fin body.len,
        big ⟨(loopEmb body.len i.castSucc).val, hin i⟩ =
          (body.compile r hr_b i).mapTargets (loopEmb body.len) := by
      intro i
      have hsub : 1 + i.val - 1 = i.val := by omega
      simp [big, RProg.compile, loopEmb, i.isLt, hsub]
      rfl
    obtain ⟨tb', htb'⟩ := rmStep_reloc_enter (body.compile r hr_b) big (loopEmb body.len) hin heq htb
    have hback : loopEmb body.len (Fin.last body.len) =
        ⟨0, Nat.zero_lt_succ (1 + body.len)⟩ := by
      simp [loopEmb, Fin.last]
    have hstep0 : rmStep big (⟨0, Nat.zero_lt_succ (1 + body.len)⟩, regs) =
        (loopEmb body.len ⟨0, Nat.zero_lt_succ body.len⟩, regs₁) := by
      have hne : regs ⟨reg, hreg⟩ ≠ 0 := by omega
      have hsub : regs ⟨reg, hreg⟩ - 1 = k := by omega
      simp [big, rmStep, RProg.compile, hne, hsub, regs₁]
    refine ⟨tl + (tb' + 1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, hstep0, htb', hback]
    exact htl

private theorem RProg.compile_bwd (p : RProg) :
    ∀ (r : ℕ) (hr : p.maxReg ≤ r) (t : ℕ) (regs regs' : Fin (r + 1) → ℕ),
      (rmStep (p.compile r hr))^[t] (⟨0, Nat.zero_lt_succ p.len⟩, regs) =
        (Fin.last p.len, regs') →
      RProg.Runs p (regExtend regs) (regExtend regs') := by
  induction p with
  | nop =>
    intro r hr t regs regs' hrun
    let prog0 : Fin 0 → RMInstr r 0 := RProg.nop.compile r hr
    change (rmStep prog0)^[t] (Fin.last 0, regs) = (Fin.last 0, regs') at hrun
    rw [rmStep_iterate_last] at hrun
    rcases Prod.mk.inj hrun with ⟨_, rfl⟩
    exact .nop _
  | inc reg =>
    intro r hr t regs regs' hrun
    let prog1 : Fin 1 → RMInstr r 1 := (RProg.inc reg).compile r hr
    change (rmStep prog1)^[t] (⟨0, Nat.zero_lt_succ 1⟩, regs) = (Fin.last 1, regs') at hrun
    have hreg : reg < r + 1 := Nat.lt_succ_of_le hr
    cases t with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at hrun
      have : (0 : ℕ) = 1 := congrArg Fin.val hrun.1
      omega
    | succ t =>
      rw [Function.iterate_succ_apply] at hrun
      have hstep : rmStep prog1 (⟨0, Nat.zero_lt_succ 1⟩, regs) =
          (Fin.last 1, Function.update regs ⟨reg, hreg⟩ (regs ⟨reg, hreg⟩ + 1)) := by
        simp [prog1, rmStep, RProg.compile]
      rw [hstep, rmStep_iterate_last] at hrun
      rcases Prod.mk.inj hrun with ⟨_, rfl⟩
      rw [regExtend_update]
      have hval : regExtend regs reg = regs ⟨reg, hreg⟩ := by simp [regExtend, hreg]
      rw [← hval]
      exact .inc reg (regExtend regs)
  | seq p₁ p₂ ih₁ ih₂ =>
    intro r hr t regs regs' hrun
    let big : Fin (p₁.len + p₂.len) → RMInstr r (p₁.len + p₂.len) := (RProg.seq p₁ p₂).compile r hr
    change (rmStep big)^[t] (⟨0, Nat.zero_lt_succ (p₁.len + p₂.len)⟩, regs) =
      (Fin.last (p₁.len + p₂.len), regs') at hrun
    have hr₁ : p₁.maxReg ≤ r := le_trans (Nat.le_max_left _ _) hr
    have hr₂ : p₂.maxReg ≤ r := le_trans (Nat.le_max_right _ _) hr
    let emb₁ : Fin (p₁.len + 1) → Fin (p₁.len + p₂.len + 1) := Fin.castLE (by omega)
    let emb₂ : Fin (p₂.len + 1) → Fin (p₁.len + p₂.len + 1) :=
      fun x => ⟨p₁.len + x.val, by omega⟩
    have hin₁ : ∀ i : Fin p₁.len, (emb₁ i.castSucc).val < p₁.len + p₂.len := by
      intro i; dsimp [emb₁]; omega
    have heq₁ : ∀ i : Fin p₁.len,
        big ⟨(emb₁ i.castSucc).val, hin₁ i⟩ =
          (p₁.compile r hr₁ i).mapTargets emb₁ := by
      intro i; simp [big, RProg.compile, emb₁, i.isLt]; rfl
    have hnot₁ : ∀ i : Fin p₁.len, Fin.last (p₁.len + p₂.len) ≠ emb₁ i.castSucc := by
      intro i h
      have hv := congrArg Fin.val h
      simp only [Fin.last, emb₁, Fin.val_castLE, Fin.val_castSucc] at hv
      omega
    have hstart : (⟨0, Nat.zero_lt_succ (p₁.len + p₂.len)⟩ : Fin (p₁.len + p₂.len + 1)) =
        emb₁ ⟨0, Nat.zero_lt_succ p₁.len⟩ := Fin.ext rfl
    rw [hstart] at hrun
    obtain ⟨k₁, _, regs₂, hsub₁, hrem₁⟩ :=
      rmStep_reloc_exit (p₁.compile r hr₁) big emb₁ hin₁ heq₁ hnot₁ hrun
    have hmid : emb₁ (Fin.last p₁.len) = emb₂ ⟨0, Nat.zero_lt_succ p₂.len⟩ :=
      Fin.ext (by simp [emb₁, emb₂, Fin.last])
    rw [hmid] at hrem₁
    have hin₂ : ∀ i : Fin p₂.len, (emb₂ i.castSucc).val < p₁.len + p₂.len := by
      intro i; dsimp [emb₂]; omega
    have heq₂ : ∀ i : Fin p₂.len,
        big ⟨(emb₂ i.castSucc).val, hin₂ i⟩ =
          (p₂.compile r hr₂ i).mapTargets emb₂ := by
      intro i
      have hnotlt : ¬ (p₁.len + i.val < p₁.len) := by omega
      simp [big, RProg.compile, emb₂, hnotlt]
      rfl
    have hnot₂ : ∀ i : Fin p₂.len, Fin.last (p₁.len + p₂.len) ≠ emb₂ i.castSucc := by
      intro i h
      have hv := congrArg Fin.val h
      simp only [Fin.last, emb₂, Fin.val_castSucc] at hv
      omega
    obtain ⟨k₂, _, regs₃, hsub₂, hrem₂⟩ :=
      rmStep_reloc_exit (p₂.compile r hr₂) big emb₂ hin₂ heq₂ hnot₂ hrem₁
    have hend : emb₂ (Fin.last p₂.len) = Fin.last (p₁.len + p₂.len) :=
      Fin.ext (by simp [emb₂, Fin.last])
    rw [hend, rmStep_iterate_last] at hrem₂
    rcases Prod.mk.inj hrem₂ with ⟨_, rfl⟩
    exact .seq (ih₁ r hr₁ k₁ regs regs₂ hsub₁) (ih₂ r hr₂ k₂ regs₂ regs₃ hsub₂)
  | loop reg body ihb =>
    intro r hr t
    induction t using Nat.strong_induction_on with
    | h t iht =>
      intro regs regs' hrun
      let big : Fin (1 + body.len) → RMInstr r (1 + body.len) := (RProg.loop reg body).compile r hr
      change (rmStep big)^[t] (⟨0, Nat.zero_lt_succ (1 + body.len)⟩, regs) =
        (Fin.last (1 + body.len), regs') at hrun
      have hreg : reg < r + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) hr)
      have hr_b : body.maxReg ≤ r := le_trans (Nat.le_max_right _ _) hr
      cases t with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at hrun
        have : (0 : ℕ) = 1 + body.len := congrArg Fin.val hrun.1
        omega
      | succ t' =>
        rw [Function.iterate_succ_apply] at hrun
        by_cases hz : regs ⟨reg, hreg⟩ = 0
        · have hstep0 : rmStep big (⟨0, Nat.zero_lt_succ (1 + body.len)⟩, regs) =
              (Fin.last (1 + body.len), regs) := by
            simp [big, rmStep, RProg.compile, hz]
          rw [hstep0, rmStep_iterate_last] at hrun
          rcases Prod.mk.inj hrun with ⟨_, rfl⟩
          exact .loop_zero (by simp [regExtend, hreg, hz])
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
          let regs₁ := Function.update regs ⟨reg, hreg⟩ k
          have hstep0 : rmStep big (⟨0, Nat.zero_lt_succ (1 + body.len)⟩, regs) =
              (loopEmb body.len ⟨0, Nat.zero_lt_succ body.len⟩, regs₁) := by
            have hsub : regs ⟨reg, hreg⟩ - 1 = k := by omega
            simp [big, rmStep, RProg.compile, hz, hsub, regs₁]
          rw [hstep0] at hrun
          have hin : ∀ i : Fin body.len, (loopEmb body.len i.castSucc).val < 1 + body.len := by
            intro i; simp [loopEmb, i.isLt]
          have heq : ∀ i : Fin body.len,
              big ⟨(loopEmb body.len i.castSucc).val, hin i⟩ =
                (body.compile r hr_b i).mapTargets (loopEmb body.len) := by
            intro i
            have hsub : 1 + i.val - 1 = i.val := by omega
            simp [big, RProg.compile, loopEmb, i.isLt, hsub]
            rfl
          have hnot : ∀ i : Fin body.len,
              Fin.last (1 + body.len) ≠ loopEmb body.len i.castSucc := by
            intro i h
            have hv := congrArg Fin.val h
            simp only [Fin.last, loopEmb, Fin.val_castSucc, i.isLt, ↓reduceDIte] at hv
            omega
          obtain ⟨kb, hkb, regs₂, hsubb, hrem⟩ :=
            rmStep_reloc_exit (body.compile r hr_b) big (loopEmb body.len) hin heq hnot hrun
          have hback : loopEmb body.len (Fin.last body.len) =
              ⟨0, Nat.zero_lt_succ (1 + body.len)⟩ := by
            simp [loopEmb, Fin.last]
          rw [hback] at hrem
          have hbody_runs : RProg.Runs body (Function.update (regExtend regs) reg k)
              (regExtend regs₂) := by
            rw [← regExtend_update regs ⟨reg, hreg⟩ k]
            exact ihb r hr_b kb regs₁ regs₂ hsubb
          have hloop_runs : RProg.Runs (.loop reg body) (regExtend regs₂) (regExtend regs') :=
            iht (t' - kb) (by omega) regs₂ regs' hrem
          exact .loop_succ (by simp [regExtend, hreg, hk]) hbody_runs hloop_runs

private theorem RProg.compile_halts_iff (p : RProg) (n : ℕ) :
    rmHalts (p.compile p.maxReg le_rfl) n ↔
      ∃ s', RProg.Runs p (fun i => if i = 0 then n else 0) s' := by
  let initRegs : Fin (p.maxReg + 1) → ℕ := fun i => if i.val = 0 then n else 0
  have hext : regExtend initRegs = fun i => if i = 0 then n else 0 := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp [regExtend, initRegs]
    · by_cases hi : i < p.maxReg + 1 <;> simp [regExtend, initRegs, h0, hi]
  constructor
  · rintro ⟨t, ht⟩
    let cfg := (rmStep (p.compile p.maxReg le_rfl))^[t] (rmInit p.maxReg p.len n)
    have hcfg : (rmStep (p.compile p.maxReg le_rfl))^[t]
        (⟨0, Nat.zero_lt_succ p.len⟩, initRegs) = (Fin.last p.len, cfg.2) :=
      Prod.ext ht rfl
    have hrun := RProg.compile_bwd p p.maxReg le_rfl t initRegs cfg.2 hcfg
    rw [hext] at hrun
    exact ⟨regExtend cfg.2, hrun⟩
  · rintro ⟨s', hrun⟩
    rw [← hext] at hrun
    have hs' : s' = regExtend (regRestrict p.maxReg s') :=
      (regExtend_restrict_of_frame le_rfl hrun).symm
    obtain ⟨t, ht⟩ := RProg.compile_fwd hrun p.maxReg le_rfl initRegs
      (regRestrict p.maxReg s') rfl hs'
    exact ⟨t, congrArg Prod.fst ht⟩

end RProgDef

section Macros

private def zeroReg (r : ℕ) : RProg := .loop r .nop

private theorem zeroReg_runs (r : ℕ) (s : ℕ → ℕ) :
    RProg.Runs (zeroReg r) s (Function.update s r 0) := by
  generalize hk : s r = k
  induction k generalizing s with
  | zero =>
    have hupd : Function.update s r 0 = s := by
      funext i
      by_cases h : i = r
      · subst h; simp [hk]
      · simp [Function.update_of_ne h]
    rw [hupd]
    exact .loop_zero hk
  | succ k ih =>
    have hsub := ih (Function.update s r k) (by simp)
    have hupd : Function.update (Function.update s r k) r 0 = Function.update s r 0 := by
      funext i
      by_cases h : i = r
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hupd] at hsub
    exact .loop_succ hk (.nop _) hsub

private def addMove (src dst : ℕ) : RProg := .loop src (.inc dst)

private theorem addMove_runs {src dst : ℕ} (hne : src ≠ dst) (s : ℕ → ℕ) :
    RProg.Runs (addMove src dst) s
      (Function.update (Function.update s src 0) dst (s dst + s src)) := by
  generalize hk : s src = k
  induction k generalizing s with
  | zero =>
    have heq : Function.update (Function.update s src 0) dst (s dst + 0) = s := by
      funext i
      by_cases hd : i = dst
      · subst hd; simp
      · by_cases hs : i = src
        · subst hs; simp [Function.update_of_ne hd, hk]
        · simp [Function.update_of_ne hd, Function.update_of_ne hs]
    rw [heq]
    exact .loop_zero hk
  | succ k ih =>
    let s₁ := Function.update s src k
    let s₂ := Function.update s₁ dst (s₁ dst + 1)
    have hs₂_src : s₂ src = k := by simp [s₂, s₁, Function.update_of_ne hne]
    have hs₂_dst : s₂ dst = s dst + 1 := by
      simp [s₂, s₁, Function.update_of_ne hne.symm]
    have hsub := ih s₂ hs₂_src
    have heq : Function.update (Function.update s₂ src 0) dst (s₂ dst + k) =
        Function.update (Function.update s src 0) dst (s dst + (k + 1)) := by
      funext i
      by_cases hd : i = dst
      · subst hd; simp [hs₂_dst]; omega
      · by_cases hs : i = src
        · subst hs; simp [Function.update_of_ne hd]
        · simp [s₂, s₁, Function.update_of_ne hd, Function.update_of_ne hs]
    rw [heq] at hsub
    exact .loop_succ hk (.inc dst s₁) hsub

private def addMove2 (src dst₁ dst₂ : ℕ) : RProg :=
  .loop src (.seq (.inc dst₁) (.inc dst₂))

private theorem addMove2_runs {src dst₁ dst₂ : ℕ}
    (h1 : src ≠ dst₁) (h2 : src ≠ dst₂) (h12 : dst₁ ≠ dst₂) (s : ℕ → ℕ) :
    RProg.Runs (addMove2 src dst₁ dst₂) s
      (Function.update
        (Function.update (Function.update s src 0) dst₁ (s dst₁ + s src))
        dst₂ (s dst₂ + s src)) := by
  generalize hk : s src = k
  induction k generalizing s with
  | zero =>
    have heq : Function.update
        (Function.update (Function.update s src 0) dst₁ (s dst₁ + 0))
        dst₂ (s dst₂ + 0) = s := by
      funext i
      by_cases h₂ : i = dst₂
      · subst h₂; simp
      · by_cases h₁ : i = dst₁
        · subst h₁; simp [Function.update_of_ne h₂]
        · by_cases hs : i = src
          · subst hs; simp [Function.update_of_ne h₂, Function.update_of_ne h₁, hk]
          · simp [Function.update_of_ne h₂, Function.update_of_ne h₁, Function.update_of_ne hs]
    rw [heq]
    exact .loop_zero hk
  | succ k ih =>
    let s₁ := Function.update s src k
    let s₂ := Function.update s₁ dst₁ (s₁ dst₁ + 1)
    let s₃ := Function.update s₂ dst₂ (s₂ dst₂ + 1)
    have hs₃_src : s₃ src = k := by
      simp [s₃, s₂, s₁, Function.update_of_ne h2, Function.update_of_ne h1]
    have hs₃_dst₁ : s₃ dst₁ = s dst₁ + 1 := by
      simp [s₃, s₂, s₁, Function.update_of_ne h12, Function.update_of_ne h1.symm]
    have hs₃_dst₂ : s₃ dst₂ = s dst₂ + 1 := by
      simp [s₃, s₂, s₁, Function.update_of_ne h12.symm, Function.update_of_ne h2.symm]
    have hsub := ih s₃ hs₃_src
    have heq : Function.update
        (Function.update (Function.update s₃ src 0) dst₁ (s₃ dst₁ + k))
        dst₂ (s₃ dst₂ + k) =
        Function.update
          (Function.update (Function.update s src 0) dst₁ (s dst₁ + (k + 1)))
          dst₂ (s dst₂ + (k + 1)) := by
      funext i
      by_cases h₂ : i = dst₂
      · subst h₂; simp [hs₃_dst₂]; omega
      · by_cases h₁ : i = dst₁
        · subst h₁; simp [Function.update_of_ne h₂, hs₃_dst₁]; omega
        · by_cases hs : i = src
          · subst hs; simp [Function.update_of_ne h₂, Function.update_of_ne h₁]
          · simp [s₃, s₂, s₁, Function.update_of_ne h₂, Function.update_of_ne h₁,
              Function.update_of_ne hs]
    rw [heq] at hsub
    exact .loop_succ hk (.seq (.inc dst₁ s₁) (.inc dst₂ s₂)) hsub

private def moveReg (src dst : ℕ) : RProg :=
  .seq (zeroReg dst) (addMove src dst)

private theorem moveReg_runs {src dst : ℕ} (hne : src ≠ dst) (s : ℕ → ℕ) :
    RProg.Runs (moveReg src dst) s
      (Function.update (Function.update s src 0) dst (s src)) := by
  let s₁ := Function.update s dst 0
  have h1 := zeroReg_runs dst s
  have h2 := addMove_runs hne s₁
  have heq : Function.update (Function.update s₁ src 0) dst (s₁ dst + s₁ src) =
      Function.update (Function.update s src 0) dst (s src) := by
    funext i
    by_cases hd : i = dst
    · subst hd; simp [s₁, Function.update_of_ne hne]
    · by_cases hs : i = src
      · subst hs; simp [Function.update_of_ne hd]
      · simp [s₁, Function.update_of_ne hd, Function.update_of_ne hs]
  rw [heq] at h2
  exact .seq h1 h2

private def copyReg (src dst tmp : ℕ) : RProg :=
  .seq (zeroReg dst) (.seq (zeroReg tmp) (.seq (addMove2 src dst tmp) (addMove tmp src)))

private theorem copyReg_runs {src dst tmp : ℕ}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (s : ℕ → ℕ) :
    RProg.Runs (copyReg src dst tmp) s
      (Function.update (Function.update s dst (s src)) tmp 0) := by
  let s₁ := Function.update s dst 0
  let s₂ := Function.update s₁ tmp 0
  let s₃ := Function.update
    (Function.update (Function.update s₂ src 0) dst (s₂ dst + s₂ src))
    tmp (s₂ tmp + s₂ src)
  let s₄ := Function.update (Function.update s₃ tmp 0) src (s₃ src + s₃ tmp)
  have h1 := zeroReg_runs dst s
  have h2 := zeroReg_runs tmp s₁
  have h3 := addMove2_runs hsd hst hdt s₂
  have h4 := addMove_runs hst.symm s₃
  have hs₂_src : s₂ src = s src := by
    simp [s₂, s₁, Function.update_of_ne hst, Function.update_of_ne hsd]
  have hs₂_dst : s₂ dst = 0 := by simp [s₂, s₁, Function.update_of_ne hdt]
  have hs₂_tmp : s₂ tmp = 0 := by simp [s₂]
  have heq : s₄ = Function.update (Function.update s dst (s src)) tmp 0 := by
    funext i
    by_cases ht : i = tmp
    · subst ht; simp [s₄, Function.update_of_ne hst.symm]
    · by_cases hs : i = src
      · subst hs
        simp [s₄, s₃, hs₂_src, hs₂_tmp, Function.update_of_ne ht,
          Function.update_of_ne hsd]
      · by_cases hd : i = dst
        · subst hd
          simp [s₄, s₃, hs₂_src, hs₂_dst, Function.update_of_ne ht,
            Function.update_of_ne hsd.symm]
        · simp [s₄, s₃, s₂, s₁, Function.update_of_ne ht, Function.update_of_ne hs,
            Function.update_of_ne hd]
  change RProg.Runs (addMove tmp src) s₃ s₄ at h4
  rw [heq] at h4
  exact .seq h1 (.seq h2 (.seq h3 h4))

private def copyBlock (srcBase dstBase tmp : ℕ) : ℕ → RProg
  | 0 => .nop
  | k + 1 => .seq (copyBlock srcBase dstBase tmp k)
      (copyReg (srcBase + k) (dstBase + k) tmp)

private theorem copyBlock_runs (srcBase dstBase tmp len : ℕ)
    (h1 : srcBase + len ≤ dstBase) (h2 : dstBase + len ≤ tmp) (s : ℕ → ℕ) :
    ∃ s', RProg.Runs (copyBlock srcBase dstBase tmp len) s s' ∧
      (∀ j < len, s' (dstBase + j) = s (srcBase + j)) ∧
      (∀ i, i ≠ tmp → (i < dstBase ∨ dstBase + len ≤ i) → s' i = s i) := by
  induction len with
  | zero =>
    exact ⟨s, .nop s, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨s₁, hrun₁, hdst₁, hpres₁⟩ := ih (by omega) (by omega)
    have hsd : srcBase + k ≠ dstBase + k := by omega
    have hst : srcBase + k ≠ tmp := by omega
    have hdt : dstBase + k ≠ tmp := by omega
    have hrun₂ := copyReg_runs hsd hst hdt s₁
    refine ⟨_, .seq hrun₁ hrun₂, ?_, ?_⟩
    · intro j hj
      have hs₁_src : s₁ (srcBase + k) = s (srcBase + k) :=
        hpres₁ (srcBase + k) (by omega) (Or.inl (by omega))
      by_cases hEq : j = k
      · subst hEq
        simp [Function.update_of_ne hdt, hs₁_src]
      · have hne1 : dstBase + j ≠ tmp := by omega
        have hne2 : dstBase + j ≠ dstBase + k := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hdst₁ j (by omega)
    · intro i hit hi
      have hne : i ≠ dstBase + k := by omega
      rw [Function.update_of_ne hit, Function.update_of_ne hne]
      exact hpres₁ i hit (by omega)

end Macros

section PartrecToRProg

private def Computes (n : ℕ) (f : List.Vector ℕ n →. ℕ) (p : RProg) : Prop :=
  ∀ s : ℕ → ℕ,
    let v : List.Vector ℕ n := List.Vector.ofFn (fun i => s i.val)
    ((∃ s', RProg.Runs p s s') ↔ (f v).Dom) ∧
    (∀ s', RProg.Runs p s s' → s' n ∈ f v ∧ ∀ i < n, s' i = s i)

private theorem Computes.of_total {n : ℕ} {f : List.Vector ℕ n → ℕ} {p : RProg}
    (h : ∀ s : ℕ → ℕ, ∃ s', RProg.Runs p s s' ∧
      s' n = f (List.Vector.ofFn fun i => s i.val) ∧ ∀ i < n, s' i = s i) :
    Computes n (fun v => Part.some (f v)) p := by
  intro s
  obtain ⟨s', hrun, hout, hpres⟩ := h s
  refine ⟨⟨fun _ => trivial, fun _ => ⟨s', hrun⟩⟩, fun s'' hrun'' => ?_⟩
  cases RProg.Runs.det hrun'' hrun
  exact ⟨Part.mem_some_iff.2 hout, hpres⟩

private theorem Computes.shift_spec {n : ℕ} {f : List.Vector ℕ n →. ℕ} {p : RProg}
    (hp : Computes n f p) (k : ℕ) (s : ℕ → ℕ) :
    let v : List.Vector ℕ n := List.Vector.ofFn (fun i => s (i.val + k))
    ((∃ s', RProg.Runs (p.shift k) s s') ↔ (f v).Dom) ∧
    (∀ s', RProg.Runs (p.shift k) s s' →
      s' (n + k) ∈ f v ∧ ∀ i < k + n, s' i = s i) := by
  intro v
  have hspec := hp (fun i => s (i + k))
  constructor
  · constructor
    · rintro ⟨s', hrun⟩
      obtain ⟨_, hrun'⟩ := RProg.Runs.shift_mp hrun
      exact hspec.1.1 ⟨_, hrun'⟩
    · intro hdom
      obtain ⟨t', ht'⟩ := hspec.1.2 hdom
      exact ⟨_, RProg.Runs.shift_mpr ht' s (fun _ => rfl)⟩
  · intro s' hrun
    obtain ⟨hpres_lo, hrun'⟩ := RProg.Runs.shift_mp hrun
    obtain ⟨hout, hpres_hi⟩ := hspec.2 _ hrun'
    refine ⟨hout, fun i hi => ?_⟩
    by_cases hlt : i < k
    · exact hpres_lo i hlt
    · have hsub : i - k < n := by omega
      have := hpres_hi (i - k) hsub
      simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hlt)] using this

private theorem Computes.zero :
    Computes 0 (fun _ => Part.some 0) (zeroReg 0) :=
  Computes.of_total fun s =>
    ⟨Function.update s 0 0, zeroReg_runs 0 s, by simp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

private theorem Computes.succ :
    Computes 1 (fun v => Part.some (Nat.succ v.head)) (.seq (copyReg 0 1 2) (.inc 1)) :=
  Computes.of_total fun s => by
    let s₁ := Function.update (Function.update s 1 (s 0)) 2 0
    have h1 := copyReg_runs (by omega : 0 ≠ 1) (by omega : 0 ≠ 2) (by omega : 1 ≠ 2) s
    have h2 := RProg.Runs.inc 1 s₁
    refine ⟨_, .seq h1 h2, ?_, ?_⟩
    · simp only [s₁, Function.update_self, Function.update_of_ne (by omega : 1 ≠ 2)]
      rw [← List.Vector.get_zero, List.Vector.get_ofFn]
      rfl
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [s₁]

private theorem Computes.get {n : ℕ} (j : Fin n) :
    Computes n (fun v => Part.some (v.get j)) (copyReg j.val n (n + 1)) :=
  Computes.of_total fun s => by
    have h1 : j.val ≠ n := by omega
    have h2 : j.val ≠ n + 1 := by omega
    have h3 : n ≠ n + 1 := by omega
    refine ⟨_, copyReg_runs h1 h2 h3 s, ?_, ?_⟩
    · simp [List.Vector.get_ofFn]
    · intro i hi
      have hne1 : i ≠ n + 1 := by omega
      have hne2 : i ≠ n := by omega
      simp [Function.update_of_ne hne1, Function.update_of_ne hne2]

private theorem mem_mOfFn_part {n : ℕ} {g : Fin n → Part ℕ} {w : List.Vector ℕ n} :
    w ∈ List.Vector.mOfFn g ↔ ∀ i : Fin n, w.get i ∈ g i := by
  induction n with
  | zero =>
    have hw : w = List.Vector.nil := List.Vector.eq_nil w
    subst hw
    simp [List.Vector.mOfFn]
  | succ n ih =>
    cases w using List.Vector.casesOn with
    | cons a tl =>
      have hdef : List.Vector.mOfFn g =
          Part.bind (g 0) fun x =>
            Part.bind (List.Vector.mOfFn fun i => g i.succ) fun v => Part.some (x ::ᵥ v) := rfl
      rw [hdef, Part.mem_bind_iff, Fin.forall_fin_succ]
      simp only [Part.mem_bind_iff, Part.mem_some_iff, List.Vector.get_cons_zero,
        List.Vector.get_cons_succ]
      constructor
      · rintro ⟨a', ha', tl', htl', heq⟩
        have h1 : a = a' := by
          have := congrArg List.Vector.head heq
          simpa using this
        have h2 : tl = tl' := by
          have := congrArg List.Vector.tail heq
          simpa using this
        subst h1; subst h2
        exact ⟨ha', ih.1 htl'⟩
      · rintro ⟨ha, htl⟩
        exact ⟨a, ha, tl, ih.2 htl, rfl⟩

private def compEvalArgs (m n : ℕ) (pg : Fin n → RProg) : ∀ k ≤ n, RProg
  | 0, _ => .nop
  | k + 1, hk =>
    let W := m + n + 1
    .seq (compEvalArgs m n pg k (Nat.le_of_succ_le hk))
      (.seq (copyBlock 0 W (W + m) m)
        (.seq ((pg ⟨k, hk⟩).shift W)
          (moveReg (W + m) (m + 1 + k))))

private theorem compEvalArgs_spec {m n : ℕ}
    {g : Fin n → List.Vector ℕ m →. ℕ} {pg : Fin n → RProg}
    (hg : ∀ i : Fin n, Computes m (g i) (pg i))
    (k : ℕ) (hk : k ≤ n) (s : ℕ → ℕ) :
    let v : List.Vector ℕ m := List.Vector.ofFn (fun i => s i.val)
    ((∃ s', RProg.Runs (compEvalArgs m n pg k hk) s s') ↔
      ∀ j : Fin n, j.val < k → (g j v).Dom) ∧
    (∀ s', RProg.Runs (compEvalArgs m n pg k hk) s s' →
      (∀ i < m, s' i = s i) ∧
      (∀ j : Fin n, j.val < k → s' (m + 1 + j.val) ∈ g j v)) := by
  intro v
  induction k with
  | zero =>
    refine ⟨⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ => ⟨s, .nop s⟩⟩, ?_⟩
    intro s' hrun
    cases hrun
    exact ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    let W := m + n + 1
    have ih' := ih (Nat.le_of_succ_le hk)
    let stepProg : RProg :=
      .seq (copyBlock 0 W (W + m) m)
        (.seq ((pg ⟨k, hk⟩).shift W) (moveReg (W + m) (m + 1 + k)))
    have hstep_spec : ∀ s₁ : ℕ → ℕ, (∀ i < m, s₁ i = s i) →
        ((∃ s', RProg.Runs stepProg s₁ s') ↔ (g ⟨k, hk⟩ v).Dom) ∧
        (∀ s', RProg.Runs stepProg s₁ s' →
          (∀ i < m, s' i = s₁ i) ∧
          (∀ j < k, s' (m + 1 + j) = s₁ (m + 1 + j)) ∧
          s' (m + 1 + k) ∈ g ⟨k, hk⟩ v) := by
      intro s₁ hs₁
      obtain ⟨s₂, hcopy, hcopy_dst, hcopy_pres⟩ :=
        copyBlock_runs 0 W (W + m) m (by omega) (by omega) s₁
      have hv₂ : List.Vector.ofFn (fun i : Fin m => s₂ (i.val + W)) = v := by
        ext i
        rw [List.Vector.get_ofFn, List.Vector.get_ofFn]
        have hadd : i.val + W = W + i.val := Nat.add_comm _ _
        rw [hadd, hcopy_dst i.val i.isLt, Nat.zero_add, hs₁ i.val i.isLt]
      have hsh := Computes.shift_spec (hg ⟨k, hk⟩) W s₂
      rw [hv₂] at hsh
      have hne_mv : W + m ≠ m + 1 + k := by omega
      constructor
      · constructor
        · rintro ⟨s', hrun⟩
          rw [RProg.Runs.seq_of_left hcopy] at hrun
          obtain ⟨s₃, hrun_g, _⟩ := RProg.Runs.seq_iff.1 hrun
          exact hsh.1.1 ⟨s₃, hrun_g⟩
        · intro hdom
          obtain ⟨s₃, hrun_g⟩ := hsh.1.2 hdom
          exact ⟨_, .seq hcopy (.seq hrun_g (moveReg_runs hne_mv s₃))⟩
      · intro s' hrun
        rw [RProg.Runs.seq_of_left hcopy] at hrun
        obtain ⟨s₃, hrun_g, hrun_mv⟩ := RProg.Runs.seq_iff.1 hrun
        obtain ⟨hg_out, hg_pres⟩ := hsh.2 s₃ hrun_g
        have hs'_eq := RProg.Runs.det hrun_mv (moveReg_runs hne_mv s₃)
        subst hs'_eq
        have hWm : m + W = W + m := Nat.add_comm _ _
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          have h1 : i ≠ m + 1 + k := by omega
          have h2 : i ≠ W + m := by omega
          rw [Function.update_of_ne h1, Function.update_of_ne h2, hg_pres i (by omega)]
          exact hcopy_pres i (by omega) (Or.inl (by omega))
        · intro j hj
          have h1 : m + 1 + j ≠ m + 1 + k := by omega
          have h2 : m + 1 + j ≠ W + m := by omega
          rw [Function.update_of_ne h1, Function.update_of_ne h2, hg_pres (m + 1 + j) (by omega)]
          exact hcopy_pres (m + 1 + j) (by omega) (Or.inl (by omega))
        · simp only [Function.update_self]
          rw [← hWm]
          exact hg_out
    constructor
    · constructor
      · rintro ⟨s', hrun⟩
        obtain ⟨s₁, hrun₁, hrun₂⟩ := RProg.Runs.seq_iff.1 hrun
        have hdom_prev := ih'.1.1 ⟨s₁, hrun₁⟩
        obtain ⟨hs₁_pres, _⟩ := ih'.2 s₁ hrun₁
        have hdom_k := (hstep_spec s₁ hs₁_pres).1.1 ⟨s', hrun₂⟩
        intro j hj
        by_cases hEq : j.val = k
        · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hEq
          rw [hj_eq]
          exact hdom_k
        · exact hdom_prev j (by omega)
      · intro hdom
        have hdom_prev : ∀ j : Fin n, j.val < k → (g j v).Dom :=
          fun j hj => hdom j (Nat.lt_succ_of_lt hj)
        obtain ⟨s₁, hrun₁⟩ := ih'.1.2 hdom_prev
        obtain ⟨hs₁_pres, _⟩ := ih'.2 s₁ hrun₁
        obtain ⟨s', hrun₂⟩ := (hstep_spec s₁ hs₁_pres).1.2 (hdom ⟨k, hk⟩ (Nat.lt_succ_self k))
        exact ⟨s', .seq hrun₁ hrun₂⟩
    · intro s' hrun
      obtain ⟨s₁, hrun₁, hrun₂⟩ := RProg.Runs.seq_iff.1 hrun
      obtain ⟨hs₁_pres, hs₁_vals⟩ := ih'.2 s₁ hrun₁
      obtain ⟨hs'_pres, hs'_keep, hs'_k⟩ := (hstep_spec s₁ hs₁_pres).2 s' hrun₂
      refine ⟨fun i hi => (hs'_pres i hi).trans (hs₁_pres i hi), fun j hj => ?_⟩
      by_cases hEq : j.val = k
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hEq
        subst hj_eq
        exact hs'_k
      · rw [hs'_keep j.val (by omega)]
        exact hs₁_vals j (by omega)

private theorem Computes.comp {m n : ℕ}
    {f : List.Vector ℕ n →. ℕ} {g : Fin n → List.Vector ℕ m →. ℕ}
    {pf : RProg} {pg : Fin n → RProg}
    (hf : Computes n f pf) (hg : ∀ i : Fin n, Computes m (g i) (pg i)) :
    Computes m (fun v => (List.Vector.mOfFn fun i => g i v) >>= f)
      (.seq (compEvalArgs m n pg n le_rfl)
        (.seq (pf.shift (m + 1)) (moveReg (m + n + 1) m))) := by
  intro s
  let v : List.Vector ℕ m := List.Vector.ofFn (fun i => s i.val)
  have hargs := compEvalArgs_spec hg n le_rfl s
  have hne_mv : m + n + 1 ≠ m := by omega
  have hidx : n + (m + 1) = m + n + 1 := by omega
  constructor
  · constructor
    · rintro ⟨s', hrun⟩
      obtain ⟨s₁, hrun₁, hrun₂⟩ := RProg.Runs.seq_iff.1 hrun
      obtain ⟨s₂, hrun_f, _⟩ := RProg.Runs.seq_iff.1 hrun₂
      obtain ⟨_, hs₁_vals⟩ := hargs.2 s₁ hrun₁
      let w : List.Vector ℕ n := List.Vector.ofFn (fun j => s₁ (j.val + (m + 1)))
      have hw_mem : w ∈ List.Vector.mOfFn (fun j => g j v) := by
        rw [mem_mOfFn_part]
        intro j
        rw [List.Vector.get_ofFn, Nat.add_comm j.val (m + 1)]
        exact hs₁_vals j j.isLt
      have hf_dom : (f w).Dom := (Computes.shift_spec hf (m + 1) s₁).1.1 ⟨s₂, hrun_f⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hf_dom
      exact Part.dom_iff_mem.2 ⟨y, Part.mem_bind_iff.2 ⟨w, hw_mem, hy⟩⟩
    · intro hdom
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
      obtain ⟨w, hw_mem, hy_f⟩ := Part.mem_bind_iff.1 hy
      have hw_get := mem_mOfFn_part.1 hw_mem
      have hdom_args : ∀ j : Fin n, j.val < n → (g j v).Dom :=
        fun j _ => Part.dom_iff_mem.2 ⟨w.get j, hw_get j⟩
      obtain ⟨s₁, hrun₁⟩ := hargs.1.2 hdom_args
      obtain ⟨_, hs₁_vals⟩ := hargs.2 s₁ hrun₁
      have hw_eq : List.Vector.ofFn (fun j : Fin n => s₁ (j.val + (m + 1))) = w := by
        ext j
        rw [List.Vector.get_ofFn, Nat.add_comm j.val (m + 1)]
        exact Part.mem_unique (hs₁_vals j j.isLt) (hw_get j)
      have hsh := Computes.shift_spec hf (m + 1) s₁
      rw [hw_eq] at hsh
      obtain ⟨s₂, hrun_f⟩ := hsh.1.2 (Part.dom_iff_mem.2 ⟨y, hy_f⟩)
      exact ⟨_, .seq hrun₁ (.seq hrun_f (moveReg_runs hne_mv s₂))⟩
  · intro s' hrun
    obtain ⟨s₁, hrun₁, hrun₂⟩ := RProg.Runs.seq_iff.1 hrun
    obtain ⟨s₂, hrun_f, hrun_mv⟩ := RProg.Runs.seq_iff.1 hrun₂
    obtain ⟨hs₁_pres, hs₁_vals⟩ := hargs.2 s₁ hrun₁
    obtain ⟨hf_out, hf_pres⟩ := (Computes.shift_spec hf (m + 1) s₁).2 s₂ hrun_f
    have hs'_eq := RProg.Runs.det hrun_mv (moveReg_runs hne_mv s₂)
    subst hs'_eq
    let w : List.Vector ℕ n := List.Vector.ofFn (fun j => s₁ (j.val + (m + 1)))
    have hw_mem : w ∈ List.Vector.mOfFn (fun j => g j v) := by
      rw [mem_mOfFn_part]
      intro j
      rw [List.Vector.get_ofFn, Nat.add_comm j.val (m + 1)]
      exact hs₁_vals j j.isLt
    refine ⟨?_, ?_⟩
    · simp only [Function.update_self]
      rw [← hidx]
      exact Part.mem_bind_iff.2 ⟨w, hw_mem, hf_out⟩
    · intro i hi
      have h1 : i ≠ m := by omega
      have h2 : i ≠ m + n + 1 := by omega
      rw [Function.update_of_ne h1, Function.update_of_ne h2, hf_pres i (by omega)]
      exact hs₁_pres i hi

private def precVal {n : ℕ} (f : List.Vector ℕ n → ℕ)
    (g : List.Vector ℕ (n + 2) → ℕ) (tl : List.Vector ℕ n) : ℕ → ℕ
  | 0 => f tl
  | y + 1 => g (y ::ᵥ precVal f g tl y ::ᵥ tl)

private theorem precVal_eq_rec {n : ℕ} (f : List.Vector ℕ n → ℕ)
    (g : List.Vector ℕ (n + 2) → ℕ) (tl : List.Vector ℕ n) (k : ℕ) :
    precVal f g tl k = k.rec (f tl) fun y ih => g (y ::ᵥ ih ::ᵥ tl) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [precVal, ih]

private theorem Computes.prec {n : ℕ}
    {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    {pf pg : RProg}
    (hf : Computes n (fun v => Part.some (f v)) pf)
    (hg : Computes (n + 2) (fun v => Part.some (g v)) pg) :
    let B := n + 3
    let body := .seq (pg.shift B) (.seq (moveReg (B + n + 2) (B + 1)) (.inc B))
    let prog :=
      .seq (pf.shift 1)
        (.seq (moveReg (n + 1) (B + 1))
          (.seq (zeroReg B)
            (.seq (copyBlock 1 (B + 2) (B + n + 2) n)
              (.seq (copyReg 0 (n + 2) (B + n + 2))
                (.seq (.loop (n + 2) body)
                  (moveReg (B + 1) (n + 1)))))))
    Computes (n + 1)
      (fun v => Part.some (v.head.rec (f v.tail) fun y ih => g (y ::ᵥ ih ::ᵥ v.tail)))
      prog := by
  intro B body prog
  refine Computes.of_total fun s => ?_
  let v : List.Vector ℕ (n + 1) := List.Vector.ofFn (fun i => s i.val)
  let tl : List.Vector ℕ n := v.tail
  have htl_get : ∀ j : Fin n, tl.get j = s (1 + j.val) := by
    intro j
    simp [tl, v, Nat.add_comm]
  have hhead : v.head = s 0 := by
    rw [← List.Vector.get_zero]
    simp [v]
  have hsh_f := Computes.shift_spec hf 1 s
  have hv_f : List.Vector.ofFn (fun i : Fin n => s (i.val + 1)) = tl := by
    ext j
    rw [List.Vector.get_ofFn, htl_get j, Nat.add_comm]
  rw [hv_f] at hsh_f
  obtain ⟨s₁, hrun₁⟩ := hsh_f.1.2 trivial
  obtain ⟨hs₁_out, hs₁_pres⟩ := hsh_f.2 s₁ hrun₁
  have hs₁_val : s₁ (n + 1) = f tl := Part.mem_some_iff.1 hs₁_out
  have hrun₂ := moveReg_runs (by omega : n + 1 ≠ B + 1) s₁
  let s₂ := Function.update (Function.update s₁ (n + 1) 0) (B + 1) (s₁ (n + 1))
  have hrun₃ := zeroReg_runs B s₂
  let s₃ := Function.update s₂ B 0
  obtain ⟨s₄, hrun₄, hs₄_dst, hs₄_pres⟩ :=
    copyBlock_runs 1 (B + 2) (B + n + 2) n (by omega) (by omega) s₃
  have hrun₅ := copyReg_runs (by omega : 0 ≠ n + 2) (by omega : 0 ≠ B + n + 2)
    (by omega : n + 2 ≠ B + n + 2) s₄
  let s₅ := Function.update (Function.update s₄ (n + 2) (s₄ 0)) (B + n + 2) 0
  have hloop_spec : ∀ (cnt y : ℕ) (st : ℕ → ℕ),
      st (n + 2) = cnt →
      st B = y →
      st (B + 1) = precVal f g tl y →
      (∀ j : Fin n, st (B + 2 + j.val) = tl.get j) →
      ∃ st', RProg.Runs (.loop (n + 2) body) st st' ∧
        st' (B + 1) = precVal f g tl (y + cnt) ∧
        (∀ i < n + 1, st' i = st i) := by
    intro cnt
    induction cnt with
    | zero =>
      intro y st hcnt _ hih _
      exact ⟨st, .loop_zero hcnt, by simpa using hih, fun _ _ => rfl⟩
    | succ cnt ih_cnt =>
      intro y st hcnt hy hih htl
      let st_dec := Function.update st (n + 2) cnt
      have hsh_g := Computes.shift_spec hg B st_dec
      have hv_g : List.Vector.ofFn (fun i : Fin (n + 2) => st_dec (i.val + B)) =
          y ::ᵥ precVal f g tl y ::ᵥ tl := by
        ext i
        rw [List.Vector.get_ofFn]
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
        · simp only [Fin.val_zero, Nat.zero_add, List.Vector.get_cons_zero, st_dec]
          have hne : B ≠ n + 2 := by omega
          rw [Function.update_of_ne hne, hy]
        · simp only [Fin.val_succ, Fin.val_zero, List.Vector.get_cons_succ,
            List.Vector.get_cons_zero, st_dec]
          have hne : 1 + B ≠ n + 2 := by omega
          have hadd : 1 + B = B + 1 := Nat.add_comm 1 B
          rw [Function.update_of_ne hne, hadd, hih]
        · simp only [Fin.val_succ, List.Vector.get_cons_succ, st_dec]
          have hne : k.val + 1 + 1 + B ≠ n + 2 := by omega
          have hadd : k.val + 1 + 1 + B = B + 2 + k.val := by omega
          rw [Function.update_of_ne hne, hadd, htl k]
      rw [hv_g] at hsh_g
      obtain ⟨st₁, hrun_g⟩ := hsh_g.1.2 trivial
      obtain ⟨hst₁_out, hst₁_pres⟩ := hsh_g.2 st₁ hrun_g
      have hst₁_val : st₁ (B + n + 2) = g (y ::ᵥ precVal f g tl y ::ᵥ tl) := by
        have hidx : n + 2 + B = B + n + 2 := by omega
        rw [← hidx]
        exact Part.mem_some_iff.1 hst₁_out
      have hrun_mv := moveReg_runs (by omega : B + n + 2 ≠ B + 1) st₁
      let st₂ := Function.update (Function.update st₁ (B + n + 2) 0) (B + 1) (st₁ (B + n + 2))
      have hrun_inc := RProg.Runs.inc B st₂
      let st₃ := Function.update st₂ B (st₂ B + 1)
      have hbody_run : RProg.Runs body st_dec st₃ := .seq hrun_g (.seq hrun_mv hrun_inc)
      have hst₃_cnt : st₃ (n + 2) = cnt := by
        have h1 : n + 2 ≠ B := by omega
        have h2 : n + 2 ≠ B + 1 := by omega
        have h3 : n + 2 ≠ B + n + 2 := by omega
        dsimp only [st₃, st₂]
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
          hst₁_pres (n + 2) (by omega)]
        simp [st_dec]
      have hst₃_y : st₃ B = y + 1 := by
        have h1 : B ≠ B + 1 := by omega
        have h2 : B ≠ B + n + 2 := by omega
        have h3 : B ≠ n + 2 := by omega
        simp only [st₃, Function.update_self, st₂, Function.update_of_ne h1,
          Function.update_of_ne h2]
        rw [hst₁_pres B (by omega)]
        dsimp only [st_dec]
        rw [Function.update_of_ne h3, hy]
      have hst₃_ih : st₃ (B + 1) = precVal f g tl (y + 1) := by
        have h1 : B + 1 ≠ B := by omega
        simp only [st₃, Function.update_of_ne h1, st₂, Function.update_self, hst₁_val, precVal]
      have hst₃_tl : ∀ j : Fin n, st₃ (B + 2 + j.val) = tl.get j := by
        intro j
        have h1 : B + 2 + j.val ≠ B := by omega
        have h2 : B + 2 + j.val ≠ B + 1 := by omega
        have h3 : B + 2 + j.val ≠ B + n + 2 := by omega
        have h4 : B + 2 + j.val ≠ n + 2 := by omega
        dsimp only [st₃, st₂]
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
          hst₁_pres (B + 2 + j.val) (by omega)]
        dsimp only [st_dec]
        rw [Function.update_of_ne h4]
        exact htl j
      obtain ⟨st', hrun_rest, hst'_ih, hst'_pres⟩ :=
        ih_cnt (y + 1) st₃ hst₃_cnt hst₃_y hst₃_ih hst₃_tl
      refine ⟨st', .loop_succ hcnt hbody_run hrun_rest, ?_, ?_⟩
      · have hadd : y + 1 + cnt = y + (cnt + 1) := by omega
        rwa [hadd] at hst'_ih
      · intro i hi
        have h1 : i ≠ B := by omega
        have h2 : i ≠ B + 1 := by omega
        have h3 : i ≠ B + n + 2 := by omega
        have h4 : i ≠ n + 2 := by omega
        rw [hst'_pres i hi]
        dsimp only [st₃, st₂]
        rw [Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3, hst₁_pres i (by omega)]
        dsimp only [st_dec]
        rw [Function.update_of_ne h4]
  have hs₅_pres_in : ∀ i < n + 1, s₅ i = s i := by
    intro i hi
    have h1 : i ≠ B + n + 2 := by omega
    have h2 : i ≠ n + 2 := by omega
    have h3 : i ≠ B := by omega
    have h4 : i ≠ B + 1 := by omega
    have h5 : i ≠ n + 1 := by omega
    dsimp only [s₅]
    rw [Function.update_of_ne h1, Function.update_of_ne h2,
      hs₄_pres i (by omega) (Or.inl (by omega))]
    dsimp only [s₃, s₂]
    rw [Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5,
      hs₁_pres i (by omega)]
  have hs₅_cnt : s₅ (n + 2) = s 0 := by
    have h1 : n + 2 ≠ B + n + 2 := by omega
    have h2 : 0 ≠ B := by omega
    have h3 : 0 ≠ B + 1 := by omega
    have h4 : 0 ≠ n + 1 := by omega
    simp only [s₅, Function.update_of_ne h1, Function.update_self]
    rw [hs₄_pres 0 (by omega) (Or.inl (by omega))]
    dsimp only [s₃, s₂]
    rw [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4,
      hs₁_pres 0 (by omega)]
  have hs₅_y : s₅ B = 0 := by
    have h1 : B ≠ B + n + 2 := by omega
    have h2 : B ≠ n + 2 := by omega
    dsimp only [s₅]
    rw [Function.update_of_ne h1, Function.update_of_ne h2,
      hs₄_pres B (by omega) (Or.inl (by omega))]
    simp [s₃]
  have hs₅_ih : s₅ (B + 1) = precVal f g tl 0 := by
    have h1 : B + 1 ≠ B + n + 2 := by omega
    have h2 : B + 1 ≠ n + 2 := by omega
    have h3 : B + 1 ≠ B := by omega
    dsimp only [s₅]
    rw [Function.update_of_ne h1, Function.update_of_ne h2,
      hs₄_pres (B + 1) (by omega) (Or.inl (by omega))]
    dsimp only [s₃]
    rw [Function.update_of_ne h3]
    simp [s₂, hs₁_val, precVal]
  have hs₅_tl : ∀ j : Fin n, s₅ (B + 2 + j.val) = tl.get j := by
    intro j
    have h1 : B + 2 + j.val ≠ B + n + 2 := by omega
    have h2 : B + 2 + j.val ≠ n + 2 := by omega
    have h3 : 1 + j.val ≠ B := by omega
    have h4 : 1 + j.val ≠ B + 1 := by omega
    have h5 : 1 + j.val ≠ n + 1 := by omega
    dsimp only [s₅]
    rw [Function.update_of_ne h1, Function.update_of_ne h2, hs₄_dst j.val j.isLt]
    dsimp only [s₃, s₂]
    rw [Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5,
      hs₁_pres (1 + j.val) (by omega), htl_get j]
  obtain ⟨s₆, hrun₆, hs₆_ih, hs₆_pres⟩ := hloop_spec (s 0) 0 s₅ hs₅_cnt hs₅_y hs₅_ih hs₅_tl
  have hrun₇ := moveReg_runs (by omega : B + 1 ≠ n + 1) s₆
  refine ⟨_, .seq hrun₁ (.seq hrun₂ (.seq hrun₃ (.seq hrun₄ (.seq hrun₅ (.seq hrun₆ hrun₇))))),
    ?_, ?_⟩
  · simp only [Function.update_self]
    rw [hs₆_ih, Nat.zero_add, ← hhead, precVal_eq_rec]
  · intro i hi
    have h1 : i ≠ n + 1 := by omega
    have h2 : i ≠ B + 1 := by omega
    rw [Function.update_of_ne h1, Function.update_of_ne h2, hs₆_pres i hi, hs₅_pres_in i hi]

private theorem Computes.of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : Nat.Primrec' f) : ∃ p, Computes n (fun v => Part.some (f v)) p := by
  induction hf with
  | zero => exact ⟨_, Computes.zero⟩
  | succ => exact ⟨_, Computes.succ⟩
  | get i => exact ⟨_, Computes.get i⟩
  | @comp m' n' f' g _ _ ihf ihg =>
    obtain ⟨pf, hpf⟩ := ihf
    have hpg : ∀ i, ∃ p, Computes _ (fun v => Part.some (g i v)) p := ihg
    choose pg hpg_spec using hpg
    have hcomp := Computes.comp hpf hpg_spec
    have heq : (fun v => (List.Vector.mOfFn fun i => Part.some (g i v)) >>=
        fun w => Part.some (f' w)) = fun v => Part.some (f' (List.Vector.ofFn fun i => g i v)) := by
      funext v
      have hpure := List.Vector.mOfFn_pure (m := Part) (fun i => g i v)
      simp only [Part.pure_eq_some] at hpure
      rw [hpure]
      simp
    rw [heq] at hcomp
    exact ⟨_, hcomp⟩
  | prec _ _ ihf ihg =>
    obtain ⟨pf, hpf⟩ := ihf
    obtain ⟨pg, hpg⟩ := ihg
    exact ⟨_, Computes.prec hpf hpg⟩

private theorem Computes.rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ} {pf : RProg}
    (hf : Computes (n + 1) (fun v => Part.some (f v)) pf) :
    let B := n + 1
    let loopProg := RProg.loop (B + n + 1) (.seq (.inc B) (pf.shift B))
    let prog :=
      .seq (zeroReg B)
        (.seq (copyBlock 0 (B + 1) (B + n + 1) n)
          (.seq (pf.shift B)
            (.seq loopProg (moveReg B n))))
    Computes n (fun v => Nat.rfind fun k => Part.some (decide (f (k ::ᵥ v) = 0))) prog := by
  intro B loopProg prog s
  let v : List.Vector ℕ n := List.Vector.ofFn (fun i => s i.val)
  have hrun₁ := zeroReg_runs B s
  let s₁ := Function.update s B 0
  obtain ⟨s₂, hrun₂, hs₂_dst, hs₂_pres⟩ :=
    copyBlock_runs 0 (B + 1) (B + n + 1) n (by omega) (by omega) s₁
  have hs₂_in : ∀ i < n, s₂ i = s i := by
    intro i hi
    rw [hs₂_pres i (by omega) (Or.inl (by omega))]
    dsimp only [s₁]
    rw [Function.update_of_ne (by omega : i ≠ B)]
  have hs₂_k : s₂ B = 0 := by
    rw [hs₂_pres B (by omega) (Or.inl (by omega))]
    simp [s₁]
  have hs₂_v : ∀ j : Fin n, s₂ (B + 1 + j.val) = v.get j := by
    intro j
    rw [hs₂_dst j.val j.isLt, Nat.zero_add]
    dsimp only [s₁]
    rw [Function.update_of_ne (by omega : j.val ≠ B), List.Vector.get_ofFn]
  have hsh_init := Computes.shift_spec hf B s₂
  have hv_init : List.Vector.ofFn (fun i : Fin (n + 1) => s₂ (i.val + B)) = 0 ::ᵥ v := by
    ext i
    rw [List.Vector.get_ofFn]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hs₂_k]
    · have hadd : j.val + 1 + B = B + 1 + j.val := by omega
      simp only [Fin.val_succ, List.Vector.get_cons_succ, hadd, hs₂_v j]
  rw [hv_init] at hsh_init
  obtain ⟨s₃, hrun₃⟩ := hsh_init.1.2 trivial
  obtain ⟨hs₃_out, hs₃_pres⟩ := hsh_init.2 s₃ hrun₃
  have hs₃_res : s₃ (B + n + 1) = f (0 ::ᵥ v) := by
    have hidx : n + 1 + B = B + n + 1 := by omega
    rw [← hidx]
    exact Part.mem_some_iff.1 hs₃_out
  have hs₃_k : s₃ B = 0 := by rw [hs₃_pres B (by omega), hs₂_k]
  have hs₃_v : ∀ j : Fin n, s₃ (B + 1 + j.val) = v.get j := by
    intro j
    rw [hs₃_pres (B + 1 + j.val) (by omega), hs₂_v j]
  have hs₃_in : ∀ i < n, s₃ i = s i := by
    intro i hi
    rw [hs₃_pres i (by omega), hs₂_in i hi]
  have hstep_body : ∀ (k : ℕ) (st : ℕ → ℕ),
      st B = k → (∀ j : Fin n, st (B + 1 + j.val) = v.get j) →
      ∃ st', RProg.Runs (.seq (.inc B) (pf.shift B)) st st' ∧
        st' B = k + 1 ∧
        (∀ j : Fin n, st' (B + 1 + j.val) = v.get j) ∧
        st' (B + n + 1) = f ((k + 1) ::ᵥ v) ∧
        (∀ i < n, st' i = st i) := by
    intro k st hk hv_st
    let st₁ := Function.update st B (st B + 1)
    have hsh := Computes.shift_spec hf B st₁
    have hv_st₁ : List.Vector.ofFn (fun i : Fin (n + 1) => st₁ (i.val + B)) = (k + 1) ::ᵥ v := by
      ext i
      rw [List.Vector.get_ofFn]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [st₁, hk]
      · have hadd : j.val + 1 + B = B + 1 + j.val := by omega
        have hne : B + 1 + j.val ≠ B := by omega
        simp only [Fin.val_succ, List.Vector.get_cons_succ, hadd, st₁,
          Function.update_of_ne hne, hv_st j]
    rw [hv_st₁] at hsh
    obtain ⟨st', hrun_f⟩ := hsh.1.2 trivial
    obtain ⟨hst'_out, hst'_pres⟩ := hsh.2 st' hrun_f
    refine ⟨st', .seq (.inc B st) hrun_f, ?_, ?_, ?_, ?_⟩
    · rw [hst'_pres B (by omega)]
      simp [st₁, hk]
    · intro j
      rw [hst'_pres (B + 1 + j.val) (by omega)]
      dsimp only [st₁]
      rw [Function.update_of_ne (by omega : B + 1 + j.val ≠ B), hv_st j]
    · have hidx : n + 1 + B = B + n + 1 := by omega
      rw [← hidx]
      exact Part.mem_some_iff.1 hst'_out
    · intro i hi
      rw [hst'_pres i (by omega)]
      dsimp only [st₁]
      rw [Function.update_of_ne (by omega : i ≠ B)]
  have hloop_fwd : ∀ (d k : ℕ) (st : ℕ → ℕ),
      st B = k →
      (∀ j : Fin n, st (B + 1 + j.val) = v.get j) →
      st (B + n + 1) = f (k ::ᵥ v) →
      f ((k + d) ::ᵥ v) = 0 →
      ∃ st', RProg.Runs loopProg st st' := by
    intro d
    induction d with
    | zero =>
      intro k st _ _ hres hz
      exact ⟨st, .loop_zero (by simpa [hres] using hz)⟩
    | succ d ih =>
      intro k st hk hv_st hres hz
      by_cases hk0 : f (k ::ᵥ v) = 0
      · exact ⟨st, .loop_zero (by rw [hres, hk0])⟩
      · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        let st_dec := Function.update st (B + n + 1) r
        have hdec_k : st_dec B = k := by
          dsimp only [st_dec]
          rw [Function.update_of_ne (by omega : B ≠ B + n + 1), hk]
        have hdec_v : ∀ j : Fin n, st_dec (B + 1 + j.val) = v.get j := by
          intro j
          dsimp only [st_dec]
          rw [Function.update_of_ne (by omega : B + 1 + j.val ≠ B + n + 1), hv_st j]
        obtain ⟨st₁, hbody, hst₁_k, hst₁_v, hst₁_res, _⟩ := hstep_body k st_dec hdec_k hdec_v
        have hz' : f ((k + 1 + d) ::ᵥ v) = 0 := by
          have hadd : k + 1 + d = k + (d + 1) := by omega
          rwa [hadd]
        obtain ⟨st', hrest⟩ := ih (k + 1) st₁ hst₁_k hst₁_v hst₁_res hz'
        exact ⟨st', .loop_succ (hres.trans hr) hbody hrest⟩
  have hloop_bwd : ∀ {st st' : ℕ → ℕ}, RProg.Runs loopProg st st' →
      ∀ (k : ℕ),
        st B = k →
        (∀ j : Fin n, st (B + 1 + j.val) = v.get j) →
        st (B + n + 1) = f (k ::ᵥ v) →
        k ≤ st' B ∧ f (st' B ::ᵥ v) = 0 ∧
        (∀ m, k ≤ m → m < st' B → f (m ::ᵥ v) ≠ 0) ∧
        (∀ i < n, st' i = st i) := by
    intro st st' hrun
    generalize hq : loopProg = q at hrun
    induction hrun with
    | nop => simp [loopProg] at hq
    | inc => simp [loopProg] at hq
    | seq => simp [loopProg] at hq
    | loop_zero hz =>
      intro k hk _ hres
      have hreg : _ = B + n + 1 := (RProg.loop.inj hq).1.symm
      rw [hreg] at hz
      have hf0 : f (k ::ᵥ v) = 0 := hres.symm.trans hz
      exact ⟨by omega, by rw [hk, hf0], fun m hkm hlt => by omega, fun _ _ => rfl⟩
    | @loop_succ reg_l body_l s_a s_b s_c r_val hs_eq hbody hrest _ ih_rest =>
      have hq_inj := RProg.loop.inj hq
      obtain ⟨rfl, rfl⟩ := hq_inj
      intro k hk hv_st hres
      have hf_ne : f (k ::ᵥ v) ≠ 0 := by omega
      let st_dec := Function.update s_a (B + n + 1) r_val
      have hdec_k : st_dec B = k := by
        dsimp only [st_dec]
        rw [Function.update_of_ne (by omega : B ≠ B + n + 1), hk]
      have hdec_v : ∀ j : Fin n, st_dec (B + 1 + j.val) = v.get j := by
        intro j
        dsimp only [st_dec]
        rw [Function.update_of_ne (by omega : B + 1 + j.val ≠ B + n + 1), hv_st j]
      obtain ⟨st₁, hbody', hst₁_k, hst₁_v, hst₁_res, hst₁_in⟩ :=
        hstep_body k st_dec hdec_k hdec_v
      cases RProg.Runs.det hbody hbody'
      obtain ⟨hle, hf0, hmin, hin⟩ := ih_rest rfl (k + 1) hst₁_k hst₁_v hst₁_res
      refine ⟨by omega, hf0, ?_, ?_⟩
      · intro m hkm hlt
        by_cases hEq : m = k
        · subst hEq; exact hf_ne
        · exact hmin m (by omega) hlt
      · intro i hi
        rw [hin i hi, hst₁_in i hi]
        dsimp only [st_dec]
        rw [Function.update_of_ne (by omega : i ≠ B + n + 1)]
  have hne_mv : B ≠ n := by omega
  let pred : ℕ →. Bool := fun k => Part.some (decide (f (k ::ᵥ v) = 0))
  constructor
  · constructor
    · rintro ⟨s', hrun⟩
      rw [RProg.Runs.seq_of_left hrun₁, RProg.Runs.seq_of_left hrun₂,
        RProg.Runs.seq_of_left hrun₃] at hrun
      obtain ⟨s₄, hloop, _⟩ := RProg.Runs.seq_iff.1 hrun
      obtain ⟨_, hf0, _, _⟩ := hloop_bwd hloop 0 hs₃_k hs₃_v hs₃_res
      change (Nat.rfind pred).Dom
      rw [Nat.rfind_dom]
      exact ⟨s₄ B, by simp [pred, hf0], fun _ => trivial⟩
    · intro hdom
      change (Nat.rfind pred).Dom at hdom
      rw [Nat.rfind_dom] at hdom
      obtain ⟨m, hm, _⟩ := hdom
      have hfm : f (m ::ᵥ v) = 0 := by simpa [pred] using hm
      obtain ⟨s₄, hloop⟩ := hloop_fwd m 0 s₃ hs₃_k hs₃_v hs₃_res (by simpa using hfm)
      exact ⟨_, .seq hrun₁ (.seq hrun₂ (.seq hrun₃ (.seq hloop (moveReg_runs hne_mv s₄))))⟩
  · intro s' hrun
    rw [RProg.Runs.seq_of_left hrun₁, RProg.Runs.seq_of_left hrun₂,
      RProg.Runs.seq_of_left hrun₃] at hrun
    obtain ⟨s₄, hloop, hmv⟩ := RProg.Runs.seq_iff.1 hrun
    obtain ⟨_, hf0, hmin, hs₄_in⟩ := hloop_bwd hloop 0 hs₃_k hs₃_v hs₃_res
    have hs'_eq := RProg.Runs.det hmv (moveReg_runs hne_mv s₄)
    subst hs'_eq
    refine ⟨?_, ?_⟩
    · simp only [Function.update_self]
      change s₄ B ∈ Nat.rfind pred
      rw [Nat.mem_rfind]
      refine ⟨by simp [pred, hf0], ?_⟩
      intro m hm
      have hne := hmin m (Nat.zero_le m) hm
      simp [pred, hne]
    · intro i hi
      rw [Function.update_of_ne (by omega : i ≠ n),
        Function.update_of_ne (by omega : i ≠ B), hs₄_in i hi, hs₃_in i hi]

private theorem Computes.of_partrec' {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (hf : Nat.Partrec' f) : ∃ p, Computes n f p := by
  induction hf with
  | prim h => exact Computes.of_primrec' h
  | comp g _ _ ihf ihg =>
    obtain ⟨pf, hpf⟩ := ihf
    choose pg hpg using ihg
    exact ⟨_, Computes.comp hpf hpg⟩
  | rfind _ ih =>
    obtain ⟨pf, hpf⟩ := ih
    exact ⟨_, Computes.rfind hpf⟩

end PartrecToRProg

section UndecidableRM

private def univHalting : ℕ →. ℕ :=
  fun n => (Denumerable.ofNat Nat.Partrec.Code n).eval 0

private theorem partrec_univHalting : Partrec univHalting :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)

private theorem not_computablePred_univHalting :
    ¬ ComputablePred (fun n => (univHalting n).Dom) := by
  intro h
  obtain ⟨inst, hc⟩ := h
  have hc' : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    refine ComputablePred.of_eq
      ⟨fun c => inst (Encodable.encode c), hc.comp Computable.encode⟩ ?_
    intro c
    simp [univHalting]
  exact ComputablePred.halting_problem 0 hc'

theorem exists_undecidable_rm :
    ∃ (r m : ℕ) (prog : Fin m → RMInstr r m),
      ¬ ComputablePred (rmHalts prog) := by
  have hpart : Nat.Partrec' (fun v : List.Vector ℕ 1 => univHalting v.head) :=
    Nat.Partrec'.part_iff₁.2 partrec_univHalting
  obtain ⟨p, hp⟩ := Computes.of_partrec' hpart
  refine ⟨p.maxReg, p.len, p.compile p.maxReg le_rfl, ?_⟩
  intro hcomp
  apply not_computablePred_univHalting
  refine ComputablePred.of_eq hcomp fun n => ?_
  rw [RProg.compile_halts_iff]
  have hspec := (hp (fun i => if i = 0 then n else 0)).1
  have hv : (List.Vector.ofFn (fun i : Fin 1 => if i.val = 0 then n else 0)).head = n := by
    rw [← List.Vector.get_zero, List.Vector.get_ofFn]
    rfl
  simpa [hv] using hspec

end UndecidableRM

/-! ## Section 1: Elementary analytic inequalities -/

lemma exp_neg_inv_le (u : ℝ) (hu : 0 < u) : Real.exp (-(1 / u)) ≤ u := by
  have h1 : 1 / u ≤ Real.exp (1 / u) := by
    linarith [Real.add_one_le_exp (1 / u)]
  rw [Real.exp_neg]
  have h2 : (Real.exp (1 / u))⁻¹ ≤ (1 / u)⁻¹ :=
    inv_anti₀ (by positivity) h1
  simpa using h2

lemma exp_neg_inv_le_sq (u : ℝ) (hu : 0 < u) : Real.exp (-(1 / u)) ≤ 2 * u ^ 2 := by
  have h1 : (1 / u) ^ 2 / 2 ≤ Real.exp (1 / u) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 1 / u) (by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu
    have hpow : (1 / u) ^ 2 / 2 = (u ^ 2)⁻¹ / 2 := by field_simp
    rw [hpow, one_div]
    linarith
  rw [Real.exp_neg]
  have hpos : 0 < (1 / u) ^ 2 / 2 := by positivity
  have h2 : (Real.exp (1 / u))⁻¹ ≤ ((1 / u) ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
  have h3 : ((1 / u) ^ 2 / 2)⁻¹ = 2 * u ^ 2 := by field_simp
  linarith

lemma log_one_add_abs_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hlo : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hhi : u ≤ 1 / 2 := (abs_le.mp hu).2
  have hpos : 0 < 1 + u := by linarith
  have hub : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlb : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
    have h1 : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (1 + u)⁻¹ ≤ 1 - u + 2 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have : (1 - u + 2 * u ^ 2) * (1 + u) = 1 + u ^ 2 * (1 + 2 * u) := by ring
      rw [this]
      nlinarith [sq_nonneg u]
    linarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u]

lemma one_sub_exp_neg_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have hpos : 0 < 1 - u / 2 := by linarith
  have h1 : -u ≤ Real.log (1 - u / 2) := by
    have h2 : 1 - (1 - u / 2)⁻¹ ≤ Real.log (1 - u / 2) := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (1 - u / 2)⁻¹ ≤ 1 + u := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    linarith
  have h4 : Real.exp (-u) ≤ 1 - u / 2 := by
    calc Real.exp (-u) ≤ Real.exp (Real.log (1 - u / 2)) := Real.exp_le_exp.mpr h1
      _ = 1 - u / 2 := Real.exp_log hpos
  linarith

lemma arctan_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 ≤ Real.arctan u ∧ Real.arctan u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x :=
      fun x _ => Real.hasDerivAt_arctan x
    have hcont : ContinuousOn Real.arctan (Set.Icc 0 u) :=
      fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc0, hcu⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) hpos hcont
        (fun x hx => hdiff x (Set.Ioo_subset_Icc_self hx))
    simp only [Real.arctan_zero, sub_zero] at hslope
    have heq : Real.arctan u = u * (1 / (1 + c ^ 2)) := by
      have : Real.arctan u / u = 1 / (1 + c ^ 2) := hslope.symm
      field_simp [ne_of_gt hpos] at this ⊢
      linarith
    have hcpos : 0 < 1 + c ^ 2 := by positivity
    have hc1 : 1 / (1 + c ^ 2) ≤ 1 := by
      rw [div_le_one hcpos]
      nlinarith
    have hc2 : 1 - u ^ 2 ≤ 1 / (1 + c ^ 2) := by
      rw [le_div_iff₀ hcpos]
      have hcu2 : c ^ 2 ≤ u ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    constructor
    · rw [heq]
      nlinarith
    · rw [heq]
      nlinarith

/-! ## Section 2: Clock and phase gate dynamical system -/

/-- Step size sequence `h_{k+1} = h_k - 2 h_k^2`. -/
def hSeq (h0 : ℝ) : ℕ → ℝ
  | 0 => h0
  | k + 1 => hSeq h0 k - 2 * (hSeq h0 k) ^ 2

/-- Cumulative continuous time `t_k = ∑_{j < k} h_j`. -/
def tSeq (h0 : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => tSeq h0 k + hSeq h0 k

/-- Frequency sequence `ω_{k+1} = ω_k - h_k ω_k^2`. -/
def omSeq (h0 om0 : ℝ) : ℕ → ℝ
  | 0 => om0
  | k + 1 => omSeq h0 om0 k - hSeq h0 k * (omSeq h0 om0 k) ^ 2

/-- Oscillator pair `(c_k, s_k)`. -/
noncomputable def csSeq (h0 om0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (21 / 29, -20 / 29)
  | k + 1 =>
    let h := hSeq h0 k
    let om := omSeq h0 om0 k
    let c := (csSeq h0 om0 k).1
    let s := (csSeq h0 om0 k).2
    let r2 := c ^ 2 + s ^ 2
    (c + h * (-om * s + 4 * c * (1 - r2)),
     s + h * (om * c + 4 * s * (1 - r2)))

noncomputable def cSeq (h0 om0 : ℝ) (k : ℕ) : ℝ := (csSeq h0 om0 k).1
noncomputable def sSeq (h0 om0 : ℝ) (k : ℕ) : ℝ := (csSeq h0 om0 k).2
noncomputable def r2Seq (h0 om0 : ℝ) (k : ℕ) : ℝ := (cSeq h0 om0 k) ^ 2 + (sSeq h0 om0 k) ^ 2

/-- Generic phase gate driven by unit vector `(a, b)` with threshold `4/5`. -/
noncomputable def gateSeq (h0 om0 a b g0 : ℝ) : ℕ → ℝ
  | 0 => g0
  | k + 1 =>
    let g := gateSeq h0 om0 a b g0 k
    let c := cSeq h0 om0 k
    let s := sSeq h0 om0 k
    g + hSeq h0 k * g * (1 - g) * ((a * (-s) + b * c) + (a * c + b * s - 4 / 5))

/-- Lifted clock angle `θ_k`. -/
noncomputable def thetaSeq (h0 om0 : ℝ) : ℕ → ℝ
  | 0 => Real.arctan (-20 / 21)
  | k + 1 =>
    let h := hSeq h0 k
    let om := omSeq h0 om0 k
    let r2 := r2Seq h0 om0 k
    thetaSeq h0 om0 k + Real.arctan (h * om / (1 + 4 * h * (1 - r2)))

/-! ### Properties of `hSeq` and `tSeq` -/

lemma hSeq_pos_le {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) :
    ∀ k, 0 < hSeq h0 k ∧ hSeq h0 k ≤ h0 := by
  intro k
  induction k with
  | zero => exact ⟨h0pos, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hp, hl⟩
    simp only [hSeq]
    constructor <;> nlinarith

lemma hSeq_antitone_step {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) (k : ℕ) :
    hSeq h0 (k + 1) ≤ hSeq h0 k := by
  have ⟨hp, _⟩ := hSeq_pos_le h0pos h0le k
  simp only [hSeq]
  nlinarith

lemma hSeq_le_exp {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) :
    ∀ k, hSeq h0 k ≤ h0 * Real.exp (-2 * tSeq h0 k) := by
  intro k
  induction k with
  | zero => simp [hSeq, tSeq]
  | succ k ih =>
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    simp only [hSeq, tSeq]
    have hstep : hSeq h0 k - 2 * hSeq h0 k ^ 2 = hSeq h0 k * (1 - 2 * hSeq h0 k) := by ring
    rw [hstep]
    have h1 : 1 - 2 * hSeq h0 k ≤ Real.exp (-2 * hSeq h0 k) := by
      have := Real.add_one_le_exp (-2 * hSeq h0 k)
      linarith
    have h2 : hSeq h0 k * (1 - 2 * hSeq h0 k) ≤
        (h0 * Real.exp (-2 * tSeq h0 k)) * Real.exp (-2 * hSeq h0 k) :=
      mul_le_mul ih h1 (by nlinarith) (by positivity)
    calc hSeq h0 k * (1 - 2 * hSeq h0 k)
        ≤ h0 * Real.exp (-2 * tSeq h0 k) * Real.exp (-2 * hSeq h0 k) := h2
      _ = h0 * Real.exp (-2 * (tSeq h0 k + hSeq h0 k)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf

lemma tSeq_nonneg {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) :
    ∀ k, 0 ≤ tSeq h0 k := by
  intro k
  induction k with
  | zero => simp [tSeq]
  | succ k ih =>
    have ⟨hp, _⟩ := hSeq_pos_le h0pos h0le k
    simp only [tSeq]
    linarith

lemma sum_hSeq_sq_le {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) (n : ℕ) :
    ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 ≤ h0 / 2 := by
  have htel : 2 * ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 = h0 - hSeq h0 n := by
    induction n with
    | zero => simp [hSeq]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [hSeq]
      ring
  have ⟨hp, _⟩ := hSeq_pos_le h0pos h0le n
  linarith

lemma sum_hSeq_mul_exp_neg_t_le {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) (n : ℕ) :
    ∑ k ∈ Finset.range n, hSeq h0 k * Real.exp (-tSeq h0 k) ≤ 2 := by
  have htel : ∀ m, ∑ k ∈ Finset.range m,
      2 * (Real.exp (-tSeq h0 k) - Real.exp (-tSeq h0 (k + 1))) =
      2 * (1 - Real.exp (-tSeq h0 m)) := by
    intro m
    induction m with
    | zero => simp [tSeq]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hterm : ∀ k, hSeq h0 k * Real.exp (-tSeq h0 k) ≤
      2 * (Real.exp (-tSeq h0 k) - Real.exp (-tSeq h0 (k + 1))) := by
    intro k
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    have h1 := one_sub_exp_neg_ge (le_of_lt hp) (by linarith)
    have h2 : Real.exp (-tSeq h0 (k + 1)) = Real.exp (-tSeq h0 k) * Real.exp (-hSeq h0 k) := by
      simp only [tSeq]
      rw [← Real.exp_add]
      ring_nf
    rw [h2]
    have hexp : 0 < Real.exp (-tSeq h0 k) := Real.exp_pos _
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hterm k)
  rw [htel n] at hsum
  have hexp : 0 < Real.exp (-tSeq h0 n) := Real.exp_pos _
  linarith

lemma inv_hSeq_le {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) :
    ∀ k, (hSeq h0 k)⁻¹ ≤ h0⁻¹ + 4 * (k : ℝ) := by
  intro k
  induction k with
  | zero => simp [hSeq]
  | succ k ih =>
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    have h1 : 1 - 2 * hSeq h0 k ≥ 1 / 2 := by linarith
    have hdiff : (hSeq h0 (k + 1))⁻¹ - (hSeq h0 k)⁻¹ = 2 / (1 - 2 * hSeq h0 k) := by
      have hfac : hSeq h0 (k + 1) = hSeq h0 k * (1 - 2 * hSeq h0 k) := by
        simp only [hSeq]; ring
      have hne1 : hSeq h0 k ≠ 0 := ne_of_gt hp
      have hne2 : 1 - 2 * hSeq h0 k ≠ 0 := by linarith
      have hne3 : hSeq h0 (k + 1) ≠ 0 := by rw [hfac]; exact mul_ne_zero hne1 hne2
      apply mul_right_cancel₀ (mul_ne_zero hne1 hne2)
      calc ((hSeq h0 (k + 1))⁻¹ - (hSeq h0 k)⁻¹) * (hSeq h0 k * (1 - 2 * hSeq h0 k))
          = (hSeq h0 (k + 1))⁻¹ * hSeq h0 (k + 1) - (hSeq h0 k)⁻¹ * hSeq h0 k * (1 - 2 * hSeq h0 k) := by
            rw [hfac]; ring
        _ = 1 - 1 * (1 - 2 * hSeq h0 k) := by rw [inv_mul_cancel₀ hne3, inv_mul_cancel₀ hne1]
        _ = 2 * hSeq h0 k := by ring
        _ = 2 / (1 - 2 * hSeq h0 k) * (hSeq h0 k * (1 - 2 * hSeq h0 k)) := by
            field_simp [hne2]
    have hle4 : 2 / (1 - 2 * hSeq h0 k) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    push_cast
    linarith

lemma tSeq_unbounded {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) (M : ℝ) :
    ∃ k : ℕ, M ≤ tSeq h0 k := by
  have hlog : ∀ k : ℕ,
      Real.log (h0⁻¹ + 4 * (k : ℝ)) - Real.log h0⁻¹ ≤ 4 * tSeq h0 k := by
    intro k
    induction k with
    | zero => simp [tSeq]
    | succ k ih =>
      have hApos : 0 < h0⁻¹ + 4 * (k : ℝ) := by positivity
      have hBpos : 0 < h0⁻¹ + 4 * ((k : ℝ) + 1) := by positivity
      have hstep : Real.log (h0⁻¹ + 4 * ((k : ℝ) + 1)) - Real.log (h0⁻¹ + 4 * (k : ℝ)) ≤
          4 / (h0⁻¹ + 4 * (k : ℝ)) := by
        rw [← Real.log_div (ne_of_gt hBpos) (ne_of_gt hApos)]
        have := Real.log_le_sub_one_of_pos (div_pos hBpos hApos)
        have hdiv : (h0⁻¹ + 4 * ((k : ℝ) + 1)) / (h0⁻¹ + 4 * (k : ℝ)) - 1 =
            4 / (h0⁻¹ + 4 * (k : ℝ)) := by
          field_simp [ne_of_gt hApos]
          ring
        linarith
      have hinv := inv_hSeq_le h0pos h0le k
      have ⟨hp, _⟩ := hSeq_pos_le h0pos h0le k
      have hh : (h0⁻¹ + 4 * (k : ℝ))⁻¹ ≤ hSeq h0 k := by
        have := inv_anti₀ (inv_pos.mpr hp) hinv
        simpa using this
      have h4h : 4 / (h0⁻¹ + 4 * (k : ℝ)) ≤ 4 * hSeq h0 k := by
        rw [div_eq_mul_inv]
        linarith
      simp only [tSeq]
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (h0⁻¹ * Real.exp (4 * M) / 4)
  refine ⟨k, ?_⟩
  have h1 := hlog k
  have h2 : h0⁻¹ * Real.exp (4 * M) < h0⁻¹ + 4 * (k : ℝ) := by
    have : h0⁻¹ * Real.exp (4 * M) < 4 * (k : ℝ) := by linarith
    have : 0 < h0⁻¹ := by positivity
    linarith
  have h3 : Real.log (h0⁻¹ * Real.exp (4 * M)) ≤ Real.log (h0⁻¹ + 4 * (k : ℝ)) :=
    Real.log_le_log (by positivity) (le_of_lt h2)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h3
  linarith

/-! ### Properties of `omSeq` -/

lemma omSeq_pos_le {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1) :
    ∀ k, 0 < omSeq h0 om0 k ∧ omSeq h0 om0 k ≤ om0 := by
  intro k
  induction k with
  | zero => exact ⟨om0pos, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨op, ol⟩
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    simp only [omSeq]
    constructor <;> nlinarith

lemma omSeq_antitone_step {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1) (k : ℕ) :
    omSeq h0 om0 (k + 1) ≤ omSeq h0 om0 k := by
  have ⟨hp, _⟩ := hSeq_pos_le h0pos h0le k
  have ⟨op, _⟩ := omSeq_pos_le h0pos h0le om0pos om0le k
  simp only [omSeq]
  nlinarith

lemma inv_omSeq_bounds {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1) :
    ∀ k, om0⁻¹ + tSeq h0 k ≤ (omSeq h0 om0 k)⁻¹ ∧
      (omSeq h0 om0 k)⁻¹ ≤ om0⁻¹ + tSeq h0 k + 2 * om0 * ∑ j ∈ Finset.range k, (hSeq h0 j) ^ 2 := by
  intro k
  induction k with
  | zero => simp [omSeq, tSeq]
  | succ k ih =>
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    have ⟨op, ol⟩ := omSeq_pos_le h0pos h0le om0pos om0le k
    set h := hSeq h0 k
    set om := omSeq h0 om0 k
    have hdenom : 1 / 2 ≤ 1 - h * om := by nlinarith
    have hdiff : (omSeq h0 om0 (k + 1))⁻¹ - om⁻¹ = h / (1 - h * om) := by
      have hfac : omSeq h0 om0 (k + 1) = om * (1 - h * om) := by simp only [omSeq, om, h]; ring
      have hne1 : om ≠ 0 := ne_of_gt op
      have hne2 : 1 - h * om ≠ 0 := by linarith
      have hne3 : omSeq h0 om0 (k + 1) ≠ 0 := by rw [hfac]; exact mul_ne_zero hne1 hne2
      apply mul_right_cancel₀ (mul_ne_zero hne1 hne2)
      calc ((omSeq h0 om0 (k + 1))⁻¹ - om⁻¹) * (om * (1 - h * om))
          = (omSeq h0 om0 (k + 1))⁻¹ * omSeq h0 om0 (k + 1) - om⁻¹ * om * (1 - h * om) := by
            rw [hfac]; ring
        _ = 1 - 1 * (1 - h * om) := by rw [inv_mul_cancel₀ hne3, inv_mul_cancel₀ hne1]
        _ = h * om := by ring
        _ = h / (1 - h * om) * (om * (1 - h * om)) := by
            field_simp [hne2]
    have hlo : h ≤ h / (1 - h * om) := by
      rw [le_div_iff₀ (by linarith)]
      have : h * om ≥ 0 := by positivity
      nlinarith
    have hhi : h / (1 - h * om) ≤ h + 2 * om0 * h ^ 2 := by
      have hsub : h / (1 - h * om) - h = h ^ 2 * om / (1 - h * om) := by
        field_simp [show 1 - h * om ≠ 0 by linarith]
        ring
      have hbd : h ^ 2 * om / (1 - h * om) ≤ 2 * om0 * h ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : h ^ 2 * om ≤ om0 * h ^ 2 := by nlinarith [sq_nonneg h]
        have h2 : om0 * h ^ 2 ≤ 2 * om0 * h ^ 2 * (1 - h * om) := by
          have : 0 ≤ om0 * h ^ 2 := by positivity
          nlinarith
        linarith
      linarith
    rw [Finset.sum_range_succ, mul_add]
    simp only [tSeq]
    constructor <;> linarith

lemma inv_omSeq_le {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1) (k : ℕ) :
    (omSeq h0 om0 k)⁻¹ ≤ om0⁻¹ + tSeq h0 k + 1 := by
  have h1 := (inv_omSeq_bounds h0pos h0le om0pos om0le k).2
  have h2 := sum_hSeq_sq_le h0pos h0le k
  nlinarith

lemma sum_hSeq_sq_div_omSeq_le {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 / omSeq h0 om0 k ≤ 4 * h0 / om0 := by
  have hterm : ∀ k, (hSeq h0 k) ^ 2 / omSeq h0 om0 k ≤
      (om0⁻¹ + 1) * (hSeq h0 k) ^ 2 + h0 * (hSeq h0 k * Real.exp (-tSeq h0 k)) := by
    intro k
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    have ⟨op, _⟩ := omSeq_pos_le h0pos h0le om0pos om0le k
    have hinv := inv_omSeq_le h0pos h0le om0pos om0le k
    have ht_nonneg := tSeq_nonneg h0pos h0le k
    have hexp1 := hSeq_le_exp h0pos h0le k
    have ht_le_exp : tSeq h0 k ≤ Real.exp (tSeq h0 k) := by
      linarith [Real.add_one_le_exp (tSeq h0 k)]
    have hprod : (hSeq h0 k) ^ 2 * tSeq h0 k ≤ h0 * (hSeq h0 k * Real.exp (-tSeq h0 k)) := by
      have h_eq : Real.exp (-2 * tSeq h0 k) * Real.exp (tSeq h0 k) = Real.exp (-tSeq h0 k) := by
        rw [← Real.exp_add]; ring_nf
      calc (hSeq h0 k) ^ 2 * tSeq h0 k
          = hSeq h0 k * (hSeq h0 k * tSeq h0 k) := by ring
        _ ≤ hSeq h0 k * (h0 * Real.exp (-2 * tSeq h0 k) * Real.exp (tSeq h0 k)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hp)
            exact mul_le_mul hexp1 ht_le_exp ht_nonneg (by positivity)
        _ = h0 * (hSeq h0 k * Real.exp (-tSeq h0 k)) := by
            rw [mul_assoc h0, h_eq]; ring
    rw [div_eq_mul_inv]
    have : (hSeq h0 k) ^ 2 * (omSeq h0 om0 k)⁻¹ ≤
        (hSeq h0 k) ^ 2 * (om0⁻¹ + tSeq h0 k + 1) :=
      mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hterm k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hs1 := sum_hSeq_sq_le h0pos h0le n
  have hs2 := sum_hSeq_mul_exp_neg_t_le h0pos h0le n
  have hom_inv : 1 ≤ om0⁻¹ := (one_le_inv₀ om0pos).mpr om0le
  have h1 : (om0⁻¹ + 1) * ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 ≤ (om0⁻¹ + 1) * (h0 / 2) :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have h2 : h0 * ∑ k ∈ Finset.range n, hSeq h0 k * Real.exp (-tSeq h0 k) ≤ h0 * 2 :=
    mul_le_mul_of_nonneg_left hs2 (le_of_lt h0pos)
  have h3 : (om0⁻¹ + 1) * (h0 / 2) + h0 * 2 ≤ 4 * h0 * om0⁻¹ := by
    have : h0 ≤ h0 * om0⁻¹ := by nlinarith
    linarith
  rw [div_eq_mul_inv]
  linarith

lemma sum_hSeq_mul_omSeq_vs_log {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1) (n : ℕ) :
    0 ≤ Real.log (om0 / omSeq h0 om0 n) - ∑ k ∈ Finset.range n, hSeq h0 k * omSeq h0 om0 k ∧
    Real.log (om0 / omSeq h0 om0 n) - ∑ k ∈ Finset.range n, hSeq h0 k * omSeq h0 om0 k ≤
      om0 ^ 2 * h0 := by
  have htel : Real.log (om0 / omSeq h0 om0 n) =
      ∑ k ∈ Finset.range n, (-Real.log (1 - hSeq h0 k * omSeq h0 om0 k)) := by
    induction n with
    | zero => simp [omSeq]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le n
      have ⟨op, ol⟩ := omSeq_pos_le h0pos h0le om0pos om0le n
      have hfactor : omSeq h0 om0 (n + 1) = omSeq h0 om0 n * (1 - hSeq h0 n * omSeq h0 om0 n) := by
        simp only [omSeq]; ring
      have hpos1 : 0 < 1 - hSeq h0 n * omSeq h0 om0 n := by nlinarith
      rw [hfactor, ← div_div, Real.log_div (by positivity) (ne_of_gt hpos1)]
      ring
  rw [htel, ← Finset.sum_sub_distrib]
  have hlo : ∀ k, 0 ≤ -Real.log (1 - hSeq h0 k * omSeq h0 om0 k) - hSeq h0 k * omSeq h0 om0 k := by
    intro k
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    have ⟨op, ol⟩ := omSeq_pos_le h0pos h0le om0pos om0le k
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - hSeq h0 k * omSeq h0 om0 k by nlinarith)
    linarith
  have hhi : ∀ k, -Real.log (1 - hSeq h0 k * omSeq h0 om0 k) - hSeq h0 k * omSeq h0 om0 k ≤
      2 * om0 ^ 2 * (hSeq h0 k) ^ 2 := by
    intro k
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
    have ⟨op, ol⟩ := omSeq_pos_le h0pos h0le om0pos om0le k
    have habs : |-(hSeq h0 k * omSeq h0 om0 k)| ≤ 1 / 2 := by
      rw [abs_neg, abs_of_pos (by positivity)]
      nlinarith
    have hlog := log_one_add_abs_sub_le habs
    have h1 : 1 + -(hSeq h0 k * omSeq h0 om0 k) = 1 - hSeq h0 k * omSeq h0 om0 k := by ring
    rw [h1] at hlog
    have h2 := (abs_le.mp hlog).1
    have hom_sq : (omSeq h0 om0 k) ^ 2 ≤ om0 ^ 2 := by nlinarith
    have hsq : (-(hSeq h0 k * omSeq h0 om0 k)) ^ 2 ≤ om0 ^ 2 * (hSeq h0 k) ^ 2 := by
      calc (-(hSeq h0 k * omSeq h0 om0 k)) ^ 2
          = (omSeq h0 om0 k) ^ 2 * (hSeq h0 k) ^ 2 := by ring
        _ ≤ om0 ^ 2 * (hSeq h0 k) ^ 2 := mul_le_mul_of_nonneg_right hom_sq (sq_nonneg _)
    linarith
  constructor
  · exact Finset.sum_nonneg (fun k _ => hlo k)
  · calc ∑ k ∈ Finset.range n,
          (-Real.log (1 - hSeq h0 k * omSeq h0 om0 k) - hSeq h0 k * omSeq h0 om0 k)
        ≤ ∑ k ∈ Finset.range n, (2 * om0 ^ 2) * (hSeq h0 k) ^ 2 :=
          Finset.sum_le_sum (fun k _ => by linarith [hhi k])
      _ = (2 * om0 ^ 2) * ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (2 * om0 ^ 2) * (h0 / 2) := mul_le_mul_of_nonneg_left (sum_hSeq_sq_le h0pos h0le n) (by positivity)
      _ = om0 ^ 2 * h0 := by ring

/-! ### Properties of the circle oscillator `(cSeq, sSeq)` and angle `thetaSeq` -/

lemma r2Seq_bounds {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10) :
    ∀ k, 1 ≤ r2Seq h0 om0 k ∧ r2Seq h0 om0 k ≤ 1 + hSeq h0 k := by
  intro k
  induction k with
  | zero =>
    have hr0 : r2Seq h0 om0 0 = 1 := by
      simp [r2Seq, cSeq, sSeq, csSeq]
      norm_num
    rw [hr0]
    exact ⟨le_rfl, by simp [hSeq]; linarith⟩
  | succ k ih =>
    rcases ih with ⟨hlo, hhi⟩
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos (by linarith) k
    have ⟨op, ol⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
    set h := hSeq h0 k
    set om := omSeq h0 om0 k
    set r2 := r2Seq h0 om0 k
    set d := r2 - 1
    have hd0 : 0 ≤ d := by linarith
    have hdh : d ≤ h := by linarith
    have hstep : r2Seq h0 om0 (k + 1) = r2 * ((1 - 4 * h * d) ^ 2 + (h * om) ^ 2) := by
      simp only [r2Seq, cSeq, sSeq, csSeq, r2, d, h, om]
      ring
    rw [hstep]
    have hexpand : r2 * ((1 - 4 * h * d) ^ 2 + (h * om) ^ 2) - 1 =
        d - 8 * h * d * (1 + d) + 16 * h ^ 2 * d ^ 2 * (1 + d) + h ^ 2 * om ^ 2 * (1 + d) := by
      have : r2 = 1 + d := by ring
      rw [this]; ring
    have ht1 : 16 * d ^ 2 * (1 + d) ≤ 1 / 4 := by
      have hd1 : d ^ 2 ≤ 1 / 10000 := by nlinarith
      have h1d : 1 + d ≤ 2 := by linarith
      nlinarith
    have ht2 : om ^ 2 * (1 + d) ≤ 1 / 4 := by
      have hom2 : om ^ 2 ≤ 1 / 100 := by nlinarith
      have h1d : 1 + d ≤ 2 := by linarith
      nlinarith
    have hterm1 : 16 * h ^ 2 * d ^ 2 * (1 + d) ≤ h ^ 2 / 4 := by
      have : 16 * h ^ 2 * d ^ 2 * (1 + d) = h ^ 2 * (16 * d ^ 2 * (1 + d)) := by ring
      rw [this]
      nlinarith [sq_nonneg h]
    have hterm2 : h ^ 2 * om ^ 2 * (1 + d) ≤ h ^ 2 / 4 := by
      have : h ^ 2 * om ^ 2 * (1 + d) = h ^ 2 * (om ^ 2 * (1 + d)) := by ring
      rw [this]
      nlinarith [sq_nonneg h]
    constructor
    · have : 0 ≤ d * (1 - 8 * h * (1 + d)) := by nlinarith
      have : 0 ≤ 16 * h ^ 2 * d ^ 2 * (1 + d) := by positivity
      have : 0 ≤ h ^ 2 * om ^ 2 * (1 + d) := by positivity
      linarith
    · simp only [hSeq]
      by_cases hhalf : d ≤ h / 2
      · have : 0 ≤ 8 * h * d * (1 + d) := by positivity
        nlinarith
      · have hgt : h / 2 < d := not_le.mp hhalf
        have h1 : 8 * h * d * (1 + d) ≥ 4 * h ^ 2 := by nlinarith
        have hsq : 0 ≤ h ^ 2 := sq_nonneg h
        change _ ≤ 1 + (h - 2 * h ^ 2)
        linarith

lemma csSeq_polar {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10) :
    ∀ k, cSeq h0 om0 k = Real.sqrt (r2Seq h0 om0 k) * Real.cos (thetaSeq h0 om0 k) ∧
         sSeq h0 om0 k = Real.sqrt (r2Seq h0 om0 k) * Real.sin (thetaSeq h0 om0 k) := by
  intro k
  induction k with
  | zero =>
    have hr0 : r2Seq h0 om0 0 = 1 := by simp [r2Seq, cSeq, sSeq, csSeq]; norm_num
    simp only [cSeq, sSeq, csSeq, hr0, Real.sqrt_one, one_mul, thetaSeq]
    rw [Real.cos_arctan, Real.sin_arctan]
    have hsq : Real.sqrt (1 + (-20 / 21 : ℝ) ^ 2) = 29 / 21 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [hsq]
    constructor <;> norm_num
  | succ k ih =>
    rcases ih with ⟨hc, hs⟩
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos (by linarith) k
    have ⟨op, ol⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
    have ⟨hrlo, hrhi⟩ := r2Seq_bounds h0pos h0le om0pos om0le k
    set h := hSeq h0 k
    set om := omSeq h0 om0 k
    set r2 := r2Seq h0 om0 k
    set A := 1 + 4 * h * (1 - r2)
    set B := h * om
    have hApos : 0 < A := by nlinarith
    have hBpos : 0 < B := by positivity
    have hstep_r2 : r2Seq h0 om0 (k + 1) = r2 * (A ^ 2 + B ^ 2) := by
      simp only [r2Seq, cSeq, sSeq, csSeq, r2, A, B, h, om]
      ring
    have hsqrt_step : Real.sqrt (r2Seq h0 om0 (k + 1)) =
        Real.sqrt r2 * Real.sqrt (A ^ 2 + B ^ 2) := by
      rw [hstep_r2, Real.sqrt_mul (by linarith)]
    have hcos_a : Real.cos (Real.arctan (B / A)) = A / Real.sqrt (A ^ 2 + B ^ 2) := by
      rw [Real.cos_arctan]
      have h1 : 1 + (B / A) ^ 2 = (A ^ 2 + B ^ 2) / A ^ 2 := by
        field_simp [ne_of_gt hApos]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hApos)]
      field_simp [ne_of_gt hApos]
    have hsin_a : Real.sin (Real.arctan (B / A)) = B / Real.sqrt (A ^ 2 + B ^ 2) := by
      rw [Real.sin_arctan]
      have h1 : 1 + (B / A) ^ 2 = (A ^ 2 + B ^ 2) / A ^ 2 := by
        field_simp [ne_of_gt hApos]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hApos)]
      field_simp [ne_of_gt hApos]
    have hAB_pos : 0 < Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [thetaSeq]
    rw [hsqrt_step, Real.cos_add, Real.sin_add]
    change _ = _ ∧ _ = _
    rw [hcos_a, hsin_a]
    have hc_next : cSeq h0 om0 (k + 1) = A * cSeq h0 om0 k - B * sSeq h0 om0 k := by
      simp only [cSeq, sSeq, csSeq, A, B, h, om, r2, r2Seq]; ring
    have hs_next : sSeq h0 om0 (k + 1) = A * sSeq h0 om0 k + B * cSeq h0 om0 k := by
      simp only [cSeq, sSeq, csSeq, A, B, h, om, r2, r2Seq]; ring
    constructor
    · rw [hc_next, hc, hs]
      field_simp [ne_of_gt hAB_pos]
    · rw [hs_next, hc, hs]
      field_simp [ne_of_gt hAB_pos]

lemma thetaSeq_step_bounds {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10) (k : ℕ) :
    0 < thetaSeq h0 om0 (k + 1) - thetaSeq h0 om0 k ∧
    |thetaSeq h0 om0 (k + 1) - thetaSeq h0 om0 k - hSeq h0 k * omSeq h0 om0 k| ≤
      10 * (hSeq h0 k) ^ 3 * omSeq h0 om0 k := by
  have ⟨hp, hl⟩ := hSeq_pos_le h0pos (by linarith) k
  have ⟨op, ol⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
  have ⟨hrlo, hrhi⟩ := r2Seq_bounds h0pos h0le om0pos om0le k
  set h := hSeq h0 k
  set om := omSeq h0 om0 k
  set r2 := r2Seq h0 om0 k
  set A := 1 + 4 * h * (1 - r2)
  set u := h * om / A
  have hAlo : 1 - 4 * h ^ 2 ≤ A := by nlinarith
  have hAhi : A ≤ 1 := by nlinarith
  have hApos : 1 / 2 ≤ A := by nlinarith
  have hupos : 0 < u := by positivity
  have hstep : thetaSeq h0 om0 (k + 1) - thetaSeq h0 om0 k = Real.arctan u := by
    simp [thetaSeq, u, A, h, om, r2]
  rw [hstep]
  obtain ⟨hlo_a, hhi_a⟩ := arctan_bounds (le_of_lt hupos)
  have hhom : 0 < h * om := by positivity
  have hu_ge : h * om ≤ u := by
    rw [le_div_iff₀ (by linarith)]
    exact mul_le_of_le_one_right (le_of_lt hhom) hAhi
  have hu_le : u ≤ h * om + 8 * h ^ 3 * om := by
    rw [div_le_iff₀ (by linarith)]
    have hmul1 : (1 - 4 * h ^ 2) * (h * om) ≤ A * (h * om) :=
      mul_le_mul_of_nonneg_right hAlo (le_of_lt hhom)
    have hmul2 : 4 * h ^ 3 * om ≤ 8 * h ^ 3 * om * A := by
      have : 0 ≤ h ^ 3 * om := by positivity
      nlinarith
    linarith
  have hu3 : u ^ 3 ≤ h ^ 3 * om := by
    have hu_small : u ≤ 2 * h * om := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h1 : u ^ 3 ≤ (2 * h * om) ^ 3 := pow_le_pow_left₀ (le_of_lt hupos) hu_small 3
    have h2 : (2 * h * om) ^ 3 = (h ^ 3 * om) * (8 * om ^ 2) := by ring
    have h3 : 8 * om ^ 2 ≤ 1 := by nlinarith
    have h4 : 0 ≤ h ^ 3 * om := by positivity
    nlinarith
  constructor
  · exact Real.arctan_pos.mpr hupos
  · rw [abs_le]
    constructor <;> linarith

lemma thetaSeq_vs_log_om {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10) (n : ℕ) :
    |(thetaSeq h0 om0 n - thetaSeq h0 om0 0) - Real.log (om0 / omSeq h0 om0 n)| ≤
      6 * om0 * h0 := by
  have htel : thetaSeq h0 om0 n - thetaSeq h0 om0 0 =
      ∑ k ∈ Finset.range n, (thetaSeq h0 om0 (k + 1) - thetaSeq h0 om0 k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hdiff_sum :
      |(thetaSeq h0 om0 n - thetaSeq h0 om0 0) -
        ∑ k ∈ Finset.range n, hSeq h0 k * omSeq h0 om0 k| ≤ 5 * om0 * h0 ^ 2 := by
    rw [htel, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range n, (thetaSeq h0 om0 (k + 1) - thetaSeq h0 om0 k -
            hSeq h0 k * omSeq h0 om0 k)|
        ≤ ∑ k ∈ Finset.range n, |thetaSeq h0 om0 (k + 1) - thetaSeq h0 om0 k -
            hSeq h0 k * omSeq h0 om0 k| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ k ∈ Finset.range n, 10 * (hSeq h0 k) ^ 3 * omSeq h0 om0 k :=
          Finset.sum_le_sum (fun k _ => (thetaSeq_step_bounds h0pos h0le om0pos om0le k).2)
      _ ≤ ∑ k ∈ Finset.range n, (10 * om0 * h0) * (hSeq h0 k) ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          have ⟨hp, hl⟩ := hSeq_pos_le h0pos (by linarith) k
          have ⟨op, ol⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
          have h1 : hSeq h0 k * omSeq h0 om0 k ≤ h0 * om0 :=
            mul_le_mul hl ol (le_of_lt op) (le_of_lt h0pos)
          have h2 : 10 * (hSeq h0 k) ^ 3 * omSeq h0 om0 k =
              10 * (hSeq h0 k) ^ 2 * (hSeq h0 k * omSeq h0 om0 k) := by ring
          rw [h2]
          nlinarith [sq_nonneg (hSeq h0 k)]
      _ = (10 * om0 * h0) * ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (10 * om0 * h0) * (h0 / 2) :=
          mul_le_mul_of_nonneg_left (sum_hSeq_sq_le h0pos (by linarith) n) (by positivity)
      _ = 5 * om0 * h0 ^ 2 := by ring
  have hlog := sum_hSeq_mul_omSeq_vs_log h0pos (by linarith) om0pos (by linarith) n
  have h1 := abs_le.mp hdiff_sum
  rw [abs_le]
  constructor <;> nlinarith

lemma omSeq_exp_theta_bounds {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10) (k : ℕ) :
    (1 / 2) * om0 * Real.exp (-(thetaSeq h0 om0 k - thetaSeq h0 om0 0)) ≤ omSeq h0 om0 k ∧
    omSeq h0 om0 k ≤ 2 * om0 * Real.exp (-(thetaSeq h0 om0 k - thetaSeq h0 om0 0)) := by
  have ⟨op, _⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
  have hth := thetaSeq_vs_log_om h0pos h0le om0pos om0le k
  have hsmall : 6 * om0 * h0 ≤ 1 / 2 := by nlinarith
  have h1 := (abs_le.mp hth).1
  have h2 := (abs_le.mp hth).2
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hln : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc Real.exp (1 / 2 : ℝ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hln
      _ = 2 := Real.exp_log (by norm_num)
  have hexp_nhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    have := inv_anti₀ (Real.exp_pos (1 / 2 : ℝ)) hexp_half
    linarith
  set d := thetaSeq h0 om0 k - thetaSeq h0 om0 0
  have hquot : omSeq h0 om0 k = om0 * Real.exp (-Real.log (om0 / omSeq h0 om0 k)) := by
    rw [Real.exp_neg, Real.exp_log (div_pos om0pos op)]
    field_simp [ne_of_gt om0pos, ne_of_gt op]
  rw [hquot]
  constructor
  · have hle : -d + (-1 / 2) ≤ -Real.log (om0 / omSeq h0 om0 k) := by linarith
    have hex : Real.exp (-d) * Real.exp (-1 / 2) ≤ Real.exp (-Real.log (om0 / omSeq h0 om0 k)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hle
    have hstep1 : (1 / 2) * Real.exp (-d) ≤ Real.exp (-d) * Real.exp (-1 / 2) := by
      nlinarith [Real.exp_pos (-d)]
    have hstep2 : (1 / 2) * Real.exp (-d) ≤ Real.exp (-Real.log (om0 / omSeq h0 om0 k)) :=
      le_trans hstep1 hex
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 (le_of_lt om0pos)
    linarith
  · have hle : -Real.log (om0 / omSeq h0 om0 k) ≤ -d + 1 / 2 := by linarith
    have hex : Real.exp (-Real.log (om0 / omSeq h0 om0 k)) ≤ Real.exp (-d) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hle
    have hstep1 : Real.exp (-d) * Real.exp (1 / 2) ≤ 2 * Real.exp (-d) := by
      nlinarith [Real.exp_pos (-d)]
    have hstep2 : Real.exp (-Real.log (om0 / omSeq h0 om0 k)) ≤ 2 * Real.exp (-d) :=
      le_trans hex hstep1
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 (le_of_lt om0pos)
    linarith

lemma thetaSeq_unbounded {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10) (M : ℝ) :
    ∃ k : ℕ, M ≤ thetaSeq h0 om0 k := by
  obtain ⟨k, hk⟩ := tSeq_unbounded h0pos (by linarith)
    (om0⁻¹ * Real.exp (M - thetaSeq h0 om0 0 + 1))
  refine ⟨k, ?_⟩
  have hinv := (inv_omSeq_bounds h0pos (by linarith) om0pos (by linarith) k).1
  have ⟨op, _⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
  have h1 : Real.exp (M - thetaSeq h0 om0 0 + 1) ≤ om0 / omSeq h0 om0 k := by
    rw [div_eq_mul_inv]
    have : om0⁻¹ * Real.exp (M - thetaSeq h0 om0 0 + 1) ≤ (omSeq h0 om0 k)⁻¹ := by
      have : 0 < om0⁻¹ := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left this (le_of_lt om0pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt om0pos), one_mul] at hmul
  have h2 : M - thetaSeq h0 om0 0 + 1 ≤ Real.log (om0 / omSeq h0 om0 k) := by
    calc M - thetaSeq h0 om0 0 + 1
        = Real.log (Real.exp (M - thetaSeq h0 om0 0 + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (om0 / omSeq h0 om0 k) := Real.log_le_log (Real.exp_pos _) h1
  have hth := thetaSeq_vs_log_om h0pos h0le om0pos om0le k
  have hsmall : 6 * om0 * h0 ≤ 1 := by nlinarith
  have h3 := (abs_le.mp hth).1
  linarith

/-! ### Properties of the phase gates `gateSeq` -/

lemma dir_drive_bounds {a b c s : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 ≤ 2) :
    |a * (-s) + b * c| ≤ 3 / 2 ∧ |a * c + b * s| ≤ 3 / 2 ∧
    |(a * (-s) + b * c) + (a * c + b * s - 4 / 5)| ≤ 4 := by
  have h1 : |a * (-s) + b * c| ≤ 3 / 2 := by
    have hsq : (a * (-s) + b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + s ^ 2) := by
      nlinarith [sq_nonneg (a * c + b * s)]
    rw [hab, one_mul] at hsq
    rw [abs_le]; constructor <;> nlinarith
  have h2 : |a * c + b * s| ≤ 3 / 2 := by
    have hsq : (a * c + b * s) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + s ^ 2) := by
      nlinarith [sq_nonneg (a * s - b * c)]
    rw [hab, one_mul] at hsq
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨h1, h2, ?_⟩
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [abs_le]; constructor <;> linarith

lemma gateSeq_unit_interval {h0 om0 a b g0 : ℝ}
    (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10)
    (hab : a ^ 2 + b ^ 2 = 1) (hg0 : 0 < g0 ∧ g0 < 1) :
    ∀ k, 0 < gateSeq h0 om0 a b g0 k ∧ gateSeq h0 om0 a b g0 k < 1 := by
  intro k
  induction k with
  | zero => exact hg0
  | succ k ih =>
    rcases ih with ⟨hglo, hghi⟩
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos (by linarith) k
    have ⟨_, hrhi⟩ := r2Seq_bounds h0pos h0le om0pos om0le k
    set c := cSeq h0 om0 k
    set s := sSeq h0 om0 k
    set D := (a * (-s) + b * c) + (a * c + b * s - 4 / 5)
    have hcs : c ^ 2 + s ^ 2 ≤ 2 := by
      have : r2Seq h0 om0 k = c ^ 2 + s ^ 2 := rfl
      linarith
    have hD : |D| ≤ 4 := (dir_drive_bounds hab hcs).2.2
    set g := gateSeq h0 om0 a b g0 k
    set h := hSeq h0 k
    have hnext : gateSeq h0 om0 a b g0 (k + 1) = g * (1 + h * (1 - g) * D) := by
      simp only [gateSeq, g, h, D, c, s]; ring
    have h1next : 1 - gateSeq h0 om0 a b g0 (k + 1) = (1 - g) * (1 - h * g * D) := by
      simp only [gateSeq, g, h, D, c, s]; ring
    have habs1 : |h * (1 - g) * D| ≤ 4 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by linarith)]
      have h1g : h * (1 - g) ≤ 1 / 100 := by nlinarith
      exact (mul_le_mul h1g hD (abs_nonneg _) (by positivity)).trans (by norm_num)
    have habs2 : |h * g * D| ≤ 4 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hglo]
      have hg1 : h * g ≤ 1 / 100 := by nlinarith
      exact (mul_le_mul hg1 hD (abs_nonneg _) (by positivity)).trans (by norm_num)
    constructor
    · rw [hnext]
      apply mul_pos hglo
      linarith [(abs_le.mp habs1).1]
    · have : 0 < 1 - gateSeq h0 om0 a b g0 (k + 1) := by
        rw [h1next]
        apply mul_pos (by linarith)
        linarith [(abs_le.mp habs2).2]
      linarith

lemma log_odds_step_err {g h D : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (hD : |D| ≤ 4) :
    |Real.log ((g + h * g * (1 - g) * D) / (1 - (g + h * g * (1 - g) * D))) -
      Real.log (g / (1 - g)) - h * D| ≤ 64 * h ^ 2 := by
  have h1g : 0 < 1 - g := by linarith
  have hu1 : |h * (1 - g) * D| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hh0, abs_of_pos h1g]
    have : h * (1 - g) ≤ 1 / 100 := by nlinarith
    exact (mul_le_mul this hD (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hu2 : |-h * g * D| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hh0, abs_of_pos hg0]
    have : h * g ≤ 1 / 100 := by nlinarith
    exact (mul_le_mul this hD (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hpos1 : 0 < 1 + h * (1 - g) * D := by linarith [(abs_le.mp hu1).1]
  have hpos2 : 0 < 1 + (-h * g * D) := by linarith [(abs_le.mp hu2).1]
  have hnum : g + h * g * (1 - g) * D = g * (1 + h * (1 - g) * D) := by ring
  have hden : 1 - g * (1 + h * (1 - g) * D) = (1 - g) * (1 + (-h * g * D)) := by ring
  have hratio : (g + h * g * (1 - g) * D) / (1 - (g + h * g * (1 - g) * D)) =
      (g / (1 - g)) * ((1 + h * (1 - g) * D) / (1 + (-h * g * D))) := by
    rw [hnum, hden]
    field_simp [ne_of_gt h1g, ne_of_gt hpos2]
  rw [hratio, Real.log_mul (by positivity) (by positivity),
    Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
  have hident :
      Real.log (g / (1 - g)) + (Real.log (1 + h * (1 - g) * D) - Real.log (1 + (-h * g * D))) -
        Real.log (g / (1 - g)) - h * D =
      (Real.log (1 + h * (1 - g) * D) - h * (1 - g) * D) -
      (Real.log (1 + (-h * g * D)) - (-h * g * D)) := by ring
  rw [hident]
  have ha1 := log_one_add_abs_sub_le hu1
  have ha2 := log_one_add_abs_sub_le hu2
  have hDsq : D ^ 2 ≤ 16 := by
    have := abs_le.mp hD; nlinarith
  have hsq1 : (h * (1 - g) * D) ^ 2 ≤ 16 * h ^ 2 := by
    have h1 : (1 - g) ^ 2 * D ^ 2 ≤ 16 := by
      have : (1 - g) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg D]
    have h2 : (h * (1 - g) * D) ^ 2 = h ^ 2 * ((1 - g) ^ 2 * D ^ 2) := by ring
    rw [h2]; nlinarith [sq_nonneg h]
  have hsq2 : (-h * g * D) ^ 2 ≤ 16 * h ^ 2 := by
    have h1 : g ^ 2 * D ^ 2 ≤ 16 := by
      have : g ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg D]
    have h2 : (-h * g * D) ^ 2 = h ^ 2 * (g ^ 2 * D ^ 2) := by ring
    rw [h2]; nlinarith [sq_nonneg h]
  calc |(Real.log (1 + h * (1 - g) * D) - h * (1 - g) * D) -
        (Real.log (1 + (-h * g * D)) - (-h * g * D))|
      ≤ |Real.log (1 + h * (1 - g) * D) - h * (1 - g) * D| +
        |Real.log (1 + (-h * g * D)) - (-h * g * D)| := abs_sub ..
    _ ≤ 2 * (h * (1 - g) * D) ^ 2 + 2 * (-h * g * D) ^ 2 := add_le_add ha1 ha2
    _ ≤ 64 * h ^ 2 := by linarith

lemma gateSeq_F_step_err {h0 om0 a b : ℝ}
    (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10)
    (hab : a ^ 2 + b ^ 2 = 1) (k : ℕ) :
    |(a * cSeq h0 om0 (k + 1) + b * sSeq h0 om0 (k + 1) - 4 / 5) / omSeq h0 om0 (k + 1) -
      (a * cSeq h0 om0 k + b * sSeq h0 om0 k - 4 / 5) / omSeq h0 om0 k -
      hSeq h0 k * ((a * (-sSeq h0 om0 k) + b * cSeq h0 om0 k) +
        (a * cSeq h0 om0 k + b * sSeq h0 om0 k - 4 / 5))| ≤
      8 * (hSeq h0 k) ^ 2 + 24 * (hSeq h0 k) ^ 2 / omSeq h0 om0 k := by
  have ⟨hp, hl⟩ := hSeq_pos_le h0pos (by linarith) k
  have ⟨op, ol⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
  have ⟨hrlo, hrhi⟩ := r2Seq_bounds h0pos h0le om0pos om0le k
  set h := hSeq h0 k
  set om := omSeq h0 om0 k
  set c := cSeq h0 om0 k
  set s := sSeq h0 om0 k
  set r2 := r2Seq h0 om0 k
  set D := (a * (-s) + b * c) + (a * c + b * s - 4 / 5)
  have hcs : c ^ 2 + s ^ 2 ≤ 2 := by
    have : r2 = c ^ 2 + s ^ 2 := rfl; linarith
  have ⟨_, h2, hD⟩ := dir_drive_bounds hab hcs
  have hden_pos : 1 / 2 ≤ 1 - h * om := by nlinarith
  have hom_next : omSeq h0 om0 (k + 1) = om * (1 - h * om) := by
    simp only [omSeq, om, h]; ring
  have hcnext : a * cSeq h0 om0 (k + 1) + b * sSeq h0 om0 (k + 1) =
      (a * c + b * s) + h * om * (a * (-s) + b * c) +
      4 * h * (1 - r2) * (a * c + b * s) := by
    simp only [cSeq, sSeq, csSeq, h, om, c, s, r2, r2Seq]; ring
  have halg : (a * cSeq h0 om0 (k + 1) + b * sSeq h0 om0 (k + 1) - 4 / 5) / omSeq h0 om0 (k + 1) -
      (a * c + b * s - 4 / 5) / om - h * D =
      (h ^ 2 * om / (1 - h * om)) * D +
      (4 * h * (1 - r2) / (om * (1 - h * om))) * (a * c + b * s) := by
    rw [hom_next, hcnext]
    simp only [D]
    have hne1 : om ≠ 0 := ne_of_gt op
    have hne2 : 1 - h * om ≠ 0 := by linarith
    field_simp
    ring
  rw [halg]
  have ht1 : |(h ^ 2 * om / (1 - h * om)) * D| ≤ 8 * h ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos (by linarith)]
    have hq : h ^ 2 * om / (1 - h * om) ≤ 2 * h ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : om ≤ 1 := by linarith
      have : h ^ 2 * om ≤ h ^ 2 := by nlinarith [sq_nonneg h]
      nlinarith [sq_nonneg h]
    exact (mul_le_mul hq hD (abs_nonneg _) (by positivity)).trans (by linarith)
  have ht2 : |(4 * h * (1 - r2) / (om * (1 - h * om))) * (a * c + b * s)| ≤ 24 * h ^ 2 / om := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hp, abs_of_pos (by positivity : 0 < om * (1 - h * om))]
    have h1r2 : |1 - r2| ≤ h := by rw [abs_le]; constructor <;> linarith
    have hnum : 4 * h * |1 - r2| ≤ 4 * h ^ 2 := by nlinarith
    have hquot : 4 * h * |1 - r2| / (om * (1 - h * om)) ≤ 8 * h ^ 2 / om := by
      rw [div_le_div_iff₀ (by positivity) op]
      have h1 : 4 * h * |1 - r2| * om ≤ 4 * h ^ 2 * om :=
        mul_le_mul_of_nonneg_right hnum (le_of_lt op)
      have h2 : 4 * h ^ 2 * om ≤ 8 * h ^ 2 * (om * (1 - h * om)) := by
        have : 0 ≤ h ^ 2 * om := by positivity
        nlinarith
      linarith
    calc 4 * h * |1 - r2| / (om * (1 - h * om)) * |a * c + b * s|
        ≤ (8 * h ^ 2 / om) * (3 / 2) := mul_le_mul hquot h2 (abs_nonneg _) (by positivity)
      _ ≤ 24 * h ^ 2 / om := by
          have hq1 : (8 * h ^ 2 / om) * (3 / 2) = 12 * (h ^ 2 / om) := by ring
          have hq2 : 24 * h ^ 2 / om = 24 * (h ^ 2 / om) := by ring
          have hnn : 0 ≤ h ^ 2 / om := by positivity
          linarith
  exact (abs_add_le ..).trans (add_le_add ht1 ht2)

lemma gateSeq_log_odds_bound {h0 om0 a b g0 : ℝ}
    (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10)
    (h0_om : h0 ≤ om0 / 1000)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hg0 : 0 < g0 ∧ g0 < 1)
    (hg0_approx : |Real.log (g0 / (1 - g0)) -
      (a * cSeq h0 om0 0 + b * sSeq h0 om0 0 - 4 / 5) / om0| ≤ 1 / 2) :
    ∀ k, |Real.log (gateSeq h0 om0 a b g0 k / (1 - gateSeq h0 om0 a b g0 k)) -
      (a * cSeq h0 om0 k + b * sSeq h0 om0 k - 4 / 5) / omSeq h0 om0 k| ≤ 1 := by
  intro n
  set L : ℕ → ℝ := fun k =>
    Real.log (gateSeq h0 om0 a b g0 k / (1 - gateSeq h0 om0 a b g0 k))
  set F : ℕ → ℝ := fun k =>
    (a * cSeq h0 om0 k + b * sSeq h0 om0 k - 4 / 5) / omSeq h0 om0 k
  have hstep : ∀ k, |(L (k + 1) - F (k + 1)) - (L k - F k)| ≤
      72 * (hSeq h0 k) ^ 2 + 24 * (hSeq h0 k) ^ 2 / omSeq h0 om0 k := by
    intro k
    have ⟨hp, hl⟩ := hSeq_pos_le h0pos (by linarith) k
    have ⟨_, hrhi⟩ := r2Seq_bounds h0pos h0le om0pos om0le k
    have ⟨hglo, hghi⟩ := gateSeq_unit_interval h0pos h0le om0pos om0le hab hg0 k
    have hcs : (cSeq h0 om0 k) ^ 2 + (sSeq h0 om0 k) ^ 2 ≤ 2 := by
      have : r2Seq h0 om0 k = (cSeq h0 om0 k) ^ 2 + (sSeq h0 om0 k) ^ 2 := rfl; linarith
    have hD := (dir_drive_bounds hab hcs).2.2
    have hL := log_odds_step_err hglo hghi hp (by linarith) hD
    have hF := gateSeq_F_step_err h0pos h0le om0pos om0le hab k
    set D := (a * (-sSeq h0 om0 k) + b * cSeq h0 om0 k) +
      (a * cSeq h0 om0 k + b * sSeq h0 om0 k - 4 / 5)
    have hL' : |L (k + 1) - L k - hSeq h0 k * D| ≤ 64 * (hSeq h0 k) ^ 2 := by
      simpa [L, gateSeq, D] using hL
    have hF' : |F (k + 1) - F k - hSeq h0 k * D| ≤
        8 * (hSeq h0 k) ^ 2 + 24 * (hSeq h0 k) ^ 2 / omSeq h0 om0 k := hF
    have hcomb : (L (k + 1) - F (k + 1)) - (L k - F k) =
        (L (k + 1) - L k - hSeq h0 k * D) - (F (k + 1) - F k - hSeq h0 k * D) := by ring
    rw [hcomb]
    calc |(L (k + 1) - L k - hSeq h0 k * D) - (F (k + 1) - F k - hSeq h0 k * D)|
        ≤ |L (k + 1) - L k - hSeq h0 k * D| + |F (k + 1) - F k - hSeq h0 k * D| := abs_sub ..
      _ ≤ 64 * (hSeq h0 k) ^ 2 +
            (8 * (hSeq h0 k) ^ 2 + 24 * (hSeq h0 k) ^ 2 / omSeq h0 om0 k) := add_le_add hL' hF'
      _ = 72 * (hSeq h0 k) ^ 2 + 24 * (hSeq h0 k) ^ 2 / omSeq h0 om0 k := by ring
  have htel : (L n - F n) - (L 0 - F 0) =
      ∑ k ∈ Finset.range n, ((L (k + 1) - F (k + 1)) - (L k - F k)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hsum_err : |(L n - F n) - (L 0 - F 0)| ≤ 1 / 2 := by
    rw [htel]
    calc |∑ k ∈ Finset.range n, ((L (k + 1) - F (k + 1)) - (L k - F k))|
        ≤ ∑ k ∈ Finset.range n, |(L (k + 1) - F (k + 1)) - (L k - F k)| :=
          Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ k ∈ Finset.range n, (72 * (hSeq h0 k) ^ 2 + 24 * (hSeq h0 k) ^ 2 / omSeq h0 om0 k) :=
          Finset.sum_le_sum (fun k _ => hstep k)
      _ = 72 * ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 +
          24 * ∑ k ∈ Finset.range n, (hSeq h0 k) ^ 2 / omSeq h0 om0 k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; ring
      _ ≤ 72 * (h0 / 2) + 24 * (4 * h0 / om0) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (sum_hSeq_sq_le h0pos (by linarith) n) (by norm_num)
          · exact mul_le_mul_of_nonneg_left
              (sum_hSeq_sq_div_omSeq_le h0pos (by linarith) om0pos (by linarith) n) (by norm_num)
      _ ≤ 1 / 2 := by
          have : h0 / om0 ≤ 1 / 1000 := (div_le_iff₀ om0pos).mpr (by linarith)
          have h4 : 24 * (4 * h0 / om0) = 96 * (h0 / om0) := by ring
          linarith
  have h0_eq : |L 0 - F 0| ≤ 1 / 2 := by
    simpa [L, F, gateSeq, omSeq] using hg0_approx
  have htri : |L n - F n| ≤ |(L n - F n) - (L 0 - F 0)| + |L 0 - F 0| := by
    have := abs_add_le ((L n - F n) - (L 0 - F 0)) (L 0 - F 0)
    simpa using this
  linarith

lemma gateSeq_small_of_dir_le {h0 om0 a b g0 : ℝ}
    (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10)
    (h0_om : h0 ≤ om0 / 1000)
    (hab : a ^ 2 + b ^ 2 = 1) (hg0 : 0 < g0 ∧ g0 < 1)
    (hg0_approx : |Real.log (g0 / (1 - g0)) -
      (a * cSeq h0 om0 0 + b * sSeq h0 om0 0 - 4 / 5) / om0| ≤ 1 / 2)
    (k : ℕ) {δ : ℝ} (hdir : a * cSeq h0 om0 k + b * sSeq h0 om0 k ≤ 4 / 5 - δ) :
    gateSeq h0 om0 a b g0 k ≤ Real.exp (1 - δ / omSeq h0 om0 k) := by
  have ⟨hglo, hghi⟩ := gateSeq_unit_interval h0pos h0le om0pos om0le hab hg0 k
  have ⟨op, _⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
  have hlo := gateSeq_log_odds_bound h0pos h0le om0pos om0le h0_om hab hg0 hg0_approx k
  set g := gateSeq h0 om0 a b g0 k
  have h1 : Real.log (g / (1 - g)) ≤ 1 - δ / omSeq h0 om0 k := by
    have h2 := (abs_le.mp hlo).2
    have h3 : (a * cSeq h0 om0 k + b * sSeq h0 om0 k - 4 / 5) / omSeq h0 om0 k ≤
        -(δ / omSeq h0 om0 k) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt op)
    linarith
  have h4 : g / (1 - g) ≤ Real.exp (1 - δ / omSeq h0 om0 k) := by
    calc g / (1 - g) = Real.exp (Real.log (g / (1 - g))) :=
          (Real.exp_log (div_pos hglo (by linarith))).symm
      _ ≤ Real.exp (1 - δ / omSeq h0 om0 k) := Real.exp_le_exp.mpr h1
  have h5 : g ≤ g / (1 - g) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

lemma gateSeq_large_of_dir_ge {h0 om0 a b g0 : ℝ}
    (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10)
    (h0_om : h0 ≤ om0 / 1000)
    (hab : a ^ 2 + b ^ 2 = 1) (hg0 : 0 < g0 ∧ g0 < 1)
    (hg0_approx : |Real.log (g0 / (1 - g0)) -
      (a * cSeq h0 om0 0 + b * sSeq h0 om0 0 - 4 / 5) / om0| ≤ 1 / 2)
    (k : ℕ) {δ : ℝ} (hdir : 4 / 5 + δ ≤ a * cSeq h0 om0 k + b * sSeq h0 om0 k) :
    1 - gateSeq h0 om0 a b g0 k ≤ Real.exp (1 - δ / omSeq h0 om0 k) := by
  have ⟨hglo, hghi⟩ := gateSeq_unit_interval h0pos h0le om0pos om0le hab hg0 k
  have ⟨op, _⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
  have hlo := gateSeq_log_odds_bound h0pos h0le om0pos om0le h0_om hab hg0 hg0_approx k
  set g := gateSeq h0 om0 a b g0 k
  have h1 : δ / omSeq h0 om0 k - 1 ≤ Real.log (g / (1 - g)) := by
    have h2 := (abs_le.mp hlo).1
    have h3 : δ / omSeq h0 om0 k ≤
        (a * cSeq h0 om0 k + b * sSeq h0 om0 k - 4 / 5) / omSeq h0 om0 k :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt op)
    linarith
  have h4 : Real.log ((1 - g) / g) ≤ 1 - δ / omSeq h0 om0 k := by
    have : Real.log ((1 - g) / g) = -Real.log (g / (1 - g)) := by
      rw [Real.log_div (by linarith) (ne_of_gt hglo), Real.log_div (ne_of_gt hglo) (by linarith)]
      ring
    linarith
  have h5 : (1 - g) / g ≤ Real.exp (1 - δ / omSeq h0 om0 k) := by
    calc (1 - g) / g = Real.exp (Real.log ((1 - g) / g)) :=
          (Real.exp_log (div_pos (by linarith) hglo)).symm
      _ ≤ Real.exp (1 - δ / omSeq h0 om0 k) := Real.exp_le_exp.mpr h4
  have h6 : 1 - g ≤ (1 - g) / g := by
    rw [le_div_iff₀ hglo]
    nlinarith
  linarith

lemma rmStep_halt {r m : ℕ} (prog : Fin m → RMInstr r m)
    (regs : Fin (r + 1) → ℕ) :
    rmStep prog (Fin.last m, regs) = (Fin.last m, regs) := by
  simp [rmStep, Fin.last]

lemma rmStep_iter_halt {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ)) (t : ℕ)
    (h : cfg.1 = Fin.last m) :
    ((rmStep prog)^[t] cfg).1 = Fin.last m := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have heq : (rmStep prog)^[t] cfg = (Fin.last m, ((rmStep prog)^[t] cfg).2) :=
      Prod.ext ih rfl
    rw [heq, rmStep_halt]

/-- Degree-2 polynomial computing the next one-hot state coordinate `j`. -/
def nextPoly {r m : ℕ} (prog : Fin m → RMInstr r m)
    (q : Fin (m + 1) → ℝ) (z : Fin (r + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  (∑ u : Fin m,
    match prog u with
    | .inc _ nxt => if j = nxt then q u.castSucc else 0
    | .decJz reg onZ onP =>
      (if j = onZ then q u.castSucc * z reg else 0) +
      (if j = onP then q u.castSucc * (1 - z reg) else 0)) +
  (if j = Fin.last m then q (Fin.last m) else 0)

/-- Degree-2 polynomial computing the counter delta (`+1`, `0`, or `-1`) for register `i`. -/
def actPoly {r m : ℕ} (prog : Fin m → RMInstr r m)
    (q : Fin (m + 1) → ℝ) (z : Fin (r + 1) → ℝ) (i : Fin (r + 1)) : ℝ :=
  ∑ u : Fin m,
    match prog u with
    | .inc reg _ => if i = reg then q u.castSucc else 0
    | .decJz reg _ _ => if i = reg then -(q u.castSucc * (1 - z reg)) else 0

/-- Exact integer delta `regs' i - regs i ∈ {-1, 0, 1}` of one `rmStep`. -/
def rmDelta {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ)) (i : Fin (r + 1)) : ℝ :=
  ((rmStep prog cfg).2 i : ℝ) - (cfg.2 i : ℝ)

def oneHot {k : ℕ} (s j : Fin k) : ℝ := if j = s then 1 else 0
def zeroBit (a : ℕ) : ℝ := if a = 0 then 1 else 0

lemma rmDelta_bounds {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ)) (i : Fin (r + 1)) :
    |rmDelta prog cfg i| ≤ 1 := by
  unfold rmDelta rmStep
  split_ifs with hs
  · cases prog ⟨cfg.1.val, hs⟩ with
    | inc reg nxt =>
      by_cases hi : i = reg
      · subst hi; simp [Function.update]
      · simp [hi, Function.update]
    | decJz reg onZ onP =>
      by_cases h0 : cfg.2 reg = 0
      · simp [h0]
      · by_cases hi : i = reg
        · subst hi
          have h1 : 1 ≤ cfg.2 i := Nat.one_le_iff_ne_zero.mpr h0
          simp only [h0, ↓reduceIte, Function.update_self]
          rw [Nat.cast_sub h1]
          push_cast
          norm_num
        · simp [h0, hi, Function.update]
  · simp

lemma nextPoly_exact {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ)) (j : Fin (m + 1)) :
    nextPoly prog (oneHot cfg.1) (fun i => zeroBit (cfg.2 i)) j =
      oneHot (rmStep prog cfg).1 j := by
  unfold nextPoly oneHot zeroBit rmStep
  by_cases hs : cfg.1.val < m
  · let u0 : Fin m := ⟨cfg.1.val, hs⟩
    have hcast : u0.castSucc = cfg.1 := Fin.ext rfl
    have hlast : Fin.last m ≠ cfg.1 := by
      intro heq
      have : m = cfg.1.val := congrArg Fin.val heq
      omega
    have hsum : (∑ u : Fin m,
        match prog u with
        | .inc _ nxt => if j = nxt then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) else 0
        | .decJz reg onZ onP =>
          (if j = onZ then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) *
            (if cfg.2 reg = 0 then 1 else 0) else 0) +
          (if j = onP then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) *
            (1 - if cfg.2 reg = 0 then 1 else 0) else 0)) =
        match prog u0 with
        | .inc _ nxt => if j = nxt then 1 else 0
        | .decJz reg onZ onP =>
          (if j = onZ then (if cfg.2 reg = 0 then 1 else 0) else 0) +
          (if j = onP then (1 - if cfg.2 reg = 0 then 1 else 0) else 0) := by
      rw [Finset.sum_eq_single u0]
      · simp [hcast]
      · intro u _ hne
        have hne' : u.castSucc ≠ cfg.1 := by
          intro h
          apply hne
          have hval : u.val = cfg.1.val := congrArg Fin.val h
          exact Fin.ext hval
        cases hprog : prog u <;> simp [hne']
      · intro h; exact absurd (Finset.mem_univ u0) h
    simp only [hsum, hlast, ↓reduceIte, hs, ↓reduceDIte]
    cases hprog : prog u0 with
    | inc reg nxt => simp
    | decJz reg onZ onP =>
      by_cases h0 : cfg.2 reg = 0 <;> simp [h0]
  · have hlast : cfg.1 = Fin.last m := Fin.ext (by
      have := cfg.1.isLt
      simp [Fin.last]
      omega)
    have hsum : (∑ u : Fin m,
        match prog u with
        | .inc _ nxt => if j = nxt then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) else 0
        | .decJz reg onZ onP =>
          (if j = onZ then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) *
            (if cfg.2 reg = 0 then 1 else 0) else 0) +
          (if j = onP then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) *
            (1 - if cfg.2 reg = 0 then 1 else 0) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      have hne : u.castSucc ≠ cfg.1 := by
        intro h
        have hval : u.val = cfg.1.val := congrArg Fin.val h
        have hu := u.isLt
        omega
      cases hprog : prog u <;> simp [hne]
    rw [hsum, zero_add, dif_neg hs, hlast]
    simp

lemma actPoly_exact {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ)) (i : Fin (r + 1)) :
    actPoly prog (oneHot cfg.1) (fun l => zeroBit (cfg.2 l)) i =
      rmDelta prog cfg i := by
  unfold actPoly rmDelta oneHot zeroBit rmStep
  by_cases hs : cfg.1.val < m
  · let u0 : Fin m := ⟨cfg.1.val, hs⟩
    have hcast : u0.castSucc = cfg.1 := Fin.ext rfl
    have hsum : (∑ u : Fin m,
        match prog u with
        | .inc reg _ => if i = reg then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) else 0
        | .decJz reg _ _ =>
          if i = reg then -((if u.castSucc = cfg.1 then (1 : ℝ) else 0) *
            (1 - if cfg.2 reg = 0 then 1 else 0)) else 0) =
        match prog u0 with
        | .inc reg _ => if i = reg then 1 else 0
        | .decJz reg _ _ =>
          if i = reg then -(1 - if cfg.2 reg = 0 then 1 else 0) else 0 := by
      rw [Finset.sum_eq_single u0]
      · simp [hcast]
      · intro u _ hne
        have hne' : u.castSucc ≠ cfg.1 := by
          intro h
          apply hne
          have hval : u.val = cfg.1.val := congrArg Fin.val h
          exact Fin.ext hval
        cases hprog : prog u <;> simp [hne']
      · intro h; exact absurd (Finset.mem_univ u0) h
    simp only [hsum, hs, ↓reduceDIte]
    cases hprog : prog u0 with
    | inc reg nxt =>
      by_cases hi : i = reg
      · subst hi; simp [Function.update]
      · simp [hi, Function.update]
    | decJz reg onZ onP =>
      by_cases h0 : cfg.2 reg = 0
      · simp [h0]
      · by_cases hi : i = reg
        · subst hi
          have hpos : 1 ≤ cfg.2 i := Nat.one_le_iff_ne_zero.mpr h0
          simp only [h0, ↓reduceIte, Function.update_self]
          rw [Nat.cast_sub hpos]
          push_cast
          ring
        · simp [h0, hi, Function.update]
  · have hsum : (∑ u : Fin m,
        match prog u with
        | .inc reg _ => if i = reg then (if u.castSucc = cfg.1 then (1 : ℝ) else 0) else 0
        | .decJz reg _ _ =>
          if i = reg then -((if u.castSucc = cfg.1 then (1 : ℝ) else 0) *
            (1 - if cfg.2 reg = 0 then 1 else 0)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      have hne : u.castSucc ≠ cfg.1 := by
        intro h
        have hval : u.val = cfg.1.val := congrArg Fin.val h
        have hu := u.isLt
        omega
      cases hprog : prog u <;> simp [hne]
    rw [hsum]
    simp only [hs, ↓reduceDIte, sub_self]

lemma nextPoly_bound {r m : ℕ} (prog : Fin m → RMInstr r m)
    {q : Fin (m + 1) → ℝ} {z : Fin (r + 1) → ℝ}
    (hq : ∀ j, |q j| ≤ 2) (hz : ∀ i, |z i| ≤ 2) (j : Fin (m + 1)) :
    |nextPoly prog q z j| ≤ 12 * (m + 1 : ℝ) := by
  unfold nextPoly
  have h1 : |(∑ u : Fin m,
      match prog u with
      | .inc _ nxt => if j = nxt then q u.castSucc else 0
      | .decJz reg onZ onP =>
        (if j = onZ then q u.castSucc * z reg else 0) +
        (if j = onP then q u.castSucc * (1 - z reg) else 0))| ≤ 10 * (m : ℝ) := by
    calc |(∑ u : Fin m, _)|
        ≤ ∑ u : Fin m, |_| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _u : Fin m, (10 : ℝ) := by
          apply Finset.sum_le_sum
          intro u _
          have hqu := hq u.castSucc
          cases prog u with
          | inc _ nxt =>
            dsimp only
            split_ifs
            · linarith
            · simp
          | decJz reg onZ onP =>
            dsimp only
            have hzr := hz reg
            have h1z : |1 - z reg| ≤ 3 := by
              have := abs_le.mp hzr; rw [abs_le]; constructor <;> linarith
            have hp1 : |q u.castSucc * z reg| ≤ 4 := by
              rw [abs_mul]; nlinarith [abs_nonneg (q u.castSucc), abs_nonneg (z reg)]
            have hp2 : |q u.castSucc * (1 - z reg)| ≤ 6 := by
              rw [abs_mul]; nlinarith [abs_nonneg (q u.castSucc), abs_nonneg (1 - z reg)]
            have ha1 : |(if j = onZ then q u.castSucc * z reg else 0)| ≤ 4 := by
              split_ifs
              · exact hp1
              · simp
            have ha2 : |(if j = onP then q u.castSucc * (1 - z reg) else 0)| ≤ 6 := by
              split_ifs
              · exact hp2
              · simp
            exact (abs_add_le ..).trans (by linarith)
      _ = 10 * (m : ℝ) := by simp [mul_comm]
  have h2 : |(if j = Fin.last m then q (Fin.last m) else 0)| ≤ 2 := by
    have := hq (Fin.last m)
    split_ifs
    · exact this
    · simp
  exact (abs_add_le ..).trans (by linarith)

lemma actPoly_bound {r m : ℕ} (prog : Fin m → RMInstr r m)
    {q : Fin (m + 1) → ℝ} {z : Fin (r + 1) → ℝ}
    (hq : ∀ j, |q j| ≤ 2) (hz : ∀ i, |z i| ≤ 2) (i : Fin (r + 1)) :
    |actPoly prog q z i| ≤ 6 * (m + 1 : ℝ) := by
  unfold actPoly
  calc |∑ u : Fin m, _|
      ≤ ∑ u : Fin m, |_| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _u : Fin m, (6 : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        have hqu := hq u.castSucc
        cases prog u with
        | inc reg _ =>
          dsimp only
          split_ifs
          · linarith
          · simp
        | decJz reg _ _ =>
          dsimp only
          have hzr := hz reg
          have h1z : |1 - z reg| ≤ 3 := by
            have := abs_le.mp hzr; rw [abs_le]; constructor <;> linarith
          have hp : |-(q u.castSucc * (1 - z reg))| ≤ 6 := by
            rw [abs_neg, abs_mul]; nlinarith [abs_nonneg (q u.castSucc), abs_nonneg (1 - z reg)]
          split_ifs
          · exact hp
          · simp
    _ = 6 * (m : ℝ) := by simp [mul_comm]
    _ ≤ 6 * (m + 1 : ℝ) := by linarith

lemma mul_bit_err {a a0 b b0 ε : ℝ} (hb : b0 = 0 ∨ b0 = 1) (ha : a0 = 0 ∨ a0 = 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hea : |a - a0| ≤ ε) (heb : |b - b0| ≤ ε) :
    |a * b - a0 * b0| ≤ 3 * ε := by
  have hb_abs : |b| ≤ 2 := by
    have h1 := abs_le.mp heb
    rcases hb with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith)
  have ha0_abs : |a0| ≤ 1 := by
    rcases ha with rfl | rfl <;> norm_num
  have hid : a * b - a0 * b0 = (a - a0) * b + a0 * (b - b0) := by ring
  rw [hid]
  calc |(a - a0) * b + a0 * (b - b0)|
      ≤ |(a - a0) * b| + |a0 * (b - b0)| := abs_add_le ..
    _ = |a - a0| * |b| + |a0| * |b - b0| := by rw [abs_mul, abs_mul]
    _ ≤ ε * 2 + 1 * ε := add_le_add
        (mul_le_mul hea hb_abs (abs_nonneg _) hε)
        (mul_le_mul ha0_abs heb (abs_nonneg _) (by norm_num))
    _ = 3 * ε := by ring

lemma nextPoly_approx {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ))
    {q : Fin (m + 1) → ℝ} {z : Fin (r + 1) → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hq : ∀ j, |q j - oneHot cfg.1 j| ≤ ε)
    (hz : ∀ i, |z i - zeroBit (cfg.2 i)| ≤ ε) (j : Fin (m + 1)) :
    |nextPoly prog q z j - oneHot (rmStep prog cfg).1 j| ≤ 6 * (m + 1 : ℝ) * ε := by
  rw [← nextPoly_exact prog cfg j]
  unfold nextPoly
  set q0 := oneHot cfg.1
  set z0 := fun i => zeroBit (cfg.2 i)
  have hq0_bit : ∀ u, q0 u = 0 ∨ q0 u = 1 := fun u => by
    unfold q0 oneHot; split_ifs <;> simp
  have hz0_bit : ∀ i, z0 i = 0 ∨ z0 i = 1 := fun i => by
    unfold z0 zeroBit; split_ifs <;> simp
  have h1z0_bit : ∀ i, 1 - z0 i = 0 ∨ 1 - z0 i = 1 := fun i => by
    rcases hz0_bit i with h | h <;> simp [h]
  have h1z_err : ∀ i, |(1 - z i) - (1 - z0 i)| ≤ ε := fun i => by
    have : (1 - z i) - (1 - z0 i) = -(z i - z0 i) := by ring
    rw [this, abs_neg]; exact hz i
  have hsum : |(∑ u : Fin m,
        match prog u with
        | .inc _ nxt => if j = nxt then q u.castSucc else 0
        | .decJz reg onZ onP =>
          (if j = onZ then q u.castSucc * z reg else 0) +
          (if j = onP then q u.castSucc * (1 - z reg) else 0)) -
      (∑ u : Fin m,
        match prog u with
        | .inc _ nxt => if j = nxt then q0 u.castSucc else 0
        | .decJz reg onZ onP =>
          (if j = onZ then q0 u.castSucc * z0 reg else 0) +
          (if j = onP then q0 u.castSucc * (1 - z0 reg) else 0))| ≤ 6 * (m : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ u : Fin m, _|
        ≤ ∑ u : Fin m, |_| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _u : Fin m, (6 * ε) := by
          apply Finset.sum_le_sum
          intro u _
          cases prog u with
          | inc _ nxt =>
            dsimp only
            split_ifs
            · exact (hq u.castSucc).trans (by linarith)
            · simp; linarith
          | decJz reg onZ onP =>
            dsimp only
            have hm1 := mul_bit_err (hz0_bit reg) (hq0_bit u.castSucc) hε hε1 (hq u.castSucc) (hz reg)
            have hm2 := mul_bit_err (h1z0_bit reg) (hq0_bit u.castSucc) hε hε1 (hq u.castSucc) (h1z_err reg)
            have ha1 : |(if j = onZ then q u.castSucc * z reg else 0) -
                (if j = onZ then q0 u.castSucc * z0 reg else 0)| ≤ 3 * ε := by
              split_ifs <;> [exact hm1; (simp; linarith)]
            have ha2 : |(if j = onP then q u.castSucc * (1 - z reg) else 0) -
                (if j = onP then q0 u.castSucc * (1 - z0 reg) else 0)| ≤ 3 * ε := by
              split_ifs <;> [exact hm2; (simp; linarith)]
            have hcomb : ((if j = onZ then q u.castSucc * z reg else 0) +
                (if j = onP then q u.castSucc * (1 - z reg) else 0)) -
                ((if j = onZ then q0 u.castSucc * z0 reg else 0) +
                (if j = onP then q0 u.castSucc * (1 - z0 reg) else 0)) =
                ((if j = onZ then q u.castSucc * z reg else 0) -
                (if j = onZ then q0 u.castSucc * z0 reg else 0)) +
                ((if j = onP then q u.castSucc * (1 - z reg) else 0) -
                (if j = onP then q0 u.castSucc * (1 - z0 reg) else 0)) := by ring
            rw [hcomb]
            exact (abs_add_le ..).trans (by linarith)
      _ = 6 * (m : ℝ) * ε := by simp; ring
  have hlast : |(if j = Fin.last m then q (Fin.last m) else 0) -
      (if j = Fin.last m then q0 (Fin.last m) else 0)| ≤ ε := by
    split_ifs
    · exact hq (Fin.last m)
    · simp; linarith
  have hrew : ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) := fun _ _ _ _ => by ring
  rw [hrew]
  exact (abs_add_le ..).trans (by linarith)

lemma actPoly_approx {r m : ℕ} (prog : Fin m → RMInstr r m)
    (cfg : Fin (m + 1) × (Fin (r + 1) → ℕ))
    {q : Fin (m + 1) → ℝ} {z : Fin (r + 1) → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hq : ∀ j, |q j - oneHot cfg.1 j| ≤ ε)
    (hz : ∀ i, |z i - zeroBit (cfg.2 i)| ≤ ε) (i : Fin (r + 1)) :
    |actPoly prog q z i - rmDelta prog cfg i| ≤ 3 * (m + 1 : ℝ) * ε := by
  rw [← actPoly_exact prog cfg i]
  unfold actPoly
  set q0 := oneHot cfg.1
  set z0 := fun l => zeroBit (cfg.2 l)
  have hq0_bit : ∀ u, q0 u = 0 ∨ q0 u = 1 := fun u => by
    unfold q0 oneHot; split_ifs <;> simp
  have h1z0_bit : ∀ l, 1 - z0 l = 0 ∨ 1 - z0 l = 1 := fun l => by
    unfold z0 zeroBit; split_ifs <;> simp
  have h1z_err : ∀ l, |(1 - z l) - (1 - z0 l)| ≤ ε := fun l => by
    have : (1 - z l) - (1 - z0 l) = -(z l - z0 l) := by ring
    rw [this, abs_neg]; exact hz l
  rw [← Finset.sum_sub_distrib]
  calc |∑ u : Fin m, _|
      ≤ ∑ u : Fin m, |_| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _u : Fin m, (3 * ε) := by
        apply Finset.sum_le_sum
        intro u _
        cases prog u with
        | inc reg _ =>
          dsimp only
          split_ifs
          · exact (hq u.castSucc).trans (by linarith)
          · simp; linarith
        | decJz reg _ _ =>
          dsimp only
          have hm := mul_bit_err (h1z0_bit reg) (hq0_bit u.castSucc) hε hε1 (hq u.castSucc) (h1z_err reg)
          split_ifs
          · have : -(q u.castSucc * (1 - z reg)) - -(q0 u.castSucc * (1 - z0 reg)) =
                -(q u.castSucc * (1 - z reg) - q0 u.castSucc * (1 - z0 reg)) := by ring
            rw [this, abs_neg]; exact hm
          · simp; linarith
    _ = 3 * (m : ℝ) * ε := by simp; ring
    _ ≤ 3 * (m + 1 : ℝ) * ε := by nlinarith

/-! ## Section 3B: Contraction, drift, and bistable lemmas -/

lemma exp_neg_inv_le_cube (u : ℝ) (hu : 0 < u) : Real.exp (-(1 / u)) ≤ 6 * u ^ 3 := by
  have h1 : (1 / u) ^ 3 / 6 ≤ Real.exp (1 / u) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 1 / u) (by positivity) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu
    have hpow : (1 / u) ^ 3 / 6 = (u ^ 3)⁻¹ / 6 := by field_simp
    have hsq_pos : 0 ≤ (u ^ 2)⁻¹ / 2 := by positivity
    rw [hpow, one_div]
    linarith
  rw [Real.exp_neg]
  have hpos : 0 < (1 / u) ^ 3 / 6 := by positivity
  have h2 : (Real.exp (1 / u))⁻¹ ≤ ((1 / u) ^ 3 / 6)⁻¹ := inv_anti₀ hpos h1
  have h3 : ((1 / u) ^ 3 / 6)⁻¹ = 6 * u ^ 3 := by field_simp
  linarith

lemma tSeq_sub_eq_sum (h0 : ℝ) {a b : ℕ} (hab : a ≤ b) :
    tSeq h0 b - tSeq h0 a = ∑ k ∈ Finset.Ico a b, hSeq h0 k := by
  induction b with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hab
    subst this; simp [tSeq]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hle, ← ih hle]
      simp only [tSeq]; ring

lemma tSeq_mono {h0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) {a b : ℕ} (hab : a ≤ b) :
    tSeq h0 a ≤ tSeq h0 b := by
  rw [← sub_nonneg, tSeq_sub_eq_sum h0 hab]
  exact Finset.sum_nonneg (fun k _ => le_of_lt (hSeq_pos_le h0pos h0le k).1)

lemma hSeq_le_omSeq_ratio {h0 om0 : ℝ} (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 100)
    (om0pos : 0 < om0) (om0le : om0 ≤ 1 / 10) (k : ℕ) :
    hSeq h0 k ≤ (2 * h0 / om0) * omSeq h0 om0 k := by
  have ⟨op, _⟩ := omSeq_pos_le h0pos (by linarith) om0pos (by linarith) k
  have hh := hSeq_le_exp h0pos (by linarith) k
  have hinv := inv_omSeq_le h0pos (by linarith) om0pos (by linarith) k
  have ht := tSeq_nonneg h0pos (by linarith) k
  have hom_inv : 1 ≤ om0⁻¹ := (one_le_inv₀ om0pos).mpr (by linarith)
  have hexp_ge : 1 + 2 * tSeq h0 k ≤ Real.exp (2 * tSeq h0 k) := by
    linarith [Real.add_one_le_exp (2 * tSeq h0 k)]
  have hinv_le : (omSeq h0 om0 k)⁻¹ ≤ 2 * om0⁻¹ * Real.exp (2 * tSeq h0 k) := by
    calc (omSeq h0 om0 k)⁻¹ ≤ om0⁻¹ + tSeq h0 k + 1 := hinv
      _ ≤ 2 * om0⁻¹ * (1 + 2 * tSeq h0 k) := by nlinarith
      _ ≤ 2 * om0⁻¹ * Real.exp (2 * tSeq h0 k) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have hmul : hSeq h0 k * (omSeq h0 om0 k)⁻¹ ≤ 2 * h0 / om0 := by
    calc hSeq h0 k * (omSeq h0 om0 k)⁻¹
        ≤ (h0 * Real.exp (-2 * tSeq h0 k)) * (2 * om0⁻¹ * Real.exp (2 * tSeq h0 k)) :=
          mul_le_mul hh hinv_le (by positivity) (by positivity)
      _ = 2 * h0 * om0⁻¹ * (Real.exp (-2 * tSeq h0 k) * Real.exp (2 * tSeq h0 k)) := by ring
      _ = 2 * h0 / om0 := by
          rw [← Real.exp_add]
          have h0e : -2 * tSeq h0 k + 2 * tSeq h0 k = 0 := by ring
          rw [h0e, Real.exp_zero, mul_one, div_eq_mul_inv]
  have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt op)
  rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt op), mul_one] at hmul2

lemma drift_bound {h0 B : ℝ} {e : ℕ → ℝ} {a b : ℕ}
    (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → e (k + 1) ≤ e k + B * hSeq h0 k) :
    ∀ k, a ≤ k → k ≤ b → e k ≤ e a + B * (tSeq h0 k - tSeq h0 a) := by
  intro k hak hkb
  induction k with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hak
    subst this; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hak with rfl | hlt
    · simp
    · have hak' : a ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_lt : k < b := Nat.lt_of_succ_le hkb
      have h1 := ih hak' (le_of_lt hk_lt)
      have h2 := hstep k hak' hk_lt
      simp only [tSeq]
      linarith

lemma contraction_bound {h0 c B : ℝ} {e : ℕ → ℝ} {a b : ℕ}
    (h0pos : 0 < h0) (h0le : h0 ≤ 1 / 4) (hc : 0 < c) (hB : 0 ≤ B) (hch : c * h0 ≤ 1)
    (hab : a ≤ b) (he_nn : ∀ k, a ≤ k → k ≤ b → 0 ≤ e k)
    (hstep : ∀ k, a ≤ k → k < b → e (k + 1) ≤ (1 - c * hSeq h0 k) * e k + B * hSeq h0 k) :
    (∀ k, a ≤ k → k ≤ b → e k ≤ max (e a) (B / c)) ∧
    e b ≤ B / c + e a * Real.exp (-c * (tSeq h0 b - tSeq h0 a)) := by
  set d : ℕ → ℝ := fun k => max (e k - B / c) 0
  have hd_ind : ∀ k, a ≤ k → k ≤ b →
      d k ≤ d a * Real.exp (-c * (tSeq h0 k - tSeq h0 a)) := by
    intro k hak hkb
    induction k with
    | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero hak
      subst this; simp [d]
    | succ k ih =>
      rcases eq_or_lt_of_le hak with rfl | hlt
      · simp
      · have hak' : a ≤ k := Nat.lt_succ_iff.mp hlt
        have hk_lt : k < b := Nat.lt_of_succ_le hkb
        have hih := ih hak' (le_of_lt hk_lt)
        have ⟨hp, hl⟩ := hSeq_pos_le h0pos h0le k
        have h1mc : 0 ≤ 1 - c * hSeq h0 k := by nlinarith
        have h1_le_exp : 1 - c * hSeq h0 k ≤ Real.exp (-c * hSeq h0 k) := by
          linarith [Real.add_one_le_exp (-c * hSeq h0 k)]
        have hdk_nn : 0 ≤ d k := le_max_right _ _
        have hstep_d : d (k + 1) ≤ (1 - c * hSeq h0 k) * d k := by
          simp only [d]
          apply max_le
          · have hst := hstep k hak' hk_lt
            have hbc : B * hSeq h0 k = c * hSeq h0 k * (B / c) := by field_simp [ne_of_gt hc]
            have hsub : e (k + 1) - B / c ≤ (1 - c * hSeq h0 k) * (e k - B / c) := by linarith
            exact hsub.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h1mc)
          · exact mul_nonneg h1mc hdk_nn
        calc d (k + 1) ≤ (1 - c * hSeq h0 k) * d k := hstep_d
          _ ≤ Real.exp (-c * hSeq h0 k) * (d a * Real.exp (-c * (tSeq h0 k - tSeq h0 a))) :=
              mul_le_mul h1_le_exp hih hdk_nn (le_of_lt (Real.exp_pos _))
          _ = d a * Real.exp (-c * (tSeq h0 (k + 1) - tSeq h0 a)) := by
              simp only [tSeq]
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
  constructor
  · intro k hak hkb
    have h1 := hd_ind k hak hkb
    have htm : 0 ≤ tSeq h0 k - tSeq h0 a := sub_nonneg.mpr (tSeq_mono h0pos h0le hak)
    have hexp1 : Real.exp (-c * (tSeq h0 k - tSeq h0 a)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hda_nn : 0 ≤ d a := le_max_right _ _
    have h2 : d k ≤ d a := h1.trans (mul_le_of_le_one_right hda_nn hexp1)
    have h3 : e k - B / c ≤ d k := le_max_left _ _
    have h4 : B / c + d a = max (e a) (B / c) := by
      simp only [d]
      rcases le_total (e a) (B / c) with hle | hge
      · rw [max_eq_right (by linarith), max_eq_right hle]; ring
      · rw [max_eq_left (by linarith), max_eq_left hge]; ring
    linarith
  · have h1 := hd_ind b hab le_rfl
    have h2 : e b - B / c ≤ d b := le_max_left _ _
    have hda : d a ≤ e a := by
      simp only [d]
      exact max_le (by have : 0 ≤ B / c := div_nonneg hB (le_of_lt hc); linarith) (he_nn a le_rfl hab)
    have h3 : d a * Real.exp (-c * (tSeq h0 b - tSeq h0 a)) ≤
        e a * Real.exp (-c * (tSeq h0 b - tSeq h0 a)) :=
      mul_le_mul_of_nonneg_right hda (le_of_lt (Real.exp_pos _))
    linarith

lemma bistable_step_bound {u b α : ℝ} (hb : b = 0 ∨ b = 1)
    (hu : |u - b| ≤ 1 / 5) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) :
    |(u + α * u * (1 - u) * (2 * u - 1)) - b| ≤ (1 - α / 3) * |u - b| := by
  rcases hb with rfl | rfl
  · simp only [sub_zero] at hu ⊢
    have ⟨hlo, hhi⟩ := abs_le.mp hu
    have hfac : u + α * u * (1 - u) * (2 * u - 1) = u * (1 - α * ((1 - u) * (1 - 2 * u))) := by
      ring
    rw [hfac, abs_mul]
    have hprod_lo : 1 / 3 ≤ (1 - u) * (1 - 2 * u) := by nlinarith
    have hprod_hi : (1 - u) * (1 - 2 * u) ≤ 2 := by nlinarith
    have hpos : 0 ≤ 1 - α * ((1 - u) * (1 - 2 * u)) := by nlinarith
    rw [abs_of_nonneg hpos]
    have hle : 1 - α * ((1 - u) * (1 - 2 * u)) ≤ 1 - α / 3 := by nlinarith
    nlinarith [abs_nonneg u]
  · set e := u - 1
    have ⟨hlo, hhi⟩ := abs_le.mp hu
    have hfac : (u + α * u * (1 - u) * (2 * u - 1)) - 1 =
        e * (1 - α * ((1 + e) * (1 + 2 * e))) := by
      simp only [e]; ring
    rw [hfac, abs_mul]
    have hprod_lo : 1 / 3 ≤ (1 + e) * (1 + 2 * e) := by nlinarith
    have hprod_hi : (1 + e) * (1 + 2 * e) ≤ 2 := by nlinarith
    have hpos : 0 ≤ 1 - α * ((1 + e) * (1 + 2 * e)) := by nlinarith
    rw [abs_of_nonneg hpos]
    have hle : 1 - α * ((1 + e) * (1 + 2 * e)) ≤ 1 - α / 3 := by nlinarith
    nlinarith [abs_nonneg e]

lemma linear_track_step_bound {u target T err α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |(u + α * (target - u) + err) - T| ≤ (1 - α) * |u - T| + α * |target - T| + |err| := by
  have hid : (u + α * (target - u) + err) - T = (1 - α) * (u - T) + α * (target - T) + err := by
    ring
  rw [hid]
  have h1 := abs_add_le ((1 - α) * (u - T) + α * (target - T)) err
  have h2 := abs_add_le ((1 - α) * (u - T)) (α * (target - T))
  have h3 : |(1 - α) * (u - T)| = (1 - α) * |u - T| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  have h4 : |α * (target - T)| = α * |target - T| := by
    rw [abs_mul, abs_of_nonneg hα0]
  linarith

/-! ## Section 3C: Trigonometric quadrant bounds, checkpoints, and counter integral -/

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9
  linarith

lemma sqrt_two_div_two_bounds : 7 / 10 ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 ≤ 71 / 100 := by
  have hsq_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

lemma cos_pi_div_eight_ge : 9 / 10 ≤ Real.cos (Real.pi / 8) := by
  have hcos_pos : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdbl : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    have := Real.cos_two_mul (Real.pi / 8)
    have hmul : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rwa [hmul] at this
  rw [Real.cos_pi_div_four] at hdbl
  have hlo := sqrt_two_div_two_bounds.1
  nlinarith

lemma sin_pi_div_eight_ge : 1 / 3 ≤ Real.sin (Real.pi / 8) := by
  have hsin_pos : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hdbl : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
    have := Real.cos_two_mul' (Real.pi / 8)
    have hmul : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [hmul] at this
    have hpy := Real.sin_sq_add_cos_sq (Real.pi / 8)
    linarith
  rw [Real.cos_pi_div_four] at hdbl
  have hhi := sqrt_two_div_two_bounds.2
  nlinarith

lemma theta0_bounds :
    -Real.pi / 4 < Real.arctan (-20 / 21) ∧ Real.arctan (-20 / 21) < -Real.pi / 6 := by
  constructor
  · have h1 : Real.arctan (-1) = -Real.pi / 4 := by
      rw [Real.arctan_neg, Real.arctan_one]; ring
    rw [← h1]
    exact Real.arctan_strictMono (by norm_num)
  · have h1 : Real.arctan (-(1 / Real.sqrt 3)) = -Real.pi / 6 := by
      rw [Real.arctan_neg, show (1 : ℝ) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ by rw [one_div],
        Real.arctan_inv_sqrt_three]
      ring
    rw [← h1]
    apply Real.arctan_strictMono
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_ge : 17 / 10 ≤ Real.sqrt 3 := by nlinarith
    have hinv : 1 / Real.sqrt 3 ≤ 10 / 17 := by
      rw [div_le_div_iff₀ hsq3_pos (by norm_num)]
      linarith
    linarith

lemma arccos_four_fifths_props :
    Real.pi / 8 < Real.arccos (4 / 5) ∧ Real.arccos (4 / 5) < Real.pi / 4 ∧
    Real.cos (Real.arccos (4 / 5)) = 4 / 5 ∧ Real.sin (Real.arccos (4 / 5)) = 3 / 5 := by
  have hcos : Real.cos (Real.arccos (4 / 5)) = 4 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.arccos (4 / 5)) = 3 / 5 := by
    rw [Real.sin_arccos]
    have : (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hmem : Real.arccos (4 / 5) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  refine ⟨?_, ?_, hcos, hsin⟩
  · by_contra hle
    have hle' : Real.arccos (4 / 5) ≤ Real.pi / 8 := not_lt.mp hle
    have hmono := Real.strictAntiOn_cos.antitoneOn
      hmem ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle'
    rw [hcos] at hmono
    linarith [cos_pi_div_eight_ge]
  · by_contra hle
    have hle' : Real.pi / 4 ≤ Real.arccos (4 / 5) := not_lt.mp hle
    have hmono := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hmem hle'
    rw [hcos, Real.cos_pi_div_four] at hmono
    linarith [sqrt_two_div_two_bounds.2]

/-- Bundle of clock and gate parameters satisfying all baseline smallness invariants. -/
structure ClockParams where
  h0 : ℝ
  om0 : ℝ
  g10 : ℝ
  g20 : ℝ
  g30 : ℝ
  g40 : ℝ
  h0_pos : 0 < h0
  h0_le : h0 ≤ 1 / 100
  om0_pos : 0 < om0
  om0_le : om0 ≤ 1 / 1000
  h0_om : h0 ≤ om0 / 1000
  g10_mem : 0 < g10 ∧ g10 < 1
  g20_mem : 0 < g20 ∧ g20 < 1
  g30_mem : 0 < g30 ∧ g30 < 1
  g40_mem : 0 < g40 ∧ g40 < 1
  g10_approx : |Real.log (g10 / (1 - g10)) - (1 * cSeq h0 om0 0 + 0 * sSeq h0 om0 0 - 4 / 5) / om0| ≤ 1 / 2
  g20_approx : |Real.log (g20 / (1 - g20)) - (0 * cSeq h0 om0 0 + 1 * sSeq h0 om0 0 - 4 / 5) / om0| ≤ 1 / 2
  g30_approx : |Real.log (g30 / (1 - g30)) - ((-1) * cSeq h0 om0 0 + 0 * sSeq h0 om0 0 - 4 / 5) / om0| ≤ 1 / 2
  g40_approx : |Real.log (g40 / (1 - g40)) - (0 * cSeq h0 om0 0 + (-1) * sSeq h0 om0 0 - 4 / 5) / om0| ≤ 1 / 2

namespace ClockParams

noncomputable abbrev h (P : ClockParams) (k : ℕ) : ℝ := hSeq P.h0 k
noncomputable abbrev t (P : ClockParams) (k : ℕ) : ℝ := tSeq P.h0 k
noncomputable abbrev om (P : ClockParams) (k : ℕ) : ℝ := omSeq P.h0 P.om0 k
noncomputable abbrev c (P : ClockParams) (k : ℕ) : ℝ := cSeq P.h0 P.om0 k
noncomputable abbrev s (P : ClockParams) (k : ℕ) : ℝ := sSeq P.h0 P.om0 k
noncomputable abbrev r2 (P : ClockParams) (k : ℕ) : ℝ := r2Seq P.h0 P.om0 k
noncomputable abbrev th (P : ClockParams) (k : ℕ) : ℝ := thetaSeq P.h0 P.om0 k
noncomputable abbrev g1 (P : ClockParams) (k : ℕ) : ℝ := gateSeq P.h0 P.om0 1 0 P.g10 k
noncomputable abbrev g2 (P : ClockParams) (k : ℕ) : ℝ := gateSeq P.h0 P.om0 0 1 P.g20 k
noncomputable abbrev g3 (P : ClockParams) (k : ℕ) : ℝ := gateSeq P.h0 P.om0 (-1) 0 P.g30 k
noncomputable abbrev g4 (P : ClockParams) (k : ℕ) : ℝ := gateSeq P.h0 P.om0 0 (-1) P.g40 k

lemma om0_le_tenth (P : ClockParams) : P.om0 ≤ 1 / 10 := by linarith [P.om0_le]

lemma h_pos_le (P : ClockParams) (k : ℕ) : 0 < P.h k ∧ P.h k ≤ P.h0 :=
  hSeq_pos_le P.h0_pos (by linarith [P.h0_le]) k

lemma om_pos_le (P : ClockParams) (k : ℕ) : 0 < P.om k ∧ P.om k ≤ P.om0 :=
  omSeq_pos_le P.h0_pos (by linarith [P.h0_le]) P.om0_pos (by linarith [P.om0_le]) k

lemma om_antitone (P : ClockParams) {a b : ℕ} (hab : a ≤ b) : P.om b ≤ P.om a := by
  induction b with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hab; subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (omSeq_antitone_step P.h0_pos (by linarith [P.h0_le]) P.om0_pos
        (by linarith [P.om0_le]) b).trans (ih (Nat.lt_succ_iff.mp hlt))

lemma th_strictMono (P : ClockParams) {a b : ℕ} (hab : a < b) : P.th a < P.th b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := (thetaSeq_step_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth b).1
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · linarith
    · exact (ih hlt).trans (by linarith)

lemma th_mono (P : ClockParams) {a b : ℕ} (hab : a ≤ b) : P.th a ≤ P.th b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P.th_strictMono hlt)

lemma th_step_bounds (P : ClockParams) (k : ℕ) :
    (1 / 2) * P.h k * P.om k ≤ P.th (k + 1) - P.th k ∧
    P.th (k + 1) - P.th k ≤ 2 * P.h k * P.om k := by
  have ⟨hp, hl⟩ := P.h_pos_le k
  have ⟨op, ol⟩ := P.om_pos_le k
  have hst := (thetaSeq_step_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).2
  have h1 := abs_le.mp hst
  have h10 : 10 * (P.h k) ^ 3 * P.om k ≤ (1 / 2) * P.h k * P.om k := by
    have hsq : 10 * (P.h k) ^ 2 ≤ 1 / 2 := by nlinarith [P.h0_le]
    have hhom : 0 ≤ P.h k * P.om k := by positivity
    have heq : 10 * (P.h k) ^ 3 * P.om k = (10 * (P.h k) ^ 2) * (P.h k * P.om k) := by ring
    rw [heq]; nlinarith
  constructor <;> linarith

noncomputable def idxAt (P : ClockParams) (φ : ℝ) : ℕ :=
  Nat.find (thetaSeq_unbounded P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth φ)

lemma idxAt_ge (P : ClockParams) (φ : ℝ) : φ ≤ P.th (P.idxAt φ) :=
  Nat.find_spec (thetaSeq_unbounded P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth φ)

lemma idxAt_lt_of_lt (P : ClockParams) {φ : ℝ} {k : ℕ} (hk : k < P.idxAt φ) : P.th k < φ :=
  not_le.mp (Nat.find_min (thetaSeq_unbounded P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth φ) hk)

lemma idxAt_le (P : ClockParams) {φ : ℝ} (hφ : P.th 0 ≤ φ) :
    P.th (P.idxAt φ) ≤ φ + 2 * P.h0 * P.om0 := by
  cases hk : P.idxAt φ with
  | zero =>
    have : P.th 0 ≤ φ := hφ
    have : 0 ≤ 2 * P.h0 * P.om0 := by positivity [P.h0_pos, P.om0_pos]
    linarith
  | succ k =>
    have hlt : k < P.idxAt φ := by rw [hk]; exact Nat.lt_succ_self k
    have hthk : P.th k < φ := P.idxAt_lt_of_lt hlt
    have hstep := (P.th_step_bounds k).2
    have ⟨hp, hl⟩ := P.h_pos_le k
    have ⟨op, ol⟩ := P.om_pos_le k
    have hmul : P.h k * P.om k ≤ P.h0 * P.om0 :=
      mul_le_mul hl ol (le_of_lt op) (le_of_lt P.h0_pos)
    linarith

lemma idxAt_mono (P : ClockParams) {φ₁ φ₂ : ℝ} (h : φ₁ ≤ φ₂) : P.idxAt φ₁ ≤ P.idxAt φ₂ := by
  exact Nat.find_min' _ (h.trans (P.idxAt_ge φ₂))

lemma idxAt_zero (P : ClockParams) : P.idxAt (P.th 0) = 0 := by
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ le_rfl)

lemma th_sub_eq_sum (P : ClockParams) {a b : ℕ} (hab : a ≤ b) :
    P.th b - P.th a = ∑ k ∈ Finset.Ico a b, (P.th (k + 1) - P.th k) := by
  induction b with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hab; subst this; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hle, ← ih hle]; ring

lemma t_sub_bounds (P : ClockParams) {a b : ℕ} (hab : a ≤ b) :
    (P.th b - P.th a) / (2 * P.om a) ≤ P.t b - P.t a ∧
    P.t b - P.t a ≤ 2 * (P.th b - P.th a) / P.om b := by
  have ⟨opa, _⟩ := P.om_pos_le a
  have ⟨opb, _⟩ := P.om_pos_le b
  have h1 : P.th b - P.th a ≤ 2 * P.om a * (P.t b - P.t a) := by
    rw [P.th_sub_eq_sum hab, show P.t b - P.t a = ∑ k ∈ Finset.Ico a b, P.h k from
      tSeq_sub_eq_sum P.h0 hab, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hak : a ≤ k := (Finset.mem_Ico.mp hk).1
    have hom := P.om_antitone hak
    have ⟨hp, _⟩ := P.h_pos_le k
    have hst := (P.th_step_bounds k).2
    nlinarith
  have h2 : (1 / 2) * P.om b * (P.t b - P.t a) ≤ P.th b - P.th a := by
    rw [P.th_sub_eq_sum hab, show P.t b - P.t a = ∑ k ∈ Finset.Ico a b, P.h k from
      tSeq_sub_eq_sum P.h0 hab, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkb : k ≤ b := le_of_lt (Finset.mem_Ico.mp hk).2
    have hom := P.om_antitone hkb
    have ⟨hp, _⟩ := P.h_pos_le k
    have hst := (P.th_step_bounds k).1
    nlinarith
  constructor
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ opb]; linarith

lemma om_ratio_of_th_diff (P : ClockParams) {a b : ℕ}
    (hdiff : P.th b - P.th a ≤ 8) :
    P.om a ≤ 30000 * P.om b := by
  have h1 := (omSeq_exp_theta_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth a).2
  have h2 := (omSeq_exp_theta_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth b).1
  have hexp8 : Real.exp (P.th b - P.th a) ≤ 6561 := by
    calc Real.exp (P.th b - P.th a) ≤ Real.exp 8 := Real.exp_le_exp.mpr hdiff
      _ = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 8 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) exp_one_le_three 8
      _ = 6561 := by norm_num
  have hrel : Real.exp (-(P.th a - P.th 0)) =
      Real.exp (P.th b - P.th a) * Real.exp (-(P.th b - P.th 0)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ P.om0 * Real.exp (-(P.th b - P.th 0)) := by positivity [P.om0_pos]
  calc P.om a ≤ 2 * P.om0 * Real.exp (-(P.th a - P.th 0)) := h1
    _ = 2 * Real.exp (P.th b - P.th a) * (P.om0 * Real.exp (-(P.th b - P.th 0))) := by
        rw [hrel]; ring
    _ ≤ 2 * 6561 * (2 * P.om b) := by
        apply mul_le_mul
        · linarith
        · linarith
        · exact hnn
        · positivity
    _ ≤ 30000 * P.om b := by
        have ⟨opb, _⟩ := P.om_pos_le b; linarith

/-- Cycle checkpoints for step `n` of the register machine. -/
noncomputable abbrev kStart (P : ClockParams) (n : ℕ) : ℕ :=
  P.idxAt (P.th 0 + 2 * Real.pi * (n : ℝ))

noncomputable abbrev k12 (P : ClockParams) (n : ℕ) : ℕ :=
  P.idxAt (Real.pi / 4 + 2 * Real.pi * (n : ℝ))

noncomputable abbrev k23 (P : ClockParams) (n : ℕ) : ℕ :=
  P.idxAt (3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))

noncomputable abbrev k34 (P : ClockParams) (n : ℕ) : ℕ :=
  P.idxAt (5 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))

lemma kStart_zero (P : ClockParams) : P.kStart 0 = 0 := by
  simp [kStart, idxAt_zero]

lemma cycle_checkpoints_ordered (P : ClockParams) (n : ℕ) :
    P.kStart n ≤ P.k12 n ∧ P.k12 n ≤ P.k23 n ∧ P.k23 n ≤ P.k34 n ∧
    P.k34 n ≤ P.kStart (n + 1) := by
  have hth0 := theta0_bounds
  have hpi := Real.pi_pos
  have hth_eq : P.th 0 = Real.arctan (-20 / 21) := rfl
  refine ⟨P.idxAt_mono (by linarith), P.idxAt_mono (by linarith),
    P.idxAt_mono (by linarith), P.idxAt_mono ?_⟩
  push_cast
  linarith

lemma om_kStart_le (P : ClockParams) (n : ℕ) :
    P.om (P.kStart n) ≤ 2 * P.om0 * Real.exp (-(2 * Real.pi * (n : ℝ))) := by
  have h1 := (omSeq_exp_theta_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (P.kStart n)).2
  have h2 := P.idxAt_ge (P.th 0 + 2 * Real.pi * (n : ℝ))
  have hex : Real.exp (-(P.th (P.kStart n) - P.th 0)) ≤ Real.exp (-(2 * Real.pi * (n : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < 2 * P.om0 := by positivity [P.om0_pos]
  calc P.om (P.kStart n) ≤ 2 * P.om0 * Real.exp (-(P.th (P.kStart n) - P.th 0)) := h1
    _ ≤ 2 * P.om0 * Real.exp (-(2 * Real.pi * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hex (le_of_lt hpos)

lemma om_cycle_ratio (P : ClockParams) (n : ℕ) :
    P.om (P.kStart n) ≤ 30000 * P.om (P.kStart (n + 1)) := by
  apply P.om_ratio_of_th_diff
  have hlo := P.idxAt_ge (P.th 0 + 2 * Real.pi * (n : ℝ))
  have hhi := P.idxAt_le (φ := P.th 0 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ)) (by
    have hnn : (0 : ℝ) ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
    linarith)
  have hpi := Real.pi_lt_d2
  have hsm : 2 * P.h0 * P.om0 ≤ 1 / 10 := by
    have h1 := P.h0_le; have h2 := P.om0_le; have h3 := P.h0_pos; have h4 := P.om0_pos
    nlinarith
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hhi' : P.th (P.kStart (n + 1)) ≤ P.th 0 + 2 * Real.pi * ((n : ℝ) + 1) + 2 * P.h0 * P.om0 := by
    simpa [kStart, hcast] using hhi
  linarith

lemma off_gate_cubic {P : ClockParams} {a b g0 : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hg0 : 0 < g0 ∧ g0 < 1)
    (hg0_approx : |Real.log (g0 / (1 - g0)) -
      (a * cSeq P.h0 P.om0 0 + b * sSeq P.h0 P.om0 0 - 4 / 5) / P.om0| ≤ 1 / 2)
    (k : ℕ) (hdir : a * P.c k + b * P.s k ≤ 4 / 5 - 1 / 16) :
    gateSeq P.h0 P.om0 a b g0 k ≤ 80000 * (P.om k) ^ 3 := by
  have hsm := gateSeq_small_of_dir_le P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth P.h0_om
    hab hg0 hg0_approx k hdir
  have ⟨op, _⟩ := P.om_pos_le k
  have hsplit : Real.exp (1 - (1 / 16) / P.om k) =
      Real.exp 1 * Real.exp (-(1 / (16 * P.om k))) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hcub := exp_neg_inv_le_cube (16 * P.om k) (by positivity)
  have he1 := exp_one_le_three
  calc gateSeq P.h0 P.om0 a b g0 k
      ≤ Real.exp (1 - (1 / 16) / P.om k) := hsm
    _ = Real.exp 1 * Real.exp (-(1 / (16 * P.om k))) := hsplit
    _ ≤ 3 * (6 * (16 * P.om k) ^ 3) :=
        mul_le_mul he1 hcub (le_of_lt (Real.exp_pos _)) (by norm_num)
    _ = 73728 * (P.om k) ^ 3 := by ring
    _ ≤ 80000 * (P.om k) ^ 3 := by
        have : 0 ≤ (P.om k) ^ 3 := by positivity
        linarith

lemma on_gate_half {P : ClockParams} {a b g0 : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hg0 : 0 < g0 ∧ g0 < 1)
    (hg0_approx : |Real.log (g0 / (1 - g0)) -
      (a * cSeq P.h0 P.om0 0 + b * sSeq P.h0 P.om0 0 - 4 / 5) / P.om0| ≤ 1 / 2)
    (k : ℕ) (hdir : 4 / 5 + 1 / 10 ≤ a * P.c k + b * P.s k) :
    1 / 2 ≤ gateSeq P.h0 P.om0 a b g0 k := by
  have hlg := gateSeq_large_of_dir_ge P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth P.h0_om
    hab hg0 hg0_approx k hdir
  have ⟨op, ol⟩ := P.om_pos_le k
  have hdiv : 100 ≤ (1 / 10 : ℝ) / P.om k := by
    rw [le_div_iff₀ op]; linarith [P.om0_le]
  have hexp : Real.exp (1 - (1 / 10) / P.om k) ≤ 1 / 2 := by
    have h1 : 1 - (1 / 10 : ℝ) / P.om k ≤ -(1 / (1 / 2 : ℝ)) := by linarith
    calc Real.exp (1 - (1 / 10) / P.om k) ≤ Real.exp (-(1 / (1 / 2 : ℝ))) :=
          Real.exp_le_exp.mpr h1
      _ ≤ 1 / 2 := exp_neg_inv_le (1 / 2) (by norm_num)
  linarith

lemma sqrt_r2_bounds (P : ClockParams) (k : ℕ) :
    1 ≤ Real.sqrt (P.r2 k) ∧ Real.sqrt (P.r2 k) ≤ 1 + P.h k := by
  have ⟨hlo, hhi⟩ := r2Seq_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have ⟨hp, _⟩ := P.h_pos_le k
  constructor
  · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlo
  · rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩

lemma trig_cos_sin_shift (ψ : ℝ) (n : ℕ) :
    Real.cos (ψ + 2 * Real.pi * (n : ℝ)) = Real.cos ψ ∧
    Real.sin (ψ + 2 * Real.pi * (n : ℝ)) = Real.sin ψ := by
  have h1 : ψ + 2 * Real.pi * (n : ℝ) = ψ + (n : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [h1]
  exact ⟨Real.cos_add_int_mul_two_pi ψ n, Real.sin_add_int_mul_two_pi ψ n⟩

/-- Quadrant 1 (`ψ ∈ [θ₀, π/4]`): off-gates `g2, g3, g4` are `≤ 80000 * om^3`. -/
lemma q1_off_gates (P : ClockParams) (n k : ℕ)
    (hk1 : P.kStart n ≤ k) (hk2 : k < P.k12 n) :
    P.g2 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g3 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g4 k ≤ 80000 * (P.om k) ^ 3 := by
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have hψ_lo : -Real.pi / 4 < ψ := by
    have h1 := P.idxAt_ge (P.th 0 + 2 * Real.pi * (n : ℝ))
    have h2 := P.th_mono hk1
    have h3 : -Real.pi / 4 < P.th 0 := theta0_bounds.1
    linarith
  have hψ_hi : ψ < Real.pi / 4 := by
    have h1 := P.idxAt_lt_of_lt hk2
    linarith
  have ⟨hc_pol, hs_pol⟩ := csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have hshift := trig_cos_sin_shift ψ n
  have hth_eq : P.th k = ψ + 2 * Real.pi * (n : ℝ) := by ring
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _; rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.1]
  have hs_eq : P.s k = Real.sqrt (P.r2 k) * Real.sin ψ := by
    change sSeq P.h0 P.om0 k = _; rw [hs_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.2]
  have ⟨hrlo, hrhi⟩ := P.sqrt_r2_bounds k
  have ⟨hp, hl⟩ := P.h_pos_le k
  have hcos_nn : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_abs : |Real.sin ψ| ≤ 71 / 100 := by
    rw [abs_le]
    have hpi := Real.pi_pos
    have h1 : Real.sin ψ ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (le_of_lt hψ_hi)
    have h2 : Real.sin (-Real.pi / 4) ≤ Real.sin ψ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (le_of_lt hψ_lo)
    rw [Real.sin_pi_div_four] at h1
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four] at h2
    have h71 := sqrt_two_div_two_bounds.2
    constructor <;> linarith
  have hs_abs : |P.s k| ≤ 4 / 5 - 1 / 16 := by
    rw [hs_eq, abs_mul, abs_of_pos (by linarith)]
    have hr1 : Real.sqrt (P.r2 k) ≤ 101 / 100 := by linarith [P.h0_le]
    nlinarith [abs_nonneg (Real.sin ψ)]
  have ⟨hs_lo, hs_hi⟩ := abs_le.mp hs_abs
  refine ⟨?_, ?_, ?_⟩
  · exact P.off_gate_cubic (by norm_num) P.g20_mem P.g20_approx k (by linarith)
  · exact P.off_gate_cubic (by norm_num) P.g30_mem P.g30_approx k (by
      have : 0 ≤ P.c k := by rw [hc_eq]; exact mul_nonneg (by linarith) hcos_nn
      linarith)
  · exact P.off_gate_cubic (by norm_num) P.g40_mem P.g40_approx k (by linarith)

/-- Quadrant 2 (`ψ ∈ [π/4, 3π/4]`): off-gates `g1, g3, g4` are `≤ 80000 * om^3`. -/
lemma q2_off_gates (P : ClockParams) (n k : ℕ)
    (hk1 : P.k12 n ≤ k) (hk2 : k < P.k23 n) :
    P.g1 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g3 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g4 k ≤ 80000 * (P.om k) ^ 3 := by
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have hψ_lo : Real.pi / 4 ≤ ψ := by
    have h1 := P.idxAt_ge (Real.pi / 4 + 2 * Real.pi * (n : ℝ))
    have h2 := P.th_mono hk1
    linarith
  have hψ_hi : ψ < 3 * Real.pi / 4 := by
    have h1 := P.idxAt_lt_of_lt hk2
    linarith
  have ⟨hc_pol, hs_pol⟩ := csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have hshift := trig_cos_sin_shift ψ n
  have hth_eq : P.th k = ψ + 2 * Real.pi * (n : ℝ) := by ring
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _; rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.1]
  have hs_eq : P.s k = Real.sqrt (P.r2 k) * Real.sin ψ := by
    change sSeq P.h0 P.om0 k = _; rw [hs_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.2]
  have ⟨hrlo, hrhi⟩ := P.sqrt_r2_bounds k
  have ⟨hp, hl⟩ := P.h_pos_le k
  have hpi := Real.pi_pos
  have hsin_nn : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos_abs : |Real.cos ψ| ≤ 71 / 100 := by
    rw [abs_le]
    have h1 : Real.cos ψ ≤ Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hψ_lo
    have h2 : Real.cos (3 * Real.pi / 4) ≤ Real.cos ψ :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (le_of_lt hψ_hi)
    have h34 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
    rw [h34, Real.cos_pi_div_four] at h2
    rw [Real.cos_pi_div_four] at h1
    have h71 := sqrt_two_div_two_bounds.2
    constructor <;> linarith
  have hc_abs : |P.c k| ≤ 4 / 5 - 1 / 16 := by
    rw [hc_eq, abs_mul, abs_of_pos (by linarith)]
    have hr1 : Real.sqrt (P.r2 k) ≤ 101 / 100 := by linarith [P.h0_le]
    nlinarith [abs_nonneg (Real.cos ψ)]
  have ⟨hc_lo, hc_hi⟩ := abs_le.mp hc_abs
  refine ⟨?_, ?_, ?_⟩
  · exact P.off_gate_cubic (by norm_num) P.g10_mem P.g10_approx k (by linarith)
  · exact P.off_gate_cubic (by norm_num) P.g30_mem P.g30_approx k (by linarith)
  · exact P.off_gate_cubic (by norm_num) P.g40_mem P.g40_approx k (by
      have : 0 ≤ P.s k := by rw [hs_eq]; exact mul_nonneg (by linarith) hsin_nn
      linarith)

/-- Quadrant 3 (`ψ ∈ [3π/4, 5π/4]`): off-gates `g1, g2, g4` are `≤ 80000 * om^3`. -/
lemma q3_off_gates (P : ClockParams) (n k : ℕ)
    (hk1 : P.k23 n ≤ k) (hk2 : k < P.k34 n) :
    P.g1 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g2 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g4 k ≤ 80000 * (P.om k) ^ 3 := by
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have hψ_lo : 3 * Real.pi / 4 ≤ ψ := by
    have h1 := P.idxAt_ge (3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))
    have h2 := P.th_mono hk1
    linarith
  have hψ_hi : ψ < 5 * Real.pi / 4 := by
    have h1 := P.idxAt_lt_of_lt hk2
    linarith
  have ⟨hc_pol, hs_pol⟩ := csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have hshift := trig_cos_sin_shift ψ n
  have hth_eq : P.th k = ψ + 2 * Real.pi * (n : ℝ) := by ring
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _; rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.1]
  have hs_eq : P.s k = Real.sqrt (P.r2 k) * Real.sin ψ := by
    change sSeq P.h0 P.om0 k = _; rw [hs_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.2]
  have ⟨hrlo, hrhi⟩ := P.sqrt_r2_bounds k
  have ⟨hp, hl⟩ := P.h_pos_le k
  have hpi := Real.pi_pos
  have hcos_np : Real.cos ψ ≤ 0 := by
    have h1 : Real.cos ψ = -Real.cos (ψ - Real.pi) := by
      have := Real.cos_sub_pi ψ; linarith
    rw [h1]
    have h2 : 0 ≤ Real.cos (ψ - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  have hsin_abs : |Real.sin ψ| ≤ 71 / 100 := by
    have h1 : Real.sin ψ = -Real.sin (ψ - Real.pi) := by
      have := Real.sin_sub_pi ψ; linarith
    rw [h1, abs_neg, abs_le]
    have hu1 : Real.sin (ψ - Real.pi) ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hu2 : Real.sin (-Real.pi / 4) ≤ Real.sin (ψ - Real.pi) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_four] at hu1
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four] at hu2
    have h71 := sqrt_two_div_two_bounds.2
    constructor <;> linarith
  have hs_abs : |P.s k| ≤ 4 / 5 - 1 / 16 := by
    rw [hs_eq, abs_mul, abs_of_pos (by linarith)]
    have hr1 : Real.sqrt (P.r2 k) ≤ 101 / 100 := by linarith [P.h0_le]
    nlinarith [abs_nonneg (Real.sin ψ)]
  have ⟨hs_lo, hs_hi⟩ := abs_le.mp hs_abs
  refine ⟨?_, ?_, ?_⟩
  · exact P.off_gate_cubic (by norm_num) P.g10_mem P.g10_approx k (by
      have : P.c k ≤ 0 := by rw [hc_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_np
      linarith)
  · exact P.off_gate_cubic (by norm_num) P.g20_mem P.g20_approx k (by linarith)
  · exact P.off_gate_cubic (by norm_num) P.g40_mem P.g40_approx k (by linarith)

/-- Quadrant 4 (`ψ ∈ [5π/4, θ₀ + 2π]`): off-gates `g1, g2, g3` are `≤ 80000 * om^3`. -/
lemma q4_off_gates (P : ClockParams) (n k : ℕ)
    (hk1 : P.k34 n ≤ k) (hk2 : k < P.kStart (n + 1)) :
    P.g1 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g2 k ≤ 80000 * (P.om k) ^ 3 ∧
    P.g3 k ≤ 80000 * (P.om k) ^ 3 := by
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have hψ_lo : 5 * Real.pi / 4 ≤ ψ := by
    have h1 := P.idxAt_ge (5 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))
    have h2 := P.th_mono hk1
    linarith
  have hψ_hi : ψ < P.th 0 + 2 * Real.pi := by
    have h1 := P.idxAt_lt_of_lt hk2
    push_cast at h1
    linarith
  have ⟨hc_pol, hs_pol⟩ := csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have hshift := trig_cos_sin_shift ψ n
  have hth_eq : P.th k = ψ + 2 * Real.pi * (n : ℝ) := by ring
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _; rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.1]
  have hs_eq : P.s k = Real.sqrt (P.r2 k) * Real.sin ψ := by
    change sSeq P.h0 P.om0 k = _; rw [hs_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.2]
  have ⟨hrlo, hrhi⟩ := P.sqrt_r2_bounds k
  have ⟨hp, hl⟩ := P.h_pos_le k
  have hpi := Real.pi_pos
  have hth0_b : -Real.pi / 4 < P.th 0 ∧ P.th 0 < -Real.pi / 6 := theta0_bounds
  have hsin_np : Real.sin ψ ≤ 0 := by
    have h1 : Real.sin ψ = -Real.sin (ψ - Real.pi) := by
      have := Real.sin_sub_pi ψ; linarith
    rw [h1]
    have h2 : 0 ≤ Real.sin (ψ - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  have hcos_abs : |Real.cos ψ| ≤ 21 / 29 := by
    have h1 : Real.cos ψ = Real.cos (2 * Real.pi - ψ) := by
      rw [Real.cos_two_pi_sub]
    rw [h1, abs_le]
    have hmem : 2 * Real.pi - ψ ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith, by linarith⟩
    have hlo_a : -P.th 0 ≤ 2 * Real.pi - ψ := by linarith
    have hhi_a : 2 * Real.pi - ψ ≤ 3 * Real.pi / 4 := by linarith
    have hcos_th0 : Real.cos (-P.th 0) = 21 / 29 := by
      rw [Real.cos_neg]
      have h0 := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth 0).1
      have hr0 : r2Seq P.h0 P.om0 0 = 1 := by simp [r2Seq, cSeq, sSeq, csSeq]; norm_num
      have hc0 : cSeq P.h0 P.om0 0 = 21 / 29 := by simp [cSeq, csSeq]
      rw [hr0, Real.sqrt_one, one_mul, hc0] at h0
      exact h0.symm
    have hub : Real.cos (2 * Real.pi - ψ) ≤ 21 / 29 := by
      rw [← hcos_th0]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ hmem hlo_a
    have hlb : -(21 / 29 : ℝ) ≤ Real.cos (2 * Real.pi - ψ) := by
      have h34 : Real.cos (3 * Real.pi / 4) ≤ Real.cos (2 * Real.pi - ψ) :=
        Real.strictAntiOn_cos.antitoneOn hmem ⟨by linarith, by linarith⟩ hhi_a
      have hval : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four]; ring
      rw [hval] at h34
      linarith [sqrt_two_div_two_bounds.2]
    exact ⟨hlb, hub⟩
  have hc_abs : |P.c k| ≤ 4 / 5 - 1 / 16 := by
    rw [hc_eq, abs_mul, abs_of_pos (by linarith)]
    have hr1 : Real.sqrt (P.r2 k) ≤ 101 / 100 := by linarith [P.h0_le]
    nlinarith [abs_nonneg (Real.cos ψ)]
  have ⟨hc_lo, hc_hi⟩ := abs_le.mp hc_abs
  refine ⟨?_, ?_, ?_⟩
  · exact P.off_gate_cubic (by norm_num) P.g10_mem P.g10_approx k (by linarith)
  · exact P.off_gate_cubic (by norm_num) P.g20_mem P.g20_approx k (by
      have : P.s k ≤ 0 := by rw [hs_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hsin_np
      linarith)
  · exact P.off_gate_cubic (by norm_num) P.g30_mem P.g30_approx k (by linarith)

/-- Core sub-arc gate lower bounds (`≥ 1/2`) for all 4 quadrants. -/
lemma core_gate_half (P : ClockParams) (n k : ℕ) :
    (let ψ := P.th k - 2 * Real.pi * (n : ℝ);
      (-Real.pi / 8 ≤ ψ ∧ ψ ≤ Real.pi / 8 → 1 / 2 ≤ P.g1 k) ∧
      (3 * Real.pi / 8 ≤ ψ ∧ ψ ≤ 5 * Real.pi / 8 → 1 / 2 ≤ P.g2 k) ∧
      (7 * Real.pi / 8 ≤ ψ ∧ ψ ≤ 9 * Real.pi / 8 → 1 / 2 ≤ P.g3 k) ∧
      (11 * Real.pi / 8 ≤ ψ ∧ ψ ≤ 13 * Real.pi / 8 → 1 / 2 ≤ P.g4 k)) := by
  dsimp only
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have ⟨hc_pol, hs_pol⟩ := csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have hshift := trig_cos_sin_shift ψ n
  have hth_eq : P.th k = ψ + 2 * Real.pi * (n : ℝ) := by ring
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _; rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.1]
  have hs_eq : P.s k = Real.sqrt (P.r2 k) * Real.sin ψ := by
    change sSeq P.h0 P.om0 k = _; rw [hs_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n from hth_eq, hshift.2]
  have ⟨hrlo, _⟩ := P.sqrt_r2_bounds k
  have hpi := Real.pi_pos
  have hcos_small : ∀ u : ℝ, -Real.pi / 8 ≤ u → u ≤ Real.pi / 8 → 9 / 10 ≤ Real.cos u := by
    intro u hu1 hu2
    by_cases h0 : 0 ≤ u
    · exact cos_pi_div_eight_ge.trans (Real.strictAntiOn_cos.antitoneOn
        ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ hu2)
    · rw [← Real.cos_neg]
      exact cos_pi_div_eight_ge.trans (Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    apply P.on_gate_half (by norm_num) P.g10_mem P.g10_approx k
    have hcos := hcos_small ψ h1 h2
    rw [hc_eq]; nlinarith
  · rintro ⟨h1, h2⟩
    apply P.on_gate_half (by norm_num) P.g20_mem P.g20_approx k
    have hcos := hcos_small (ψ - Real.pi / 2) (by linarith) (by linarith)
    have hsin : Real.sin ψ = Real.cos (ψ - Real.pi / 2) := (Real.cos_sub_pi_div_two ψ).symm
    rw [hs_eq, hsin]; nlinarith
  · rintro ⟨h1, h2⟩
    apply P.on_gate_half (by norm_num) P.g30_mem P.g30_approx k
    have hcos := hcos_small (ψ - Real.pi) (by linarith) (by linarith)
    have hncos : -Real.cos ψ = Real.cos (ψ - Real.pi) := by
      have := Real.cos_sub_pi ψ; linarith
    rw [hc_eq]; nlinarith
  · rintro ⟨h1, h2⟩
    apply P.on_gate_half (by norm_num) P.g40_mem P.g40_approx k
    have hcos := hcos_small (ψ - 3 * Real.pi / 2) (by linarith) (by linarith)
    have hnsin : -Real.sin ψ = Real.cos (ψ - 3 * Real.pi / 2) := by
      have h1' : ψ - 3 * Real.pi / 2 = (ψ - Real.pi) - Real.pi / 2 := by ring
      rw [h1', Real.cos_sub_pi_div_two, Real.sin_sub_pi]
    rw [hs_eq]; nlinarith

/-! ### Counter integral lemma over Cycle `n` -/

lemma sin_sub_approx (a b : ℝ) (hab : a ≤ b) :
    |(Real.sin b - Real.sin a) - Real.cos a * (b - a)| ≤ (b - a) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt Real.sin (Real.cos x) x :=
      fun x _ => Real.hasDerivAt_sin x
    have hcont : ContinuousOn Real.sin (Set.Icc a b) :=
      fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hlt hcont
        (fun x hx => hdiff x (Set.Ioo_subset_Icc_self hx))
    have hsin : Real.sin b - Real.sin a = Real.cos ξ * (b - a) := by
      have := (div_eq_iff (ne_of_gt (sub_pos.mpr hlt))).mp hslope.symm
      linarith
    rw [hsin, show Real.cos ξ * (b - a) - Real.cos a * (b - a) =
      (Real.cos ξ - Real.cos a) * (b - a) by ring, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    have hcos_lip : |Real.cos ξ - Real.cos a| ≤ |ξ - a| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul ξ a
    have hξa : |ξ - a| ≤ b - a := by
      rw [abs_of_pos (sub_pos.mpr hξ1)]; linarith
    have hle : |Real.cos ξ - Real.cos a| ≤ b - a := hcos_lip.trans hξa
    nlinarith [sub_pos.mpr hlt]

lemma th_step_le_om_sq (P : ClockParams) (k : ℕ) :
    P.th (k + 1) - P.th k ≤ (P.om k) ^ 2 := by
  have h1 := (P.th_step_bounds k).2
  have h2 := hSeq_le_omSeq_ratio P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have ⟨op, _⟩ := P.om_pos_le k
  have h3 : 2 * P.h0 / P.om0 ≤ 1 / 500 := by
    rw [div_le_iff₀ P.om0_pos]; linarith [P.h0_om]
  have h4 : P.h k ≤ (1 / 500) * P.om k := h2.trans (mul_le_mul_of_nonneg_right h3 (le_of_lt op))
  nlinarith

lemma idxAt_le_local (P : ClockParams) {φ : ℝ} {k0 : ℕ} (hφ : P.th k0 ≤ φ) :
    P.th (P.idxAt φ) ≤ φ + (P.om k0) ^ 2 := by
  have hle : k0 ≤ P.idxAt φ := by
    by_contra hlt
    have hk : P.idxAt φ < k0 := not_le.mp hlt
    have h1 := P.th_strictMono hk
    have h2 := P.idxAt_ge φ
    linarith
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq]
    have : 0 ≤ (P.om k0) ^ 2 := sq_nonneg _
    linarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k0) hlt))
    have hk_ge : k0 ≤ k := by omega
    have hlt_find : k < P.idxAt φ := by omega
    have hthk : P.th k < φ := P.idxAt_lt_of_lt hlt_find
    have hst := P.th_step_le_om_sq k
    have hom := P.om_antitone hk_ge
    have ⟨op, _⟩ := P.om_pos_le k
    rw [hk]
    nlinarith

lemma neg_cos_slope_left {ψ : ℝ} (h1 : 3 * Real.pi / 4 ≤ ψ) (h2 : ψ ≤ 7 * Real.pi / 8) :
    1 / 3 ≤ Real.sin ψ := by
  have hpi := Real.pi_pos
  have hsin_eq : Real.sin ψ = Real.sin (Real.pi - ψ) := (Real.sin_pi_sub ψ).symm
  rw [hsin_eq]
  have hle : Real.pi / 8 ≤ Real.pi - ψ := by linarith
  have hge : Real.pi - ψ ≤ Real.pi / 4 := by linarith
  exact sin_pi_div_eight_ge.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hle)

lemma neg_cos_slope_right {ψ : ℝ} (h1 : 9 * Real.pi / 8 ≤ ψ) (h2 : ψ ≤ 5 * Real.pi / 4) :
    Real.sin ψ ≤ -(1 / 3) := by
  have hpi := Real.pi_pos
  have hsin_eq : Real.sin ψ = -Real.sin (ψ - Real.pi) := by
    have := Real.sin_sub_pi ψ; linarith
  rw [hsin_eq]
  have hle : Real.pi / 8 ≤ ψ - Real.pi := by linarith
  have hge : ψ - Real.pi ≤ Real.pi / 4 := by linarith
  have hpos := sin_pi_div_eight_ge.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hle)
  linarith

lemma neg_cos_mvt_left {a b : ℝ} (ha : 3 * Real.pi / 4 ≤ a) (hb : b ≤ 7 * Real.pi / 8)
    (hab : a ≤ b) :
    (1 / 3) * (b - a) ≤ (-Real.cos b) - (-Real.cos a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt Real.cos (-Real.sin x) x :=
      fun x _ => Real.hasDerivAt_cos x
    have hcont : ContinuousOn Real.cos (Set.Icc a b) :=
      fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt hcont
        (fun x hx => hdiff x (Set.Ioo_subset_Icc_self hx))
    have heq : Real.cos b - Real.cos a = -Real.sin ξ * (b - a) := by
      have := (div_eq_iff (ne_of_gt (sub_pos.mpr hlt))).mp hslope.symm
      linarith
    have hsl : 1 / 3 ≤ Real.sin ξ := neg_cos_slope_left (by linarith) (by linarith)
    nlinarith [sub_pos.mpr hlt]

lemma neg_cos_mvt_right {a b : ℝ} (ha : 9 * Real.pi / 8 ≤ a) (hb : b ≤ 5 * Real.pi / 4)
    (hab : a ≤ b) :
    (1 / 3) * (b - a) ≤ (-Real.cos a) - (-Real.cos b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt Real.cos (-Real.sin x) x :=
      fun x _ => Real.hasDerivAt_cos x
    have hcont : ContinuousOn Real.cos (Set.Icc a b) :=
      fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt hcont
        (fun x hx => hdiff x (Set.Ioo_subset_Icc_self hx))
    have heq : Real.cos b - Real.cos a = -Real.sin ξ * (b - a) := by
      have := (div_eq_iff (ne_of_gt (sub_pos.mpr hlt))).mp hslope.symm
      linarith
    have hsl : Real.sin ξ ≤ -(1 / 3) := neg_cos_slope_right (by linarith) (by linarith)
    nlinarith [sub_pos.mpr hlt]

lemma sum_sub_Ico (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hab; subst this; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle]; ring

lemma sum_th_step_in_window (P : ClockParams) {n : ℕ} {a b : ℕ}
    (ha_ge : P.kStart n ≤ a) {center ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ k ∈ (Finset.Ico a b).filter (fun k => |P.th k - center| ≤ ρ),
      (P.th (k + 1) - P.th k) ≤ 2 * ρ + (P.om (P.kStart n)) ^ 2 := by
  set S := (Finset.Ico a b).filter (fun k => |P.th k - center| ≤ ρ)
  by_cases hne : S.Nonempty
  · set kmin := S.min' hne
    set kmax := S.max' hne
    have hmin_mem : kmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : kmax ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Ico kmin (kmax + 1) := by
      intro k hk
      rw [Finset.mem_Ico]
      exact ⟨Finset.min'_le S k hk, Nat.lt_succ_of_le (Finset.le_max' S k hk)⟩
    have hle_sum : ∑ k ∈ S, (P.th (k + 1) - P.th k) ≤
        ∑ k ∈ Finset.Ico kmin (kmax + 1), (P.th (k + 1) - P.th k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
        le_of_lt (thetaSeq_step_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1)
    have hord : kmin ≤ kmax + 1 := Nat.le_succ_of_le (Finset.min'_le S kmax hmax_mem)
    rw [← P.th_sub_eq_sum hord] at hle_sum
    have hmin_abs : |P.th kmin - center| ≤ ρ := (Finset.mem_filter.mp hmin_mem).2
    have hmax_abs : |P.th kmax - center| ≤ ρ := (Finset.mem_filter.mp hmax_mem).2
    have hmax_ge : P.kStart n ≤ kmax := ha_ge.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hmax_mem).1).1
    have hstep_max : P.th (kmax + 1) - P.th kmax ≤ (P.om (P.kStart n)) ^ 2 := by
      have h1 := P.th_step_le_om_sq kmax
      have h2 := P.om_antitone hmax_ge
      have ⟨op, _⟩ := P.om_pos_le kmax
      nlinarith
    have hmin_lo := (abs_le.mp hmin_abs).1
    have hmax_hi := (abs_le.mp hmax_abs).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have : 0 ≤ (P.om (P.kStart n)) ^ 2 := sq_nonneg _
    linarith

lemma q3_width_le_three (P : ClockParams) (n : ℕ) :
    P.th (P.kStart n) ≤ 3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ) ∧
    P.th (P.k34 n) - P.th (P.k23 n) ≤ 3 := by
  have hpi := Real.pi_pos
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have ⟨homS_pos, homS_le⟩ := P.om_pos_le (P.kStart n)
  have homS_small : P.om (P.kStart n) ≤ 1 / 1000 := homS_le.trans P.om0_le
  have hth_k23_ge : P.th (P.kStart n) ≤ 3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ) := by
    have h1 := P.idxAt_le (φ := P.th 0 + 2 * Real.pi * (n : ℝ)) (by
      have : (0 : ℝ) ≤ 2 * Real.pi * n := by positivity
      linarith)
    have h2 : P.th 0 < -Real.pi / 6 := theta0_bounds.2
    have hsm : 2 * P.h0 * P.om0 ≤ 1 / 10 := by
      have := P.h0_le; have := P.om0_le; have := P.h0_pos; have := P.om0_pos; nlinarith
    linarith
  refine ⟨hth_k23_ge, ?_⟩
  have h1 := P.idxAt_ge (3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))
  have h2 := P.idxAt_le_local (k0 := P.kStart n) (φ := 5 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))
    (by linarith)
  have hsq : (P.om (P.kStart n)) ^ 2 ≤ 1 / 100 := by nlinarith
  linarith

lemma q3_counter_step1 (P : ClockParams) (n : ℕ) :
    |(∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), (-P.c k) * P.g3 k * P.om k * P.h k) -
     (∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), (-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k))| ≤
    12 * Real.sqrt (P.om (P.kStart n)) := by
  set omS := P.om (P.kStart n)
  have ⟨homS_pos, homS_le⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 1000 := homS_le.trans P.om0_le
  set ρ := Real.sqrt omS
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr homS_pos
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt homS_pos)
  have hρ_le : ρ ≤ 1 / 30 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have homS_le_ρ : omS ≤ ρ := by nlinarith
  have hord := P.cycle_checkpoints_ordered n
  have h23_ge : P.kStart n ≤ P.k23 n := hord.1.trans hord.2.1
  have h23_34 : P.k23 n ≤ P.k34 n := hord.2.2.1
  have hth_q3_width := (P.q3_width_le_three n).2
  rw [← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), _|
      ≤ ∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), |_| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), (4 * ρ) * (P.th (k + 1) - P.th k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk_ge : P.kStart n ≤ k := h23_ge.trans (Finset.mem_Ico.mp hk).1
        have hom_k : P.om k ≤ omS := P.om_antitone hk_ge
        have ⟨op, _⟩ := P.om_pos_le k
        have ⟨hp, hl⟩ := P.h_pos_le k
        have ⟨hglo, hghi⟩ := gateSeq_unit_interval (a := -1) (b := 0) P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth
          (by norm_num) P.g30_mem k
        have ⟨hrlo, hrhi⟩ := P.sqrt_r2_bounds k
        have hc_pol := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
        have hh_om : P.h k ≤ omS := by
          have h1 := hSeq_le_omSeq_ratio P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
          have h2 : 2 * P.h0 / P.om0 ≤ 1 := by rw [div_le_iff₀ P.om0_pos]; linarith [P.h0_om]
          exact h1.trans ((mul_le_mul_of_nonneg_right h2 (le_of_lt op)).trans (by linarith))
        have hdth := (thetaSeq_step_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).2
        have hdth_pos := (P.th_step_bounds k).1
        have hterm1 : |(-P.c k) * (P.om k * P.h k) - (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)| ≤
            4 * ρ * (P.th (k + 1) - P.th k) := by
          have hsplit : (-P.c k) * (P.om k * P.h k) - (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k) =
              ((-P.c k) - (-Real.cos (P.th k))) * (P.om k * P.h k) +
              (-Real.cos (P.th k)) * (P.om k * P.h k - (P.th (k + 1) - P.th k)) := by ring
          rw [hsplit]
          have ha1 : |(-P.c k) - (-Real.cos (P.th k))| ≤ P.h k := by
            have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos (P.th k) := hc_pol
            rw [hc_eq, show -(Real.sqrt (P.r2 k) * Real.cos (P.th k)) - -Real.cos (P.th k) =
              -(Real.sqrt (P.r2 k) - 1) * Real.cos (P.th k) by ring,
              abs_mul, abs_neg, abs_of_nonneg (by linarith)]
            have hcos1 : |Real.cos (P.th k)| ≤ 1 := Real.abs_cos_le_one _
            calc (Real.sqrt (P.r2 k) - 1) * |Real.cos (P.th k)|
                ≤ (Real.sqrt (P.r2 k) - 1) * 1 :=
                  mul_le_mul_of_nonneg_left hcos1 (by linarith)
              _ ≤ P.h k := by linarith
          have ha2 : |P.om k * P.h k - (P.th (k + 1) - P.th k)| ≤
              10 * (P.h k) ^ 3 * P.om k := by
            rw [abs_sub_comm]
            simpa [mul_comm] using hdth
          have hpart1 : |((-P.c k) - (-Real.cos (P.th k))) * (P.om k * P.h k)| ≤
              2 * ρ * (P.th (k + 1) - P.th k) := by
            rw [abs_mul, abs_of_pos (mul_pos op hp)]
            calc |(-P.c k) - (-Real.cos (P.th k))| * (P.om k * P.h k)
                ≤ P.h k * (P.om k * P.h k) := mul_le_mul_of_nonneg_right ha1 (by positivity)
              _ ≤ ρ * (2 * (P.th (k + 1) - P.th k)) := by
                  have hle1 : P.h k ≤ ρ := hh_om.trans homS_le_ρ
                  have hle2 : P.om k * P.h k ≤ 2 * (P.th (k + 1) - P.th k) := by linarith
                  exact mul_le_mul hle1 hle2 (by positivity) (le_of_lt hρ_pos)
              _ = 2 * ρ * (P.th (k + 1) - P.th k) := by ring
          have hpart2 : |(-Real.cos (P.th k)) * (P.om k * P.h k - (P.th (k + 1) - P.th k))| ≤
              2 * ρ * (P.th (k + 1) - P.th k) := by
            rw [abs_mul, abs_neg]
            have hcos1 : |Real.cos (P.th k)| ≤ 1 := Real.abs_cos_le_one _
            have h10 : 10 * (P.h k) ^ 3 * P.om k ≤ 2 * ρ * (P.th (k + 1) - P.th k) := by
              have hh2 : 10 * (P.h k) ^ 2 ≤ ρ := by
                have hle1 : P.h k ≤ 1 / 100 := hl.trans P.h0_le
                have hle2 : P.h k ≤ ρ := hh_om.trans homS_le_ρ
                nlinarith
              have hfact : 10 * (P.h k) ^ 3 * P.om k = (10 * (P.h k) ^ 2) * (P.h k * P.om k) := by ring
              rw [hfact]
              exact mul_le_mul hh2 (by linarith : P.h k * P.om k ≤ 2 * (P.th (k + 1) - P.th k))
                (by positivity) (le_of_lt hρ_pos) |>.trans_eq (by ring)
            calc |Real.cos (P.th k)| * |P.om k * P.h k - (P.th (k + 1) - P.th k)|
                ≤ 1 * (10 * (P.h k) ^ 3 * P.om k) :=
                  mul_le_mul hcos1 ha2 (abs_nonneg _) (by norm_num)
              _ ≤ 2 * ρ * (P.th (k + 1) - P.th k) := by linarith
          exact (abs_add_le ..).trans (by linarith)
        have hrew : (-P.c k) * P.g3 k * P.om k * P.h k -
            (-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k) =
            P.g3 k * ((-P.c k) * (P.om k * P.h k) -
              (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)) := by ring
        rw [hrew, abs_mul, abs_of_pos hglo]
        calc P.g3 k * |(-P.c k) * (P.om k * P.h k) -
                (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)|
            ≤ 1 * (4 * ρ * (P.th (k + 1) - P.th k)) :=
              mul_le_mul (le_of_lt hghi) hterm1 (abs_nonneg _) (by norm_num)
          _ = 4 * ρ * (P.th (k + 1) - P.th k) := by ring
    _ = (4 * ρ) * (P.th (P.k34 n) - P.th (P.k23 n)) := by
        rw [← Finset.mul_sum, ← P.th_sub_eq_sum h23_34]
    _ ≤ (4 * ρ) * 3 := mul_le_mul_of_nonneg_left hth_q3_width (by positivity)
    _ = 12 * ρ := by ring

lemma q3_g3_exp_bound {omk ρ : ℝ} (hop : 0 < omk) (hρ_pos : 0 < ρ)
    (hom_le : omk ≤ ρ ^ 2) {c : ℝ} (hc : 1 / 4 ≤ c) :
    Real.exp (1 - (c * ρ) / omk) ≤ 12 * ρ := by
  have hdiv : 1 / (4 * ρ) ≤ (c * ρ) / omk := by
    rw [div_le_div_iff₀ (by positivity) hop]
    have h1 : 1 * omk ≤ ρ ^ 2 := by linarith
    have h2 : ρ ^ 2 ≤ c * ρ * (4 * ρ) := by
      have : (1 : ℝ) ≤ 4 * c := by linarith
      have : ρ ^ 2 * 1 ≤ ρ ^ 2 * (4 * c) := mul_le_mul_of_nonneg_left this (sq_nonneg ρ)
      linarith
    linarith
  have hsplit : Real.exp (1 - (c * ρ) / omk) ≤ Real.exp 1 * Real.exp (-(1 / (4 * ρ))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hinv := exp_neg_inv_le (4 * ρ) (by positivity)
  calc Real.exp (1 - (c * ρ) / omk)
      ≤ Real.exp 1 * Real.exp (-(1 / (4 * ρ))) := hsplit
    _ ≤ 3 * (4 * ρ) := mul_le_mul exp_one_le_three hinv (le_of_lt (Real.exp_pos _)) (by norm_num)
    _ = 12 * ρ := by ring

lemma q3_g3_in_err (P : ClockParams) (n k : ℕ)
    (hk : k ∈ Finset.Ico (P.k23 n) (P.k34 n))
    (hgtL : Real.sqrt (P.om (P.kStart n)) <
      |P.th k - (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))|)
    (hgtR : Real.sqrt (P.om (P.kStart n)) <
      |P.th k - (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))|)
    (hin : P.idxAt (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)) ≤ k ∧
      k < P.idxAt (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))) :
    |P.g3 k - 1| ≤ 12 * Real.sqrt (P.om (P.kStart n)) := by
  set α := Real.arccos (4 / 5)
  have ⟨hα_lo, hα_hi, hcos_α, _⟩ := arccos_four_fifths_props
  set omS := P.om (P.kStart n)
  have ⟨homS_pos, homS_le⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 1000 := homS_le.trans P.om0_le
  set ρ := Real.sqrt omS
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr homS_pos
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt homS_pos)
  have hρ_le : ρ ≤ 1 / 30 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hord := P.cycle_checkpoints_ordered n
  have h23_ge : P.kStart n ≤ P.k23 n := hord.1.trans hord.2.1
  have hpi := Real.pi_pos
  set φL := Real.pi - α + 2 * Real.pi * (n : ℝ)
  set φR := Real.pi + α + 2 * Real.pi * (n : ℝ)
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have hψ_lo : 3 * Real.pi / 4 ≤ ψ := by
    have h1 := P.idxAt_ge (3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))
    have h2 := P.th_mono (Finset.mem_Ico.mp hk).1
    linarith
  have hψ_hi : ψ < 5 * Real.pi / 4 := by
    have h1 := P.idxAt_lt_of_lt (Finset.mem_Ico.mp hk).2
    linarith
  have hc_pol := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
  have hshift := (trig_cos_sin_shift ψ n).1
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _
    rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n by ring, hshift]
  have ⟨hrlo, _⟩ := P.sqrt_r2_bounds k
  have hk_ge : P.kStart n ≤ k := h23_ge.trans (Finset.mem_Ico.mp hk).1
  have hom_k : P.om k ≤ omS := P.om_antitone hk_ge
  have ⟨op, _⟩ := P.om_pos_le k
  have ⟨_, hghi⟩ := gateSeq_unit_interval (a := -1) (b := 0) P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth
    (by norm_num) P.g30_mem k
  have hcos_L : -Real.cos (Real.pi - α) = 4 / 5 := by rw [Real.cos_pi_sub]; linarith
  have hcos_R : -Real.cos (Real.pi + α) = 4 / 5 := by rw [add_comm Real.pi α, Real.cos_add_pi]; linarith
  have hψ_L : Real.pi - α + ρ ≤ ψ := by
    have h1 := P.idxAt_ge φL
    have h2 := P.th_mono hin.1
    have h3 : 0 ≤ P.th k - φL := by linarith
    rw [abs_of_nonneg h3] at hgtL
    linarith
  have hψ_R : ψ ≤ Real.pi + α - ρ := by
    have h1 := P.idxAt_lt_of_lt hin.2
    have h3 : P.th k - φR < 0 := by linarith
    rw [abs_of_neg h3] at hgtR
    linarith
  have hncos_ge : 4 / 5 + (1 / 3) * ρ ≤ -Real.cos ψ := by
    by_cases h1 : ψ ≤ 7 * Real.pi / 8
    · have hm := neg_cos_mvt_left (by linarith) h1 (by linarith : Real.pi - α ≤ ψ)
      linarith
    · by_cases h2 : 9 * Real.pi / 8 ≤ ψ
      · have hm := neg_cos_mvt_right h2 (by linarith) (by linarith : ψ ≤ Real.pi + α)
        linarith
      · have hmid1 : 7 * Real.pi / 8 ≤ ψ := le_of_not_ge h1
        have hmid2 : ψ ≤ 9 * Real.pi / 8 := le_of_not_ge h2
        have hnc : -Real.cos ψ = Real.cos (ψ - Real.pi) := by
          have := Real.cos_sub_pi ψ; linarith
        rw [hnc]
        have h910 : 9 / 10 ≤ Real.cos (ψ - Real.pi) := by
          by_cases h0 : 0 ≤ ψ - Real.pi
          · exact cos_pi_div_eight_ge.trans (Real.strictAntiOn_cos.antitoneOn
              ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
          · rw [← Real.cos_neg]
            exact cos_pi_div_eight_ge.trans (Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
        linarith
  have hdir : 4 / 5 + (1 / 3) * ρ ≤ (-1) * P.c k + 0 * P.s k := by
    rw [hc_eq]; nlinarith
  have hlg := gateSeq_large_of_dir_ge P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth P.h0_om
    (by norm_num) P.g30_mem P.g30_approx k hdir
  have hexp := q3_g3_exp_bound op hρ_pos (by linarith) (c := 1 / 3) (by norm_num)
  rw [abs_of_neg (by linarith : P.g3 k - 1 < 0)]
  linarith

lemma q3_g3_out_err (P : ClockParams) (n k : ℕ)
    (hk : k ∈ Finset.Ico (P.k23 n) (P.k34 n))
    (hgtL : Real.sqrt (P.om (P.kStart n)) <
      |P.th k - (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))|)
    (hgtR : Real.sqrt (P.om (P.kStart n)) <
      |P.th k - (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))|)
    (hout : ¬ (P.idxAt (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)) ≤ k ∧
      k < P.idxAt (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)))) :
    |P.g3 k| ≤ 12 * Real.sqrt (P.om (P.kStart n)) := by
  set α := Real.arccos (4 / 5)
  have ⟨hα_lo, hα_hi, hcos_α, _⟩ := arccos_four_fifths_props
  set omS := P.om (P.kStart n)
  have ⟨homS_pos, homS_le⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 1000 := homS_le.trans P.om0_le
  set ρ := Real.sqrt omS
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr homS_pos
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt homS_pos)
  have hρ_le : ρ ≤ 1 / 30 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hord := P.cycle_checkpoints_ordered n
  have h23_ge : P.kStart n ≤ P.k23 n := hord.1.trans hord.2.1
  have hpi := Real.pi_pos
  set φL := Real.pi - α + 2 * Real.pi * (n : ℝ)
  set φR := Real.pi + α + 2 * Real.pi * (n : ℝ)
  set kL := P.idxAt φL
  set kR := P.idxAt φR
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have hψ_lo : 3 * Real.pi / 4 ≤ ψ := by
    have h1 := P.idxAt_ge (3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))
    have h2 := P.th_mono (Finset.mem_Ico.mp hk).1
    linarith
  have hψ_hi : ψ < 5 * Real.pi / 4 := by
    have h1 := P.idxAt_lt_of_lt (Finset.mem_Ico.mp hk).2
    linarith
  have hc_pol := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
  have hshift := (trig_cos_sin_shift ψ n).1
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _
    rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n by ring, hshift]
  have ⟨_, hrhi⟩ := P.sqrt_r2_bounds k
  have hk_ge : P.kStart n ≤ k := h23_ge.trans (Finset.mem_Ico.mp hk).1
  have hom_k : P.om k ≤ omS := P.om_antitone hk_ge
  have ⟨op, _⟩ := P.om_pos_le k
  have ⟨hglo, _⟩ := gateSeq_unit_interval (a := -1) (b := 0) P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth
    (by norm_num) P.g30_mem k
  have hcos_L : -Real.cos (Real.pi - α) = 4 / 5 := by rw [Real.cos_pi_sub]; linarith
  have hcos_R : -Real.cos (Real.pi + α) = 4 / 5 := by rw [add_comm Real.pi α, Real.cos_add_pi]; linarith
  have hncos_le : -Real.cos ψ ≤ 4 / 5 - (1 / 3) * ρ := by
    rcases lt_or_ge k kL with hlt | hge
    · have h1 := P.idxAt_lt_of_lt hlt
      have h3 : P.th k - φL < 0 := by linarith
      rw [abs_of_neg h3] at hgtL
      have hm := neg_cos_mvt_left hψ_lo (by linarith) (by linarith : ψ ≤ Real.pi - α)
      linarith
    · have hgeR : kR ≤ k := by
        by_contra hltR; exact hout ⟨hge, not_le.mp hltR⟩
      have h1 := P.idxAt_ge φR
      have h2 := P.th_mono hgeR
      have h3 : 0 ≤ P.th k - φR := by linarith
      rw [abs_of_nonneg h3] at hgtR
      have hm := neg_cos_mvt_right (by linarith) (le_of_lt hψ_hi) (by linarith : Real.pi + α ≤ ψ)
      linarith
  have hncos_nn : 0 ≤ -Real.cos ψ := by
    have hnc : -Real.cos ψ = Real.cos (ψ - Real.pi) := by
      have := Real.cos_sub_pi ψ; linarith
    rw [hnc]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hh_om : P.h k ≤ (1 / 500) * omS := by
    have h1 := hSeq_le_omSeq_ratio P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
    have h2 : 2 * P.h0 / P.om0 ≤ 1 / 500 := by
      rw [div_le_iff₀ P.om0_pos]; linarith [P.h0_om]
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (le_of_lt op)).trans (by linarith))
  have hdir : (-1) * P.c k + 0 * P.s k ≤ 4 / 5 - (1 / 4) * ρ := by
    rw [hc_eq]
    have hprod : Real.sqrt (P.r2 k) * (-Real.cos ψ) ≤ (1 + (1 / 500) * omS) * (4 / 5 - (1 / 3) * ρ) :=
      mul_le_mul (by linarith) hncos_le hncos_nn (by linarith)
    have hom_le_ρ : omS ≤ ρ := by
      have : ρ * ρ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hρ_pos)
      linarith [sq ρ]
    have hprod_nn : 0 ≤ (1 / 500) * omS * ((1 / 3) * ρ) := by positivity
    have hexp : (1 + (1 / 500) * omS) * (4 / 5 - (1 / 3) * ρ) =
        4 / 5 - (1 / 3) * ρ + (4 / 2500) * omS - (1 / 500) * omS * ((1 / 3) * ρ) := by ring
    linarith
  have hsm := gateSeq_small_of_dir_le P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth P.h0_om
    (by norm_num) P.g30_mem P.g30_approx k hdir
  have hexp := q3_g3_exp_bound op hρ_pos (by linarith) (c := 1 / 4) le_rfl
  rw [abs_of_pos hglo]
  linarith

lemma q3_g3_outside_bd_err (P : ClockParams) (n k : ℕ)
    (hk : k ∈ Finset.Ico (P.k23 n) (P.k34 n))
    (hgtL : Real.sqrt (P.om (P.kStart n)) <
      |P.th k - (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))|)
    (hgtR : Real.sqrt (P.om (P.kStart n)) <
      |P.th k - (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))|) :
    |P.g3 k -
      (if P.idxAt (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)) ≤ k ∧
          k < P.idxAt (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))
       then 1 else 0)| ≤ 12 * Real.sqrt (P.om (P.kStart n)) := by
  by_cases hin : P.idxAt (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)) ≤ k ∧
      k < P.idxAt (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))
  · simp only [hin, and_self, ↓reduceIte]
    exact P.q3_g3_in_err n k hk hgtL hgtR hin
  · simp only [hin, ↓reduceIte, sub_zero]
    exact P.q3_g3_out_err n k hk hgtL hgtR hin

lemma q3_step2_point (P : ClockParams) (n k : ℕ)
    (hk : k ∈ Finset.Ico (P.k23 n) (P.k34 n)) :
    let α := Real.arccos (4 / 5)
    let ρ := Real.sqrt (P.om (P.kStart n))
    let φL := Real.pi - α + 2 * Real.pi * (n : ℝ)
    let φR := Real.pi + α + 2 * Real.pi * (n : ℝ)
    let ind : ℝ := if P.idxAt φL ≤ k ∧ k < P.idxAt φR then 1 else 0
    |(-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k) -
      (-Real.cos (P.th k)) * ind * (P.th (k + 1) - P.th k)| ≤
    ((if |P.th k - φL| ≤ ρ then (1 : ℝ) else 0) +
     (if |P.th k - φR| ≤ ρ then (1 : ℝ) else 0) + 12 * ρ) * (P.th (k + 1) - P.th k) := by
  intro α ρ φL φR ind
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hrew : (-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k) -
      (-Real.cos (P.th k)) * ind * (P.th (k + 1) - P.th k) =
      (-Real.cos (P.th k)) * (P.g3 k - ind) * (P.th (k + 1) - P.th k) := by ring
  have hdth_pos : 0 < P.th (k + 1) - P.th k :=
    (thetaSeq_step_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
  rw [hrew, abs_mul, abs_mul, abs_neg, abs_of_pos hdth_pos]
  have hcos1 : |Real.cos (P.th k)| ≤ 1 := Real.abs_cos_le_one _
  have ⟨hglo, hghi⟩ := gateSeq_unit_interval (a := -1) (b := 0) P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth
    (by norm_num) P.g30_mem k
  have hdiff1 : |P.g3 k - ind| ≤ 1 := by
    dsimp only [ind]
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  by_cases hL : |P.th k - φL| ≤ ρ
  · have hfac : |Real.cos (P.th k)| * |P.g3 k - ind| ≤ 1 :=
      (mul_le_mul hcos1 hdiff1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h1 : (1 : ℝ) ≤ (if |P.th k - φL| ≤ ρ then (1 : ℝ) else 0) +
        (if |P.th k - φR| ≤ ρ then (1 : ℝ) else 0) + 12 * ρ := by
      simp only [hL, ↓reduceIte]
      split_ifs <;> linarith
    exact mul_le_mul_of_nonneg_right (hfac.trans h1) (le_of_lt hdth_pos)
  · by_cases hR : |P.th k - φR| ≤ ρ
    · have hfac : |Real.cos (P.th k)| * |P.g3 k - ind| ≤ 1 :=
        (mul_le_mul hcos1 hdiff1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have h1 : (1 : ℝ) ≤ (if |P.th k - φL| ≤ ρ then (1 : ℝ) else 0) +
          (if |P.th k - φR| ≤ ρ then (1 : ℝ) else 0) + 12 * ρ := by
        simp only [hL, hR, ↓reduceIte]
        linarith
      exact mul_le_mul_of_nonneg_right (hfac.trans h1) (le_of_lt hdth_pos)
    · have hdiff_small : |P.g3 k - ind| ≤ 12 * ρ :=
        P.q3_g3_outside_bd_err n k hk (not_le.mp hL) (not_le.mp hR)
      have hfac : |Real.cos (P.th k)| * |P.g3 k - ind| ≤ 12 * ρ :=
        (mul_le_mul hcos1 hdiff_small (abs_nonneg _) (by norm_num)).trans (by linarith)
      simp only [hL, hR, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_right hfac (le_of_lt hdth_pos)

lemma q3_counter_step2 (P : ClockParams) (n : ℕ) :
    |(∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), (-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k)) -
     (∑ k ∈ Finset.Ico (P.idxAt (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)))
       (P.idxAt (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))),
       (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k))| ≤
    48 * Real.sqrt (P.om (P.kStart n)) := by
  set α := Real.arccos (4 / 5)
  have ⟨hα_lo, hα_hi, _, _⟩ := arccos_four_fifths_props
  set omS := P.om (P.kStart n)
  have ⟨homS_pos, homS_le⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 1000 := homS_le.trans P.om0_le
  set ρ := Real.sqrt omS
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr homS_pos
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt homS_pos)
  have hρ_le : ρ ≤ 1 / 30 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have homS2_le_ρ : omS ^ 2 ≤ ρ := by nlinarith
  have hord := P.cycle_checkpoints_ordered n
  have h23_ge : P.kStart n ≤ P.k23 n := hord.1.trans hord.2.1
  have h23_34 : P.k23 n ≤ P.k34 n := hord.2.2.1
  have hth_q3_width := (P.q3_width_le_three n).2
  set φL := Real.pi - α + 2 * Real.pi * (n : ℝ)
  set φR := Real.pi + α + 2 * Real.pi * (n : ℝ)
  set kL := P.idxAt φL
  set kR := P.idxAt φR
  have hk_ord1 : P.k23 n ≤ kL := P.idxAt_mono (by linarith)
  have hk_ord3 : kR ≤ P.k34 n := P.idxAt_mono (by linarith)
  let ind : ℕ → ℝ := fun k => if kL ≤ k ∧ k < kR then 1 else 0
  have hind_sum : ∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n),
      (-Real.cos (P.th k)) * ind k * (P.th (k + 1) - P.th k) =
      ∑ k ∈ Finset.Ico kL kR, (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k) := by
    have hsub : Finset.Ico kL kR ⊆ Finset.Ico (P.k23 n) (P.k34 n) :=
      Finset.Ico_subset_Ico hk_ord1 hk_ord3
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [ind, Finset.mem_Ico.mp hk]
    · intro k _ hk_not
      simp [ind, Finset.mem_Ico] at hk_not ⊢
      intro h1 h2; exact absurd h2 (not_lt.mpr (hk_not h1))
  rw [← hind_sum, ← Finset.sum_sub_distrib]
  let S_all := Finset.Ico (P.k23 n) (P.k34 n)
  let S_bdL := S_all.filter (fun k => |P.th k - φL| ≤ ρ)
  let S_bdR := S_all.filter (fun k => |P.th k - φR| ≤ ρ)
  have hstep1 : |∑ k ∈ S_all, ((-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k) -
      (-Real.cos (P.th k)) * ind k * (P.th (k + 1) - P.th k))| ≤
      ∑ k ∈ S_all, |(-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k) -
        (-Real.cos (P.th k)) * ind k * (P.th (k + 1) - P.th k)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hstep2 : ∑ k ∈ S_all, |(-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k) -
        (-Real.cos (P.th k)) * ind k * (P.th (k + 1) - P.th k)| ≤
      ∑ k ∈ S_all, ((if |P.th k - φL| ≤ ρ then (1 : ℝ) else 0) +
        (if |P.th k - φR| ≤ ρ then (1 : ℝ) else 0) + 12 * ρ) * (P.th (k + 1) - P.th k) :=
    Finset.sum_le_sum (fun k hk => P.q3_step2_point n k hk)
  have hstep3 : ∑ k ∈ S_all, ((if |P.th k - φL| ≤ ρ then (1 : ℝ) else 0) +
        (if |P.th k - φR| ≤ ρ then (1 : ℝ) else 0) + 12 * ρ) * (P.th (k + 1) - P.th k) =
      (∑ k ∈ S_bdL, (P.th (k + 1) - P.th k)) +
      (∑ k ∈ S_bdR, (P.th (k + 1) - P.th k)) +
      (12 * ρ) * (P.th (P.k34 n) - P.th (P.k23 n)) := by
    have hexp : ∀ k, ((if |P.th k - φL| ≤ ρ then (1 : ℝ) else 0) +
        (if |P.th k - φR| ≤ ρ then (1 : ℝ) else 0) + 12 * ρ) * (P.th (k + 1) - P.th k) =
        (if |P.th k - φL| ≤ ρ then P.th (k + 1) - P.th k else 0) +
        (if |P.th k - φR| ≤ ρ then P.th (k + 1) - P.th k else 0) +
        (12 * ρ) * (P.th (k + 1) - P.th k) := by
      intro k; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      ← P.th_sub_eq_sum h23_34]
  have hstep4 : (∑ k ∈ S_bdL, (P.th (k + 1) - P.th k)) +
      (∑ k ∈ S_bdR, (P.th (k + 1) - P.th k)) +
      (12 * ρ) * (P.th (P.k34 n) - P.th (P.k23 n)) ≤
      (2 * ρ + omS ^ 2) + (2 * ρ + omS ^ 2) + (12 * ρ) * 3 := by
    apply add_le_add (add_le_add
      (P.sum_th_step_in_window h23_ge (le_of_lt hρ_pos))
      (P.sum_th_step_in_window h23_ge (le_of_lt hρ_pos)))
    exact mul_le_mul_of_nonneg_left hth_q3_width (by positivity)
  linarith [hstep1.trans hstep2]

lemma q3_counter_step3 (P : ClockParams) (n : ℕ) :
    |(∑ k ∈ Finset.Ico (P.idxAt (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)))
       (P.idxAt (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))),
       (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)) - 6 / 5| ≤
    5 * Real.sqrt (P.om (P.kStart n)) := by
  set α := Real.arccos (4 / 5)
  have ⟨hα_lo, hα_hi, _, hsin_α⟩ := arccos_four_fifths_props
  set omS := P.om (P.kStart n)
  have ⟨homS_pos, homS_le⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 1000 := homS_le.trans P.om0_le
  set ρ := Real.sqrt omS
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr homS_pos
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt homS_pos)
  have hρ_le : ρ ≤ 1 / 30 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have homS2_le_ρ : omS ^ 2 ≤ ρ := by nlinarith
  have hord := P.cycle_checkpoints_ordered n
  have h23_ge : P.kStart n ≤ P.k23 n := hord.1.trans hord.2.1
  have ⟨hth_k23_ge, hth_q3_width⟩ := P.q3_width_le_three n
  have hpi := Real.pi_pos
  set φL := Real.pi - α + 2 * Real.pi * (n : ℝ)
  set φR := Real.pi + α + 2 * Real.pi * (n : ℝ)
  set kL := P.idxAt φL
  set kR := P.idxAt φR
  have hk_ord1 : P.k23 n ≤ kL := P.idxAt_mono (by linarith)
  have hk_ord2 : kL ≤ kR := P.idxAt_mono (by linarith)
  have hk_ord3 : kR ≤ P.k34 n := P.idxAt_mono (by linarith)
  have htel : ∑ k ∈ Finset.Ico kL kR, (Real.sin (P.th (k + 1)) - Real.sin (P.th k)) =
      Real.sin (P.th kR) - Real.sin (P.th kL) :=
    sum_sub_Ico (fun k => Real.sin (P.th k)) hk_ord2
  have hdiff_riem : |(∑ k ∈ Finset.Ico kL kR, (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)) -
      (Real.sin (P.th kL) - Real.sin (P.th kR))| ≤ 3 * ρ := by
    have hneg : Real.sin (P.th kL) - Real.sin (P.th kR) =
        -(Real.sin (P.th kR) - Real.sin (P.th kL)) := by ring
    rw [hneg, ← htel, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Ico kL kR, _|
        ≤ ∑ k ∈ Finset.Ico kL kR, |_| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ k ∈ Finset.Ico kL kR, (P.th (k + 1) - P.th k) ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          have hdth_pos := (thetaSeq_step_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
          have hmv := sin_sub_approx (P.th k) (P.th (k + 1)) (le_of_lt (by linarith))
          have hid : (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k) -
              -(Real.sin (P.th (k + 1)) - Real.sin (P.th k)) =
              (Real.sin (P.th (k + 1)) - Real.sin (P.th k)) -
                Real.cos (P.th k) * (P.th (k + 1) - P.th k) := by ring
          rw [hid]; exact hmv
      _ ≤ ∑ k ∈ Finset.Ico kL kR, omS ^ 2 * (P.th (k + 1) - P.th k) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk_ge : P.kStart n ≤ k := h23_ge.trans (hk_ord1.trans (Finset.mem_Ico.mp hk).1)
          have h1 := P.th_step_le_om_sq k
          have h2 := P.om_antitone hk_ge
          have ⟨op, _⟩ := P.om_pos_le k
          have hdth_pos := (thetaSeq_step_bounds P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
          have hle : P.th (k + 1) - P.th k ≤ omS ^ 2 := by nlinarith
          nlinarith
      _ = omS ^ 2 * (P.th kR - P.th kL) := by
          rw [← Finset.mul_sum, ← P.th_sub_eq_sum hk_ord2]
      _ ≤ omS ^ 2 * 3 := by
          have hsub : P.th kR - P.th kL ≤ P.th (P.k34 n) - P.th (P.k23 n) := by
            linarith [P.th_mono hk_ord1, P.th_mono hk_ord3]
          exact mul_le_mul_of_nonneg_left (hsub.trans hth_q3_width) (sq_nonneg _)
      _ ≤ 3 * ρ := by linarith
  have hsin_L : |Real.sin (P.th kL) - 3 / 5| ≤ ρ := by
    have hge := P.idxAt_ge φL
    have hle := P.idxAt_le_local (k0 := P.kStart n) (φ := φL) (by linarith)
    have hlip : |Real.sin (P.th kL) - Real.sin φL| ≤ |P.th kL - φL| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (P.th kL) φL
    have hval : Real.sin φL = 3 / 5 := by
      rw [show φL = (Real.pi - α) + 2 * Real.pi * n from rfl,
        (trig_cos_sin_shift _ n).2, Real.sin_pi_sub, hsin_α]
    rw [hval] at hlip
    have habs : |P.th kL - φL| ≤ omS ^ 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact hlip.trans (habs.trans homS2_le_ρ)
  have hsin_R : |Real.sin (P.th kR) - (-(3 / 5))| ≤ ρ := by
    have hge := P.idxAt_ge φR
    have hle := P.idxAt_le_local (k0 := P.kStart n) (φ := φR) (by linarith)
    have hlip : |Real.sin (P.th kR) - Real.sin φR| ≤ |P.th kR - φR| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (P.th kR) φR
    have hval : Real.sin φR = -(3 / 5) := by
      rw [show φR = (α + Real.pi) + 2 * Real.pi * n by ring,
        (trig_cos_sin_shift _ n).2, Real.sin_add_pi, hsin_α]
    rw [hval] at hlip
    have habs : |P.th kR - φR| ≤ omS ^ 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact hlip.trans (habs.trans homS2_le_ρ)
  have hend : |(Real.sin (P.th kL) - Real.sin (P.th kR)) - 6 / 5| ≤ 2 * ρ := by
    have hid : (Real.sin (P.th kL) - Real.sin (P.th kR)) - 6 / 5 =
        (Real.sin (P.th kL) - 3 / 5) - (Real.sin (P.th kR) - (-(3 / 5))) := by ring
    rw [hid]
    exact (abs_sub ..).trans (by linarith)
  have htri : |(∑ k ∈ Finset.Ico kL kR, (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)) - 6 / 5| ≤
      |(∑ k ∈ Finset.Ico kL kR, (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)) -
        (Real.sin (P.th kL) - Real.sin (P.th kR))| +
      |(Real.sin (P.th kL) - Real.sin (P.th kR)) - 6 / 5| := by
    have := abs_add_le
      ((∑ k ∈ Finset.Ico kL kR, (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)) -
        (Real.sin (P.th kL) - Real.sin (P.th kR)))
      ((Real.sin (P.th kL) - Real.sin (P.th kR)) - 6 / 5)
    simpa using this
  linarith

/-- Over Quadrant 3 `[k23 n, k34 n)`, the discrete integral of `(-c_k) * g3_k * om_k * h_k`
    matches `6/5` to within `100 * √(om (kStart n))`. -/
lemma q3_counter_integral (P : ClockParams) (n : ℕ) :
    |(∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n),
        (-P.c k) * P.g3 k * P.om k * P.h k) - 6 / 5| ≤
      100 * Real.sqrt (P.om (P.kStart n)) := by
  have h1 := P.q3_counter_step1 n
  have h2 := P.q3_counter_step2 n
  have h3 := P.q3_counter_step3 n
  have hρ : 0 ≤ Real.sqrt (P.om (P.kStart n)) := Real.sqrt_nonneg _
  set A := ∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), (-P.c k) * P.g3 k * P.om k * P.h k
  set B := ∑ k ∈ Finset.Ico (P.k23 n) (P.k34 n), (-Real.cos (P.th k)) * P.g3 k * (P.th (k + 1) - P.th k)
  set C := ∑ k ∈ Finset.Ico (P.idxAt (Real.pi - Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ)))
    (P.idxAt (Real.pi + Real.arccos (4 / 5) + 2 * Real.pi * (n : ℝ))),
    (-Real.cos (P.th k)) * (P.th (k + 1) - P.th k)
  have htri : |A - 6 / 5| ≤ |A - B| + |B - C| + |C - 6 / 5| := by
    have ha := abs_add_le (A - B) (B - 6 / 5)
    have hb := abs_add_le (B - C) (C - 6 / 5)
    have ha' : |A - 6 / 5| ≤ |A - B| + |B - 6 / 5| := by simpa using ha
    have hb' : |B - 6 / 5| ≤ |B - C| + |C - 6 / 5| := by simpa using hb
    linarith
  linarith

end ClockParams

/-! ## Section 3D: Full dynamical simulation of a Register Machine -/

structure SimVars (r m : ℕ) where
  x : Fin (r + 1) → ℝ
  z : Fin (r + 1) → ℝ
  q : Fin (m + 1) → ℝ
  p : Fin (m + 1) → ℝ
  w : ℝ

noncomputable def simVarsStep {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (k : ℕ) (v : SimVars r m) : SimVars r m where
  x i := v.x i * (1 - 5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k)
  z i := v.z i + P.h k * (P.g1 k * (v.x i - v.z i) +
    P.g2 k * v.z i * (1 - v.z i) * (2 * v.z i - 1))
  q j := v.q j + P.h k * (P.g2 k * v.q j * (1 - v.q j) * (2 * v.q j - 1) +
    P.g4 k * (v.p j - v.q j))
  p j := v.p j + P.h k * P.g3 k * (nextPoly prog v.q v.z j - v.p j)
  w := v.w * (1 + P.h k * (v.q (Fin.last m) - 1 / 2))

noncomputable def simSeq {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (x0 : Fin (r + 1) → ℝ) : ℕ → SimVars r m
  | 0 => { x := x0, z := fun _ => 0, q := fun j => if j.val = 0 then 1 else 0,
           p := fun _ => 0, w := 1 }
  | k + 1 => simVarsStep prog P k (simSeq prog P x0 k)

/-- Machine-dependent smallness requirement on `ClockParams`. -/
def MachOk (m : ℕ) (P : ClockParams) : Prop :=
  P.om0 ≤ 1 / (10 ^ 16 * ((m + 1 : ℝ)) ^ 4) ∧ P.h0 ≤ P.om0 / 10 ^ 10

/-- Coarse box invariant ensuring all polynomial terms stay uniformly bounded. -/
def CoarseBox {r m : ℕ} (v : SimVars r m) : Prop :=
  (∀ i, 0 < v.x i ∧ v.x i ≤ 2) ∧
  (∀ i, |v.z i| ≤ 2) ∧
  (∀ j, |v.q j| ≤ 2) ∧
  (∀ j, |v.p j| ≤ 2)

/-- Cumulative counter log-error budget across `n` simulated RM steps. -/
noncomputable def errBudget (P : ClockParams) (n : ℕ) : ℝ :=
  1 / 100 + ∑ t ∈ Finset.range n, 1000 * Real.sqrt (P.om (P.kStart t))

/-! ### Elementary helper lemmas for Section 3D -/

lemma machOk_om0_le {m : ℕ} {P : ClockParams} (hM : MachOk m P) :
    P.om0 ≤ 1 / (10 ^ 16 : ℝ) := by
  have hB1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hB4 : (1 : ℝ) ≤ ((m + 1 : ℝ)) ^ 4 := one_le_pow₀ hB1
  calc P.om0 ≤ 1 / (10 ^ 16 * ((m + 1 : ℝ)) ^ 4) := hM.1
    _ ≤ 1 / (10 ^ 16 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

lemma machOk_B_mul_om {m : ℕ} {P : ClockParams} (hM : MachOk m P) (k : ℕ) :
    (m + 1 : ℝ) * P.om k ≤ 1 / (10 ^ 16 : ℝ) := by
  have hB1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hB4 : (m + 1 : ℝ) ≤ ((m + 1 : ℝ)) ^ 4 := by
    have : (m + 1 : ℝ) * 1 ≤ (m + 1 : ℝ) * ((m + 1 : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hB1) (by linarith)
    linarith
  have ⟨_, ol⟩ := P.om_pos_le k
  have h1 : P.om k ≤ 1 / (10 ^ 16 * (m + 1 : ℝ)) := by
    calc P.om k ≤ P.om0 := ol
      _ ≤ 1 / (10 ^ 16 * ((m + 1 : ℝ)) ^ 4) := hM.1
      _ ≤ 1 / (10 ^ 16 * (m + 1 : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [le_div_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma machOk_h_le_om {m : ℕ} {P : ClockParams} (hM : MachOk m P) (k : ℕ) :
    P.h k ≤ (2 / 10 ^ 10) * P.om k := by
  have h1 := hSeq_le_omSeq_ratio P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k
  have ⟨op, _⟩ := P.om_pos_le k
  have h2 : 2 * P.h0 / P.om0 ≤ 2 / 10 ^ 10 := by
    rw [div_le_iff₀ P.om0_pos]
    linarith [hM.2]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (le_of_lt op))

lemma errBudget_le {m : ℕ} {P : ClockParams} (hM : MachOk m P) (n : ℕ) :
    errBudget P n ≤ 1 / 50 := by
  have hom := machOk_om0_le hM
  unfold errBudget
  have hexp_pi : Real.exp (-Real.pi) ≤ 1 / 2 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h1 : 4 ≤ Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi]
    rw [Real.exp_neg]
    have h2 : (Real.exp Real.pi)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    linarith
  have hterm : ∀ t : ℕ, Real.sqrt (P.om (P.kStart t)) ≤
      Real.sqrt (2 * P.om0) * (1 / 2 : ℝ) ^ t := by
    intro t
    have h1 := P.om_kStart_le t
    have h2 : Real.sqrt (P.om (P.kStart t)) ≤
        Real.sqrt (2 * P.om0 * Real.exp (-(2 * Real.pi * (t : ℝ)))) :=
      Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (2 * P.om0 * Real.exp (-(2 * Real.pi * (t : ℝ)))) =
        Real.sqrt (2 * P.om0) * Real.exp (-(Real.pi * (t : ℝ))) := by
      rw [Real.sqrt_mul (by positivity [P.om0_pos])]
      congr 1
      have hsq : Real.exp (-(2 * Real.pi * (t : ℝ))) = (Real.exp (-(Real.pi * (t : ℝ)))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    have h4 : Real.exp (-(Real.pi * (t : ℝ))) ≤ (1 / 2 : ℝ) ^ t := by
      have hpow : Real.exp (-(Real.pi * (t : ℝ))) = (Real.exp (-Real.pi)) ^ t := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_pi t
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
  have hgeom : ∑ t ∈ Finset.range n, (1 / 2 : ℝ) ^ t ≤ 2 := by
    cases n with
    | zero => simp
    | succ n =>
      have hclosed : ∀ k, ∑ t ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ t = 2 - (1 / 2 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp; norm_num
        | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
      rw [hclosed n]
      have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
  have hsum : ∑ t ∈ Finset.range n, 1000 * Real.sqrt (P.om (P.kStart t)) ≤
      2000 * Real.sqrt (2 * P.om0) := by
    calc ∑ t ∈ Finset.range n, 1000 * Real.sqrt (P.om (P.kStart t))
        ≤ ∑ t ∈ Finset.range n, (1000 * Real.sqrt (2 * P.om0)) * (1 / 2 : ℝ) ^ t := by
          apply Finset.sum_le_sum
          intro t _
          have := hterm t; linarith
      _ = (1000 * Real.sqrt (2 * P.om0)) * ∑ t ∈ Finset.range n, (1 / 2 : ℝ) ^ t :=
          (Finset.mul_sum ..).symm
      _ ≤ (1000 * Real.sqrt (2 * P.om0)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2000 * Real.sqrt (2 * P.om0) := by ring
  have hrt : Real.sqrt (2 * P.om0) ≤ 1 / 10 ^ 7 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  linarith

lemma abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.exp u - 1| ≤ 2 * |u| := by
  have ⟨hlo, hhi⟩ := abs_le.mp hu
  by_cases h0 : 0 ≤ u
  · have hge : 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hle : Real.exp u ≤ 1 + 2 * u := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hpos : 0 < 1 - u := by linarith
      have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
        have h2 : (Real.exp (-u))⁻¹ ≤ (1 - u)⁻¹ := inv_anti₀ hpos h1
        simpa [Real.exp_neg] using h2
      have h2 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
    linarith
  · have hneg : u < 0 := not_le.mp h0
    have hle : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt hneg)
    have hge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonpos (by linarith), abs_of_neg hneg]
    linarith

lemma x_diff_of_log_diff {x x0 δ : ℝ} (hx : 0 < x) (hx0 : 0 < x0) (hx0_le : x0 ≤ 2)
    (hδ : δ ≤ 1 / 2) (hlog : |Real.log x - Real.log x0| ≤ δ) :
    |x - x0| ≤ 4 * δ := by
  have h1 : x - x0 = x0 * (Real.exp (Real.log x - Real.log x0) - 1) := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hx0]
    field_simp [ne_of_gt hx0]
  rw [h1, abs_mul, abs_of_pos hx0]
  have habs := abs_exp_sub_one_le (hlog.trans hδ)
  have h2 : |Real.exp (Real.log x - Real.log x0) - 1| ≤ 2 * δ := habs.trans (by linarith)
  nlinarith [abs_nonneg (Real.exp (Real.log x - Real.log x0) - 1)]

lemma x_zeroBit_approx {x : ℝ} {a : ℕ} (hx : 0 < x)
    (hlog : |Real.log x + 6 * (a : ℝ)| ≤ 1 / 40) :
    |x - zeroBit a| ≤ 1 / 20 ∧ x ≤ 6 / 5 := by
  have ⟨hlo, hhi⟩ := abs_le.mp hlog
  cases a with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, zeroBit, ↓reduceIte] at hlog hlo hhi ⊢
    have heq : x - 1 = Real.exp (Real.log x) - 1 := by rw [Real.exp_log hx]
    rw [heq]
    have h1 := abs_exp_sub_one_le (hlog.trans (by norm_num))
    have h2 : |Real.exp (Real.log x) - 1| ≤ 1 / 20 := by linarith
    refine ⟨h2, ?_⟩
    have := (abs_le.mp h2).2
    rw [Real.exp_log hx] at this
    linarith
  | succ a' =>
    simp only [zeroBit, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    have ha1 : (1 : ℝ) ≤ ((a' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a'
    have hlog5 : Real.log x ≤ -5 := by linarith
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp5 : Real.exp (-5 : ℝ) ≤ 1 / 32 := by
      have hpow : (32 : ℝ) ≤ Real.exp 5 := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp2 5
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 32) hpow
      linarith
    have hx_le : x ≤ 1 / 32 := by
      calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
        _ ≤ Real.exp (-5) := Real.exp_le_exp.mpr hlog5
        _ ≤ 1 / 32 := hexp5
    rw [abs_of_pos hx]
    constructor <;> linarith

lemma weighted_track_bound {P : ClockParams} {α e : ℕ → ℝ} {δ B : ℝ} {a b : ℕ}
    (hB : 0 ≤ B) (_hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b →
      0 ≤ α k ∧ α k ≤ 1 ∧ e (k + 1) ≤ (1 - α k) * e k + α k * δ + B * P.h k) :
    ∀ k, a ≤ k → k ≤ b → e k ≤ max (e a) δ + B * (P.t k - P.t a) := by
  intro k hak hkb
  induction k with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hak; subst this; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hak with rfl | hlt
    · simp
    · have hak' : a ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_lt : k < b := Nat.lt_of_succ_le hkb
      have hih := ih hak' (le_of_lt hk_lt)
      have ⟨hα0, hα1, hst⟩ := hstep k hak' hk_lt
      have htm : 0 ≤ P.t k - P.t a := sub_nonneg.mpr (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hak')
      have h1 : (1 - α k) * e k ≤ (1 - α k) * (max (e a) δ + B * (P.t k - P.t a)) :=
        mul_le_mul_of_nonneg_left hih (by linarith)
      have h2 : α k * δ ≤ α k * max (e a) δ := mul_le_mul_of_nonneg_left (le_max_right _ _) hα0
      have h3 : (1 - α k) * (B * (P.t k - P.t a)) ≤ B * (P.t k - P.t a) := by
        have hnn : 0 ≤ B * (P.t k - P.t a) := mul_nonneg hB htm
        nlinarith
      simp only [ClockParams.t, tSeq] at h3 ⊢
      linarith

lemma weighted_track_contract {P : ClockParams} {α e : ℕ → ℝ} {δ B : ℝ} {a b : ℕ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hab : a ≤ b)
    (he_nn : ∀ k, a ≤ k → k ≤ b → 0 ≤ e k)
    (hstep : ∀ k, a ≤ k → k < b →
      (1 / 2) * P.h k ≤ α k ∧ α k ≤ 1 ∧ e (k + 1) ≤ (1 - α k) * e k + α k * δ + B * P.h k) :
    e b ≤ δ + 2 * B + e a * Real.exp (-(1 / 2) * (P.t b - P.t a)) := by
  set d : ℕ → ℝ := fun k => max (e k - δ) 0
  have hd_step : ∀ k, a ≤ k → k < b →
      d (k + 1) ≤ (1 - (1 / 2) * P.h k) * d k + B * P.h k := by
    intro k hak hk_lt
    have ⟨hαlo, hαhi, hst⟩ := hstep k hak hk_lt
    have ⟨hp, hl⟩ := P.h_pos_le k
    have hdk_nn : 0 ≤ d k := le_max_right _ _
    have h1mα : 0 ≤ 1 - α k := by linarith
    have h1mh : 0 ≤ 1 - (1 / 2) * P.h k := by linarith [P.h0_le]
    simp only [d]
    apply max_le
    · have hsub : e (k + 1) - δ ≤ (1 - α k) * (e k - δ) + B * P.h k := by linarith
      have h1 : (1 - α k) * (e k - δ) ≤ (1 - α k) * d k :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1mα
      have h2 : (1 - α k) * d k ≤ (1 - (1 / 2) * P.h k) * d k :=
        mul_le_mul_of_nonneg_right (by linarith) hdk_nn
      linarith
    · have : 0 ≤ (1 - (1 / 2) * P.h k) * d k := mul_nonneg h1mh hdk_nn
      have : 0 ≤ B * P.h k := mul_nonneg hB (le_of_lt hp)
      linarith
  have hcb := (contraction_bound (h0 := P.h0) (c := 1 / 2) (B := B) (e := d)
    P.h0_pos (by linarith [P.h0_le]) (by norm_num) hB (by linarith [P.h0_le])
    hab (fun k _ _ => le_max_right _ _) hd_step).2
  have hdb : e b - δ ≤ d b := le_max_left _ _
  have hda : d a ≤ e a := max_le (by linarith) (he_nn a le_rfl hab)
  have hmul : d a * Real.exp (-(1 / 2) * (P.t b - P.t a)) ≤
      e a * Real.exp (-(1 / 2) * (P.t b - P.t a)) :=
    mul_le_mul_of_nonneg_right hda (le_of_lt (Real.exp_pos _))
  have hdiv : B / (1 / 2 : ℝ) = 2 * B := by ring
  linarith

lemma cycle_time_le (P : ClockParams) (n : ℕ) {a b : ℕ}
    (ha : P.kStart n ≤ a) (hab : a ≤ b) (hb : b ≤ P.kStart (n + 1)) :
    P.t b - P.t a ≤ 500000 / P.om (P.kStart n) := by
  have h1 := (P.t_sub_bounds hab).2
  have hth_diff : P.th b - P.th a ≤ 8 := by
    have hlo := P.idxAt_ge (P.th 0 + 2 * Real.pi * (n : ℝ))
    have hhi := P.idxAt_le (φ := P.th 0 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ)) (by
      have hnn : (0 : ℝ) ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
      linarith)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hhi' : P.th (P.kStart (n + 1)) ≤ P.th 0 + 2 * Real.pi * ((n : ℝ) + 1) + 2 * P.h0 * P.om0 := by
      simpa [ClockParams.kStart, hcast] using hhi
    have hpi := Real.pi_lt_d2
    have hsm : 2 * P.h0 * P.om0 ≤ 1 / 10 := by
      have := P.h0_le; have := P.om0_le; have := P.h0_pos; have := P.om0_pos; nlinarith
    linarith [P.th_mono ha, P.th_mono hb]
  have hom_rat : P.om (P.kStart n) ≤ 30000 * P.om b :=
    (P.om_cycle_ratio n).trans (mul_le_mul_of_nonneg_left (P.om_antitone hb) (by norm_num))
  have ⟨opb, _⟩ := P.om_pos_le b
  have ⟨opS, _⟩ := P.om_pos_le (P.kStart n)
  calc P.t b - P.t a ≤ 2 * (P.th b - P.th a) / P.om b := h1
    _ ≤ 16 / P.om b := div_le_div_of_nonneg_right (by linarith) (le_of_lt opb)
    _ ≤ 500000 / P.om (P.kStart n) := by
        rw [div_le_div_iff₀ opb opS]; linarith

lemma core_time_ge (P : ClockParams) (n : ℕ) {φ₁ φ₂ : ℝ}
    (hφ1 : P.th (P.kStart n) ≤ φ₁) (hwidth : φ₁ + 3 / 4 ≤ φ₂) :
    1 / (4 * P.om (P.kStart n)) ≤ P.t (P.idxAt φ₂) - P.t (P.idxAt φ₁) := by
  have hle : P.idxAt φ₁ ≤ P.idxAt φ₂ := P.idxAt_mono (by linarith)
  have h1 := (P.t_sub_bounds hle).1
  have hge2 := P.idxAt_ge φ₂
  have hle1 := P.idxAt_le_local hφ1
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_le : P.om (P.kStart n) ≤ 1 / 1000 := olS.trans P.om0_le
  have hsq : (P.om (P.kStart n)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hdiff : 1 / 2 ≤ P.th (P.idxAt φ₂) - P.th (P.idxAt φ₁) := by linarith
  have hk1_ge : P.kStart n ≤ P.idxAt φ₁ := by
    by_contra hlt
    have := P.th_strictMono (not_le.mp hlt)
    have := P.idxAt_ge φ₁
    linarith
  have hom1 : P.om (P.idxAt φ₁) ≤ P.om (P.kStart n) := P.om_antitone hk1_ge
  have ⟨op1, _⟩ := P.om_pos_le (P.idxAt φ₁)
  calc 1 / (4 * P.om (P.kStart n))
      = (1 / 2) / (2 * P.om (P.kStart n)) := by ring
    _ ≤ (P.th (P.idxAt φ₂) - P.th (P.idxAt φ₁)) / (2 * P.om (P.idxAt φ₁)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ P.t (P.idxAt φ₂) - P.t (P.idxAt φ₁) := h1

lemma exp_neg_core_small {c omS : ℝ} (hc : 1 / 6 ≤ c) (hom_pos : 0 < omS)
    (hom_le : omS ≤ 1 / 10 ^ 10) :
    Real.exp (-c * (1 / (4 * omS))) ≤ omS / 1000 := by
  have h1 : -c * (1 / (4 * omS)) ≤ -(1 / (24 * omS)) := by
    have : 1 / (24 * omS) ≤ c * (1 / (4 * omS)) := by
      have : c * (1 / (4 * omS)) = c / (4 * omS) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hcub := exp_neg_inv_le_cube (24 * omS) (by positivity)
  have hsmall : 6 * (24 * omS) ^ 3 ≤ omS / 1000 := by
    have hsq : omS ^ 2 ≤ 1 / 10 ^ 20 := by nlinarith
    have hrew : 6 * (24 * omS) ^ 3 = omS * (82944 * omS ^ 2) := by ring
    rw [hrew]
    nlinarith
  exact (Real.exp_le_exp.mpr h1).trans (hcub.trans hsmall)

lemma bistable_poly_bound {u : ℝ} (hu : |u| ≤ 2) :
    |u * (1 - u) * (2 * u - 1)| ≤ 30 := by
  have ⟨h1, h2⟩ := abs_le.mp hu
  have h1u : |1 - u| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have h2u : |2 * u - 1| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_mul]
  have hmul1 : |u| * |1 - u| ≤ 6 :=
    (mul_le_mul hu h1u (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact (mul_le_mul hmul1 h2u (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma log_x_step_bound {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (k : ℕ) {v : SimVars r m} (hv : CoarseBox v) (i : Fin (r + 1)) :
    0 < (simVarsStep prog P k v).x i ∧
    |Real.log ((simVarsStep prog P k v).x i) - Real.log (v.x i) -
      (-(5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k))| ≤
      (P.h k) ^ 2 * P.om k := by
  set B : ℝ := (m + 1 : ℝ)
  have ⟨hxp, _⟩ := hv.1 i
  have hact := actPoly_bound prog hv.2.2.1 hv.2.1 i
  have hc_pol := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
  have ⟨hp, hl⟩ := P.h_pos_le k
  have ⟨op, ol⟩ := P.om_pos_le k
  have ⟨hglo, hghi⟩ := gateSeq_unit_interval (a := -1) (b := 0)
    P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g30_mem k
  have hc_abs : |P.c k| ≤ 2 := by
    change |cSeq P.h0 P.om0 k| ≤ 2
    rw [hc_pol, abs_mul, abs_of_pos (by linarith [P.sqrt_r2_bounds k |>.1])]
    have hcos := Real.abs_cos_le_one (P.th k)
    have hr2 : Real.sqrt (P.r2 k) ≤ 2 := by linarith [P.sqrt_r2_bounds k |>.2, P.h0_le]
    exact (mul_le_mul hr2 hcos (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set η := -(5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k)
  have hη_abs : |η| ≤ 60 * B * P.om k * P.h k := by
    simp only [η, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_of_pos hglo, abs_of_pos op, abs_of_pos hp]
    have h1 : |actPoly prog v.q v.z i| * |P.c k| ≤ 12 * B :=
      (mul_le_mul hact hc_abs (abs_nonneg _) (by positivity)).trans (by linarith)
    have h2 : 5 * (|actPoly prog v.q v.z i| * |P.c k|) * P.g3 k ≤ 60 * B := by
      have : 5 * (|actPoly prog v.q v.z i| * |P.c k|) ≤ 60 * B := by linarith
      nlinarith
    have h3 : 5 * |actPoly prog v.q v.z i| * |P.c k| * P.g3 k * P.om k * P.h k =
        (5 * (|actPoly prog v.q v.z i| * |P.c k|) * P.g3 k) * (P.om k * P.h k) := by ring
    change 5 * |actPoly prog v.q v.z i| * |P.c k| * P.g3 k * P.om k * P.h k ≤ _
    rw [h3]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
  have hBom := machOk_B_mul_om hM k
  have hη_half : |η| ≤ 1 / 2 := by
    have h1 : 60 * B * P.om k * P.h k ≤ (60 / 10 ^ 16) * (1 / 100) := by
      have h60 : 60 * B * P.om k ≤ 60 / 10 ^ 16 := by linarith
      exact mul_le_mul h60 (hl.trans P.h0_le) (le_of_lt hp) (by positivity)
    linarith
  have h1pη : 0 < 1 + η := by linarith [(abs_le.mp hη_half).1]
  have hx_eq : (simVarsStep prog P k v).x i = v.x i * (1 + η) := by
    simp only [simVarsStep, η]; ring
  constructor
  · rw [hx_eq]; exact mul_pos hxp h1pη
  · rw [hx_eq, Real.log_mul (ne_of_gt hxp) (ne_of_gt h1pη)]
    have hsub : Real.log (v.x i) + Real.log (1 + η) - Real.log (v.x i) - η =
        Real.log (1 + η) - η := by ring
    rw [hsub]
    have hlog := log_one_add_abs_sub_le hη_half
    have hη_sq : 2 * η ^ 2 ≤ (P.h k) ^ 2 * P.om k := by
      have hsq1 : η ^ 2 ≤ (60 * B * P.om k * P.h k) ^ 2 := by
        rw [← sq_abs η]
        exact pow_le_pow_left₀ (abs_nonneg _) hη_abs 2
      have hsq2 : 2 * (60 * B * P.om k * P.h k) ^ 2 =
          (7200 * B ^ 2 * P.om k) * ((P.h k) ^ 2 * P.om k) := by ring
      have hcoeff : 7200 * B ^ 2 * P.om k ≤ 1 := by
        have hB1 : (1 : ℝ) ≤ B := by simp only [B]; exact_mod_cast Nat.succ_pos m
        have hB24 : B ^ 2 ≤ B ^ 4 := by
          have : B ^ 2 * 1 ≤ B ^ 2 * B ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hB1) (sq_nonneg _)
          linarith
        have hom1 : P.om k ≤ 1 / (10 ^ 16 * B ^ 2) := by
          calc P.om k ≤ P.om0 := ol
            _ ≤ 1 / (10 ^ 16 * B ^ 4) := hM.1
            _ ≤ 1 / (10 ^ 16 * B ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        rw [le_div_iff₀ (by positivity)] at hom1
        linarith
      have hnn : 0 ≤ (P.h k) ^ 2 * P.om k := by positivity
      nlinarith
    linarith

lemma log_x_off_step_rate {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) {n k : ℕ} (hk : P.kStart n ≤ k) {v : SimVars r m} (hv : CoarseBox v)
    (hg3 : P.g3 k ≤ 80000 * (P.om k) ^ 3) (i : Fin (r + 1)) :
    |Real.log ((simVarsStep prog P k v).x i) - Real.log (v.x i)| ≤
      ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * P.h k := by
  have ⟨_, hlog⟩ := log_x_step_bound prog P hM k hv i
  set B : ℝ := (m + 1 : ℝ)
  set omS := P.om (P.kStart n)
  have ⟨hp, _⟩ := P.h_pos_le k
  have ⟨op, _⟩ := P.om_pos_le k
  have ⟨opS, _⟩ := P.om_pos_le (P.kStart n)
  have hom_k : P.om k ≤ omS := P.om_antitone hk
  have hact := actPoly_bound prog hv.2.2.1 hv.2.1 i
  have hc_pol := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
  have ⟨hglo, _⟩ := gateSeq_unit_interval (a := -1) (b := 0)
    P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g30_mem k
  have hc_abs : |-P.c k| ≤ 2 := by
    rw [abs_neg]
    change |cSeq P.h0 P.om0 k| ≤ 2
    rw [hc_pol, abs_mul, abs_of_pos (by linarith [P.sqrt_r2_bounds k |>.1])]
    have hcos := Real.abs_cos_le_one (P.th k)
    have hr2 : Real.sqrt (P.r2 k) ≤ 2 := by linarith [P.sqrt_r2_bounds k |>.2, P.h0_le]
    exact (mul_le_mul hr2 hcos (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hBom := machOk_B_mul_om hM (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := (P.om_pos_le (P.kStart n)).2.trans (machOk_om0_le hM)
  have ht1 : |-(5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k)| ≤
      (omS ^ 2 / (2 * 10 ^ 9)) * P.h k := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hglo, abs_of_pos op, abs_of_pos hp]
    have h1 : |actPoly prog v.q v.z i| * |-P.c k| ≤ 12 * B :=
      (mul_le_mul hact hc_abs (abs_nonneg _) (by positivity)).trans (by linarith)
    have h2 : 5 * (|actPoly prog v.q v.z i| * |-P.c k|) * P.g3 k * P.om k ≤
        5 * (12 * B) * (80000 * omS ^ 3) * omS := by
      have h3 : P.g3 k * P.om k ≤ 80000 * omS ^ 3 * omS :=
        mul_le_mul (hg3.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_of_lt op) hom_k 3) (by norm_num)))
          hom_k (le_of_lt op) (by positivity)
      have h4 := mul_le_mul (show 5 * (|actPoly prog v.q v.z i| * |-P.c k|) ≤ 5 * (12 * B) by linarith)
        h3 (by positivity) (by positivity)
      linarith
    have h3 : 5 * (12 * B) * (80000 * omS ^ 3) * omS ≤ omS ^ 2 / (2 * 10 ^ 9) := by
      have hrew : 5 * (12 * B) * (80000 * omS ^ 3) * omS =
          (4800000 * (B * omS) * omS) * omS ^ 2 := by ring
      rw [hrew]
      have hcoeff : 4800000 * (B * omS) * omS ≤ 1 / (2 * 10 ^ 9) := by
        have h1' : B * omS ≤ 1 / 10 ^ 16 := hBom
        have h2' : omS ≤ 1 := by linarith
        nlinarith [show (0 : ℝ) ≤ B * omS by positivity]
      nlinarith [sq_nonneg omS]
    have hrew2 : 5 * |actPoly prog v.q v.z i| * |-P.c k| * P.g3 k * P.om k * P.h k =
        (5 * (|actPoly prog v.q v.z i| * |-P.c k|) * P.g3 k * P.om k) * P.h k := by ring
    rw [hrew2]
    exact mul_le_mul_of_nonneg_right (h2.trans h3) (le_of_lt hp)
  have ht2 : (P.h k) ^ 2 * P.om k ≤ (omS ^ 2 / (2 * 10 ^ 9)) * P.h k := by
    have hh := machOk_h_le_om hM k
    have h1 : P.h k * P.om k ≤ (2 / 10 ^ 10) * omS ^ 2 := by
      have : P.h k * P.om k ≤ (2 / 10 ^ 10) * (P.om k) ^ 2 := by nlinarith
      have : (P.om k) ^ 2 ≤ omS ^ 2 := pow_le_pow_left₀ (le_of_lt op) hom_k 2
      nlinarith
    have hrew : (P.h k) ^ 2 * P.om k = (P.h k * P.om k) * P.h k := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (h1.trans (by nlinarith [sq_nonneg omS])) (le_of_lt hp)
  have htri := abs_add_le
    (Real.log ((simVarsStep prog P k v).x i) - Real.log (v.x i) -
      (-(5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k)))
    (-(5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k))
  have htri' : |Real.log ((simVarsStep prog P k v).x i) - Real.log (v.x i)| ≤
      |Real.log ((simVarsStep prog P k v).x i) - Real.log (v.x i) -
        (-(5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k))| +
      |-(5 * actPoly prog v.q v.z i * (-P.c k) * P.g3 k * P.om k * P.h k)| := by
    simpa using htri
  linarith

lemma off_rate_mul_time {P : ClockParams} {n a b : ℕ}
    (ha : P.kStart n ≤ a) (hab : a ≤ b) (hb : b ≤ P.kStart (n + 1)) :
    ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t b - P.t a) ≤ P.om (P.kStart n) / 2000 := by
  have htm := cycle_time_le P n ha hab hb
  have ⟨opS, _⟩ := P.om_pos_le (P.kStart n)
  calc ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t b - P.t a)
      ≤ ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (500000 / P.om (P.kStart n)) :=
        mul_le_mul_of_nonneg_left htm (by positivity)
    _ = P.om (P.kStart n) / 2000 := by field_simp [ne_of_gt opS]; ring

lemma p_off_step_rate {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) {n k : ℕ} (hk : P.kStart n ≤ k) {v : SimVars r m} (hv : CoarseBox v)
    (hg3 : P.g3 k ≤ 80000 * (P.om k) ^ 3) (j : Fin (m + 1)) :
    |(simVarsStep prog P k v).p j - v.p j| ≤
      ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * P.h k := by
  set B : ℝ := (m + 1 : ℝ)
  set omS := P.om (P.kStart n)
  have ⟨hp, _⟩ := P.h_pos_le k
  have ⟨op, _⟩ := P.om_pos_le k
  have ⟨hglo, _⟩ := gateSeq_unit_interval (a := -1) (b := 0)
    P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g30_mem k
  have hnext := nextPoly_bound prog hv.2.2.1 hv.2.1 j
  have hdiff : |nextPoly prog v.q v.z j - v.p j| ≤ 14 * B := by
    have hB1 : 1 ≤ B := by simp only [B]; exact_mod_cast Nat.succ_pos m
    exact (abs_sub ..).trans (by linarith [hv.2.2.2 j])
  have hsub : (simVarsStep prog P k v).p j - v.p j =
      P.h k * P.g3 k * (nextPoly prog v.q v.z j - v.p j) := by simp [simVarsStep]
  rw [hsub, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hglo]
  have hom_k : P.om k ≤ omS := P.om_antitone hk
  have hg3' : P.g3 k ≤ 80000 * omS ^ 3 :=
    hg3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt op) hom_k 3) (by norm_num))
  have ⟨opS, _⟩ := P.om_pos_le (P.kStart n)
  have hBom := machOk_B_mul_om hM (P.kStart n)
  have hcoeff : P.g3 k * |nextPoly prog v.q v.z j - v.p j| ≤ omS ^ 2 / 10 ^ 9 := by
    calc P.g3 k * |nextPoly prog v.q v.z j - v.p j|
        ≤ (80000 * omS ^ 3) * (14 * B) := mul_le_mul hg3' hdiff (abs_nonneg _) (by positivity)
      _ = (1120000 * (B * omS)) * omS ^ 2 := by ring
      _ ≤ (1 / 10 ^ 9) * omS ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
      _ = omS ^ 2 / 10 ^ 9 := by ring
  nlinarith

lemma q_off_step_rate {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) {n k : ℕ} (hk : P.kStart n ≤ k) {v : SimVars r m} (hv : CoarseBox v)
    (hg2 : P.g2 k ≤ 80000 * (P.om k) ^ 3) (hg4 : P.g4 k ≤ 80000 * (P.om k) ^ 3)
    (j : Fin (m + 1)) :
    |(simVarsStep prog P k v).q j - v.q j| ≤
      ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * P.h k := by
  set omS := P.om (P.kStart n)
  have ⟨hp, _⟩ := P.h_pos_le k
  have ⟨op, _⟩ := P.om_pos_le k
  have ⟨hg2p, _⟩ := gateSeq_unit_interval (a := 0) (b := 1)
    P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
  have ⟨hg4p, _⟩ := gateSeq_unit_interval (a := 0) (b := -1)
    P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g40_mem k
  have hsub : (simVarsStep prog P k v).q j - v.q j =
      P.h k * (P.g2 k * v.q j * (1 - v.q j) * (2 * v.q j - 1) +
        P.g4 k * (v.p j - v.q j)) := by simp [simVarsStep]
  rw [hsub, abs_mul, abs_of_pos hp]
  have hom_k : P.om k ≤ omS := P.om_antitone hk
  have hg2' : P.g2 k ≤ 80000 * omS ^ 3 :=
    hg2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt op) hom_k 3) (by norm_num))
  have hg4' : P.g4 k ≤ 80000 * omS ^ 3 :=
    hg4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt op) hom_k 3) (by norm_num))
  have hbi := bistable_poly_bound (hv.2.2.1 j)
  have hpq : |v.p j - v.q j| ≤ 4 := (abs_sub ..).trans (by linarith [hv.2.2.2 j, hv.2.2.1 j])
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have h1 : |P.g2 k * v.q j * (1 - v.q j) * (2 * v.q j - 1)| ≤ 30 * (80000 * omS ^ 3) := by
    rw [show P.g2 k * v.q j * (1 - v.q j) * (2 * v.q j - 1) =
      P.g2 k * (v.q j * (1 - v.q j) * (2 * v.q j - 1)) by ring, abs_mul, abs_of_pos hg2p]
    exact (mul_le_mul hg2' hbi (abs_nonneg _) (by positivity)).trans (by linarith)
  have h2 : |P.g4 k * (v.p j - v.q j)| ≤ 4 * (80000 * omS ^ 3) := by
    rw [abs_mul, abs_of_pos hg4p]
    exact (mul_le_mul hg4' hpq (abs_nonneg _) (by positivity)).trans (by linarith)
  have htot : |P.g2 k * v.q j * (1 - v.q j) * (2 * v.q j - 1) + P.g4 k * (v.p j - v.q j)| ≤
      omS ^ 2 / 10 ^ 9 := by
    have hsum := (abs_add_le ..).trans (add_le_add h1 h2)
    have hrew : 30 * (80000 * omS ^ 3) + 4 * (80000 * omS ^ 3) = (2720000 * omS) * omS ^ 2 := by ring
    rw [hrew] at hsum
    exact hsum.trans (by
      have : 2720000 * omS ≤ 1 / 10 ^ 9 := by linarith
      nlinarith [sq_nonneg omS])
  nlinarith

lemma z_off_step_rate {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) {n k : ℕ} (hk : P.kStart n ≤ k) {v : SimVars r m} (hv : CoarseBox v)
    (hg1 : P.g1 k ≤ 80000 * (P.om k) ^ 3) (hg2 : P.g2 k ≤ 80000 * (P.om k) ^ 3)
    (i : Fin (r + 1)) :
    |(simVarsStep prog P k v).z i - v.z i| ≤
      ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * P.h k := by
  set omS := P.om (P.kStart n)
  have ⟨hp, _⟩ := P.h_pos_le k
  have ⟨op, _⟩ := P.om_pos_le k
  have ⟨hg1p, _⟩ := gateSeq_unit_interval (a := 1) (b := 0)
    P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g10_mem k
  have ⟨hg2p, _⟩ := gateSeq_unit_interval (a := 0) (b := 1)
    P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
  have hsub : (simVarsStep prog P k v).z i - v.z i =
      P.h k * (P.g1 k * (v.x i - v.z i) +
        P.g2 k * v.z i * (1 - v.z i) * (2 * v.z i - 1)) := by simp [simVarsStep]
  rw [hsub, abs_mul, abs_of_pos hp]
  have hom_k : P.om k ≤ omS := P.om_antitone hk
  have hg1' : P.g1 k ≤ 80000 * omS ^ 3 :=
    hg1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt op) hom_k 3) (by norm_num))
  have hg2' : P.g2 k ≤ 80000 * omS ^ 3 :=
    hg2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt op) hom_k 3) (by norm_num))
  have hbi := bistable_poly_bound (hv.2.1 i)
  have hxz : |v.x i - v.z i| ≤ 4 := by
    have ⟨hx1, hx2⟩ := hv.1 i
    exact (abs_sub ..).trans (by rw [abs_of_pos hx1]; linarith [hv.2.1 i])
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have h1 : |P.g1 k * (v.x i - v.z i)| ≤ 4 * (80000 * omS ^ 3) := by
    rw [abs_mul, abs_of_pos hg1p]
    exact (mul_le_mul hg1' hxz (abs_nonneg _) (by positivity)).trans (by linarith)
  have h2 : |P.g2 k * v.z i * (1 - v.z i) * (2 * v.z i - 1)| ≤ 30 * (80000 * omS ^ 3) := by
    rw [show P.g2 k * v.z i * (1 - v.z i) * (2 * v.z i - 1) =
      P.g2 k * (v.z i * (1 - v.z i) * (2 * v.z i - 1)) by ring, abs_mul, abs_of_pos hg2p]
    exact (mul_le_mul hg2' hbi (abs_nonneg _) (by positivity)).trans (by linarith)
  have htot : |P.g1 k * (v.x i - v.z i) + P.g2 k * v.z i * (1 - v.z i) * (2 * v.z i - 1)| ≤
      omS ^ 2 / 10 ^ 9 := by
    have hsum := (abs_add_le ..).trans (add_le_add h1 h2)
    have hrew : 4 * (80000 * omS ^ 3) + 30 * (80000 * omS ^ 3) = (2720000 * omS) * omS ^ 2 := by ring
    rw [hrew] at hsum
    exact hsum.trans (by
      have : 2720000 * omS ≤ 1 / 10 ^ 9 := by linarith
      nlinarith [sq_nonneg omS])
  nlinarith

/-! ### Cycle Invariant and the 4 Quadrant Transition Lemmas -/

def CycleInv {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ) : Prop :=
  let v := simSeq prog P x0 (P.kStart n)
  let cfg := (rmStep prog)^[n] cfg0
  (∀ i, 0 < v.x i ∧ |Real.log (v.x i) + 6 * (cfg.2 i : ℝ)| ≤ errBudget P n) ∧
  (∀ i, |v.z i| ≤ 3 / 2) ∧
  (∀ j, |v.q j - oneHot cfg.1 j| ≤ 1 / 20) ∧
  (∀ j, |v.p j| ≤ 3 / 2) ∧
  (1 ≤ n → ∀ j, |v.p j - oneHot cfg.1 j| ≤ 1 / 20) ∧
  ((∀ t ≤ n, ((rmStep prog)^[t] cfg0).1 ≠ Fin.last m) → |v.p (Fin.last m)| ≤ 1 / 20)

/-- Inductive invariants on Quadrant 1 (`[kStart n, k12 n]`). -/
lemma quadrant1_ind {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hinv : CycleInv prog P x0 cfg0 n) :
    ∀ k, P.kStart n ≤ k → k ≤ P.k12 n →
      (∀ i, 0 < (simSeq prog P x0 k).x i ∧
        |Real.log ((simSeq prog P x0 k).x i) - Real.log ((simSeq prog P x0 (P.kStart n)).x i)| ≤
          ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.kStart n))) ∧
      (∀ i, |(simSeq prog P x0 k).z i| ≤
        3 / 2 + ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.kStart n))) ∧
      (∀ j, |(simSeq prog P x0 k).q j - (simSeq prog P x0 (P.kStart n)).q j| ≤
        ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.kStart n))) ∧
      (∀ j, |(simSeq prog P x0 k).p j - (simSeq prog P x0 (P.kStart n)).p j| ≤
        ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.kStart n))) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set a := P.kStart n
  set b := P.k12 n
  set omS := P.om a
  set rate := omS ^ 2 / 10 ^ 9
  have hord := P.cycle_checkpoints_ordered n
  have hab : a ≤ b := hord.1
  have hb_end : b ≤ P.kStart (n + 1) := hord.2.1.trans (hord.2.2.1.trans hord.2.2.2)
  have ⟨opS, olS⟩ := P.om_pos_le a
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time le_rfl hab hb_end
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hx0_approx : ∀ i, |(v a).x i - zeroBit (cfg.2 i)| ≤ 1 / 20 ∧ (v a).x i ≤ 6 / 5 := fun i =>
    x_zeroBit_approx (hinv.1 i).1 ((hinv.1 i).2.trans (by linarith))
  intro k hak hkb
  induction k with
  | zero =>
    have ha0' : P.kStart n = 0 := Nat.eq_zero_of_le_zero hak
    refine ⟨fun i => ⟨by simpa only [v, ha0'] using (hinv.1 i).1, by simp [a, ha0']⟩,
      fun i => by simpa only [v, a, ha0', sub_self, mul_zero, add_zero] using hinv.2.1 i,
      fun j => by simp [a, ha0'], fun j => by simp [a, ha0']⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hak with heq | hlt
    · have heq' : P.kStart n = k + 1 := heq
      refine ⟨fun i => ⟨by simpa only [v, heq'] using (hinv.1 i).1, by simp [a, heq']⟩,
        fun i => by simpa only [v, a, heq', sub_self, mul_zero, add_zero] using hinv.2.1 i,
        fun j => by simp [a, heq'], fun j => by simp [a, heq']⟩
    · have hak' : a ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_lt : k < b := Nat.lt_of_succ_le hkb
      have ⟨ihx, ihz, ihq, ihp⟩ := ih hak' (le_of_lt hk_lt)
      have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
          (by positivity)).trans hrt_max
      have hbox : CoarseBox (v k) := by
        refine ⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => ?_, fun j => ?_⟩
        · have hxd := x_diff_of_log_diff (ihx i).1 (hinv.1 i).1 (by linarith [(hx0_approx i).2])
            (by linarith) ((ihx i).2.trans htm_le)
          linarith [(abs_le.mp hxd).2, (hx0_approx i).2]
        · linarith [ihz i]
        · have hq0 : |(v a).q j| ≤ 21 / 20 := by
            have hoh : |oneHot cfg.1 j| ≤ 1 := by unfold oneHot; split_ifs <;> norm_num
            have := abs_sub_abs_le_abs_sub ((v a).q j) (oneHot cfg.1 j)
            linarith [hinv.2.2.1 j]
          have := abs_sub_abs_le_abs_sub ((v k).q j) ((v a).q j)
          linarith [ihq j]
        · have := abs_sub_abs_le_abs_sub ((v k).p j) ((v a).p j)
          linarith [ihp j, hinv.2.2.2.1 j]
      have ⟨hg2, hg3, hg4⟩ := P.q1_off_gates n k hak' hk_lt
      have ⟨hp, hl⟩ := P.h_pos_le k
      have ⟨op, _⟩ := P.om_pos_le k
      have ht_step : P.t (k + 1) - P.t a = (P.t k - P.t a) + P.h k := by
        simp only [ClockParams.t, tSeq]; ring
      refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
      · have ⟨hxp, _⟩ := log_x_step_bound prog P hM k hbox i
        have hxr : |Real.log ((v (k + 1)).x i) - Real.log ((v k).x i)| ≤ rate * P.h k :=
          log_x_off_step_rate prog P hM hak' hbox hg3 i
        refine ⟨hxp, ?_⟩
        have htri := abs_add_le
          (Real.log ((v (k + 1)).x i) - Real.log ((v k).x i))
          (Real.log ((v k).x i) - Real.log ((v a).x i))
        have htri' : |Real.log ((v (k + 1)).x i) - Real.log ((v a).x i)| ≤
            |Real.log ((v (k + 1)).x i) - Real.log ((v k).x i)| +
            |Real.log ((v k).x i) - Real.log ((v a).x i)| := by simpa using htri
        rw [ht_step, mul_add]; linarith [(ihx i).2]
      · have ⟨hg1p, hg1lt⟩ := gateSeq_unit_interval (a := 1) (b := 0)
          P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g10_mem k
        have ⟨hg2p, _⟩ := gateSeq_unit_interval (a := 0) (b := 1)
          P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
        have hα0 : 0 ≤ P.h k * P.g1 k := by positivity
        have hα1 : P.h k * P.g1 k ≤ 1 := by
          have : P.h k * P.g1 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg1lt) (le_of_lt hg1p) (le_of_lt P.h0_pos)
          linarith [P.h0_le]
        have htr := linear_track_step_bound (u := (v k).z i) (target := (v k).x i) (T := 0)
          (err := P.h k * (P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)))
          hα0 hα1
        have hzeq : (v (k + 1)).z i =
            (v k).z i + P.h k * P.g1 k * ((v k).x i - (v k).z i) +
            P.h k * (P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)) := by
          simp only [v, simSeq, simVarsStep]; ring
        rw [hzeq]
        simp only [sub_zero] at htr
        have hx_le : |(v k).x i| ≤ 3 / 2 := by
          rw [abs_of_pos (ihx i).1]
          have hxd := x_diff_of_log_diff (ihx i).1 (hinv.1 i).1 (by linarith [(hx0_approx i).2])
            (by linarith) ((ihx i).2.trans htm_le)
          linarith [(abs_le.mp hxd).2, (hx0_approx i).2]
        have herr : |P.h k * (P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1))| ≤
            rate * P.h k := by
          rw [abs_mul, abs_of_pos hp, show P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1) =
            P.g2 k * ((v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)) by ring,
            abs_mul, abs_of_pos hg2p]
          have hg2' : P.g2 k ≤ 80000 * omS ^ 3 :=
            hg2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone hak') 3) (by norm_num))
          have hbi := bistable_poly_bound (hbox.2.1 i)
          have hprod : P.g2 k * |(v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)| ≤ rate := by
            calc P.g2 k * |(v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)|
                ≤ (80000 * omS ^ 3) * 30 := mul_le_mul hg2' hbi (abs_nonneg _) (by positivity)
              _ = (2400000 * omS) * omS ^ 2 := by ring
              _ ≤ (1 / 10 ^ 9) * omS ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
              _ = rate := by simp [rate]; ring
          exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
        have h1 : (1 - P.h k * P.g1 k) * |(v k).z i| ≤
            (1 - P.h k * P.g1 k) * (3 / 2 + rate * (P.t k - P.t a)) :=
          mul_le_mul_of_nonneg_left (ihz i) (by linarith)
        have h2 : P.h k * P.g1 k * |(v k).x i| ≤ P.h k * P.g1 k * (3 / 2) :=
          mul_le_mul_of_nonneg_left hx_le hα0
        have htm_nn : 0 ≤ rate * (P.t k - P.t a) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hak'))
        have h3 : (1 - P.h k * P.g1 k) * (rate * (P.t k - P.t a)) ≤ rate * (P.t k - P.t a) :=
          (mul_le_mul_of_nonneg_right (by linarith : 1 - P.h k * P.g1 k ≤ 1) htm_nn).trans_eq (one_mul _)
        rw [ht_step, mul_add]; linarith
      · have hqr : |(v (k + 1)).q j - (v k).q j| ≤ rate * P.h k :=
          q_off_step_rate prog P hM hak' hbox hg2 hg4 j
        have htri := abs_add_le ((v (k + 1)).q j - (v k).q j) ((v k).q j - (v a).q j)
        have htri' : |(v (k + 1)).q j - (v a).q j| ≤
            |(v (k + 1)).q j - (v k).q j| + |(v k).q j - (v a).q j| := by simpa using htri
        rw [ht_step, mul_add]; linarith [ihq j]
      · have hpr : |(v (k + 1)).p j - (v k).p j| ≤ rate * P.h k :=
          p_off_step_rate prog P hM hak' hbox hg3 j
        have htri := abs_add_le ((v (k + 1)).p j - (v k).p j) ((v k).p j - (v a).p j)
        have htri' : |(v (k + 1)).p j - (v a).p j| ≤
            |(v (k + 1)).p j - (v k).p j| + |(v k).p j - (v a).p j| := by simpa using htri
        rw [ht_step, mul_add]; linarith [ihp j]

/-- Quadrant 1 (`[kStart n, k12 n]`): `z` copies `x`; `x, q, p` stay frozen. -/
lemma quadrant1_sim {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hinv : CycleInv prog P x0 cfg0 n) :
    let v := simSeq prog P x0
    let cfg := (rmStep prog)^[n] cfg0
    let omS := P.om (P.kStart n)
    (∀ k, P.kStart n ≤ k → k ≤ P.k12 n →
      CoarseBox (v k) ∧
      (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ 1 / 20 + omS / 2000) ∧
      (∀ j, |(v k).p j - (v (P.kStart n)).p j| ≤ omS / 2000)) ∧
    (∀ i, 0 < (v (P.k12 n)).x i ∧
      |Real.log ((v (P.k12 n)).x i) - Real.log ((v (P.kStart n)).x i)| ≤ omS / 2000) ∧
    (∀ i, |(v (P.k12 n)).z i - zeroBit (cfg.2 i)| ≤ 1 / 10) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set a := P.kStart n
  set b := P.k12 n
  set omS := P.om a
  set rate := omS ^ 2 / 10 ^ 9
  have hord := P.cycle_checkpoints_ordered n
  have hab : a ≤ b := hord.1
  have hb_end : b ≤ P.kStart (n + 1) := hord.2.1.trans (hord.2.2.1.trans hord.2.2.2)
  have ⟨opS, olS⟩ := P.om_pos_le a
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time le_rfl hab hb_end
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hx0_approx : ∀ i, |(v a).x i - zeroBit (cfg.2 i)| ≤ 1 / 20 ∧ (v a).x i ≤ 6 / 5 := fun i =>
    x_zeroBit_approx (hinv.1 i).1 ((hinv.1 i).2.trans (by linarith))
  have hind := quadrant1_ind prog P hM x0 cfg0 n hinv
  change ∀ k, a ≤ k → k ≤ b →
      (∀ i, 0 < (v k).x i ∧ |Real.log ((v k).x i) - Real.log ((v a).x i)| ≤ rate * (P.t k - P.t a)) ∧
      (∀ i, |(v k).z i| ≤ 3 / 2 + rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).q j - (v a).q j| ≤ rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).p j - (v a).p j| ≤ rate * (P.t k - P.t a)) at hind
  -- Extract CoarseBox and drift bounds on [a, b]
  have hbox_all : ∀ k, a ≤ k → k ≤ b →
      CoarseBox (v k) ∧
      (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ 1 / 20 + omS / 2000) ∧
      (∀ j, |(v k).p j - (v a).p j| ≤ omS / 2000) := by
    intro k hak hkb
    have ⟨ihx, ihz, ihq, ihp⟩ := hind k hak hkb
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hkb) _)
        (by positivity)).trans hrt_max
    refine ⟨⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => ?_, fun j => ?_⟩, fun j => ?_, fun j => ?_⟩
    · have hxd := x_diff_of_log_diff (ihx i).1 (hinv.1 i).1 (by linarith [(hx0_approx i).2])
        (by linarith) ((ihx i).2.trans htm_le)
      linarith [(abs_le.mp hxd).2, (hx0_approx i).2]
    · linarith [ihz i]
    · have hq0 : |(v a).q j| ≤ 21 / 20 := by
        have hoh : |oneHot cfg.1 j| ≤ 1 := by unfold oneHot; split_ifs <;> norm_num
        have := abs_sub_abs_le_abs_sub ((v a).q j) (oneHot cfg.1 j)
        linarith [hinv.2.2.1 j]
      have := abs_sub_abs_le_abs_sub ((v k).q j) ((v a).q j)
      linarith [ihq j]
    · have := abs_sub_abs_le_abs_sub ((v k).p j) ((v a).p j)
      linarith [ihp j, hinv.2.2.2.1 j]
    · have htri := abs_add_le ((v k).q j - (v a).q j) ((v a).q j - oneHot cfg.1 j)
      have htri' : |(v k).q j - oneHot cfg.1 j| ≤
          |(v k).q j - (v a).q j| + |(v a).q j - oneHot cfg.1 j| := by simpa using htri
      linarith [ihq j, hinv.2.2.1 j]
    · exact (ihp j).trans htm_le
  -- Now prove z contraction across core [-π/8, π/8] + tail to k12 n
  have hz_end : ∀ i, |(v b).z i - zeroBit (cfg.2 i)| ≤ 1 / 10 := by
    intro i
    let φ1 := -Real.pi / 8 + 2 * Real.pi * (n : ℝ)
    let φ2 := Real.pi / 8 + 2 * Real.pi * (n : ℝ)
    set kc1 := P.idxAt φ1
    set kc2 := P.idxAt φ2
    have hpi := Real.pi_pos
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hth0 : P.th 0 < -Real.pi / 6 := theta0_bounds.2
    have ha_kc1 : a ≤ kc1 := P.idxAt_mono (by dsimp only [φ1]; linarith)
    have hkc1_kc2 : kc1 ≤ kc2 := P.idxAt_mono (by dsimp only [φ1, φ2]; linarith)
    have hkc2_b : kc2 ≤ b := P.idxAt_mono (by dsimp only [φ2]; linarith)
    have hstep_e : ∀ k, a ≤ k → k < b →
        0 ≤ P.h k * P.g1 k ∧ P.h k * P.g1 k ≤ 1 ∧
        |(v (k + 1)).z i - (v a).x i| ≤
          (1 - P.h k * P.g1 k) * |(v k).z i - (v a).x i| +
          P.h k * P.g1 k * (omS / 500) + rate * P.h k := by
      intro k hak hk_lt
      have hbox := (hbox_all k hak (le_of_lt hk_lt)).1
      have ⟨ihx, _, _, _⟩ := hind k hak (le_of_lt hk_lt)
      have ⟨hg2, _, _⟩ := P.q1_off_gates n k hak hk_lt
      have ⟨hg1p, hg1lt⟩ := gateSeq_unit_interval (a := 1) (b := 0)
        P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g10_mem k
      have ⟨hg2p, _⟩ := gateSeq_unit_interval (a := 0) (b := 1)
        P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
      have ⟨hp, hl⟩ := P.h_pos_le k
      have ⟨op, _⟩ := P.om_pos_le k
      have hα0 : 0 ≤ P.h k * P.g1 k := by positivity
      have hα1 : P.h k * P.g1 k ≤ 1 := by
        have : P.h k * P.g1 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg1lt) (le_of_lt hg1p) (le_of_lt P.h0_pos)
        linarith [P.h0_le]
      refine ⟨hα0, hα1, ?_⟩
      have htr := linear_track_step_bound (u := (v k).z i) (target := (v k).x i) (T := (v a).x i)
        (err := P.h k * (P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1))) hα0 hα1
      have hzeq : (v (k + 1)).z i =
          (v k).z i + P.h k * P.g1 k * ((v k).x i - (v k).z i) +
          P.h k * (P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)) := by
        simp only [v, simSeq, simVarsStep]; ring
      rw [hzeq]
      have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
          (by positivity)).trans hrt_max
      have hx_diff : |(v k).x i - (v a).x i| ≤ omS / 500 := by
        have hxd := x_diff_of_log_diff (ihx i).1 (hinv.1 i).1 (by linarith [(hx0_approx i).2])
          (by linarith) ((ihx i).2.trans htm_le)
        linarith
      have herr : |P.h k * (P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1))| ≤
          rate * P.h k := by
        rw [abs_mul, abs_of_pos hp, show P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1) =
          P.g2 k * ((v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)) by ring,
          abs_mul, abs_of_pos hg2p]
        have hg2' : P.g2 k ≤ 80000 * omS ^ 3 :=
          hg2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone hak) 3) (by norm_num))
        have hbi := bistable_poly_bound (hbox.2.1 i)
        have hprod : P.g2 k * |(v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)| ≤ rate := by
          calc P.g2 k * |(v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1)|
              ≤ (80000 * omS ^ 3) * 30 := mul_le_mul hg2' hbi (abs_nonneg _) (by positivity)
            _ = (2400000 * omS) * omS ^ 2 := by ring
            _ ≤ (1 / 10 ^ 9) * omS ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
            _ = rate := by simp [rate]; ring
        exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
      have hmul : P.h k * P.g1 k * |(v k).x i - (v a).x i| ≤ P.h k * P.g1 k * (omS / 500) :=
        mul_le_mul_of_nonneg_left hx_diff hα0
      linarith
    -- Contraction on core [kc1, kc2]
    have hcore := weighted_track_contract (P := P) (α := fun k => P.h k * P.g1 k)
      (e := fun k => |(v k).z i - (v a).x i|) (δ := omS / 500) (B := rate)
      (by positivity) (by positivity) hkc1_kc2 (fun k _ _ => abs_nonneg _) (by
        intro k hk1 hk2
        have hst := hstep_e k (ha_kc1.trans hk1) (lt_of_lt_of_le hk2 hkc2_b)
        have hg1_half : 1 / 2 ≤ P.g1 k := by
          apply (P.core_gate_half n k).1
          have h1 := P.idxAt_ge φ1
          have h2 := P.th_mono hk1
          have h3 := P.idxAt_lt_of_lt hk2
          dsimp only [φ1, φ2] at h1 h3
          constructor <;> linarith
        have ⟨hp, _⟩ := P.h_pos_le k
        exact ⟨mul_le_mul_of_nonneg_right hg1_half (le_of_lt hp) |>.trans_eq (mul_comm _ _),
          hst.2.1, hst.2.2⟩)
    -- Core time bound
    have hth_kc1 : P.th a ≤ φ1 := by
      have h1 := P.idxAt_le (φ := P.th 0 + 2 * Real.pi * (n : ℝ)) (by
        have : (0 : ℝ) ≤ 2 * Real.pi * n := by positivity
        linarith)
      have hsm : 2 * P.h0 * P.om0 ≤ 1 / 10 := by
        have := P.h0_le; have := P.om0_le; have := P.h0_pos; have := P.om0_pos; nlinarith
      dsimp only [φ1]; linarith
    have hcore_t := core_time_ge P n (φ₂ := φ2) hth_kc1 (by dsimp only [φ1, φ2]; linarith)
    have hexp_core : Real.exp (-(1 / 2) * (P.t kc2 - P.t kc1)) ≤ omS / 1000 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcore_t (by norm_num))).trans
        (exp_neg_core_small (c := 1 / 2) (by norm_num) opS (by linarith))
    have hkc1_bound : |(v kc1).z i - (v a).x i| ≤ 4 := by
      have hbox := (hbox_all kc1 ha_kc1 (hkc1_kc2.trans hkc2_b)).1
      have := (hx0_approx i).2
      have hxp := (hinv.1 i).1
      exact (abs_sub ..).trans (by rw [abs_of_pos hxp]; linarith [hbox.2.1 i])
    have hkc2_err : |(v kc2).z i - (v a).x i| ≤ omS / 100 := by
      have hmul : |(v kc1).z i - (v a).x i| * Real.exp (-(1 / 2) * (P.t kc2 - P.t kc1)) ≤
          4 * (omS / 1000) :=
        mul_le_mul hkc1_bound hexp_core (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hrate_le : 2 * rate ≤ omS / 1000 := by
        have h1 : 2 * (omS / 10 ^ 9) ≤ 1 / 1000 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt opS)
        simp only [rate]; linarith
      linarith
    -- Tail [kc2, b]
    have htail := weighted_track_bound (P := P) (α := fun k => P.h k * P.g1 k)
      (e := fun k => |(v k).z i - (v a).x i|) (δ := omS / 500) (B := rate)
      (by positivity) hkc2_b
      (fun k hk1 hk2 => hstep_e k (ha_kc1.trans (hkc1_kc2.trans hk1)) hk2)
      b hkc2_b le_rfl
    have htail_t : rate * (P.t b - P.t kc2) ≤ omS / 2000 :=
      off_rate_mul_time (ha_kc1.trans hkc1_kc2) hkc2_b hb_end
    have hb_err : |(v b).z i - (v a).x i| ≤ omS / 50 := by
      have hmax : max |(v kc2).z i - (v a).x i| (omS / 500) ≤ omS / 100 :=
        max_le hkc2_err (by linarith)
      linarith
    have htri := abs_add_le ((v b).z i - (v a).x i) ((v a).x i - zeroBit (cfg.2 i))
    have htri' : |(v b).z i - zeroBit (cfg.2 i)| ≤
        |(v b).z i - (v a).x i| + |(v a).x i - zeroBit (cfg.2 i)| := by simpa using htri
    linarith [(hx0_approx i).1]
  exact ⟨hbox_all, fun i => ⟨(hind b hab le_rfl).1 i |>.1,
    ((hind b hab le_rfl).1 i |>.2).trans hrt_max⟩, hz_end⟩

/-- Helper: `exp (1/2) ≤ 2`, useful to turn `log x ≤ 1/2` into `x ≤ 2`. -/
lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hln : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc Real.exp (1 / 2 : ℝ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hln
    _ = 2 := Real.exp_log (by norm_num)

/-- Inductive invariants on Quadrant 2 (`[k12 n, k23 n]`). -/
lemma quadrant2_ind {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hinv : CycleInv prog P x0 cfg0 n)
    (hq1_q : ∀ j, |(simSeq prog P x0 (P.k12 n)).q j - oneHot ((rmStep prog)^[n] cfg0).1 j| ≤
      1 / 20 + P.om (P.kStart n) / 2000)
    (hq1_p : ∀ j, |(simSeq prog P x0 (P.k12 n)).p j - (simSeq prog P x0 (P.kStart n)).p j| ≤
      P.om (P.kStart n) / 2000)
    (hq1_x : ∀ i, 0 < (simSeq prog P x0 (P.k12 n)).x i ∧
      |Real.log ((simSeq prog P x0 (P.k12 n)).x i) - Real.log ((simSeq prog P x0 (P.kStart n)).x i)| ≤
        P.om (P.kStart n) / 2000)
    (hq1_z : ∀ i, |(simSeq prog P x0 (P.k12 n)).z i - zeroBit (((rmStep prog)^[n] cfg0).2 i)| ≤ 1 / 10) :
    ∀ k, P.k12 n ≤ k → k ≤ P.k23 n →
      (∀ i, 0 < (simSeq prog P x0 k).x i ∧
        |Real.log ((simSeq prog P x0 k).x i) - Real.log ((simSeq prog P x0 (P.k12 n)).x i)| ≤
          ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k12 n))) ∧
      (∀ i, |(simSeq prog P x0 k).z i - zeroBit (((rmStep prog)^[n] cfg0).2 i)| ≤
        1 / 10 + ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k12 n))) ∧
      (∀ j, |(simSeq prog P x0 k).q j - oneHot ((rmStep prog)^[n] cfg0).1 j| ≤
        (1 / 20 + P.om (P.kStart n) / 2000) +
          ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k12 n))) ∧
      (∀ j, |(simSeq prog P x0 k).p j - (simSeq prog P x0 (P.k12 n)).p j| ≤
        ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k12 n))) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set a := P.k12 n
  set b := P.k23 n
  set omS := P.om (P.kStart n)
  set rate := omS ^ 2 / 10 ^ 9
  have hord := P.cycle_checkpoints_ordered n
  have ha_ge : P.kStart n ≤ a := hord.1
  have hab : a ≤ b := hord.2.1
  have hb_end : b ≤ P.kStart (n + 1) := hord.2.2.1.trans hord.2.2.2
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time ha_ge hab hb_end
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hx0_approx : ∀ i, |(v (P.kStart n)).x i - zeroBit (cfg.2 i)| ≤ 1 / 20 ∧
      (v (P.kStart n)).x i ≤ 6 / 5 := fun i =>
    x_zeroBit_approx (hinv.1 i).1 ((hinv.1 i).2.trans (by linarith))
  have hz_bit : ∀ i, zeroBit (cfg.2 i) = 0 ∨ zeroBit (cfg.2 i) = 1 := fun i => by
    unfold zeroBit; split_ifs <;> simp
  have hq_bit : ∀ j, oneHot cfg.1 j = 0 ∨ oneHot cfg.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  intro k hak hkb
  induction k with
  | zero =>
    have ha0' : P.k12 n = 0 := Nat.eq_zero_of_le_zero hak
    refine ⟨fun i => ⟨by simpa only [v, a, ha0'] using (hq1_x i).1, by simp [a, ha0']⟩,
      fun i => by simpa only [v, a, ha0', sub_self, mul_zero, add_zero] using hq1_z i,
      fun j => by simpa only [v, a, ha0', sub_self, mul_zero, add_zero] using hq1_q j,
      fun j => by simp [a, ha0']⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hak with heq | hlt
    · have heq' : P.k12 n = k + 1 := heq
      refine ⟨fun i => ⟨by simpa only [v, a, heq'] using (hq1_x i).1, by simp [a, heq']⟩,
        fun i => by simpa only [v, a, heq', sub_self, mul_zero, add_zero] using hq1_z i,
        fun j => by simpa only [v, a, heq', sub_self, mul_zero, add_zero] using hq1_q j,
        fun j => by simp [a, heq']⟩
    · have hak' : a ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_lt : k < b := Nat.lt_of_succ_le hkb
      have ⟨ihx, ihz, ihq, ihp⟩ := ih hak' (le_of_lt hk_lt)
      have hk_ge : P.kStart n ≤ k := ha_ge.trans hak'
      have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
          (by positivity)).trans hrt_max
      have hbox : CoarseBox (v k) := by
        refine ⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => ?_, fun j => ?_⟩
        · have htri := abs_add_le
            (Real.log ((v k).x i) - Real.log ((v a).x i))
            (Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i))
          have hlog_tot : |Real.log ((v k).x i) - Real.log ((v (P.kStart n)).x i)| ≤ omS / 1000 := by
            have h1 : |Real.log ((v k).x i) - Real.log ((v (P.kStart n)).x i)| ≤
                |Real.log ((v k).x i) - Real.log ((v a).x i)| +
                |Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i)| := by simpa using htri
            linarith [(ihx i).2, (hq1_x i).2]
          have hxd := x_diff_of_log_diff (ihx i).1 (hinv.1 i).1 (by linarith [(hx0_approx i).2])
            (by linarith) hlog_tot
          linarith [(abs_le.mp hxd).2, (hx0_approx i).2]
        · have hzb : |zeroBit (cfg.2 i)| ≤ 1 := by rcases hz_bit i with h | h <;> simp [h]
          have := abs_sub_abs_le_abs_sub ((v k).z i) (zeroBit (cfg.2 i))
          linarith [ihz i]
        · have hqb : |oneHot cfg.1 j| ≤ 1 := by rcases hq_bit j with h | h <;> simp [h]
          have := abs_sub_abs_le_abs_sub ((v k).q j) (oneHot cfg.1 j)
          linarith [ihq j]
        · have hp1 := abs_sub_abs_le_abs_sub ((v k).p j) ((v a).p j)
          have hp2 := abs_sub_abs_le_abs_sub ((v a).p j) ((v (P.kStart n)).p j)
          linarith [ihp j, hq1_p j, hinv.2.2.2.1 j]
      have ⟨hg1, hg3, hg4⟩ := P.q2_off_gates n k hak' hk_lt
      have ⟨hp, hl⟩ := P.h_pos_le k
      have ⟨op, _⟩ := P.om_pos_le k
      have ⟨hg2p, hg2lt⟩ := gateSeq_unit_interval (a := 0) (b := 1)
        P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
      have ht_step : P.t (k + 1) - P.t a = (P.t k - P.t a) + P.h k := by
        simp only [ClockParams.t, tSeq]; ring
      have hα0 : 0 ≤ P.h k * P.g2 k := by positivity
      have hα1 : P.h k * P.g2 k ≤ 1 / 4 := by
        have : P.h k * P.g2 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg2lt) (le_of_lt hg2p) (le_of_lt P.h0_pos)
        linarith [P.h0_le]
      refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
      · have ⟨hxp, _⟩ := log_x_step_bound prog P hM k hbox i
        have hxr : |Real.log ((v (k + 1)).x i) - Real.log ((v k).x i)| ≤ rate * P.h k :=
          log_x_off_step_rate prog P hM hk_ge hbox hg3 i
        refine ⟨hxp, ?_⟩
        have htri := abs_add_le
          (Real.log ((v (k + 1)).x i) - Real.log ((v k).x i))
          (Real.log ((v k).x i) - Real.log ((v a).x i))
        have htri' : |Real.log ((v (k + 1)).x i) - Real.log ((v a).x i)| ≤
            |Real.log ((v (k + 1)).x i) - Real.log ((v k).x i)| +
            |Real.log ((v k).x i) - Real.log ((v a).x i)| := by simpa using htri
        rw [ht_step, mul_add]; linarith [(ihx i).2]
      · have hbi := bistable_step_bound (u := (v k).z i) (α := P.h k * P.g2 k)
          (hz_bit i) (by linarith [ihz i]) hα0 hα1
        have hzeq : (v (k + 1)).z i - zeroBit (cfg.2 i) =
            ((v k).z i + P.h k * P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1) -
              zeroBit (cfg.2 i)) + P.h k * (P.g1 k * ((v k).x i - (v k).z i)) := by
          simp only [v, simSeq, simVarsStep]; ring
        have herr : |P.h k * (P.g1 k * ((v k).x i - (v k).z i))| ≤ rate * P.h k := by
          have ⟨hg1p, _⟩ := gateSeq_unit_interval (a := 1) (b := 0)
            P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g10_mem k
          rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hg1p]
          have hg1' : P.g1 k ≤ 80000 * omS ^ 3 :=
            hg1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone hk_ge) 3) (by norm_num))
          have hxz : |(v k).x i - (v k).z i| ≤ 4 := by
            have ⟨hx1, hx2⟩ := hbox.1 i
            exact (abs_sub ..).trans (by rw [abs_of_pos hx1]; linarith [hbox.2.1 i])
          have hprod : P.g1 k * |(v k).x i - (v k).z i| ≤ rate := by
            calc P.g1 k * |(v k).x i - (v k).z i|
                ≤ (80000 * omS ^ 3) * 4 := mul_le_mul hg1' hxz (abs_nonneg _) (by positivity)
              _ = (320000 * omS) * omS ^ 2 := by ring
              _ ≤ (1 / 10 ^ 9) * omS ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
              _ = rate := by simp [rate]; ring
          exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
        have htri := (abs_add_le ..).trans (add_le_add hbi herr)
        rw [← hzeq] at htri
        have h1m : (1 - P.h k * P.g2 k / 3) * |(v k).z i - zeroBit (cfg.2 i)| ≤
            |(v k).z i - zeroBit (cfg.2 i)| := by
          have hnn : 0 ≤ P.h k * P.g2 k / 3 * |(v k).z i - zeroBit (cfg.2 i)| := by positivity
          linarith
        rw [ht_step, mul_add]; linarith [ihz i]
      · have hbi := bistable_step_bound (u := (v k).q j) (α := P.h k * P.g2 k)
          (hq_bit j) (by linarith [ihq j]) hα0 hα1
        have hqeq : (v (k + 1)).q j - oneHot cfg.1 j =
            ((v k).q j + P.h k * P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1) -
              oneHot cfg.1 j) + P.h k * (P.g4 k * ((v k).p j - (v k).q j)) := by
          simp only [v, simSeq, simVarsStep]; ring
        have herr : |P.h k * (P.g4 k * ((v k).p j - (v k).q j))| ≤ rate * P.h k := by
          have ⟨hg4p, _⟩ := gateSeq_unit_interval (a := 0) (b := -1)
            P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g40_mem k
          rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hg4p]
          have hg4' : P.g4 k ≤ 80000 * omS ^ 3 :=
            hg4.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone hk_ge) 3) (by norm_num))
          have hpq : |(v k).p j - (v k).q j| ≤ 4 :=
            (abs_sub ..).trans (by linarith [hbox.2.2.2 j, hbox.2.2.1 j])
          have hprod : P.g4 k * |(v k).p j - (v k).q j| ≤ rate := by
            calc P.g4 k * |(v k).p j - (v k).q j|
                ≤ (80000 * omS ^ 3) * 4 := mul_le_mul hg4' hpq (abs_nonneg _) (by positivity)
              _ = (320000 * omS) * omS ^ 2 := by ring
              _ ≤ (1 / 10 ^ 9) * omS ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
              _ = rate := by simp [rate]; ring
          exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
        have htri := (abs_add_le ..).trans (add_le_add hbi herr)
        rw [← hqeq] at htri
        have h1m : (1 - P.h k * P.g2 k / 3) * |(v k).q j - oneHot cfg.1 j| ≤
            |(v k).q j - oneHot cfg.1 j| := by
          have hnn : 0 ≤ P.h k * P.g2 k / 3 * |(v k).q j - oneHot cfg.1 j| := by positivity
          linarith
        rw [ht_step, mul_add]; linarith [ihq j]
      · have hpr : |(v (k + 1)).p j - (v k).p j| ≤ rate * P.h k :=
          p_off_step_rate prog P hM hk_ge hbox hg3 j
        have htri := abs_add_le ((v (k + 1)).p j - (v k).p j) ((v k).p j - (v a).p j)
        have htri' : |(v (k + 1)).p j - (v a).p j| ≤
            |(v (k + 1)).p j - (v k).p j| + |(v k).p j - (v a).p j| := by simpa using htri
        rw [ht_step, mul_add]; linarith [ihp j]

/-- Shared bistable contraction lemma on Quadrant 2 (`[k12 n, k23 n]`). -/
lemma quadrant2_snap {m : ℕ} (P : ClockParams) (hM : MachOk m P) (n : ℕ) (e : ℕ → ℝ)
    (he_nn : ∀ k, P.k12 n ≤ k → k ≤ P.k23 n → 0 ≤ e k)
    (he_init : e (P.idxAt (3 * Real.pi / 8 + 2 * Real.pi * (n : ℝ))) ≤ 1 / 5)
    (hstep : ∀ k, P.k12 n ≤ k → k < P.k23 n →
      e (k + 1) ≤ (1 - P.h k * P.g2 k / 3) * e k + ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * P.h k) :
    e (P.k23 n) ≤ P.om (P.kStart n) := by
  set a := P.k12 n
  set b := P.k23 n
  set omS := P.om (P.kStart n)
  set rate := omS ^ 2 / 10 ^ 9
  have hord := P.cycle_checkpoints_ordered n
  have ha_ge : P.kStart n ≤ a := hord.1
  have hb_end : b ≤ P.kStart (n + 1) := hord.2.2.1.trans hord.2.2.2
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  let φ1 := 3 * Real.pi / 8 + 2 * Real.pi * (n : ℝ)
  let φ2 := 5 * Real.pi / 8 + 2 * Real.pi * (n : ℝ)
  set kc1 := P.idxAt φ1
  set kc2 := P.idxAt φ2
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have ha_kc1 : a ≤ kc1 := P.idxAt_mono (by dsimp only [φ1]; linarith)
  have hkc1_kc2 : kc1 ≤ kc2 := P.idxAt_mono (by dsimp only [φ1, φ2]; linarith)
  have hkc2_b : kc2 ≤ b := P.idxAt_mono (by dsimp only [φ2]; linarith)
  have hth_kc1 : P.th (P.kStart n) ≤ φ1 := by
    have h1 := P.idxAt_le (φ := P.th 0 + 2 * Real.pi * (n : ℝ)) (by
      have : (0 : ℝ) ≤ 2 * Real.pi * n := by positivity
      linarith)
    have h2 : P.th 0 < -Real.pi / 6 := theta0_bounds.2
    have hsm : 2 * P.h0 * P.om0 ≤ 1 / 10 := by
      have := P.h0_le; have := P.om0_le; have := P.h0_pos; have := P.om0_pos; nlinarith
    dsimp only [φ1]; linarith
  have hcore_t := core_time_ge P n (φ₂ := φ2) hth_kc1 (by dsimp only [φ1, φ2]; linarith)
  have hexp_core : Real.exp (-(1 / 6) * (P.t kc2 - P.t kc1)) ≤ omS / 1000 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcore_t (by norm_num))).trans
      (exp_neg_core_small (c := 1 / 6) le_rfl opS (by linarith))
  have htail_t : rate * (P.t b - P.t kc2) ≤ omS / 2000 :=
    off_rate_mul_time (ha_ge.trans (ha_kc1.trans hkc1_kc2)) hkc2_b hb_end
  have hcb := (contraction_bound (h0 := P.h0) (c := 1 / 6) (B := rate) (e := e)
    P.h0_pos (by linarith [P.h0_le]) (by norm_num) (by positivity) (by linarith [P.h0_le]) hkc1_kc2
    (fun k hk1 hk2 => he_nn k (ha_kc1.trans hk1) (hk2.trans hkc2_b)) (by
      intro k hk1 hk2
      have hst := hstep k (ha_kc1.trans hk1) (lt_of_lt_of_le hk2 hkc2_b)
      have hg2_half : 1 / 2 ≤ P.g2 k := by
        apply (P.core_gate_half n k).2.1
        have h1 := P.idxAt_ge φ1
        have h2 := P.th_mono hk1
        have h3 := P.idxAt_lt_of_lt hk2
        dsimp only [φ1, φ2] at h1 h3
        constructor <;> linarith
      have ⟨hp, _⟩ := P.h_pos_le k
      have hle : (1 - P.h k * P.g2 k / 3) ≤ 1 - (1 / 6) * P.h k := by
        have := mul_le_mul_of_nonneg_left hg2_half (le_of_lt hp)
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_right hle
        (he_nn k (ha_kc1.trans hk1) ((le_of_lt hk2).trans hkc2_b))
      linarith)).2
  have hkc2_err : e kc2 ≤ omS / 100 := by
    have hmul : e kc1 * Real.exp (-(1 / 6) * (P.t kc2 - P.t kc1)) ≤ (1 / 5) * (omS / 1000) :=
      mul_le_mul he_init hexp_core (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hdiv : rate / (1 / 6 : ℝ) ≤ omS / 1000 := by
      have h1 : 6 * (omS / 10 ^ 9) ≤ 1 / 1000 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt opS)
      simp only [rate]; linarith
    linarith
  have htail := drift_bound (h0 := P.h0) (B := rate) (e := e) hkc2_b (by
    intro k hk1 hk2
    have hst := hstep k (ha_kc1.trans (hkc1_kc2.trans hk1)) hk2
    have ⟨hp, _⟩ := P.h_pos_le k
    have ⟨hg2p, _⟩ := gateSeq_unit_interval (a := 0) (b := 1)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
    have hnn : 0 ≤ P.h k * P.g2 k / 3 * e k :=
      mul_nonneg (by positivity) (he_nn k (ha_kc1.trans (hkc1_kc2.trans hk1)) (le_of_lt hk2))
    linarith) b hkc2_b le_rfl
  linarith

/-- Quadrant 2 (`[k12 n, k23 n]`): bistable sharpening of `z` and `q`; `x, p` stay frozen. -/
lemma quadrant2_sim {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hinv : CycleInv prog P x0 cfg0 n)
    (hq1_q : ∀ j, |(simSeq prog P x0 (P.k12 n)).q j - oneHot ((rmStep prog)^[n] cfg0).1 j| ≤
      1 / 20 + P.om (P.kStart n) / 2000)
    (hq1_p : ∀ j, |(simSeq prog P x0 (P.k12 n)).p j - (simSeq prog P x0 (P.kStart n)).p j| ≤
      P.om (P.kStart n) / 2000)
    (hq1_x : ∀ i, 0 < (simSeq prog P x0 (P.k12 n)).x i ∧
      |Real.log ((simSeq prog P x0 (P.k12 n)).x i) - Real.log ((simSeq prog P x0 (P.kStart n)).x i)| ≤
        P.om (P.kStart n) / 2000)
    (hq1_z : ∀ i, |(simSeq prog P x0 (P.k12 n)).z i - zeroBit (((rmStep prog)^[n] cfg0).2 i)| ≤ 1 / 10) :
    let v := simSeq prog P x0
    let cfg := (rmStep prog)^[n] cfg0
    let omS := P.om (P.kStart n)
    (∀ k, P.k12 n ≤ k → k ≤ P.k23 n →
      CoarseBox (v k) ∧
      (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ 1 / 15) ∧
      (∀ j, |(v k).p j - (v (P.kStart n)).p j| ≤ omS / 1000)) ∧
    (∀ i, 0 < (v (P.k23 n)).x i ∧
      |Real.log ((v (P.k23 n)).x i) - Real.log ((v (P.kStart n)).x i)| ≤ omS / 1000) ∧
    (∀ i, |(v (P.k23 n)).z i - zeroBit (cfg.2 i)| ≤ omS) ∧
    (∀ j, |(v (P.k23 n)).q j - oneHot cfg.1 j| ≤ omS) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set a := P.k12 n
  set b := P.k23 n
  set omS := P.om (P.kStart n)
  set rate := omS ^ 2 / 10 ^ 9
  have hord := P.cycle_checkpoints_ordered n
  have ha_ge : P.kStart n ≤ a := hord.1
  have hab : a ≤ b := hord.2.1
  have hb_end : b ≤ P.kStart (n + 1) := hord.2.2.1.trans hord.2.2.2
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time ha_ge hab hb_end
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hx0_approx : ∀ i, |(v (P.kStart n)).x i - zeroBit (cfg.2 i)| ≤ 1 / 20 ∧
      (v (P.kStart n)).x i ≤ 6 / 5 := fun i =>
    x_zeroBit_approx (hinv.1 i).1 ((hinv.1 i).2.trans (by linarith))
  have hz_bit : ∀ i, zeroBit (cfg.2 i) = 0 ∨ zeroBit (cfg.2 i) = 1 := fun i => by
    unfold zeroBit; split_ifs <;> simp
  have hq_bit : ∀ j, oneHot cfg.1 j = 0 ∨ oneHot cfg.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hind := quadrant2_ind prog P hM x0 cfg0 n hinv hq1_q hq1_p hq1_x hq1_z
  change ∀ k, a ≤ k → k ≤ b →
      (∀ i, 0 < (v k).x i ∧ |Real.log ((v k).x i) - Real.log ((v a).x i)| ≤ rate * (P.t k - P.t a)) ∧
      (∀ i, |(v k).z i - zeroBit (cfg.2 i)| ≤ 1 / 10 + rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ (1 / 20 + omS / 2000) + rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).p j - (v a).p j| ≤ rate * (P.t k - P.t a)) at hind
  have hbox_all : ∀ k, a ≤ k → k ≤ b →
      CoarseBox (v k) ∧
      (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ 1 / 15) ∧
      (∀ j, |(v k).p j - (v (P.kStart n)).p j| ≤ omS / 1000) := by
    intro k hak hkb
    have ⟨ihx, ihz, ihq, ihp⟩ := hind k hak hkb
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hkb) _)
        (by positivity)).trans hrt_max
    refine ⟨⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => ?_, fun j => ?_⟩,
      fun j => by linarith [ihq j], fun j => ?_⟩
    · have htri := abs_add_le
        (Real.log ((v k).x i) - Real.log ((v a).x i))
        (Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i))
      have hlog_tot : |Real.log ((v k).x i) - Real.log ((v (P.kStart n)).x i)| ≤ omS / 1000 := by
        have h1 : |Real.log ((v k).x i) - Real.log ((v (P.kStart n)).x i)| ≤
            |Real.log ((v k).x i) - Real.log ((v a).x i)| +
            |Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i)| := by simpa using htri
        linarith [(ihx i).2, (hq1_x i).2]
      have hxd := x_diff_of_log_diff (ihx i).1 (hinv.1 i).1 (by linarith [(hx0_approx i).2])
        (by linarith) hlog_tot
      linarith [(abs_le.mp hxd).2, (hx0_approx i).2]
    · have hzb : |zeroBit (cfg.2 i)| ≤ 1 := by rcases hz_bit i with h | h <;> simp [h]
      have := abs_sub_abs_le_abs_sub ((v k).z i) (zeroBit (cfg.2 i))
      linarith [ihz i]
    · have hqb : |oneHot cfg.1 j| ≤ 1 := by rcases hq_bit j with h | h <;> simp [h]
      have := abs_sub_abs_le_abs_sub ((v k).q j) (oneHot cfg.1 j)
      linarith [ihq j]
    · have hp1 := abs_sub_abs_le_abs_sub ((v k).p j) ((v a).p j)
      have hp2 := abs_sub_abs_le_abs_sub ((v a).p j) ((v (P.kStart n)).p j)
      linarith [ihp j, hq1_p j, hinv.2.2.2.1 j]
    · have htri := abs_add_le ((v k).p j - (v a).p j) ((v a).p j - (v (P.kStart n)).p j)
      have htri' : |(v k).p j - (v (P.kStart n)).p j| ≤
          |(v k).p j - (v a).p j| + |(v a).p j - (v (P.kStart n)).p j| := by simpa using htri
      linarith [ihp j, hq1_p j]
  have hpi := Real.pi_pos
  set kc1 := P.idxAt (3 * Real.pi / 8 + 2 * Real.pi * (n : ℝ))
  have ha_kc1 : a ≤ kc1 := P.idxAt_mono (by linarith)
  have hkc1_b : kc1 ≤ b := P.idxAt_mono (by linarith)
  have htm_kc1 : rate * (P.t kc1 - P.t a) ≤ omS / 2000 :=
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hkc1_b) _)
      (by positivity)).trans hrt_max
  refine ⟨hbox_all, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · have ⟨hxp, hxd⟩ := (hind b hab le_rfl).1 i
    have htri := abs_add_le
      (Real.log ((v b).x i) - Real.log ((v a).x i))
      (Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i))
    have htri' : |Real.log ((v b).x i) - Real.log ((v (P.kStart n)).x i)| ≤
        |Real.log ((v b).x i) - Real.log ((v a).x i)| +
        |Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i)| := by simpa using htri
    exact ⟨hxp, by linarith [(hq1_x i).2]⟩
  · refine quadrant2_snap P hM n (fun k => |(v k).z i - zeroBit (cfg.2 i)|)
      (fun _ _ _ => abs_nonneg _) (by linarith [(hind kc1 ha_kc1 hkc1_b).2.1 i]) ?_
    intro k hak hk_lt
    have hbox := (hbox_all k hak (le_of_lt hk_lt)).1
    have ⟨_, ihz, _, _⟩ := hind k hak (le_of_lt hk_lt)
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
        (by positivity)).trans hrt_max
    have ⟨hg1, _, _⟩ := P.q2_off_gates n k hak hk_lt
    have ⟨hp, hl⟩ := P.h_pos_le k
    have ⟨op, _⟩ := P.om_pos_le k
    have ⟨hg1p, _⟩ := gateSeq_unit_interval (a := 1) (b := 0)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g10_mem k
    have ⟨hg2p, hg2lt⟩ := gateSeq_unit_interval (a := 0) (b := 1)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
    have hα1 : P.h k * P.g2 k ≤ 1 / 4 := by
      have : P.h k * P.g2 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg2lt) (le_of_lt hg2p) (le_of_lt P.h0_pos)
      linarith [P.h0_le]
    have hbi := bistable_step_bound (u := (v k).z i) (α := P.h k * P.g2 k)
      (hz_bit i) (by linarith [ihz i]) (by positivity) hα1
    have hzeq : (v (k + 1)).z i - zeroBit (cfg.2 i) =
        ((v k).z i + P.h k * P.g2 k * (v k).z i * (1 - (v k).z i) * (2 * (v k).z i - 1) -
          zeroBit (cfg.2 i)) + P.h k * (P.g1 k * ((v k).x i - (v k).z i)) := by
      simp only [v, simSeq, simVarsStep]; ring
    have herr : |P.h k * (P.g1 k * ((v k).x i - (v k).z i))| ≤ rate * P.h k := by
      rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hg1p]
      have hg1' : P.g1 k ≤ 80000 * omS ^ 3 :=
        hg1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone (ha_ge.trans hak)) 3) (by norm_num))
      have hxz : |(v k).x i - (v k).z i| ≤ 4 := by
        have ⟨hx1, hx2⟩ := hbox.1 i
        exact (abs_sub ..).trans (by rw [abs_of_pos hx1]; linarith [hbox.2.1 i])
      have hprod : P.g1 k * |(v k).x i - (v k).z i| ≤ rate := by
        calc P.g1 k * |(v k).x i - (v k).z i|
            ≤ (80000 * omS ^ 3) * 4 := mul_le_mul hg1' hxz (abs_nonneg _) (by positivity)
          _ = (320000 * omS) * omS ^ 2 := by ring
          _ ≤ (1 / 10 ^ 9) * omS ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
          _ = rate := by simp [rate]; ring
      exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
    rw [hzeq]; exact (abs_add_le ..).trans (add_le_add hbi herr)
  · refine quadrant2_snap P hM n (fun k => |(v k).q j - oneHot cfg.1 j|)
      (fun _ _ _ => abs_nonneg _) (by linarith [(hind kc1 ha_kc1 hkc1_b).2.2.1 j]) ?_
    intro k hak hk_lt
    have hbox := (hbox_all k hak (le_of_lt hk_lt)).1
    have ⟨_, _, ihq, _⟩ := hind k hak (le_of_lt hk_lt)
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
        (by positivity)).trans hrt_max
    have ⟨_, _, hg4⟩ := P.q2_off_gates n k hak hk_lt
    have ⟨hp, hl⟩ := P.h_pos_le k
    have ⟨op, _⟩ := P.om_pos_le k
    have ⟨hg4p, _⟩ := gateSeq_unit_interval (a := 0) (b := -1)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g40_mem k
    have ⟨hg2p, hg2lt⟩ := gateSeq_unit_interval (a := 0) (b := 1)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
    have hα1 : P.h k * P.g2 k ≤ 1 / 4 := by
      have : P.h k * P.g2 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg2lt) (le_of_lt hg2p) (le_of_lt P.h0_pos)
      linarith [P.h0_le]
    have hbi := bistable_step_bound (u := (v k).q j) (α := P.h k * P.g2 k)
      (hq_bit j) (by linarith [ihq j]) (by positivity) hα1
    have hqeq : (v (k + 1)).q j - oneHot cfg.1 j =
        ((v k).q j + P.h k * P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1) -
          oneHot cfg.1 j) + P.h k * (P.g4 k * ((v k).p j - (v k).q j)) := by
      simp only [v, simSeq, simVarsStep]; ring
    have herr : |P.h k * (P.g4 k * ((v k).p j - (v k).q j))| ≤ rate * P.h k := by
      rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hg4p]
      have hg4' : P.g4 k ≤ 80000 * omS ^ 3 :=
        hg4.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone (ha_ge.trans hak)) 3) (by norm_num))
      have hpq : |(v k).p j - (v k).q j| ≤ 4 :=
        (abs_sub ..).trans (by linarith [hbox.2.2.2 j, hbox.2.2.1 j])
      have hprod : P.g4 k * |(v k).p j - (v k).q j| ≤ rate := by
        calc P.g4 k * |(v k).p j - (v k).q j|
            ≤ (80000 * omS ^ 3) * 4 := mul_le_mul hg4' hpq (abs_nonneg _) (by positivity)
          _ = (320000 * omS) * omS ^ 2 := by ring
          _ ≤ (1 / 10 ^ 9) * omS ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
          _ = rate := by simp [rate]; ring
      exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
    rw [hqeq]; exact (abs_add_le ..).trans (add_le_add hbi herr)

/-- On Quadrant 3, `-c k ≥ 0`. -/
lemma q3_neg_c_nonneg (P : ClockParams) (n k : ℕ)
    (hk1 : P.k23 n ≤ k) (hk2 : k < P.k34 n) : 0 ≤ -P.c k := by
  set ψ := P.th k - 2 * Real.pi * (n : ℝ)
  have hψ_lo : 3 * Real.pi / 4 ≤ ψ := by
    have h1 := P.idxAt_ge (3 * Real.pi / 4 + 2 * Real.pi * (n : ℝ))
    have h2 := P.th_mono hk1
    linarith
  have hψ_hi : ψ < 5 * Real.pi / 4 := by
    have h1 := P.idxAt_lt_of_lt hk2
    linarith
  have hc_pol := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
  have hshift := (ClockParams.trig_cos_sin_shift ψ n).1
  have hc_eq : P.c k = Real.sqrt (P.r2 k) * Real.cos ψ := by
    change cSeq P.h0 P.om0 k = _
    rw [hc_pol, show thetaSeq P.h0 P.om0 k = ψ + 2 * Real.pi * n by ring, hshift]
  have hcos_np : 0 ≤ -Real.cos ψ := by
    have h1 : -Real.cos ψ = Real.cos (ψ - Real.pi) := by
      have := Real.cos_sub_pi ψ; linarith
    rw [h1]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hc_eq, show -(Real.sqrt (P.r2 k) * Real.cos ψ) = Real.sqrt (P.r2 k) * (-Real.cos ψ) by ring]
  exact mul_nonneg (Real.sqrt_nonneg _) hcos_np

/-- Inductive invariants on Quadrant 3 (`[k23 n, k34 n]`). -/
lemma quadrant3_ind {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hinv : CycleInv prog P x0 cfg0 n)
    (hq2_x : ∀ i, 0 < (simSeq prog P x0 (P.k23 n)).x i ∧
      |Real.log ((simSeq prog P x0 (P.k23 n)).x i) - Real.log ((simSeq prog P x0 (P.kStart n)).x i)| ≤
        P.om (P.kStart n) / 1000)
    (hq2_z : ∀ i, |(simSeq prog P x0 (P.k23 n)).z i - zeroBit (((rmStep prog)^[n] cfg0).2 i)| ≤
      P.om (P.kStart n))
    (hq2_q : ∀ j, |(simSeq prog P x0 (P.k23 n)).q j - oneHot ((rmStep prog)^[n] cfg0).1 j| ≤
      P.om (P.kStart n))
    (hq2_p : ∀ j, |(simSeq prog P x0 (P.k23 n)).p j - (simSeq prog P x0 (P.kStart n)).p j| ≤
      P.om (P.kStart n) / 1000) :
    ∀ k, P.k23 n ≤ k → k ≤ P.k34 n →
      (∀ i, 0 < (simSeq prog P x0 k).x i ∧
        |Real.log ((simSeq prog P x0 k).x i) - Real.log ((simSeq prog P x0 (P.k23 n)).x i) +
          5 * rmDelta prog ((rmStep prog)^[n] cfg0) i *
            ∑ j ∈ Finset.Ico (P.k23 n) k, (-P.c j) * P.g3 j * P.om j * P.h j| ≤
          (200 * (m + 1 : ℝ) * P.om (P.kStart n) + 2 * P.om (P.kStart n)) *
            (P.th k - P.th (P.k23 n))) ∧
      (∀ i, |(simSeq prog P x0 k).z i - zeroBit (((rmStep prog)^[n] cfg0).2 i)| ≤
        P.om (P.kStart n) + ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k23 n))) ∧
      (∀ j, |(simSeq prog P x0 k).q j - oneHot ((rmStep prog)^[n] cfg0).1 j| ≤
        P.om (P.kStart n) + ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k23 n))) ∧
      (∀ j, |(simSeq prog P x0 k).p j| ≤ 3 / 2 + P.om (P.kStart n) / 1000) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set cfg' := rmStep prog cfg
  set a := P.k23 n
  set b := P.k34 n
  set omS := P.om (P.kStart n)
  set B : ℝ := (m + 1 : ℝ)
  set rate := omS ^ 2 / 10 ^ 9
  set ρ := Real.sqrt omS
  have hB1 : 1 ≤ B := by simp only [B]; exact_mod_cast Nat.succ_pos m
  have hord := P.cycle_checkpoints_ordered n
  have ha_ge : P.kStart n ≤ a := hord.1.trans hord.2.1
  have hab : a ≤ b := hord.2.2.1
  have hb_end : b ≤ P.kStart (n + 1) := hord.2.2.2
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hBom := machOk_B_mul_om hM (P.kStart n)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr opS
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt opS)
  have hρ_le : ρ ≤ 1 / 10 ^ 8 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time ha_ge hab hb_end
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hq3_int := P.q3_counter_integral n
  have hq3_width := (P.q3_width_le_three n).2
  set Sterm : ℕ → ℝ := fun k => (-P.c k) * P.g3 k * P.om k * P.h k
  have hSterm_nn : ∀ k, a ≤ k → k < b → 0 ≤ Sterm k := by
    intro k hak hk_lt
    have hnc := q3_neg_c_nonneg P n k hak hk_lt
    have ⟨hg3p, _⟩ := gateSeq_unit_interval (a := -1) (b := 0)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g30_mem k
    have ⟨op, _⟩ := P.om_pos_le k
    have ⟨hp, _⟩ := P.h_pos_le k
    simp only [Sterm]; positivity
  have hS_total : ∑ k ∈ Finset.Ico a b, Sterm k ≤ 6 / 5 + 100 * ρ := by
    linarith [(abs_le.mp hq3_int).2]
  have hpart_le : ∀ k, a ≤ k → k ≤ b →
      0 ≤ ∑ j ∈ Finset.Ico a k, Sterm j ∧
      ∑ j ∈ Finset.Ico a k, Sterm j ≤ 6 / 5 + 100 * ρ := by
    intro k hak hkb
    constructor
    · exact Finset.sum_nonneg (fun j hj => hSterm_nn j (Finset.mem_Ico.mp hj).1
        (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hkb))
    · have hsub : Finset.Ico a k ⊆ Finset.Ico a b := Finset.Ico_subset_Ico_right hkb
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ =>
        hSterm_nn j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)).trans hS_total
  have hz_bit : ∀ i, zeroBit (cfg.2 i) = 0 ∨ zeroBit (cfg.2 i) = 1 := fun i => by
    unfold zeroBit; split_ifs <;> simp
  have hq_bit : ∀ j, oneHot cfg.1 j = 0 ∨ oneHot cfg.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hq'_bit : ∀ j, oneHot cfg'.1 j = 0 ∨ oneHot cfg'.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  intro k hak hkb
  induction k with
  | zero =>
    have ha0' : P.k23 n = 0 := Nat.eq_zero_of_le_zero hak
    refine ⟨fun i => ⟨by simpa only [v, a, ha0'] using (hq2_x i).1, by simp [a, ha0']⟩,
      fun i => by simpa only [v, a, ha0', sub_self, mul_zero, add_zero] using hq2_z i,
      fun j => by simpa only [v, a, ha0', sub_self, mul_zero, add_zero] using hq2_q j, fun j => ?_⟩
    have h0 : |(v 0).p j - (v (P.kStart n)).p j| ≤ omS / 1000 := by simpa only [v, a, ha0'] using hq2_p j
    have := abs_sub_abs_le_abs_sub ((v 0).p j) ((v (P.kStart n)).p j)
    linarith [hinv.2.2.2.1 j]
  | succ k ih =>
    rcases eq_or_lt_of_le hak with heq | hlt
    · have heq' : P.k23 n = k + 1 := heq
      refine ⟨fun i => ⟨by simpa only [v, a, heq'] using (hq2_x i).1, by simp [a, heq']⟩,
        fun i => by simpa only [v, a, heq', sub_self, mul_zero, add_zero] using hq2_z i,
        fun j => by simpa only [v, a, heq', sub_self, mul_zero, add_zero] using hq2_q j, fun j => ?_⟩
      have h0 : |(v (k + 1)).p j - (v (P.kStart n)).p j| ≤ omS / 1000 := by simpa only [v, a, heq'] using hq2_p j
      have := abs_sub_abs_le_abs_sub ((v (k + 1)).p j) ((v (P.kStart n)).p j)
      linarith [hinv.2.2.2.1 j]
    · have hak' : a ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_lt : k < b := Nat.lt_of_succ_le hkb
      have ⟨ihx, ihz, ihq, ihp⟩ := ih hak' (le_of_lt hk_lt)
      have hk_ge : P.kStart n ≤ k := ha_ge.trans hak'
      have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
          (by positivity)).trans hrt_max
      have hth_le3 : P.th k - P.th a ≤ 3 :=
        (sub_le_sub_right (P.th_mono (le_of_lt hk_lt)) _).trans hq3_width
      have hbox : CoarseBox (v k) := by
        refine ⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => ?_, fun j => by linarith [ihp j]⟩
        · have ⟨hS0, hS1⟩ := hpart_le k hak' (le_of_lt hk_lt)
          have hlog_err : |Real.log ((v k).x i) - Real.log ((v a).x i) +
              5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a k, Sterm j| ≤ 1 / 100 := by
            have h1 := (ihx i).2
            have h2 : (200 * B * omS + 2 * omS) * (P.th k - P.th a) ≤ (200 * B * omS + 2 * omS) * 3 :=
              mul_le_mul_of_nonneg_left hth_le3 (by positivity)
            linarith
          have hlog_a : Real.log ((v a).x i) ≤ -6 * (cfg.2 i : ℝ) + 1 / 40 := by
            have h1 := (abs_le.mp (hq2_x i).2).2
            have h2 := (abs_le.mp (hinv.1 i).2).2
            linarith
          have hcomb : -6 * (cfg.2 i : ℝ) - 5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a k, Sterm j ≤
              500 * ρ := by
            set S := ∑ j ∈ Finset.Ico a k, Sterm j
            have hdel_le : |rmDelta prog cfg i| ≤ 1 := rmDelta_bounds prog cfg i
            have hcfg'_nn : (0 : ℝ) ≤ (cfg'.2 i : ℝ) := Nat.cast_nonneg _
            have hcfg_nn : (0 : ℝ) ≤ (cfg.2 i : ℝ) := Nat.cast_nonneg _
            have hdel_eq : rmDelta prog cfg i = (cfg'.2 i : ℝ) - (cfg.2 i : ℝ) := rfl
            by_cases hneg : rmDelta prog cfg i ≤ 0
            · have h1 : -rmDelta prog cfg i * S ≤
                  (-rmDelta prog cfg i) * (6 / 5) + (-rmDelta prog cfg i) * (100 * ρ) := by
                rw [← mul_add]; exact mul_le_mul_of_nonneg_left hS1 (by linarith only [hneg])
              have h2 : 5 * (-rmDelta prog cfg i * (6 / 5)) = 6 * ((cfg.2 i : ℝ) - (cfg'.2 i : ℝ)) := by
                rw [hdel_eq]; ring
              have h3 : -rmDelta prog cfg i ≤ 1 := by linarith only [(abs_le.mp hdel_le).1]
              have h4 : (-rmDelta prog cfg i) * (100 * ρ) ≤ 100 * ρ := by
                simpa only [one_mul] using
                  mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 100 * ρ by positivity)
              have h5 : -6 * (cfg.2 i : ℝ) - 5 * rmDelta prog cfg i * S =
                  -6 * (cfg.2 i : ℝ) + 5 * (-rmDelta prog cfg i * S) := by ring
              linarith only [h1, h2, h4, h5, hcfg'_nn]
            · have hpos : 0 ≤ rmDelta prog cfg i := le_of_lt (not_le.mp hneg)
              have hnn : 0 ≤ 5 * rmDelta prog cfg i * S := by positivity
              linarith only [hnn, hcfg_nn, hρ_pos]
          have hlog_k : Real.log ((v k).x i) ≤ 1 / 2 := by
            have h1 := (abs_le.mp hlog_err).2
            linarith
          calc (v k).x i = Real.exp (Real.log ((v k).x i)) := (Real.exp_log (ihx i).1).symm
            _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hlog_k
            _ ≤ 2 := exp_half_le_two
        · have hzb : |zeroBit (cfg.2 i)| ≤ 1 := by rcases hz_bit i with h | h <;> simp [h]
          have := abs_sub_abs_le_abs_sub ((v k).z i) (zeroBit (cfg.2 i))
          linarith [ihz i]
        · have hqb : |oneHot cfg.1 j| ≤ 1 := by rcases hq_bit j with h | h <;> simp [h]
          have := abs_sub_abs_le_abs_sub ((v k).q j) (oneHot cfg.1 j)
          linarith [ihq j]
      have ⟨hg1, hg2, hg4⟩ := P.q3_off_gates n k hak' hk_lt
      have ⟨hp, hl⟩ := P.h_pos_le k
      have ⟨op, _⟩ := P.om_pos_le k
      have ⟨hg3p, hg3lt⟩ := gateSeq_unit_interval (a := -1) (b := 0)
        P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g30_mem k
      have ht_step : P.t (k + 1) - P.t a = (P.t k - P.t a) + P.h k := by
        simp only [ClockParams.t, tSeq]; ring
      have hqz_err : (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ 2 * omS) ∧
          (∀ i, |(v k).z i - zeroBit (cfg.2 i)| ≤ 2 * omS) :=
        ⟨fun j => by linarith [ihq j], fun i => by linarith [ihz i]⟩
      refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
      · have ⟨hxp, hlog_st⟩ := log_x_step_bound prog P hM k hbox i
        refine ⟨hxp, ?_⟩
        have hact_err := actPoly_approx prog cfg (ε := 2 * omS) (by positivity) (by linarith)
          hqz_err.1 hqz_err.2 i
        have hnc := q3_neg_c_nonneg P n k hak' hk_lt
        have hc_le : -P.c k ≤ 2 := by
          have hc_pol := (csSeq_polar P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth k).1
          have h1 : |-P.c k| ≤ 2 := by
            rw [abs_neg]; change |cSeq P.h0 P.om0 k| ≤ 2
            rw [hc_pol, abs_mul, abs_of_pos (by linarith [P.sqrt_r2_bounds k |>.1])]
            have hcos := Real.abs_cos_le_one (P.th k)
            have hr2 : Real.sqrt (P.r2 k) ≤ 2 := by linarith [P.sqrt_r2_bounds k |>.2, P.h0_le]
            exact (mul_le_mul hr2 hcos (abs_nonneg _) (by norm_num)).trans (by norm_num)
          exact (abs_le.mp h1).2
        have hdth_lo := (P.th_step_bounds k).1
        have hdth_pos : 0 < P.th (k + 1) - P.th k :=
          lt_of_lt_of_le (by positivity) hdth_lo
        have hdiff_act : |5 * (actPoly prog (v k).q (v k).z i - rmDelta prog cfg i) * Sterm k| ≤
            200 * B * omS * (P.th (k + 1) - P.th k) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
            abs_of_nonneg (hSterm_nn k hak' hk_lt)]
          have hS_le : Sterm k ≤ 4 * (P.th (k + 1) - P.th k) := by
            simp only [Sterm]
            have h1 : (-P.c k) * P.g3 k ≤ 2 :=
              (mul_le_mul hc_le (le_of_lt hg3lt) (le_of_lt hg3p) (by norm_num)).trans (by norm_num)
            have h2 : P.om k * P.h k ≤ 2 * (P.th (k + 1) - P.th k) := by linarith only [hdth_lo]
            calc (-P.c k) * P.g3 k * P.om k * P.h k
                = ((-P.c k) * P.g3 k) * (P.om k * P.h k) := by ring
              _ ≤ 2 * (2 * (P.th (k + 1) - P.th k)) :=
                  mul_le_mul h1 h2 (by positivity) (by norm_num)
              _ = 4 * (P.th (k + 1) - P.th k) := by ring
          have h5a : 5 * |actPoly prog (v k).q (v k).z i - rmDelta prog cfg i| ≤ 30 * B * omS := by
            linarith only [hact_err]
          have h120 : 5 * |actPoly prog (v k).q (v k).z i - rmDelta prog cfg i| * Sterm k ≤
              120 * B * omS * (P.th (k + 1) - P.th k) :=
            (mul_le_mul h5a hS_le (hSterm_nn k hak' hk_lt) (by positivity)).trans_eq (by ring)
          have hnn_term : 0 ≤ B * omS * (P.th (k + 1) - P.th k) := by positivity
          linarith only [h120, hnn_term]
        have hh2om : (P.h k) ^ 2 * P.om k ≤ 2 * omS * (P.th (k + 1) - P.th k) := by
          have hhk : P.h k ≤ omS := by
            have h1 := machOk_h_le_om hM k
            have h2 := P.om_antitone hk_ge
            linarith only [h1, h2, op]
          have hho : P.h k * P.om k ≤ 2 * (P.th (k + 1) - P.th k) := by linarith only [hdth_lo]
          calc (P.h k) ^ 2 * P.om k = P.h k * (P.h k * P.om k) := by ring
            _ ≤ omS * (2 * (P.th (k + 1) - P.th k)) :=
                mul_le_mul hhk hho (by positivity) (le_of_lt opS)
            _ = 2 * omS * (P.th (k + 1) - P.th k) := by ring
        rw [Finset.sum_Ico_succ_top hak']
        have hdecomp : Real.log ((v (k + 1)).x i) - Real.log ((v a).x i) +
            5 * rmDelta prog cfg i * ((∑ j ∈ Finset.Ico a k, Sterm j) + Sterm k) =
            (Real.log ((v k).x i) - Real.log ((v a).x i) +
              5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a k, Sterm j) +
            ((Real.log ((v (k + 1)).x i) - Real.log ((v k).x i) -
              (-(5 * actPoly prog (v k).q (v k).z i * (-P.c k) * P.g3 k * P.om k * P.h k))) -
             5 * (actPoly prog (v k).q (v k).z i - rmDelta prog cfg i) * Sterm k) := by
          simp only [Sterm]; ring
        rw [hdecomp]
        have htri1 := abs_add_le
          (Real.log ((v k).x i) - Real.log ((v a).x i) +
            5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a k, Sterm j)
          ((Real.log ((v (k + 1)).x i) - Real.log ((v k).x i) -
            (-(5 * actPoly prog (v k).q (v k).z i * (-P.c k) * P.g3 k * P.om k * P.h k))) -
           5 * (actPoly prog (v k).q (v k).z i - rmDelta prog cfg i) * Sterm k)
        have htri2 := abs_sub
          (Real.log ((v (k + 1)).x i) - Real.log ((v k).x i) -
            (-(5 * actPoly prog (v k).q (v k).z i * (-P.c k) * P.g3 k * P.om k * P.h k)))
          (5 * (actPoly prog (v k).q (v k).z i - rmDelta prog cfg i) * Sterm k)
        have hlog_st' : |Real.log ((v (k + 1)).x i) - Real.log ((v k).x i) -
            (-(5 * actPoly prog (v k).q (v k).z i * (-P.c k) * P.g3 k * P.om k * P.h k))| ≤
            (P.h k) ^ 2 * P.om k := hlog_st
        have hth_add : (200 * B * omS + 2 * omS) * (P.th (k + 1) - P.th a) =
            (200 * B * omS + 2 * omS) * (P.th k - P.th a) +
            (200 * B * omS + 2 * omS) * (P.th (k + 1) - P.th k) := by ring
        have hth_dist : (200 * B * omS + 2 * omS) * (P.th (k + 1) - P.th k) =
            200 * B * omS * (P.th (k + 1) - P.th k) + 2 * omS * (P.th (k + 1) - P.th k) := by ring
        linarith only [htri1, htri2, hth_add, hth_dist, hlog_st', hdiff_act, hh2om, (ihx i).2]
      · have hzr : |(v (k + 1)).z i - (v k).z i| ≤ rate * P.h k :=
          z_off_step_rate prog P hM hk_ge hbox hg1 hg2 i
        have htri := abs_add_le ((v (k + 1)).z i - (v k).z i) ((v k).z i - zeroBit (cfg.2 i))
        have htri' : |(v (k + 1)).z i - zeroBit (cfg.2 i)| ≤
            |(v (k + 1)).z i - (v k).z i| + |(v k).z i - zeroBit (cfg.2 i)| := by simpa using htri
        rw [ht_step, mul_add]; linarith [ihz i]
      · have hqr : |(v (k + 1)).q j - (v k).q j| ≤ rate * P.h k :=
          q_off_step_rate prog P hM hk_ge hbox hg2 hg4 j
        have htri := abs_add_le ((v (k + 1)).q j - (v k).q j) ((v k).q j - oneHot cfg.1 j)
        have htri' : |(v (k + 1)).q j - oneHot cfg.1 j| ≤
            |(v (k + 1)).q j - (v k).q j| + |(v k).q j - oneHot cfg.1 j| := by simpa using htri
        rw [ht_step, mul_add]; linarith [ihq j]
      · have hα0 : 0 ≤ P.h k * P.g3 k := by positivity
        have hα1 : P.h k * P.g3 k ≤ 1 := by
          have : P.h k * P.g3 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg3lt) (le_of_lt hg3p) (le_of_lt P.h0_pos)
          linarith [P.h0_le]
        have htr := linear_track_step_bound (u := (v k).p j)
          (target := nextPoly prog (v k).q (v k).z j) (T := 0) (err := 0) hα0 hα1
        have hpeq : (v (k + 1)).p j =
            (v k).p j + P.h k * P.g3 k * (nextPoly prog (v k).q (v k).z j - (v k).p j) + 0 := by
          simp only [v, simSeq, simVarsStep]; ring
        rw [hpeq]
        simp only [sub_zero, abs_zero, add_zero] at htr ⊢
        have hnext_ap := nextPoly_approx prog cfg (ε := 2 * omS) (by positivity) (by linarith)
          hqz_err.1 hqz_err.2 j
        have hnext_le : |nextPoly prog (v k).q (v k).z j| ≤ 3 / 2 := by
          have hqb : |oneHot cfg'.1 j| ≤ 1 := by rcases hq'_bit j with h | h <;> simp [h]
          have := abs_sub_abs_le_abs_sub (nextPoly prog (v k).q (v k).z j) (oneHot cfg'.1 j)
          linarith
        have h1 : (1 - P.h k * P.g3 k) * |(v k).p j| ≤
            (1 - P.h k * P.g3 k) * (3 / 2 + omS / 1000) :=
          mul_le_mul_of_nonneg_left (ihp j) (by linarith)
        have h2 : P.h k * P.g3 k * |nextPoly prog (v k).q (v k).z j| ≤
            P.h k * P.g3 k * (3 / 2 + omS / 1000) :=
          mul_le_mul_of_nonneg_left (by linarith) hα0
        linarith

/-- Quadrant 3 (`[k23 n, k34 n]`): `p` latches next state, `x` updates counters, `q, z` stay frozen. -/
lemma quadrant3_sim {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hinv : CycleInv prog P x0 cfg0 n)
    (hq2_x : ∀ i, 0 < (simSeq prog P x0 (P.k23 n)).x i ∧
      |Real.log ((simSeq prog P x0 (P.k23 n)).x i) - Real.log ((simSeq prog P x0 (P.kStart n)).x i)| ≤
        P.om (P.kStart n) / 1000)
    (hq2_z : ∀ i, |(simSeq prog P x0 (P.k23 n)).z i - zeroBit (((rmStep prog)^[n] cfg0).2 i)| ≤
      P.om (P.kStart n))
    (hq2_q : ∀ j, |(simSeq prog P x0 (P.k23 n)).q j - oneHot ((rmStep prog)^[n] cfg0).1 j| ≤
      P.om (P.kStart n))
    (hq2_p : ∀ j, |(simSeq prog P x0 (P.k23 n)).p j - (simSeq prog P x0 (P.kStart n)).p j| ≤
      P.om (P.kStart n) / 1000) :
    let v := simSeq prog P x0
    let cfg := (rmStep prog)^[n] cfg0
    let cfg' := rmStep prog cfg
    let omS := P.om (P.kStart n)
    (∀ k, P.k23 n ≤ k → k ≤ P.k34 n →
      CoarseBox (v k) ∧
      (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ 2 * omS)) ∧
    (∀ j, |(v (P.k34 n)).p j - oneHot cfg'.1 j| ≤ 1 / 100) ∧
    (∀ i, |(v (P.k34 n)).z i| ≤ 5 / 4) ∧
    (∀ i, 0 < (v (P.k34 n)).x i ∧
      |Real.log ((v (P.k34 n)).x i) + 6 * (cfg'.2 i : ℝ)| ≤
        errBudget P n + 900 * Real.sqrt omS) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set cfg' := rmStep prog cfg
  set a := P.k23 n
  set b := P.k34 n
  set omS := P.om (P.kStart n)
  set B : ℝ := (m + 1 : ℝ)
  set rate := omS ^ 2 / 10 ^ 9
  set ρ := Real.sqrt omS
  have hB1 : 1 ≤ B := by simp only [B]; exact_mod_cast Nat.succ_pos m
  have hord := P.cycle_checkpoints_ordered n
  have ha_ge : P.kStart n ≤ a := hord.1.trans hord.2.1
  have hab : a ≤ b := hord.2.2.1
  have hb_end : b ≤ P.kStart (n + 1) := hord.2.2.2
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hBom := machOk_B_mul_om hM (P.kStart n)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr opS
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt opS)
  have hρ_le : ρ ≤ 1 / 10 ^ 8 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hB_ρ : B * ρ ≤ 1 / 10 ^ 8 := by
    have h1 : omS ≤ 1 / (10 ^ 16 * B ^ 4) := olS.trans hM.1
    have h2 : B ^ 2 * omS ≤ 1 / 10 ^ 16 := by
      have hB24 : B ^ 2 ≤ B ^ 4 := by
        have : B ^ 2 * 1 ≤ B ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hB1) (sq_nonneg _)
        linarith
      have h3 : omS * (10 ^ 16 * B ^ 4) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
      have h4 : omS * (10 ^ 16 * B ^ 2) ≤ omS * (10 ^ 16 * B ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt opS)
      linarith
    have hsq : (B * ρ) ^ 2 = B ^ 2 * omS := by rw [mul_pow, hρ_sq]
    by_contra hlt
    have hlt' : 1 / 10 ^ 8 < B * ρ := not_le.mp hlt
    have hmul := mul_lt_mul'' hlt' hlt' (by norm_num) (by norm_num)
    rw [← sq, ← sq, hsq] at hmul
    linarith only [hmul, h2]
  have homS_le_ρ : omS ≤ ρ := by
    rw [← hρ_sq, sq]
    exact (mul_le_mul_of_nonneg_right (hρ_le.trans (by norm_num)) (le_of_lt hρ_pos)).trans_eq (one_mul _)
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time ha_ge hab hb_end
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hq3_int := P.q3_counter_integral n
  have hq3_width := (P.q3_width_le_three n).2
  set Sterm : ℕ → ℝ := fun k => (-P.c k) * P.g3 k * P.om k * P.h k
  have hSterm_nn : ∀ k, a ≤ k → k < b → 0 ≤ Sterm k := by
    intro k hak hk_lt
    have hnc := q3_neg_c_nonneg P n k hak hk_lt
    have ⟨hg3p, _⟩ := gateSeq_unit_interval (a := -1) (b := 0)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g30_mem k
    have ⟨op, _⟩ := P.om_pos_le k
    have ⟨hp, _⟩ := P.h_pos_le k
    simp only [Sterm]; positivity
  have hS_total : ∑ k ∈ Finset.Ico a b, Sterm k ≤ 6 / 5 + 100 * ρ := by
    linarith [(abs_le.mp hq3_int).2]
  have hpart_le : ∀ k, a ≤ k → k ≤ b →
      0 ≤ ∑ j ∈ Finset.Ico a k, Sterm j ∧
      ∑ j ∈ Finset.Ico a k, Sterm j ≤ 6 / 5 + 100 * ρ := by
    intro k hak hkb
    constructor
    · exact Finset.sum_nonneg (fun j hj => hSterm_nn j (Finset.mem_Ico.mp hj).1
        (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hkb))
    · have hsub : Finset.Ico a k ⊆ Finset.Ico a b := Finset.Ico_subset_Ico_right hkb
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ =>
        hSterm_nn j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)).trans hS_total
  have hz_bit : ∀ i, zeroBit (cfg.2 i) = 0 ∨ zeroBit (cfg.2 i) = 1 := fun i => by
    unfold zeroBit; split_ifs <;> simp
  have hq_bit : ∀ j, oneHot cfg.1 j = 0 ∨ oneHot cfg.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hq'_bit : ∀ j, oneHot cfg'.1 j = 0 ∨ oneHot cfg'.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hind := quadrant3_ind prog P hM x0 cfg0 n hinv hq2_x hq2_z hq2_q hq2_p
  change ∀ k, a ≤ k → k ≤ b →
      (∀ i, 0 < (v k).x i ∧
        |Real.log ((v k).x i) - Real.log ((v a).x i) +
          5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a k, Sterm j| ≤
          (200 * B * omS + 2 * omS) * (P.th k - P.th a)) ∧
      (∀ i, |(v k).z i - zeroBit (cfg.2 i)| ≤ omS + rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ omS + rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).p j| ≤ 3 / 2 + omS / 1000) at hind
  -- Extract CoarseBox and q bounds on [a, b]
  have hbox_all : ∀ k, a ≤ k → k ≤ b →
      CoarseBox (v k) ∧ (∀ j, |(v k).q j - oneHot cfg.1 j| ≤ 2 * omS) := by
    intro k hak hkb
    have ⟨ihx, ihz, ihq, ihp⟩ := hind k hak hkb
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hkb) _)
        (by positivity)).trans hrt_max
    have hth_le3 : P.th k - P.th a ≤ 3 :=
      (sub_le_sub_right (P.th_mono hkb) _).trans hq3_width
    refine ⟨⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => ?_, fun j => by linarith [ihp j]⟩,
      fun j => by linarith [ihq j]⟩
    · have ⟨hS0, hS1⟩ := hpart_le k hak hkb
      have hlog_err : |Real.log ((v k).x i) - Real.log ((v a).x i) +
          5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a k, Sterm j| ≤ 1 / 100 := by
        have h1 := (ihx i).2
        have h2 : (200 * B * omS + 2 * omS) * (P.th k - P.th a) ≤ (200 * B * omS + 2 * omS) * 3 :=
          mul_le_mul_of_nonneg_left hth_le3 (by positivity)
        linarith
      have hlog_a : Real.log ((v a).x i) ≤ -6 * (cfg.2 i : ℝ) + 1 / 40 := by
        have h1 := (abs_le.mp (hq2_x i).2).2
        have h2 := (abs_le.mp (hinv.1 i).2).2
        linarith
      have hcomb : -6 * (cfg.2 i : ℝ) - 5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a k, Sterm j ≤
          500 * ρ := by
        set S := ∑ j ∈ Finset.Ico a k, Sterm j
        have hdel_le : |rmDelta prog cfg i| ≤ 1 := rmDelta_bounds prog cfg i
        have hcfg'_nn : (0 : ℝ) ≤ (cfg'.2 i : ℝ) := Nat.cast_nonneg _
        have hcfg_nn : (0 : ℝ) ≤ (cfg.2 i : ℝ) := Nat.cast_nonneg _
        have hdel_eq : rmDelta prog cfg i = (cfg'.2 i : ℝ) - (cfg.2 i : ℝ) := rfl
        by_cases hneg : rmDelta prog cfg i ≤ 0
        · have h1 : -rmDelta prog cfg i * S ≤
              (-rmDelta prog cfg i) * (6 / 5) + (-rmDelta prog cfg i) * (100 * ρ) := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left hS1 (by linarith only [hneg])
          have h2 : 5 * (-rmDelta prog cfg i * (6 / 5)) = 6 * ((cfg.2 i : ℝ) - (cfg'.2 i : ℝ)) := by
            rw [hdel_eq]; ring
          have h3 : -rmDelta prog cfg i ≤ 1 := by linarith only [(abs_le.mp hdel_le).1]
          have h4 : (-rmDelta prog cfg i) * (100 * ρ) ≤ 100 * ρ := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 100 * ρ by positivity)
          have h5 : -6 * (cfg.2 i : ℝ) - 5 * rmDelta prog cfg i * S =
              -6 * (cfg.2 i : ℝ) + 5 * (-rmDelta prog cfg i * S) := by ring
          linarith only [h1, h2, h4, h5, hcfg'_nn]
        · have hpos : 0 ≤ rmDelta prog cfg i := le_of_lt (not_le.mp hneg)
          have hnn : 0 ≤ 5 * rmDelta prog cfg i * S := by positivity
          linarith only [hnn, hcfg_nn, hρ_pos]
      have hlog_k : Real.log ((v k).x i) ≤ 1 / 2 := by
        have h1 := (abs_le.mp hlog_err).2
        linarith
      calc (v k).x i = Real.exp (Real.log ((v k).x i)) := (Real.exp_log (ihx i).1).symm
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hlog_k
        _ ≤ 2 := exp_half_le_two
    · have hzb : |zeroBit (cfg.2 i)| ≤ 1 := by rcases hz_bit i with h | h <;> simp [h]
      have := abs_sub_abs_le_abs_sub ((v k).z i) (zeroBit (cfg.2 i))
      linarith [ihz i]
    · have hqb : |oneHot cfg.1 j| ≤ 1 := by rcases hq_bit j with h | h <;> simp [h]
      have := abs_sub_abs_le_abs_sub ((v k).q j) (oneHot cfg.1 j)
      linarith [ihq j]
  -- Prove p contraction across core [7π/8, 9π/8] + tail to k34 n
  have hp_end : ∀ j, |(v b).p j - oneHot cfg'.1 j| ≤ 1 / 100 := by
    intro j
    let φ1 := 7 * Real.pi / 8 + 2 * Real.pi * (n : ℝ)
    let φ2 := 9 * Real.pi / 8 + 2 * Real.pi * (n : ℝ)
    set kc1 := P.idxAt φ1
    set kc2 := P.idxAt φ2
    have hpi := Real.pi_pos
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have ha_kc1 : a ≤ kc1 := P.idxAt_mono (by dsimp only [φ1]; linarith)
    have hkc1_kc2 : kc1 ≤ kc2 := P.idxAt_mono (by dsimp only [φ1, φ2]; linarith)
    have hkc2_b : kc2 ≤ b := P.idxAt_mono (by dsimp only [φ2]; linarith)
    have hstep_e : ∀ k, a ≤ k → k < b →
        0 ≤ P.h k * P.g3 k ∧ P.h k * P.g3 k ≤ 1 ∧
        |(v (k + 1)).p j - oneHot cfg'.1 j| ≤
          (1 - P.h k * P.g3 k) * |(v k).p j - oneHot cfg'.1 j| +
          P.h k * P.g3 k * (1 / 1000) + 0 * P.h k := by
      intro k hak hk_lt
      have ⟨_, ihz, ihq, _⟩ := hind k hak (le_of_lt hk_lt)
      have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
          (by positivity)).trans hrt_max
      have ⟨hg3p, hg3lt⟩ := gateSeq_unit_interval (a := -1) (b := 0)
        P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g30_mem k
      have ⟨hp, hl⟩ := P.h_pos_le k
      have hα0 : 0 ≤ P.h k * P.g3 k := by positivity
      have hα1 : P.h k * P.g3 k ≤ 1 := by
        have : P.h k * P.g3 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg3lt) (le_of_lt hg3p) (le_of_lt P.h0_pos)
        linarith [P.h0_le]
      refine ⟨hα0, hα1, ?_⟩
      have htr := linear_track_step_bound (u := (v k).p j)
        (target := nextPoly prog (v k).q (v k).z j) (T := oneHot cfg'.1 j) (err := 0) hα0 hα1
      have hpeq : (v (k + 1)).p j =
          (v k).p j + P.h k * P.g3 k * (nextPoly prog (v k).q (v k).z j - (v k).p j) + 0 := by
        simp only [v, simSeq, simVarsStep]; ring
      rw [hpeq]
      have hnext_ap := nextPoly_approx prog cfg (ε := 2 * omS) (by positivity) (by linarith)
        (fun j' => by linarith [ihq j']) (fun i' => by linarith [ihz i']) j
      have hnext_small : |nextPoly prog (v k).q (v k).z j - oneHot cfg'.1 j| ≤ 1 / 1000 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hnext_small hα0
      simp only [abs_zero, zero_mul, add_zero] at htr ⊢
      linarith
    have hcore := weighted_track_contract (P := P) (α := fun k => P.h k * P.g3 k)
      (e := fun k => |(v k).p j - oneHot cfg'.1 j|) (δ := 1 / 1000) (B := 0)
      (by norm_num) le_rfl hkc1_kc2 (fun k _ _ => abs_nonneg _)
      (fun k hk1 hk2 => by
        have hak : a ≤ k := ha_kc1.trans hk1
        have hkb : k < b := lt_of_lt_of_le hk2 hkc2_b
        have ⟨_, hα1, hst⟩ := hstep_e k hak hkb
        have hψ1 : 7 * Real.pi / 8 ≤ P.th k - 2 * Real.pi * (n : ℝ) := by
          have h1 := (P.idxAt_ge φ1).trans (P.th_mono hk1)
          dsimp only [φ1] at h1; linarith
        have hψ2 : P.th k - 2 * Real.pi * (n : ℝ) ≤ 9 * Real.pi / 8 := by
          have h1 := P.idxAt_lt_of_lt hk2
          dsimp only [φ2] at h1; linarith
        have hg3_half : 1 / 2 ≤ P.g3 k := (P.core_gate_half n k).2.2.1 ⟨hψ1, hψ2⟩
        have ⟨hp, _⟩ := P.h_pos_le k
        exact ⟨mul_le_mul_of_nonneg_right hg3_half (le_of_lt hp) |>.trans_eq (mul_comm _ _),
          hα1, hst⟩)
    have hth_kStart_le : P.th (P.kStart n) ≤ φ1 := by
      have h1 := (P.q3_width_le_three n).1
      dsimp only [φ1]; linarith
    have hct : 1 / (4 * omS) ≤ P.t kc2 - P.t kc1 :=
      core_time_ge P n (φ₂ := φ2) hth_kStart_le (by dsimp only [φ1, φ2]; linarith)
    have hexp_le : Real.exp (-(1 / 2) * (P.t kc2 - P.t kc1)) ≤ omS / 1000 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hct (by norm_num))).trans
        (exp_neg_core_small (c := 1 / 2) (by norm_num) opS (by linarith))
    have he_kc1 : |(v kc1).p j - oneHot cfg'.1 j| ≤ 4 := by
      have hbox_c := (hbox_all kc1 ha_kc1 (hkc1_kc2.trans hkc2_b)).1
      have hqb : |oneHot cfg'.1 j| ≤ 1 := by rcases hq'_bit j with h | h <;> simp [h]
      exact (abs_sub ..).trans (by linarith [hbox_c.2.2.2 j])
    have he_kc2 : |(v kc2).p j - oneHot cfg'.1 j| ≤ 1 / 100 := by
      have hmul : |(v kc1).p j - oneHot cfg'.1 j| * Real.exp (-(1 / 2) * (P.t kc2 - P.t kc1)) ≤
          4 * (omS / 1000) :=
        mul_le_mul he_kc1 hexp_le (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    have htail := weighted_track_bound (P := P) (α := fun k => P.h k * P.g3 k)
      (e := fun k => |(v k).p j - oneHot cfg'.1 j|) (δ := 1 / 1000) (B := 0)
      le_rfl hkc2_b
      (fun k hk1 hk2 => hstep_e k (ha_kc1.trans (hkc1_kc2.trans hk1)) hk2) b hkc2_b le_rfl
    have hmax : max |(v kc2).p j - oneHot cfg'.1 j| (1 / 1000) ≤ 1 / 100 :=
      max_le he_kc2 (by norm_num)
    linarith
  refine ⟨hbox_all, hp_end, fun i => ?_, fun i => ?_⟩
  · have ⟨_, ihz, _, _⟩ := hind b hab le_rfl
    have hzb : |zeroBit (cfg.2 i)| ≤ 1 := by rcases hz_bit i with h | h <;> simp [h]
    have := abs_sub_abs_le_abs_sub ((v b).z i) (zeroBit (cfg.2 i))
    linarith [ihz i]
  · have ⟨ihx, _, _, _⟩ := hind b hab le_rfl
    refine ⟨(ihx i).1, ?_⟩
    have hdel_le : |rmDelta prog cfg i| ≤ 1 := rmDelta_bounds prog cfg i
    have hdel_eq : 6 * (cfg'.2 i : ℝ) = 6 * (cfg.2 i : ℝ) + 5 * rmDelta prog cfg i * (6 / 5) := by
      simp only [rmDelta, cfg']; ring
    have hsplit : Real.log ((v b).x i) + 6 * (cfg'.2 i : ℝ) =
        (Real.log ((v (P.kStart n)).x i) + 6 * (cfg.2 i : ℝ)) +
        (Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i)) +
        (Real.log ((v b).x i) - Real.log ((v a).x i) +
          5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a b, Sterm j) -
        5 * rmDelta prog cfg i * ((∑ j ∈ Finset.Ico a b, Sterm j) - 6 / 5) := by
      rw [hdel_eq]; ring
    rw [hsplit]
    have ht1 := abs_sub
      ((Real.log ((v (P.kStart n)).x i) + 6 * (cfg.2 i : ℝ)) +
        (Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i)) +
        (Real.log ((v b).x i) - Real.log ((v a).x i) +
          5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a b, Sterm j))
      (5 * rmDelta prog cfg i * ((∑ j ∈ Finset.Ico a b, Sterm j) - 6 / 5))
    have ht2 := abs_add_le
      ((Real.log ((v (P.kStart n)).x i) + 6 * (cfg.2 i : ℝ)) +
        (Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i)))
      (Real.log ((v b).x i) - Real.log ((v a).x i) +
        5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a b, Sterm j)
    have ht3 := abs_add_le
      (Real.log ((v (P.kStart n)).x i) + 6 * (cfg.2 i : ℝ))
      (Real.log ((v a).x i) - Real.log ((v (P.kStart n)).x i))
    have hterm_int : |5 * rmDelta prog cfg i * ((∑ j ∈ Finset.Ico a b, Sterm j) - 6 / 5)| ≤
        500 * ρ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have h1 : 5 * |rmDelta prog cfg i| ≤ 5 := by linarith
      exact (mul_le_mul h1 hq3_int (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hterm_x : |Real.log ((v b).x i) - Real.log ((v a).x i) +
        5 * rmDelta prog cfg i * ∑ j ∈ Finset.Ico a b, Sterm j| ≤ 7 * ρ := by
      have h1 : (200 * B * omS + 2 * omS) * (P.th b - P.th a) ≤ (200 * B * omS + 2 * omS) * 3 :=
        mul_le_mul_of_nonneg_left hq3_width (by positivity)
      have hB_om_ρ : B * omS ≤ ρ := by
        calc B * omS = (B * ρ) * ρ := by rw [← hρ_sq]; ring
          _ ≤ (1 / 10 ^ 8) * ρ := mul_le_mul_of_nonneg_right hB_ρ (le_of_lt hρ_pos)
          _ ≤ ρ := by linarith
      have hB_om_small : 600 * B * omS ≤ ρ := by
        calc 600 * B * omS = 600 * (B * ρ) * ρ := by rw [← hρ_sq]; ring
          _ ≤ 600 * (1 / 10 ^ 8) * ρ := by
              have : 600 * (B * ρ) ≤ 600 * (1 / 10 ^ 8) := by linarith
              exact mul_le_mul_of_nonneg_right this (le_of_lt hρ_pos)
          _ ≤ ρ := by linarith
      linarith [(ihx i).2]
    linarith [(hinv.1 i).2, (hq2_x i).2]

/-- Inductive invariants on Quadrant 4 (`[k34 n, kStart (n + 1)]`). -/
lemma quadrant4_ind {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hq3_x : ∀ i, 0 < (simSeq prog P x0 (P.k34 n)).x i ∧
      |Real.log ((simSeq prog P x0 (P.k34 n)).x i) + 6 * ((rmStep prog ((rmStep prog)^[n] cfg0)).2 i : ℝ)| ≤
        errBudget P n + 900 * Real.sqrt (P.om (P.kStart n)))
    (hq3_p : ∀ j, |(simSeq prog P x0 (P.k34 n)).p j -
      oneHot (rmStep prog ((rmStep prog)^[n] cfg0)).1 j| ≤ 1 / 100)
    (hq3_z : ∀ i, |(simSeq prog P x0 (P.k34 n)).z i| ≤ 5 / 4)
    (hq3_q : ∀ j, |(simSeq prog P x0 (P.k34 n)).q j -
      oneHot ((rmStep prog)^[n] cfg0).1 j| ≤ 2 * P.om (P.kStart n)) :
    ∀ k, P.k34 n ≤ k → k ≤ P.kStart (n + 1) →
      (∀ i, 0 < (simSeq prog P x0 k).x i ∧
        |Real.log ((simSeq prog P x0 k).x i) - Real.log ((simSeq prog P x0 (P.k34 n)).x i)| ≤
          ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k34 n))) ∧
      (∀ i, |(simSeq prog P x0 k).z i - (simSeq prog P x0 (P.k34 n)).z i| ≤
        ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k34 n))) ∧
      (∀ j, |(simSeq prog P x0 k).q j| ≤
        3 / 2 + ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k34 n))) ∧
      (∀ j, |(simSeq prog P x0 k).p j - (simSeq prog P x0 (P.k34 n)).p j| ≤
        ((P.om (P.kStart n)) ^ 2 / 10 ^ 9) * (P.t k - P.t (P.k34 n))) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set cfg' := rmStep prog cfg
  set a := P.k34 n
  set b := P.kStart (n + 1)
  set omS := P.om (P.kStart n)
  set rate := omS ^ 2 / 10 ^ 9
  set ρ := Real.sqrt omS
  have hord := P.cycle_checkpoints_ordered n
  have ha_ge : P.kStart n ≤ a := hord.1.trans (hord.2.1.trans hord.2.2.1)
  have hab : a ≤ b := hord.2.2.2
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hρ_le : ρ ≤ 1 / 10 ^ 8 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time ha_ge hab le_rfl
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hxa_approx : ∀ i, |(v a).x i - zeroBit (cfg'.2 i)| ≤ 1 / 20 ∧ (v a).x i ≤ 6 / 5 := fun i =>
    x_zeroBit_approx (hq3_x i).1 ((hq3_x i).2.trans (by linarith))
  have hq_bit : ∀ j, oneHot cfg.1 j = 0 ∨ oneHot cfg.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hq'_bit : ∀ j, oneHot cfg'.1 j = 0 ∨ oneHot cfg'.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hqa_le : ∀ j, |(v a).q j| ≤ 3 / 2 := fun j => by
    have hqb : |oneHot cfg.1 j| ≤ 1 := by rcases hq_bit j with h | h <;> simp [h]
    have := abs_sub_abs_le_abs_sub ((v a).q j) (oneHot cfg.1 j)
    linarith [hq3_q j]
  have hpa_le : ∀ j, |(v a).p j| ≤ 3 / 2 := fun j => by
    have hqb : |oneHot cfg'.1 j| ≤ 1 := by rcases hq'_bit j with h | h <;> simp [h]
    have := abs_sub_abs_le_abs_sub ((v a).p j) (oneHot cfg'.1 j)
    linarith [hq3_p j]
  intro k hak hkb
  induction k with
  | zero =>
    have ha0' : P.k34 n = 0 := Nat.eq_zero_of_le_zero hak
    refine ⟨fun i => ⟨by simpa only [v, a, ha0'] using (hq3_x i).1, by simp [a, ha0']⟩,
      fun i => by simp [a, ha0'],
      fun j => by simpa only [v, a, ha0', sub_self, mul_zero, add_zero] using hqa_le j,
      fun j => by simp [a, ha0']⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hak with heq | hlt
    · have heq' : P.k34 n = k + 1 := heq
      refine ⟨fun i => ⟨by simpa only [v, a, heq'] using (hq3_x i).1, by simp [a, heq']⟩,
        fun i => by simp [a, heq'],
        fun j => by simpa only [v, a, heq', sub_self, mul_zero, add_zero] using hqa_le j,
        fun j => by simp [a, heq']⟩
    · have hak' : a ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_lt : k < b := Nat.lt_of_succ_le hkb
      have ⟨ihx, ihz, ihq, ihp⟩ := ih hak' (le_of_lt hk_lt)
      have hk_ge : P.kStart n ≤ k := ha_ge.trans hak'
      have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
          (by positivity)).trans hrt_max
      have hbox : CoarseBox (v k) := by
        refine ⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => by linarith [ihq j], fun j => ?_⟩
        · have hxd := x_diff_of_log_diff (ihx i).1 (hq3_x i).1 (by linarith [(hxa_approx i).2])
            (by linarith) ((ihx i).2.trans htm_le)
          linarith [(abs_le.mp hxd).2, (hxa_approx i).2]
        · have := abs_sub_abs_le_abs_sub ((v k).z i) ((v a).z i)
          linarith [ihz i, hq3_z i]
        · have := abs_sub_abs_le_abs_sub ((v k).p j) ((v a).p j)
          linarith [ihp j, hpa_le j]
      have ⟨hg1, hg2, hg3⟩ := P.q4_off_gates n k hak' hk_lt
      have ⟨hp, hl⟩ := P.h_pos_le k
      have ⟨op, _⟩ := P.om_pos_le k
      have ht_step : P.t (k + 1) - P.t a = (P.t k - P.t a) + P.h k := by
        simp only [ClockParams.t, tSeq]; ring
      refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
      · have ⟨hxp, _⟩ := log_x_step_bound prog P hM k hbox i
        have hxr : |Real.log ((v (k + 1)).x i) - Real.log ((v k).x i)| ≤ rate * P.h k :=
          log_x_off_step_rate prog P hM hk_ge hbox hg3 i
        refine ⟨hxp, ?_⟩
        have htri := abs_add_le
          (Real.log ((v (k + 1)).x i) - Real.log ((v k).x i))
          (Real.log ((v k).x i) - Real.log ((v a).x i))
        have htri' : |Real.log ((v (k + 1)).x i) - Real.log ((v a).x i)| ≤
            |Real.log ((v (k + 1)).x i) - Real.log ((v k).x i)| +
            |Real.log ((v k).x i) - Real.log ((v a).x i)| := by simpa using htri
        rw [ht_step, mul_add]; linarith [(ihx i).2]
      · have hzr : |(v (k + 1)).z i - (v k).z i| ≤ rate * P.h k :=
          z_off_step_rate prog P hM hk_ge hbox hg1 hg2 i
        have htri := abs_add_le ((v (k + 1)).z i - (v k).z i) ((v k).z i - (v a).z i)
        have htri' : |(v (k + 1)).z i - (v a).z i| ≤
            |(v (k + 1)).z i - (v k).z i| + |(v k).z i - (v a).z i| := by simpa using htri
        rw [ht_step, mul_add]; linarith [ihz i]
      · have ⟨hg4p, hg4lt⟩ := gateSeq_unit_interval (a := 0) (b := -1)
          P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g40_mem k
        have ⟨hg2p, _⟩ := gateSeq_unit_interval (a := 0) (b := 1)
          P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
        have hα0 : 0 ≤ P.h k * P.g4 k := by positivity
        have hα1 : P.h k * P.g4 k ≤ 1 := by
          have : P.h k * P.g4 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg4lt) (le_of_lt hg4p) (le_of_lt P.h0_pos)
          linarith [P.h0_le]
        have htr := linear_track_step_bound (u := (v k).q j) (target := (v k).p j) (T := 0)
          (err := P.h k * (P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1))) hα0 hα1
        have hqeq : (v (k + 1)).q j =
            (v k).q j + P.h k * P.g4 k * ((v k).p j - (v k).q j) +
            P.h k * (P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)) := by
          simp only [v, simSeq, simVarsStep]; ring
        rw [hqeq]
        simp only [sub_zero] at htr
        have hpk_le : |(v k).p j| ≤ 3 / 2 := by
          have hqb : |oneHot cfg'.1 j| ≤ 1 := by rcases hq'_bit j with h | h <;> simp [h]
          have h1 := abs_sub_abs_le_abs_sub ((v k).p j) ((v a).p j)
          have h2 := abs_sub_abs_le_abs_sub ((v a).p j) (oneHot cfg'.1 j)
          linarith [ihp j, hq3_p j]
        have herr : |P.h k * (P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1))| ≤
            rate * P.h k := by
          rw [abs_mul, abs_of_pos hp, show P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1) =
            P.g2 k * ((v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)) by ring,
            abs_mul, abs_of_pos hg2p]
          have hg2' : P.g2 k ≤ 80000 * omS ^ 3 :=
            hg2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone hk_ge) 3) (by norm_num))
          have hbi := bistable_poly_bound (hbox.2.2.1 j)
          have hprod : P.g2 k * |(v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)| ≤ rate := by
            calc P.g2 k * |(v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)|
                ≤ (80000 * omS ^ 3) * 30 := mul_le_mul hg2' hbi (abs_nonneg _) (by positivity)
              _ = (2400000 * omS) * omS ^ 2 := by ring
              _ ≤ (1 / 10 ^ 9) * omS ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
              _ = rate := by simp [rate]; ring
          exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
        have h1 : (1 - P.h k * P.g4 k) * |(v k).q j| ≤
            (1 - P.h k * P.g4 k) * (3 / 2 + rate * (P.t k - P.t a)) :=
          mul_le_mul_of_nonneg_left (ihq j) (by linarith)
        have h2 : P.h k * P.g4 k * |(v k).p j| ≤ P.h k * P.g4 k * (3 / 2) :=
          mul_le_mul_of_nonneg_left hpk_le hα0
        have htm_nn : 0 ≤ rate * (P.t k - P.t a) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hak'))
        have h3 : (1 - P.h k * P.g4 k) * (rate * (P.t k - P.t a)) ≤ rate * (P.t k - P.t a) :=
          (mul_le_mul_of_nonneg_right (by linarith : 1 - P.h k * P.g4 k ≤ 1) htm_nn).trans_eq (one_mul _)
        rw [ht_step, mul_add]; linarith
      · have hpr : |(v (k + 1)).p j - (v k).p j| ≤ rate * P.h k :=
          p_off_step_rate prog P hM hk_ge hbox hg3 j
        have htri := abs_add_le ((v (k + 1)).p j - (v k).p j) ((v k).p j - (v a).p j)
        have htri' : |(v (k + 1)).p j - (v a).p j| ≤
            |(v (k + 1)).p j - (v k).p j| + |(v k).p j - (v a).p j| := by simpa using htri
        rw [ht_step, mul_add]; linarith [ihp j]

/-- Quadrant 4 (`[k34 n, kStart (n + 1)]`): `q` copies `p`; `x, z, p` stay frozen. -/
lemma quadrant4_sim {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hq3_x : ∀ i, 0 < (simSeq prog P x0 (P.k34 n)).x i ∧
      |Real.log ((simSeq prog P x0 (P.k34 n)).x i) + 6 * ((rmStep prog ((rmStep prog)^[n] cfg0)).2 i : ℝ)| ≤
        errBudget P n + 900 * Real.sqrt (P.om (P.kStart n)))
    (hq3_p : ∀ j, |(simSeq prog P x0 (P.k34 n)).p j -
      oneHot (rmStep prog ((rmStep prog)^[n] cfg0)).1 j| ≤ 1 / 100)
    (hq3_z : ∀ i, |(simSeq prog P x0 (P.k34 n)).z i| ≤ 5 / 4)
    (hq3_q : ∀ j, |(simSeq prog P x0 (P.k34 n)).q j -
      oneHot ((rmStep prog)^[n] cfg0).1 j| ≤ 2 * P.om (P.kStart n)) :
    let v := simSeq prog P x0
    let cfg := (rmStep prog)^[n] cfg0
    let cfg' := rmStep prog cfg
    (∀ k, P.k34 n ≤ k → k ≤ P.kStart (n + 1) →
      CoarseBox (v k) ∧
      (∀ j, oneHot cfg.1 j = oneHot cfg'.1 j → |(v k).q j - oneHot cfg'.1 j| ≤ 1 / 50)) ∧
    CycleInv prog P x0 cfg0 (n + 1) := by
  set v := simSeq prog P x0
  set cfg := (rmStep prog)^[n] cfg0
  set cfg' := rmStep prog cfg
  set a := P.k34 n
  set b := P.kStart (n + 1)
  set omS := P.om (P.kStart n)
  set rate := omS ^ 2 / 10 ^ 9
  set ρ := Real.sqrt omS
  have hord := P.cycle_checkpoints_ordered n
  have ha_ge : P.kStart n ≤ a := hord.1.trans (hord.2.1.trans hord.2.2.1)
  have hab : a ≤ b := hord.2.2.2
  have ⟨opS, olS⟩ := P.om_pos_le (P.kStart n)
  have homS_small : omS ≤ 1 / 10 ^ 16 := olS.trans (machOk_om0_le hM)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr opS
  have hρ_sq : ρ ^ 2 = omS := Real.sq_sqrt (le_of_lt opS)
  have hρ_le : ρ ≤ 1 / 10 ^ 8 := by
    rw [show ρ = Real.sqrt omS from rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have homS_le_ρ : omS ≤ ρ := by
    rw [← hρ_sq, sq]
    exact (mul_le_mul_of_nonneg_right (hρ_le.trans (by norm_num)) (le_of_lt hρ_pos)).trans_eq (one_mul _)
  have hrt_max : rate * (P.t b - P.t a) ≤ omS / 2000 := off_rate_mul_time ha_ge hab le_rfl
  have hbud : errBudget P n ≤ 1 / 50 := errBudget_le hM n
  have hxa_approx : ∀ i, |(v a).x i - zeroBit (cfg'.2 i)| ≤ 1 / 20 ∧ (v a).x i ≤ 6 / 5 := fun i =>
    x_zeroBit_approx (hq3_x i).1 ((hq3_x i).2.trans (by linarith))
  have hq_bit : ∀ j, oneHot cfg.1 j = 0 ∨ oneHot cfg.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hq'_bit : ∀ j, oneHot cfg'.1 j = 0 ∨ oneHot cfg'.1 j = 1 := fun j => by
    unfold oneHot; split_ifs <;> simp
  have hpa_le : ∀ j, |(v a).p j| ≤ 3 / 2 := fun j => by
    have hqb : |oneHot cfg'.1 j| ≤ 1 := by rcases hq'_bit j with h | h <;> simp [h]
    have := abs_sub_abs_le_abs_sub ((v a).p j) (oneHot cfg'.1 j)
    linarith [hq3_p j]
  have hind := quadrant4_ind prog P hM x0 cfg0 n hq3_x hq3_p hq3_z hq3_q
  change ∀ k, a ≤ k → k ≤ b →
      (∀ i, 0 < (v k).x i ∧ |Real.log ((v k).x i) - Real.log ((v a).x i)| ≤ rate * (P.t k - P.t a)) ∧
      (∀ i, |(v k).z i - (v a).z i| ≤ rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).q j| ≤ 3 / 2 + rate * (P.t k - P.t a)) ∧
      (∀ j, |(v k).p j - (v a).p j| ≤ rate * (P.t k - P.t a)) at hind
  -- Extract CoarseBox on [a, b]
  have hbox_only : ∀ k, a ≤ k → k ≤ b → CoarseBox (v k) := by
    intro k hak hkb
    have ⟨ihx, ihz, ihq, ihp⟩ := hind k hak hkb
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hkb) _)
        (by positivity)).trans hrt_max
    refine ⟨fun i => ⟨(ihx i).1, ?_⟩, fun i => ?_, fun j => by linarith [ihq j], fun j => ?_⟩
    · have hxd := x_diff_of_log_diff (ihx i).1 (hq3_x i).1 (by linarith [(hxa_approx i).2])
        (by linarith) ((ihx i).2.trans htm_le)
      linarith [(abs_le.mp hxd).2, (hxa_approx i).2]
    · have := abs_sub_abs_le_abs_sub ((v k).z i) ((v a).z i)
      linarith [ihz i, hq3_z i]
    · have := abs_sub_abs_le_abs_sub ((v k).p j) ((v a).p j)
      linarith [ihp j, hpa_le j]
  -- Tracking step for e k = |(v k).q j - oneHot cfg'.1 j|
  have hstep_q : ∀ j k, a ≤ k → k < b →
      0 ≤ P.h k * P.g4 k ∧ P.h k * P.g4 k ≤ 1 ∧
      |(v (k + 1)).q j - oneHot cfg'.1 j| ≤
        (1 - P.h k * P.g4 k) * |(v k).q j - oneHot cfg'.1 j| +
        P.h k * P.g4 k * (1 / 100 + omS / 2000) + rate * P.h k := by
    intro j k hak hk_lt
    have hbox := hbox_only k hak (le_of_lt hk_lt)
    have ⟨_, _, _, ihp⟩ := hind k hak (le_of_lt hk_lt)
    have hk_ge : P.kStart n ≤ k := ha_ge.trans hak
    have ⟨_, hg2, _⟩ := P.q4_off_gates n k hak hk_lt
    have ⟨hg4p, hg4lt⟩ := gateSeq_unit_interval (a := 0) (b := -1)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g40_mem k
    have ⟨hg2p, _⟩ := gateSeq_unit_interval (a := 0) (b := 1)
      P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (by norm_num) P.g20_mem k
    have ⟨hp, hl⟩ := P.h_pos_le k
    have ⟨op, _⟩ := P.om_pos_le k
    have hα0 : 0 ≤ P.h k * P.g4 k := by positivity
    have hα1 : P.h k * P.g4 k ≤ 1 := by
      have : P.h k * P.g4 k ≤ P.h0 * 1 := mul_le_mul hl (le_of_lt hg4lt) (le_of_lt hg4p) (le_of_lt P.h0_pos)
      linarith [P.h0_le]
    refine ⟨hα0, hα1, ?_⟩
    have htr := linear_track_step_bound (u := (v k).q j) (target := (v k).p j)
      (T := oneHot cfg'.1 j)
      (err := P.h k * (P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1))) hα0 hα1
    have hqeq : (v (k + 1)).q j =
        (v k).q j + P.h k * P.g4 k * ((v k).p j - (v k).q j) +
        P.h k * (P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)) := by
      simp only [v, simSeq, simVarsStep]; ring
    rw [hqeq]
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) (le_of_lt hk_lt)) _)
        (by positivity)).trans hrt_max
    have hp_diff : |(v k).p j - oneHot cfg'.1 j| ≤ 1 / 100 + omS / 2000 := by
      have htri := abs_add_le ((v k).p j - (v a).p j) ((v a).p j - oneHot cfg'.1 j)
      have htri' : |(v k).p j - oneHot cfg'.1 j| ≤
          |(v k).p j - (v a).p j| + |(v a).p j - oneHot cfg'.1 j| := by simpa using htri
      linarith [ihp j, hq3_p j]
    have herr : |P.h k * (P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1))| ≤
        rate * P.h k := by
      rw [abs_mul, abs_of_pos hp, show P.g2 k * (v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1) =
        P.g2 k * ((v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)) by ring,
        abs_mul, abs_of_pos hg2p]
      have hg2' : P.g2 k ≤ 80000 * omS ^ 3 :=
        hg2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_of_lt op) (P.om_antitone hk_ge) 3) (by norm_num))
      have hbi := bistable_poly_bound (hbox.2.2.1 j)
      have hprod : P.g2 k * |(v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)| ≤ rate := by
        calc P.g2 k * |(v k).q j * (1 - (v k).q j) * (2 * (v k).q j - 1)|
            ≤ (80000 * omS ^ 3) * 30 := mul_le_mul hg2' hbi (abs_nonneg _) (by positivity)
          _ = (2400000 * omS) * omS ^ 2 := by ring
          _ ≤ (1 / 10 ^ 9) * omS ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg omS)
          _ = rate := by simp [rate]; ring
      exact (mul_le_mul_of_nonneg_left hprod (le_of_lt hp)).trans_eq (mul_comm _ _)
    have hmul := mul_le_mul_of_nonneg_left hp_diff hα0
    linarith
  -- Uniform bound on q j when oneHot cfg.1 j = oneHot cfg'.1 j
  have hq_stay : ∀ k, a ≤ k → k ≤ b →
      ∀ j, oneHot cfg.1 j = oneHot cfg'.1 j → |(v k).q j - oneHot cfg'.1 j| ≤ 1 / 50 := by
    intro k hak hkb j heq
    have hwb := weighted_track_bound (P := P) (α := fun k => P.h k * P.g4 k)
      (e := fun k => |(v k).q j - oneHot cfg'.1 j|) (δ := 1 / 100 + omS / 2000) (B := rate)
      (by positivity) hab (hstep_q j) k hak hkb
    have hqa : |(v a).q j - oneHot cfg'.1 j| ≤ 2 * omS := by rw [← heq]; exact hq3_q j
    have hmax : max |(v a).q j - oneHot cfg'.1 j| (1 / 100 + omS / 2000) ≤ 1 / 100 + omS / 2000 :=
      max_le (by linarith) le_rfl
    have htm_le : rate * (P.t k - P.t a) ≤ omS / 2000 :=
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hkb) _)
        (by positivity)).trans hrt_max
    linarith
  -- Contraction of q j on core [11π/8, 13π/8] + tail to kStart (n + 1)
  have hq_end : ∀ j, |(v b).q j - oneHot cfg'.1 j| ≤ 1 / 20 := by
    intro j
    let φ1 := 11 * Real.pi / 8 + 2 * Real.pi * (n : ℝ)
    let φ2 := 13 * Real.pi / 8 + 2 * Real.pi * (n : ℝ)
    set kc1 := P.idxAt φ1
    set kc2 := P.idxAt φ2
    have hpi := Real.pi_pos
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hth0_lo : -Real.pi / 4 < P.th 0 := theta0_bounds.1
    have ha_kc1 : a ≤ kc1 := P.idxAt_mono (by dsimp only [φ1]; linarith)
    have hkc1_kc2 : kc1 ≤ kc2 := P.idxAt_mono (by dsimp only [φ1, φ2]; linarith)
    have hkc2_b : kc2 ≤ b := by
      apply P.idxAt_mono
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      dsimp only [φ2]; rw [hcast]; linarith
    have hcore := weighted_track_contract (P := P) (α := fun k => P.h k * P.g4 k)
      (e := fun k => |(v k).q j - oneHot cfg'.1 j|) (δ := 1 / 100 + omS / 2000) (B := rate)
      (by positivity) (by positivity) hkc1_kc2 (fun k _ _ => abs_nonneg _)
      (fun k hk1 hk2 => by
        have hak : a ≤ k := ha_kc1.trans hk1
        have hkb : k < b := lt_of_lt_of_le hk2 hkc2_b
        have ⟨_, hα1, hst⟩ := hstep_q j k hak hkb
        have hψ1 : 11 * Real.pi / 8 ≤ P.th k - 2 * Real.pi * (n : ℝ) := by
          have h1 := (P.idxAt_ge φ1).trans (P.th_mono hk1)
          dsimp only [φ1] at h1; linarith
        have hψ2 : P.th k - 2 * Real.pi * (n : ℝ) ≤ 13 * Real.pi / 8 := by
          have h1 := P.idxAt_lt_of_lt hk2
          dsimp only [φ2] at h1; linarith
        have hg4_half : 1 / 2 ≤ P.g4 k := (P.core_gate_half n k).2.2.2 ⟨hψ1, hψ2⟩
        have ⟨hp, _⟩ := P.h_pos_le k
        exact ⟨mul_le_mul_of_nonneg_right hg4_half (le_of_lt hp) |>.trans_eq (mul_comm _ _),
          hα1, hst⟩)
    have hth_kStart_le : P.th (P.kStart n) ≤ φ1 := by
      have h1 := (P.q3_width_le_three n).1
      dsimp only [φ1]; linarith
    have hct : 1 / (4 * omS) ≤ P.t kc2 - P.t kc1 :=
      core_time_ge P n (φ₂ := φ2) hth_kStart_le (by dsimp only [φ1, φ2]; linarith)
    have hexp_le : Real.exp (-(1 / 2) * (P.t kc2 - P.t kc1)) ≤ omS / 1000 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hct (by norm_num))).trans
        (exp_neg_core_small (c := 1 / 2) (by norm_num) opS (by linarith))
    have he_kc1 : |(v kc1).q j - oneHot cfg'.1 j| ≤ 4 := by
      have hbox_c := hbox_only kc1 ha_kc1 (hkc1_kc2.trans hkc2_b)
      have hqb : |oneHot cfg'.1 j| ≤ 1 := by rcases hq'_bit j with h | h <;> simp [h]
      exact (abs_sub ..).trans (by linarith [hbox_c.2.2.1 j])
    have he_kc2 : |(v kc2).q j - oneHot cfg'.1 j| ≤ 1 / 50 := by
      have hmul : |(v kc1).q j - oneHot cfg'.1 j| * Real.exp (-(1 / 2) * (P.t kc2 - P.t kc1)) ≤
          4 * (omS / 1000) :=
        mul_le_mul he_kc1 hexp_le (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hrate_le : rate ≤ omS / 1000 := by
        have h1 : omS / 10 ^ 9 ≤ 1 / 1000 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt opS)
        simp only [rate]; linarith
      linarith
    have htail := weighted_track_bound (P := P) (α := fun k => P.h k * P.g4 k)
      (e := fun k => |(v k).q j - oneHot cfg'.1 j|) (δ := 1 / 100 + omS / 2000) (B := rate)
      (by positivity) hkc2_b
      (fun k hk1 hk2 => hstep_q j k (ha_kc1.trans (hkc1_kc2.trans hk1)) hk2) b hkc2_b le_rfl
    have hmax : max |(v kc2).q j - oneHot cfg'.1 j| (1 / 100 + omS / 2000) ≤ 1 / 50 :=
      max_le he_kc2 (by linarith)
    have htail_t : rate * (P.t b - P.t kc2) ≤ omS / 2000 :=
      off_rate_mul_time (ha_ge.trans (ha_kc1.trans hkc1_kc2)) hkc2_b le_rfl
    linarith
  have ⟨ihx_b, ihz_b, _, ihp_b⟩ := hind b hab le_rfl
  have hcfg_succ : (rmStep prog)^[n + 1] cfg0 = cfg' := by
    rw [Function.iterate_succ_apply']
  have hp_end_err : ∀ j, |(v b).p j - oneHot cfg'.1 j| ≤ 1 / 20 := fun j => by
    have htri := abs_add_le ((v b).p j - (v a).p j) ((v a).p j - oneHot cfg'.1 j)
    have htri' : |(v b).p j - oneHot cfg'.1 j| ≤
        |(v b).p j - (v a).p j| + |(v a).p j - oneHot cfg'.1 j| := by simpa using htri
    linarith [ihp_b j, hq3_p j]
  refine ⟨fun k hak hkb => ⟨hbox_only k hak hkb, hq_stay k hak hkb⟩, ?_⟩
  unfold CycleInv
  rw [hcfg_succ]
  refine ⟨fun i => ⟨(ihx_b i).1, ?_⟩, fun i => ?_, hq_end, fun j => ?_, fun _ => hp_end_err, fun hnh => ?_⟩
  · have hbud_succ : errBudget P (n + 1) = errBudget P n + 1000 * ρ := by
      unfold errBudget
      rw [Finset.sum_range_succ]; ring
    rw [hbud_succ]
    have htri := abs_add_le
      (Real.log ((v b).x i) - Real.log ((v a).x i))
      (Real.log ((v a).x i) + 6 * (cfg'.2 i : ℝ))
    have htri' : |Real.log ((v b).x i) + 6 * (cfg'.2 i : ℝ)| ≤
        |Real.log ((v b).x i) - Real.log ((v a).x i)| +
        |Real.log ((v a).x i) + 6 * (cfg'.2 i : ℝ)| := by
      have heq : (Real.log ((v b).x i) - Real.log ((v a).x i)) +
          (Real.log ((v a).x i) + 6 * (cfg'.2 i : ℝ)) =
          Real.log ((v b).x i) + 6 * (cfg'.2 i : ℝ) := by ring
      rwa [heq] at htri
    linarith [(ihx_b i).2, (hq3_x i).2]
  · have := abs_sub_abs_le_abs_sub ((v b).z i) ((v a).z i)
    linarith [ihz_b i, hq3_z i]
  · have hqb : |oneHot cfg'.1 j| ≤ 1 := by rcases hq'_bit j with h | h <;> simp [h]
    have := abs_sub_abs_le_abs_sub ((v b).p j) (oneHot cfg'.1 j)
    linarith [hp_end_err j]
  · have hne : cfg'.1 ≠ Fin.last m := by
      rw [← hcfg_succ]; exact hnh (n + 1) le_rfl
    have hoh0 : oneHot cfg'.1 (Fin.last m) = 0 := by
      unfold oneHot; simp [hne.symm]
    simpa [hoh0] using hp_end_err (Fin.last m)

/-- Full cycle transition combining Quadrants 1–4. -/
lemma sim_cycle_step {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (cfg0 : Fin (m + 1) × (Fin (r + 1) → ℕ)) (n : ℕ)
    (hinv : CycleInv prog P x0 cfg0 n) :
    let v := simSeq prog P x0
    let cfg := (rmStep prog)^[n] cfg0
    let cfg' := rmStep prog cfg
    CycleInv prog P x0 cfg0 (n + 1) ∧
    (∀ k, P.kStart n ≤ k → k ≤ P.kStart (n + 1) →
      CoarseBox (v k) ∧
      (cfg.1 ≠ Fin.last m → cfg'.1 ≠ Fin.last m → (v k).q (Fin.last m) ≤ 1 / 10) ∧
      (cfg.1 = Fin.last m → 9 / 10 ≤ (v k).q (Fin.last m))) := by
  have hord := P.cycle_checkpoints_ordered n
  have ⟨hq1_all, hq1_x, hq1_z⟩ := quadrant1_sim prog P hM x0 cfg0 n hinv
  have hq1_q : ∀ j, |(simSeq prog P x0 (P.k12 n)).q j -
      oneHot ((rmStep prog)^[n] cfg0).1 j| ≤ 1 / 20 + P.om (P.kStart n) / 2000 :=
    (hq1_all (P.k12 n) hord.1 le_rfl).2.1
  have hq1_p : ∀ j, |(simSeq prog P x0 (P.k12 n)).p j -
      (simSeq prog P x0 (P.kStart n)).p j| ≤ P.om (P.kStart n) / 2000 :=
    (hq1_all (P.k12 n) hord.1 le_rfl).2.2
  have ⟨hq2_all, hq2_x, hq2_z, hq2_q⟩ :=
    quadrant2_sim prog P hM x0 cfg0 n hinv hq1_q hq1_p hq1_x hq1_z
  have hq2_p : ∀ j, |(simSeq prog P x0 (P.k23 n)).p j -
      (simSeq prog P x0 (P.kStart n)).p j| ≤ P.om (P.kStart n) / 1000 :=
    (hq2_all (P.k23 n) hord.2.1 le_rfl).2.2
  have ⟨hq3_all, hq3_p, hq3_z, hq3_x⟩ :=
    quadrant3_sim prog P hM x0 cfg0 n hinv hq2_x hq2_z hq2_q hq2_p
  have hq3_q : ∀ j, |(simSeq prog P x0 (P.k34 n)).q j -
      oneHot ((rmStep prog)^[n] cfg0).1 j| ≤ 2 * P.om (P.kStart n) :=
    (hq3_all (P.k34 n) hord.2.2.1 le_rfl).2
  have ⟨hq4_all, hinv_succ⟩ :=
    quadrant4_sim prog P hM x0 cfg0 n hq3_x hq3_p hq3_z hq3_q
  have homS_small : P.om (P.kStart n) ≤ 1 / 10 ^ 16 :=
    (P.om_pos_le (P.kStart n)).2.trans (machOk_om0_le hM)
  refine ⟨hinv_succ, fun k hk1 hk2 => ?_⟩
  by_cases h1 : k ≤ P.k12 n
  · have ⟨hbox, hq, _⟩ := hq1_all k hk1 h1
    refine ⟨hbox, fun hne _ => ?_, fun heq => ?_⟩
    · have hoh : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 0 := by unfold oneHot; simp [hne.symm]
      have h := hq (Fin.last m); rw [hoh, sub_zero] at h
      linarith [(abs_le.mp h).2]
    · have hoh : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 1 := by unfold oneHot; simp [heq]
      have h := hq (Fin.last m); rw [hoh] at h
      linarith [(abs_le.mp h).1]
  · have h1' : P.k12 n ≤ k := le_of_lt (not_le.mp h1)
    by_cases h2 : k ≤ P.k23 n
    · have ⟨hbox, hq, _⟩ := hq2_all k h1' h2
      refine ⟨hbox, fun hne _ => ?_, fun heq => ?_⟩
      · have hoh : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 0 := by unfold oneHot; simp [hne.symm]
        have h := hq (Fin.last m); rw [hoh, sub_zero] at h
        linarith [(abs_le.mp h).2]
      · have hoh : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 1 := by unfold oneHot; simp [heq]
        have h := hq (Fin.last m); rw [hoh] at h
        linarith [(abs_le.mp h).1]
    · have h2' : P.k23 n ≤ k := le_of_lt (not_le.mp h2)
      by_cases h3 : k ≤ P.k34 n
      · have ⟨hbox, hq⟩ := hq3_all k h2' h3
        refine ⟨hbox, fun hne _ => ?_, fun heq => ?_⟩
        · have hoh : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 0 := by unfold oneHot; simp [hne.symm]
          have h := hq (Fin.last m); rw [hoh, sub_zero] at h
          linarith [(abs_le.mp h).2]
        · have hoh : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 1 := by unfold oneHot; simp [heq]
          have h := hq (Fin.last m); rw [hoh] at h
          linarith [(abs_le.mp h).1]
      · have h3' : P.k34 n ≤ k := le_of_lt (not_le.mp h3)
        have ⟨hbox, hq⟩ := hq4_all k h3' hk2
        refine ⟨hbox, fun hne hne' => ?_, fun heq => ?_⟩
        · have hoh1 : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 0 := by unfold oneHot; simp [hne.symm]
          have hoh2 : oneHot (rmStep prog ((rmStep prog)^[n] cfg0)).1 (Fin.last m) = 0 := by
            unfold oneHot; simp [hne'.symm]
          have h := hq (Fin.last m) (by rw [hoh1, hoh2])
          rw [hoh2, sub_zero] at h
          linarith [(abs_le.mp h).2]
        · have hstep : rmStep prog ((rmStep prog)^[n] cfg0) = (rmStep prog)^[n] cfg0 := by
            have hpair : (rmStep prog)^[n] cfg0 = (Fin.last m, ((rmStep prog)^[n] cfg0).2) :=
              Prod.ext heq rfl
            rw [hpair, rmStep_halt]
          have hoh1 : oneHot ((rmStep prog)^[n] cfg0).1 (Fin.last m) = 1 := by unfold oneHot; simp [heq]
          have hoh2 : oneHot (rmStep prog ((rmStep prog)^[n] cfg0)).1 (Fin.last m) = 1 := by
            rw [hstep]; exact hoh1
          have h := hq (Fin.last m) (by rw [hoh1, hoh2])
          rw [hoh2] at h
          linarith [(abs_le.mp h).1]

lemma kStart_zero (P : ClockParams) : P.kStart 0 = 0 := by
  unfold ClockParams.kStart ClockParams.idxAt
  simp only [Nat.cast_zero, mul_zero, add_zero]
  by_contra hne
  have hmin := Nat.find_min (thetaSeq_unbounded P.h0_pos P.h0_le P.om0_pos P.om0_le_tenth (P.th 0))
    (Nat.pos_of_ne_zero hne)
  exact hmin le_rfl

lemma sim_cycle_init {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (x0 : Fin (r + 1) → ℝ) (initVal : ℕ)
    (hx0 : ∀ i, 0 < x0 i ∧ |Real.log (x0 i) + 6 * ((rmInit r m initVal).2 i : ℝ)| ≤ 1 / 100) :
    CycleInv prog P x0 (rmInit r m initVal) 0 := by
  unfold CycleInv
  rw [kStart_zero P]
  simp only [Function.iterate_zero_apply, simSeq, errBudget, Finset.range_zero, Finset.sum_empty,
    add_zero]
  refine ⟨hx0, fun _ => by norm_num, fun j => ?_, fun _ => by norm_num, fun h => by omega,
    fun _ => by norm_num⟩
  have hoh : oneHot (rmInit r m initVal).1 j = if j.val = 0 then 1 else 0 := by
    simp only [oneHot, rmInit]
    by_cases h : j.val = 0
    · have hj : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext h
      simp [hj]
    · have hj : j ≠ (0 : Fin (m + 1)) := fun heq => h (congrArg Fin.val heq)
      simp [hj, h]
  rw [hoh, sub_self, abs_zero]
  norm_num

lemma sim_cycle_all {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (initVal : ℕ)
    (hx0 : ∀ i, 0 < x0 i ∧ |Real.log (x0 i) + 6 * ((rmInit r m initVal).2 i : ℝ)| ≤ 1 / 100) :
    ∀ n, CycleInv prog P x0 (rmInit r m initVal) n := by
  intro n
  induction n with
  | zero => exact sim_cycle_init prog P x0 initVal hx0
  | succ n ih => exact (sim_cycle_step prog P hM x0 (rmInit r m initVal) n ih).1

lemma exists_cycle_of_step (P : ClockParams) (k : ℕ) :
    ∃ n, P.kStart n ≤ k ∧ k < P.kStart (n + 1) := by
  have hex : ∃ n : ℕ, k < P.kStart n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((P.th k - P.th 0) / (2 * Real.pi))
    refine ⟨n, ?_⟩
    by_contra hle
    have h1 := P.th_mono (not_lt.mp hle)
    have h2 := P.idxAt_ge (P.th 0 + 2 * Real.pi * (n : ℝ))
    have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have h3 : P.th k - P.th 0 < 2 * Real.pi * (n : ℝ) := by
      have := (div_lt_iff₀ hpi).mp hn; linarith
    linarith
  classical
  set m := Nat.find hex
  have hm_lt : k < P.kStart m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, kStart_zero P] at hm_lt
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  have hmin : ¬ (k < P.kStart n) := Nat.find_min hex (by omega)
  rw [hn] at hm_lt
  exact ⟨n, not_lt.mp hmin, hm_lt⟩

/-- Main dynamical equivalence: the full simulation stays bounded iff the register machine does NOT halt. -/
theorem sim_bounded_iff_not_rmHalts {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (initVal : ℕ)
    (hx0 : ∀ i, 0 < x0 i ∧ |Real.log (x0 i) + 6 * ((rmInit r m initVal).2 i : ℝ)| ≤ 1 / 100) :
    let v := simSeq prog P x0
    (∃ B : ℝ, ∀ k, |(v k).w| ≤ B) ↔ ¬ rmHalts prog initVal := by
  set v := simSeq prog P x0
  set cfg0 := rmInit r m initVal
  have hall_inv := sim_cycle_all prog P hM x0 initVal hx0
  have hall_step : ∀ n, ∀ k, P.kStart n ≤ k → k ≤ P.kStart (n + 1) →
      CoarseBox (v k) ∧
      (((rmStep prog)^[n] cfg0).1 ≠ Fin.last m →
        ((rmStep prog)^[n + 1] cfg0).1 ≠ Fin.last m → (v k).q (Fin.last m) ≤ 1 / 10) ∧
      (((rmStep prog)^[n] cfg0).1 = Fin.last m → 9 / 10 ≤ (v k).q (Fin.last m)) := fun n => by
    have h := (sim_cycle_step prog P hM x0 cfg0 n (hall_inv n)).2
    simpa only [Function.iterate_succ_apply'] using h
  have hall_box : ∀ k, CoarseBox (v k) := fun k => by
    obtain ⟨n, h1, h2⟩ := exists_cycle_of_step P k
    exact (hall_step n k h1 (le_of_lt h2)).1
  have hw_pos : ∀ k, 0 < (v k).w := by
    intro k
    induction k with
    | zero => simp [v, simSeq]
    | succ k ih =>
      simp only [v, simSeq, simVarsStep]
      have hq := (hall_box k).2.2.1 (Fin.last m)
      have ⟨_, hle⟩ := P.h_pos_le k
      have hq_lo : -(5 / 2 : ℝ) ≤ (v k).q (Fin.last m) - 1 / 2 := by linarith [(abs_le.mp hq).1]
      have hfac : 0 < 1 + P.h k * ((v k).q (Fin.last m) - 1 / 2) := by
        have hp := (P.h_pos_le k).1
        have hl : P.h k ≤ 1 / 100 := hle.trans P.h0_le
        nlinarith
      exact mul_pos ih hfac
  constructor
  · intro ⟨B, hB⟩ hhalt
    obtain ⟨N, hN⟩ := hhalt
    set K := P.kStart N
    have hq_ge : ∀ k, K ≤ k → 9 / 10 ≤ (v k).q (Fin.last m) := by
      intro k hk
      obtain ⟨n, h1, h2⟩ := exists_cycle_of_step P k
      have hNn : N ≤ n := by
        by_contra hlt
        have hnN : n + 1 ≤ N := not_le.mp hlt
        have hkn : P.kStart (n + 1) ≤ P.kStart N := P.idxAt_mono (by
          have : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
          nlinarith [Real.pi_pos])
        omega
      have hhalt_n : ((rmStep prog)^[n] cfg0).1 = Fin.last m := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNn
        rw [show N + d = d + N from Nat.add_comm N d, Function.iterate_add_apply]
        exact rmStep_iter_halt prog _ d hN
      exact (hall_step n k h1 (le_of_lt h2)).2.2 hhalt_n
    have hw_grow : ∀ k, K ≤ k →
        (v K).w * (1 + (2 / 5) * (P.t k - P.t K)) ≤ (v k).w := by
      intro k hk
      induction k with
      | zero =>
        have hK0 : K = 0 := Nat.eq_zero_of_le_zero hk
        rw [hK0]; simp
      | succ k ih =>
        rcases eq_or_lt_of_le hk with heq | hlt
        · rw [heq]; simp
        · have hKk : K ≤ k := Nat.lt_succ_iff.mp hlt
          have hih := ih hKk
          have hq := hq_ge k hKk
          have ⟨hp, _⟩ := P.h_pos_le k
          have hstep_w : (v k).w * (1 + (2 / 5) * P.h k) ≤ (v (k + 1)).w := by
            simp only [v, simSeq, simVarsStep]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt (hw_pos k))
          have htk_nn : 0 ≤ P.t k - P.t K :=
            sub_nonneg.mpr (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hKk)
          have hprod : (v K).w * (1 + (2 / 5) * (P.t (k + 1) - P.t K)) ≤
              (v K).w * (1 + (2 / 5) * (P.t k - P.t K)) * (1 + (2 / 5) * P.h k) := by
            have h1 : 1 + (2 / 5) * (P.t (k + 1) - P.t K) ≤
                (1 + (2 / 5) * (P.t k - P.t K)) * (1 + (2 / 5) * P.h k) := by
              simp only [ClockParams.t, tSeq]
              nlinarith
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hw_pos K))
            linarith
          have h3 : (v K).w * (1 + (2 / 5) * (P.t k - P.t K)) * (1 + (2 / 5) * P.h k) ≤
              (v k).w * (1 + (2 / 5) * P.h k) :=
            mul_le_mul_of_nonneg_right hih (by positivity)
          linarith
    have hwK_pos : 0 < (v K).w := hw_pos K
    set M := (|B| + 1) / ((2 / 5) * (v K).w) + P.t K
    obtain ⟨k1, hk1⟩ := tSeq_unbounded P.h0_pos (by linarith [P.h0_le]) M
    set k := max k1 K
    have hk_ge_K : K ≤ k := le_max_right _ _
    have hk_ge_k1 : k1 ≤ k := le_max_left _ _
    have htk : M ≤ P.t k := hk1.trans (tSeq_mono P.h0_pos (by linarith [P.h0_le]) hk_ge_k1)
    have hwk := hw_grow k hk_ge_K
    have hbig : |B| + 1 ≤ (v K).w * ((2 / 5) * (P.t k - P.t K)) := by
      have h1 : (|B| + 1) / ((2 / 5) * (v K).w) ≤ P.t k - P.t K := by linarith
      have h2 := (div_le_iff₀ (by positivity : 0 < (2 / 5) * (v K).w)).mp h1
      linarith
    have hBk := hB k
    rw [abs_of_pos (hw_pos k)] at hBk
    have hB_le : B ≤ |B| := le_abs_self B
    linarith
  · intro hnh
    refine ⟨1, fun k => ?_⟩
    rw [abs_of_pos (hw_pos k)]
    induction k with
    | zero => simp [v, simSeq]
    | succ k ih =>
      obtain ⟨n, h1, h2⟩ := exists_cycle_of_step P k
      have hne1 : ((rmStep prog)^[n] cfg0).1 ≠ Fin.last m := fun h => hnh ⟨n, h⟩
      have hne2 : ((rmStep prog)^[n + 1] cfg0).1 ≠ Fin.last m := fun h => hnh ⟨n + 1, h⟩
      have hq := (hall_step n k h1 (le_of_lt h2)).2.1 hne1 hne2
      have ⟨hp, _⟩ := P.h_pos_le k
      have hfac : 1 + P.h k * ((v k).q (Fin.last m) - 1 / 2) ≤ 1 := by nlinarith
      simp only [v, simSeq, simVarsStep]
      calc (v k).w * (1 + P.h k * ((v k).q (Fin.last m) - 1 / 2))
          ≤ (v k).w * 1 := mul_le_mul_of_nonneg_left hfac (le_of_lt (hw_pos k))
        _ = (v k).w := mul_one _
        _ ≤ 1 := ih

/-- When the machine does not halt, every coordinate of `simSeq` is bounded in `[-2, 2]`. -/
lemma sim_all_coords_bounded_of_not_rmHalts {r m : ℕ} (prog : Fin m → RMInstr r m) (P : ClockParams)
    (hM : MachOk m P) (x0 : Fin (r + 1) → ℝ) (initVal : ℕ)
    (hx0 : ∀ i, 0 < x0 i ∧ |Real.log (x0 i) + 6 * ((rmInit r m initVal).2 i : ℝ)| ≤ 1 / 100)
    (hnh : ¬ rmHalts prog initVal) (k : ℕ) :
    CoarseBox (simSeq prog P x0 k) ∧ |(simSeq prog P x0 k).w| ≤ 2 := by
  have hall_inv := sim_cycle_all prog P hM x0 initVal hx0
  obtain ⟨n, h1, h2⟩ := exists_cycle_of_step P k
  have hbox := ((sim_cycle_step prog P hM x0 (rmInit r m initVal) n (hall_inv n)).2 k h1
    (le_of_lt h2)).1
  refine ⟨hbox, ?_⟩
  have hw_le1 : ∀ t, 0 < (simSeq prog P x0 t).w ∧ (simSeq prog P x0 t).w ≤ 1 := by
    intro t
    induction t with
    | zero => simp [simSeq]
    | succ t ih =>
      obtain ⟨nt, ht1, ht2⟩ := exists_cycle_of_step P t
      have hst := (sim_cycle_step prog P hM x0 (rmInit r m initVal) nt (hall_inv nt)).2 t ht1
        (le_of_lt ht2)
      have hne1 : ((rmStep prog)^[nt] (rmInit r m initVal)).1 ≠ Fin.last m := fun h => hnh ⟨nt, h⟩
      have hne2 : (rmStep prog ((rmStep prog)^[nt] (rmInit r m initVal))).1 ≠ Fin.last m := by
        rw [← Function.iterate_succ_apply' (rmStep prog) nt]; exact fun h => hnh ⟨nt + 1, h⟩
      have hq := hst.2.1 hne1 hne2
      have hqb := hst.1.2.2.1 (Fin.last m)
      have ⟨hp, hl⟩ := P.h_pos_le t
      have h1_pos : 0 < 1 + P.h t * ((simSeq prog P x0 t).q (Fin.last m) - 1 / 2) := by
        have : P.h t ≤ 1 / 100 := hl.trans P.h0_le
        have : -(5 / 2 : ℝ) ≤ (simSeq prog P x0 t).q (Fin.last m) - 1 / 2 := by
          linarith [(abs_le.mp hqb).1]
        nlinarith
      have h1_le : 1 + P.h t * ((simSeq prog P x0 t).q (Fin.last m) - 1 / 2) ≤ 1 := by nlinarith
      simp only [simSeq, simVarsStep]
      exact ⟨mul_pos ih.1 h1_pos, by nlinarith [ih.1, ih.2]⟩
  rw [abs_of_pos (hw_le1 k).1]
  linarith [(hw_le1 k).2]

open OMA.S_mo_179413

/-! ## Section 4: Rational clock parameters and PolynomialCode compilation -/

lemma exists_rat_logit_approx (L : ℝ) :
    ∃ q : ℚ, (0 < (q : ℝ) ∧ (q : ℝ) < 1) ∧
      |Real.log ((q : ℝ) / (1 - (q : ℝ))) - L| ≤ 1 / 2 := by
  set lo := 1 / (1 + Real.exp (-(L - 1 / 2)))
  set hi := 1 / (1 + Real.exp (-(L + 1 / 2)))
  have hpos_lo : 0 < 1 + Real.exp (-(L - 1 / 2)) := by positivity
  have hpos_hi : 0 < 1 + Real.exp (-(L + 1 / 2)) := by positivity
  have hlt_exp : Real.exp (-(L + 1 / 2)) < Real.exp (-(L - 1 / 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hlo_lt_hi : lo < hi := by
    simp only [lo, hi]
    exact one_div_lt_one_div_of_lt hpos_hi (by linarith)
  have hlo_pos : 0 < lo := one_div_pos.mpr hpos_lo
  have hhi_lt1 : hi < 1 := by
    simp only [hi]
    rw [div_lt_one hpos_hi]
    linarith [Real.exp_pos (-(L + 1 / 2))]
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hq0 : 0 < (q : ℝ) := hlo_pos.trans hq_lo
  have hq1 : (q : ℝ) < 1 := hq_hi.trans hhi_lt1
  refine ⟨q, ⟨hq0, hq1⟩, ?_⟩
  have h1mq : 0 < 1 - (q : ℝ) := by linarith
  have hratio_lo : Real.exp (L - 1 / 2) < (q : ℝ) / (1 - (q : ℝ)) := by
    rw [lt_div_iff₀ h1mq]
    have hq_inv : 1 + Real.exp (-(L - 1 / 2)) > 1 / (q : ℝ) := by
      have := one_div_lt_one_div_of_lt hlo_pos hq_lo
      simpa [lo] using this
    have hmul : (q : ℝ) * (1 + Real.exp (-(L - 1 / 2))) > 1 := by
      have h := mul_lt_mul_of_pos_left hq_inv hq0
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
      rw [mul_one_div, div_self hqne] at h
      linarith
    have hstep : 1 - (q : ℝ) < (q : ℝ) * Real.exp (-(L - 1 / 2)) := by linarith
    have hmul2 := mul_lt_mul_of_pos_right hstep (Real.exp_pos (L - 1 / 2))
    have hcancel : Real.exp (-(L - 1 / 2)) * Real.exp (L - 1 / 2) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_assoc (q : ℝ) (Real.exp (-(L - 1 / 2))) (Real.exp (L - 1 / 2))]
  have hratio_hi : (q : ℝ) / (1 - (q : ℝ)) < Real.exp (L + 1 / 2) := by
    rw [div_lt_iff₀ h1mq]
    have hq_inv : 1 / (q : ℝ) > 1 + Real.exp (-(L + 1 / 2)) := by
      have := one_div_lt_one_div_of_lt hq0 hq_hi
      simpa [hi] using this
    have hmul : 1 > (q : ℝ) * (1 + Real.exp (-(L + 1 / 2))) := by
      have h := mul_lt_mul_of_pos_left hq_inv hq0
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
      rw [mul_one_div, div_self hqne] at h
      linarith
    have hstep : (q : ℝ) * Real.exp (-(L + 1 / 2)) < 1 - (q : ℝ) := by linarith
    have hmul2 := mul_lt_mul_of_pos_right hstep (Real.exp_pos (L + 1 / 2))
    have hcancel : Real.exp (-(L + 1 / 2)) * Real.exp (L + 1 / 2) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_assoc (q : ℝ) (Real.exp (-(L + 1 / 2))) (Real.exp (L + 1 / 2))]
  have hlog_lo : L - 1 / 2 < Real.log ((q : ℝ) / (1 - (q : ℝ))) := by
    rw [← Real.log_exp (L - 1 / 2)]
    exact Real.log_lt_log (Real.exp_pos _) hratio_lo
  have hlog_hi : Real.log ((q : ℝ) / (1 - (q : ℝ))) < L + 1 / 2 := by
    rw [← Real.log_exp (L + 1 / 2)]
    exact Real.log_lt_log (div_pos hq0 h1mq) hratio_hi
  rw [abs_le]
  constructor <;> linarith

structure RatClockParams (m : ℕ) where
  h0q : ℚ
  om0q : ℚ
  g10q : ℚ
  g20q : ℚ
  g30q : ℚ
  g40q : ℚ
  toClock : ClockParams
  h0_eq : (h0q : ℝ) = toClock.h0
  om0_eq : (om0q : ℝ) = toClock.om0
  g10_eq : (g10q : ℝ) = toClock.g10
  g20_eq : (g20q : ℝ) = toClock.g20
  g30_eq : (g30q : ℝ) = toClock.g30
  g40_eq : (g40q : ℝ) = toClock.g40
  machOk : MachOk m toClock

lemma exists_rat_clockParams (m : ℕ) : Nonempty (RatClockParams m) := by
  let om0q : ℚ := 1 / (10 ^ 16 * ((m + 1 : ℚ)) ^ 4)
  let h0q : ℚ := om0q / 10 ^ 10
  have hom0_pos : (0 : ℝ) < (om0q : ℝ) := by
    simp only [om0q]; push_cast; positivity
  have hh0_pos : (0 : ℝ) < (h0q : ℝ) := by
    simp only [h0q]; push_cast; positivity
  have hom0_mach : (om0q : ℝ) ≤ 1 / (10 ^ 16 * ((m + 1 : ℝ)) ^ 4) := by
    simp only [om0q]; push_cast; exact le_rfl
  have hh0_mach : (h0q : ℝ) ≤ (om0q : ℝ) / 10 ^ 10 := by
    simp only [h0q]; push_cast; exact le_rfl
  have hB4 : (1 : ℝ) ≤ ((m + 1 : ℝ)) ^ 4 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos m)
  have hom0_le : (om0q : ℝ) ≤ 1 / 1000 := by
    have h1 : (om0q : ℝ) ≤ 1 / 10 ^ 16 := by
      refine hom0_mach.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hh0_om : (h0q : ℝ) ≤ (om0q : ℝ) / 1000 := by linarith
  have hh0_le : (h0q : ℝ) ≤ 1 / 100 := by linarith
  obtain ⟨g10q, hg1m, hg1a⟩ := exists_rat_logit_approx
    ((1 * cSeq (h0q : ℝ) (om0q : ℝ) 0 + 0 * sSeq (h0q : ℝ) (om0q : ℝ) 0 - 4 / 5) / (om0q : ℝ))
  obtain ⟨g20q, hg2m, hg2a⟩ := exists_rat_logit_approx
    ((0 * cSeq (h0q : ℝ) (om0q : ℝ) 0 + 1 * sSeq (h0q : ℝ) (om0q : ℝ) 0 - 4 / 5) / (om0q : ℝ))
  obtain ⟨g30q, hg3m, hg3a⟩ := exists_rat_logit_approx
    (((-1) * cSeq (h0q : ℝ) (om0q : ℝ) 0 + 0 * sSeq (h0q : ℝ) (om0q : ℝ) 0 - 4 / 5) / (om0q : ℝ))
  obtain ⟨g40q, hg4m, hg4a⟩ := exists_rat_logit_approx
    ((0 * cSeq (h0q : ℝ) (om0q : ℝ) 0 + (-1) * sSeq (h0q : ℝ) (om0q : ℝ) 0 - 4 / 5) / (om0q : ℝ))
  let P : ClockParams :=
    { h0 := (h0q : ℝ)
      om0 := (om0q : ℝ)
      g10 := (g10q : ℝ)
      g20 := (g20q : ℝ)
      g30 := (g30q : ℝ)
      g40 := (g40q : ℝ)
      h0_pos := hh0_pos
      h0_le := hh0_le
      om0_pos := hom0_pos
      om0_le := hom0_le
      h0_om := hh0_om
      g10_mem := hg1m
      g20_mem := hg2m
      g30_mem := hg3m
      g40_mem := hg4m
      g10_approx := hg1a
      g20_approx := hg2a
      g30_approx := hg3a
      g40_approx := hg4a }
  exact ⟨{ h0q := h0q, om0q := om0q, g10q := g10q, g20q := g20q, g30q := g30q, g40q := g40q,
           toClock := P, h0_eq := rfl, om0_eq := rfl, g10_eq := rfl, g20_eq := rfl,
           g30_eq := rfl, g40_eq := rfl, machOk := ⟨hom0_mach, hh0_mach⟩ }⟩

/-! ### Encoding rationals and PolynomialCode algebra combinators -/

def ratToCode (q : ℚ) : RationalCode :=
  (q.num, q.den - 1)

lemma ratToCode_value (q : ℚ) : (ratToCode q).value = q := by
  unfold ratToCode RationalCode.value
  have hden : (q.den - 1).succ = q.den := Nat.succ_pred_eq_of_pos q.den_pos
  rw [hden]
  exact Rat.num_div_den q

def PolyWF (N : ℕ) (p : PolynomialCode) : Prop :=
  ∀ term ∈ p, term.1.length = N

def pZero : PolynomialCode := []

def pConst (N : ℕ) (q : ℚ) : PolynomialCode :=
  [(List.replicate N 0, ratToCode q)]

def pVar (N : ℕ) (idx : Fin N) : PolynomialCode :=
  [(List.ofFn (fun i : Fin N => if i = idx then 1 else 0), ratToCode 1)]

def pAdd (p q : PolynomialCode) : PolynomialCode := p ++ q

def pScale (c : ℚ) (p : PolynomialCode) : PolynomialCode :=
  p.map fun t => (t.1, ratToCode (c * t.2.value))

def pNeg (p : PolynomialCode) : PolynomialCode := pScale (-1) p

def pSub (p q : PolynomialCode) : PolynomialCode := pAdd p (pNeg q)

def pMulTerm (t₁ t₂ : List ℕ × RationalCode) : List ℕ × RationalCode :=
  (List.zipWith (· + ·) t₁.1 t₂.1, ratToCode (t₁.2.value * t₂.2.value))

def pMul (p q : PolynomialCode) : PolynomialCode :=
  p.flatMap fun t₁ => q.map fun t₂ => pMulTerm t₁ t₂

def pFinSum {k : ℕ} (f : Fin k → PolynomialCode) : PolynomialCode :=
  (List.finRange k).flatMap f

lemma polyWF_pZero (N : ℕ) : PolyWF N pZero := by
  intro t ht; simp [pZero] at ht

lemma polyWF_pConst (N : ℕ) (q : ℚ) : PolyWF N (pConst N q) := by
  intro t ht
  simp only [pConst, List.mem_singleton] at ht
  subst ht; simp

lemma polyWF_pVar (N : ℕ) (idx : Fin N) : PolyWF N (pVar N idx) := by
  intro t ht
  simp only [pVar, List.mem_singleton] at ht
  subst ht; simp

lemma polyWF_pAdd {N : ℕ} {p q : PolynomialCode} (hp : PolyWF N p) (hq : PolyWF N q) :
    PolyWF N (pAdd p q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

lemma polyWF_pScale {N : ℕ} (c : ℚ) {p : PolynomialCode} (hp : PolyWF N p) :
    PolyWF N (pScale c p) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
  exact hp t₀ ht₀

lemma polyWF_pNeg {N : ℕ} {p : PolynomialCode} (hp : PolyWF N p) : PolyWF N (pNeg p) :=
  polyWF_pScale (-1) hp

lemma polyWF_pSub {N : ℕ} {p q : PolynomialCode} (hp : PolyWF N p) (hq : PolyWF N q) :
    PolyWF N (pSub p q) :=
  polyWF_pAdd hp (polyWF_pNeg hq)

lemma polyWF_pMul {N : ℕ} {p q : PolynomialCode} (hp : PolyWF N p) (hq : PolyWF N q) :
    PolyWF N (pMul p q) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht₁₂⟩
  rcases List.mem_map.mp ht₁₂ with ⟨t₂, ht₂, rfl⟩
  simp [pMulTerm, hp t₁ ht₁, hq t₂ ht₂]

lemma polyWF_pFinSum {N k : ℕ} {f : Fin k → PolynomialCode} (hf : ∀ u, PolyWF N (f u)) :
    PolyWF N (pFinSum f) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨u, _, htu⟩
  exact hf u t htu

lemma eval_pZero {N : ℕ} (x : Fin N → ℚ) : pZero.eval x = 0 := by
  simp [PolynomialCode.eval, pZero]

lemma eval_pConst {N : ℕ} (q : ℚ) (x : Fin N → ℚ) : (pConst N q).eval x = q := by
  simp only [PolynomialCode.eval, pConst, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ratToCode_value]
  have hprod : ∏ i : Fin N, x i ^ ((List.replicate N 0)[i.val]?.getD 0) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [i.isLt]
  rw [hprod, mul_one]

lemma eval_pVar {N : ℕ} (idx : Fin N) (x : Fin N → ℚ) : (pVar N idx).eval x = x idx := by
  simp only [PolynomialCode.eval, pVar, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ratToCode_value, one_mul]
  rw [Finset.prod_eq_single idx]
  · simp [idx.isLt]
  · intro i _ hne
    have hget : (List.ofFn (fun j : Fin N => if j = idx then 1 else 0))[i.val]?.getD 0 = 0 := by
      simp [i.isLt, hne]
    rw [hget, pow_zero]
  · intro h; exact absurd (Finset.mem_univ idx) h

lemma eval_pAdd {N : ℕ} (p q : PolynomialCode) (x : Fin N → ℚ) :
    (pAdd p q).eval x = p.eval x + q.eval x := by
  simp [PolynomialCode.eval, pAdd]

lemma eval_pScale {N : ℕ} (c : ℚ) (p : PolynomialCode) (x : Fin N → ℚ) :
    (pScale c p).eval x = c * p.eval x := by
  induction p with
  | nil => simp [PolynomialCode.eval, pScale]
  | cons t ps ih =>
    simp only [PolynomialCode.eval, pScale, List.map_cons, List.sum_cons, ratToCode_value] at ih ⊢
    rw [ih]; ring

lemma eval_pNeg {N : ℕ} (p : PolynomialCode) (x : Fin N → ℚ) :
    (pNeg p).eval x = -(p.eval x) := by
  simp [pNeg, eval_pScale]

lemma eval_pSub {N : ℕ} (p q : PolynomialCode) (x : Fin N → ℚ) :
    (pSub p q).eval x = p.eval x - q.eval x := by
  simp [pSub, eval_pAdd, eval_pNeg, sub_eq_add_neg]

lemma eval_pMulTerm {N : ℕ} {t₁ t₂ : List ℕ × RationalCode}
    (h₁ : t₁.1.length = N) (h₂ : t₂.1.length = N) (x : Fin N → ℚ) :
    (pMulTerm t₁ t₂).2.value * ∏ i : Fin N, x i ^ ((pMulTerm t₁ t₂).1[i.val]?.getD 0) =
      (t₁.2.value * ∏ i : Fin N, x i ^ (t₁.1[i.val]?.getD 0)) *
      (t₂.2.value * ∏ i : Fin N, x i ^ (t₂.1[i.val]?.getD 0)) := by
  simp only [pMulTerm, ratToCode_value]
  have hprod : ∏ i : Fin N, x i ^ ((List.zipWith (· + ·) t₁.1 t₂.1)[i.val]?.getD 0) =
      (∏ i : Fin N, x i ^ (t₁.1[i.val]?.getD 0)) * (∏ i : Fin N, x i ^ (t₂.1[i.val]?.getD 0)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi1 : i.val < t₁.1.length := by omega
    have hi2 : i.val < t₂.1.length := by omega
    have hiz : i.val < (List.zipWith (· + ·) t₁.1 t₂.1).length := by simp; omega
    simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      List.getElem?_eq_getElem hiz, Option.getD_some, List.getElem_zipWith]
    rw [pow_add]
  rw [hprod]; ring

lemma eval_pMul_term {N : ℕ} {t₁ : List ℕ × RationalCode} {q : PolynomialCode}
    (h₁ : t₁.1.length = N) (hq : PolyWF N q) (x : Fin N → ℚ) :
    PolynomialCode.eval (q.map (pMulTerm t₁)) x =
      (t₁.2.value * ∏ i : Fin N, x i ^ (t₁.1[i.val]?.getD 0)) * q.eval x := by
  induction q with
  | nil => simp [PolynomialCode.eval]
  | cons t₂ qs ih =>
    have h₂ : t₂.1.length = N := hq t₂ (by simp)
    have hqs : PolyWF N qs := fun t ht => hq t (by simp [ht])
    simp only [PolynomialCode.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval_pMulTerm h₁ h₂, ih hqs]; ring

lemma eval_pMul {N : ℕ} {p q : PolynomialCode} (hp : PolyWF N p) (hq : PolyWF N q)
    (x : Fin N → ℚ) : (pMul p q).eval x = p.eval x * q.eval x := by
  induction p with
  | nil => simp [PolynomialCode.eval, pMul]
  | cons t₁ ps ih =>
    have h₁ : t₁.1.length = N := hp t₁ (by simp)
    have hps : PolyWF N ps := fun t ht => hp t (by simp [ht])
    have hflat : pMul (t₁ :: ps) q = pAdd (q.map (pMulTerm t₁)) (pMul ps q) := rfl
    rw [hflat, eval_pAdd, eval_pMul_term h₁ hq, ih hps]
    simp only [PolynomialCode.eval, List.map_cons, List.sum_cons]
    ring

lemma eval_flatMap {N : ℕ} {α : Type*} (l : List α) (f : α → PolynomialCode) (x : Fin N → ℚ) :
    PolynomialCode.eval (l.flatMap f) x = (l.map fun a => (f a).eval x).sum := by
  induction l with
  | nil => simp [PolynomialCode.eval]
  | cons a ls ih =>
    have hcons : (a :: ls).flatMap f = pAdd (f a) (ls.flatMap f) := rfl
    rw [hcons, eval_pAdd, ih, List.map_cons, List.sum_cons]

lemma eval_pFinSum {N k : ℕ} (f : Fin k → PolynomialCode) (x : Fin N → ℚ) :
    (pFinSum f).eval x = ∑ u : Fin k, (f u).eval x := by
  unfold pFinSum
  rw [eval_flatMap, Fin.sum_univ_def]

/-! ### Encoding the Register Machine dynamical system as a PolynomialCode list -/

def simDim (r m : ℕ) : ℕ := 2 * (r + 1) + 2 * (m + 1) + 9

def idxX (r m : ℕ) (i : Fin (r + 1)) : Fin (simDim r m) :=
  ⟨i.val, by unfold simDim; omega⟩

def idxZ (r m : ℕ) (i : Fin (r + 1)) : Fin (simDim r m) :=
  ⟨(r + 1) + i.val, by unfold simDim; omega⟩

def idxQ (r m : ℕ) (j : Fin (m + 1)) : Fin (simDim r m) :=
  ⟨2 * (r + 1) + j.val, by unfold simDim; omega⟩

def idxP (r m : ℕ) (j : Fin (m + 1)) : Fin (simDim r m) :=
  ⟨2 * (r + 1) + (m + 1) + j.val, by unfold simDim; omega⟩

def idxH (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 0, by unfold simDim; omega⟩
def idxOm (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 1, by unfold simDim; omega⟩
def idxC (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 2, by unfold simDim; omega⟩
def idxS (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 3, by unfold simDim; omega⟩
def idxG1 (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 4, by unfold simDim; omega⟩
def idxG2 (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 5, by unfold simDim; omega⟩
def idxG3 (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 6, by unfold simDim; omega⟩
def idxG4 (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 7, by unfold simDim; omega⟩
def idxW (r m : ℕ) : Fin (simDim r m) := ⟨2 * (r + 1) + 2 * (m + 1) + 8, by unfold simDim; omega⟩

def nextPolyCode {r m : ℕ} (prog : Fin m → RMInstr r m) (j : Fin (m + 1)) : PolynomialCode :=
  let N := simDim r m
  pAdd
    (pFinSum fun u : Fin m =>
      match prog u with
      | .inc _ nxt => if j = nxt then pVar N (idxQ r m u.castSucc) else pZero
      | .decJz reg onZ onP =>
        pAdd
          (if j = onZ then pMul (pVar N (idxQ r m u.castSucc)) (pVar N (idxZ r m reg)) else pZero)
          (if j = onP then pMul (pVar N (idxQ r m u.castSucc))
            (pSub (pConst N 1) (pVar N (idxZ r m reg))) else pZero))
    (if j = Fin.last m then pVar N (idxQ r m (Fin.last m)) else pZero)

def actPolyCode {r m : ℕ} (prog : Fin m → RMInstr r m) (i : Fin (r + 1)) : PolynomialCode :=
  let N := simDim r m
  pFinSum fun u : Fin m =>
    match prog u with
    | .inc reg _ => if i = reg then pVar N (idxQ r m u.castSucc) else pZero
    | .decJz reg _ _ =>
      if i = reg then pNeg (pMul (pVar N (idxQ r m u.castSucc))
        (pSub (pConst N 1) (pVar N (idxZ r m reg)))) else pZero

def gatePolyCode (r m : ℕ) (a b : ℚ) (gIdx : Fin (simDim r m)) : PolynomialCode :=
  let N := simDim r m
  let h := pVar N (idxH r m)
  let c := pVar N (idxC r m)
  let s := pVar N (idxS r m)
  let g := pVar N gIdx
  let drive := pAdd (pAdd (pScale a (pNeg s)) (pScale b c))
    (pSub (pAdd (pScale a c) (pScale b s)) (pConst N (4 / 5)))
  pAdd g (pMul (pMul (pMul h g) (pSub (pConst N 1) g)) drive)

def bistablePolyCode (r m : ℕ) (u : PolynomialCode) : PolynomialCode :=
  let N := simDim r m
  pMul (pMul u (pSub (pConst N 1) u)) (pSub (pScale 2 u) (pConst N 1))

def simStepPolyAt {r m : ℕ} (prog : Fin m → RMInstr r m) (k : Fin (simDim r m)) : PolynomialCode :=
  let N := simDim r m
  let h := pVar N (idxH r m)
  let om := pVar N (idxOm r m)
  let c := pVar N (idxC r m)
  let s := pVar N (idxS r m)
  let g1 := pVar N (idxG1 r m)
  let g2 := pVar N (idxG2 r m)
  let g3 := pVar N (idxG3 r m)
  let g4 := pVar N (idxG4 r m)
  let w := pVar N (idxW r m)
  if h1 : k.val < r + 1 then
    let i : Fin (r + 1) := ⟨k.val, h1⟩
    let xi := pVar N (idxX r m i)
    pMul xi (pSub (pConst N 1)
      (pMul (pMul (pMul (pMul (pScale 5 (actPolyCode prog i)) (pNeg c)) g3) om) h))
  else if h2 : k.val < 2 * (r + 1) then
    let i : Fin (r + 1) := ⟨k.val - (r + 1), by omega⟩
    let xi := pVar N (idxX r m i)
    let zi := pVar N (idxZ r m i)
    pAdd zi (pMul h (pAdd (pMul g1 (pSub xi zi)) (pMul g2 (bistablePolyCode r m zi))))
  else if h3 : k.val < 2 * (r + 1) + (m + 1) then
    let j : Fin (m + 1) := ⟨k.val - 2 * (r + 1), by omega⟩
    let qj := pVar N (idxQ r m j)
    let pj := pVar N (idxP r m j)
    pAdd qj (pMul h (pAdd (pMul g2 (bistablePolyCode r m qj)) (pMul g4 (pSub pj qj))))
  else if h4 : k.val < 2 * (r + 1) + 2 * (m + 1) then
    let j : Fin (m + 1) := ⟨k.val - (2 * (r + 1) + (m + 1)), by omega⟩
    let pj := pVar N (idxP r m j)
    pAdd pj (pMul (pMul h g3) (pSub (nextPolyCode prog j) pj))
  else
    let off := k.val - (2 * (r + 1) + 2 * (m + 1))
    let r2 := pAdd (pMul c c) (pMul s s)
    let oneSubR2 := pSub (pConst N 1) r2
    match off with
    | 0 => pSub h (pScale 2 (pMul h h))
    | 1 => pSub om (pMul h (pMul om om))
    | 2 => pAdd c (pMul h (pAdd (pMul (pNeg om) s) (pMul (pScale 4 c) oneSubR2)))
    | 3 => pAdd s (pMul h (pAdd (pMul om c) (pMul (pScale 4 s) oneSubR2)))
    | 4 => gatePolyCode r m 1 0 (idxG1 r m)
    | 5 => gatePolyCode r m 0 1 (idxG2 r m)
    | 6 => gatePolyCode r m (-1) 0 (idxG3 r m)
    | 7 => gatePolyCode r m 0 (-1) (idxG4 r m)
    | _ => pMul w (pAdd (pConst N 1)
             (pMul h (pSub (pVar N (idxQ r m (Fin.last m))) (pConst N (1 / 2)))))

def simPolys {r m : ℕ} (prog : Fin m → RMInstr r m) : List PolynomialCode :=
  List.ofFn (simStepPolyAt prog)

lemma polyWF_nextPolyCode {r m : ℕ} (prog : Fin m → RMInstr r m) (j : Fin (m + 1)) :
    PolyWF (simDim r m) (nextPolyCode prog j) := by
  unfold nextPolyCode
  apply polyWF_pAdd
  · apply polyWF_pFinSum; intro u
    cases prog u with
    | inc _ nxt =>
      dsimp only
      split_ifs <;> [exact polyWF_pVar _ _; exact polyWF_pZero _]
    | decJz reg onZ onP =>
      dsimp only
      apply polyWF_pAdd
      · split_ifs
        · exact polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)
        · exact polyWF_pZero _
      · split_ifs
        · exact polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pConst _ _) (polyWF_pVar _ _))
        · exact polyWF_pZero _
  · split_ifs <;> [exact polyWF_pVar _ _; exact polyWF_pZero _]

lemma polyWF_actPolyCode {r m : ℕ} (prog : Fin m → RMInstr r m) (i : Fin (r + 1)) :
    PolyWF (simDim r m) (actPolyCode prog i) := by
  unfold actPolyCode
  apply polyWF_pFinSum; intro u
  cases prog u with
  | inc reg _ =>
    dsimp only
    split_ifs <;> [exact polyWF_pVar _ _; exact polyWF_pZero _]
  | decJz reg _ _ =>
    dsimp only
    split_ifs
    · exact polyWF_pNeg (polyWF_pMul (polyWF_pVar _ _)
        (polyWF_pSub (polyWF_pConst _ _) (polyWF_pVar _ _)))
    · exact polyWF_pZero _

lemma polyWF_gatePolyCode (r m : ℕ) (a b : ℚ) (gIdx : Fin (simDim r m)) :
    PolyWF (simDim r m) (gatePolyCode r m a b gIdx) := by
  unfold gatePolyCode
  refine polyWF_pAdd (polyWF_pVar _ _) (polyWF_pMul (polyWF_pMul (polyWF_pMul (polyWF_pVar _ _)
    (polyWF_pVar _ _)) (polyWF_pSub (polyWF_pConst _ _) (polyWF_pVar _ _))) ?_)
  exact polyWF_pAdd
    (polyWF_pAdd (polyWF_pScale _ (polyWF_pNeg (polyWF_pVar _ _))) (polyWF_pScale _ (polyWF_pVar _ _)))
    (polyWF_pSub (polyWF_pAdd (polyWF_pScale _ (polyWF_pVar _ _)) (polyWF_pScale _ (polyWF_pVar _ _)))
      (polyWF_pConst _ _))

lemma polyWF_bistablePolyCode {r m : ℕ} {u : PolynomialCode} (hu : PolyWF (simDim r m) u) :
    PolyWF (simDim r m) (bistablePolyCode r m u) :=
  polyWF_pMul (polyWF_pMul hu (polyWF_pSub (polyWF_pConst _ _) hu))
    (polyWF_pSub (polyWF_pScale _ hu) (polyWF_pConst _ _))

lemma polyWF_simStepPolyAt {r m : ℕ} (prog : Fin m → RMInstr r m) (k : Fin (simDim r m)) :
    PolyWF (simDim r m) (simStepPolyAt prog k) := by
  unfold simStepPolyAt
  by_cases h1 : k.val < r + 1
  · simp only [h1, ↓reduceDIte]
    exact polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pConst _ _)
      (polyWF_pMul (polyWF_pMul (polyWF_pMul (polyWF_pMul
        (polyWF_pScale _ (polyWF_actPolyCode prog _)) (polyWF_pNeg (polyWF_pVar _ _)))
        (polyWF_pVar _ _)) (polyWF_pVar _ _)) (polyWF_pVar _ _)))
  · by_cases h2 : k.val < 2 * (r + 1)
    · simp only [h1, h2, ↓reduceDIte]
      exact polyWF_pAdd (polyWF_pVar _ _) (polyWF_pMul (polyWF_pVar _ _)
        (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pVar _ _)))
          (polyWF_pMul (polyWF_pVar _ _) (polyWF_bistablePolyCode (polyWF_pVar _ _)))))
    · by_cases h3 : k.val < 2 * (r + 1) + (m + 1)
      · simp only [h1, h2, h3, ↓reduceDIte]
        exact polyWF_pAdd (polyWF_pVar _ _) (polyWF_pMul (polyWF_pVar _ _)
          (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_bistablePolyCode (polyWF_pVar _ _)))
            (polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pVar _ _)))))
      · by_cases h4 : k.val < 2 * (r + 1) + 2 * (m + 1)
        · simp only [h1, h2, h3, h4, ↓reduceDIte]
          exact polyWF_pAdd (polyWF_pVar _ _) (polyWF_pMul (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
            (polyWF_pSub (polyWF_nextPolyCode prog _) (polyWF_pVar _ _)))
        · simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hr2 : PolyWF (simDim r m) (pSub (pConst (simDim r m) 1)
              (pAdd (pMul (pVar (simDim r m) (idxC r m)) (pVar (simDim r m) (idxC r m)))
                    (pMul (pVar (simDim r m) (idxS r m)) (pVar (simDim r m) (idxS r m))))) :=
            polyWF_pSub (polyWF_pConst _ _)
              (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
                (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)))
          match k.val - (2 * (r + 1) + 2 * (m + 1)) with
          | 0 => exact polyWF_pSub (polyWF_pVar _ _) (polyWF_pScale _ (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)))
          | 1 => exact polyWF_pSub (polyWF_pVar _ _) (polyWF_pMul (polyWF_pVar _ _) (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)))
          | 2 => exact polyWF_pAdd (polyWF_pVar _ _) (polyWF_pMul (polyWF_pVar _ _)
              (polyWF_pAdd (polyWF_pMul (polyWF_pNeg (polyWF_pVar _ _)) (polyWF_pVar _ _))
                (polyWF_pMul (polyWF_pScale _ (polyWF_pVar _ _)) hr2)))
          | 3 => exact polyWF_pAdd (polyWF_pVar _ _) (polyWF_pMul (polyWF_pVar _ _)
              (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
                (polyWF_pMul (polyWF_pScale _ (polyWF_pVar _ _)) hr2)))
          | 4 => exact polyWF_gatePolyCode r m 1 0 (idxG1 r m)
          | 5 => exact polyWF_gatePolyCode r m 0 1 (idxG2 r m)
          | 6 => exact polyWF_gatePolyCode r m (-1) 0 (idxG3 r m)
          | 7 => exact polyWF_gatePolyCode r m 0 (-1) (idxG4 r m)
          | _ + 8 => exact polyWF_pMul (polyWF_pVar _ _) (polyWF_pAdd (polyWF_pConst _ _)
              (polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pConst _ _))))

lemma eval_nextPolyCode_cast {r m : ℕ} (prog : Fin m → RMInstr r m) (j : Fin (m + 1))
    (x : Fin (simDim r m) → ℚ) :
    ((nextPolyCode prog j).eval x : ℝ) =
      nextPoly prog (fun l => (x (idxQ r m l) : ℝ)) (fun l => (x (idxZ r m l) : ℝ)) j := by
  unfold nextPolyCode nextPoly
  rw [eval_pAdd, eval_pFinSum]
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    cases prog u with
    | inc _ nxt =>
      by_cases hj : j = nxt <;> simp [hj, eval_pVar, eval_pZero]
    | decJz reg onZ onP =>
      rw [eval_pAdd]; push_cast
      congr 1
      · by_cases hj : j = onZ
        · simp [hj, eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _), eval_pVar]
        · simp [hj, eval_pZero]
      · by_cases hj : j = onP
        · simp [hj, eval_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pConst _ _) (polyWF_pVar _ _)),
            eval_pSub, eval_pConst, eval_pVar]
        · simp [hj, eval_pZero]
  · by_cases hj : j = Fin.last m <;> simp [hj, eval_pVar, eval_pZero]

lemma eval_actPolyCode_cast {r m : ℕ} (prog : Fin m → RMInstr r m) (i : Fin (r + 1))
    (x : Fin (simDim r m) → ℚ) :
    ((actPolyCode prog i).eval x : ℝ) =
      actPoly prog (fun l => (x (idxQ r m l) : ℝ)) (fun l => (x (idxZ r m l) : ℝ)) i := by
  unfold actPolyCode actPoly
  rw [eval_pFinSum]
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  cases prog u with
  | inc reg _ =>
    by_cases hi : i = reg <;> simp [hi, eval_pVar, eval_pZero]
  | decJz reg _ _ =>
    by_cases hi : i = reg
    · simp [hi, eval_pNeg, eval_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pConst _ _) (polyWF_pVar _ _)),
        eval_pSub, eval_pConst, eval_pVar]
    · simp [hi, eval_pZero]

lemma eval_gatePolyCode_cast (r m : ℕ) (a b : ℚ) (gIdx : Fin (simDim r m))
    (x : Fin (simDim r m) → ℚ) :
    ((gatePolyCode r m a b gIdx).eval x : ℝ) =
      (x gIdx : ℝ) + (x (idxH r m) : ℝ) * (x gIdx : ℝ) * (1 - (x gIdx : ℝ)) *
        (((a : ℝ) * (-(x (idxS r m) : ℝ)) + (b : ℝ) * (x (idxC r m) : ℝ)) +
         ((a : ℝ) * (x (idxC r m) : ℝ) + (b : ℝ) * (x (idxS r m) : ℝ) - 4 / 5)) := by
  unfold gatePolyCode
  have hwf_drive : PolyWF (simDim r m) (pAdd (pAdd (pScale a (pNeg (pVar (simDim r m) (idxS r m))))
      (pScale b (pVar (simDim r m) (idxC r m))))
      (pSub (pAdd (pScale a (pVar (simDim r m) (idxC r m)))
        (pScale b (pVar (simDim r m) (idxS r m)))) (pConst (simDim r m) (4 / 5)))) :=
    polyWF_pAdd
      (polyWF_pAdd (polyWF_pScale _ (polyWF_pNeg (polyWF_pVar _ _))) (polyWF_pScale _ (polyWF_pVar _ _)))
      (polyWF_pSub (polyWF_pAdd (polyWF_pScale _ (polyWF_pVar _ _)) (polyWF_pScale _ (polyWF_pVar _ _)))
        (polyWF_pConst _ _))
  rw [eval_pAdd, eval_pMul (polyWF_pMul (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
      (polyWF_pSub (polyWF_pConst _ _) (polyWF_pVar _ _))) hwf_drive,
    eval_pMul (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)) (polyWF_pSub (polyWF_pConst _ _) (polyWF_pVar _ _)),
    eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _),
    eval_pSub, eval_pAdd, eval_pAdd, eval_pSub, eval_pAdd,
    eval_pScale, eval_pScale, eval_pScale, eval_pScale, eval_pNeg, eval_pConst, eval_pConst,
    eval_pVar, eval_pVar, eval_pVar, eval_pVar]
  push_cast; ring

lemma eval_bistablePolyCode_cast (r m : ℕ) {u : PolynomialCode} (hu : PolyWF (simDim r m) u)
    (x : Fin (simDim r m) → ℚ) :
    ((bistablePolyCode r m u).eval x : ℝ) =
      (u.eval x : ℝ) * (1 - (u.eval x : ℝ)) * (2 * (u.eval x : ℝ) - 1) := by
  unfold bistablePolyCode
  rw [eval_pMul (polyWF_pMul hu (polyWF_pSub (polyWF_pConst _ _) hu))
      (polyWF_pSub (polyWF_pScale _ hu) (polyWF_pConst _ _)),
    eval_pMul hu (polyWF_pSub (polyWF_pConst _ _) hu),
    eval_pSub, eval_pSub, eval_pScale, eval_pConst]
  push_cast; ring

/-! ### Initial state encoding and rational approximation of `e^{-6n}` -/

def approxNegExp6 (n : ℕ) : RationalCode :=
  let k := 600 * n + 1
  (Int.ofNat (k ^ (6 * k * n)), (k + 1) ^ (6 * k * n) - 1)

lemma approxNegExp6_spec (n : ℕ) :
    0 < ((approxNegExp6 n).value : ℝ) ∧
    |Real.log ((approxNegExp6 n).value : ℝ) + 6 * (n : ℝ)| ≤ 1 / 100 := by
  unfold approxNegExp6 RationalCode.value
  dsimp only
  set k : ℕ := 600 * n + 1
  set e : ℕ := 6 * k * n
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have hden_pos : 0 < (k + 1) ^ e := pow_pos (Nat.succ_pos k) e
  have hsucc : ((k + 1) ^ e - 1).succ = (k + 1) ^ e := Nat.succ_pred_eq_of_pos hden_pos
  rw [hsucc]
  have hval_eq : (((Int.ofNat (k ^ e) : ℚ) / (((k + 1) ^ e : ℕ) : ℚ) : ℚ) : ℝ) =
      ((k : ℝ) / ((k : ℝ) + 1)) ^ e := by
    simp only [Int.ofNat_eq_natCast]
    push_cast
    rw [div_pow]
  rw [hval_eq]
  have hpos : 0 < ((k : ℝ) / ((k : ℝ) + 1)) ^ e := pow_pos (div_pos hk_pos hk1_pos) e
  refine ⟨hpos, ?_⟩
  rw [Real.log_pow]
  have hlog_hi : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -1 / ((k : ℝ) + 1) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -1 / ((k : ℝ) + 1) := by
      field_simp [ne_of_gt hk1_pos]; ring
    linarith
  have hlog_lo : -1 / (k : ℝ) ≤ Real.log ((k : ℝ) / ((k : ℝ) + 1)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have hinv : Real.log (((k : ℝ) + 1) / (k : ℝ)) = -Real.log ((k : ℝ) / ((k : ℝ) + 1)) := by
      rw [← Real.log_inv, inv_div]
    have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      field_simp [ne_of_gt hk_pos]; ring
    have hneg : -1 / (k : ℝ) = -(1 / (k : ℝ)) := by ring
    linarith
  have he_eq : (e : ℝ) = 6 * (k : ℝ) * (n : ℝ) := by simp only [e]; push_cast; ring
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hupper : (e : ℝ) * Real.log ((k : ℝ) / ((k : ℝ) + 1)) + 6 * (n : ℝ) ≤ 1 / 100 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_hi he_nn
    have h2 : (e : ℝ) * (-1 / ((k : ℝ) + 1)) + 6 * (n : ℝ) = 6 * (n : ℝ) / ((k : ℝ) + 1) := by
      rw [he_eq]; field_simp [ne_of_gt hk1_pos]; ring
    have h3 : 6 * (n : ℝ) / ((k : ℝ) + 1) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hk1_pos (by norm_num : (0 : ℝ) < 100)]
      have hk_val : (k : ℝ) = 600 * (n : ℝ) + 1 := by simp only [k]; push_cast; ring
      linarith
    linarith
  have hlower : -(1 / 100) ≤ (e : ℝ) * Real.log ((k : ℝ) / ((k : ℝ) + 1)) + 6 * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_lo he_nn
    have h2 : (e : ℝ) * (-1 / (k : ℝ)) + 6 * (n : ℝ) = 0 := by
      rw [he_eq]; field_simp [ne_of_gt hk_pos]; ring
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) := by
  rw [← Primrec.encode_iff]
  refine Primrec.nat_double.of_eq fun n => ?_
  change 2 * n = Encodable.encode (Int.ofNat n)
  rfl

lemma primrec_approxNegExp6 : Primrec approxNegExp6 := by
  have hk : Primrec (fun n : ℕ => 600 * n + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 600) Primrec.id) (Primrec.const 1)
  have he : Primrec (fun n : ℕ => 6 * (600 * n + 1) * n) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 6) hk) Primrec.id
  have hnum : Primrec (fun n : ℕ => Int.ofNat ((600 * n + 1) ^ (6 * (600 * n + 1) * n))) :=
    primrec_int_ofNat.comp (primrec_nat_pow.comp hk he)
  have hden : Primrec (fun n : ℕ => ((600 * n + 1) + 1) ^ (6 * (600 * n + 1) * n) - 1) :=
    Primrec.nat_sub.comp (primrec_nat_pow.comp (Primrec.nat_add.comp hk (Primrec.const 1)) he)
      (Primrec.const 1)
  exact Primrec.pair hnum hden

def simStartTail {r m : ℕ} (RC : RatClockParams m) : List RationalCode :=
  List.ofFn fun idx : Fin (simDim r m - 1) =>
    let k := idx.val + 1
    if k < r + 1 then ratToCode 1
    else if k < 2 * (r + 1) then ratToCode 0
    else if k < 2 * (r + 1) + (m + 1) then
      if k - 2 * (r + 1) = 0 then ratToCode 1 else ratToCode 0
    else if k < 2 * (r + 1) + 2 * (m + 1) then ratToCode 0
    else
      match k - (2 * (r + 1) + 2 * (m + 1)) with
      | 0 => ratToCode RC.h0q
      | 1 => ratToCode RC.om0q
      | 2 => ratToCode (21 / 29)
      | 3 => ratToCode (-20 / 29)
      | 4 => ratToCode RC.g10q
      | 5 => ratToCode RC.g20q
      | 6 => ratToCode RC.g30q
      | 7 => ratToCode RC.g40q
      | _ => ratToCode 1

def simStartList {r m : ℕ} (RC : RatClockParams m) (n : ℕ) : List RationalCode :=
  approxNegExp6 n :: simStartTail (r := r) RC

def simInput {r m : ℕ} (prog : Fin m → RMInstr r m) (RC : RatClockParams m) (n : ℕ) : Input :=
  (simPolys prog, simStartList (r := r) RC n)

lemma simStartList_length {r m : ℕ} (RC : RatClockParams m) (n : ℕ) :
    (simStartList (r := r) RC n).length = simDim r m := by
  simp only [simStartList, simStartTail, List.length_cons, List.length_ofFn]
  unfold simDim; omega

lemma simInput_wellFormed {r m : ℕ} (prog : Fin m → RMInstr r m) (RC : RatClockParams m) (n : ℕ) :
    WellFormed (simInput prog RC n) := by
  unfold WellFormed simInput
  rw [simStartList_length]
  refine ⟨by simp [simPolys], fun p hp => ?_⟩
  simp only [simPolys, List.mem_ofFn] at hp
  rcases hp with ⟨k, rfl⟩
  exact polyWF_simStepPolyAt prog k

lemma computable_simInput {r m : ℕ} (prog : Fin m → RMInstr r m) (RC : RatClockParams m) :
    Computable (simInput prog RC) := by
  have hlist : Primrec (simStartList (r := r) RC) :=
    Primrec.list_cons.comp primrec_approxNegExp6 (Primrec.const (simStartTail (r := r) RC))
  exact (Primrec.pair (Primrec.const (simPolys prog)) hlist).to_comp

/-! ### Orbit correspondence between `step^[k] start` and `(ClockParams, simSeq)` -/

def simStartVec {r m : ℕ} (RC : RatClockParams m) (n : ℕ) (i : Fin (simDim r m)) : ℚ :=
  ((simStartList (r := r) RC n).get (i.cast (simStartList_length RC n).symm)).value

def simStepVec {r m : ℕ} (prog : Fin m → RMInstr r m)
    (x : Fin (simDim r m) → ℚ) (i : Fin (simDim r m)) : ℚ :=
  ((simPolys prog)[i.val]?.getD []).eval x

lemma simStepVec_eq {r m : ℕ} (prog : Fin m → RMInstr r m)
    (x : Fin (simDim r m) → ℚ) (i : Fin (simDim r m)) :
    simStepVec prog x i = (simStepPolyAt prog i).eval x := by
  unfold simStepVec simPolys
  simp [i.isLt]

lemma simOrbit_correspondence {r m : ℕ} (prog : Fin m → RMInstr r m) (RC : RatClockParams m)
    (n : ℕ) :
    let P := RC.toClock
    let x0 : Fin (r + 1) → ℝ := fun i =>
      if i.val = 0 then ((approxNegExp6 n).value : ℝ) else 1
    let orb := fun k => (simStepVec prog)^[k] (simStartVec RC n)
    ∀ k,
      (∀ i, ((orb k) (idxX r m i) : ℝ) = (simSeq prog P x0 k).x i) ∧
      (∀ i, ((orb k) (idxZ r m i) : ℝ) = (simSeq prog P x0 k).z i) ∧
      (∀ j, ((orb k) (idxQ r m j) : ℝ) = (simSeq prog P x0 k).q j) ∧
      (∀ j, ((orb k) (idxP r m j) : ℝ) = (simSeq prog P x0 k).p j) ∧
      (((orb k) (idxH r m) : ℝ) = P.h k) ∧
      (((orb k) (idxOm r m) : ℝ) = P.om k) ∧
      (((orb k) (idxC r m) : ℝ) = P.c k) ∧
      (((orb k) (idxS r m) : ℝ) = P.s k) ∧
      (((orb k) (idxG1 r m) : ℝ) = P.g1 k) ∧
      (((orb k) (idxG2 r m) : ℝ) = P.g2 k) ∧
      (((orb k) (idxG3 r m) : ℝ) = P.g3 k) ∧
      (((orb k) (idxG4 r m) : ℝ) = P.g4 k) ∧
      (((orb k) (idxW r m) : ℝ) = (simSeq prog P x0 k).w) := by
  intro P x0 orb k
  have hget_tail : ∀ (idx : Fin (simDim r m)) (hpos : 0 < idx.val),
      simStartVec RC n idx =
        let kv := idx.val
        (if kv < r + 1 then (1 : ℚ)
        else if kv < 2 * (r + 1) then 0
        else if kv < 2 * (r + 1) + (m + 1) then
          if kv - 2 * (r + 1) = 0 then 1 else 0
        else if kv < 2 * (r + 1) + 2 * (m + 1) then 0
        else
          match kv - (2 * (r + 1) + 2 * (m + 1)) with
          | 0 => RC.h0q
          | 1 => RC.om0q
          | 2 => 21 / 29
          | 3 => -20 / 29
          | 4 => RC.g10q
          | 5 => RC.g20q
          | 6 => RC.g30q
          | 7 => RC.g40q
          | _ => 1) := by
    intro idx hpos
    simp only [simStartVec, List.get_eq_getElem, Fin.val_cast]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have ht_lt : t < simDim r m - 1 := by have := idx.isLt; omega
    have hidx_eq : (simStartList (r := r) RC n)[idx.val]'(by rw [simStartList_length]; exact idx.isLt) =
        (simStartTail (r := r) RC)[t]'(by simp [simStartTail]; omega) := by
      simp only [simStartList, ht, List.getElem_cons_succ]
    rw [hidx_eq]
    simp only [simStartTail, List.getElem_ofFn, show t + 1 = idx.val from ht.symm]
    split_ifs <;> try exact ratToCode_value _
    match idx.val - (2 * (r + 1) + 2 * (m + 1)) with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => exact ratToCode_value _
  induction k with
  | zero =>
    simp only [orb, Function.iterate_zero_apply, simSeq, ClockParams.h, ClockParams.om,
      ClockParams.c, ClockParams.s, ClockParams.g1, ClockParams.g2, ClockParams.g3,
      ClockParams.g4, hSeq, omSeq, cSeq, sSeq, csSeq, gateSeq]
    refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hi : i.val = 0
      · simp only [x0, hi, ↓reduceIte, simStartVec, List.get_eq_getElem, Fin.val_cast]
        have h0 : (idxX r m i).val = 0 := hi
        simp only [simStartList, h0, List.getElem_cons_zero]
      · have hpos : 0 < (idxX r m i).val := by unfold idxX; dsimp; omega
        rw [hget_tail _ hpos]
        simp only [idxX, i.isLt, ↓reduceIte, x0, hi]
        norm_num
    · have hpos : 0 < (idxZ r m i).val := by unfold idxZ; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxZ r m i).val < r + 1 := by unfold idxZ; dsimp; omega
      have h2 : (idxZ r m i).val < 2 * (r + 1) := by unfold idxZ; dsimp; omega
      simp [h1, h2]
    · have hpos : 0 < (idxQ r m j).val := by unfold idxQ; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxQ r m j).val < r + 1 := by unfold idxQ; dsimp; omega
      have h2 : ¬ (idxQ r m j).val < 2 * (r + 1) := by unfold idxQ; dsimp; omega
      have h3 : (idxQ r m j).val < 2 * (r + 1) + (m + 1) := by unfold idxQ; dsimp; omega
      have hsub : (idxQ r m j).val - 2 * (r + 1) = j.val := by unfold idxQ; dsimp; omega
      simp [h1, h2, h3, hsub]
      split_ifs <;> norm_num
    · have hpos : 0 < (idxP r m j).val := by unfold idxP; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxP r m j).val < r + 1 := by unfold idxP; dsimp; omega
      have h2 : ¬ (idxP r m j).val < 2 * (r + 1) := by unfold idxP; dsimp; omega
      have h3 : ¬ (idxP r m j).val < 2 * (r + 1) + (m + 1) := by unfold idxP; dsimp; omega
      have h4 : (idxP r m j).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxP; dsimp; omega
      simp [h1, h2, h3, h4]
    · have hpos : 0 < (idxH r m).val := by unfold idxH; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxH r m).val < r + 1 := by unfold idxH; dsimp; omega
      have h2 : ¬ (idxH r m).val < 2 * (r + 1) := by unfold idxH; dsimp; omega
      have h3 : ¬ (idxH r m).val < 2 * (r + 1) + (m + 1) := by unfold idxH; dsimp; omega
      have h4 : ¬ (idxH r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxH; dsimp; omega
      have hsub : (idxH r m).val - (2 * (r + 1) + 2 * (m + 1)) = 0 := by unfold idxH; dsimp; omega
      simp [h1, h2, h3, h4, hsub, RC.h0_eq, P]
    · have hpos : 0 < (idxOm r m).val := by unfold idxOm; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxOm r m).val < r + 1 := by unfold idxOm; dsimp; omega
      have h2 : ¬ (idxOm r m).val < 2 * (r + 1) := by unfold idxOm; dsimp; omega
      have h3 : ¬ (idxOm r m).val < 2 * (r + 1) + (m + 1) := by unfold idxOm; dsimp; omega
      have h4 : ¬ (idxOm r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxOm; dsimp; omega
      have hsub : (idxOm r m).val - (2 * (r + 1) + 2 * (m + 1)) = 1 := by unfold idxOm; dsimp; omega
      simp [h1, h2, h3, h4, hsub, RC.om0_eq, P]
    · have hpos : 0 < (idxC r m).val := by unfold idxC; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxC r m).val < r + 1 := by unfold idxC; dsimp; omega
      have h2 : ¬ (idxC r m).val < 2 * (r + 1) := by unfold idxC; dsimp; omega
      have h3 : ¬ (idxC r m).val < 2 * (r + 1) + (m + 1) := by unfold idxC; dsimp; omega
      have h4 : ¬ (idxC r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxC; dsimp; omega
      have hsub : (idxC r m).val - (2 * (r + 1) + 2 * (m + 1)) = 2 := by unfold idxC; dsimp; omega
      simp [h1, h2, h3, h4, hsub]
    · have hpos : 0 < (idxS r m).val := by unfold idxS; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxS r m).val < r + 1 := by unfold idxS; dsimp; omega
      have h2 : ¬ (idxS r m).val < 2 * (r + 1) := by unfold idxS; dsimp; omega
      have h3 : ¬ (idxS r m).val < 2 * (r + 1) + (m + 1) := by unfold idxS; dsimp; omega
      have h4 : ¬ (idxS r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxS; dsimp; omega
      have hsub : (idxS r m).val - (2 * (r + 1) + 2 * (m + 1)) = 3 := by unfold idxS; dsimp; omega
      simp [h1, h2, h3, h4, hsub]
    · have hpos : 0 < (idxG1 r m).val := by unfold idxG1; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxG1 r m).val < r + 1 := by unfold idxG1; dsimp; omega
      have h2 : ¬ (idxG1 r m).val < 2 * (r + 1) := by unfold idxG1; dsimp; omega
      have h3 : ¬ (idxG1 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG1; dsimp; omega
      have h4 : ¬ (idxG1 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG1; dsimp; omega
      have hsub : (idxG1 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 4 := by unfold idxG1; dsimp; omega
      simp [h1, h2, h3, h4, hsub, RC.g10_eq, P]
    · have hpos : 0 < (idxG2 r m).val := by unfold idxG2; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxG2 r m).val < r + 1 := by unfold idxG2; dsimp; omega
      have h2 : ¬ (idxG2 r m).val < 2 * (r + 1) := by unfold idxG2; dsimp; omega
      have h3 : ¬ (idxG2 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG2; dsimp; omega
      have h4 : ¬ (idxG2 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG2; dsimp; omega
      have hsub : (idxG2 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 5 := by unfold idxG2; dsimp; omega
      simp [h1, h2, h3, h4, hsub, RC.g20_eq, P]
    · have hpos : 0 < (idxG3 r m).val := by unfold idxG3; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxG3 r m).val < r + 1 := by unfold idxG3; dsimp; omega
      have h2 : ¬ (idxG3 r m).val < 2 * (r + 1) := by unfold idxG3; dsimp; omega
      have h3 : ¬ (idxG3 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG3; dsimp; omega
      have h4 : ¬ (idxG3 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG3; dsimp; omega
      have hsub : (idxG3 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 6 := by unfold idxG3; dsimp; omega
      simp [h1, h2, h3, h4, hsub, RC.g30_eq, P]
    · have hpos : 0 < (idxG4 r m).val := by unfold idxG4; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxG4 r m).val < r + 1 := by unfold idxG4; dsimp; omega
      have h2 : ¬ (idxG4 r m).val < 2 * (r + 1) := by unfold idxG4; dsimp; omega
      have h3 : ¬ (idxG4 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG4; dsimp; omega
      have h4 : ¬ (idxG4 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG4; dsimp; omega
      have hsub : (idxG4 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 7 := by unfold idxG4; dsimp; omega
      simp [h1, h2, h3, h4, hsub, RC.g40_eq, P]
    · have hpos : 0 < (idxW r m).val := by unfold idxW; dsimp; omega
      rw [hget_tail _ hpos]
      have h1 : ¬ (idxW r m).val < r + 1 := by unfold idxW; dsimp; omega
      have h2 : ¬ (idxW r m).val < 2 * (r + 1) := by unfold idxW; dsimp; omega
      have h3 : ¬ (idxW r m).val < 2 * (r + 1) + (m + 1) := by unfold idxW; dsimp; omega
      have h4 : ¬ (idxW r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxW; dsimp; omega
      have hsub : (idxW r m).val - (2 * (r + 1) + 2 * (m + 1)) = 8 := by unfold idxW; dsimp; omega
      simp [h1, h2, h3, h4, hsub]
  | succ k ih =>
    rcases ih with ⟨ihx, ihz, ihq, ihp, ihh, ihom, ihc, ihs, ihg1, ihg2, ihg3, ihg4, ihw⟩
    have hstep : ∀ idx, orb (k + 1) idx = (simStepPolyAt prog idx).eval (orb k) := fun idx => by
      simp only [orb, Function.iterate_succ_apply']
      exact simStepVec_eq prog (orb k) idx
    have hq_fun : (fun l => ((orb k) (idxQ r m l) : ℝ)) = (simSeq prog P x0 k).q := funext ihq
    have hz_fun : (fun l => ((orb k) (idxZ r m l) : ℝ)) = (simSeq prog P x0 k).z := funext ihz
    refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep, simStepPolyAt]
      have h1 : (idxX r m i).val < r + 1 := i.isLt
      simp only [h1, ↓reduceDIte]
      have hfin : (⟨(idxX r m i).val, h1⟩ : Fin (r + 1)) = i := Fin.ext rfl
      rw [hfin]
      rw [eval_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pConst _ _)
        (polyWF_pMul (polyWF_pMul (polyWF_pMul (polyWF_pMul (polyWF_pScale _ (polyWF_actPolyCode prog i))
          (polyWF_pNeg (polyWF_pVar _ _))) (polyWF_pVar _ _)) (polyWF_pVar _ _)) (polyWF_pVar _ _))),
        eval_pSub,
        eval_pMul (polyWF_pMul (polyWF_pMul (polyWF_pMul (polyWF_pScale _ (polyWF_actPolyCode prog i))
          (polyWF_pNeg (polyWF_pVar _ _))) (polyWF_pVar _ _)) (polyWF_pVar _ _)) (polyWF_pVar _ _),
        eval_pMul (polyWF_pMul (polyWF_pMul (polyWF_pScale _ (polyWF_actPolyCode prog i))
          (polyWF_pNeg (polyWF_pVar _ _))) (polyWF_pVar _ _)) (polyWF_pVar _ _),
        eval_pMul (polyWF_pMul (polyWF_pScale _ (polyWF_actPolyCode prog i))
          (polyWF_pNeg (polyWF_pVar _ _))) (polyWF_pVar _ _),
        eval_pMul (polyWF_pScale _ (polyWF_actPolyCode prog i)) (polyWF_pNeg (polyWF_pVar _ _)),
        eval_pScale, eval_pNeg, eval_pConst, eval_pVar, eval_pVar, eval_pVar, eval_pVar, eval_pVar]
      push_cast
      rw [eval_actPolyCode_cast, hq_fun, hz_fun, ihx, ihc, ihg3, ihom, ihh]
      simp only [simSeq, simVarsStep]
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxZ r m i).val < r + 1 := by unfold idxZ; dsimp; omega
      have h2 : (idxZ r m i).val < 2 * (r + 1) := by unfold idxZ; dsimp; omega
      simp only [h1, h2, ↓reduceDIte]
      have hfin : (⟨(idxZ r m i).val - (r + 1), by omega⟩ : Fin (r + 1)) = i := by
        apply Fin.ext; unfold idxZ; dsimp; omega
      rw [hfin]
      rw [eval_pAdd, eval_pMul (polyWF_pVar _ _)
        (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pVar _ _)))
          (polyWF_pMul (polyWF_pVar _ _) (polyWF_bistablePolyCode (polyWF_pVar _ _)))),
        eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pVar _ _)),
        eval_pMul (polyWF_pVar _ _) (polyWF_bistablePolyCode (polyWF_pVar _ _)),
        eval_pSub, eval_pVar, eval_pVar, eval_pVar, eval_pVar, eval_pVar]
      push_cast
      rw [eval_bistablePolyCode_cast r m (polyWF_pVar _ _), eval_pVar, ihz, ihh, ihg1, ihx, ihg2]
      simp only [simSeq, simVarsStep]; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxQ r m j).val < r + 1 := by unfold idxQ; dsimp; omega
      have h2 : ¬ (idxQ r m j).val < 2 * (r + 1) := by unfold idxQ; dsimp; omega
      have h3 : (idxQ r m j).val < 2 * (r + 1) + (m + 1) := by unfold idxQ; dsimp; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hfin : (⟨(idxQ r m j).val - 2 * (r + 1), by omega⟩ : Fin (m + 1)) = j := by
        apply Fin.ext; unfold idxQ; dsimp; omega
      rw [hfin]
      rw [eval_pAdd, eval_pMul (polyWF_pVar _ _)
        (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_bistablePolyCode (polyWF_pVar _ _)))
          (polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pVar _ _)))),
        eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_bistablePolyCode (polyWF_pVar _ _)),
        eval_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pVar _ _)),
        eval_pSub, eval_pVar, eval_pVar, eval_pVar, eval_pVar, eval_pVar]
      push_cast
      rw [eval_bistablePolyCode_cast r m (polyWF_pVar _ _), eval_pVar, ihq, ihh, ihg2, ihg4, ihp]
      simp only [simSeq, simVarsStep]; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxP r m j).val < r + 1 := by unfold idxP; dsimp; omega
      have h2 : ¬ (idxP r m j).val < 2 * (r + 1) := by unfold idxP; dsimp; omega
      have h3 : ¬ (idxP r m j).val < 2 * (r + 1) + (m + 1) := by unfold idxP; dsimp; omega
      have h4 : (idxP r m j).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxP; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      have hfin : (⟨(idxP r m j).val - (2 * (r + 1) + (m + 1)), by omega⟩ : Fin (m + 1)) = j := by
        apply Fin.ext; unfold idxP; dsimp; omega
      rw [hfin]
      rw [eval_pAdd, eval_pMul (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
        (polyWF_pSub (polyWF_nextPolyCode prog j) (polyWF_pVar _ _)),
        eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _), eval_pSub,
        eval_pVar, eval_pVar, eval_pVar]
      push_cast
      rw [eval_nextPolyCode_cast, hq_fun, hz_fun, ihp, ihh, ihg3]
      simp only [simSeq, simVarsStep]
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxH r m).val < r + 1 := by unfold idxH; dsimp; omega
      have h2 : ¬ (idxH r m).val < 2 * (r + 1) := by unfold idxH; dsimp; omega
      have h3 : ¬ (idxH r m).val < 2 * (r + 1) + (m + 1) := by unfold idxH; dsimp; omega
      have h4 : ¬ (idxH r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxH; dsimp; omega
      have hsub : (idxH r m).val - (2 * (r + 1) + 2 * (m + 1)) = 0 := by unfold idxH; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      rw [eval_pSub, eval_pScale, eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _), eval_pVar]
      push_cast; rw [ihh]; simp only [ClockParams.h, hSeq]; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxOm r m).val < r + 1 := by unfold idxOm; dsimp; omega
      have h2 : ¬ (idxOm r m).val < 2 * (r + 1) := by unfold idxOm; dsimp; omega
      have h3 : ¬ (idxOm r m).val < 2 * (r + 1) + (m + 1) := by unfold idxOm; dsimp; omega
      have h4 : ¬ (idxOm r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxOm; dsimp; omega
      have hsub : (idxOm r m).val - (2 * (r + 1) + 2 * (m + 1)) = 1 := by unfold idxOm; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      rw [eval_pSub, eval_pMul (polyWF_pVar _ _) (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)),
        eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _), eval_pVar, eval_pVar]
      push_cast; rw [ihom, ihh]; simp only [ClockParams.om, ClockParams.h, omSeq]; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxC r m).val < r + 1 := by unfold idxC; dsimp; omega
      have h2 : ¬ (idxC r m).val < 2 * (r + 1) := by unfold idxC; dsimp; omega
      have h3 : ¬ (idxC r m).val < 2 * (r + 1) + (m + 1) := by unfold idxC; dsimp; omega
      have h4 : ¬ (idxC r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxC; dsimp; omega
      have hsub : (idxC r m).val - (2 * (r + 1) + 2 * (m + 1)) = 2 := by unfold idxC; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      have hr2 : PolyWF (simDim r m) (pSub (pConst (simDim r m) 1)
          (pAdd (pMul (pVar (simDim r m) (idxC r m)) (pVar (simDim r m) (idxC r m)))
                (pMul (pVar (simDim r m) (idxS r m)) (pVar (simDim r m) (idxS r m))))) :=
        polyWF_pSub (polyWF_pConst _ _)
          (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
            (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)))
      rw [eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_pAdd
          (polyWF_pMul (polyWF_pNeg (polyWF_pVar _ _)) (polyWF_pVar _ _))
          (polyWF_pMul (polyWF_pScale _ (polyWF_pVar _ _)) hr2)),
        eval_pAdd, eval_pMul (polyWF_pNeg (polyWF_pVar _ _)) (polyWF_pVar _ _),
        eval_pMul (polyWF_pScale _ (polyWF_pVar _ _)) hr2,
        eval_pSub, eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _),
        eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _),
        eval_pNeg, eval_pScale, eval_pConst, eval_pVar, eval_pVar, eval_pVar, eval_pVar]
      push_cast; rw [ihc, ihh, ihom, ihs]
      simp only [ClockParams.c, ClockParams.s, ClockParams.h, ClockParams.om, cSeq, sSeq, csSeq]
      ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxS r m).val < r + 1 := by unfold idxS; dsimp; omega
      have h2 : ¬ (idxS r m).val < 2 * (r + 1) := by unfold idxS; dsimp; omega
      have h3 : ¬ (idxS r m).val < 2 * (r + 1) + (m + 1) := by unfold idxS; dsimp; omega
      have h4 : ¬ (idxS r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxS; dsimp; omega
      have hsub : (idxS r m).val - (2 * (r + 1) + 2 * (m + 1)) = 3 := by unfold idxS; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      have hr2 : PolyWF (simDim r m) (pSub (pConst (simDim r m) 1)
          (pAdd (pMul (pVar (simDim r m) (idxC r m)) (pVar (simDim r m) (idxC r m)))
                (pMul (pVar (simDim r m) (idxS r m)) (pVar (simDim r m) (idxS r m))))) :=
        polyWF_pSub (polyWF_pConst _ _)
          (polyWF_pAdd (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
            (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _)))
      rw [eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_pAdd
          (polyWF_pMul (polyWF_pVar _ _) (polyWF_pVar _ _))
          (polyWF_pMul (polyWF_pScale _ (polyWF_pVar _ _)) hr2)),
        eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _),
        eval_pMul (polyWF_pScale _ (polyWF_pVar _ _)) hr2,
        eval_pSub, eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _),
        eval_pMul (polyWF_pVar _ _) (polyWF_pVar _ _),
        eval_pScale, eval_pConst, eval_pVar, eval_pVar, eval_pVar, eval_pVar]
      push_cast; rw [ihs, ihh, ihom, ihc]
      simp only [ClockParams.c, ClockParams.s, ClockParams.h, ClockParams.om, cSeq, sSeq, csSeq]
      ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxG1 r m).val < r + 1 := by unfold idxG1; dsimp; omega
      have h2 : ¬ (idxG1 r m).val < 2 * (r + 1) := by unfold idxG1; dsimp; omega
      have h3 : ¬ (idxG1 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG1; dsimp; omega
      have h4 : ¬ (idxG1 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG1; dsimp; omega
      have hsub : (idxG1 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 4 := by unfold idxG1; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      rw [eval_gatePolyCode_cast, ihg1, ihh, ihc, ihs]
      simp only [ClockParams.g1, ClockParams.h, ClockParams.c, ClockParams.s, gateSeq]
      push_cast; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxG2 r m).val < r + 1 := by unfold idxG2; dsimp; omega
      have h2 : ¬ (idxG2 r m).val < 2 * (r + 1) := by unfold idxG2; dsimp; omega
      have h3 : ¬ (idxG2 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG2; dsimp; omega
      have h4 : ¬ (idxG2 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG2; dsimp; omega
      have hsub : (idxG2 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 5 := by unfold idxG2; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      rw [eval_gatePolyCode_cast, ihg2, ihh, ihc, ihs]
      simp only [ClockParams.g2, ClockParams.h, ClockParams.c, ClockParams.s, gateSeq]
      push_cast; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxG3 r m).val < r + 1 := by unfold idxG3; dsimp; omega
      have h2 : ¬ (idxG3 r m).val < 2 * (r + 1) := by unfold idxG3; dsimp; omega
      have h3 : ¬ (idxG3 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG3; dsimp; omega
      have h4 : ¬ (idxG3 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG3; dsimp; omega
      have hsub : (idxG3 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 6 := by unfold idxG3; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      rw [eval_gatePolyCode_cast, ihg3, ihh, ihc, ihs]
      simp only [ClockParams.g3, ClockParams.h, ClockParams.c, ClockParams.s, gateSeq]
      push_cast; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxG4 r m).val < r + 1 := by unfold idxG4; dsimp; omega
      have h2 : ¬ (idxG4 r m).val < 2 * (r + 1) := by unfold idxG4; dsimp; omega
      have h3 : ¬ (idxG4 r m).val < 2 * (r + 1) + (m + 1) := by unfold idxG4; dsimp; omega
      have h4 : ¬ (idxG4 r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxG4; dsimp; omega
      have hsub : (idxG4 r m).val - (2 * (r + 1) + 2 * (m + 1)) = 7 := by unfold idxG4; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      rw [eval_gatePolyCode_cast, ihg4, ihh, ihc, ihs]
      simp only [ClockParams.g4, ClockParams.h, ClockParams.c, ClockParams.s, gateSeq]
      push_cast; ring
    · rw [hstep, simStepPolyAt]
      have h1 : ¬ (idxW r m).val < r + 1 := by unfold idxW; dsimp; omega
      have h2 : ¬ (idxW r m).val < 2 * (r + 1) := by unfold idxW; dsimp; omega
      have h3 : ¬ (idxW r m).val < 2 * (r + 1) + (m + 1) := by unfold idxW; dsimp; omega
      have h4 : ¬ (idxW r m).val < 2 * (r + 1) + 2 * (m + 1) := by unfold idxW; dsimp; omega
      have hsub : (idxW r m).val - (2 * (r + 1) + 2 * (m + 1)) = 8 := by unfold idxW; dsimp; omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, hsub]
      rw [eval_pMul (polyWF_pVar _ _) (polyWF_pAdd (polyWF_pConst _ _)
          (polyWF_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pConst _ _)))),
        eval_pAdd, eval_pMul (polyWF_pVar _ _) (polyWF_pSub (polyWF_pVar _ _) (polyWF_pConst _ _)),
        eval_pSub, eval_pConst, eval_pConst, eval_pVar, eval_pVar, eval_pVar]
      push_cast; rw [ihw, ihh, ihq]; simp only [simSeq, simVarsStep]

lemma eval_cast_eq {N M : ℕ} (h : M = N) (p : PolynomialCode)
    (x : Fin M → ℚ) (y : Fin N → ℚ) (hxy : ∀ b : Fin N, x (b.cast h.symm) = y b) :
    p.eval x = p.eval y := by
  unfold PolynomialCode.eval
  congr 1
  apply List.map_congr_left
  intro term _
  congr 1
  refine Finset.prod_bij (fun a _ => a.cast h) (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun b _ => ⟨b.cast h.symm, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun a _ => ?_)
  have ha : a = (a.cast h).cast h.symm := Fin.ext rfl
  conv_lhs => rw [ha]
  rw [hxy (a.cast h)]
  simp

lemma boundedOrbit_simInput_iff {r m : ℕ} (prog : Fin m → RMInstr r m) (RC : RatClockParams m)
    (n : ℕ) :
    BoundedOrbit (simInput prog RC n) ↔ ¬ rmHalts prog n := by
  unfold BoundedOrbit
  dsimp only [simInput]
  have hlen : (simStartList (r := r) RC n).length = simDim r m := simStartList_length RC n
  let x0 : Fin (r + 1) → ℝ := fun i =>
    if i.val = 0 then ((approxNegExp6 n).value : ℝ) else 1
  have hx0 : ∀ i, 0 < x0 i ∧ |Real.log (x0 i) + 6 * ((rmInit r m n).2 i : ℝ)| ≤ 1 / 100 := by
    intro i
    by_cases hi : i.val = 0
    · simp only [x0, rmInit, hi, ↓reduceIte]
      exact approxNegExp6_spec n
    · simp only [x0, rmInit, hi, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero, Real.log_one, abs_zero]
      norm_num
  have hcorr := simOrbit_correspondence prog RC n
  have hstep_cast : ∀ (k : ℕ) (i : Fin (simDim r m)),
      ((fun x i => PolynomialCode.eval ((simPolys prog)[i.val]?.getD []) x)^[k]
        (fun i => ((simStartList (r := r) RC n).get i).value)) (i.cast hlen.symm) =
      ((simStepVec prog)^[k] (simStartVec RC n)) i := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      unfold simStepVec
      simp only [Fin.val_cast]
      exact eval_cast_eq hlen _ _ _ ih
  constructor
  · intro ⟨bound, hbound⟩
    refine (sim_bounded_iff_not_rmHalts prog RC.toClock RC.machOk x0 n hx0).mp ⟨(bound : ℝ), fun k => ?_⟩
    have h1 := hbound k ((idxW r m).cast hlen.symm)
    rw [hstep_cast k (idxW r m)] at h1
    have h2 : |(((simStepVec prog)^[k] (simStartVec RC n) (idxW r m) : ℚ) : ℝ)| ≤ (bound : ℝ) := by
      exact_mod_cast h1
    rwa [(hcorr k).2.2.2.2.2.2.2.2.2.2.2.2] at h2
  · intro hnh
    refine ⟨2, fun k idx => ?_⟩
    set j : Fin (simDim r m) := idx.cast hlen
    have hidx : idx = j.cast hlen.symm := Fin.ext rfl
    rw [hidx, hstep_cast k j]
    suffices hR : |(((simStepVec prog)^[k] (simStartVec RC n) j : ℚ) : ℝ)| ≤ (2 : ℝ) by
      exact_mod_cast hR
    have hbox_w := sim_all_coords_bounded_of_not_rmHalts prog RC.toClock RC.machOk x0 n hx0 hnh k
    have hc := hcorr k
    by_cases h1 : j.val < r + 1
    · have hj : j = idxX r m ⟨j.val, h1⟩ := Fin.ext rfl
      rw [hj, hc.1]
      have ⟨hpos, hle⟩ := hbox_w.1.1 ⟨j.val, h1⟩
      rw [abs_of_pos hpos]; exact hle
    · by_cases h2 : j.val < 2 * (r + 1)
      · have hj : j = idxZ r m ⟨j.val - (r + 1), by omega⟩ := Fin.ext (by simp [idxZ]; omega)
        rw [hj, hc.2.1]; exact hbox_w.1.2.1 _
      · by_cases h3 : j.val < 2 * (r + 1) + (m + 1)
        · have hj : j = idxQ r m ⟨j.val - 2 * (r + 1), by omega⟩ := Fin.ext (by simp [idxQ]; omega)
          rw [hj, hc.2.2.1]; exact hbox_w.1.2.2.1 _
        · by_cases h4 : j.val < 2 * (r + 1) + 2 * (m + 1)
          · have hj : j = idxP r m ⟨j.val - (2 * (r + 1) + (m + 1)), by omega⟩ :=
              Fin.ext (by simp [idxP]; omega)
            rw [hj, hc.2.2.2.1]; exact hbox_w.1.2.2.2 _
          · have hlt := j.isLt
            unfold simDim at hlt
            have hoff : j.val - (2 * (r + 1) + 2 * (m + 1)) < 9 := by omega
            match ho : j.val - (2 * (r + 1) + 2 * (m + 1)) with
            | 0 =>
              have hj : j = idxH r m := Fin.ext (by unfold idxH; dsimp; omega)
              rw [hj, hc.2.2.2.2.1]
              have ⟨hp, hl⟩ := RC.toClock.h_pos_le k
              rw [abs_of_pos hp]; linarith [RC.toClock.h0_le]
            | 1 =>
              have hj : j = idxOm r m := Fin.ext (by unfold idxOm; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.1]
              have ⟨op, ol⟩ := RC.toClock.om_pos_le k
              rw [abs_of_pos op]; linarith [RC.toClock.om0_le]
            | 2 =>
              have hj : j = idxC r m := Fin.ext (by unfold idxC; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.2.1]
              have hr2 := (r2Seq_bounds RC.toClock.h0_pos RC.toClock.h0_le
                RC.toClock.om0_pos RC.toClock.om0_le_tenth k).2
              have hsq : (RC.toClock.c k) ^ 2 ≤ 4 := by
                have hs2 : 0 ≤ (sSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 := sq_nonneg _
                have hl : hSeq RC.toClock.h0 k ≤ RC.toClock.h0 := (RC.toClock.h_pos_le k).2
                have hsum : (cSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 +
                    (sSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 =
                    r2Seq RC.toClock.h0 RC.toClock.om0 k := rfl
                change (cSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 ≤ 4
                linarith [RC.toClock.h0_le]
              rw [abs_le]; constructor <;> nlinarith
            | 3 =>
              have hj : j = idxS r m := Fin.ext (by unfold idxS; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.2.2.1]
              have hr2 := (r2Seq_bounds RC.toClock.h0_pos RC.toClock.h0_le
                RC.toClock.om0_pos RC.toClock.om0_le_tenth k).2
              have hsq : (RC.toClock.s k) ^ 2 ≤ 4 := by
                have hc2 : 0 ≤ (cSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 := sq_nonneg _
                have hl : hSeq RC.toClock.h0 k ≤ RC.toClock.h0 := (RC.toClock.h_pos_le k).2
                have hsum : (cSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 +
                    (sSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 =
                    r2Seq RC.toClock.h0 RC.toClock.om0 k := rfl
                change (sSeq RC.toClock.h0 RC.toClock.om0 k) ^ 2 ≤ 4
                linarith [RC.toClock.h0_le]
              rw [abs_le]; constructor <;> nlinarith
            | 4 =>
              have hj : j = idxG1 r m := Fin.ext (by unfold idxG1; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.2.2.2.1]
              have ⟨g0, g1⟩ := gateSeq_unit_interval (a := 1) (b := 0)
                RC.toClock.h0_pos RC.toClock.h0_le RC.toClock.om0_pos RC.toClock.om0_le_tenth
                (by norm_num) RC.toClock.g10_mem k
              rw [abs_of_pos g0]; linarith
            | 5 =>
              have hj : j = idxG2 r m := Fin.ext (by unfold idxG2; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.2.2.2.2.1]
              have ⟨g0, g1⟩ := gateSeq_unit_interval (a := 0) (b := 1)
                RC.toClock.h0_pos RC.toClock.h0_le RC.toClock.om0_pos RC.toClock.om0_le_tenth
                (by norm_num) RC.toClock.g20_mem k
              rw [abs_of_pos g0]; linarith
            | 6 =>
              have hj : j = idxG3 r m := Fin.ext (by unfold idxG3; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.2.2.2.2.2.1]
              have ⟨g0, g1⟩ := gateSeq_unit_interval (a := -1) (b := 0)
                RC.toClock.h0_pos RC.toClock.h0_le RC.toClock.om0_pos RC.toClock.om0_le_tenth
                (by norm_num) RC.toClock.g30_mem k
              rw [abs_of_pos g0]; linarith
            | 7 =>
              have hj : j = idxG4 r m := Fin.ext (by unfold idxG4; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.2.2.2.2.2.2.1]
              have ⟨g0, g1⟩ := gateSeq_unit_interval (a := 0) (b := -1)
                RC.toClock.h0_pos RC.toClock.h0_le RC.toClock.om0_pos RC.toClock.om0_le_tenth
                (by norm_num) RC.toClock.g40_mem k
              rw [abs_of_pos g0]; linarith
            | 8 =>
              have hj : j = idxW r m := Fin.ext (by unfold idxW; dsimp; omega)
              rw [hj, hc.2.2.2.2.2.2.2.2.2.2.2.2]
              exact hbox_w.2
            | _ + 9 => omega

/-- Final reduction: deciding `WellFormed ∧ BoundedOrbit` decides `rmHalts prog` for every RM. -/
theorem computable_rmHalts_of_boundedOrbit
    (hdec : ComputablePred (fun input : Input => WellFormed input ∧ BoundedOrbit input))
    {r m : ℕ} (prog : Fin m → RMInstr r m) :
    ComputablePred (rmHalts prog) := by
  obtain ⟨RC⟩ := exists_rat_clockParams m
  obtain ⟨inst, hc⟩ := hdec
  have hcomp_not : ComputablePred (fun n => ¬ rmHalts prog n) := by
    refine ComputablePred.of_eq
      ⟨fun n => inst (simInput prog RC n), hc.comp (computable_simInput prog RC)⟩ ?_
    intro n
    dsimp only
    rw [and_iff_right (simInput_wellFormed prog RC n), boundedOrbit_simInput_iff]
  exact ComputablePred.of_eq hcomp_not.not fun n => not_not

end MO179413

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179413.main) := by
  intro hdec
  obtain ⟨r, m, prog, hnot⟩ := MO179413.exists_undecidable_rm
  exact hnot (MO179413.computable_rmHalts_of_boundedOrbit hdec prog)
