import OMAStatements.S_mo_352639
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

open OMA.S_mo_352639

namespace OMA.P_mo_352639

section
variable {G T : Type} {g : Grp G} {t : Grp T} (e : CentralZ2Ext G T g t)

def twist (b : Bool) (x : T) : T := t.mul (e.incl b) x

lemma zero_twist (x : T) : twist e false x = x := by
  rw [twist, e.incl_false, t.one_mul]

lemma incl_injective : Function.Injective e.incl := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (e.incl_true_ne (h.symm.trans e.incl_false)).elim
  · exact (e.incl_true_ne (h.trans e.incl_false)).elim
  · rfl

lemma twist_injective (x : T) : Function.Injective (fun b => twist e b x) := by
  intro a b h
  apply incl_injective e
  have h' := congrArg (fun y => t.mul y (t.inv x)) h
  simpa only [twist, t.mul_assoc, t.mul_inv, t.mul_one] using h'

lemma twist_eq (x : T) {a b : Bool} (h : twist e a x = twist e b x) : a = b :=
  twist_injective e x h

lemma twist_twist (a b : Bool) (x : T) :
    twist e a (twist e b x) = twist e (xor a b) x := by
  unfold twist
  rw [← t.mul_assoc, e.incl_mul]

lemma left_twist (a : Bool) (x y : T) :
    t.mul (twist e a x) y = twist e a (t.mul x y) := t.mul_assoc _ _ _

lemma right_twist (a : Bool) (x y : T) :
    t.mul x (twist e a y) = twist e a (t.mul x y) := by
  unfold twist
  rw [← t.mul_assoc, ← e.incl_central, t.mul_assoc]

lemma twist_mul (a b : Bool) (x y : T) :
    t.mul (twist e a x) (twist e b y) = twist e (xor a b) (t.mul x y) := by
  rw [left_twist, right_twist, twist_twist]

lemma proj_twist (b : Bool) (x : T) : e.proj (twist e b x) = e.proj x := by
  rw [twist, e.proj_mul, e.proj_incl, g.one_mul]

lemma factor (x y : T) (h : e.proj x = e.proj y) : ∃ b, x = twist e b y := by
  have hk : e.proj (t.mul x (t.inv y)) = g.one := by
    rw [e.proj_mul, e.proj_inv, h, g.mul_inv]
  obtain ⟨b, hb⟩ := e.ker_exact _ hk
  refine ⟨b, ?_⟩
  rw [twist, ← hb, t.mul_assoc, t.inv_mul, t.mul_one]

lemma parity_three (a b c w : Bool) :
    xor (xor a b) w = c ↔ w = xor b (xor c a) := by
  cases a <;> cases b <;> cases c <;> cases w <;> decide

lemma parity_four (a b c d : Bool) :
    xor a b = xor d c → xor (xor d b) (xor c a) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma obstruction {I : Type} {cov : CechCover I} (c : Cech1Cocycle g cov) :
    ∃ w, IsW2Obstruction g t e c w ∧ IsZ2Cocycle cov w ∧
      (Nonempty (FlagDoubleCoverLift g t e c) ↔ IsZ2Coboundary cov w) := by
  classical
  let s := fun i j => e.sec (c.g i j)
  have sd (i : I) : s i i = t.one := by
    change e.sec (c.g i i) = t.one
    rw [c.diag, e.sec_one]
  have sp (i j : I) : e.proj (s i j) = c.g i j := e.proj_sec _
  have hs (i j k : I) (h : cov.ov3 i j k) :
      ∃ b, t.mul (s i j) (s j k) = twist e b (s i k) := by
    apply factor
    simp only [s, e.proj_mul, e.proj_sec, c.cocycle i j k h]
  let w := fun i j k => if h : cov.ov3 i j k then (hs i j k h).choose else false
  have hw (i j k : I) (h : cov.ov3 i j k) :
      t.mul (s i j) (s j k) = twist e (w i j k) (s i k) := by
    simpa only [w, dif_pos h] using (hs i j k h).choose_spec
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j k h
    change e.incl (w i j k) = t.mul (t.mul (s i j) (s j k)) (t.inv (s i k))
    rw [hw i j k h, twist, t.mul_assoc, t.mul_inv, t.mul_one]
  · intro i j k l hjkl hikl hijl hijk
    apply parity_four
    apply twist_eq e (s i l)
    calc
      _ = t.mul (t.mul (s i j) (s j k)) (s k l) := by
        rw [hw i j k hijk, left_twist, hw i k l hikl, twist_twist]
      _ = t.mul (s i j) (t.mul (s j k) (s k l)) := t.mul_assoc _ _ _
      _ = _ := by rw [hw j k l hjkl, right_twist, hw i j l hijl, twist_twist]
  · have compose (b : I → I → Bool) (i j k : I) (h : cov.ov3 i j k) :
        t.mul (twist e (b i j) (s i j)) (twist e (b j k) (s j k)) =
          twist e (xor (xor (b i j) (b j k)) (w i j k)) (s i k) := by
      rw [twist_mul, hw i j k h, twist_twist]
    constructor
    · rintro ⟨L⟩
      have hf (i j : I) : ∃ b, L.gtilde i j = twist e b (s i j) := by
        apply factor
        rw [L.proj_eq, sp]
      choose b hb using hf
      refine ⟨b, ?_, ?_⟩
      · intro i
        apply twist_eq e (s i i)
        rw [← hb, L.diag, zero_twist, sd]
      · intro i j k h
        apply (parity_three _ _ _ _).mp
        apply twist_eq e (s i k)
        rw [← compose b i j k h, ← hb, ← hb, ← hb, L.cocycle i j k h]
    · rintro ⟨b, bd, bc⟩
      refine ⟨⟨fun i j => twist e (b i j) (s i j), ?_, ?_, ?_⟩⟩
      · intro i j
        rw [proj_twist, sp]
      · intro i
        rw [bd, zero_twist, sd]
      · intro i j k h
        rw [compose b i j k h, (parity_three _ _ _ _).mpr (bc i j k h)]

lemma difference {I : Type} {cov : CechCover I} {c : Cech1Cocycle g cov}
    (L₁ L₂ : FlagDoubleCoverLift g t e c) :
    ∃ z : Cech1Cocycle z2Grp cov,
      (∀ i j, L₂.gtilde i j = twist e (z.g i j) (L₁.gtilde i j)) ∧
      (LiftEquivalent g t e L₁ L₂ ↔ ∃ b : I → Bool, ∀ i j, z.g i j = xor (b i) (b j)) := by
  classical
  have hf (i j : I) : ∃ b, L₂.gtilde i j = twist e b (L₁.gtilde i j) := by
    apply factor
    rw [L₂.proj_eq, L₁.proj_eq]
  choose b hb using hf
  refine ⟨⟨b, ?_, ?_⟩, hb, ?_⟩
  · intro i
    change b i i = false
    apply twist_eq e (L₁.gtilde i i)
    rw [← hb, zero_twist, L₁.diag, L₂.diag]
  · intro i j k h
    change xor (b i j) (b j k) = b i k
    apply twist_eq e (L₁.gtilde i k)
    rw [← L₁.cocycle i j k h, ← twist_mul, ← hb, ← hb, L₂.cocycle i j k h]
    rw [L₁.cocycle i j k h]
    exact hb i k
  · constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, fun i j => twist_injective e (L₁.gtilde i j) ((hb i j).symm.trans (ha i j))⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, fun i j => ?_⟩
      change ∀ i j, b i j = xor (a i) (a j) at ha
      change L₂.gtilde i j = twist e (xor (a i) (a j)) (L₁.gtilde i j)
      rw [← ha, ← hb]

end

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

lemma nonboundary (w : Fin 6 → Fin 6 → Fin 6 → Bool)
    (hw : IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w) :
    ¬ IsZ2Coboundary rp2Cover w := by
  rintro ⟨b, _, hb⟩
  have face (i j k : Fin 6) (v : Bool) (h : rp2Cover.ov3 i j k)
      (hv : z4Ext.incl (w i j k) = z4Ext.incl v) :
      bit (b j k) + (bit (b i k) + bit (b i j)) = bit v := by
    rw [← bit_xor, ← bit_xor, ← hb i j k h, incl_injective z4Ext hv]
  have h012 := face 0 1 2 false (by rfl) ((hw 0 1 2 (by rfl)).trans (by decide))
  have h023 := face 0 2 3 false (by rfl) ((hw 0 2 3 (by rfl)).trans (by decide))
  have h034 := face 0 3 4 true (by rfl) ((hw 0 3 4 (by rfl)).trans (by decide))
  have h045 := face 0 4 5 false (by rfl) ((hw 0 4 5 (by rfl)).trans (by decide))
  have h015 := face 0 1 5 false (by rfl) ((hw 0 1 5 (by rfl)).trans (by decide))
  have h124 := face 1 2 4 false (by rfl) ((hw 1 2 4 (by rfl)).trans (by decide))
  have h235 := face 2 3 5 false (by rfl) ((hw 2 3 5 (by rfl)).trans (by decide))
  have h134 := face 1 3 4 false (by rfl) ((hw 1 3 4 (by rfl)).trans (by decide))
  have h245 := face 2 4 5 false (by rfl) ((hw 2 4 5 (by rfl)).trans (by decide))
  have h135 := face 1 3 5 false (by rfl) ((hw 1 3 5 (by rfl)).trans (by decide))
  simp only [bit, Bool.false_eq_true, if_false, if_true] at h012 h023 h034 h045 h015 h124 h235 h134 h245 h135
  have bad : (1 : ZMod 2) = 0 := by
    linear_combination (norm := skip) -(h012 + h023 + h034 + h045 + h015 + h124 + h235 + h134 + h245 + h135)
    ring_nf
    try simp [show (2 : ZMod 2) = 0 by decide, show (Nat.rawCast 2 : ZMod 2) = 0 by decide]
  exact (by decide : (1 : ZMod 2) ≠ 0) bad

end OMA.P_mo_352639

open OMA.P_mo_352639

theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  refine ⟨fun _ _ _ _ e _ _ c => obstruction e c, ?_, ?_, ?_⟩
  · intro GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB setup I cov cSO
    refine ⟨fun i j => setup.gs_on_SO _, ?_, ?_, fun L₁ L₂ => difference setup.extSO L₁ L₂⟩
    · intro L
      exact ⟨⟨fun i j => setup.inclSpin (L.trans i j),
        fun i j => (setup.incl_compat _).trans (congrArg setup.inclSO (L.proj_trans i j)),
        fun i => (congrArg setup.inclSpin (L.diag i)).trans setup.inclSpin_one,
        fun i j k h => (setup.inclSpin_mul _ _).symm.trans
          (congrArg setup.inclSpin (L.cocycle i j k h))⟩⟩
    · intro L
      exact ⟨⟨L.gtilde, L.proj_eq, L.diag, L.cocycle, fun _ _ _ _ => (gSpin.mul_assoc _ _ _).symm⟩⟩
  · intro GLP GLPt W gGL gGLt gW ext rho h₁ h₂ I cov cGL L
    refine ⟨⟨fun i j => rho (L.gtilde i j), ?_, ?_⟩, fun _ _ => rfl⟩
    · intro i
      rw [L.diag, h₁]
    · intro i j k h
      rw [← h₂, L.cocycle i j k h]
  · obtain ⟨w, hw, _, hlift⟩ := obstruction z4Ext witnessNonSpinCocycle
    have noLift : ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) :=
      fun h => nonboundary w hw (hlift.mp h)
    exact ⟨⟨⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩⟩,
      ⟨⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ => (z4Grp.mul_assoc _ _ _).symm⟩⟩,
      nonboundary, noLift, fun ⟨L⟩ => noLift ⟨⟨L.trans, L.proj_trans, L.diag, L.cocycle⟩⟩⟩
