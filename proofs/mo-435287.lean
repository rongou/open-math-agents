import OMAStatements.S_mo_435287
import Mathlib

-- Problem: mo-435287
-- Upstream: https://mathoverflow.net/questions/435287
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_435287

open OMA.S_mo_435287
open ModalFormula

def formCode : ArithFormula → Nat
  | .prf _ n => n + 1
  | _ => 0

def listCode : List ArithFormula → Nat
  | [] => 0
  | a :: p => formCode a + listCode p + 1

theorem form_lt_list (a : ArithFormula) (p : List ArithFormula) (ha : a ∈ p) :
    formCode a < listCode p := by
  induction p with
  | nil => simp at ha
  | cons b p ih =>
    simp only [List.mem_cons] at ha
    simp only [listCode]
    rcases ha with rfl | hp
    · omega
    · have := ih hp
      omega

def coding : MonotoneCoding where
  codeFormula := formCode
  codeProof := listCode
  prf_gt_arg := by intro c n; simp [formCode]
  proof_gt_mem := by intro p a h; exact form_lt_list a p h

theorem k4_sound {Γ : ModalFormula → Prop} {F : KripkeFrame}
    (V : Nat → F.W → Prop) (ht : F.IsTransitive)
    (hg : ∀ φ, Γ φ → ∀ w, forces F V w φ)
    {φ : ModalFormula} (hp : ProvK4With Γ φ) :
    ∀ w, forces F V w φ := by
  classical
  induction hp with
  | ax_global h => exact hg _ h
  | ax_k a b => intro w; simp only [forces]; exact fun ha _ => ha
  | ax_s a b c => intro w; simp only [forces]; exact fun h g ha => h ha (g ha)
  | ax_efq a =>
    intro w
    simp only [mNot, forces]
    exact fun h => Classical.byContradiction h
  | ax_dist a b =>
    intro w
    simp only [forces]
    exact fun h g u hu => h u hu (g u hu)
  | ax_four a =>
    intro w
    simp only [forces]
    exact fun h u hu v hv => h v (ht w u v hu hv)
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | nec _ ih => intro w u _; exact ih u

theorem lob_valid {F : KripkeFrame} (V : Nat → F.W → Prop)
    (ht : F.IsTransitive) (hwf : F.IsConvWellFounded)
    (a : ModalFormula) (w : F.W) :
    forces F V w (imp (box (imp (box a) a)) (box a)) := by
  simp only [forces]
  intro h u
  induction u using hwf.induction with
  | h u ih =>
    intro hu
    apply h u hu
    intro v hv
    exact ih v hv (ht w u v hu hv)

theorem gl_sound {Γ : ModalFormula → Prop} {F : KripkeFrame}
    (V : Nat → F.W → Prop) (ht : F.IsTransitive) (hwf : F.IsConvWellFounded)
    (hg : ∀ φ, Γ φ → ∀ w, forces F V w φ)
    {φ : ModalFormula} (hp : ProvGLWith Γ φ) :
    ∀ w, forces F V w φ := by
  classical
  induction hp with
  | ax_global h => exact hg _ h
  | ax_k a b => intro w; simp only [forces]; exact fun ha _ => ha
  | ax_s a b c => intro w; simp only [forces]; exact fun h g ha => h ha (g ha)
  | ax_efq a =>
    intro w
    simp only [mNot, forces]
    exact fun h => Classical.byContradiction h
  | ax_dist a b =>
    intro w
    simp only [forces]
    exact fun h g u hu => h u hu (g u hu)
  | ax_four a =>
    intro w
    simp only [forces]
    exact fun h u hu v hv => h v (ht w u v hu hv)
  | ax_lob a => exact lob_valid V ht hwf a
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | nec _ ih => intro w u _; exact ih u

def singleFrame : KripkeFrame where
  W := Unit
  R := fun _ _ => True

def falseVal : Nat → singleFrame.W → Prop := fun _ _ => False

theorem singleTrans : singleFrame.IsTransitive := by
  intro x y z _ _
  trivial

theorem singleAxioms (h c : Nat) (φ : ModalFormula)
    (hφ : CritchUnguardedAxioms h c φ) (w : singleFrame.W) :
    forces singleFrame falseVal w φ := by
  rcases hφ with rfl | rfl | rfl <;>
    simp [mIff, mNot, forces, singleFrame, falseVal]

theorem unguarded (h c : Nat) (p : Nat) :
    ¬ ProvK4With (CritchUnguardedAxioms h c) (atom p) := by
  intro hp
  exact k4_sound falseVal singleTrans (singleAxioms h c) hp ()

theorem not_lob (p : Nat) :
    ¬ ProvK4 (imp (box (imp (box (atom p)) (atom p))) (box (atom p))) := by
  intro hp
  have h := k4_sound falseVal singleTrans (fun _ hf => False.elim hf) hp ()
  simp [forces, singleFrame, falseVal] at h

section

variable {Γ : ModalFormula → Prop}

theorem liftK4 {a : ModalFormula} (b : ModalFormula) (h : ProvK4With Γ a) :
    ProvK4With Γ (imp b a) :=
  ProvK4With.mp (ProvK4With.ax_k a b) h

theorem underK4 {a b c : ModalFormula}
    (h : ProvK4With Γ (imp a (imp b c))) (g : ProvK4With Γ (imp a b)) :
    ProvK4With Γ (imp a c) :=
  ProvK4With.mp (ProvK4With.mp (ProvK4With.ax_s a b c) h) g

theorem transK4 {a b c : ModalFormula}
    (h : ProvK4With Γ (imp a b)) (g : ProvK4With Γ (imp b c)) :
    ProvK4With Γ (imp a c) :=
  underK4 (liftK4 a g) h

theorem boxK4 {a b : ModalFormula} (h : ProvK4With Γ (imp a b)) :
    ProvK4With Γ (imp (box a) (box b)) :=
  ProvK4With.mp (ProvK4With.ax_dist a b) (ProvK4With.nec h)

theorem fixedK4 {x y : ModalFormula}
    (hr : ProvK4With Γ (imp (box y) y))
    (h : ProvK4With Γ (imp x (imp (box x) y)))
    (g : ProvK4With Γ (imp (imp (box x) y) x)) :
    ProvK4With Γ x ∧ ProvK4With Γ y := by
  have h1 := boxK4 h
  have h2 := transK4 h1 (ProvK4With.ax_dist (box x) y)
  have h3 := underK4 h2 (ProvK4With.ax_four x)
  have h4 := transK4 h3 hr
  have hx := ProvK4With.mp g h4
  exact ⟨hx, ProvK4With.mp h4 (ProvK4With.nec hx)⟩

theorem iffK4 {a b : ModalFormula}
    (ha : ProvK4With Γ a) (hb : ProvK4With Γ b) :
    ProvK4With Γ (mIff a b) := by
  have hab := liftK4 a hb
  have hba := liftK4 b ha
  let d := imp (imp a b) (mNot (imp b a))
  have hdn : ProvK4With Γ (imp d (mNot (imp b a))) := by
    apply underK4 _ (liftK4 d hab)
    have h1 := ProvK4With.ax_k d (imp (imp a b) d) (Γ := Γ)
    have h2 := ProvK4With.ax_k d (imp a b) (Γ := Γ)
    exact ProvK4With.mp (ProvK4With.mp
      (ProvK4With.ax_s d (imp (imp a b) d) d) h1) h2
  exact underK4 hdn (liftK4 d hba)

end

end OMA.Aux_mo_435287

theorem OMA.solution : type_of% @OMA.S_mo_435287.main := by
  open OMA.S_mo_435287 OMA.Aux_mo_435287 ModalFormula in
  refine ⟨⟨⟨coding⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro M C p hmem
    have h1 := M.prf_gt_arg (M.codeFormula C) (M.codeProof p)
    have h2 := M.proof_gt_mem p _ hmem
    omega
  · intro F φ ht hp V _
    exact k4_sound V ht (fun _ h => False.elim h) hp
  · intro h c
    exact ⟨unguarded h c c, unguarded h c h⟩
  · intro Γ C hr
    have hr' := boxK4 hr
    refine ⟨?_, ?_, ?_⟩
    · intro Ψ h g
      exact fixedK4 hr h g
    · intro Q h g
      obtain ⟨hq, hc⟩ := fixedK4 hr' h g
      exact ⟨hq, hc, ProvK4With.mp hr hc⟩
    · intro Ψ Q h g h' g'
      exact iffK4 (fixedK4 hr h g).1 (fixedK4 hr' h' g').1
  · intro F φ ht hwf hp V _
    exact gl_sound V ht hwf (fun _ h => False.elim h) hp
  · intro p
    exact ⟨ProvGLWith.ax_lob _, not_lob p⟩
  · intro Γ H C h
    have hb := ProvGLWith.mp (ProvGLWith.ax_lob H) (ProvGLWith.nec h)
    have hh := ProvGLWith.mp h hb
    exact ⟨hh, fun g k => ProvGLWith.mp k (ProvGLWith.mp g hh)⟩
