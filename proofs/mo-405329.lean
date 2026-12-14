import OMAStatements.S_mo_405329

open OMA.S_mo_405329

namespace MO405329

universe u

variable {D : Site.{u}} {X : Type u} {A : Charts D X}

lemma generated_contains {U : D.Obj} {p : D.pts U → X}
    (hp : A U p) : generated D A U p := by
  unfold generated
  apply D.enlarge (D.top U)
  intro V f hf _
  exact ⟨U, f, p, hf, hp, rfl⟩

lemma generated_restriction {U V : D.Obj} {p : D.pts U → X}
    {f : D.pts V → D.pts U} (hp : generated D A U p) (hf : D.arr V U f) :
    generated D A V (p ∘ f) := by
  unfold generated at hp ⊢
  apply D.enlarge (D.pull hf hp)
  intro W g _ hg
  exact hg

lemma generated_locality {U : D.Obj} {p : D.pts U → X}
    {S : ∀ V, (D.pts V → D.pts U) → Prop} (hS : D.cover U S)
    (hp : ∀ V f, D.arr V U f → S V f → generated D A V (p ∘ f)) :
    generated D A U p := by
  unfold generated at hp ⊢
  exact D.trans hS hp

lemma atlas_hits (hA : atlas D A) (x : X) :
    ∃ (U : D.Obj) (p : D.pts U → X), A U p ∧ ∃ y, p y = x := by
  classical
  by_contra hx
  let k₀ : X → ULift.{u} Bool := fun _ => ⟨false⟩
  let k₁ : X → ULift.{u} Bool := fun z => if z = x then ⟨true⟩ else ⟨false⟩
  obtain ⟨k, _, hu⟩ := hA (ULift.{u} Bool) (fun _ _ _ _ => ⟨false⟩) (by
    intros
    rfl)
  have h₀ : k₀ = k := hu k₀ (by
    intro U p hp
    rfl)
  have h₁ : k₁ = k := hu k₁ (by
    intro U p hp
    funext y
    have hne : p y ≠ x := fun hy => hx ⟨U, p, hp, y, hy⟩
    simp [k₁, hne])
  have he : (ULift.up true : ULift.{u} Bool) = ULift.up false := by
    simpa [k₁, k₀] using congrFun (h₁.trans h₀.symm) x
  cases congrArg ULift.down he

lemma plots_atlas (hP : plots D A) : atlas D A := by
  intro Y c hc
  let t : D.pts D.point := @default _ D.one.toInhabited
  let k : X → Y := fun x => c D.point (fun _ => x) (hP.1 x) t
  refine ⟨k, ?_, ?_⟩
  · intro U p hp
    funext y
    have he := hc D.point U (fun _ => p y) p (hP.1 (p y)) hp
      (fun _ => y) (D.const U y) rfl
    exact congrFun he t
  · intro l hl
    funext x
    exact congrFun (hl D.point (fun _ => x) (hP.1 x)) t

lemma plots_generated_eq (hP : plots D A) : generated D A = A := by
  funext U p
  apply propext
  constructor
  · intro hp
    unfold generated at hp
    apply hP.2.2 U p _ hp
    intro V f _ hf
    obtain ⟨W, g, q, hg, hq, he⟩ := hf
    rw [he]
    exact hP.2.1 W V q g hq hg
  · exact generated_contains

lemma atlas_generated_plots (hA : atlas D A) : plots D (generated D A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨U, p, hp, y, hy⟩ := atlas_hits hA x
    have he : (fun _ : D.pts D.point => x) = p ∘ (fun _ => y) := by
      funext z
      exact hy.symm
    rw [he]
    exact generated_restriction (generated_contains hp) (D.const U y)
  · intro U V p f hp hf
    exact generated_restriction hp hf
  · intro U p S hS hp
    exact generated_locality hS hp

end MO405329

theorem OMA.solution : type_of% @OMA.S_mo_405329.main := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · intro X P hP
    exact ⟨MO405329.plots_atlas hP, MO405329.plots_generated_eq hP⟩
  · intro X A hA
    have hP := MO405329.atlas_generated_plots hA
    exact ⟨hP, MO405329.plots_atlas hP, MO405329.plots_generated_eq hP⟩
  · intro X Y A B h
    constructor
    · intro hAB U p hp
      unfold generated at hp
      apply MO405329.generated_locality hp
      intro V f _ hf
      obtain ⟨W, g, q, hg, hq, he⟩ := hf
      change generated _ B V (h ∘ (p ∘ f))
      rw [he]
      exact MO405329.generated_restriction (hAB W q hq) hg
    · intro H U p hp
      exact H U p (MO405329.generated_contains hp)
