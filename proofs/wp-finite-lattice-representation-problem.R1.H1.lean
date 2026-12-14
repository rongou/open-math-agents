import OMAReductions.R_wp_finite_lattice_representation_problem_R1

/-!
# Finite lattice representation problem, step R1.H1 (finite chains)

Credit: @bigdegenenergy

Carrier: the chain `L` itself. Operations: every deflationary unary map `g` (that is, `g z ≤ z`).
The congruences are exactly the relations `seg a`. Each `seg a` collapses the down-set `{z | z ≤ a}`.
-/

namespace OMA.H1Proof_wp_flrp
open OMA.S_wp_finite_lattice_representation_problem

/-- Collapse the initial segment below `a`. -/
def seg {L : Type} [Lattice L] (a : L) : Setoid L where
  r x y := x = y ∨ (x ≤ a ∧ y ≤ a)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1⟩
    · rintro x y z (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨h1', h2'⟩
      · subst h'; exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2'⟩

end OMA.H1Proof_wp_flrp

open OMA.S_wp_finite_lattice_representation_problem OMA.H1Proof_wp_flrp in
theorem OMA.solution : OMA.R_wp_finite_lattice_representation_problem_R1.H1 := by
  intro L _ _ _ htot
  classical
  letI : Fintype L := Fintype.ofFinite L
  let ι := {g : L → L // ∀ z, g z ≤ z}
  let ar : ι → ℕ := fun _ => 1
  let op : ∀ i, (Fin (ar i) → L) → L := fun i x => i.1 (x ⟨0, Nat.zero_lt_one⟩)
  have hcong : ∀ a : L, IsCongruence ar op (seg a) := by
    intro a i x y hxy
    rcases hxy ⟨0, Nat.zero_lt_one⟩ with h | ⟨h1, h2⟩
    · exact Or.inl (congrArg i.1 h)
    · exact Or.inr ⟨(i.2 _).trans h1, (i.2 _).trans h2⟩
  let f : L → {r : Setoid L // IsCongruence ar op r} := fun a => ⟨seg a, hcong a⟩
  have hle : ∀ a b : L, f a ≤ f b ↔ a ≤ b := by
    intro a b
    constructor
    · intro h
      have h' : seg a ≤ seg b := h
      rcases htot a b with hab | hba
      · exact hab
      · have hs : seg b b a := h' (show seg a b a from Or.inr ⟨hba, le_rfl⟩)
        rcases hs with e | ⟨_, h2⟩
        · exact le_of_eq e.symm
        · exact h2
    · intro hab
      show seg a ≤ seg b
      intro x y hxy
      rcases hxy with e | ⟨h1, h2⟩
      · exact Or.inl e
      · exact Or.inr ⟨h1.trans hab, h2.trans hab⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨θ, hθ⟩
    have hne : (Finset.univ : Finset L).Nonempty := Finset.univ_nonempty
    let m : L := Finset.univ.inf' hne id
    have hm : ∀ z, m ≤ z := fun z => Finset.inf'_le id (Finset.mem_univ z)
    have key : ∀ y t x : L, t ≤ y → x ≠ y → θ x y → θ m t := by
      intro y t x hty hxy h
      let g : ι := ⟨fun z => if z = y then t else m, fun z => by
        show (if z = y then t else m) ≤ z
        split_ifs with hz
        · rw [hz]; exact hty
        · exact hm z⟩
      have this : θ (if x = y then t else m) (if y = y then t else m) :=
        hθ g (fun _ => x) (fun _ => y) (fun _ => h)
      rw [if_neg hxy, if_pos rfl] at this
      exact this
    let C : Finset L := Finset.univ.filter (fun z => θ z m)
    have hCne : C.Nonempty := ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, θ.iseqv.refl m⟩⟩
    let a : L := C.sup' hCne id
    have hclosed : ∀ x ∈ {z | θ z m}, ∀ y ∈ {z | θ z m}, x ⊔ y ∈ {z | θ z m} := by
      intro x hx y hy
      rcases htot x y with h | h
      · rw [sup_of_le_right h]; exact hy
      · rw [sup_of_le_left h]; exact hx
    have haC : θ a m :=
      Finset.sup'_mem {z | θ z m} hclosed C hCne id (fun i hi => (Finset.mem_filter.1 hi).2)
    have hlea : ∀ z, θ z m → z ≤ a := by
      intro z hz
      have hzC : z ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩
      have := Finset.le_sup' (s := C) id hzC
      exact this
    have down : ∀ x, x ≤ a → θ x m := by
      intro x hx
      by_cases ham : a = m
      · have : x = m := le_antisymm (ham ▸ hx) (hm x)
        subst this; exact θ.iseqv.refl _
      · exact θ.iseqv.symm (key a x m hx (Ne.symm ham) (θ.iseqv.symm haC))
    refine ⟨a, Subtype.ext ?_⟩
    show seg a = θ
    apply Setoid.ext
    intro x y
    constructor
    · rintro (e | ⟨hx, hy⟩)
      · subst e; exact θ.iseqv.refl _
      · exact θ.iseqv.trans (down x hx) (θ.iseqv.symm (down y hy))
    · intro h
      by_cases hxy : x = y
      · exact Or.inl hxy
      · rcases htot x y with hl | hl
        · have h1 := key y x x hl hxy h
          have h2 := key y y x le_rfl hxy h
          exact Or.inr ⟨hlea x (θ.iseqv.symm h1), hlea y (θ.iseqv.symm h2)⟩
        · have hs := θ.iseqv.symm h
          have h1 := key x y y hl (Ne.symm hxy) hs
          have h2 := key x x y le_rfl (Ne.symm hxy) hs
          exact Or.inr ⟨hlea x (θ.iseqv.symm h2), hlea y (θ.iseqv.symm h1)⟩
  have hinj : Function.Injective f := fun a b h =>
    le_antisymm ((hle a b).1 h.le) ((hle b a).1 h.ge)
  exact ⟨L, inferInstance, ι, ar, op, ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := fun {a b} => hle a b }⟩⟩
