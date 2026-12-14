import OMAStatements.S_arxiv_2111_05782
import Mathlib
open OMA.S_arxiv_2111_05782

private lemma twice (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma catP {V : Type} [Quiver V] (f : ∀ {u v : V}, Quiver.Hom u v → ZMod 2) {x y z : V} (p : Quiver.Path x y) (q : Quiver.Path y z) : pathParity f (p.comp q) = pathParity f p + pathParity f q := by
  induction q with
  | nil => simp [Quiver.Path.comp, pathParity]
  | cons q e ih => simp [Quiver.Path.comp, pathParity, ih, add_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  classical
  intro V Q S T f g cover
  constructor
  · rintro ⟨h,hb,he⟩
    have tel {x y : V} (p : Quiver.Path x y) : pathParity g p = pathParity f p + h x + h y := by
      induction p with
      | nil => simp [pathParity, twice]
      | @cons b c p e ih => rw [pathParity,pathParity,ih,he]; linear_combination twice (h b)
    constructor
    · intro s t hs ht p
      simp [tel p,hb s (Or.inl hs),hb t (Or.inr ht)]
    · intro v p
      rw [tel,add_assoc,twice,add_zero]
  · rintro ⟨test,_⟩
    let R := fun v => ∃ s, S s ∧ Nonempty (Quiver.Path s v)
    let h := fun v => if hr : R v then pathParity g hr.choose_spec.2.some - pathParity f hr.choose_spec.2.some else 0
    have valP {s v t : V} (hs : S s) (ht : T t) (p : Quiver.Path s v) (q : Quiver.Path v t) : h v = pathParity g p - pathParity f p := by
      have hr : R v := ⟨s,hs,⟨p⟩⟩
      simp only [h,dif_pos hr]
      have A := test _ _ hr.choose_spec.1 ht (hr.choose_spec.2.some.comp q)
      have B := test _ _ hs ht (p.comp q)
      simp only [catP] at A B
      linear_combination B - A
    refine ⟨h,?_,?_⟩
    · intro v hv
      by_cases hr : R v
      · rcases hv with hs|ht
        · by_cases out : ∃ t, T t ∧ Nonempty (Quiver.Path v t)
          · obtain ⟨t,ht,⟨q⟩⟩ := out
            simpa [pathParity] using valP hs ht Quiver.Path.nil q
          · simp only [h,dif_pos hr]
            have aux {x y : V} (p : Quiver.Path x y) (hn : ¬ ∃ t, T t ∧ Nonempty (Quiver.Path y t)) : pathParity g p - pathParity f p = 0 := by
              cases p with
              | nil => simp [pathParity]
              | cons p e => obtain ⟨s,t,_,ht,_,q⟩ := cover _ _ e; exact (hn ⟨t,ht,q⟩).elim
            exact aux _ out
        · simp [h,hr,test _ _ hr.choose_spec.1 ht hr.choose_spec.2.some]
      · simp [h,hr]
    · intro u v e
      obtain ⟨s,t,hs,ht,⟨p⟩,⟨q⟩⟩ := cover u v e
      rw [valP hs ht p ((Quiver.Path.nil.cons e).comp q),valP hs ht (p.cons e) q,pathParity,pathParity]
      linear_combination twice (pathParity f p) - twice (pathParity g p)
