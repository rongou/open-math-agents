import OMAStatements.S_arxiv_2209_04910
import Mathlib

private lemma nz (F : Type) [Field F] [Fintype F] (p : ℕ) (hp : p.Prime) (h : ¬ p ∣ Fintype.card F) : (p : F) ≠ 0 := by
  intro hz
  letI := (CharP.charP_iff_prime_eq_zero hp).2 hz
  exact h ((CharP.cast_eq_zero_iff F p _).1 (Nat.cast_card_eq_zero F))

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main := by
  classical
  intro F _ _ _ ho
  have h2 : (2:F) ≠ 0 := nz F 2 Nat.prime_two (by omega)
  constructor
  · intro hq x hx
    have h3 : (3:F) ≠ 0 := nz F 3 Nat.prime_three (by omega)
    let y := (3*x-1)/2
    have hy : y^2+y+1=0 := by
      dsimp [y]; field_simp; linear_combination 3*hx
    have hy0 : y ≠ 0 := by intro e; simp [e] at hy
    have hy1 : y ≠ 1 := by intro e; rw [e] at hy; exact h3 (by linear_combination hy)
    let u := Units.mk0 y hy0
    have hu : orderOf u = 3 := by
      apply orderOf_eq_prime
      · apply Units.ext; change y^3=1; linear_combination (y-1)*hy
      · intro e; exact hy1 (congrArg Units.val e)
    have hd := orderOf_dvd_card (x := u)
    rw [hu,Fintype.card_units] at hd
    omega
  · intro hq
    have h3 : (3:F) ≠ 0 := nz F 3 Nat.prime_three (by omega)
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 (by rw [Fintype.card_units]; omega)
    obtain ⟨hc,hn⟩ := orderOf_eq_prime_iff.mp hu
    let y : F := u
    have hc' : y^3=1 := congrArg Units.val hc
    have hn' : y-1 ≠ 0 := sub_ne_zero.mpr (fun e => hn (Units.ext e))
    have hf : (y-1)*(y^2+y+1)=0 := by linear_combination hc'
    have hy := (mul_eq_zero.mp hf).resolve_left hn'
    let a := (2*y+1)/3
    have ha : 3*a^2+1=0 := by dsimp [a]; field_simp; linear_combination 4*hy
    have ha0 : a ≠ 0 := by intro e; simp [e] at ha
    have he : (Finset.univ.filter (fun x : F => 3*x^2+1=0)) = {a,-a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have h : 3*((x-a)*(x+a))=0 := by linear_combination hx-ha
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3) with e|e
        · exact Or.inl (sub_eq_zero.mp e)
        · exact Or.inr (eq_neg_of_add_eq_zero_left e)
      · rintro (rfl|rfl) <;> simpa using ha
    rw [he,Finset.card_pair]
    intro e
    grind
