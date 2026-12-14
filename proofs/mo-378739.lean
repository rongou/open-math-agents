import OMAStatements.S_mo_378739

namespace OMAH
open OMA.S_mo_378739
open scoped ContDiff

lemma ld_quad {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (z v : E) (A B C : ℝ)
    (h : ∀ t : ℝ, f (z + t • v) = A + B*t + C*t^2) : lineDeriv ℝ f z v = B := by
  have hd : HasDerivAt (fun t : ℝ => A + B*t + C*t^2) B 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul B).const_add A).add
      ((hasDerivAt_pow 2 (0:ℝ)).const_mul C)
    have e : (fun t : ℝ => A + B*t + C*t^2) = ((fun x => A + B * id x) + fun y => C * y ^ 2) := by
      funext t; simp
    rw [e]
    exact this.congr_deriv (by simp)
  have : HasLineDerivAt ℝ f B z v := by
    unfold HasLineDerivAt; rw [show (fun t:ℝ => f (z + t • v)) = _ from funext h]; exact hd
  exact this.lineDeriv

abbrev a : Sym (Fin 2) 2 := pairIndex 0 0
abbrev b : Sym (Fin 2) 2 := pairIndex 1 1
abbrev c : Sym (Fin 2) 2 := pairIndex 0 1

noncomputable def L : Jet2 2 1 → ℝ := fun z => z.2 0 a * z.2 0 b - z.2 0 c ^ 2

lemma hab : a ≠ b := by decide
lemma hac : a ≠ c := by decide
lemma hbc : b ≠ c := by decide
lemma hc' : pairIndex (1 : Fin 2) 0 = c := by decide
lemma hs1 : Sym.cons (0:Fin 2) (Sym.cons 0 b) = Sym.cons 1 (Sym.cons 1 a) := by decide
lemma hs2 : Sym.cons (0:Fin 2) (Sym.cons 1 c) = Sym.cons 1 (Sym.cons 1 a) := by decide
lemma hs3 : Sym.cons (1:Fin 2) (Sym.cons 0 c) = Sym.cons 1 (Sym.cons 1 a) := by decide

lemma pY : partialY 0 L = fun _ => 0 := by
  funext z; unfold partialY
  apply ld_quad (A := L z) (C := 0); intro t; simp [L]

lemma pP (i : Fin 2) : partialP 0 i L = fun _ => 0 := by
  funext z; unfold partialP
  apply ld_quad (A := L z) (C := 0); intro t; simp [L]

lemma q00 : partialQ 0 0 0 L = fun z => z.2 0 b := by
  funext z; unfold partialQ
  apply ld_quad (A := L z) (C := 0); intro t
  simp [L, hab, hac]; ring

lemma q11 : partialQ 0 1 1 L = fun z => z.2 0 a := by
  funext z; unfold partialQ
  apply ld_quad (A := L z) (C := 0); intro t
  simp [L, hab, hbc.symm]; ring

lemma q01 : partialQ 0 0 1 L = fun z => - z.2 0 c := by
  funext z; unfold partialQ
  apply ld_quad (A := L z) (C := -1/4); intro t
  simp [L, hac, hbc]; ring

lemma q10 : partialQ 0 1 0 L = fun z => - z.2 0 c := by
  funext z; unfold partialQ
  rw [hc']
  apply ld_quad (A := L z) (C := -1/4); intro t
  simp [L, hac, hbc]; ring

lemma t2 (j : Fin 2) (d : Sym (Fin 2) 2) (κ : ℝ) :
    total2 j (fun z : Jet2 2 1 => κ * z.2 0 d) = fun z => κ * z.2 0 (Sym.cons j d) := by
  funext z; unfold total2
  apply ld_quad (A := κ * z.1.2 0 d) (C := 0); intro t
  simp [totalDirection]; ring

lemma t3 (j : Fin 2) (d : Sym (Fin 2) 3) (κ : ℝ) :
    total3 j (fun z : Jet3 2 1 => κ * z.2 0 d) = fun z => κ * z.2 0 (Sym.cons j d) := by
  funext z; unfold total3
  apply ld_quad (A := κ * z.1.2 0 d) (C := 0); intro t
  simp; ring

lemma t2c (j : Fin 2) : total2 j (fun _ : Jet2 2 1 => (0:ℝ)) = fun _ => 0 := by
  funext z; unfold total2
  apply ld_quad (A := 0) (C := 0); intro t; simp

lemma eul (z : Jet4 2 1) : euler L 0 z = 0 := by
  unfold euler
  simp only [pY, pP, t2c, Fin.sum_univ_two, q00, q11, q01, q10]
  have e1 : (fun z : Jet2 2 1 => z.2 0 b) = fun z => 1 * z.2 0 b := by simp
  have e2 : (fun z : Jet2 2 1 => z.2 0 a) = fun z => 1 * z.2 0 a := by simp
  have e3 : (fun z : Jet2 2 1 => - z.2 0 c) = fun z => (-1) * z.2 0 c := by simp
  rw [e1, e2, e3]
  simp only [t2, t3, hs1, hs2, hs3]
  ring

theorem cd : ContDiffOn ℝ ∞ L (jetDomain (Set.univ : Set (Point 2 1))) := by
  apply ContDiff.contDiffOn
  unfold L
  fun_prop

end OMAH

open OMA.S_mo_378739 OMAH in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378739.main) := by
  intro h
  have H := h 2 1 Set.univ isOpen_univ L cd
  have h1 : OrderAtMostTwo (jetDomain (Set.univ : Set (Point 2 1))) L := by
    intro z _ σ r r' s s'
    have : σ = 0 := Subsingleton.elim _ _
    subst this
    rw [eul, eul]
  have h2 := ((H.mp h1) 0 (by simp [jetDomain]) 0 0).1 0 0 1 1
  rw [q11] at h2
  have : partialQ 0 0 0 (fun z : Jet2 2 1 => z.2 0 a) 0 = 1 := by
    unfold partialQ
    apply ld_quad (A := 0) (C := 0); intro t
    simp
  rw [this] at h2
  norm_num at h2
