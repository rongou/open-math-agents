import OMAStatements.S_arxiv_2012_15478
import Mathlib

open OMA.S_arxiv_2012_15478

private lemma distE {Q : Type} [Quandle Q] (x y z : Q) : ex (ex x y) z = ex (ex x z) (ex y z) := Shelf.self_distrib

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t ha hb r1 r2 r3
  let F := fun x : Q => ex (ex x b) a
  let G := fun x : Q => ex (ex x a) b
  let C := fun x : Q => ex x c
  have gf : ∀ x, G (F x) = x := by simp [G,F,ha,hb]
  have fg : ∀ x, F (G x) = x := by simp [G,F,ha,hb]
  have gc : G c = c := r1
  have fc : F c = c := by rw [← gc, fg]; exact gc.symm
  have gd (x y : Q) : G (ex x y) = ex (G x) (G y) := by dsimp [G]; rw [distE x y a, distE]
  have fd (x y : Q) : F (ex x y) = ex (F x) (F y) := by dsimp [F]; rw [distE x y b, distE]
  have gC : Function.Commute G C := fun x => (gd x c).trans (congrArg (ex (G x)) gc)
  have fC : Function.Commute F C := fun x => (fd x c).trans (congrArg (ex (F x)) fc)
  change C (G^[t] b) = a at r3
  change C (ex (F^[t] a) b) = b at r2
  have inv := Function.LeftInverse.iterate (show Function.LeftInverse F G from fg) t
  have h : F^[t] a = C b := by rw [← r3, (fC.iterate_left t) _, inv b]
  have p4 : C (ex (C b) b) = b := by rwa [h] at r2
  have gdt (n : ℕ) (x y : Q) : G^[n] (ex x y) = ex (G^[n] x) (G^[n] y) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, gd]
  let H := fun x : Q => C (G^[t] x)
  have hd (x y : Q) : H (ex x y) = ex (H x) (H y) := by dsimp [H,C]; rw [gdt, distE]
  have hc : Function.Commute H C := fun x => congrArg C ((gC.iterate_left t) x)
  have p3 := congrArg H p4
  rw [hc _, hd, hc _] at p3
  change H b = a at r3
  rw [r3] at p3
  refine ⟨?_, ?_, p3, p4⟩
  · change F^[t] (exInv a c) = b
    have hh : exInv a c = G^[t] b := by rw [← r3]; exact Rack.left_inv c _
    rw [hh, inv b]
  · change exInv (F^[t] a) c = b
    rw [h]; exact Rack.left_inv c b
