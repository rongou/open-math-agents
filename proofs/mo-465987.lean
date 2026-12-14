import OMAStatements.S_mo_465987
import Mathlib

open OMA.S_mo_465987

private lemma pluckerQuadric_plucker {A : Type} [CommRing A] (u w : Fin 4 → A) :
    pluckerQuadric (plucker u w) = 0 := by
  dsimp [pluckerQuadric, plucker]
  ring

private lemma deriv_plucker_pair {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (v : Fin 4 → A) (i j : Fin 4) :
    D (v i * D (v j) - v j * D (v i)) = v i * D (D (v j)) - v j * D (D (v i)) := by
  rw [map_sub, D.leibniz, D.leibniz]
  simp only [smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_465987.main := by
  intro A _ _ D v α β
  dsimp only
  let w : Fin 4 → A := fun i => α * D (v i) + β * D (D (v i))
  have hp :
      (fun k => α * tangentLineCurve D v k + β * D (tangentLineCurve D v k)) = plucker v w := by
    funext k
    fin_cases k <;> dsimp [tangentLineCurve, plucker, w] <;> rw [deriv_plucker_pair] <;> ring
  exact ⟨hp ▸ pluckerQuadric_plucker v w, w, hp⟩
