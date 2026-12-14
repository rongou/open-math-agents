import OMAStatements.S_mo_368182

open Finset OMA.S_mo_368182

private theorem prod_option_weight {J K R : Type*} [Fintype J] [Fintype K]
    [DecidableEq K] [CommMonoid R] (c : J → Option K) (w : K → R) :
    (∏ j, (c j).elim 1 w) = ∏ k, w k ^ (univ.filter (fun j => c j = some k)).card := by
  rw [← Finset.prod_fiberwise' univ c (fun k => k.elim 1 w)]
  simp [Fintype.prod_option, Finset.prod_const]

private def edgeWeight {m n d : ℕ} {R : Type} [CommSemiring R]
    (x : Fin m → Fin d → R) (y : Fin n → Fin d → R)
    (ij : Fin m × Fin n) (k : Option (Fin d)) : R :=
  k.elim 1 (fun r => x ij.1 r * y ij.2 r)

private theorem edgeWeight_degrees {m n d : ℕ} {R : Type} [CommSemiring R]
    (x : Fin m → Fin d → R) (y : Fin n → Fin d → R)
    (c : Fin m × Fin n → Option (Fin d)) :
    (∏ ij, edgeWeight x y ij (c ij)) =
      (∏ ik, x ik.1 ik.2 ^ (degrees c).1 ik) * (∏ jk, y jk.1 jk.2 ^ (degrees c).2 jk) := by
  have h (ij : Fin m × Fin n) : edgeWeight x y ij (c ij) =
      (c ij).elim 1 (x ij.1) * (c ij).elim 1 (y ij.2) := by
    cases c ij <;> simp [edgeWeight]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => prod_option_weight (fun j => c (i, j)) (x i)
  · rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun j _ => prod_option_weight (fun i => c (i, j)) (y j)

theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  classical
  let monomial (e : (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ)) :=
    (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk)
  calc
    (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) = ∏ ij, ∑ k, edgeWeight x y ij k := by
      rw [Fintype.prod_prod_type]
      simp [Fintype.sum_option, edgeWeight]
    _ = ∑ c : Fin m × Fin n → Option (Fin d), ∏ ij, edgeWeight x y ij (c ij) :=
      Fintype.prod_sum _
    _ = ∑ c : Fin m × Fin n → Option (Fin d), monomial (degrees c) :=
      Finset.sum_congr rfl fun c _ => edgeWeight_degrees x y c
    _ = ∑ e ∈ (univ.image (degrees (m := m) (n := n) (d := d))),
        ∑ _c ∈ univ with degrees _c = e, monomial e :=
      (Finset.sum_fiberwise_of_maps_to' (fun _ hc => mem_image_of_mem _ hc) monomial).symm
    _ = _ := by simp [monomial, mul_assoc]
