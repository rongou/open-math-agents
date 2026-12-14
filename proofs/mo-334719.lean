import OMAStatements.S_mo_334719

open OMA.S_mo_334719

namespace OMA.P_mo_334719

lemma castVec {n : ℕ} (M : Mat n ℤ) (z : Fin n → ℤ) :
    ((Int.castRingHom ℝ).mapMatrix M).mulVec (fun i => (z i : ℝ)) =
      fun i => ((M.mulVec z) i : ℝ) := by
  funext i
  have := RingHom.map_mulVec (Int.castRingHom ℝ) M z i
  simpa [RingHom.mapMatrix_apply, Function.comp_def] using this.symm

lemma sub_of_eq {n : ℕ} (A B : Mat n ℝ) (M : Mat n ℤ)
    (hB : B = A * (Int.castRingHom ℝ).mapMatrix M) : lattice B ⊆ lattice A := by
  rintro x ⟨z, rfl⟩
  refine ⟨M.mulVec z, ?_⟩
  show A.mulVec (fun i => ((M.mulVec z) i : ℝ)) = B.mulVec (fun i => (z i : ℝ))
  rw [hB, ← Matrix.mulVec_mulVec, castVec]

lemma eq_of_sub {n : ℕ} (A B : Mat n ℝ) (h : lattice B ⊆ lattice A) :
    ∃ M : Mat n ℤ, B = A * (Int.castRingHom ℝ).mapMatrix M := by
  have key : ∀ j : Fin n, ∃ y : Fin n → ℤ,
      A.mulVec (fun i => (y i : ℝ)) = B.mulVec (Pi.single j 1) := by
    intro j
    have hs : (fun i => (((Pi.single j (1:ℤ) : Fin n → ℤ) i : ℤ) : ℝ)) =
        (Pi.single j (1:ℝ) : Fin n → ℝ) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_apply, hij]
    have hm : B.mulVec (Pi.single j (1:ℝ)) ∈ lattice B := by
      rw [← hs]; exact ⟨_, rfl⟩
    exact h hm
  choose z hz using key
  refine ⟨Matrix.of fun i j => z j i, ?_⟩
  ext i j
  have h1 := congrFun (hz j) i
  have h2 : (A * (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j => z j i)).mulVec
      (Pi.single j 1) = A.mulVec (fun i => (z j i : ℝ)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    congr 1
  have h3 := congrFun h2 i
  rw [Matrix.mulVec_single_one] at h1 h3
  exact h1.symm.trans h3.symm

end OMA.P_mo_334719

open OMA.P_mo_334719 in
theorem OMA.solution : type_of% @OMA.S_mo_334719.main := by
  intro n A B
  have hinj : Function.Injective
      ((Int.castRingHom ℝ).mapMatrix : Mat n ℤ → Mat n ℝ) :=
    Matrix.map_injective Int.cast_injective
  constructor
  · intro h
    obtain ⟨U, hU⟩ := eq_of_sub A.val B.val h.symm.subset
    obtain ⟨V, hV⟩ := eq_of_sub B.val A.val h.subset
    have hUV : U * V = 1 := by
      apply hinj
      have h1 : A.val * (Int.castRingHom ℝ).mapMatrix (U * V) = A.val * 1 := by
        rw [map_mul, ← mul_assoc, ← hU, ← hV, mul_one]
      have := congrArg (fun X => A⁻¹.val * X) h1
      simpa [map_one] using this
    have hVU : V * U = 1 := by
      apply hinj
      have h1 : B.val * (Int.castRingHom ℝ).mapMatrix (V * U) = B.val * 1 := by
        rw [map_mul, ← mul_assoc, ← hV, ← hU, mul_one]
      have := congrArg (fun X => B⁻¹.val * X) h1
      simpa [map_one] using this
    exact ⟨⟨U, V, hUV, hVU⟩, hU⟩
  · rintro ⟨U, hU⟩
    apply Set.Subset.antisymm
    · refine sub_of_eq B.val A.val (U⁻¹).val ?_
      rw [hU, mul_assoc, ← map_mul, U.mul_inv, map_one, mul_one]
    · exact sub_of_eq A.val B.val U.val hU
