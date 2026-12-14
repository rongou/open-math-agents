import OMAStatements.S_mo_317144
import Mathlib

-- Credit: @pankajarm

namespace OMA.X317144

open OMA.S_mo_317144

theorem ls_x {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (x y : L) : x ∈ lieSubgen K L br x y :=
  Submodule.mem_sInf.2 fun _ hS => hS.1

theorem ls_y {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (x y : L) : y ∈ lieSubgen K L br x y :=
  Submodule.mem_sInf.2 fun _ hS => hS.2.1

theorem ls_br {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (x y u v : L) (hu : u ∈ lieSubgen K L br x y)
    (hv : v ∈ lieSubgen K L br x y) : br u v ∈ lieSubgen K L br x y :=
  Submodule.mem_sInf.2 fun S hS =>
    hS.2.2 u (Submodule.mem_sInf.1 hu S hS) v (Submodule.mem_sInf.1 hv S hS)

theorem b2_eq (u v : Fin 2 → ℚ) : b2Br u v = ![0, u 0 * v 1 - u 1 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem heis_eq (u v : Fin 3 → ℚ) : heisBr u v = ![0, 0, u 0 * v 1 - u 1 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem engel_eq (u v : Fin 4 → ℚ) :
    engelBr u v = ![0, 0, u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem sl2_eq (u v : Fin 3 → ℚ) : sl2Br u v =
    ![2 * (u 2 * v 0 - u 0 * v 2), -2 * (u 2 * v 1 - u 1 * v 2), u 0 * v 1 - u 1 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem gl3_apply (A B : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) : gl3Br A B i j =
    (A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j) -
        (B i 0 * A 0 j + B i 1 * A 1 j + B i 2 * A 2 j) := rfl

theorem br_iSup {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) {ι κ : Type} (s : ι → Submodule K L) (t : κ → Submodule K L)
    (T : Submodule K L) (h : ∀ i k, ∀ u ∈ s i, ∀ v ∈ t k, br u v ∈ T) :
    ∀ u ∈ ⨆ i, s i, ∀ v ∈ ⨆ k, t k, br u v ∈ T := by
  intro u hu
  refine Submodule.iSup_induction s (motive := fun u => ∀ v ∈ ⨆ k, t k, br u v ∈ T) hu ?_ ?_ ?_
  · intro i u hu v hv
    refine Submodule.iSup_induction t (motive := fun v => br u v ∈ T) hv ?_ ?_ ?_
    · intro k v hv; exact h i k u hu v hv
    · simp
    · intro x y hx hy; rw [map_add]; exact T.add_mem hx hy
  · intro v _; simp
  · intro x y hx hy v hv; rw [map_add, LinearMap.add_apply]; exact T.add_mem (hx v hv) (hy v hv)

theorem mem_ite_sub {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    {c : Prop} [Decidable c] {S : Submodule K L} {u : L} (hu : u ∈ (if c then S else ⊥)) :
    c ∧ u ∈ S ∨ u = 0 := by
  by_cases hc : c
  · simp only [hc, if_true] at hu; exact Or.inl ⟨hc, hu⟩
  · simp only [hc, if_false, Submodule.mem_bot] at hu; exact Or.inr hu

theorem mem_ite_of {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    {c : Prop} [Decidable c] {S : Submodule K L} {u : L} (hc : c) (hu : u ∈ S) :
    u ∈ (if c then S else ⊥) := by
  simp only [hc, if_true]; exact hu

theorem part_a {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j)) (a b : ℤ) (x y : L)
    (hx : x ∈ G a) (hy : y ∈ G b) :
    lieSubgen K L br x y ≤ ⨆ p : ℕ, ⨆ q : ℕ, if 1 ≤ p + q then G ((p : ℤ) * a + (q : ℤ) * b) else ⊥ := by
  apply sInf_le
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem 0 (mem_ite_of (by norm_num) ?_))
    simpa using hx
  · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 1 (mem_ite_of (by norm_num) ?_))
    simpa using hy
  · intro u hu v hv
    refine br_iSup br _ _ _ ?_ u hu v hv
    intro p p' u hu v hv
    refine br_iSup br _ _ _ ?_ u hu v hv
    intro q q' u hu v hv
    rcases mem_ite_sub hu with ⟨h1, hu⟩ | rfl
    · rcases mem_ite_sub hv with ⟨h2, hv⟩ | rfl
      · refine Submodule.mem_iSup_of_mem (p + p') (Submodule.mem_iSup_of_mem (q + q') (mem_ite_of (by omega) ?_))
        have := hG _ _ u hu v hv
        convert this using 2; push_cast; ring
      · simp
    · simp

theorem part_b {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j)) (M : ℕ)
    (htop : (⨆ k : ℤ, G k) = ⊤) (hz : ∀ k : ℤ, k ≤ 0 ∨ (M : ℤ) < k → G k = ⊥) :
    lowerCentral K L br M = ⊥ := by
  have h0 : (⊤ : Submodule K L) ≤ ⨆ k : ℤ, if (1 : ℤ) ≤ k then G k else ⊥ := by
    rw [← htop]; refine iSup_le fun k => ?_
    by_cases hk : (1 : ℤ) ≤ k
    · exact le_iSup_of_le k (by simp [hk])
    · rw [hz k (Or.inl (by omega))]; exact bot_le
  have key : ∀ n : ℕ, lowerCentral K L br n ≤
      ⨆ k : ℤ, if (n : ℤ) + 1 ≤ k then G k else ⊥ := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, zero_add]; exact h0
    | succ n ih =>
      show Submodule.span _ _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨u, v, hv, rfl⟩
      refine br_iSup br _ _ _ ?_ u (h0 Submodule.mem_top) v (ih hv)
      intro i j u hu v hv
      rcases mem_ite_sub hu with ⟨h1, hu⟩ | rfl
      · rcases mem_ite_sub hv with ⟨h2, hv⟩ | rfl
        · exact Submodule.mem_iSup_of_mem (i + j) (mem_ite_of (by push_cast; omega) (hG _ _ u hu v hv))
        · simp
      · simp
  rw [eq_bot_iff]
  refine (key M).trans (iSup_le fun k => ?_)
  by_cases hk : (M : ℤ) + 1 ≤ k
  · simp only [hk, if_true]; rw [hz k (Or.inr (by omega))]
  · simp [hk]

theorem part_c {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j)) (M : ℕ)
    (htop : (⨆ k : ℤ, G k) = ⊤) (hz : ∀ k : ℤ, k < 0 ∨ (M : ℤ) < k → G k = ⊥)
    (hab : ∀ u ∈ G 0, ∀ v ∈ G 0, br u v = 0) :
    derivedSeries K L br (M + 1) = ⊥ := by
  have h0 : (⊤ : Submodule K L) ≤ ⨆ k : ℤ, if (0 : ℤ) ≤ k then G k else ⊥ := by
    rw [← htop]; refine iSup_le fun k => ?_
    by_cases hk : (0 : ℤ) ≤ k
    · exact le_iSup_of_le k (by simp [hk])
    · rw [hz k (Or.inl (by omega))]; exact bot_le
  have key : ∀ n : ℕ, derivedSeries K L br (n + 1) ≤
      ⨆ k : ℤ, if (n : ℤ) + 1 ≤ k then G k else ⊥ := by
    intro n
    induction n with
    | zero =>
      show Submodule.span _ _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨u, -, v, -, rfl⟩
      refine br_iSup br _ _ _ ?_ u (h0 Submodule.mem_top) v (h0 Submodule.mem_top)
      intro i j u hu v hv
      rcases mem_ite_sub hu with ⟨h1, hu⟩ | rfl
      · rcases mem_ite_sub hv with ⟨h2, hv⟩ | rfl
        · by_cases hij : (1 : ℤ) ≤ i + j
          · exact Submodule.mem_iSup_of_mem (i + j) (mem_ite_of (by push_cast; omega) (hG _ _ u hu v hv))
          · have hi : i = 0 := by omega
            have hj : j = 0 := by omega
            subst hi hj
            rw [hab u hu v hv]; exact Submodule.zero_mem _
        · simp
      · simp
    | succ n ih =>
      show Submodule.span _ _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨u, hu, v, hv, rfl⟩
      refine br_iSup br _ _ _ ?_ u (ih hu) v (ih hv)
      intro i j u hu v hv
      rcases mem_ite_sub hu with ⟨h1, hu⟩ | rfl
      · rcases mem_ite_sub hv with ⟨h2, hv⟩ | rfl
        · exact Submodule.mem_iSup_of_mem (i + j) (mem_ite_of (by push_cast; omega) (hG _ _ u hu v hv))
        · simp
      · simp
  rw [eq_bot_iff]
  refine (key M).trans (iSup_le fun k => ?_)
  by_cases hk : (M : ℤ) + 1 ≤ k
  · simp only [hk, if_true]; rw [hz k (Or.inr (by omega))]
  · simp [hk]
theorem b2_part : (∀ u v w : Fin 2 → ℚ, b2Br u u = 0 ∧ b2Br u (b2Br v w) + b2Br v (b2Br w u) + b2Br w (b2Br u v) = 0) ∧
     lieSubgen ℚ (Fin 2 → ℚ) b2Br (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
     derivedSeries ℚ (Fin 2 → ℚ) b2Br 2 = ⊥ ∧
     ∀ n : ℕ, iterAd b2Br (fun | 0 => 1 | _ => 0) n (fun | 1 => 1 | _ => 0) ≠ 0 := by
  refine ⟨fun u v w => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [b2_eq]; funext i; fin_cases i <;> simp <;> ring
  · simp only [b2_eq]; funext i; fin_cases i <;> simp <;> ring
  · rw [eq_top_iff]; intro w _
    have h0 := ls_x b2Br (fun | 0 => 1 | _ => 0 : Fin 2 → ℚ) (fun | 1 => 1 | _ => 0)
    have h1 := ls_y b2Br (fun | 0 => 1 | _ => 0 : Fin 2 → ℚ) (fun | 1 => 1 | _ => 0)
    have : w = w 0 • (fun | 0 => 1 | _ => 0 : Fin 2 → ℚ) + w 1 • (fun | 1 => 1 | _ => 0 : Fin 2 → ℚ) := by
      funext i; fin_cases i <;> simp
    rw [this]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  · have h1 : derivedSeries ℚ (Fin 2 → ℚ) b2Br 1 ≤ LinearMap.ker (LinearMap.proj 0) := by
      show Submodule.span _ _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨u, -, v, -, rfl⟩
      simp [b2_eq]
    rw [eq_bot_iff]
    show Submodule.span _ _ ≤ _
    rw [Submodule.span_le]
    rintro z ⟨u, hu, v, hv, rfl⟩
    have a := h1 hu; have b := h1 hv
    simp only [LinearMap.mem_ker, LinearMap.proj_apply] at a b
    simp [b2_eq, a, b]
  · intro n
    have : iterAd b2Br (fun | 0 => 1 | _ => 0 : Fin 2 → ℚ) n (fun | 1 => 1 | _ => 0) = (fun | 1 => 1 | _ => 0) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        show b2Br _ (iterAd b2Br _ n _) = _
        rw [ih, b2_eq]; funext i; fin_cases i <;> simp
    rw [this]; intro h; have := congrFun h 1; simp at this
theorem heis_part : (∀ u v w : Fin 3 → ℚ, heisBr u u = 0 ∧ heisBr u (heisBr v w) + heisBr v (heisBr w u) + heisBr w (heisBr u v) = 0) ∧
     lieSubgen ℚ (Fin 3 → ℚ) heisBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
     lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 ≠ ⊥ ∧
     lowerCentral ℚ (Fin 3 → ℚ) heisBr 2 = ⊥ := by
  refine ⟨fun u v w => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [heis_eq]; funext i; fin_cases i <;> simp; ring
  · simp only [heis_eq]; funext i; fin_cases i <;> simp
  · rw [eq_top_iff]; intro w _
    have h0 := ls_x heisBr (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) (fun | 1 => 1 | _ => 0)
    have h1 := ls_y heisBr (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) (fun | 1 => 1 | _ => 0)
    have h2 := ls_br _ _ _ _ _ h0 h1
    have : w = w 0 • (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) + w 1 • (fun | 1 => 1 | _ => 0 : Fin 3 → ℚ)
        + w 2 • heisBr (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) (fun | 1 => 1 | _ => 0 : Fin 3 → ℚ) := by
      rw [heis_eq]; funext i; fin_cases i <;> simp
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0)
      (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)
  · intro h
    have hm : heisBr (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) (fun | 1 => 1 | _ => 0 : Fin 3 → ℚ)
        ∈ lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 :=
      Submodule.subset_span ⟨_, _, Submodule.mem_top, rfl⟩
    rw [h, Submodule.mem_bot, heis_eq] at hm
    have := congrFun hm 2; simp at this
  · have h1 : lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 ≤
        LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 1) := by
      show Submodule.span _ _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨u, v, -, rfl⟩
      simp [heis_eq]
    rw [eq_bot_iff]
    show Submodule.span _ _ ≤ _
    rw [Submodule.span_le]
    rintro z ⟨u, v, hv, rfl⟩
    have b := h1 hv
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply] at b
    simp [heis_eq, b.1, b.2]

theorem engel_part : (∀ u v w : Fin 4 → ℚ, engelBr u u = 0 ∧ engelBr u (engelBr v w) + engelBr v (engelBr w u) + engelBr w (engelBr u v) = 0) ∧
     lieSubgen ℚ (Fin 4 → ℚ) engelBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
     lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 ≠ ⊥ ∧
     lowerCentral ℚ (Fin 4 → ℚ) engelBr 3 = ⊥ := by
  refine ⟨fun u v w => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [engel_eq]; funext i; fin_cases i <;> simp <;> ring
  · simp only [engel_eq]; funext i; fin_cases i <;> simp <;> ring
  · rw [eq_top_iff]; intro w _
    have h0 := ls_x engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) (fun | 1 => 1 | _ => 0)
    have h1 := ls_y engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) (fun | 1 => 1 | _ => 0)
    have h2 := ls_br _ _ _ _ _ h0 h1
    have h3 := ls_br _ _ _ _ _ h0 h2
    have : w = w 0 • (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) + w 1 • (fun | 1 => 1 | _ => 0 : Fin 4 → ℚ)
        + w 2 • engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) (fun | 1 => 1 | _ => 0 : Fin 4 → ℚ)
        + w 3 • engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ)
            (engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) (fun | 1 => 1 | _ => 0 : Fin 4 → ℚ)) := by
      simp only [engel_eq]; funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0)
      (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)
  · intro h
    have hm1 : engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) (fun | 1 => 1 | _ => 0 : Fin 4 → ℚ)
        ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 1 :=
      Submodule.subset_span ⟨_, _, Submodule.mem_top, rfl⟩
    have hm : engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) (engelBr (fun | 0 => 1 | _ => 0 : Fin 4 → ℚ) (fun | 1 => 1 | _ => 0 : Fin 4 → ℚ))
        ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 :=
      Submodule.subset_span ⟨_, _, hm1, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    simp only [engel_eq] at hm
    have := congrFun hm 3; simp at this
  · have h1 : lowerCentral ℚ (Fin 4 → ℚ) engelBr 1 ≤
        LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 1) := by
      show Submodule.span _ _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨u, v, -, rfl⟩
      simp [engel_eq]
    have h2 : lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 ≤
        LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 1) ⊓
          LinearMap.ker (LinearMap.proj 2) := by
      show Submodule.span _ _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨u, v, hv, rfl⟩
      have b := h1 hv
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply] at b
      simp [engel_eq, b.1, b.2]
    rw [eq_bot_iff]
    show Submodule.span _ _ ≤ _
    rw [Submodule.span_le]
    rintro z ⟨u, v, hv, rfl⟩
    have b := h2 hv
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply] at b
    simp [engel_eq, b.1.1, b.1.2, b.2]
theorem sl2_ideal (I : Submodule ℚ (Fin 3 → ℚ)) (hI : ∀ u : Fin 3 → ℚ, ∀ v ∈ I, sl2Br u v ∈ I)
    (hE : (![1, 0, 0] : Fin 3 → ℚ) ∈ I) : I = ⊤ := by
  have hH : (![0, 0, 1] : Fin 3 → ℚ) ∈ I := by
    have := Submodule.smul_mem I (-1 : ℚ) (hI ![0, 1, 0] _ hE)
    convert this using 1
    rw [sl2_eq]; funext i; fin_cases i <;> simp
  have hF : (![0, 1, 0] : Fin 3 → ℚ) ∈ I := by
    have := Submodule.smul_mem I (1 / 2 : ℚ) (hI ![0, 1, 0] _ hH)
    convert this using 1
    rw [sl2_eq]; funext i; fin_cases i <;> simp
  rw [eq_top_iff]; intro w _
  have : w = w 0 • (![1, 0, 0] : Fin 3 → ℚ) + w 1 • (![0, 1, 0] : Fin 3 → ℚ) + w 2 • (![0, 0, 1] : Fin 3 → ℚ) := by
    funext i; fin_cases i <;> simp
  rw [this]
  exact I.add_mem (I.add_mem (I.smul_mem _ hE) (I.smul_mem _ hF)) (I.smul_mem _ hH)

theorem sl2_part : (∀ u v w : Fin 3 → ℚ, sl2Br u u = 0 ∧ sl2Br u (sl2Br v w) + sl2Br v (sl2Br w u) + sl2Br w (sl2Br u v) = 0) ∧
     lieSubgen ℚ (Fin 3 → ℚ) sl2Br (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
     (∀ n : ℕ, derivedSeries ℚ (Fin 3 → ℚ) sl2Br n = ⊤) ∧
     (∀ I : Submodule ℚ (Fin 3 → ℚ), (∀ u : Fin 3 → ℚ, ∀ v ∈ I, sl2Br u v ∈ I) → I = ⊥ ∨ I = ⊤) := by
  refine ⟨fun u v w => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [sl2_eq]; funext i; fin_cases i <;> simp <;> ring
  · simp only [sl2_eq]; funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  · rw [eq_top_iff]; intro w _
    have h0 := ls_x sl2Br (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) (fun | 1 => 1 | _ => 0)
    have h1 := ls_y sl2Br (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) (fun | 1 => 1 | _ => 0)
    have h2 := ls_br _ _ _ _ _ h0 h1
    have : w = w 0 • (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) + w 1 • (fun | 1 => 1 | _ => 0 : Fin 3 → ℚ)
        + w 2 • sl2Br (fun | 0 => 1 | _ => 0 : Fin 3 → ℚ) (fun | 1 => 1 | _ => 0 : Fin 3 → ℚ) := by
      rw [sl2_eq]; funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0)
      (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show commSubmod _ _ _ _ = _
      rw [ih, eq_top_iff]; intro w _
      have mk : ∀ u v : Fin 3 → ℚ, sl2Br u v ∈ commSubmod ℚ (Fin 3 → ℚ) sl2Br ⊤ := fun u v =>
        Submodule.subset_span ⟨u, Submodule.mem_top, v, Submodule.mem_top, rfl⟩
      have : w = (w 0 / 2) • sl2Br ![0, 0, 1] ![1, 0, 0] + (-(w 1) / 2) • sl2Br ![0, 0, 1] ![0, 1, 0]
          + w 2 • sl2Br ![1, 0, 0] ![0, 1, 0] := by
        simp only [sl2_eq]; funext i; fin_cases i <;> simp <;> ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mk _ _))
        (Submodule.smul_mem _ _ (mk _ _))) (Submodule.smul_mem _ _ (mk _ _))
  · intro I hI
    by_cases hb : I = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    apply sl2_ideal I hI
    by_cases h1 : v 1 = 0
    · by_cases h2 : v 2 = 0
      · have h0 : v 0 ≠ 0 := by
          intro h0; apply hv0; funext i; fin_cases i <;> simp [h0, h1, h2]
        have hF : (![0, 1, 0] : Fin 3 → ℚ) ∈ I := by
          have := I.smul_mem (-1 / (2 * v 0)) (hI ![0, 1, 0] _ (hI ![0, 1, 0] _ hv))
          convert this using 1
          simp only [sl2_eq]; funext i; fin_cases i <;> simp [h1, h2] <;> field_simp
        have hH := hI ![1, 0, 0] _ hF
        have := I.smul_mem (-1 / 2 : ℚ) (hI ![1, 0, 0] _ hH)
        convert this using 1
        simp only [sl2_eq]; funext i; fin_cases i <;> simp
      · have := I.smul_mem (-1 / (2 * v 2)) (hI ![1, 0, 0] _ hv)
        convert this using 1
        simp only [sl2_eq]; funext i; fin_cases i <;> simp [h1, h2] <;> field_simp
    · have := I.smul_mem (-1 / (2 * v 1)) (hI ![1, 0, 0] _ (hI ![1, 0, 0] _ hv))
      convert this using 1
      simp only [sl2_eq]; funext i; fin_cases i <;> simp [h1] <;> field_simp
def eM (i j : Fin 3) : Fin 3 → Fin 3 → ℚ := fun a b => if a = i ∧ b = j then 1 else 0

theorem sl3E_eq : sl3E = eM 0 1 + eM 1 2 := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [sl3E, eM]

theorem sl3F_eq : sl3F = eM 1 0 + (2 : ℚ) • eM 2 1 := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [sl3F, eM]

theorem gl3_part : (∀ A B C : Fin 3 → Fin 3 → ℚ,
        gl3Br A A = 0 ∧ gl3Br A (gl3Br B C) + gl3Br B (gl3Br C A) + gl3Br C (gl3Br A B) = 0) ∧
     (∀ A : Fin 3 → Fin 3 → ℚ, A 0 0 + A 1 1 + A 2 2 = 0 →
        A ∈ lieSubgen ℚ (Fin 3 → Fin 3 → ℚ) gl3Br sl3E sl3F) := by
  refine ⟨fun A B C => ⟨?_, ?_⟩, ?_⟩
  · funext i j; simp only [gl3_apply, Pi.zero_apply]; ring
  · funext i j; simp only [Pi.add_apply, gl3_apply]; simp; ring
  · intro A hA
    have hE := ls_x gl3Br sl3E sl3F
    have hF := ls_y gl3Br sl3E sl3F
    set S := lieSubgen ℚ (Fin 3 → Fin 3 → ℚ) gl3Br sl3E sl3F
    have hh := ls_br _ _ _ _ _ hE hF
    have h12 : eM 1 2 ∈ S := by
      have := S.smul_mem (1 / 3 : ℚ) (ls_br _ _ _ _ _ hh hE)
      convert this using 1
      rw [sl3E_eq, sl3F_eq]
      funext a b; fin_cases a <;> fin_cases b <;> simp [gl3_apply, eM] <;> norm_num
    have h21 : eM 2 1 ∈ S := by
      have := S.smul_mem (-1 / 6 : ℚ) (ls_br _ _ _ _ _ hh hF)
      convert this using 1
      rw [sl3E_eq, sl3F_eq]
      funext a b; fin_cases a <;> fin_cases b <;> simp [gl3_apply, eM] <;> norm_num
    have h01 : eM 0 1 ∈ S := by
      have := S.sub_mem hE h12
      convert this using 1
      rw [sl3E_eq]; abel
    have h10 : eM 1 0 ∈ S := by
      have := S.sub_mem hF (S.smul_mem (2 : ℚ) h21)
      convert this using 1
      rw [sl3F_eq]; abel
    have h02 := ls_br _ _ _ _ _ h01 h12
    have h20 := ls_br _ _ _ _ _ h21 h10
    have d1 := ls_br _ _ _ _ _ h01 h10
    have d2 := ls_br _ _ _ _ _ h12 h21
    have key : A = A 0 1 • eM 0 1 + A 1 2 • eM 1 2 + A 0 2 • gl3Br (eM 0 1) (eM 1 2)
        + A 1 0 • eM 1 0 + A 2 1 • eM 2 1 + A 2 0 • gl3Br (eM 2 1) (eM 1 0)
        + A 0 0 • gl3Br (eM 0 1) (eM 1 0) + (A 0 0 + A 1 1) • gl3Br (eM 1 2) (eM 2 1) := by
      have hA' : A 2 2 = -(A 0 0 + A 1 1) := by linear_combination hA
      funext a b; fin_cases a <;> fin_cases b <;> simp [gl3_apply, eM, hA']
    rw [key]
    refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem _ h01) (S.smul_mem _ h12)) (S.smul_mem _ h02)) (S.smul_mem _ h10))
      (S.smul_mem _ h21)) (S.smul_mem _ h20)) (S.smul_mem _ d1)) (S.smul_mem _ d2)

end OMA.X317144

open OMA.X317144 in
theorem OMA.solution : type_of% @OMA.S_mo_317144.main :=
  ⟨fun br G hG => ⟨fun a b x y hx hy => part_a br G hG a b x y hx hy,
      fun M htop hz => part_b br G hG M htop hz,
      fun M htop hz hab => part_c br G hG M htop hz hab⟩,
    b2_part, heis_part, engel_part, sl2_part, gl3_part⟩
