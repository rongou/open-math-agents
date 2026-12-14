import OMAStatements.S_mo_138698

open OMA.S_mo_138698

universe u

private lemma cycleMax_edge_le {A : Type u} {n : ℕ} (hn : 0 < n)
    (φ : A → A → Set.Icc (0 : ℝ) 1) (x : Fin n → A) (i : Fin n) :
    (φ (x i) (x (finRotate n i)) : ℝ) ≤ cycleMax hn φ x := by
  classical
  unfold cycleMax
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private lemma cycleMax_nonneg {A : Type u} {n : ℕ} (hn : 0 < n)
    (φ : A → A → Set.Icc (0 : ℝ) 1) (x : Fin n → A) :
    0 ≤ cycleMax hn φ x := by
  let i : Fin n := ⟨0, hn⟩
  have h0 : (0 : ℝ) ≤ (φ (x i) (x (finRotate n i)) : ℝ) :=
    (φ (x i) (x (finRotate n i))).property.1
  exact h0.trans (cycleMax_edge_le hn φ x i)

private lemma cycleMax_eq_zero {A : Type u} {n : ℕ} (hn : 0 < n)
    (φ : A → A → Set.Icc (0 : ℝ) 1) (x : Fin n → A)
    (h : ∀ i, (φ (x i) (x (finRotate n i)) : ℝ) = 0) :
    cycleMax hn φ x = 0 := by
  classical
  have hmem : cycleMax hn φ x ∈
      (Finset.univ.image fun i : Fin n => (φ (x i) (x (finRotate n i)) : ℝ)) := by
    unfold cycleMax
    exact Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  rw [← hi]
  exact h i

theorem OMA.solution : type_of% @OMA.S_mo_138698.main := by
  classical
  intro A hA F val hsat n hn φ edge hedge
  have hn0 : 0 < n := by omega
  have hbdd : BddBelow (Set.range (cycleMax hn0 φ)) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact cycleMax_nonneg hn0 φ x
  have hne : (Set.range (cycleMax hn0 φ)).Nonempty := by
    let x₀ : Fin n → A := fun _ => Classical.choice hA
    exact ⟨cycleMax hn0 φ x₀, ⟨x₀, rfl⟩⟩
  constructor
  · rintro ⟨a, ha, hnocycle⟩
    refine ⟨a, ha, ?_⟩
    by_contra hnot
    have hInf : sInf (Set.range (cycleMax hn0 φ)) ≤ 0 := le_of_not_gt hnot
    let f : ℕ → F n := fun k => edge ⟨k % n, Nat.mod_lt _ hn0⟩
    obtain ⟨x, hx⟩ := hsat n f (fun _ => 0) (by
      intro s ε hε
      obtain ⟨c, hc, hcx⟩ :=
        (csInf_lt_iff hbdd hne).mp (hInf.trans_lt hε)
      rcases hc with ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      intro k _
      let i : Fin n := ⟨k % n, Nat.mod_lt _ hn0⟩
      have hv : (val (f k) y : ℝ) =
          (φ (y i) (y (finRotate n i)) : ℝ) := by
        exact congrArg (fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ)) (hedge i y)
      have hle : (val (f k) y : ℝ) ≤ cycleMax hn0 φ y := by
        rw [hv]
        exact cycleMax_edge_le hn0 φ y i
      simpa using hle.trans hcx.le)
    apply hnocycle
    refine ⟨x, ?_⟩
    intro i
    have hf : f i.val = edge i := by
      change edge ⟨i.val % n, Nat.mod_lt _ hn0⟩ = edge i
      apply congrArg edge
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    have hxi : (val (f i.val) x : ℝ) ≤ 0 := by
      simpa using hx i.val
    rw [hf] at hxi
    have hv : (val (edge i) x : ℝ) =
        (φ (x i) (x (finRotate n i)) : ℝ) :=
      congrArg (fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ)) (hedge i x)
    rw [hv] at hxi
    exact le_antisymm hxi (φ (x i) (x (finRotate n i))).property.1
  · rintro ⟨a, ha, hpos⟩
    refine ⟨a, ha, ?_⟩
    rintro ⟨x, hx⟩
    have hmax : cycleMax hn0 φ x = 0 := cycleMax_eq_zero hn0 φ x hx
    have hle : sInf (Set.range (cycleMax hn0 φ)) ≤ 0 := by
      calc
        sInf (Set.range (cycleMax hn0 φ)) ≤ cycleMax hn0 φ x :=
          csInf_le hbdd ⟨x, rfl⟩
        _ = 0 := hmax
    linarith
