import OMAStatements.S_mo_187943
import Mathlib

-- Problem: mo-187943
-- Upstream: https://mathoverflow.net/questions/187943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H187943
open OMA.S_mo_187943

instance instA (C : SeminormedChainComplex) (i : ℕ) : AddCommGroup (C.obj i) := C.addCommGroup i
instance instM (C : SeminormedChainComplex) (i : ℕ) : Module ℝ (C.obj i) := C.module i

theorem nadd' (C : SeminormedChainComplex) (i : ℕ) (x y : C.obj i) :
    C.norm i (x + y) ≤ C.norm i x + C.norm i y := C.norm_add_le i x y

theorem nsmul' (C : SeminormedChainComplex) (i : ℕ) (r : ℝ) (x : C.obj i) :
    C.norm i (r • x) = |r| * C.norm i x := C.norm_smul i r x

theorem nzero' (C : SeminormedChainComplex) (i : ℕ) : C.norm i 0 = 0 := C.norm_zero i

def SS (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) : Set ℝ :=
  {r : ℝ | ∃ z : LinearMap.ker (C.d i), Submodule.Quotient.mk z = α ∧ r = C.norm (i + 1) z.1}

theorem sn_def (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) :
    simplicialNorm C (i + 1) α = sInf (SS C i α) := rfl

theorem S_bdd (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) :
    BddBelow (SS C i α) := ⟨0, by rintro r ⟨z, -, rfl⟩; exact C.norm_nonneg _ _⟩

theorem S_ne (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) :
    (SS C i α).Nonempty := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  exact ⟨_, z, rfl, rfl⟩

theorem sn_nonneg (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) :
    0 ≤ simplicialNorm C (i + 1) α :=
  Real.sInf_nonneg (by rintro r ⟨z, -, rfl⟩; exact C.norm_nonneg _ _)

theorem sn_le (C : SeminormedChainComplex) (i : ℕ) (z : LinearMap.ker (C.d i)) :
    simplicialNorm C (i + 1) (Submodule.Quotient.mk z : Homology C (i + 1)) ≤ C.norm (i + 1) z.1 :=
  csInf_le (S_bdd C i _) ⟨z, rfl, rfl⟩

theorem le_sn (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) (c : ℝ)
    (h : ∀ z : LinearMap.ker (C.d i), (Submodule.Quotient.mk z : Homology C (i + 1)) = α →
      c ≤ C.norm (i + 1) z.1) : c ≤ simplicialNorm C (i + 1) α :=
  le_csInf (S_ne C i α) (by rintro r ⟨z, hz, rfl⟩; exact h z hz)

theorem sn_approx (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) (ε : ℝ)
    (hε : 0 < ε) : ∃ z : LinearMap.ker (C.d i), (Submodule.Quotient.mk z : Homology C (i + 1)) = α ∧
      C.norm (i + 1) z.1 < simplicialNorm C (i + 1) α + ε := by
  obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (S_ne C i α)
    (show sInf (SS C i α) < simplicialNorm C (i + 1) α + ε by rw [sn_def]; linarith)
  exact ⟨z, hz, hr⟩

theorem sn_zero (C : SeminormedChainComplex) (i : ℕ) :
    simplicialNorm C (i + 1) (0 : Homology C (i + 1)) = 0 := by
  have h := sn_le C i 0
  rw [Submodule.Quotient.mk_zero] at h
  have h2 : C.norm (i + 1) ((0 : LinearMap.ker (C.d i)) : C.obj (i + 1)) = 0 := nzero' C (i + 1)
  exact le_antisymm (h.trans (le_of_eq h2)) (sn_nonneg C i 0)

theorem sn_smul_le (C : SeminormedChainComplex) (i : ℕ) (r : ℝ) (α : Homology C (i + 1)) :
    simplicialNorm C (i + 1) (r • α) ≤ |r| * simplicialNorm C (i + 1) α := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_smul, abs_zero, zero_mul, sn_zero]
  · have hr' : 0 < |r| := abs_pos.mpr hr
    have key : simplicialNorm C (i + 1) (r • α) / |r| ≤ simplicialNorm C (i + 1) α := by
      apply le_sn
      intro z hz
      rw [div_le_iff₀ hr']
      have h := sn_le C i (r • z)
      rw [Submodule.Quotient.mk_smul, hz] at h
      have h2 : C.norm (i + 1) ((r • z : LinearMap.ker (C.d i)) : C.obj (i + 1)) =
          |r| * C.norm (i + 1) z.1 := nsmul' C (i + 1) r z.1
      rw [h2] at h
      linarith
    rw [mul_comm]
    exact (div_le_iff₀ hr').mp key

theorem sn_add (C : SeminormedChainComplex) (i : ℕ) (α β : Homology C (i + 1)) :
    simplicialNorm C (i + 1) (α + β) ≤ simplicialNorm C (i + 1) α + simplicialNorm C (i + 1) β := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨z, hz, hz'⟩ := sn_approx C i α (ε / 2) (by linarith)
  obtain ⟨w, hw, hw'⟩ := sn_approx C i β (ε / 2) (by linarith)
  have h1 := sn_le C i (z + w)
  rw [Submodule.Quotient.mk_add, hz, hw] at h1
  have h2 : C.norm (i + 1) (z + w).1 ≤ C.norm (i + 1) z.1 + C.norm (i + 1) w.1 :=
    nadd' C (i + 1) z.1 w.1
  linarith

theorem sn_smul (C : SeminormedChainComplex) (i : ℕ) (r : ℝ) (α : Homology C (i + 1)) :
    simplicialNorm C (i + 1) (r • α) = |r| * simplicialNorm C (i + 1) α := by
  apply le_antisymm (sn_smul_le C i r α)
  rcases eq_or_ne r 0 with rfl | hr
  · rw [abs_zero, zero_mul]; exact sn_nonneg C i _
  · have h := sn_smul_le C i r⁻¹ (r • α)
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul, abs_inv] at h
    have hr' : 0 < |r| := abs_pos.mpr hr
    calc |r| * simplicialNorm C (i + 1) α
        ≤ |r| * (|r|⁻¹ * simplicialNorm C (i + 1) (r • α)) := mul_le_mul_of_nonneg_left h hr'.le
      _ = simplicialNorm C (i + 1) (r • α) := by
        rw [← mul_assoc, mul_inv_cancel₀ hr'.ne', one_mul]

theorem ind_mk (C D : SeminormedChainComplex) (i : ℕ) (f : NormOneChainMap C D)
    (z : LinearMap.ker (C.d i)) :
    inducedHomology f (i + 1) (Submodule.Quotient.mk z : Homology C (i + 1)) =
      (Submodule.Quotient.mk (⟨f.map (i + 1) z.1, LinearMap.mem_ker.mpr (by
        rw [f.comm i z.1, LinearMap.mem_ker.mp z.2, map_zero])⟩ : LinearMap.ker (D.d i)) :
        Homology D (i + 1)) := rfl

theorem sn_map (C D : SeminormedChainComplex) (i : ℕ) (f : NormOneChainMap C D)
    (α : Homology C (i + 1)) :
    simplicialNorm D (i + 1) (inducedHomology f (i + 1) α) ≤ simplicialNorm C (i + 1) α := by
  apply le_sn
  intro z hz
  subst hz
  rw [ind_mk]
  exact (sn_le D i _).trans (f.norm_le _ _)

theorem torus (C : SeminormedChainComplex) (i : ℕ) (f : NormOneChainMap C C) (d : ℝ)
    (α : Homology C (i + 1)) (hd : 1 < |d|) (h : inducedHomology f (i + 1) α = d • α) :
    simplicialNorm C (i + 1) α = 0 := by
  have h1 := sn_map C C i f α
  rw [h, sn_smul] at h1
  have h2 := sn_nonneg C i α
  apply le_antisymm _ h2
  nlinarith

theorem dual (C : SeminormedChainComplex) (n : ℕ) (K : ℝ) (φ : BoundedCocycle C n K)
    (hK : 0 ≤ K) (z : LinearMap.ker (C.d n)) :
    |φ.val z.1| ≤ K * simplicialNorm C (n + 1) (Submodule.Quotient.mk z : Homology C (n + 1)) := by
  have key : ∀ w : LinearMap.ker (C.d n),
      (Submodule.Quotient.mk w : Homology C (n + 1)) = Submodule.Quotient.mk z →
      φ.val w.1 = φ.val z.1 := by
    intro w hw
    rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range] at hw
    obtain ⟨b, hb⟩ := hw
    have h : φ.val (w.1 - z.1) = 0 := by
      rw [← φ.cocycle b]
      congr 1
      exact hb.symm
    rw [map_sub, sub_eq_zero] at h
    exact h
  rcases eq_or_lt_of_le hK with rfl | hK'
  · have h := φ.bound z.1
    rw [zero_mul] at h ⊢
    exact h
  · rw [mul_comm, ← div_le_iff₀ hK']
    apply le_sn
    intro w hw
    rw [div_le_iff₀ hK', ← key w hw, mul_comm]
    exact φ.bound w.1

def RS (C : SeminormedChainComplex) (n : ℕ) (S : Submodule ℝ (C.obj (n + 1)))
    (z : C.obj (n + 1)) : Set ℝ :=
  {r : ℝ | ∃ (b : C.obj (n + 2)) (c : C.obj (n + 1)),
    c ∈ S ∧ r = C.norm (n + 1) (z + C.d (n + 1) b + c)}

theorem rel_def (C : SeminormedChainComplex) (n : ℕ) (S : Submodule ℝ (C.obj (n + 1)))
    (z : C.obj (n + 1)) : relSimplicialNorm C n S z = sInf (RS C n S z) := rfl

theorem rel_approx (C : SeminormedChainComplex) (n : ℕ) (S : Submodule ℝ (C.obj (n + 1)))
    (z : C.obj (n + 1)) (ε : ℝ) (hε : 0 < ε) : ∃ (b : C.obj (n + 2)) (c : C.obj (n + 1)),
    c ∈ S ∧ C.norm (n + 1) (z + C.d (n + 1) b + c) < relSimplicialNorm C n S z + ε := by
  have hne : (RS C n S z).Nonempty := ⟨_, 0, 0, S.zero_mem, rfl⟩
  obtain ⟨r, ⟨b, c, hc, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne
    (show sInf (RS C n S z) < relSimplicialNorm C n S z + ε by rw [rel_def]; linarith)
  exact ⟨b, c, hc, hr⟩

theorem glue (C₁ C₂ C : SeminormedChainComplex) (n : ℕ)
      (ι₁ : NormOneChainMap C₁ C) (ι₂ : NormOneChainMap C₂ C)
      (S₁ : Submodule ℝ (C₁.obj (n + 1)))
      (S₂ : Submodule ℝ (C₂.obj (n + 1)))
      (z₁ : C₁.obj (n + 1)) (z₂ : C₂.obj (n + 1))
      (z : LinearMap.ker (C.d n))
      (h1 : ∀ (ε : ℝ), 0 < ε →
        ∀ (b₁ : C₁.obj (n + 2)) (c₁ : C₁.obj (n + 1)), c₁ ∈ S₁ →
        ∀ (b₂ : C₂.obj (n + 2)) (c₂ : C₂.obj (n + 1)), c₂ ∈ S₂ →
        ∃ (w : C.obj (n + 1)) (hw : C.d n (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
            ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w) = 0),
          C.norm (n + 1) w < ε ∧
          (Submodule.Quotient.mk
            (⟨ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
              ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w, LinearMap.mem_ker.mpr hw⟩: LinearMap.ker (C.d n)) :
              Homology C (n + 1)) = Submodule.Quotient.mk z)
      (h2 : ∀ (φ₁ : BoundedCocycle C₁ n 1) (φ₂ : BoundedCocycle C₂ n 1),
        (∀ c ∈ S₁, φ₁.val c = 0) → (∀ c ∈ S₂, φ₂.val c = 0) →
        ∃ φ : BoundedCocycle C n 1, φ.val z.1 = φ₁.val z₁ + φ₂.val z₂)
      (h3 : ∀ ε : ℝ, 0 < ε →
        (∃ φ₁ : BoundedCocycle C₁ n 1,
          (∀ c ∈ S₁, φ₁.val c = 0) ∧ relSimplicialNorm C₁ n S₁ z₁ - ε < φ₁.val z₁) ∧
        (∃ φ₂ : BoundedCocycle C₂ n 1,
          (∀ c ∈ S₂, φ₂.val c = 0) ∧ relSimplicialNorm C₂ n S₂ z₂ - ε < φ₂.val z₂)) :
      simplicialNorm C (n + 1) (Submodule.Quotient.mk z) =
        relSimplicialNorm C₁ n S₁ z₁ + relSimplicialNorm C₂ n S₂ z₂ := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b₁, c₁, hc₁, hb₁⟩ := rel_approx C₁ n S₁ z₁ (ε / 3) (by linarith)
    obtain ⟨b₂, c₂, hc₂, hb₂⟩ := rel_approx C₂ n S₂ z₂ (ε / 3) (by linarith)
    obtain ⟨w, hw, hwε, hwz⟩ := h1 (ε / 3) (by linarith) b₁ c₁ hc₁ b₂ c₂ hc₂
    have e1 : simplicialNorm C (n + 1) (Submodule.Quotient.mk z) ≤
        C.norm (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
          ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w) := by
      rw [← hwz]
      exact sn_le C n _
    have e2 := nadd' C (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
      ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)) w
    have e3 := nadd' C (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁))
      (ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂))
    have e4 := ι₁.norm_le (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁)
    have e5 := ι₂.norm_le (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨⟨φ₁, hφ₁, e1⟩, ⟨φ₂, hφ₂, e2⟩⟩ := h3 (ε / 2) (by linarith)
    obtain ⟨φ, hφ⟩ := h2 φ₁ φ₂ hφ₁ hφ₂
    have e3 := dual C n 1 φ zero_le_one z
    rw [hφ, one_mul] at e3
    have e4 := le_abs_self (φ₁.val z₁ + φ₂.val z₂)
    linarith

theorem dsum (C₁ C₂ : SeminormedChainComplex) (n : ℕ)
    (z₁ : LinearMap.ker (C₁.d n)) (z₂ : LinearMap.ker (C₂.d n)) :
    simplicialNorm (directSumL1 C₁ C₂) (n + 1)
      (Submodule.Quotient.mk (⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩ :
        LinearMap.ker ((directSumL1 C₁ C₂).d n)) : Homology (directSumL1 C₁ C₂) (n + 1)) =
    simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁ : Homology C₁ (n + 1)) +
      simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂ : Homology C₂ (n + 1)) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w₁, hw₁, e1⟩ := sn_approx C₁ n _ (ε / 2) (by linarith)
    obtain ⟨w₂, hw₂, e2⟩ := sn_approx C₂ n _ (ε / 2) (by linarith)
    have hmem : ((w₁.1, w₂.1) : (directSumL1 C₁ C₂).obj (n + 1)) ∈
        LinearMap.ker ((directSumL1 C₁ C₂).d n) := Prod.ext w₁.2 w₂.2
    have key : (Submodule.Quotient.mk (⟨_, hmem⟩ : LinearMap.ker ((directSumL1 C₁ C₂).d n)) :
        Homology (directSumL1 C₁ C₂) (n + 1)) = Submodule.Quotient.mk
        (⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩ : LinearMap.ker ((directSumL1 C₁ C₂).d n)) := by
      rw [Submodule.Quotient.eq] at hw₁ hw₂ ⊢
      rw [Submodule.mem_comap, LinearMap.mem_range] at hw₁ hw₂ ⊢
      obtain ⟨b₁, hb₁⟩ := hw₁
      obtain ⟨b₂, hb₂⟩ := hw₂
      exact ⟨(b₁, b₂), Prod.ext hb₁ hb₂⟩
    have h4 : simplicialNorm (directSumL1 C₁ C₂) (n + 1)
        (Submodule.Quotient.mk (⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩ :
          LinearMap.ker ((directSumL1 C₁ C₂).d n)) : Homology (directSumL1 C₁ C₂) (n + 1)) ≤
        C₁.norm (n + 1) w₁.1 + C₂.norm (n + 1) w₂.1 := by
      rw [← key]
      exact sn_le _ n _
    linarith
  · apply le_sn
    intro w hw
    rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range] at hw
    obtain ⟨b, hb⟩ := hw
    have m1 : w.1.1 ∈ LinearMap.ker (C₁.d n) :=
      LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp w.2))
    have m2 : w.1.2 ∈ LinearMap.ker (C₂.d n) :=
      LinearMap.mem_ker.mpr (congrArg Prod.snd (LinearMap.mem_ker.mp w.2))
    have h1 : (Submodule.Quotient.mk (⟨w.1.1, m1⟩ : LinearMap.ker (C₁.d n)) :
        Homology C₁ (n + 1)) = Submodule.Quotient.mk z₁ := by
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
      exact ⟨b.1, congrArg Prod.fst hb⟩
    have h2 : (Submodule.Quotient.mk (⟨w.1.2, m2⟩ : LinearMap.ker (C₂.d n)) :
        Homology C₂ (n + 1)) = Submodule.Quotient.mk z₂ := by
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
      exact ⟨b.2, congrArg Prod.snd hb⟩
    have e1 : simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁ : Homology C₁ (n + 1)) ≤
        C₁.norm (n + 1) w.1.1 := by
      rw [← h1]; exact sn_le C₁ n _
    have e2 : simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂ : Homology C₂ (n + 1)) ≤
        C₂.norm (n + 1) w.1.2 := by
      rw [← h2]; exact sn_le C₂ n _
    show _ ≤ C₁.norm (n + 1) w.1.1 + C₂.norm (n + 1) w.1.2
    linarith

def C7 : SeminormedChainComplex where
  obj _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  norm _ x := |x|
  norm_nonneg _ x := abs_nonneg x
  norm_zero _ := abs_zero
  norm_add_le _ x y := abs_add_le x y
  norm_smul _ r x := abs_mul r x

def C8 : SeminormedChainComplex where
  obj _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  norm _ _ := 0
  norm_nonneg _ _ := le_refl 0
  norm_zero _ := rfl
  norm_add_le _ _ _ := by norm_num
  norm_smul _ _ _ := by simp

def f8 : NormOneChainMap C8 C8 where
  map _ := (2 : ℝ) • LinearMap.id
  comm _ _ := by
    show (0 : ℝ) = (2 : ℝ) • (0 : ℝ)
    exact (smul_zero _).symm
  norm_le _ _ := le_refl 0

theorem aux7 (x : ℝ) (h : (0 : ℝ) = x - 1) : (1 : ℝ) ≤ |x| := by
  have h' : x = 1 := by linarith
  rw [h', abs_one]

theorem ex7 :∃ z : LinearMap.ker (C7.d 0),
    simplicialNorm C7 1 (Submodule.Quotient.mk z : Homology C7 1) = 1 := by
  refine ⟨⟨(1 : ℝ), LinearMap.mem_ker.mpr rfl⟩, le_antisymm ?_ ?_⟩
  · exact (sn_le C7 0 _).trans (le_of_eq (abs_one : |(1 : ℝ)| = 1))
  · apply le_sn C7 0
    intro w hw
    rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range] at hw
    obtain ⟨b, hb⟩ := hw
    exact aux7 w.1 hb

theorem ex8 : ∃ z : LinearMap.ker (C8.d 0),
    (Submodule.Quotient.mk z : Homology C8 1) ≠ 0 ∧
    inducedHomology f8 1 (Submodule.Quotient.mk z) = (2 : ℝ) • Submodule.Quotient.mk z ∧
    simplicialNorm C8 1 (Submodule.Quotient.mk z) = 0 := by
  refine ⟨⟨(1 : ℝ), LinearMap.mem_ker.mpr rfl⟩, ?_, ?_, ?_⟩
  · rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
    rintro ⟨b, hb⟩
    have h : (0 : ℝ) = 1 := hb
    norm_num at h
  · exact (ind_mk C8 C8 0 f8 _).trans (by rw [← Submodule.Quotient.mk_smul]; rfl)
  · exact le_antisymm (sn_le C8 0 _) (sn_nonneg C8 0 _)

end OMA.H187943

open OMA.H187943 in
theorem OMA.solution : type_of% @OMA.S_mo_187943.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨C7, ex7⟩, ⟨C8, f8, ex8⟩⟩
  · intro C i
    exact ⟨sn_nonneg C i, sn_add C i, sn_smul C i⟩
  · intro C D f i α
    exact sn_map C D i f α
  · intro C f i
    dsimp only
    intro d α hd h
    exact torus C i f d α hd h
  · intro C n K φ
    intro hK z
    exact dual C n K φ hK z
  · intro C₁ C₂ C n ι₁ ι₂ S₁ S₂ z₁ z₂
    intro z h1 h2 h3
    exact glue C₁ C₂ C n ι₁ ι₂ S₁ S₂ z₁ z₂ z h1 h2 h3
  · intro C₁ C₂ n
    dsimp only
    intro z₁ z₂
    exact dsum C₁ C₂ n z₁ z₂
