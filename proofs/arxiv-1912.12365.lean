import OMAStatements.S_arxiv_1912_12365

open OMA.S_arxiv_1912_12365 Matrix
open scoped ComplexOrder

private noncomputable def K (a : ℂ) : Kernel 1 :=
  fun g _ _ => if g = 1 then 1 else a

private noncomputable def sg : F →* ℤˣ :=
  FreeGroup.lift (fun _ => -1)

private lemma sg_short (g : F) (h : g.norm ≤ 1) (hn : g ≠ 1) : sg g = -1 := by
  have hh : g.toWord.length = 1 := by
    have hz : g.norm ≠ 0 := fun e => hn (FreeGroup.norm_eq_zero.mp e)
    change g.toWord.length ≤ 1 at h
    change g.toWord.length ≠ 0 at hz
    omega
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hh
  rw [← (FreeGroup.mk_toWord (x := g)), hp]
  rcases p with ⟨a,b⟩
  cases b <;> simp [sg]

private noncomputable def V {s : Finset F} (i : s × Fin 1) : ℂ :=
  ((sg i.1.val : ℤ) : ℂ)

private lemma gramK (s : Finset F) (a : ℂ) :
    kernelGram (K a) s = diagonal (fun _ => 1-a) +
      a • vecMulVec (fun _ => 1) (fun _ => 1) := by
  classical
  ext i j
  have he : i.1.val = j.1.val ↔ i = j := by
    constructor
    · intro h
      exact Prod.ext (Subtype.ext h) (Subsingleton.elim _ _)
    · rintro rfl
      rfl
  by_cases h : i = j
  · subst j
    simp [kernelGram, K, diagonal, vecMulVec]
  · simp [kernelGram, K, diagonal, vecMulVec, h, inv_mul_eq_one, he]

private lemma strictK (a : ℂ) (ha : 0 ≤ a) (hb : 0 < 1-a) : LocalStrict 1 (K a) := by
  classical
  refine ⟨?_, fun s _ => ?_⟩
  · ext i j
    have : i = j := Subsingleton.elim _ _
    subst j
    simp [K]
  rw [gramK]
  apply PosDef.add_posSemidef (.diagonal fun _ => hb)
  apply PosSemidef.smul _ ha
  change (vecMulVec (1 : s × Fin 1 → ℂ) 1).PosSemidef
  simpa only [star_one] using (posSemidef_vecMulVec_self_star (1 : s × Fin 1 → ℂ))

private lemma dom01 (s : Finset F) (hs : Admissible 1 s) :
    DominatedOn (K 0) (K (1/2)) (3/2) s := by
  classical
  unfold DominatedOn
  have eqm : ((↑(3/2 : ℝ) : ℂ) • kernelGram (K 0) s - kernelGram (K (1/2)) s) =
      (1/2 : ℂ) • vecMulVec (V (s := s)) (star V) := by
    ext i j
    have hh := hs i.1.val i.1.property j.1.val j.1.property
    by_cases e : i.1.val = j.1.val
    · rcases Int.units_eq_one_or (sg i.1.val) with hi | hi <;> rw [e] at hi <;>
        simp [kernelGram, K, V, vecMulVec, e, hi] <;> norm_num
    · have hn : i.1.val⁻¹ * j.1.val ≠ 1 := by simpa [inv_mul_eq_one] using e
      have hq := sg_short _ hh hn
      rw [map_mul, map_inv] at hq
      rcases Int.units_eq_one_or (sg i.1.val) with hi | hi <;>
        rcases Int.units_eq_one_or (sg j.1.val) with hj | hj <;>
        simp [hi, hj] at hq <;>
        simp [kernelGram, K, V, vecMulVec, hn, hi, hj] <;> norm_num at *
  rw [eqm]
  exact (posSemidef_vecMulVec_self_star V).smul (by norm_num [Complex.le_def, Complex.div_re, Complex.div_im])

private lemma dom10 (s : Finset F) :
    DominatedOn (K (1/2)) (K 0) 2 s := by
  classical
  unfold DominatedOn
  have eqm : ((↑(2 : ℝ) : ℂ) • kernelGram (K (1/2)) s - kernelGram (K 0) s) =
      vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext i j
    by_cases e : i.1.val⁻¹ * j.1.val = 1 <;>
      simp [kernelGram, K, vecMulVec, e] <;> norm_num
  rw [eqm]
  change (vecMulVec (1 : s × Fin 1 → ℂ) 1).PosSemidef
  simpa only [star_one] using (posSemidef_vecMulVec_self_star (1 : s × Fin 1 → ℂ))

private lemma chainNull (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.PosSemidef)
    (b : ℂ) (hb : b = 1 ∨ b = -1)
    (hdiag : ∀ i, A i i = 1)
    (h01 : A 0 1 = b) (h10 : A 1 0 = b)
    (h12 : A 1 2 = b) (h21 : A 2 1 = b) :
    A *ᵥ (![1,0,-1] : Fin 3 → ℂ) = 0 := by
  rcases hb with rfl | rfl
  · have h₁ := (hA.dotProduct_mulVec_zero_iff ![1,-1,0]).mp (by
      simp [dotProduct, mulVec, Fin.sum_univ_three, hdiag, h01, h10])
    have h₂ := (hA.dotProduct_mulVec_zero_iff ![0,1,-1]).mp (by
      simp [dotProduct, mulVec, Fin.sum_univ_three, hdiag, h12, h21])
    have he : (![1,0,-1] : Fin 3 → ℂ) = ![1,-1,0] + ![0,1,-1] := by
      ext i; fin_cases i <;> norm_num
    rw [he, mulVec_add, h₁, h₂, add_zero]
  · have h₁ := (hA.dotProduct_mulVec_zero_iff ![1,1,0]).mp (by
      simp [dotProduct, mulVec, Fin.sum_univ_three, hdiag, h01, h10])
    have h₂ := (hA.dotProduct_mulVec_zero_iff ![0,1,1]).mp (by
      simp [dotProduct, mulVec, Fin.sum_univ_three, hdiag, h12, h21])
    have he : (![1,0,-1] : Fin 3 → ℂ) = ![1,1,0] - ![0,1,1] := by
      ext i; fin_cases i <;> norm_num
    rw [he, mulVec_sub, h₁, h₂, sub_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_12365.main) := by
  classical
  intro h
  let C : Fin 2 → Kernel 1 := ![K 0, K (1/2)]
  obtain ⟨D,hD,he⟩ := h 1 1 2 1 (by norm_num) C (by
    intro i
    fin_cases i
    · exact strictK 0 (by norm_num) (by norm_num)
    · exact strictK (1/2) (by norm_num [Complex.le_def, Complex.div_re, Complex.div_im]) (by norm_num [Complex.lt_def, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im]))
  let a : F := FreeGroup.of 0
  let f : Fin 3 → F := ![1,a,a^2]
  let s := Finset.univ.image f
  let e : Fin 3 → s × Fin 1 := fun i => (⟨f i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,0)
  let A := (kernelGram (D 0) s).submatrix e e
  let B := (kernelGram (D 1) s).submatrix e e
  have ha : a ≠ 1 := FreeGroup.of_ne_one _
  have hf : Function.Injective f := by
    have hf' (i : Fin 3) : (f i).norm = i.val := by
      fin_cases i <;> simp [f,a,FreeGroup.norm_one]
    intro i j hij
    apply Fin.ext
    rw [← hf' i, ← hf' j, hij]
  have hA : A.PosDef := (hD 0).1 s |>.submatrix (by
    intro i j hh
    apply hf
    exact congrArg (fun x : s × Fin 1 => x.1.val) hh)
  have hM : (((3/2 : ℂ) • A - B)).PosSemidef := by
    have h' := ((he 0 1 (3/2)).mp (fun s hs => dom01 s hs) s).submatrix e
    simpa [A,B,DominatedOn,submatrix_sub,submatrix_smul] using h'
  have hN : (((2 : ℂ) • B - A)).PosSemidef := by
    have h' := ((he 1 0 2).mp (fun s _ => dom10 s) s).submatrix e
    simpa [A,B,DominatedOn,submatrix_sub,submatrix_smul] using h'
  have hlocal (i j : Fin 3) (hn : (f i)⁻¹ * f j = 1 ∨ (f i)⁻¹ * f j = a ∨ (f i)⁻¹ * f j = a⁻¹) :
      A i j = K 0 ((f i)⁻¹ * f j) 0 0 ∧ B i j = K (1/2) ((f i)⁻¹ * f j) 0 0 := by
    have hn' : ((f i)⁻¹ * f j).norm ≤ 1 := by
      rcases hn with h | h | h <;> rw [h] <;> simp [a,FreeGroup.norm_one]
    exact ⟨congrFun (congrFun ((hD 0).2 _ hn') 0) 0, congrFun (congrFun ((hD 1).2 _ hn') 0) 0⟩
  have hd (i : Fin 3) := hlocal i i (Or.inl (inv_mul_cancel _))
  have h01 := hlocal 0 1 (by simp [f])
  have h10 := hlocal 1 0 (by simp [f])
  have h12 := hlocal 1 2 (by simp [f,pow_two])
  have h21 := hlocal 2 1 (by simp [f,pow_two])
  simp [f,K,ha,pow_two] at hd h01 h10 h12 h21
  have hM' := chainNull ((2 : ℂ) • ((3/2 : ℂ) • A - B)) (hM.smul (by norm_num : (0:ℂ) ≤ 2)) (-1)
    (Or.inr rfl) (fun i => by simp [hd i] <;> norm_num)
    (by simp [h01] <;> norm_num) (by simp [h10] <;> norm_num)
    (by simp [h12] <;> norm_num) (by simp [h21] <;> norm_num)
  have hN' := chainNull _ hN 1 (Or.inl rfl) (fun i => by simp [hd i] <;> norm_num)
    (by simp [h01] <;> norm_num) (by simp [h10] <;> norm_num)
    (by simp [h12] <;> norm_num) (by simp [h21] <;> norm_num)
  let x : Fin 3 → ℂ := ![1,0,-1]
  have hx : x ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [x] at this
  have hm := hA.dotProduct_mulVec_pos hx
  change _ < star x ⬝ᵥ (A *ᵥ x) at hm
  change ((2 : ℂ) • ((3/2 : ℂ) • A - B)) *ᵥ x = 0 at hM'
  change ((2 : ℂ) • B - A) *ᵥ x = 0 at hN'
  have hz : (A + A) *ᵥ x = 0 := by
    have heq : A + A = (2 : ℂ) • ((3/2 : ℂ) • A - B) + ((2 : ℂ) • B - A) := by
      ext i j
      simp
      ring
    rw [heq, add_mulVec, hM', hN', add_zero]
  have hz' : A *ᵥ x = 0 := by
    rw [add_mulVec, ← two_smul ℂ] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  simp [hz'] at hm
