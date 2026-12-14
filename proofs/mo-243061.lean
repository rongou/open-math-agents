import OMAStatements.S_mo_243061

open OMA.S_mo_243061

namespace OMA.P_mo_243061

open CategoryTheory groupCohomology

universe u

section Cochains

variable {G A : Type u} [Group G] [Ring A] [MulSemiringAction G A]

lemma prod_ofFn_append {p q : ℕ} (g : Fin (p + q) → G) :
    (List.ofFn g).prod =
      (List.ofFn (fun i : Fin p => g (Fin.castAdd q i))).prod *
      (List.ofFn (fun j : Fin q => g (Fin.natAdd p j))).prod := by
  induction p with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, one_mul]
    congr 1
    rw [List.ofFn_congr (zero_add q) g]
    congr 1
    ext j
    congr 1
    ext
    simp
  | succ p ih =>
    have hsucc : p + 1 + q = (p + q) + 1 := Nat.succ_add p q
    have hlhs : (List.ofFn g).prod =
        g (Fin.cast hsucc.symm 0) *
          (List.ofFn (fun i : Fin (p + q) => g (Fin.cast hsucc.symm i.succ))).prod := by
      rw [List.ofFn_congr hsucc g, List.ofFn_succ, List.prod_cons]
    have h0 : g (Fin.cast hsucc.symm 0) = g (Fin.castAdd q 0) := by congr 1
    have hf : (fun i : Fin p => g (Fin.cast hsucc.symm (Fin.castAdd q i).succ)) =
        (fun i : Fin p => g (Fin.castAdd q i.succ)) := by
      ext i; congr 1
    have hb : (fun j : Fin q => g (Fin.cast hsucc.symm (Fin.natAdd p j).succ)) =
        (fun j : Fin q => g (Fin.natAdd (p + 1) j)) := by
      ext j; congr 1; ext; simp; omega
    rw [hlhs, List.ofFn_succ, List.prod_cons, mul_assoc,
      ih (fun i : Fin (p + q) => g (Fin.cast hsucc.symm i.succ)), h0, hf, hb]

lemma prod_ofFn_contractNth {p : ℕ} (g : Fin (p + 1) → G) (j : Fin p) :
    (List.ofFn (Fin.contractNth j.castSucc (· * ·) g)).prod = (List.ofFn g).prod := by
  induction p with
  | zero => exact j.elim0
  | succ p ih =>
    refine Fin.cases ?_ ?_ j
    · rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
          List.ofFn_succ, List.prod_cons, ← mul_assoc]
      have h0 : Fin.contractNth (0 : Fin (p + 1)).castSucc (· * ·) g 0 = g 0 * g 1 := by
        simpa using Fin.contractNth_apply_of_eq (0 : Fin (p + 1)).castSucc (· * ·) g 0 rfl
      have htail : (fun k : Fin p => Fin.contractNth (0 : Fin (p + 1)).castSucc (· * ·) g k.succ) =
          (fun k : Fin p => g k.succ.succ) := by
        ext k
        exact Fin.contractNth_apply_of_gt (0 : Fin (p + 1)).castSucc (· * ·) g k.succ (Nat.succ_pos _)
      rw [h0, htail, Fin.succ_zero_eq_one]
    · intro j'
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      have h0 : Fin.contractNth j'.succ.castSucc (· * ·) g 0 = g 0 := by
        exact Fin.contractNth_apply_of_lt j'.succ.castSucc (· * ·) g 0 (Nat.succ_pos _)
      have htail : (fun k : Fin p => Fin.contractNth j'.succ.castSucc (· * ·) g k.succ) =
          Fin.contractNth j'.castSucc (· * ·) (fun k => g k.succ) := by
        ext k
        simp only [Fin.contractNth, Fin.val_castSucc, Fin.val_succ, add_lt_add_iff_right,
          add_left_inj]
        split_ifs <;> rfl
      rw [h0, htail, ih (fun k => g k.succ) j']

lemma ulift_zsmul_eq (r : ULift.{u} ℤ) (a : A) : r • a = r.down • a := rfl

lemma ulift_zsmul_mul (r : ULift.{u} ℤ) (a b : A) : r • (a * b) = (r • a) * b := by
  simp only [ulift_zsmul_eq, smul_mul_assoc]

lemma ulift_mul_zsmul (r : ULift.{u} ℤ) (a b : A) : r • (a * b) = a * (r • b) := by
  simp only [ulift_zsmul_eq, mul_smul_comm]

lemma ulift_zsmul_smul (r : ULift.{u} ℤ) (g : G) (a : A) : g • (r • a) = r • (g • a) := by
  simp only [ulift_zsmul_eq]
  exact smul_comm g r.down a

lemma cupCochain_add_left {p q : ℕ} (f₁ f₂ : (Fin p → G) → A) (h : (Fin q → G) → A) :
    cupCochain (f₁ + f₂) h = cupCochain f₁ h + cupCochain f₂ h := by
  ext g
  simp [cupCochain, add_mul]

lemma cupCochain_add_right {p q : ℕ} (f : (Fin p → G) → A) (h₁ h₂ : (Fin q → G) → A) :
    cupCochain f (h₁ + h₂) = cupCochain f h₁ + cupCochain f h₂ := by
  ext g
  simp [cupCochain, smul_add, mul_add]

lemma d_one :
    inhomogeneousCochains.d (coefficientRep G A) 0 (fun _ : Fin 0 → G => (1 : A)) = 0 := by
  ext g
  change g 0 • (1 : A) + ∑ j : Fin 1, (-1 : ULift.{u} ℤ) ^ ((j : ℕ) + 1) • (1 : A) = 0
  simp [smul_one, ulift_zsmul_eq]

lemma d_cupCochain {p q : ℕ} (f : (Fin p → G) → A) (h : (Fin q → G) → A)
    (g : Fin (p + q + 1) → G) :
    inhomogeneousCochains.d (coefficientRep G A) (p + q) (cupCochain f h) g =
      cupCochain (inhomogeneousCochains.d (coefficientRep G A) p f) h
        (fun i => g (Fin.cast (Nat.succ_add p q) i)) +
      ((-1 : ULift.{u} ℤ) ^ p) •
        cupCochain f (inhomogeneousCochains.d (coefficientRep G A) q h) g := by
  let gFront : Fin (p + 1) → G := fun i => g (Fin.cast (Nat.succ_add p q) (Fin.castAdd q i))
  let gFront0 : Fin p → G := fun i => g (Fin.castAdd (q + 1) i)
  let gBack : Fin q → G := fun j => g (Fin.cast (Nat.succ_add p q) (Fin.natAdd (p + 1) j))
  let gBack' : Fin (q + 1) → G := fun j => g (Fin.natAdd p j)
  have hgFront_succ : (fun i : Fin p => gFront i.succ) =
      (fun i : Fin p => g (Fin.castAdd q i).succ) := by
    ext i; dsimp [gFront]; congr 1
  have hgFront_castSucc : (fun i : Fin p => gFront i.castSucc) = gFront0 := by
    ext i; dsimp [gFront, gFront0]; congr 1
  have hgBack'_succ : (fun j : Fin q => gBack' j.succ) = gBack := by
    ext j; dsimp [gBack', gBack]; congr 1; ext; simp; omega
  have hgBack'_zero : gBack' 0 = gFront (Fin.last p) := by
    dsimp [gBack', gFront]; congr 1
  have hgFront_zero : gFront 0 = g 0 := by
    dsimp [gFront]; congr 1
  have hprod_succ : (List.ofFn gFront).prod =
      g 0 * (List.ofFn (fun i : Fin p => g (Fin.castAdd q i).succ)).prod := by
    rw [List.ofFn_succ, List.prod_cons, hgFront_zero, hgFront_succ]
  have hprod_last : (List.ofFn gFront).prod = (List.ofFn gFront0).prod * gBack' 0 := by
    rw [List.ofFn_succ', List.prod_concat, hgFront_castSucc, hgBack'_zero]
  change g 0 • cupCochain f h (fun i => g i.succ) +
      ∑ j : Fin (p + q + 1), (-1 : ULift.{u} ℤ) ^ ((j : ℕ) + 1) •
        cupCochain f h (Fin.contractNth j (· * ·) g) =
    (gFront 0 • f (fun i => gFront i.succ) +
      ∑ j : Fin (p + 1), (-1 : ULift.{u} ℤ) ^ ((j : ℕ) + 1) •
        f (Fin.contractNth j (· * ·) gFront)) *
      ((List.ofFn gFront).prod • h gBack) +
    ((-1 : ULift.{u} ℤ) ^ p) •
      (f gFront0 * ((List.ofFn gFront0).prod •
        (gBack' 0 • h (fun j => gBack' j.succ) +
          ∑ j : Fin (q + 1), (-1 : ULift.{u} ℤ) ^ ((j : ℕ) + 1) •
            h (Fin.contractNth j (· * ·) gBack'))))
  have hL0 : g 0 • cupCochain f h (fun i => g i.succ) =
      (gFront 0 • f (fun i => gFront i.succ)) * ((List.ofFn gFront).prod • h gBack) := by
    have hL0_back : (fun j : Fin q => g (Fin.natAdd p j).succ) = gBack := by
      ext j; dsimp [gBack]; congr 1; ext; simp; omega
    dsimp [cupCochain]
    rw [smul_mul', ← mul_smul, ← hprod_succ, hgFront_zero, hgFront_succ, hL0_back]
  have hLsum :
      ∑ j : Fin (p + q + 1), (-1 : ULift.{u} ℤ) ^ ((j : ℕ) + 1) •
        cupCochain f h (Fin.contractNth j (· * ·) g) =
      (∑ j₁ : Fin p, (-1 : ULift.{u} ℤ) ^ ((j₁ : ℕ) + 1) •
        (f (Fin.contractNth j₁.castSucc (· * ·) gFront) * ((List.ofFn gFront).prod • h gBack))) +
      (∑ j₂ : Fin (q + 1), (-1 : ULift.{u} ℤ) ^ (p + (j₂ : ℕ) + 1) •
        (f gFront0 * ((List.ofFn gFront0).prod • h (Fin.contractNth j₂ (· * ·) gBack')))) := by
    change ∑ j : Fin (p + (q + 1)), (-1 : ULift.{u} ℤ) ^ ((j : ℕ) + 1) •
        cupCochain f h (Fin.contractNth j (· * ·) g) = _
    rw [Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j₁ _
      simp only [Fin.val_castAdd]
      congr 1
      dsimp [cupCochain]
      have hfront : (fun i : Fin p => Fin.contractNth (Fin.castAdd (q + 1) j₁) (· * ·) g (Fin.castAdd q i)) =
          Fin.contractNth j₁.castSucc (· * ·) gFront := by
        ext i
        simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_castSucc]
        split_ifs with h1 h2
        · dsimp [gFront]; congr 1
        · dsimp [gFront]; congr 1 <;> (congr 1; try (ext; simp))
        · dsimp [gFront]; congr 1
      have hback : (fun k : Fin q => Fin.contractNth (Fin.castAdd (q + 1) j₁) (· * ·) g (Fin.natAdd p k)) =
          gBack := by
        ext k
        have hlt : ((Fin.castAdd (q + 1) j₁ : Fin (p + (q + 1))) : ℕ) < ((Fin.natAdd p k : Fin (p + q)) : ℕ) := by
          simp; omega
        rw [Fin.contractNth_apply_of_gt _ _ _ _ hlt]
        dsimp [gBack]; congr 1; ext; simp; omega
      rw [hfront, hback, prod_ofFn_contractNth]
    · apply Finset.sum_congr rfl
      intro j₂ _
      simp only [Fin.val_natAdd]
      congr 1
      dsimp [cupCochain]
      have hfront : (fun i : Fin p =>
            Fin.contractNth (Fin.natAdd p j₂ : Fin (p + (q + 1))) (· * ·) g (Fin.castAdd q i)) =
          gFront0 := by
        ext i
        have hlt : ((Fin.castAdd q i : Fin (p + q)) : ℕ) < ((Fin.natAdd p j₂ : Fin (p + (q + 1))) : ℕ) := by
          simp; omega
        rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt]
        dsimp [gFront0]; congr 1
      have hback : (fun k : Fin q =>
            Fin.contractNth (Fin.natAdd p j₂ : Fin (p + (q + 1))) (· * ·) g (Fin.natAdd p k)) =
          Fin.contractNth j₂ (· * ·) gBack' := by
        ext k
        simp only [Fin.contractNth, Fin.val_natAdd, add_lt_add_iff_left, add_right_inj]
        split_ifs with h1 h2
        · dsimp [gBack']; try congr 1
        · dsimp [gBack']; congr 1 <;> (try congr 1; try (ext; simp))
        · dsimp [gBack']; try congr 1
      rw [hfront, hback]
  rw [hL0, hLsum]
  have hR1 :
      (∑ j : Fin (p + 1), (-1 : ULift.{u} ℤ) ^ ((j : ℕ) + 1) •
        f (Fin.contractNth j (· * ·) gFront)) =
      (∑ j₁ : Fin p, (-1 : ULift.{u} ℤ) ^ ((j₁ : ℕ) + 1) •
        f (Fin.contractNth j₁.castSucc (· * ·) gFront)) +
      ((-1 : ULift.{u} ℤ) ^ (p + 1)) • f gFront0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    refine congrArg (fun z => _ + ((-1 : ULift.{u} ℤ) ^ (p + 1)) • f z) ?_
    ext i
    rw [Fin.contractNth_apply_of_lt _ _ _ _ i.isLt]
    dsimp [gFront, gFront0]; congr 1
  rw [hR1, add_mul, add_mul, Finset.sum_mul]
  simp only [← ulift_zsmul_mul]
  rw [smul_add, mul_add, smul_add, Finset.smul_sum, Finset.mul_sum, Finset.smul_sum]
  rw [← mul_smul, ← hprod_last, hgBack'_succ]
  have hcancel :
      ((-1 : ULift.{u} ℤ) ^ (p + 1)) • (f gFront0 * ((List.ofFn gFront).prod • h gBack)) +
      ((-1 : ULift.{u} ℤ) ^ p) • (f gFront0 * ((List.ofFn gFront).prod • h gBack)) = 0 := by
    rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]
  have hRsum :
      ∑ j₂ : Fin (q + 1), ((-1 : ULift.{u} ℤ) ^ p) •
        (f gFront0 * ((List.ofFn gFront0).prod •
          ((-1 : ULift.{u} ℤ) ^ ((j₂ : ℕ) + 1) • h (Fin.contractNth j₂ (· * ·) gBack')))) =
      ∑ j₂ : Fin (q + 1), (-1 : ULift.{u} ℤ) ^ (p + (j₂ : ℕ) + 1) •
        (f gFront0 * ((List.ofFn gFront0).prod • h (Fin.contractNth j₂ (· * ·) gBack'))) := by
    apply Finset.sum_congr rfl
    intro j₂ _
    rw [ulift_zsmul_smul, ← ulift_mul_zsmul, ← mul_smul, ← pow_add, add_assoc]
  rw [hRsum]
  have hstep : ∀ a b c d e : A, d + e = 0 → a + (b + c) = (a + (b + d)) + (e + c) := by
    intro a b c d e hde
    calc a + (b + c) = a + (b + (0 + c)) := by rw [zero_add]
      _ = a + (b + ((d + e) + c)) := by rw [hde]
      _ = (a + (b + d)) + (e + c) := by abel
  exact hstep _ _ _ _ _ hcancel

lemma d_iCocycles {p : ℕ} (x : cocycles (coefficientRep G A) p) :
    inhomogeneousCochains.d (coefficientRep G A) p (iCocycles (coefficientRep G A) p x) = 0 := by
  have h := congr_arg (fun f => f x)
    ((inhomogeneousCochains (coefficientRep G A)).iCycles_d p (p + 1))
  simpa [inhomogeneousCochains.d_def] using h

lemma d_eq_cast {i j : ℕ} (h : i + 1 = j)
    (c : (inhomogeneousCochains (coefficientRep G A)).X i) (g : Fin j → G) :
    ((inhomogeneousCochains (coefficientRep G A)).d i j c) g =
      inhomogeneousCochains.d (coefficientRep G A) i c (fun k => g (Fin.cast h k)) := by
  subst h
  simp [inhomogeneousCochains.d_def]

lemma cocycles_ext {n : ℕ} {x y : cocycles (coefficientRep G A) n}
    (h : iCocycles (coefficientRep G A) n x = iCocycles (coefficientRep G A) n y) : x = y :=
  (ModuleCat.mono_iff_injective (iCocycles (coefficientRep G A) n)).1 inferInstance h

noncomputable def oneCocycle : cocycles (coefficientRep G A) 0 :=
  cocyclesMk (fun _ : Fin 0 → G => (1 : A)) d_one

lemma iCocycles_oneCocycle (g : Fin 0 → G) :
    iCocycles (coefficientRep G A) 0 oneCocycle g = (1 : A) := by
  rw [oneCocycle, iCocycles_mk]

noncomputable def cupCocycle {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) : cocycles (coefficientRep G A) (p + q) :=
  cocyclesMk
    (cupCochain (iCocycles (coefficientRep G A) p x) (iCocycles (coefficientRep G A) q y))
    (by
      ext g
      rw [d_cupCochain, d_iCocycles x, d_iCocycles y]
      have h1 : (0 : (inhomogeneousCochains (coefficientRep G A)).X (p + 1))
          (fun i => g (Fin.cast (Nat.succ_add p q) (Fin.castAdd q i))) = 0 := rfl
      have h2 : (0 : (inhomogeneousCochains (coefficientRep G A)).X (q + 1))
          (fun j => g (Fin.natAdd p j)) = 0 := rfl
      have h3 : (0 : (inhomogeneousCochains (coefficientRep G A)).X (p + q + 1)) g = 0 := rfl
      dsimp only [cupCochain]
      rw [h1, h2, h3, zero_mul, smul_zero, mul_zero, smul_zero, add_zero])

lemma iCocycles_cupCocycle {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) :
    iCocycles (coefficientRep G A) (p + q) (cupCocycle x y) =
      cupCochain (iCocycles (coefficientRep G A) p x) (iCocycles (coefficientRep G A) q y) := by
  unfold cupCocycle
  exact iCocycles_mk _ _

lemma cupCocycle_add_left {p q : ℕ} (x₁ x₂ : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) :
    cupCocycle (x₁ + x₂) y = cupCocycle x₁ y + cupCocycle x₂ y := by
  apply cocycles_ext
  rw [iCocycles_cupCocycle, map_add, map_add, iCocycles_cupCocycle, iCocycles_cupCocycle,
    cupCochain_add_left]

lemma cupCocycle_add_right {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y₁ y₂ : cocycles (coefficientRep G A) q) :
    cupCocycle x (y₁ + y₂) = cupCocycle x y₁ + cupCocycle x y₂ := by
  apply cocycles_ext
  rw [iCocycles_cupCocycle, map_add, map_add, iCocycles_cupCocycle, iCocycles_cupCocycle,
    cupCochain_add_right]

noncomputable def cupLeftCocycle {p q : ℕ} (x : cocycles (coefficientRep G A) p) :
    cocycles (coefficientRep G A) q ⟶ groupCohomology (coefficientRep G A) (p + q) :=
  ModuleCat.ofHom
    ({ toFun := fun y => π (coefficientRep G A) (p + q) (cupCocycle x y)
       map_add' := fun y₁ y₂ => by rw [cupCocycle_add_right, map_add]
       map_smul' := fun r y => by
         have hr : r = (r.down : ULift.{u} ℤ) := by rcases r with ⟨n⟩; rfl
         rw [hr, RingHom.id_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
         let φ : cocycles (coefficientRep G A) q →+
             groupCohomology (coefficientRep G A) (p + q) :=
           AddMonoidHom.mk' (fun b => π (coefficientRep G A) (p + q) (cupCocycle x b))
             fun b₁ b₂ => by rw [cupCocycle_add_right, map_add]
         exact φ.map_zsmul r.down y } :
      cocycles (coefficientRep G A) q →ₗ[ULift.{u} ℤ] groupCohomology (coefficientRep G A) (p + q))

lemma toCycles_comp_cupLeftCocycle_aux {p q' m : ℕ} (hm : m = q')
    (x : cocycles (coefficientRep G A) p) :
    (inhomogeneousCochains (coefficientRep G A)).toCycles m (q' + 1) ≫ cupLeftCocycle x = 0 := by
  subst m
  ext b
  change π (coefficientRep G A) (p + (q' + 1))
      (cupCocycle x ((inhomogeneousCochains (coefficientRep G A)).toCycles q' (q' + 1) b)) = 0
  let c : (inhomogeneousCochains (coefficientRep G A)).X (p + q') :=
    ((-1 : ULift.{u} ℤ) ^ p) • cupCochain (iCocycles (coefficientRep G A) p x) b
  have hcoc : cupCocycle x ((inhomogeneousCochains (coefficientRep G A)).toCycles q' (q' + 1) b) =
      (inhomogeneousCochains (coefficientRep G A)).toCycles (p + q') (p + (q' + 1)) c := by
    apply cocycles_ext
    have hi_b : iCocycles (coefficientRep G A) (q' + 1)
        ((inhomogeneousCochains (coefficientRep G A)).toCycles q' (q' + 1) b) =
        inhomogeneousCochains.d (coefficientRep G A) q' b := by
      rw [← inhomogeneousCochains.d_def]
      exact congr_arg (fun f => f b)
        ((inhomogeneousCochains (coefficientRep G A)).toCycles_i q' (q' + 1))
    have hi_c : iCocycles (coefficientRep G A) (p + (q' + 1))
        ((inhomogeneousCochains (coefficientRep G A)).toCycles (p + q') (p + (q' + 1)) c) =
        inhomogeneousCochains.d (coefficientRep G A) (p + q') c := by
      rw [← inhomogeneousCochains.d_def]
      exact congr_arg (fun f => f c)
        ((inhomogeneousCochains (coefficientRep G A)).toCycles_i (p + q') (p + (q' + 1)))
    rw [iCocycles_cupCocycle, hi_b, hi_c]
    ext g
    dsimp only [c]
    rw [map_smul]
    change cupCochain (iCocycles (coefficientRep G A) p x)
        (inhomogeneousCochains.d (coefficientRep G A) q' b) g =
      ((-1 : ULift.{u} ℤ) ^ p) •
        inhomogeneousCochains.d (coefficientRep G A) (p + q')
          (cupCochain (iCocycles (coefficientRep G A) p x) b) g
    rw [d_cupCochain, d_iCocycles x]
    have hzero : (0 : (inhomogeneousCochains (coefficientRep G A)).X (p + 1))
        (fun i : Fin (p + 1) => g (Fin.cast (Nat.succ_add p q') (Fin.castAdd q' i))) = 0 := rfl
    have hsq : (-1 : ULift.{u} ℤ) ^ (p + p) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    dsimp only [cupCochain]
    rw [hzero, zero_mul, zero_add, ← mul_smul, ← pow_add, hsq, one_smul]
  rw [hcoc]
  exact congr_arg (fun f => f c)
    ((inhomogeneousCochains (coefficientRep G A)).toCycles_comp_homologyπ (p + q') (p + (q' + 1)))

lemma toCycles_comp_cupLeftCocycle {p q : ℕ} (x : cocycles (coefficientRep G A) p) :
    ((inhomogeneousCochains (coefficientRep G A)).sc q).toCycles ≫ cupLeftCocycle x = 0 := by
  cases q with
  | zero =>
    have h0 : ((inhomogeneousCochains (coefficientRep G A)).sc 0).toCycles = 0 := by
      exact (inhomogeneousCochains (coefficientRep G A)).toCycles_eq_zero (by simp)
    rw [h0]
    ext b
    exact map_zero (cupLeftCocycle x).hom
  | succ q' =>
    exact toCycles_comp_cupLeftCocycle_aux ((ComplexShape.up ℕ).prev_eq' rfl) x

noncomputable def cupLeft {p q : ℕ} (x : cocycles (coefficientRep G A) p) :
    groupCohomology (coefficientRep G A) q ⟶ groupCohomology (coefficientRep G A) (p + q) :=
  ((inhomogeneousCochains (coefficientRep G A)).sc q).descHomology
    (cupLeftCocycle x) (toCycles_comp_cupLeftCocycle x)

lemma cupLeft_π {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) :
    cupLeft x (π (coefficientRep G A) q y) =
      π (coefficientRep G A) (p + q) (cupCocycle x y) := by
  exact congr_arg (fun f => f y)
    (((inhomogeneousCochains (coefficientRep G A)).sc q).π_descHomology
      (cupLeftCocycle x) (toCycles_comp_cupLeftCocycle x))

noncomputable def cupCocycleToHom (p q : ℕ) :
    cocycles (coefficientRep G A) p ⟶
      ModuleCat.of (ULift.{u} ℤ)
        (groupCohomology (coefficientRep G A) q →ₗ[ULift.{u} ℤ]
          groupCohomology (coefficientRep G A) (p + q)) :=
  ModuleCat.ofHom
    ({ toFun := fun x => (cupLeft x).hom
       map_add' := fun x₁ x₂ => by
         ext hy
         refine groupCohomology_induction_on hy fun y => ?_
         change cupLeft (x₁ + x₂) (π (coefficientRep G A) q y) =
           cupLeft x₁ (π (coefficientRep G A) q y) + cupLeft x₂ (π (coefficientRep G A) q y)
         rw [cupLeft_π, cupLeft_π, cupLeft_π, cupCocycle_add_left, map_add]
       map_smul' := fun r x => by
         have hr : r = (r.down : ULift.{u} ℤ) := by
           rcases r with ⟨n⟩; rfl
         rw [hr, RingHom.id_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
         ext hy
         refine groupCohomology_induction_on hy fun y => ?_
         rw [LinearMap.smul_apply]
         let φ : cocycles (coefficientRep G A) p →+ groupCohomology (coefficientRep G A) (p + q) :=
           AddMonoidHom.mk' (fun a => (cupLeft a).hom (π (coefficientRep G A) q y)) fun a b => by
             change cupLeft (a + b) (π (coefficientRep G A) q y) =
               cupLeft a (π (coefficientRep G A) q y) + cupLeft b (π (coefficientRep G A) q y)
             rw [cupLeft_π, cupLeft_π, cupLeft_π, cupCocycle_add_left, map_add]
         exact φ.map_zsmul r.down x } :
      cocycles (coefficientRep G A) p →ₗ[ULift.{u} ℤ]
        (groupCohomology (coefficientRep G A) q →ₗ[ULift.{u} ℤ]
          groupCohomology (coefficientRep G A) (p + q)))

lemma toCycles_comp_cupCocycleToHom_aux {p' m : ℕ} (hm : m = p') (q : ℕ) :
    (inhomogeneousCochains (coefficientRep G A)).toCycles m (p' + 1) ≫ cupCocycleToHom (p' + 1) q =
      0 := by
  subst m
  ext a hy
  refine groupCohomology_induction_on hy fun y => ?_
  change cupLeft ((inhomogeneousCochains (coefficientRep G A)).toCycles p' (p' + 1) a)
      (π (coefficientRep G A) q y) = 0
  rw [cupLeft_π]
  let c : (inhomogeneousCochains (coefficientRep G A)).X (p' + q) :=
    cupCochain a (iCocycles (coefficientRep G A) q y)
  have hcoc :
      cupCocycle ((inhomogeneousCochains (coefficientRep G A)).toCycles p' (p' + 1) a) y =
      (inhomogeneousCochains (coefficientRep G A)).toCycles (p' + q) (p' + 1 + q) c := by
    apply cocycles_ext
    have hi_a : iCocycles (coefficientRep G A) (p' + 1)
        ((inhomogeneousCochains (coefficientRep G A)).toCycles p' (p' + 1) a) =
        inhomogeneousCochains.d (coefficientRep G A) p' a := by
      rw [← inhomogeneousCochains.d_def]
      exact congr_arg (fun f => f a)
        ((inhomogeneousCochains (coefficientRep G A)).toCycles_i p' (p' + 1))
    have hi_c : iCocycles (coefficientRep G A) (p' + 1 + q)
        ((inhomogeneousCochains (coefficientRep G A)).toCycles (p' + q) (p' + 1 + q) c) =
        (inhomogeneousCochains (coefficientRep G A)).d (p' + q) (p' + 1 + q) c := by
      exact congr_arg (fun f => f c)
        ((inhomogeneousCochains (coefficientRep G A)).toCycles_i (p' + q) (p' + 1 + q))
    rw [iCocycles_cupCocycle, hi_a, hi_c]
    ext g
    rw [d_eq_cast (Nat.succ_add p' q).symm c g]
    dsimp only [c]
    rw [d_cupCochain, d_iCocycles y]
    have hfront : (fun i : Fin (p' + 1) =>
        g (Fin.cast (Nat.succ_add p' q).symm (Fin.cast (Nat.succ_add p' q) (Fin.castAdd q i)))) =
        (fun i : Fin (p' + 1) => g (Fin.castAdd q i)) := by
      ext i; congr 1
    have hback : (fun j : Fin q =>
        g (Fin.cast (Nat.succ_add p' q).symm (Fin.cast (Nat.succ_add p' q) (Fin.natAdd (p' + 1) j)))) =
        (fun j : Fin q => g (Fin.natAdd (p' + 1) j)) := by
      ext j; congr 1
    have hzero : (0 : (inhomogeneousCochains (coefficientRep G A)).X (q + 1))
        (fun j : Fin (q + 1) => g (Fin.cast (Nat.succ_add p' q).symm (Fin.natAdd p' j))) = 0 := rfl
    dsimp only [cupCochain]
    rw [hfront, hback, hzero, smul_zero, mul_zero, smul_zero, add_zero]
  rw [hcoc]
  exact congr_arg (fun f => f c)
    ((inhomogeneousCochains (coefficientRep G A)).toCycles_comp_homologyπ (p' + q) (p' + 1 + q))

lemma toCycles_comp_cupCocycleToHom (p q : ℕ) :
    ((inhomogeneousCochains (coefficientRep G A)).sc p).toCycles ≫ cupCocycleToHom p q = 0 := by
  cases p with
  | zero =>
    have h0 : ((inhomogeneousCochains (coefficientRep G A)).sc 0).toCycles = 0 := by
      exact (inhomogeneousCochains (coefficientRep G A)).toCycles_eq_zero (by simp)
    rw [h0]
    ext a hy
    exact congr_arg (fun f => f hy) (map_zero (cupCocycleToHom (G := G) (A := A) 0 q).hom)
  | succ p' =>
    exact toCycles_comp_cupCocycleToHom_aux ((ComplexShape.up ℕ).prev_eq' rfl) q

noncomputable def cupHom (p q : ℕ) :
    groupCohomology (coefficientRep G A) p ⟶
      ModuleCat.of (ULift.{u} ℤ)
        (groupCohomology (coefficientRep G A) q →ₗ[ULift.{u} ℤ]
          groupCohomology (coefficientRep G A) (p + q)) :=
  ((inhomogeneousCochains (coefficientRep G A)).sc p).descHomology
    (cupCocycleToHom p q) (toCycles_comp_cupCocycleToHom p q)

noncomputable def cupMul {p q : ℕ} (x : groupCohomology (coefficientRep G A) p)
    (y : groupCohomology (coefficientRep G A) q) :
    groupCohomology (coefficientRep G A) (p + q) :=
  (cupHom p q x) y

lemma cupMul_π_π {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) :
    cupMul (π (coefficientRep G A) p x) (π (coefficientRep G A) q y) =
      π (coefficientRep G A) (p + q) (cupCocycle x y) := by
  have h : cupHom p q (π (coefficientRep G A) p x) = (cupLeft x).hom :=
    congr_arg (fun f => f x)
      (((inhomogeneousCochains (coefficientRep G A)).sc p).π_descHomology
        (cupCocycleToHom p q) (toCycles_comp_cupCocycleToHom p q))
  change (cupHom p q (π (coefficientRep G A) p x)) (π (coefficientRep G A) q y) = _
  rw [h]
  exact cupLeft_π x y

lemma gradedMonoid_mk_π_eq {m n : ℕ} (h : m = n)
    (z : cocycles (coefficientRep G A) m) (w : cocycles (coefficientRep G A) n)
    (hz : ∀ g : Fin n → G,
      iCocycles (coefficientRep G A) m z (fun i => g (Fin.cast h i)) =
        iCocycles (coefficientRep G A) n w g) :
    GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) m
        (π (coefficientRep G A) m z) =
      GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) n
        (π (coefficientRep G A) n w) := by
  subst h
  congr 2
  apply cocycles_ext
  ext g
  simpa using hz g

noncomputable instance cohomologyGOne (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] :
    GradedMonoid.GOne (fun n => groupCohomology (coefficientRep G A) n) where
  one := π (coefficientRep G A) 0 oneCocycle

noncomputable instance cohomologyGMul (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] :
    GradedMonoid.GMul (fun n => groupCohomology (coefficientRep G A) n) where
  mul := @cupMul G A _ _ _

noncomputable def cohomologyGRing (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] :
    DirectSum.GRing (fun n => groupCohomology (coefficientRep G A) n) where
  mul_zero a := map_zero (cupHom _ _ a)
  zero_mul b := by
    change (cupHom _ _ 0) b = 0
    rw [map_zero]
    rfl
  mul_add a b c := map_add (cupHom _ _ a) b c
  add_mul a b c := by
    change (cupHom _ _ (a + b)) c = (cupHom _ _ a) c + (cupHom _ _ b) c
    rw [map_add]
    rfl
  one_mul a := by
    rcases a with ⟨p, x⟩
    refine groupCohomology_induction_on x fun cx => ?_
    change GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) (0 + p)
        (cupMul (π (coefficientRep G A) 0 oneCocycle) (π (coefficientRep G A) p cx)) =
      GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) p
        (π (coefficientRep G A) p cx)
    rw [cupMul_π_π]
    apply gradedMonoid_mk_π_eq (zero_add p)
    intro g
    rw [iCocycles_cupCocycle]
    dsimp [cupCochain]
    rw [iCocycles_oneCocycle]
    simp only [List.ofFn_zero, List.prod_nil, one_smul, one_mul]
    refine congrArg (iCocycles (coefficientRep G A) p cx) ?_
    ext i
    congr 1
    ext
    simp
  mul_one a := by
    rcases a with ⟨p, x⟩
    refine groupCohomology_induction_on x fun cx => ?_
    change GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) (p + 0)
        (cupMul (π (coefficientRep G A) p cx) (π (coefficientRep G A) 0 oneCocycle)) =
      GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) p
        (π (coefficientRep G A) p cx)
    rw [cupMul_π_π]
    apply gradedMonoid_mk_π_eq (add_zero p)
    intro g
    rw [iCocycles_cupCocycle]
    dsimp [cupCochain]
    rw [iCocycles_oneCocycle, smul_one, mul_one]
  mul_assoc a b c := by
    rcases a with ⟨p, x⟩
    rcases b with ⟨q, y⟩
    rcases c with ⟨r, z⟩
    refine groupCohomology_induction_on x fun cx => ?_
    refine groupCohomology_induction_on y fun cy => ?_
    refine groupCohomology_induction_on z fun cz => ?_
    change GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) ((p + q) + r)
        (cupMul (cupMul (π (coefficientRep G A) p cx) (π (coefficientRep G A) q cy))
          (π (coefficientRep G A) r cz)) =
      GradedMonoid.mk (A := fun k => groupCohomology (coefficientRep G A) k) (p + (q + r))
        (cupMul (π (coefficientRep G A) p cx)
          (cupMul (π (coefficientRep G A) q cy) (π (coefficientRep G A) r cz)))
    rw [cupMul_π_π, cupMul_π_π, cupMul_π_π, cupMul_π_π]
    apply gradedMonoid_mk_π_eq (add_assoc p q r)
    intro g
    rw [iCocycles_cupCocycle, iCocycles_cupCocycle, iCocycles_cupCocycle, iCocycles_cupCocycle]
    dsimp [cupCochain]
    rw [prod_ofFn_append, smul_mul', ← mul_smul, mul_assoc]
    have hfront : (fun i : Fin p => g (Fin.cast (add_assoc p q r) (Fin.castAdd r (Fin.castAdd q i)))) =
        (fun i : Fin p => g (Fin.castAdd (q + r) i)) := by
      ext i; congr 1
    have hmid : (fun j : Fin q => g (Fin.cast (add_assoc p q r) (Fin.castAdd r (Fin.natAdd p j)))) =
        (fun j : Fin q => g (Fin.natAdd p (Fin.castAdd r j))) := by
      ext j; congr 1
    have hback : (fun k : Fin r => g (Fin.cast (add_assoc p q r) (Fin.natAdd (p + q) k))) =
        (fun k : Fin r => g (Fin.natAdd p (Fin.natAdd q k))) := by
      ext k; congr 1; ext; simp; omega
    rw [hfront, hmid, hback]
  natCast := fun n => Nat.rec 0 (fun _ ih => ih + π (coefficientRep G A) 0 oneCocycle) n
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := fun z =>
    Int.casesOn z
      (fun n => Nat.rec 0 (fun _ ih => ih + π (coefficientRep G A) 0 oneCocycle) n)
      (fun n => -(Nat.rec 0 (fun _ ih => ih + π (coefficientRep G A) 0 oneCocycle) (n + 1)))
  intCast_ofNat := fun _ => rfl
  intCast_negSucc_ofNat := fun _ => rfl

end Cochains

end OMA.P_mo_243061

theorem OMA.solution : type_of% @OMA.S_mo_243061.main := by
  intro G A _ _ _ _
  refine ⟨OMA.P_mo_243061.cohomologyGRing G A, ?_, ?_⟩
  · refine ⟨OMA.P_mo_243061.oneCocycle, ?_, rfl⟩
    intro g
    exact OMA.P_mo_243061.iCocycles_oneCocycle g
  · intro p q x y
    refine ⟨OMA.P_mo_243061.cupCocycle x y, ?_, ?_⟩
    · intro g
      rw [OMA.P_mo_243061.iCocycles_cupCocycle]
    · exact (OMA.P_mo_243061.cupMul_π_π x y).symm
