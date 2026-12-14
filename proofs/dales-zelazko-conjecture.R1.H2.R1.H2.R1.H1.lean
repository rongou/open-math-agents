import OMAReductions.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Riesz Lemma + Joint Spectral Radius = 0 Theorem (`dales-zelazko-conjecture.R1.H2.R1.H2.R1.H1`)

Credit: @faddat

Proves that if `A` is a unital complex Banach algebra with `Module.Finite ℂ (A ⧸ Ring.jacobson A)`,
`Ring.jacobson A = Ideal.span ↑S` for a finite set `S`, and `S` has joint spectral radius `0`,
then `A` is finite-dimensional over `ℂ`.

Proof outline:
1. `R := Ring.jacobson A` is a closed subspace of `A` (intersection of maximal left ideals, each
   closed by `Ideal.IsMaximal.isClosed`), hence a Banach space over `ℂ`.
2. Choose a `ℂ`-linear complement `B` of `R` in `A`. Since `B ≃ₗ[ℂ] A ⧸ R`, `B` is finite-dimensional
   over `ℂ`, hence also complete.
3. The bounded `ℂ`-linear map `Φ : (S → B) × (S → R) →L[ℂ] R` given by
   `(b, u) ↦ ∑ s : S, (b s + u s) * s` is surjective since `R = Ideal.span ↑S`.
4. By the Banach Open Mapping Theorem (`ContinuousLinearMap.exists_preimage_norm_le`), there exists
   `C > 0` such that every `y ∈ R` writes `y = ∑ s, b s * s + ∑ s, u s * s` with `‖u s‖ ≤ C * ‖y‖`.
5. Iterating `k` times yields finite-dimensional subspaces `V k ≤ R` such that every `y ∈ R` writes
   `y = v + ∑ f : Fin k → S, u f * (List.ofFn f).prod` with `v ∈ V k` and `‖u f‖ ≤ C^k * ‖y‖`.
6. Choosing `ε = (2 * C * S.card)⁻¹ > 0` and `N > 0` with `‖l.prod‖ ≤ ε^N` for all length-`N`
   products in `S` gives `∃ v ∈ V N, ‖y - v‖ ≤ (1 / 2) * ‖y‖` for all `y ∈ R`.
7. Since `V N` is finite-dimensional (hence closed), Riesz's Lemma (`riesz_lemma` with `r = 3/4`)
   forces `R = V N`, so `R` is finite-dimensional over `ℂ`; combined with `Module.Finite ℂ (A ⧸ R)`,
   `A` is finite-dimensional over `ℂ`.
-/

namespace OMA.P_dales_zelazko_riesz_jsr

private lemma isClosed_ringJacobson (A : Type) [NormedRing A] [CompleteSpace A] :
    IsClosed (Ring.jacobson A : Set A) := by
  have hcoe : (Ring.jacobson A : Set A) = ⋂ M : {M : Ideal A // M.IsMaximal}, (M.1 : Set A) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Subtype.forall]
    change x ∈ sInf {M : Ideal A | IsCoatom M} ↔ _
    rw [Submodule.mem_sInf]
    exact ⟨fun hx M hM => hx M hM.out, fun hx M hM => hx M ⟨hM⟩⟩
  rw [hcoe]
  exact isClosed_iInter fun M => @Ideal.IsMaximal.isClosed A _ _ M.1 M.2

private def iterSubspace {A : Type} [Ring A] [Algebra ℂ A]
    (B : Submodule ℂ A) (S : Finset A) : ℕ → Submodule ℂ A
  | 0 => ⊥
  | k + 1 =>
      iterSubspace B S k ⊔
        (⨆ s : S, (iterSubspace B S k).map (LinearMap.mulRight ℂ (s : A))) ⊔
        (⨆ s : S, B.map (LinearMap.mulRight ℂ (s : A)))

private lemma iterSubspace_fg {A : Type} [Ring A] [Algebra ℂ A]
    (B : Submodule ℂ A) [Module.Finite ℂ B] (S : Finset A) (k : ℕ) :
    (iterSubspace B S k).FG := by
  induction k with
  | zero => exact Submodule.fg_bot
  | succ k ih =>
    dsimp only [iterSubspace]
    have hBfg : B.FG := (Module.Finite.iff_fg).mp inferInstance
    have h1 : (⨆ s : S, (iterSubspace B S k).map (LinearMap.mulRight ℂ (s : A))).FG :=
      Submodule.fg_iSup (fun s : S => (iterSubspace B S k).map (LinearMap.mulRight ℂ (s : A)))
        fun s => ih.map _
    have h2 : (⨆ s : S, B.map (LinearMap.mulRight ℂ (s : A))).FG :=
      Submodule.fg_iSup (fun s : S => B.map (LinearMap.mulRight ℂ (s : A)))
        fun s => hBfg.map _
    exact (ih.sup h1).sup h2

private lemma iterSubspace_finite {A : Type} [Ring A] [Algebra ℂ A]
    (B : Submodule ℂ A) [Module.Finite ℂ B] (S : Finset A) (k : ℕ) :
    Module.Finite ℂ (iterSubspace B S k) :=
  (Module.Finite.iff_fg).mpr (iterSubspace_fg B S k)

private lemma iterSubspace_le_ideal {A : Type} [Ring A] [Algebra ℂ A]
    (R : Ideal A) (B : Submodule ℂ A) (S : Finset A) (hS : (S : Set A) ⊆ (R : Set A)) (k : ℕ) :
    iterSubspace B S k ≤ R.restrictScalars ℂ := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    dsimp only [iterSubspace]
    refine sup_le (sup_le ih ?_) ?_
    · refine iSup_le fun s => ?_
      rintro _ ⟨x, _, rfl⟩
      exact R.mul_mem_left x (hS s.2)
    · refine iSup_le fun s => ?_
      rintro _ ⟨x, _, rfl⟩
      exact R.mul_mem_left x (hS s.2)

private lemma iterSubspace_mono {A : Type} [Ring A] [Algebra ℂ A]
    (B : Submodule ℂ A) (S : Finset A) (k : ℕ) :
    iterSubspace B S k ≤ iterSubspace B S (k + 1) :=
  le_sup_of_le_left le_sup_left

private lemma mul_right_mem_iterSubspace_succ {A : Type} [Ring A] [Algebra ℂ A]
    (B : Submodule ℂ A) (S : Finset A) (k : ℕ) {x : A} (hx : x ∈ iterSubspace B S k) (s : S) :
    x * (s : A) ∈ iterSubspace B S (k + 1) := by
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_right
  apply Submodule.mem_iSup_of_mem s
  exact ⟨x, hx, rfl⟩

private lemma b_mul_s_mem_iterSubspace_one {A : Type} [Ring A] [Algebra ℂ A]
    (B : Submodule ℂ A) (S : Finset A) {b : A} (hb : b ∈ B) (s : S) :
    b * (s : A) ∈ iterSubspace B S 1 := by
  apply Submodule.mem_sup_right
  apply Submodule.mem_iSup_of_mem s
  exact ⟨b, hb, rfl⟩

private lemma b_mul_prod_mem_iterSubspace {A : Type} [Ring A] [Algebra ℂ A]
    (B : Submodule ℂ A) (S : Finset A) {b : A} (hb : b ∈ B) (s : S) :
    ∀ (k : ℕ) (f : Fin k → S),
      (b * (s : A)) * (List.ofFn (fun i : Fin k => (f i : A))).prod ∈ iterSubspace B S (k + 1)
  | 0, _ => by
    simpa using b_mul_s_mem_iterSubspace_one B S hb s
  | k + 1, f => by
    have hprod : (List.ofFn (fun i : Fin (k + 1) => (f i : A))).prod =
        (List.ofFn (fun i : Fin k => (f i.castSucc : A))).prod * (f (Fin.last k) : A) := by
      rw [List.ofFn_succ', List.prod_concat]
    rw [hprod, ← mul_assoc]
    exact mul_right_mem_iterSubspace_succ B S (k + 1)
      (b_mul_prod_mem_iterSubspace B S hb s k (fun i => f i.castSucc)) (f (Fin.last k))

end OMA.P_dales_zelazko_riesz_jsr

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A _ _ _ hfin hfg hfq
  let R : Ideal A := Ring.jacobson A
  let Rsub : Submodule ℂ A := R.restrictScalars ℂ
  have hR_closed : IsClosed (Rsub : Set A) :=
    OMA.P_dales_zelazko_riesz_jsr.isClosed_ringJacobson A
  haveI : CompleteSpace Rsub := hR_closed.completeSpace_coe
  obtain ⟨S, hS⟩ := hfg
  have hS_sub : (S : Set A) ⊆ (R : Set A) := by
    intro x hx
    change x ∈ Ring.jacobson A
    rw [← hS]
    exact Ideal.subset_span hx
  -- If S is empty, R = ⊥ and A ≃ₗ[ℂ] A ⧸ R is finite-dimensional
  by_cases hSne : S.Nonempty
  swap
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hRbot : R = ⊥ := by
      change Ring.jacobson A = ⊥
      rw [← hS, hSempty, Finset.coe_empty, Ideal.span_empty]
    have hRsubbot : Rsub = ⊥ := by
      ext x
      change x ∈ R ↔ x = 0
      rw [hRbot]
      exact Submodule.mem_bot ℂ
    have : Module.Finite ℂ Rsub := by rw [hRsubbot]; infer_instance
    have : Module.Finite ℂ (A ⧸ Rsub) := hfin
    exact Module.Finite.of_submodule_quotient Rsub
  -- Now S is nonempty: choose a ℂ-linear complement B of Rsub in A
  obtain ⟨B, hB⟩ := Submodule.exists_isCompl Rsub
  have : Module.Finite ℂ (A ⧸ Rsub) := hfin
  have : Module.Finite ℂ B :=
    Module.Finite.equiv (Submodule.quotientEquivOfIsCompl Rsub B hB)
  haveI : CompleteSpace B := FiniteDimensional.complete ℂ B
  -- Build the continuous linear map Φ : WithLp ⊤ (PiLp ⊤ (S → B) × PiLp ⊤ (S → Rsub)) →L[ℂ] Rsub
  let Φlin : WithLp ⊤ (PiLp ⊤ (fun _ : S => B) × PiLp ⊤ (fun _ : S => Rsub)) →ₗ[ℂ] Rsub :=
    { toFun := fun p =>
        ⟨∑ s : S, (((WithLp.ofLp p).1 s : A) + ((WithLp.ofLp p).2 s : A)) * (s : A), by
          change _ ∈ R
          exact Submodule.sum_mem R fun s _ => R.mul_mem_left _ (hS_sub s.2)⟩
      map_add' := fun p q => by
        ext
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Submodule.coe_add,
          add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p => by
        ext
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          SetLike.val_smul, RingHom.id_apply, ← smul_add, smul_mul_assoc, Finset.smul_sum] }
  have hΦ_cont : Continuous Φlin := by
    apply Continuous.subtype_mk
    refine continuous_finsetSum Finset.univ fun s _ => ?_
    have hof : Continuous (WithLp.ofLp (p := ⊤) (V := PiLp ⊤ (fun _ : S => B) × PiLp ⊤ (fun _ : S => Rsub))) :=
      Isometry.continuous fun p q => by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← WithLp.ofLp_sub,
          WithLp.prod_norm_ofLp]
    have h1 : Continuous (fun p : WithLp ⊤ (PiLp ⊤ (fun _ : S => B) × PiLp ⊤ (fun _ : S => Rsub)) => ((WithLp.ofLp p).1 s : A)) :=
      continuous_subtype_val.comp ((PiLp.continuous_apply ⊤ (fun _ : S => B) s).comp (continuous_fst.comp hof))
    have h2 : Continuous (fun p : WithLp ⊤ (PiLp ⊤ (fun _ : S => B) × PiLp ⊤ (fun _ : S => Rsub)) => ((WithLp.ofLp p).2 s : A)) :=
      continuous_subtype_val.comp ((PiLp.continuous_apply ⊤ (fun _ : S => Rsub) s).comp (continuous_snd.comp hof))
    exact (h1.add h2).mul continuous_const
  let Φ : WithLp ⊤ (PiLp ⊤ (fun _ : S => B) × PiLp ⊤ (fun _ : S => Rsub)) →L[ℂ] Rsub := ⟨Φlin, hΦ_cont⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hyR : (y : A) ∈ Ideal.span (S : Set A) := by
      rw [hS]; exact y.2
    rw [Submodule.mem_span_finset] at hyR
    obtain ⟨f, _, hfy⟩ := hyR
    -- Decompose each f s ∈ A into b s ∈ B and u s ∈ Rsub
    have hdec : ∀ s : S, ∃ b : B, ∃ u : Rsub, (b : A) + (u : A) = f (s : A) := by
      intro s
      have htop : f (s : A) ∈ Rsub ⊔ B := hB.sup_eq_top.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at htop
      obtain ⟨u, hu, b, hb, hEq⟩ := htop
      exact ⟨⟨b, hb⟩, ⟨u, hu⟩, by rw [add_comm, hEq]⟩
    choose b u hbu using hdec
    refine ⟨WithLp.toLp ⊤ (WithLp.toLp ⊤ b, WithLp.toLp ⊤ u), ?_⟩
    ext
    change ∑ s : S, ((b s : A) + (u s : A)) * (s : A) = (y : A)
    simp_rw [hbu]
    rw [← hfy]
    rw [Finset.sum_coe_sort S (fun x => f x * x)]
    rfl
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le Φ hΦ_surj
  -- Single-step bounded decomposition
  have hstep : ∀ y : Rsub, ∃ (b : S → B) (u : S → Rsub),
      (y : A) = ∑ s : S, (b s : A) * (s : A) + ∑ s : S, (u s : A) * (s : A) ∧
      ∀ s : S, ‖(u s : A)‖ ≤ C * ‖(y : A)‖ := by
    intro y
    obtain ⟨p, hp, hnorm⟩ := hC y
    refine ⟨fun s => (WithLp.ofLp p).1 s, fun s => (WithLp.ofLp p).2 s, ?_, ?_⟩
    · have hval := congrArg Subtype.val hp
      change ∑ s : S, (((WithLp.ofLp p).1 s : A) + ((WithLp.ofLp p).2 s : A)) * (s : A) = (y : A) at hval
      rw [← hval]
      simp_rw [add_mul, Finset.sum_add_distrib]
    · intro s
      calc
        ‖((WithLp.ofLp p).2 s : A)‖ = ‖(WithLp.ofLp p).2 s‖ := rfl
        _ ≤ ‖(WithLp.ofLp p).2‖ := PiLp.norm_apply_le (WithLp.ofLp p).2 s
        _ ≤ ‖WithLp.ofLp p‖ := le_max_right _ _
        _ = ‖p‖ := WithLp.prod_norm_ofLp p
        _ ≤ C * ‖y‖ := hnorm
        _ = C * ‖(y : A)‖ := rfl
  -- k-step iteration
  have hiter : ∀ (k : ℕ) (y : Rsub),
      ∃ (v : A) (u : (Fin k → S) → Rsub),
        v ∈ OMA.P_dales_zelazko_riesz_jsr.iterSubspace B S k ∧
        (y : A) - v = ∑ f : Fin k → S, (u f : A) * (List.ofFn (fun i : Fin k => (f i : A))).prod ∧
        ∀ f : Fin k → S, ‖(u f : A)‖ ≤ C ^ k * ‖(y : A)‖ := by
    intro k
    induction k with
    | zero =>
      intro y
      refine ⟨0, fun _ => y, Submodule.zero_mem _, ?_, ?_⟩
      · simp
      · intro _; simp
    | succ k ih =>
      intro y
      obtain ⟨v, u, hv, hyv, hunorm⟩ := ih y
      choose b' u' hbu' hu'norm using fun f : Fin k → S => hstep (u f)
      let v_add : A :=
        ∑ f : Fin k → S, ∑ s : S, ((b' f s : A) * (s : A)) *
          (List.ofFn (fun i : Fin k => (f i : A))).prod
      have hv_add : v_add ∈ OMA.P_dales_zelazko_riesz_jsr.iterSubspace B S (k + 1) := by
        refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun s _ => ?_
        exact OMA.P_dales_zelazko_riesz_jsr.b_mul_prod_mem_iterSubspace B S (b' f s).2 s k f
      have hv_succ : v + v_add ∈ OMA.P_dales_zelazko_riesz_jsr.iterSubspace B S (k + 1) :=
        Submodule.add_mem _ (OMA.P_dales_zelazko_riesz_jsr.iterSubspace_mono B S k hv) hv_add
      let u_next : (Fin (k + 1) → S) → Rsub :=
        fun g => u' (fun i : Fin k => g i.succ) (g 0)
      refine ⟨v + v_add, u_next, hv_succ, ?_, ?_⟩
      · have hsum_split :
            ∑ f : Fin k → S, (u f : A) * (List.ofFn (fun i : Fin k => (f i : A))).prod =
            v_add + ∑ f : Fin k → S, ∑ s : S,
              ((u' f s : A) * (s : A)) * (List.ofFn (fun i : Fin k => (f i : A))).prod := by
          simp only [v_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hbu' f, add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        have hsub : (y : A) - (v + v_add) =
            ∑ f : Fin k → S, ∑ s : S,
              (u' f s : A) * ((s : A) * (List.ofFn (fun i : Fin k => (f i : A))).prod) := by
          rw [sub_add_eq_sub_sub, hyv, hsum_split, add_sub_cancel_left]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ => ?_
          rw [mul_assoc]
        rw [hsub]
        -- Reindex (Fin k → S) × S ≃ (Fin (k + 1) → S) via Fin.cons
        let e : (S × (Fin k → S)) ≃ (Fin (k + 1) → S) := Fin.consEquiv (fun _ => S)
        rw [← e.sum_comp]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ => ?_
        have he0 : e (s, f) 0 = s := by simp [e]
        have hesucc : (fun i : Fin k => e (s, f) i.succ) = f := by
          funext i; simp [e]
        have hlist : (List.ofFn (fun i : Fin (k + 1) => (e (s, f) i : A))).prod =
            (s : A) * (List.ofFn (fun i : Fin k => (f i : A))).prod := by
          rw [List.ofFn_succ, List.prod_cons, he0]
          have hfn : (fun i : Fin k => (e (s, f) i.succ : A)) = (fun i : Fin k => (f i : A)) := by
            funext i; exact congrArg Subtype.val (congrFun hesucc i)
          rw [hfn]
        simp only [u_next, he0, hesucc, hlist]
      · intro g
        calc
          ‖(u_next g : A)‖ ≤ C * ‖(u (fun i : Fin k => g i.succ) : A)‖ := hu'norm _ (g 0)
          _ ≤ C * (C ^ k * ‖(y : A)‖) :=
            mul_le_mul_of_nonneg_left (hunorm _) hCpos.le
          _ = C ^ (k + 1) * ‖(y : A)‖ := by rw [pow_succ']; ring
  -- Choose ε = (2 * C * S.card)⁻¹ > 0 and obtain N > 0 from hfq
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  let ε : ℝ := (2 * C * (S.card : ℝ))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  obtain ⟨N, hNpos, hN⟩ := hfq S hS_sub ε hε_pos
  -- Define finite-dimensional subspace W of Rsub corresponding to V N
  let VN : Submodule ℂ A := OMA.P_dales_zelazko_riesz_jsr.iterSubspace B S N
  haveI : Module.Finite ℂ VN := OMA.P_dales_zelazko_riesz_jsr.iterSubspace_finite B S N
  let W : Subspace ℂ Rsub := VN.comap Rsub.subtype
  have hVN_le : VN ≤ Rsub := OMA.P_dales_zelazko_riesz_jsr.iterSubspace_le_ideal R B S hS_sub N
  have hW_fin : Module.Finite ℂ W := by
    let eW : W ≃ₗ[ℂ] VN :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hVN_le x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Module.Finite.equiv eW.symm
  have hW_closed : IsClosed (W : Set Rsub) := W.closed_of_finiteDimensional
  -- Show every y : Rsub has distance ≤ (1/2) * ‖y‖ to W
  have hdist : ∀ y : Rsub, ∃ w ∈ W, ‖y - w‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
    intro y
    obtain ⟨v, u, hv, hyv, hunorm⟩ := hiter N y
    let w : Rsub := ⟨v, hVN_le hv⟩
    refine ⟨w, hv, ?_⟩
    have hsub : ‖y - w‖ = ‖(y : A) - v‖ := rfl
    rw [hsub, hyv]
    calc
      ‖∑ f : Fin N → S, (u f : A) * (List.ofFn (fun i : Fin N => (f i : A))).prod‖
          ≤ ∑ f : Fin N → S, ‖(u f : A) * (List.ofFn (fun i : Fin N => (f i : A))).prod‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _f : Fin N → S, (C ^ N * ‖(y : A)‖) * ε ^ N := by
            refine Finset.sum_le_sum fun f _ => ?_
            have hprod_le : ‖(List.ofFn (fun i : Fin N => (f i : A))).prod‖ ≤ ε ^ N := by
              apply hN
              · intro x hx
                rw [List.mem_ofFn] at hx
                obtain ⟨i, rfl⟩ := hx
                exact (f i).2
              · simp
            calc
              ‖(u f : A) * (List.ofFn (fun i : Fin N => (f i : A))).prod‖
                  ≤ ‖(u f : A)‖ * ‖(List.ofFn (fun i : Fin N => (f i : A))).prod‖ := norm_mul_le _ _
              _ ≤ (C ^ N * ‖(y : A)‖) * ε ^ N :=
                mul_le_mul (hunorm f) hprod_le (norm_nonneg _) (by positivity)
      _ = (Fintype.card (Fin N → S) : ℝ) * ((C ^ N * ‖(y : A)‖) * ε ^ N) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((S.card : ℝ) * C * ε) ^ N * ‖(y : A)‖ := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
            ring
      _ = (1 / 2 : ℝ) ^ N * ‖(y : A)‖ := by
            have hval : (S.card : ℝ) * C * ε = 1 / 2 := by
              dsimp only [ε]
              field_simp [hCpos.ne', hScard_pos.ne']
            rw [hval]
      _ ≤ (1 / 2 : ℝ) * ‖y‖ := by
            have hpow : (1 / 2 : ℝ) ^ N ≤ 1 / 2 := by
              calc
                (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hNpos
                _ = 1 / 2 := pow_one _
            exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  -- Apply Riesz's Lemma to conclude W = ⊤
  have hW_top : W = ⊤ := by
    by_contra hne
    have hex : ∃ x : Rsub, x ∉ W := by
      by_contra hall
      push_neg at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨x₀, hx₀W, hx₀⟩ := riesz_lemma (𝕜 := ℂ) hW_closed hex (r := (3 / 4 : ℝ)) (by norm_num)
    obtain ⟨w, hwW, hdistw⟩ := hdist x₀
    have hle := (hx₀ w hwW).trans hdistw
    have hx₀_norm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr (fun h0 => hx₀W (h0 ▸ W.zero_mem))
    linarith
  haveI : Module.Finite ℂ Rsub := by
    have e : W ≃ₗ[ℂ] Rsub := LinearEquiv.ofTop W hW_top
    exact Module.Finite.equiv e
  exact Module.Finite.of_submodule_quotient Rsub
