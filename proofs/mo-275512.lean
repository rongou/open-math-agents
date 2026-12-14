import OMAStatements.S_mo_275512

/- Crux.
   ∀ X : Rep false, IsIndecomposable X →
     ∃ k : Fin 6, IsIso X (thin false (shapes k)).
   The six shapes are (1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), and
   (1,1,1). The arrows of thin send each vector to the constant vector
   whose entries are its coordinate sum. -/

namespace OMA
open S_mo_275512
open scoped BigOperators

private def shapes : Fin 6 → Fin 3 → ℕ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![0,1,1], ![1,1,1]]

private def coord (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : Fin n, LinearMap.proj i

private def const (n : ℕ) : ℂ →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun _ => LinearMap.id

@[simp] private lemma const_apply (n : ℕ) (z : ℂ) (i : Fin n) :
    const n z i = z := rfl

@[simp] private lemma coord_apply (n : ℕ) (v : Fin n → ℂ) :
    coord n v = ∑ i, v i := by
  simp [coord, LinearMap.sum_apply]

@[simp] private lemma coord_const (n : ℕ) (z : ℂ) :
    coord n (const n z) = (n : ℂ) * z := by simp [nsmul_eq_mul]

private lemma const_coord {n : ℕ} (h : n ≤ 1) (v : Fin n → ℂ) :
    const n (coord n v) = v := by
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl
  · funext i
    exact Fin.elim0 i
  · funext i
    fin_cases i
    simp

private abbrev thin (fork : Bool) (d : Fin 3 → ℕ) : Rep fork :=
  ⟨d, fun e => (const (d (finish fork e))).comp (coord (d (start fork e)))⟩

@[simp] private lemma start_f0 : start false 0 = 0 := rfl
@[simp] private lemma start_f1 : start false 1 = 1 := rfl
@[simp] private lemma finish_f0 : finish false 0 = 1 := rfl
@[simp] private lemma finish_f1 : finish false 1 = 2 := rfl
@[simp] private lemma start_t0 : start true 0 = 0 := rfl
@[simp] private lemma start_t1 : start true 1 = 2 := rfl
@[simp] private lemma finish_t0 : finish true 0 = 1 := rfl
@[simp] private lemma finish_t1 : finish true 1 = 1 := rfl

private structure Frame (X : Rep false) (d : Fin 3 → ℕ) where
  x : ∀ i, VertexSpace X.dim i
  l : ∀ i, VertexSpace X.dim i →ₗ[ℂ] ℂ
  pair : ∀ i, l i (x i) = (d i : ℂ)
  inactive : ∀ i, d i = 0 → x i = 0
  push : ∀ e, X.arrow e (x (start false e)) =
    ((d (start false e) * d (finish false e) : ℕ) : ℂ) • x (finish false e)
  pull : ∀ e, (l (finish false e)).comp (X.arrow e) =
    ((d (start false e) * d (finish false e) : ℕ) : ℂ) • l (start false e)

private lemma mkCovector {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) :
    ∃ l : (Fin n → ℂ) →ₗ[ℂ] ℂ, l v = 1 := by
  classical
  have hh : ∃ i, v i ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  obtain ⟨i, hi⟩ := hh
  exact ⟨(v i)⁻¹ • LinearMap.proj i, by simpa using inv_mul_cancel₀ hi⟩

private lemma nonzero_arg {m n : ℕ}
    (A : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (h : A ≠ 0) : ∃ v, A v ≠ 0 := by
  by_contra! hz
  exact h (LinearMap.ext hz)

-- Choose a nonzero path and propagate a vector forward and a covector backward.
private lemma chain_frame (X : Rep false) (hX : IsIndecomposable X) :
    ∃ k : Fin 6, Nonempty (Frame X (shapes k)) := by
  let A := X.arrow 0
  let B := X.arrow 1
  change VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace X.dim 1 at A
  change VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace X.dim 2 at B
  by_cases hBA : B.comp A = 0
  · by_cases hA : A = 0
    · by_cases hB : B = 0
      · obtain ⟨i, hi⟩ := hX.1
        let v : VertexSpace X.dim i := fun _ => 1
        have hv : v ≠ 0 := by
          intro H
          have J := congrFun H (⟨0,hi⟩ : Fin (X.dim i))
          exact one_ne_zero J
        obtain ⟨q, hq⟩ := mkCovector hv
        let x : ∀ j, VertexSpace X.dim j := fun j => if h : i = j then h ▸ v else 0
        let l : ∀ j, VertexSpace X.dim j →ₗ[ℂ] ℂ :=
          fun j => if h : i = j then h ▸ q else 0
        let d : Fin 3 → ℕ := fun j => if i = j then 1 else 0
        have hd : d = shapes (Fin.castLE (by decide : 3 ≤ 6) i) := by
          fin_cases i <;> funext j <;> fin_cases j <;> rfl
        refine ⟨_, ⟨hd ▸ (show Frame X d from ⟨x, l, ?_, ?_, ?_, ?_⟩)⟩⟩
        · intro j
          by_cases h : i = j
          · subst j
            simpa [x, l, d] using hq
          · simp [x, l, d, h]
        · intro j hj
          have h : i ≠ j := by intro H; simp [d, H] at hj
          simp [x, h]
        · intro e
          fin_cases e
          · change A (x 0) = ((d 0 * d 1 : ℕ) : ℂ) • x 1
            rw [hA]
            fin_cases i <;> simp [d]
          · change B (x 1) = ((d 1 * d 2 : ℕ) : ℂ) • x 2
            rw [hB]
            fin_cases i <;> simp [d]
        · intro e
          fin_cases e
          · change (l 1).comp A = ((d 0 * d 1 : ℕ) : ℂ) • l 0
            rw [hA]
            fin_cases i <;> simp [d]
          · change (l 2).comp B = ((d 1 * d 2 : ℕ) : ℂ) • l 1
            rw [hB]
            fin_cases i <;> simp [d]
      · obtain ⟨v, hv⟩ := nonzero_arg B hB
        obtain ⟨q, hq⟩ := mkCovector hv
        refine ⟨4, ⟨⟨Fin.cons 0 (Fin.cons v (Fin.cons (B v) (fun i => Fin.elim0 i))),
          Fin.cons 0 (Fin.cons (q.comp B) (Fin.cons q (fun i => Fin.elim0 i))), ?_, ?_, ?_, ?_⟩⟩⟩
        · intro i
          fin_cases i
          · change 0 = ((shapes 4 0 : ℕ) : ℂ)
            rw [show shapes 4 0 = 0 from rfl]
            simp
          · change q (B v) = ((shapes 4 1 : ℕ) : ℂ)
            rw [show shapes 4 1 = 1 from rfl]
            simpa using hq
          · change q (B v) = ((shapes 4 2 : ℕ) : ℂ)
            rw [show shapes 4 2 = 1 from rfl]
            simpa using hq
        · intro i hi
          fin_cases i
          · rfl
          · contradiction
          · contradiction
        · intro e
          fin_cases e
          · change A 0 = ((shapes 4 0 * shapes 4 1 : ℕ) : ℂ) • v
            rw [show shapes 4 0 * shapes 4 1 = 0 from rfl]
            simp
          · change B v = ((shapes 4 1 * shapes 4 2 : ℕ) : ℂ) • B v
            rw [show shapes 4 1 * shapes 4 2 = 1 from rfl]
            simp
        · intro e
          fin_cases e
          · change (q.comp B).comp A = ((shapes 4 0 * shapes 4 1 : ℕ) : ℂ) • 0
            rw [show shapes 4 0 * shapes 4 1 = 0 from rfl]
            rw [hA]
            simp
          · change q.comp B = ((shapes 4 1 * shapes 4 2 : ℕ) : ℂ) • q.comp B
            rw [show shapes 4 1 * shapes 4 2 = 1 from rfl]
            simp
    · obtain ⟨v, hv⟩ := nonzero_arg A hA
      obtain ⟨q, hq⟩ := mkCovector hv
      refine ⟨3, ⟨⟨Fin.cons v (Fin.cons (A v) (Fin.cons 0 (fun i => Fin.elim0 i))),
        Fin.cons (q.comp A) (Fin.cons q (Fin.cons 0 (fun i => Fin.elim0 i))), ?_, ?_, ?_, ?_⟩⟩⟩
      · intro i
        fin_cases i
        · change q (A v) = ((shapes 3 0 : ℕ) : ℂ)
          rw [show shapes 3 0 = 1 from rfl]
          simpa using hq
        · change q (A v) = ((shapes 3 1 : ℕ) : ℂ)
          rw [show shapes 3 1 = 1 from rfl]
          simpa using hq
        · change 0 = ((shapes 3 2 : ℕ) : ℂ)
          rw [show shapes 3 2 = 0 from rfl]
          simp
      · intro i hi
        fin_cases i
        · contradiction
        · contradiction
        · rfl
      · intro e
        fin_cases e
        · change A v = ((shapes 3 0 * shapes 3 1 : ℕ) : ℂ) • A v
          rw [show shapes 3 0 * shapes 3 1 = 1 from rfl]
          simp
        · change B (A v) = ((shapes 3 1 * shapes 3 2 : ℕ) : ℂ) • (0 : VertexSpace X.dim 2)
          rw [show shapes 3 1 * shapes 3 2 = 0 from rfl]
          simpa using LinearMap.congr_fun hBA v
      · intro e
        fin_cases e
        · change q.comp A = ((shapes 3 0 * shapes 3 1 : ℕ) : ℂ) • q.comp A
          rw [show shapes 3 0 * shapes 3 1 = 1 from rfl]
          simp
        · change (0 : VertexSpace X.dim 2 →ₗ[ℂ] ℂ).comp B = ((shapes 3 1 * shapes 3 2 : ℕ) : ℂ) • q
          rw [show shapes 3 1 * shapes 3 2 = 0 from rfl]
          simp
  · obtain ⟨v, hv⟩ := nonzero_arg (B.comp A) hBA
    obtain ⟨q, hq⟩ := mkCovector hv
    refine ⟨5, ⟨⟨Fin.cons v (Fin.cons (A v) (Fin.cons (B (A v)) (fun i => Fin.elim0 i))),
      Fin.cons ((q.comp B).comp A) (Fin.cons (q.comp B) (Fin.cons q (fun i => Fin.elim0 i))),
      ?_, ?_, ?_, ?_⟩⟩⟩
    · intro i
      fin_cases i
      · change q (B (A v)) = ((shapes 5 0 : ℕ) : ℂ)
        rw [show shapes 5 0 = 1 from rfl]
        simpa using hq
      · change q (B (A v)) = ((shapes 5 1 : ℕ) : ℂ)
        rw [show shapes 5 1 = 1 from rfl]
        simpa using hq
      · change q (B (A v)) = ((shapes 5 2 : ℕ) : ℂ)
        rw [show shapes 5 2 = 1 from rfl]
        simpa using hq
    · intro i hi
      fin_cases i <;> contradiction
    · intro e
      fin_cases e
      · change A v = ((shapes 5 0 * shapes 5 1 : ℕ) : ℂ) • A v
        rw [show shapes 5 0 * shapes 5 1 = 1 from rfl]
        simp
      · change B (A v) = ((shapes 5 1 * shapes 5 2 : ℕ) : ℂ) • B (A v)
        rw [show shapes 5 1 * shapes 5 2 = 1 from rfl]
        simp
    · intro e
      fin_cases e
      · change (q.comp B).comp A = ((shapes 5 0 * shapes 5 1 : ℕ) : ℂ) • (q.comp B).comp A
        rw [show shapes 5 0 * shapes 5 1 = 1 from rfl]
        simp
      · change q.comp B = ((shapes 5 1 * shapes 5 2 : ℕ) : ℂ) • q.comp B
        rw [show shapes 5 1 * shapes 5 2 = 1 from rfl]
        simp

private lemma shape_le (k : Fin 6) (i : Fin 3) : shapes k i ≤ 1 := by
  fin_cases k <;> fin_cases i <;> decide

private lemma shape_has_one (k : Fin 6) : ∃ i, shapes k i = 1 := by
  fin_cases k <;> decide

-- The resulting rank-one projections commute with the arrows.
private lemma frame_iso {X : Rep false} {d : Fin 3 → ℕ} (F : Frame X d)
    (hX : IsIndecomposable X) (hd : ∀ i, d i ≤ 1) (hd' : ∃ i, d i = 1) :
    IsIso X (thin false d) := by
  let p : VertexHom X X := fun i => (F.l i).smulRight (F.x i)
  have hzero (i : Fin 3) (hi : d i = 0) : p i = 0 := by
    simp [p, F.inactive i hi]
  have hp : ∀ i, p i = LinearMap.id := by
    rcases hX.2 p (by
      funext e
      apply sub_eq_zero.mpr
      apply LinearMap.ext
      intro v
      simp only [p, LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul, F.push]
      have H := LinearMap.congr_fun (F.pull e) v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at H
      rw [H, smul_smul, mul_comm])
      (by
        intro i
        rcases (show d i = 0 ∨ d i = 1 by have := hd i; omega) with hi | hi
        · simp [hzero i hi]
        · apply LinearMap.ext
          intro v
          simp [p, F.pair, hi, smul_smul]) with hz | hi
    · obtain ⟨i, hi⟩ := hd'
      have H := LinearMap.congr_fun (hz i) (F.x i)
      have hx : F.x i = 0 := by simpa [p, F.pair, hi] using H
      have := F.pair i
      simp [hx, hi] at this
    · exact hi
  have hp' (i : Fin 3) (v : VertexSpace X.dim i) : F.l i v • F.x i = v :=
    LinearMap.congr_fun (hp i) v
  let E (i : Fin 3) : VertexSpace X.dim i ≃ₗ[ℂ] VertexSpace d i :=
    LinearEquiv.ofLinear ((const _).comp (F.l i)) ((coord _).smulRight (F.x i))
      (by
        apply LinearMap.ext
        intro v
        change const (d i) (F.l i (coord (d i) v • F.x i)) = v
        rw [map_smul, F.pair, smul_eq_mul]
        funext j
        have hik : d i = 1 := by have := hd i; have := j.isLt; omega
        simpa [hik] using congrFun (const_coord (hd i) v) j)
      (by
        apply LinearMap.ext
        intro v
        change coord (d i) (const (d i) (F.l i v)) • F.x i = v
        rw [coord_const]
        rcases (show d i = 0 ∨ d i = 1 by have := hd i; omega) with hi | hi
        · simpa [F.inactive i hi, hi] using hp' i v
        · simpa [hi] using hp' i v)
  refine ⟨E, ?_⟩
  intro e v
  funext j
  change Fin (d (finish false e)) at j
  have hj : d (finish false e) = 1 := by
    have := hd (finish false e)
    have := j.isLt
    omega
  change coord _ (const _ (F.l _ v)) = F.l _ (X.arrow e v)
  rw [coord_const]
  have H := LinearMap.congr_fun (F.pull e) v
  simpa [hj, smul_eq_mul] using H.symm

private lemma chain_classify (X : Rep false) (hX : IsIndecomposable X) :
    ∃ k : Fin 6, IsIso X (thin false (shapes k)) := by
  obtain ⟨k, ⟨F⟩⟩ := chain_frame X hX
  exact ⟨k, frame_iso F hX (shape_le k) (shape_has_one k)⟩

private lemma iso_dims {fork : Bool} {X Y : Rep fork} (h : IsIso X Y) :
    X.dim = Y.dim := by
  obtain ⟨f, _⟩ := h
  funext i
  simpa only [VertexSpace, Module.finrank_fin_fun] using (f i).finrank_eq

private lemma iso_common {fork : Bool} {X Y Z : Rep fork}
    (hX : IsIso X Z) (hY : IsIso Y Z) : IsIso X Y := by
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  refine ⟨fun i => (f i).trans (g i).symm, ?_⟩
  intro e v
  apply (g (finish fork e)).injective
  change g _ (Y.arrow e ((g _).symm (f _ v))) =
    g _ ((g _).symm (f _ (X.arrow e v)))
  rw [← hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hf]

private def form (fork : Bool) (a b : Fin 3 → ℕ) : ℤ :=
  (∑ e : Fin 2, (a (start fork e) : ℤ) * b (finish fork e)) -
    ∑ i : Fin 3, (a i : ℤ) * b i

private def totalDim {fork : Bool} (T : BasicTilting fork) (i : Fin 3) : ℕ :=
  ∑ j : Fin 3, (T.part j).dim i

private lemma euler_form {fork : Bool} (T U : BasicTilting fork) :
    euler T U = form fork (totalDim T) (totalDim U) := by
  simp [euler, form, totalDim]

private lemma rigid_bound {fork : Bool} {X Y : Rep fork}
    (h : Function.Surjective (difference X Y)) : form fork X.dim Y.dim ≤ 0 := by
  let D : VertexHom X Y →ₗ[ℂ] ArrowHom X Y :=
    { toFun := difference X Y
      map_add' := by
        intro f g
        funext e
        apply LinearMap.ext
        intro v
        simp [difference, map_add]
        abel
      map_smul' := by
        intro c f
        funext e
        apply LinearMap.ext
        intro v
        simp [difference, map_smul, smul_sub] }
  have H := LinearMap.finrank_le_finrank_of_surjective (f := D) h
  simp only [VertexHom, ArrowHom, VertexSpace, Module.finrank_pi_fintype,
    Module.finrank_linearMap, Module.finrank_fin_fun] at H
  unfold form
  rw [sub_nonpos]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at H
  exact_mod_cast H

private def validChain (a b c : Fin 6) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  form false (shapes a) (shapes b) ≤ 0 ∧ form false (shapes b) (shapes a) ≤ 0 ∧
  form false (shapes a) (shapes c) ≤ 0 ∧ form false (shapes c) (shapes a) ≤ 0 ∧
  form false (shapes b) (shapes c) ≤ 0 ∧ form false (shapes c) (shapes b) ≤ 0

private instance (a b c : Fin 6) : Decidable (validChain a b c) := by
  unfold validChain
  infer_instance

private def chainTotals : Fin 5 → Fin 3 → ℕ :=
  ![![3,2,1], ![2,1,2], ![2,3,1], ![1,3,2], ![1,2,3]]

set_option maxRecDepth 2000 in
private lemma enumerate_chain :
    ∀ a b c : Fin 6, validChain a b c →
    ∃ j : Fin 5, ∀ i : Fin 3, shapes a i + shapes b i + shapes c i = chainTotals j i := by
  decide

private lemma total_chain (T : BasicTilting false) :
    ∃ j : Fin 5, totalDim T = chainTotals j := by
  classical
  let k : Fin 3 → Fin 6 := fun i => Classical.choose
    (chain_classify (T.part i) (T.indecomposable i))
  have hi (i : Fin 3) : IsIso (T.part i) (thin false (shapes (k i))) :=
    Classical.choose_spec (chain_classify (T.part i) (T.indecomposable i))
  have hd (i : Fin 3) : (T.part i).dim = shapes (k i) := iso_dims (hi i)
  have hn (i j : Fin 3) (hij : i ≠ j) : k i ≠ k j := by
    intro he
    apply T.distinct i j hij
    exact iso_common (hi i) (he.symm ▸ hi j)
  have hb (i j : Fin 3) : form false (shapes (k i)) (shapes (k j)) ≤ 0 := by
    rw [← hd i, ← hd j]
    exact rigid_bound (T.rigid i j)
  obtain ⟨j, hj⟩ := enumerate_chain (k 0) (k 1) (k 2)
    ⟨hn 0 1 (by decide), hn 0 2 (by decide), hn 1 2 (by decide),
      hb 0 1, hb 1 0, hb 0 2, hb 2 0, hb 1 2, hb 2 1⟩
  refine ⟨j, funext fun i => ?_⟩
  simpa [totalDim, Fin.sum_univ_three, hd, add_assoc] using hj i

private lemma enumerate_euler :
    ∀ j k : Fin 5, form false (chainTotals j) (chainTotals k) ≠ 5 := by decide

private lemma chain_no_five (T U : BasicTilting false) : euler T U ≠ 5 := by
  obtain ⟨j, hj⟩ := total_chain T
  obtain ⟨k, hk⟩ := total_chain U
  simpa only [euler_form, hj, hk] using enumerate_euler j k

private def coeff {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : ℂ :=
  coord n (f (const m 1))

private lemma coord_smul_one {n : ℕ} (hn : n ≤ 1) (v : Fin n → ℂ) :
    coord n v • const n 1 = v := by
  calc
    coord n v • const n 1 = const n (coord n v) := by
      funext i
      simp [Pi.smul_apply, smul_eq_mul]
    _ = v := const_coord hn v

private lemma coeff_injective {m n : ℕ} (hm : m ≤ 1) (hn : n ≤ 1) :
    Function.Injective (@coeff m n) := by
  intro f g h
  have he : f (const m 1) = g (const m 1) := by
    change coord n (f (const m 1)) = coord n (g (const m 1)) at h
    rw [← const_coord hn (f (const m 1)), ← const_coord hn (g (const m 1)), h]
  apply LinearMap.ext
  intro v
  calc
    f v = f (coord m v • const m 1) := congrArg f (coord_smul_one hm v).symm
    _ = g (coord m v • const m 1) := by rw [map_smul, map_smul, he]
    _ = g v := congrArg g (coord_smul_one hm v)

@[simp] private lemma coeff_zero {m n : ℕ} :
    coeff (0 : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = 0 := by simp [coeff]

private lemma coeff_empty {m n : ℕ} (h : m = 0 ∨ n = 0)
    (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : coeff f = 0 := by
  rcases h with rfl | rfl
  · have he : const 0 1 = 0 := funext fun i => i.elim0
    unfold coeff
    rw [he, map_zero, map_zero]
  · simp [coeff]

private lemma coeff_comp {m n k : ℕ} (hn : n ≤ 1)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin k → ℂ))
    (g : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    coeff (f.comp g) = coeff g * coeff f := by
  change coord k (f (g (const m 1))) = _
  rw [← coord_smul_one hn (g (const m 1)), map_smul, map_smul]
  rfl

private lemma coeff_sub {m n : ℕ} (f g : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    coeff (f - g) = coeff f - coeff g := by simp [coeff]

private lemma coeff_scale {m n : ℕ} (c : ℂ) (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    coeff (c • f) = c * coeff f := by simp [coeff, smul_eq_mul]

private lemma coeff_standard (m n : ℕ) :
    coeff ((const n).comp (coord m)) = (m : ℂ) * (n : ℂ) := by
  simp [coeff, mul_comm]

private lemma thin_diff_coeff {fork : Bool} {d d' : Fin 3 → ℕ}
    (hd : ∀ i, d i ≤ 1) (hd' : ∀ i, d' i ≤ 1)
    (f : VertexHom (thin fork d) (thin fork d')) (e : Fin 2) :
    coeff (difference (thin fork d) (thin fork d') f e) =
      coeff (f (start fork e)) * ((d' (start fork e) : ℂ) * d' (finish fork e)) -
        ((d (start fork e) : ℂ) * d (finish fork e)) * coeff (f (finish fork e)) := by
  let s := start fork e
  let t := finish fork e
  let A := (const (d t)).comp (coord (d s))
  let B := (const (d' t)).comp (coord (d' s))
  change @coeff (d s) (d' t) (B.comp (f s) - (f t).comp A) = _
  calc
    _ = coeff (f s) * coeff B - coeff A * coeff (f t) := by
      rw [coeff_sub]
      exact congrArg₂ (· - ·) (coeff_comp (hd' s) B (f s)) (coeff_comp (hd t) (f t) A)
    _ = _ := congrArg₂ (· - ·)
      (congrArg (coeff (f s) * ·) (coeff_standard (d' s) (d' t)))
      (congrArg (· * coeff (f t)) (coeff_standard (d s) (d t)))

private lemma shape_pivot (k : Fin 6) :
    ∃ r : Fin 3, shapes k r = 1 ∧ ∀ i : Fin 3, shapes k i = 1 →
      i = r ∨ ∃ e : Fin 2, start true e = i ∧ finish true e = r := by
  fin_cases k <;> decide

private lemma fork_indec (k : Fin 6) : IsIndecomposable (thin true (shapes k)) := by
  let d := shapes k
  obtain ⟨r, hr, hp⟩ := shape_pivot k
  change d r = 1 at hr
  refine ⟨⟨r, by change 0 < d r; omega⟩, ?_⟩
  intro f hf hff
  let a (i : Fin 3) : ℂ := coeff (f i)
  have hc (i : Fin 3) (hi : d i = 1) : coeff (f i) = coeff (f r) := by
    rcases hp i hi with rfl | ⟨e, hs, ht⟩
    · rfl
    · have H := congrArg (fun g => coeff g) (congrFun hf e)
      rw [thin_diff_coeff (shape_le k) (shape_le k)] at H
      change a (start true e) * ((d (start true e) : ℂ) * d (finish true e)) -
        ((d (start true e) : ℂ) * d (finish true e)) * a (finish true e) = _ at H
      change a i = a r
      exact sub_eq_zero.mp (by simpa [hs, ht, hi, hr] using H)
  have H : a r * a r = a r :=
    (coeff_comp (shape_le k r) (f r) (f r)).symm.trans (congrArg (fun g => coeff g) (hff r))
  have ha : coeff (f r) = 0 ∨ coeff (f r) = 1 := by
    have hz : coeff (f r) * (coeff (f r) - 1) = 0 := by
      change a r * (a r - 1) = 0
      rw [mul_sub, mul_one, H, sub_self]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  rcases ha with ha | ha
  · left
    intro i
    apply coeff_injective (shape_le k i) (shape_le k i)
    by_cases h : d i = 1
    · simpa using (hc i h).trans ha
    · have h0 : d i = 0 := by have := shape_le k i; change d i ≤ 1 at this; omega
      simpa using coeff_empty (Or.inl h0) (f i)
  · right
    intro i
    apply coeff_injective (shape_le k i) (shape_le k i)
    by_cases h : d i = 1
    · rw [hc i h, ha]
      change 1 = coord (d i) (const (d i) 1)
      simp [h]
    · have h0 : d i = 0 := by have := shape_le k i; change d i ≤ 1 at this; omega
      rw [coeff_empty (Or.inl h0), coeff_empty (Or.inl h0)]

private lemma fork_rigid_from_scalars {d d' : Fin 3 → ℕ}
    (hd : ∀ i, d i ≤ 1) (hd' : ∀ i, d' i ≤ 1)
    (hs : ∀ q : Fin 2 → ℂ, ∃ c : Fin 3 → ℂ, ∀ e : Fin 2,
      d (start true e) = 1 → d' (finish true e) = 1 →
        (d' (start true e) : ℂ) * c (start true e) -
          (d (finish true e) : ℂ) * c (finish true e) = q e) :
    Function.Surjective (difference (thin true d) (thin true d')) := by
  intro g
  obtain ⟨c, hc⟩ := hs (fun e => coeff (g e))
  let f : VertexHom (thin true d) (thin true d') :=
    fun i => c i • (const (d' i)).comp (coord (d i))
  refine ⟨f, funext fun e => ?_⟩
  apply coeff_injective (hd _) (hd' _)
  by_cases he : d (start true e) = 1 ∧ d' (finish true e) = 1
  · obtain ⟨h₁, h₂⟩ := he
    refine (thin_diff_coeff hd hd' f e).trans ?_
    change coeff (c _ • (const _).comp (coord _)) * _ -
      _ * coeff (c _ • (const _).comp (coord _)) = _
    rw [coeff_scale, coeff_scale, coeff_standard, coeff_standard]
    have h₃ : d' (start true e) = 0 ∨ d' (start true e) = 1 := by
      have := hd' (start true e)
      omega
    have h₄ : d (finish true e) = 0 ∨ d (finish true e) = 1 := by
      have := hd (finish true e)
      omega
    rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄ <;>
      simpa [h₁, h₂, h₃, h₄] using hc e h₁ h₂
  · have hz : d (start true e) = 0 ∨ d' (finish true e) = 0 := by
      have := hd (start true e)
      have := hd' (finish true e)
      omega
    exact (coeff_empty hz _).trans (coeff_empty hz _).symm

private def forkParts (b : Bool) : Fin 3 → Fin 6 :=
  if b then ![0,5,2] else ![3,1,4]

private def scalarChoice (q : Fin 2 → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![q 0 + z, z, q 1 + z]

private lemma vecCons_eval {α : Type} {n : ℕ} (x : α) (xs : Fin n → α)
    (i : Fin (n + 1)) :
    Matrix.vecCons x xs i = if h : i.val = 0 then x else
      xs ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Matrix.cons_val_succ, Fin.val_succ]

set_option maxHeartbeats 1000000 in
private lemma fork_scalar_system (b : Bool) (i j : Fin 3) (q : Fin 2 → ℂ) :
    ∃ c : Fin 3 → ℂ, ∀ e : Fin 2,
      shapes (forkParts b i) (start true e) = 1 →
      shapes (forkParts b j) (finish true e) = 1 →
      (shapes (forkParts b j) (start true e) : ℂ) * c (start true e) -
        (shapes (forkParts b i) (finish true e) : ℂ) * c (finish true e) = q e := by
  -- An active arrow with no target leaf determines the scalar at the sink.
  let z : ℂ := if b then 0 else
    if i.val = 0 ∧ j.val ≠ 0 then -q 0 else if i.val = 2 ∧ j.val ≠ 2 then -q 1 else 0
  refine ⟨scalarChoice q z, fun e => ?_⟩
  cases b <;> fin_cases i <;> fin_cases j <;> fin_cases e <;>
    norm_num [z, forkParts, shapes, scalarChoice, vecCons_eval] <;> ring

private lemma fork_dims_distinct (b : Bool) (i j : Fin 3) (h : i ≠ j) :
    shapes (forkParts b i) ≠ shapes (forkParts b j) := by
  intro H
  have hh : ∀ k, shapes (forkParts b i) k = shapes (forkParts b j) k := congrFun H
  revert h hh
  cases b <;> fin_cases i <;> fin_cases j <;> decide

private def forkTilting (b : Bool) : BasicTilting true where
  part i := thin true (shapes (forkParts b i))
  indecomposable i := fork_indec (forkParts b i)
  distinct i j h hi := fork_dims_distinct b i j h (iso_dims hi)
  rigid i j := fork_rigid_from_scalars (shape_le _) (shape_le _) (fork_scalar_system b i j)

private lemma fork_five : ∃ T U : BasicTilting true, euler T U = 5 := by
  refine ⟨forkTilting true, forkTilting false, ?_⟩
  rw [euler_form]
  decide

end OMA

open OMA S_mo_275512

theorem OMA.solution : type_of% @OMA.S_mo_275512.main := by
  have hf := fork_five
  refine ⟨hf, chain_no_five, ?_⟩
  rintro ⟨φ, _, hφ⟩
  obtain ⟨T, U, hTU⟩ := hf
  exact chain_no_five (φ T) (φ U) ((hφ T U).trans hTU)

