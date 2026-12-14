import OMAStatements.S_arxiv_2606_15699

open OMA.S_arxiv_2606_15699
open Set Filter
open scoped ContDiff Topology BigOperators

noncomputable section
private def c : Coords ℝ 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
private def U : Set ℝ := Ioi 1
private def F (x y : ℝ) : ℝ := if 0 < y then x*y else -y
private def E (x y : ℝ) : ℝ := if 0 < y then x^2 else 1

private lemma cv (x : ℝ) (i : Fin 1) : c x i = x := rfl
private lemma ax (i : Fin 1) : axis c i = 1 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [axis, c]

private lemma smooth_branch (p q : ℝ × ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiffOn ℝ ∞ (fun z => if 0 < z.2 then p z else q z) (slit U) := by
  let A : Set (ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < z.2}
  let B : Set (ℝ × ℝ) := {z | z.1 ∈ U ∧ z.2 < 0}
  have hA : IsOpen A := (isOpen_Ioi.preimage continuous_fst).inter
    (isOpen_Ioi.preimage continuous_snd)
  have hB : IsOpen B := (isOpen_Ioi.preimage continuous_fst).inter
    (isOpen_Iio.preimage continuous_snd)
  have he : slit U = A ∪ B := by
    ext z
    change (z.1 ∈ U ∧ z.2 ≠ 0) ↔ (z.1 ∈ U ∧ 0 < z.2) ∨ (z.1 ∈ U ∧ z.2 < 0)
    constructor
    · rintro ⟨h, k⟩
      rcases lt_or_gt_of_ne k with k | k
      · exact Or.inr ⟨h,k⟩
      · exact Or.inl ⟨h,k⟩
    · rintro (⟨h,k⟩ | ⟨h,k⟩) <;> exact ⟨h, by linarith⟩
  rw [he, contDiffOn_union_iff_of_isOpen hA hB]
  exact ⟨hp.contDiffOn.congr (fun z hz => if_pos hz.2),
    hq.contDiffOn.congr (fun z hz => if_neg (not_lt_of_ge hz.2.le))⟩

private lemma nearpos (y : ℝ) (hy : 0 < y) : ∀ᶠ t : ℝ in 𝓝 0, 0 < y+t :=
  ContinuousAt.eventually_lt (f := fun _ : ℝ => (0:ℝ)) (g := fun t => y+t)
    (by fun_prop) (by fun_prop) (by simpa using hy)
private lemma nearneg (y : ℝ) (hy : y < 0) : ∀ᶠ t : ℝ in 𝓝 0, y+t < 0 :=
  ContinuousAt.eventually_lt (f := fun t => y+t) (g := fun _ : ℝ => (0:ℝ))
    (by fun_prop) (by fun_prop) (by simpa using hy)

private lemma dp (k x : ℝ) (r : ℕ) :
    deriv (fun t : ℝ => k*(x+t)^r) 0 = k * (r : ℝ) * x^(r-1) := by
  have h : HasDerivAt (fun t : ℝ => x+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add x
  simpa [mul_assoc] using ((h.pow r).const_mul k).deriv

private lemma fd (p q : ℝ → ℝ) (x y : ℝ) (i : Fin 1) (r : ℕ) (hy : y ≠ 0) :
    fibreDeriv c (fun a b => if 0 < b then p a * b^r else q a * b^r) i x y =
      (if 0 < y then p x else q x) * (r:ℝ) * y^(r-1) := by
  simp only [fibreDeriv, ax, smul_eq_mul, mul_one]
  rcases lt_or_gt_of_ne hy with h | h
  · rw [if_neg (not_lt_of_ge h.le), ← dp]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [nearneg y h] with t ht
    simp [not_lt_of_ge ht.le]
  · rw [if_pos h, ← dp]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [nearpos y h] with t ht
    simp [ht]

private lemma fund (x y : ℝ) (hy : y ≠ 0) (i j : Fin 1) :
    fundamental c F x y i j = E x y := by
  have h1 (b : ℝ) (hb : b ≠ 0) :
      fibreDeriv c (fun a b => F a b ^ 2) i x b =
        (if 0 < b then 2*x^2 else 2) * b^1 := by
    have he : (fun a b => F a b ^ 2) =
        (fun a b : ℝ => if 0 < b then a^2*b^2 else 1*b^2) := by
      funext a b
      unfold F
      split <;> ring
    rw [he, fd _ _ _ _ _ _ hb]
    split <;> push_cast <;> ring
  change 1 / 2 * fibreDeriv c (fibreDeriv c (fun a b => F a b ^ 2) i) j x y = _
  change 1 / 2 * deriv (fun t : ℝ => fibreDeriv c (fun a b => F a b ^ 2) i x (y+t • axis c j)) 0 = _
  simp only [ax, smul_eq_mul, mul_one]
  rcases lt_or_gt_of_ne hy with h | h
  · rw [E, if_neg (not_lt_of_ge h.le)]
    have he : (fun t : ℝ => fibreDeriv c (fun a b => F a b ^ 2) i x (y+t))
        =ᶠ[𝓝 0] (fun t => 2*(y+t)^1) := by
      filter_upwards [nearneg y h] with t ht
      rw [h1 _ ht.ne, if_neg (not_lt_of_ge ht.le)]
    rw [he.deriv_eq, dp]
    norm_num <;> ring
  · rw [E, if_pos h]
    have he : (fun t : ℝ => fibreDeriv c (fun a b => F a b ^ 2) i x (y+t))
        =ᶠ[𝓝 0] (fun t => (2*x^2)*(y+t)^1) := by
      filter_upwards [nearpos y h] with t ht
      rw [h1 _ ht.ne', if_pos ht]
    rw [he.deriv_eq, dp]
    norm_num <;> ring

private lemma pm (k : ℝ) (hk : 0 < k) : PositiveMatrix (fun _ _ : Fin 1 => k) := by
  refine ⟨fun _ _ => rfl, fun z hz => ?_⟩
  simp only [Fin.sum_univ_one]
  have h : z 0 ≠ 0 := by
    intro he
    apply hz
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using he
  nlinarith [mul_pos hk (sq_pos_of_ne_zero h)]

private lemma posE (x y : ℝ) (hx : x ∈ U) : 0 < E x y := by
  unfold E
  have : 1 < x := hx
  split <;> positivity

private lemma hom (x y t : ℝ) (ht : 0 < t) : F x (t • y) = t*F x y := by
  simp only [F, smul_eq_mul]
  simp only [mul_pos_iff_of_pos_left ht]
  split <;> ring

private def chart : Chart ℝ where
  source := U
  target := U
  forward := id
  backward := id
  sourceOpen := isOpen_Ioi
  targetOpen := isOpen_Ioi
  forwardMaps := mapsTo_id _
  backwardMaps := mapsTo_id _
  leftInverse := fun _ _ => rfl
  rightInverse := fun _ _ => rfl
  forwardSmooth := contDiff_id.contDiffOn
  backwardSmooth := contDiff_id.contDiffOn

private lemma flat (r : ℕ) : CoordinateFlat c U F r := by
  have ex : express chart F = F := by
    funext x y
    simp [express, chart, fderiv_id]
  have bd (i : Fin 1) (x y : ℝ) :
      baseDeriv c (fun s w => F s w ^ r) i x y =
        if 0 < y then ((r:ℝ)*x^(r-1))*y^r else 0*y^r := by
    simp only [baseDeriv, ax, smul_eq_mul, mul_one, F]
    split
    · simp only [mul_pow]
      have he : (fun t : ℝ => (x+t)^r*y^r) = fun t => y^r*(x+t)^r := by
        funext t; ring
      rw [he, dp]; ring
    · simp
  intro x hx
  refine ⟨chart, hx, Subset.rfl, ?_⟩
  intro a ha b hb j
  rw [ex]
  simp only [Fin.sum_univ_one, cv]
  rw [show baseDeriv c (fun s w => F s w ^ r) 0 = (fun a b => if 0 < b then ((r:ℝ)*a^(r-1))*b^r else 0*b^r) from funext (fun a => funext (fun b => bd 0 a b)), bd]
  rw [fd (fun a => (r:ℝ)*a^(r-1)) (fun _ => 0) _ _ _ _ hb]
  rcases r with _ | r
  · simp
  · simp only [Nat.succ_sub_one, pow_succ]
    split <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_15699.main) := by
  intro H
  have hf : Finsler c U F := by
    refine ⟨smooth_branch _ _ (by fun_prop) (by fun_prop), ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨by simp [F], fun y hy => ?_⟩
      have : 1 < x := hx
      rcases lt_or_gt_of_ne hy with h | h
      · simp [F, not_lt_of_ge h.le, h]
      · simp [F, h]; positivity
    · intro x hx y t ht
      exact hom x y t ht
    · intro x hx y hy
      have he : fundamental c F x y = fun _ _ => E x y := by
        funext i j; exact fund x y hy i j
      rw [he]
      exact pm _ (posE x y hx)
  have ha : AlmostRational c U F := by
    refine ⟨E, fun _ _ _ _ => 1, smooth_branch _ _ (by fun_prop) (by fun_prop), ?_, ?_, ?_⟩
    · intro x hx y hy
      refine ⟨posE x y hx, pm 1 zero_lt_one, ?_⟩
      ext i j
      rw [fund x y hy i j]
      change E x y = E x y * 1
      ring
    · intro x hx y hy t ht
      refine ⟨?_, rfl⟩
      simp [E, smul_eq_mul, mul_pos_iff_of_pos_left ht]
    · intro x hx i j
      exact ⟨1, 1, fun y hy => by simp⟩
  have hn : ¬ Riemannian c U F := by
    rintro ⟨A, _, h⟩
    have hp := h 2 (by norm_num [U]) 1
    have hm := h 2 (by norm_num [U]) (-1)
    norm_num [F, cv, Fin.sum_univ_one] at hp hm
    linarith
  obtain ⟨φ, hφ, hs, N, hN, hhom, he⟩ := H ℝ 1 (by decide) c U isOpen_Ioi F hf ha hn (flat 2) (flat 1) 2 (by norm_num [U])
  have aux (a : ℝ) (ha : a ∈ φ.source) : a =  N 1 / N (-1) ∨ a = N (-1) / N 1 := by
    let d := fderiv ℝ φ.forward a 1
    have h1 := he a ha 1
    have h2 := he a ha (-1)
    norm_num [F] at h1 h2
    try rw [map_neg] at h2
    change a = N d at h1
    change 1 = N (-d) at h2
    have hd : d ≠ 0 := by intro hz; rw [hz, neg_zero, hN] at h2; norm_num at h2
    rcases lt_or_gt_of_ne hd with h | h
    · right
      have h3 := hhom (-1) (-d) (neg_pos.mpr h)
      have h4 := hhom 1 (-d) (neg_pos.mpr h)
      simp [smul_eq_mul] at h3 h4
      have h5 : 1 = -d * N 1 := by simpa only [neg_mul] using h2.trans h4
      apply (eq_div_iff (show N 1 ≠ 0 by intro z; rw [z, mul_zero] at h5; norm_num at h5)).2
      calc
        a * N 1 = (-d * N 1) * N (-1) := by rw [h1, h3]; ring
        _ = N (-1) := by rw [← h5, one_mul]
    · left
      have h3 := hhom 1 d h
      have h4 := hhom (-1) d h
      simp [smul_eq_mul, mul_neg] at h3 h4
      have h5 : 1 = d * N (-1) := h2.trans h4
      apply (eq_div_iff (show N (-1) ≠ 0 by intro z; rw [z, mul_zero] at h5; norm_num at h5)).2
      calc
        a * N (-1) = (d * N (-1)) * N 1 := by rw [h1, h3]; ring
        _ = N 1 := by rw [← h5, one_mul]
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (φ.sourceOpen.mem_nhds hφ)
  let a := (2+u)/2
  let b := (2+a)/2
  have ha : a ∈ φ.source := hsub ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb : b ∈ φ.source := hsub ⟨by dsimp [b,a]; linarith, by dsimp [b,a]; linarith⟩
  rcases aux 2 hφ with h | h <;> rcases aux a ha with h' | h' <;>
    rcases aux b hb with h'' | h'' <;> dsimp [a,b] at * <;> linarith
