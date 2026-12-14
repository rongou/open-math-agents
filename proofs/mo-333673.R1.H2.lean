import OMAReductions.R_mo_333673_R1

open Polynomial

/-!
A resultant gives a polynomial constraint on the second coordinate of every common zero.
Interchanging the variables gives the other coordinate constraint. The Sylvester matrix
bounds the resultant degree uniformly in the input degrees.
-/

namespace OMA.Mo333673Intersection

private noncomputable def asPolynomial :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

private lemma coeff_asPolynomial (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    ((asPolynomial p).coeff i).coeff j =
      p.coeff ((Finsupp.single (default : Fin 1) j).cons i) := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv ℝ 1 p)).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  exact (MvPolynomial.coeff_uniqueAlgEquiv _ _ _).trans
    (MvPolynomial.finSuccEquiv_coeff_coeff _ _ _)

private lemma coeff_natDegree_le (p : MvPolynomial (Fin 2) ℝ) (i : ℕ) :
    ((asPolynomial p).coeff i).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_asPolynomial]
  by_contra hn
  have hm := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
  have he : (((Finsupp.single (default : Fin 1) j).cons i : Fin 2 →₀ ℕ).sum fun _ e => e) =
      i + j := by rw [Finsupp.sum_cons]; simp
  rw [he] at hm
  omega

private lemma natDegree_le (p : MvPolynomial (Fin 2) ℝ) :
    (asPolynomial p).natDegree ≤ p.totalDegree := by
  change ((MvPolynomial.finSuccEquiv ℝ 1 p).map
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom).natDegree ≤ _
  rw [Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective, MvPolynomial.natDegree_finSuccEquiv]
  exact p.degreeOf_le_totalDegree 0

private lemma eval_asPolynomial (p : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    ((asPolynomial p).map (Polynomial.evalRingHom (x 1))).eval (x 0) =
      MvPolynomial.eval x p := by
  have hx : x = Fin.cons (x 0) (fun _ : Fin 1 => x 1) := by
    funext j
    fin_cases j <;> rfl
  conv_rhs => rw [hx, MvPolynomial.eval_eq_eval_mv_eval']
  have he : (Polynomial.evalRingHom (x 1)).comp
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => x 1) := by
    apply RingHom.ext
    intro f
    exact MvPolynomial.eval₂_uniqueAlgEquiv (σ := Fin 1) (f := f)
      (φ := RingHom.id ℝ) (a := fun _ => x 1)
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom _).map
    (Polynomial.evalRingHom (x 1))).eval (x 0) = _
  rw [Polynomial.map_map, he]
  rfl

private lemma natDegree_det_le {n L : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hM : ∀ i j, (M i j).natDegree ≤ L) :
    M.det.natDegree ≤ n * L := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hs : (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natDegree =
      (∏ i : Fin n, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h, Units.neg_smul]
  rw [hs]
  calc
    _ ≤ ∑ i : Fin n, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * L := by simp

private lemma resultant_natDegree_le (f g : Polynomial (Polynomial ℝ)) (L : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ L) (hg : ∀ i, (g.coeff i).natDegree ≤ L) :
    (f.resultant g).natDegree ≤ (f.natDegree + g.natDegree) * L := by
  apply natDegree_det_le
  intro i j
  induction j using Fin.addCases with
  | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · simp
  | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · simp

private lemma nonzero_resultant (f g : Polynomial (Polynomial ℝ))
    (hf : Irreducible f) (hfpos : f.natDegree ≠ 0) (hdiv : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let K := FractionRing (Polynomial ℝ)
  let a := algebraMap (Polynomial ℝ) K
  have ha := IsFractionRing.injective (Polynomial ℝ) K
  have hprim := hf.isPrimitive hfpos
  have hfi : Irreducible (f.map a) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hnd : ¬ f.map a ∣ g.map a := by
    exact fun h => hdiv ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h)
  have hc : IsCoprime (f.map a) (g.map a) :=
    (hfi.isCoprime_or_dvd _).resolve_right hnd
  have hr := Polynomial.resultant_ne_zero _ _ hc
  rw [Polynomial.natDegree_map_eq_of_injective ha, Polynomial.natDegree_map_eq_of_injective ha,
    Polynomial.resultant_map_map] at hr
  exact fun h => hr (by rw [h, map_zero])

private lemma eval_resultant_eq_zero (f g : Polynomial (Polynomial ℝ))
    (hfpos : f.natDegree ≠ 0) (x y : ℝ)
    (hf : (f.map (Polynomial.evalRingHom x)).eval y = 0)
    (hg : (g.map (Polynomial.evalRingHom x)).eval y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl hfpos)
  have h := congrArg (fun t : Polynomial (Polynomial ℝ) =>
    (t.map (Polynomial.evalRingHom x)).eval y) huv
  change (Polynomial.evalRingHom x) (f.resultant g) = 0
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    hf, hg, zero_mul, zero_add] using h.symm

private lemma projection (d k : ℕ) (p q : MvPolynomial (Fin 2) ℝ)
    (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ∃ r : Polynomial ℝ, r ≠ 0 ∧ r.natDegree ≤ (d + k + 1) * max d k ∧
      ∀ x : Fin 2 → ℝ, MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 →
        r.eval (x 1) = 0 := by
  let f := asPolynomial p
  let g := asPolynomial q
  have hf : Irreducible f := hp.map asPolynomial
  have hfg : ¬ f ∣ g := fun h => hdiv ((map_dvd_iff asPolynomial).mp h)
  have fcoeff (i : ℕ) : (f.coeff i).natDegree ≤ max d k :=
    (coeff_natDegree_le p i).trans (hd.trans (le_max_left _ _))
  have gcoeff (i : ℕ) : (g.coeff i).natDegree ≤ max d k :=
    (coeff_natDegree_le q i).trans (hk.trans (le_max_right _ _))
  by_cases hf0 : f.natDegree = 0
  · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    refine ⟨f.coeff 0, ?_, ?_, ?_⟩
    · intro hz
      exact hf.ne_zero (by simpa [hz] using hfC)
    · have hsize : 1 ≤ d + k + 1 := by omega
      exact (fcoeff 0).trans (by
        simpa only [one_mul] using Nat.mul_le_mul_right (max d k) hsize)
    · intro x hx _
      have h : (f.map (Polynomial.evalRingHom (x 1))).eval (x 0) = 0 :=
        (eval_asPolynomial p x).trans hx
      calc
        (f.coeff 0).eval (x 1) =
            (((Polynomial.C (f.coeff 0)).map (Polynomial.evalRingHom (x 1))).eval (x 0)) := by
          simp [Polynomial.evalRingHom]
        _ = 0 := by rw [← hfC]; exact h
  · refine ⟨f.resultant g, nonzero_resultant f g hf hf0 hfg, ?_, ?_⟩
    · apply (resultant_natDegree_le f g _ fcoeff gcoeff).trans
      apply Nat.mul_le_mul_right
      have hfd : f.natDegree ≤ d := (natDegree_le p).trans hd
      have hgk : g.natDegree ≤ k := (natDegree_le q).trans hk
      omega
    · intro x hx hqx
      exact eval_resultant_eq_zero f g hf0 (x 1) (x 0)
        ((eval_asPolynomial p x).trans hx) ((eval_asPolynomial q x).trans hqx)

private lemma swap_projection (d k : ℕ) (p q : MvPolynomial (Fin 2) ℝ)
    (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ∃ r : Polynomial ℝ, r ≠ 0 ∧ r.natDegree ≤ (d + k + 1) * max d k ∧
      ∀ x : Fin 2 → ℝ, MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 →
        r.eval (x 0) = 0 := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let E := MvPolynomial.renameEquiv ℝ e
  have hdeg (t : MvPolynomial (Fin 2) ℝ) : (E t).totalDegree = t.totalDegree :=
    MvPolynomial.totalDegree_renameEquiv e t
  obtain ⟨r, hr, hrd, h⟩ := projection d k (E p) (E q) (hp.map E)
    (fun h => hdiv ((map_dvd_iff E).mp h)) ((hdeg p).trans_le hd) ((hdeg q).trans_le hk)
  refine ⟨r, hr, hrd, ?_⟩
  intro x hx hqx
  have heval (t : MvPolynomial (Fin 2) ℝ) : MvPolynomial.eval (x ∘ e) (E t) =
      MvPolynomial.eval x t := by
    change MvPolynomial.eval (x ∘ e) (MvPolynomial.rename e t) = _
    have hee : (x ∘ e) ∘ e = x := by
      funext j
      simp [e, Function.comp_apply]
    rw [MvPolynomial.eval_rename, hee]
  have h1 : (x ∘ e) 1 = x 0 := by simp [e]
  simpa only [h1] using h (x ∘ e) ((heval p).trans hx) ((heval q).trans hqx)

private lemma intersection_bound (d k : ℕ) (p q : MvPolynomial (Fin 2) ℝ)
    (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ({x : Fin 2 → ℝ | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} :
        Set (Fin 2 → ℝ)).Finite ∧
    ({x : Fin 2 → ℝ | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} :
        Set (Fin 2 → ℝ)).ncard ≤ ((d + k + 1) * max d k) ^ 2 := by
  classical
  obtain ⟨r₀, hr₀, hdeg₀, h₀⟩ := swap_projection d k p q hp hdiv hd hk
  obtain ⟨r₁, hr₁, hdeg₁, h₁⟩ := projection d k p q hp hdiv hd hk
  let t₀ := r₀.roots.toFinset
  let t₁ := r₁.roots.toFinset
  let pts := (t₀ ×ˢ t₁).image (fun t : ℝ × ℝ => ![t.1, t.2])
  have hs : {x : Fin 2 → ℝ | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0}
      ⊆ (pts : Set (Fin 2 → ℝ)) := by
    intro x hx
    apply Finset.mem_image.mpr
    refine ⟨(x 0, x 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr₀).mpr (h₀ x hx.1 hx.2))
    · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr₁).mpr (h₁ x hx.1 hx.2))
    · funext i
      fin_cases i <;> rfl
  have hcard (r : Polynomial ℝ) : r.roots.toFinset.card ≤ r.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  refine ⟨pts.finite_toSet.subset hs, (Set.ncard_le_ncard hs pts.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset, pow_two]
  calc
    pts.card ≤ (t₀ ×ˢ t₁).card := Finset.card_image_le
    _ = t₀.card * t₁.card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul ((hcard r₀).trans hdeg₀) ((hcard r₁).trans hdeg₁)

end OMA.Mo333673Intersection


theorem OMA.solution : OMA.R_mo_333673_R1.H2 := by
  intro d k _
  refine ⟨((d + k + 1) * max d k) ^ 2, ?_⟩
  intro p q hp hd _ hk hdiv
  exact OMA.Mo333673Intersection.intersection_bound d k p q hp hdiv hd.le hk
