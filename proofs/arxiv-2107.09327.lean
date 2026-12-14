import OMAStatements.S_arxiv_2107_09327
namespace OMA.P_arxiv_2107_09327

open OMA.S_arxiv_2107_09327

private abbrev q1 := ZMod 3 × ZMod 3 × ZMod 3

private def q2 : q1 := (0, 0, 0)

private def q3 (u v : q1) : q1 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

private def q4 (u : q1) : q1 := (-u.1, -u.2.1, -u.2.2)

/-- Linear automorphism `A = C^2` of `(ZMod 3)^3` of order `13`, where `C` is the
companion matrix of the primitive cubic `x^3 + 2x + 1` over `F_3`. -/
private def q5 (u : q1) : q1 :=
  (u.2.2, 2 * u.1 + u.2.1, 2 * u.2.1 + u.2.2)

private def q6 (n : ℕ) (u : q1) : q1 := q5^[n] u

private lemma q7 (u v : q1) : q5 (q3 u v) = q3 (q5 u) (q5 v) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  simp only [q5, q3, Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

private lemma q8 (u : q1) : q5 (q4 u) = q4 (q5 u) := by
  rcases u with ⟨u0, u1, u2⟩
  simp only [q5, q4, Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

private lemma q9 : q5 q2 = q2 := by
  decide

private lemma q10 (n : ℕ) (u v : q1) : q6 n (q3 u v) = q3 (q6 n u) (q6 n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [q6, Function.iterate_succ_apply']
    exact (congrArg q5 ih).trans (q7 _ _)

private lemma q11 (n : ℕ) (u : q1) : q6 n (q4 u) = q4 (q6 n u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [q6, Function.iterate_succ_apply']
    exact (congrArg q5 ih).trans (q8 _)

private lemma q12 (n : ℕ) : q6 n q2 = q2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [q6, Function.iterate_succ_apply']
    exact (congrArg q5 ih).trans q9

private lemma q13 : ∀ u : q1, q6 13 u = u := by
  decide

private lemma q14 (m n : ℕ) (u : q1) : q6 m (q6 n u) = q6 (m + n) u := by
  simp only [q6, Function.iterate_add_apply]

private lemma q15 (n : ℕ) (u : q1) : q6 n u = q6 (n % 13) u := by
  have hq : ∀ q r : ℕ, q6 (13 * q + r) u = q6 r u := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have h1 : 13 * (q + 1) + r = 13 + (13 * q + r) := by omega
      rw [h1, ← q14, ih, q13]
  have hdiv : 13 * (n / 13) + n % 13 = n := Nat.div_add_mod n 13
  conv_lhs => rw [← hdiv]
  exact hq (n / 13) (n % 13)

private def q16 (k : ZMod 13) (u : q1) : q1 := q6 k.val u

private lemma q17 (u : q1) : q16 0 u = u := by
  simp [q16, q6]

private lemma q18 (j k : ZMod 13) (u : q1) :
    q16 j (q16 k u) = q16 (j + k) u := by
  unfold q16
  rw [q14, ZMod.val_add, ← q15]

private lemma q19 (k : ZMod 13) (u v : q1) :
    q16 k (q3 u v) = q3 (q16 k u) (q16 k v) :=
  q10 k.val u v

private lemma q20 (k : ZMod 13) (u : q1) :
    q16 k (q4 u) = q4 (q16 k u) :=
  q11 k.val u

private lemma q21 (k : ZMod 13) : q16 k q2 = q2 :=
  q12 k.val

/-- The `[13, 3]_3` equidistant cyclic simplex code over `F_3`. -/
private def cw (u : q1) (i : ZMod 13) : ZMod 3 := (q16 i u).1

private lemma q22 (i : ZMod 13) : cw q2 i = 0 := by
  simp only [cw, q21]; rfl

private lemma q23 (u v : q1) (i : ZMod 13) : cw (q3 u v) i = cw u i + cw v i := by
  simp only [cw, q19]; rfl

private lemma q24 (u : q1) (i : ZMod 13) : cw (q4 u) i = -cw u i := by
  simp only [cw, q20]; rfl

private lemma q25 (u : q1) (i k : ZMod 13) : cw u (i + k) = cw (q16 k u) i := by
  simp only [cw, q18]

private lemma q26 (u : q1) : cw u 0 = u.1 := by
  simp [cw, q17]

/-- Every codeword in the `[13, 3]_3` simplex code has at least one zero coordinate
(every nonzero codeword has Hamming weight `9 < 13`). -/
private lemma q27 : ∀ u : q1, ∃ i : ZMod 13, cw u i = 0 := by
  decide

private lemma q28 : ∀ u : q1, (∀ i : ZMod 13, cw u i = 0) → u = q2 := by
  decide

private lemma q29 (u : q1) : q3 (q4 u) u = q2 := by
  rcases u with ⟨u0, u1, u2⟩
  simp [q3, q4, q2]

private lemma q30 (u v : q1) : q3 u (q4 v) = q2 ↔ u = v := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  simp only [q3, q4, q2, Prod.mk.injEq, add_neg_eq_zero]

/-- Explicit bijection `ZMod 13 × ZMod 3 ≃ Fin (13 * 3)`. -/
private def q31 : ZMod 13 × ZMod 3 ≃ Fin (13 * 3) where
  toFun p := ⟨3 * p.1.val + p.2.val, by
    have h1 : p.1.val < 13 := p.1.val_lt
    have h2 : p.2.val < 3 := p.2.val_lt
    omega⟩
  invFun m := ((m.val / 3 : ℕ), (m.val % 3 : ℕ))
  left_inv p := by
    rcases p with ⟨i, x⟩
    have h1 : i.val < 13 := i.val_lt
    have h2 : x.val < 3 := x.val_lt
    ext
    · have hdiv : (3 * i.val + x.val) / 3 = i.val := by omega
      simp [hdiv]
    · have hmod : (3 * i.val + x.val) % 3 = x.val := by omega
      simp [hmod]
  right_inv m := by
    have hm : m.val < 13 * 3 := m.isLt
    apply Fin.ext
    dsimp
    have h1 : ((m.val / 3 : ℕ) : ZMod 13).val = m.val / 3 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h2 : ((m.val % 3 : ℕ) : ZMod 3).val = m.val % 3 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    omega

/-- Action of `(u, k) ∈ C ⋊ C_{13}` on `ZMod 13 × ZMod 3`. -/
private def q32 (u : q1) (k : ZMod 13) : Equiv.Perm (ZMod 13 × ZMod 3) where
  toFun p := (p.1 + k, p.2 + cw u p.1)
  invFun p := (p.1 - k, p.2 - cw u (p.1 - k))
  left_inv p := by
    rcases p with ⟨i, x⟩
    simp
  right_inv p := by
    rcases p with ⟨i, x⟩
    simp

private lemma q33 : q32 q2 0 = 1 := by
  ext ⟨i, x⟩ <;> simp [q32, q22]

private lemma q34 (u₁ u₂ : q1) (k₁ k₂ : ZMod 13) :
    q32 u₁ k₁ * q32 u₂ k₂ = q32 (q3 u₂ (q16 k₂ u₁)) (k₁ + k₂) := by
  ext ⟨i, x⟩
  · change i + k₂ + k₁ = i + (k₁ + k₂)
    ring
  · change x + cw u₂ i + cw u₁ (i + k₂) = x + cw (q3 u₂ (q16 k₂ u₁)) i
    rw [q23, q25, add_assoc]

private lemma q35 (u : q1) (k : ZMod 13) :
    (q32 u k)⁻¹ = q32 (q4 (q16 (-k) u)) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [q34, ← q20, ← q19, q29, q21,
      add_neg_cancel, q33]

private def q36 (u : q1) (k : ZMod 13) : Equiv.Perm (Fin (13 * 3)) :=
  q31.symm.trans ((q32 u k).trans q31)

private lemma q37 (u : q1) (k : ZMod 13) (p : ZMod 13 × ZMod 3) :
    q36 u k (q31 p) = q31 (q32 u k p) := by
  simp [q36]

private lemma q38 : q36 q2 0 = 1 := by
  ext m
  have h : m = q31 (q31.symm m) := (q31.apply_symm_apply m).symm
  rw [h, q37, q33]
  rfl

private lemma q39 (u₁ u₂ : q1) (k₁ k₂ : ZMod 13) :
    q36 u₁ k₁ * q36 u₂ k₂ = q36 (q3 u₂ (q16 k₂ u₁)) (k₁ + k₂) := by
  apply Equiv.ext
  intro m
  have h : m = q31 (q31.symm m) := (q31.apply_symm_apply m).symm
  rw [h]
  change q36 u₁ k₁ (q36 u₂ k₂ (q31 (q31.symm m))) = _
  rw [q37, q37, q37, ← q34]
  rfl

private lemma q40 (u : q1) (k : ZMod 13) :
    (q36 u k)⁻¹ = q36 (q4 (q16 (-k) u)) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [q39, ← q20, ← q19, q29, q21,
      add_neg_cancel, q38]

private lemma q41 {u₁ u₂ : q1} {k₁ k₂ : ZMod 13}
    (h : q36 u₁ k₁ = q36 u₂ k₂) : u₁ = u₂ ∧ k₁ = k₂ := by
  have hp : ∀ p : ZMod 13 × ZMod 3, q32 u₁ k₁ p = q32 u₂ k₂ p := by
    intro p
    apply q31.injective
    rw [← q37, ← q37, h]
  have hk : k₁ = k₂ := by
    have h0 := congrArg Prod.fst (hp (0, 0))
    simpa [q32] using h0
  have hu : u₁ = u₂ := by
    rw [← q30]
    apply q28
    intro i
    have hi := congrArg Prod.snd (hp (i, 0))
    have hcw : cw u₁ i = cw u₂ i := by simpa [q32] using hi
    rw [q23, q24, hcw, add_neg_cancel]
  exact ⟨hu, hk⟩

/-- The imprimitive transitive permutation group `G39 ≅ C ⋊ C_{13}` of degree `39 = 13 * 3`. -/
private def q42 : Subgroup (Equiv.Perm (Fin (13 * 3))) where
  carrier := { σ | ∃ u k, σ = q36 u k }
  one_mem' := ⟨q2, 0, q38.symm⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, k₁, rfl⟩ ⟨u₂, k₂, rfl⟩
    exact ⟨q3 u₂ (q16 k₂ u₁), k₁ + k₂, q39 u₁ u₂ k₁ k₂⟩
  inv_mem' := by
    rintro _ ⟨u, k, rfl⟩
    exact ⟨q4 (q16 (-k) u), -k, q40 u k⟩

private lemma q43 : IsTransitivePermGroup q42 := by
  have hfrom0 : ∀ w : Fin (13 * 3), ∃ g ∈ q42, g (q31 (0, 0)) = w := by
    intro w
    let p := q31.symm w
    refine ⟨q36 (p.2, 0, 0) p.1, ⟨(p.2, 0, 0), p.1, rfl⟩, ?_⟩
    rw [q37]
    have hp : q32 (p.2, 0, 0) p.1 (0, 0) = p := by
      ext
      · simp [q32]
      · simp [q32, q26]
    rw [hp]
    exact q31.apply_symm_apply w
  intro v w
  rcases hfrom0 v with ⟨g₁, hg₁, hv⟩
  rcases hfrom0 w with ⟨g₂, hg₂, hw⟩
  refine ⟨g₂ * g₁⁻¹, q42.mul_mem hg₂ (q42.inv_mem hg₁), ?_⟩
  change g₂ (g₁⁻¹ v) = w
  rw [← hv]
  exact (congrArg g₂ (Equiv.symm_apply_apply g₁ _)).trans hw

private lemma q44 : stabilizerCard q42 (q31 (0, 0)) ≤ 9 := by
  unfold stabilizerCard
  let img : Finset (Equiv.Perm (Fin (13 * 3))) :=
    Finset.univ.image (fun q : ZMod 3 × ZMod 3 => q36 (0, q.1, q.2) 0)
  have hsub :
      @Finset.filter (Equiv.Perm (Fin (13 * 3))) (fun g => g ∈ q42 ∧ g (q31 (0, 0)) = q31 (0, 0))
        (Classical.decPred _) Finset.univ ⊆ img := by
    intro g hg
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hg
    rcases hg.2.1 with ⟨u, k, rfl⟩
    have hfix : q32 u k (0, 0) = (0, 0) := by
      apply q31.injective
      rw [← q37]
      exact hg.2.2
    have hk : k = 0 := by
      have h1 := congrArg Prod.fst hfix
      simpa [q32] using h1
    have hu1 : u.1 = 0 := by
      have h2 := congrArg Prod.snd hfix
      simpa [q32, q26] using h2
    rw [Finset.mem_image]
    refine ⟨(u.2.1, u.2.2), Finset.mem_univ _, ?_⟩
    rcases u with ⟨u0, u1, u2⟩
    dsimp at hu1
    subst hu1
    subst hk
    rfl
  calc
    (@Finset.filter (Equiv.Perm (Fin (13 * 3))) (fun g => g ∈ q42 ∧ g (q31 (0, 0)) = q31 (0, 0))
        (Classical.decPred _) Finset.univ).card
      ≤ img.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod 3 × ZMod 3)).card := Finset.card_image_le
    _ = 9 := by decide

private def q45 : Finset (Equiv.Perm (Fin (13 * 3))) :=
  Finset.univ.image (fun u : q1 => q36 u 0)

private lemma q46 : q45.card = 27 := by
  unfold q45
  rw [Finset.card_image_of_injective]
  · decide
  · intro u₁ u₂ h
    exact (q41 h).1

private lemma q47 : IsIntersecting q42 q45 := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [q45, Finset.mem_image] at hg
    rcases hg with ⟨u, _, rfl⟩
    exact ⟨u, 0, rfl⟩
  · intro g hg h hh
    rw [q45, Finset.mem_image] at hg hh
    rcases hg with ⟨u, _, rfl⟩
    rcases hh with ⟨v, _, rfl⟩
    rcases q27 (q3 u (q4 v)) with ⟨i, hi⟩
    have hcw : cw u i = cw v i := by
      rw [q23, q24, add_neg_eq_zero] at hi
      exact hi
    refine ⟨q31 (i, 0), ?_⟩
    rw [q37, q37]
    congr 1
    ext
    · simp [q32]
    · simp [q32, hcw]

private lemma not_main : ¬ (type_of% @OMA.S_arxiv_2107_09327.main) := by
  intro hmain
  have h13 : Nat.Prime 13 := by decide
  have h3 : Nat.Prime 3 := by decide
  have hodd13 : Odd 13 := ⟨6, rfl⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hlt : 3 < 13 := by omega
  have hle := hmain 13 3 h13 h3 hodd13 hodd3 hlt q42 q43 (q31 (0, 0)) q45 q47
  have hst := q44
  rw [q46] at hle
  omega

end OMA.P_arxiv_2107_09327

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_09327.main) :=
  OMA.P_arxiv_2107_09327.not_main
