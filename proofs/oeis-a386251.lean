import OMAStatements.S_oeis_a386251

open OMA.S_oeis_a386251
open scoped BigOperators

variable {p : ℕ}

private def extend (v : Fin 10 → ℤ) (t : ℤ) : Fin (10+p) → ℤ :=
  Fin.append v (fun _ : Fin p => t)

private def a (p : ℕ) := extend (p := p) ![-1,-1,-1,-1,-1,-1,-1,-2,-2,-5] 1
private def b (p : ℕ) := extend (p := p) ![1,1,-1,-2,-3,-3,-3,-1,-1,2] 1
private def c (p : ℕ) := extend (p := p) ![-2,-2,4,1,2,2,2,1,1,1] (-1)
private def d (p : ℕ) := extend (p := p) ![2,2,-2,2,2,2,2,2,2,2] (-1)

private lemma energy {v : Fin (10+p) → ℤ} (h : IsDiag v) :
    ∑ i, v i ^ 2 = (segLen v : ℤ)^2 := by
  obtain ⟨L,hL⟩ := h.2.1
  have he : ∑ i, (v i).natAbs ^ 2 = L^2 := by
    exact_mod_cast (show (↑(∑ i, (v i).natAbs ^ 2) : ℤ) = (↑(L^2) : ℤ) by
      simpa [Nat.cast_sum, Int.natCast_natAbs, sq_abs] using hL)
  simp [segLen, he, Nat.sqrt_eq', hL]

private lemma extendDiag (hp : p = 39960) (v : Fin 10 → ℤ) (t : ℤ)
    (ht : t = 1 ∨ t = -1) (hv : ∀ i, v i ≠ 0)
    (hs : ∑ i, v i ^ 2 = 40) : IsDiag (extend (p := p) v t) := by
  have hsum : ∑ i, extend (p := p) v t i ^ 2 = (200 : ℤ)^2 := by
    rcases ht with rfl | rfl <;>
      rw [Fin.sum_univ_add] <;> simp [extend, hs, hp] <;> norm_num
  refine ⟨?_, ⟨200, hsum⟩, ?_⟩
  · intro i
    change Fin.append v (fun _ : Fin p => t) i ≠ 0
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hv j
    · simp; omega
  · have hd := Finset.gcd_dvd (f := extend (p := p) v t)
      (Finset.mem_univ (Fin.natAdd 10 (⟨0, by omega⟩ : Fin p)))
    have ht' : extend (p := p) v t (Fin.natAdd 10 (⟨0, by omega⟩ : Fin p)) = t := by
      exact Fin.append_right _ _ _
    rw [ht'] at hd
    have hu : IsUnit (Finset.univ.gcd (extend (p := p) v t)) := by
      apply isUnit_iff_dvd_one.mpr
      rcases ht with rfl | rfl <;> simpa using hd
    have hn := Finset.Int.finsetGcd_nonneg (s := Finset.univ) (f := extend (p := p) v t)
    rw [Int.isUnit_iff_abs_eq, abs_of_nonneg hn] at hu
    exact hu

private lemma extendMax (v : Fin 10 → ℤ) (t m : ℤ)
    (ht : |t| ≤ m) (hv : ∀ i, |v i| ≤ m) (ha : ∃ i, |v i| = m) :
    (∀ i, |extend (p := p) v t i| ≤ m) ∧ ∃ i, |extend (p := p) v t i| = m := by
  refine ⟨?_, ?_⟩
  · intro i
    change |Fin.append v (fun _ : Fin p => t) i| ≤ m
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hv j
    · simpa using ht
  · obtain ⟨i,hi⟩ := ha
    exact ⟨Fin.castAdd p i, by simpa [extend] using hi⟩

private lemma different {v w : Fin (10+p) → ℤ} {m k : ℤ}
    (hv : (∀ i, |v i| ≤ m) ∧ ∃ i, |v i| = m)
    (hw : (∀ i, |w i| ≤ k) ∧ ∃ i, |w i| = k)
    (hne : m ≠ k) : ¬ SegCongr v w := by
  rintro ⟨s,hs⟩
  obtain ⟨i,hi⟩ := hv.2
  obtain ⟨j,hj⟩ := hw.2
  have h1 := hw.1 (s.symm i)
  have h2 := hv.1 (s j)
  rw [hs, s.apply_symm_apply, hi] at h1
  rw [← hs, hj] at h2
  omega

private lemma lower (hp : p = 39960) {v : Fin (10+p) → ℤ} (h : IsDiag v) : 200 ≤ segLen v := by
  have he := energy h
  have hb : ((10+p : ℕ) : ℤ) ≤ ∑ i, v i ^ 2 := by
    calc
      ((10+p : ℕ) : ℤ) = ∑ _ : Fin (10+p), (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have hi := h.1 i
        rcases (show v i ≤ -1 ∨ 1 ≤ v i by omega) with hh | hh <;>
          nlinarith
  rw [he] at hb
  by_contra! hh
  have hz : (0 : ℤ) ≤ segLen v := by positivity
  have ht : (segLen v : ℤ) ≤ 199 := by exact_mod_cast (show segLen v ≤ 199 by omega)
  have hn : (↑(10+p : ℕ) : ℤ) = 39970 := by rw [hp]; norm_num
  rw [hn] at hb
  nlinarith

private lemma equal_of_energy {v w z : Fin (10+p) → ℤ}
    (hv : ∑ i, v i ^ 2 = 40000) (hw : ∑ i, w i ^ 2 = 40000)
    (hz : ∑ i, z i ^ 2 = 160000) (hc : ∀ i, v i + w i + z i = 0) :
    v = w := by
  have h : ∑ i, (v i - w i)^2 = 0 := by
    calc
      _ = ∑ i, (2*v i^2 + 2*w i^2 - z i^2) :=
        Finset.sum_congr rfl fun i _ => by nlinarith [hc i, congrArg (fun x : ℤ => x^2) (show z i = -(v i+w i) by linarith [hc i])]
      _ = 0 := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv, hw, hz]; norm_num
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j-w j))).mp h i (Finset.mem_univ i)
  nlinarith

private lemma triangleBound (hP : p = 39960) {v w z : Fin (10+p) → ℤ} (hv : IsDiag v) (hw : IsDiag w)
    (hz : IsDiag z) (hc : ∀ i, v i+w i+z i=0)
    (hvw : ¬ SegCongr v w) (hvz : ¬ SegCongr v z) (hwz : ¬ SegCongr w z) :
    ¬ segLen v + segLen w + segLen z ≤ 800 := by
  intro hp
  have lv := lower hP hv
  have lw := lower hP hw
  have lz := lower hP hz
  have ev := energy hv
  have ew := energy hw
  have ez := energy hz
  have short : ∀ (x y t : Fin (10+p) → ℤ), IsDiag x → IsDiag y → IsDiag t →
      (∀ i, x i+y i+t i=0) → ¬ SegCongr x y →
      segLen x+segLen y+segLen t≤800 → segLen t ≤ 399 := by
    intro x y t hx hy ht hcl hn htot
    have lx := lower hP hx
    have ly := lower hP hy
    by_contra! hh
    have ex : segLen x = 200 := by omega
    have ey : segLen y = 200 := by omega
    have et : segLen t = 400 := by omega
    have eq := equal_of_energy (by simpa [ex] using energy hx)
      (by simpa [ey] using energy hy) (by simpa [et] using energy ht) hcl
    apply hn
    subst y
    exact ⟨Equiv.refl _, fun i => rfl⟩
  have uz := short v w z hv hw hz hc hvw hp
  have uy := short v z w hv hz hw (fun i => by linarith [hc i]) hvz (by omega)
  have ux := short w z v hw hz hv (fun i => by linarith [hc i]) hwz (by omega)
  have hs : (6 * (↑(10+p : ℕ) : ℤ)) ≤ ∑ i, (v i^2+w i^2+z i^2) := by
    calc
      _ = ∑ _ : Fin (10+p), (6 : ℤ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have vv := hv.1 i
        have ww := hw.1 i
        have zz := hz.1 i
        have h := hc i
        have unitSq (x : ℤ) (hx : x ≠ 0) : 1 ≤ x^2 := by
          rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with h | h <;> nlinarith
        have h1 := unitSq _ vv
        have h2 := unitSq _ ww
        have h3 := unitSq _ zz
        have big : v i ≤ -2 ∨ 2 ≤ v i ∨ w i ≤ -2 ∨ 2 ≤ w i ∨ z i ≤ -2 ∨ 2 ≤ z i := by omega
        rcases big with h | h | h | h | h | h <;> nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ev, ew, ez] at hs
  have bound (l : ℕ) (hl : 200 ≤ l) (hu : l ≤ 399) :
      (l : ℤ)^2 ≤ 599*(l : ℤ)-79800 := by
    have h1 : (200 : ℤ) ≤ l := by exact_mod_cast hl
    have h2 : (l : ℤ) ≤ 399 := by exact_mod_cast hu
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hsum : (segLen v : ℤ)+segLen w+segLen z ≤ 800 := by exact_mod_cast hp
  have hn : (↑(10+p : ℕ) : ℤ) = 39970 := by rw [hP]; norm_num
  rw [hn] at hs
  linarith [bound _ lv ux, bound _ lw uy, bound _ lz uz]

private lemma contra (p : ℕ) (hP : p = 39960) (h : type_of% @OMA.S_oeis_a386251.main) : False := by
  have ha : IsDiag (a p) := extendDiag hP _ _ (Or.inl rfl) (by decide) (by decide)
  have hb : IsDiag (b p) := extendDiag hP _ _ (Or.inl rfl) (by decide) (by decide)
  have hc : IsDiag (c p) := extendDiag hP _ _ (Or.inr rfl) (by decide) (by decide)
  have hd : IsDiag (d p) := extendDiag hP _ _ (Or.inr rfl) (by decide) (by decide)
  have ma : (∀ i, |(a p) i| ≤ 5) ∧ ∃ i, |(a p) i| = 5 := extendMax _ _ _ (by decide) (by decide) (by decide)
  have mb : (∀ i, |(b p) i| ≤ 3) ∧ ∃ i, |(b p) i| = 3 := extendMax _ _ _ (by decide) (by decide) (by decide)
  have mc : (∀ i, |(c p) i| ≤ 4) ∧ ∃ i, |(c p) i| = 4 := extendMax _ _ _ (by decide) (by decide) (by decide)
  have md : (∀ i, |(d p) i| ≤ 2) ∧ ∃ i, |(d p) i| = 2 := extendMax _ _ _ (by decide) (by decide) (by decide)
  have closed : IsClosedWalk (10+p) [(a p),(b p),(c p),(d p)] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp [ha,hb,hc,hd]
    · simp [List.pairwise_cons, different ma mb (by decide), different ma mc (by decide),
        different ma md (by decide), different mb mc (by decide), different mb md (by decide), different mc md (by decide)]
    · funext i
      simp only [List.sum_cons, List.sum_nil, Pi.add_apply, Pi.zero_apply, add_zero]
      change (a p) i + ((b p) i + ((c p) i + (d p) i)) = 0
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [a,b,c,d,extend]; fin_cases j <;> decide
      · simp [a,b,c,d,extend]
  have lengths (v : Fin 10 → ℤ) (t : ℤ) (ht : t = 1 ∨ t = -1)
      (hs : ∑ i, (v i).natAbs ^ 2 = 40) : segLen (extend (p := p) v t) = 200 := by
    unfold segLen
    rw [Fin.sum_univ_add]
    rcases ht with rfl | rfl <;> simp [extend, hs, hP] <;> exact Nat.sqrt_eq' 200
  have la : segLen (a p) = 200 := lengths _ _ (Or.inl rfl) (by decide)
  have lb : segLen (b p) = 200 := lengths _ _ (Or.inl rfl) (by decide)
  have lc : segLen (c p) = 200 := lengths _ _ (Or.inr rfl) (by decide)
  have ld : segLen (d p) = 200 := lengths _ _ (Or.inr rfl) (by decide)
  obtain ⟨walk, hw, hl, hm⟩ := h (10+p) (by omega)
  have hmin := hm [(a p),(b p),(c p),(d p)] closed
  simp [totalLen, la,lb,lc,ld] at hmin
  obtain ⟨v,w,z,rfl⟩ : ∃ v w z, walk = [v,w,z] := by
    cases walk with
    | nil => simp at hl
    | cons v tail =>
      cases tail with
      | nil => simp at hl
      | cons w tail =>
        cases tail with
        | nil => simp at hl
        | cons z tail =>
          have ht : tail = [] := by simpa using hl
          subst tail
          exact ⟨v,w,z,rfl⟩
  obtain ⟨_,allowed,pair,sum⟩ := hw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at pair
  apply triangleBound hP (allowed v (by simp)) (allowed w (by simp)) (allowed z (by simp))
    (fun i => by simpa [List.sum_cons, add_assoc] using congrFun sum i)
    pair.1.1 pair.1.2 pair.2.1
  simpa [totalLen, add_assoc] using hmin

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386251.main) := by
  intro h
  exact contra 39960 rfl h
