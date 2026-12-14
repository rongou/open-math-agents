import OMAStatements.S_mo_226691

/-!
# Proof of `mo-226691`: $\mathrm{GL}_3$-Decomposition of $H^0(\mathbb{P}^2, S^a(S^2\Omega(1)) \otimes \mathcal{O}(d))$

Zero extra imports beyond `OMAStatements.S_mo_226691`.
-/

namespace OMA.P_mo_226691

open OMA.S_mo_226691

/-! ### Section 1: Part 1 — Exact $\mathrm{GL}_2$-Plethysm Character Identity -/

private lemma hom2_zero {R : Type*} [CommRing R] (u v : R) : hom2 0 u v = 1 := by
  simp [hom2]

private lemma hom2_succ_left {R : Type*} [CommRing R] (m : ℕ) (u v : R) :
    hom2 (m + 1) u v = u * hom2 m u v + v ^ (m + 1) := by
  unfold hom2
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

private lemma hom2_succ_right {R : Type*} [CommRing R] (m : ℕ) (u v : R) :
    hom2 (m + 1) u v = v * hom2 m u v + u ^ (m + 1) := by
  unfold hom2
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hsub : m + 1 - j = (m - j) + 1 := by omega
  rw [hsub, pow_succ]
  ring

private lemma hom3_zero {R : Type*} [CommRing R] (x y z : R) : hom3 0 x y z = 1 := by
  simp [hom3, hom2]

private lemma hom3_succ {R : Type*} [CommRing R] (m : ℕ) (x y z : R) :
    hom3 (m + 1) x y z = x * hom3 m x y z + hom2 (m + 1) y z := by
  unfold hom3
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

private lemma hom3_swap12 {R : Type*} [CommRing R] (m : ℕ) (x y z : R) :
    hom3 m x y z = hom3 m y x z := by
  induction m with
  | zero => simp [hom3_zero]
  | succ m ih =>
    rw [hom3_succ, hom3_succ, ih]
    have haux : ∀ k : ℕ, x * hom3 k y x z + hom2 (k + 1) y z = y * hom3 k y x z + hom2 (k + 1) x z := by
      intro k
      induction k with
      | zero =>
        simp only [hom3_zero, mul_one, hom2_succ_left, hom2_zero]
        ring
      | succ k ihk =>
        rw [hom3_succ, hom2_succ_left (k + 1) y z, hom2_succ_left (k + 1) x z]
        calc x * (y * hom3 k y x z + hom2 (k + 1) x z) + (y * hom2 (k + 1) y z + z ^ (k + 2))
            = y * (x * hom3 k y x z + hom2 (k + 1) y z) + x * hom2 (k + 1) x z + z ^ (k + 2) := by ring
          _ = y * (y * hom3 k y x z + hom2 (k + 1) x z) + x * hom2 (k + 1) x z + z ^ (k + 2) := by rw [ihk]
          _ = y * (y * hom3 k y x z + hom2 (k + 1) x z) + (x * hom2 (k + 1) x z + z ^ (k + 2)) := by ring
    exact haux m

private lemma hom2_even_odd_split {R : Type*} [CommRing R] (a : ℕ) (u v : R) :
    hom2 (a + 2) (u ^ 2) (v ^ 2) + (u * v) * hom2 (a + 1) (u ^ 2) (v ^ 2) =
      hom2 (2 * a + 4) u v := by
  induction a with
  | zero =>
    simp only [hom2_succ_left, hom2_zero, mul_zero, zero_add]
    ring
  | succ a ih =>
    have h2 : hom2 (2 * (a + 1) + 4) u v =
        u ^ 2 * hom2 (2 * a + 4) u v + u * v ^ (2 * a + 5) + v ^ (2 * a + 6) := by
      have h1 : 2 * (a + 1) + 4 = (2 * a + 5) + 1 := by omega
      rw [h1, hom2_succ_left (2 * a + 5), hom2_succ_left (2 * a + 4)]
      ring
    rw [h2, ← ih]
    have hl : hom2 (a + 1 + 2) (u ^ 2) (v ^ 2) =
        u ^ 2 * hom2 (a + 2) (u ^ 2) (v ^ 2) + (v ^ 2) ^ (a + 3) :=
      hom2_succ_left (a + 2) (u ^ 2) (v ^ 2)
    have hr : hom2 (a + 1 + 1) (u ^ 2) (v ^ 2) =
        u ^ 2 * hom2 (a + 1) (u ^ 2) (v ^ 2) + (v ^ 2) ^ (a + 2) :=
      hom2_succ_left (a + 1) (u ^ 2) (v ^ 2)
    rw [hl, hr]
    have hp1 : (v ^ 2) ^ (a + 2) = v ^ (2 * a + 4) := by rw [← pow_mul]; congr 1
    have hp2 : (v ^ 2) ^ (a + 3) = v ^ (2 * a + 6) := by rw [← pow_mul]; congr 1
    have hp3 : v ^ (2 * a + 5) = v * v ^ (2 * a + 4) := by rw [← pow_succ']
    rw [hp1, hp2, hp3]
    ring

private lemma part1_plethysm {R : Type*} [CommRing R] (a : ℕ) (u v : R) :
    hom3 a (u ^ 2) (u * v) (v ^ 2) =
      ∑ k ∈ Finset.range (a / 2 + 1), (u * v) ^ (2 * k) * hom2 (2 * a - 4 * k) u v := by
  have hrec : ∀ m : ℕ,
      hom3 (m + 2) (u ^ 2) (u * v) (v ^ 2) =
        (u * v) ^ 2 * hom3 m (u ^ 2) (u * v) (v ^ 2) + hom2 (2 * m + 4) u v := by
    intro m
    rw [hom3_swap12 (m + 2), hom3_succ (m + 1), hom3_succ m, ← hom3_swap12 m]
    rw [← hom2_even_odd_split m u v]
    ring
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 =>
      simp [hom3_zero, hom2_zero]
    | 1 =>
      simp only [Nat.reduceDiv, zero_add, Finset.sum_range_one, mul_zero, pow_zero, one_mul,
        Nat.sub_zero, hom3_succ, hom3_zero, hom2_succ_left, hom2_zero]
      ring
    | m + 2 =>
      rw [hrec m, ih m (by omega)]
      have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
      rw [hdiv, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have h1 : 2 * (k + 1) = 2 + 2 * k := by omega
      have h2 : 2 * (m + 2) - 4 * (k + 1) = 2 * m - 4 * k := by omega
      rw [h1, h2, pow_add, mul_assoc]

/-! ### Section 2: Part 2 — Concrete Euler Polarization & $\mathfrak{sl}_2$ Commutator -/

private noncomputable def oppPolar {K : Type*} [CommRing K] (F : MvPolynomial (Fin 6) K) :
    MvPolynomial (Fin 6) K :=
  MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.pderiv ⟨3, by omega⟩ F +
  MvPolynomial.X ⟨1, by omega⟩ * MvPolynomial.pderiv ⟨4, by omega⟩ F +
  MvPolynomial.X ⟨2, by omega⟩ * MvPolynomial.pderiv ⟨5, by omega⟩ F

private lemma eulerPolar_zero {K : Type*} [CommRing K] :
    eulerPolar (0 : MvPolynomial (Fin 6) K) = 0 := by
  simp [eulerPolar]

private lemma eulerPolar_add {K : Type*} [CommRing K] (F G : MvPolynomial (Fin 6) K) :
    eulerPolar (F + G) = eulerPolar F + eulerPolar G := by
  simp only [eulerPolar, map_add, mul_add]
  ring

private lemma eulerPolar_sub {K : Type*} [CommRing K] (F G : MvPolynomial (Fin 6) K) :
    eulerPolar (F - G) = eulerPolar F - eulerPolar G := by
  simp only [eulerPolar, map_sub, mul_sub]
  ring

private lemma eulerPolar_C_mul {K : Type*} [CommRing K] (c : K) (F : MvPolynomial (Fin 6) K) :
    eulerPolar (MvPolynomial.C c * F) = MvPolynomial.C c * eulerPolar F := by
  simp only [eulerPolar, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  ring

private lemma oppPolar_zero {K : Type*} [CommRing K] :
    oppPolar (0 : MvPolynomial (Fin 6) K) = 0 := by
  simp [oppPolar]

private lemma oppPolar_add {K : Type*} [CommRing K] (F G : MvPolynomial (Fin 6) K) :
    oppPolar (F + G) = oppPolar F + oppPolar G := by
  simp only [oppPolar, map_add, mul_add]
  ring

private lemma oppPolar_C_mul {K : Type*} [CommRing K] (c : K) (F : MvPolynomial (Fin 6) K) :
    oppPolar (MvPolynomial.C c * F) = MvPolynomial.C c * oppPolar F := by
  simp only [oppPolar, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  ring

private lemma pderiv_comm_fin6 {K : Type*} [CommRing K] (i j : Fin 6)
    (F : MvPolynomial (Fin 6) K) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j F) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
      MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · have hsub : m - Finsupp.single j 1 - Finsupp.single i 1 =
          m - Finsupp.single i 1 - Finsupp.single j 1 := by
        ext k
        simp only [Finsupp.tsub_apply]
        omega
      have hi : ((m - Finsupp.single j 1 : Fin 6 →₀ ℕ) i) = m i := by
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij]
      have hj : ((m - Finsupp.single i 1 : Fin 6 →₀ ℕ) j) = m j := by
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij)]
      rw [hsub, hi, hj]
      congr 1
      ring
  | add p q hp hq =>
    simp only [map_add, hp, hq]

private lemma isBihomog_zero {K : Type*} [CommRing K] (m r : ℕ) :
    IsBihomog m r (0 : MvPolynomial (Fin 6) K) := by
  intro e he
  simp at he

private lemma isBihomog_add {K : Type*} [CommRing K] {m r : ℕ}
    {F G : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) (hG : IsBihomog m r G) :
    IsBihomog m r (F + G) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · exact hF e h1
  · exact hG e h2

private lemma isBihomog_sub {K : Type*} [CommRing K] {m r : ℕ}
    {F G : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) (hG : IsBihomog m r G) :
    IsBihomog m r (F - G) := by
  intro e he
  rw [sub_eq_add_neg] at he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · exact hF e h1
  · rw [MvPolynomial.mem_support_iff] at h2
    apply hG e
    rw [MvPolynomial.mem_support_iff]
    intro h0
    have hadd : MvPolynomial.coeff e G + MvPolynomial.coeff e (-G) = 0 := by
      rw [← MvPolynomial.coeff_add, add_neg_cancel, MvPolynomial.coeff_zero]
    rw [h0, zero_add] at hadd
    exact h2 hadd

private lemma isBihomog_C_mul {K : Type*} [CommRing K] {m r : ℕ}
    (c : K) {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) :
    IsBihomog m r (MvPolynomial.C c * F) := by
  intro e he
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at he
  apply hF e
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (by rw [h0, mul_zero])

private lemma isBihomog_sum {K : Type*} [CommRing K] {ι : Type*} {m r : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin 6) K)
    (hAll : ∀ x ∈ s, IsBihomog m r (f x)) :
    IsBihomog m r (∑ x ∈ s, f x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isBihomog_zero m r
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact isBihomog_add (hAll a (Finset.mem_cons_self a s))
      (ih (fun x hx => hAll x (Finset.mem_cons_of_mem hx)))

private lemma isBihomog_X_pderiv_xy {K : Type*} [CommRing K] {m r : ℕ}
    (F : MvPolynomial (Fin 6) K) (hF : IsBihomog m r F) (hm : 1 ≤ m)
    (ix iy : Fin 6)
    (hix : ix = ⟨0, by omega⟩ ∨ ix = ⟨1, by omega⟩ ∨ ix = ⟨2, by omega⟩)
    (hiy : iy = ⟨3, by omega⟩ ∨ iy = ⟨4, by omega⟩ ∨ iy = ⟨5, by omega⟩) :
    IsBihomog (m - 1) (r + 1) (MvPolynomial.X iy * MvPolynomial.pderiv ix F) := by
  rw [F.as_sum, map_sum, Finset.mul_sum]
  apply isBihomog_sum
  intro e he
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  intro e' he'
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he'
  have hne_val : e' = Finsupp.single iy 1 + (e - Finsupp.single ix 1) := by
    by_contra hneq
    exact he' (if_neg (Ne.symm hneq))
  have he_ix : 0 < e ix := by
    by_contra h0
    have hz : e ix = 0 := by omega
    exact he' (by simp [hz])
  subst hne_val
  rcases hF e he with ⟨hx, hy⟩
  rcases hix with rfl | rfl | rfl <;> rcases hiy with rfl | rfl | rfl <;>
    (constructor <;> simp at hx hy he_ix ⊢ <;> omega)

private lemma isBihomog_X_pderiv_yx {K : Type*} [CommRing K] {m r : ℕ}
    (F : MvPolynomial (Fin 6) K) (hF : IsBihomog m r F) (hr : 1 ≤ r)
    (ix iy : Fin 6)
    (hix : ix = ⟨0, by omega⟩ ∨ ix = ⟨1, by omega⟩ ∨ ix = ⟨2, by omega⟩)
    (hiy : iy = ⟨3, by omega⟩ ∨ iy = ⟨4, by omega⟩ ∨ iy = ⟨5, by omega⟩) :
    IsBihomog (m + 1) (r - 1) (MvPolynomial.X ix * MvPolynomial.pderiv iy F) := by
  rw [F.as_sum, map_sum, Finset.mul_sum]
  apply isBihomog_sum
  intro e he
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  intro e' he'
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he'
  have hne_val : e' = Finsupp.single ix 1 + (e - Finsupp.single iy 1) := by
    by_contra hneq
    exact he' (if_neg (Ne.symm hneq))
  have he_iy : 0 < e iy := by
    by_contra h0
    have hz : e iy = 0 := by omega
    exact he' (by simp [hz])
  subst hne_val
  rcases hF e he with ⟨hx, hy⟩
  rcases hix with rfl | rfl | rfl <;> rcases hiy with rfl | rfl | rfl <;>
    (constructor <;> simp at hx hy he_iy ⊢ <;> omega)

private lemma isBihomog_eulerPolar {K : Type*} [CommRing K] {m r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) (hm : 1 ≤ m) :
    IsBihomog (m - 1) (r + 1) (eulerPolar F) := by
  unfold eulerPolar
  exact isBihomog_add
    (isBihomog_add
      (isBihomog_X_pderiv_xy F hF hm ⟨0, by omega⟩ ⟨3, by omega⟩ (Or.inl rfl) (Or.inl rfl))
      (isBihomog_X_pderiv_xy F hF hm ⟨1, by omega⟩ ⟨4, by omega⟩ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))))
    (isBihomog_X_pderiv_xy F hF hm ⟨2, by omega⟩ ⟨5, by omega⟩ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))

private lemma isBihomog_oppPolar {K : Type*} [CommRing K] {m r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) (hr : 1 ≤ r) :
    IsBihomog (m + 1) (r - 1) (oppPolar F) := by
  unfold oppPolar
  exact isBihomog_add
    (isBihomog_add
      (isBihomog_X_pderiv_yx F hF hr ⟨0, by omega⟩ ⟨3, by omega⟩ (Or.inl rfl) (Or.inl rfl))
      (isBihomog_X_pderiv_yx F hF hr ⟨1, by omega⟩ ⟨4, by omega⟩ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))))
    (isBihomog_X_pderiv_yx F hF hr ⟨2, by omega⟩ ⟨5, by omega⟩ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))

private lemma eulerPolar_eq_zero_of_zero {K : Type*} [CommRing K] {r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog 0 r F) :
    eulerPolar F = 0 := by
  have hp : ∀ ix : Fin 6,
      (ix = ⟨0, by omega⟩ ∨ ix = ⟨1, by omega⟩ ∨ ix = ⟨2, by omega⟩) →
      MvPolynomial.pderiv ix F = 0 := by
    intro ix hix
    rw [F.as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro e he
    rw [MvPolynomial.pderiv_monomial]
    have h0 : e ix = 0 := by
      have hx := (hF e he).1
      rcases hix with rfl | rfl | rfl <;> omega
    simp [h0]
  unfold eulerPolar
  rw [hp ⟨0, by omega⟩ (Or.inl rfl), hp ⟨1, by omega⟩ (Or.inr (Or.inl rfl)),
      hp ⟨2, by omega⟩ (Or.inr (Or.inr rfl))]
  simp

private lemma oppPolar_eq_zero_of_zero {K : Type*} [CommRing K] {m : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m 0 F) :
    oppPolar F = 0 := by
  have hp : ∀ iy : Fin 6,
      (iy = ⟨3, by omega⟩ ∨ iy = ⟨4, by omega⟩ ∨ iy = ⟨5, by omega⟩) →
      MvPolynomial.pderiv iy F = 0 := by
    intro iy hiy
    rw [F.as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro e he
    rw [MvPolynomial.pderiv_monomial]
    have h0 : e iy = 0 := by
      have hy := (hF e he).2
      rcases hiy with rfl | rfl | rfl <;> omega
    simp [h0]
  unfold oppPolar
  rw [hp ⟨3, by omega⟩ (Or.inl rfl), hp ⟨4, by omega⟩ (Or.inr (Or.inl rfl)),
      hp ⟨5, by omega⟩ (Or.inr (Or.inr rfl))]
  simp

private lemma isBihomog_eulerPolar_iter {K : Type*} [CommRing K] :
    ∀ (j m r : ℕ) {F : MvPolynomial (Fin 6) K},
      IsBihomog m r F → j ≤ m → IsBihomog (m - j) (r + j) (eulerPolar^[j] F)
  | 0, m, r, F, hF, _ => by simpa using hF
  | j + 1, m, r, F, hF, hj => by
    rw [Function.iterate_succ_apply']
    have h1 := isBihomog_eulerPolar_iter j m r hF (by omega)
    have h2 := isBihomog_eulerPolar h1 (by omega)
    have hm : m - j - 1 = m - (j + 1) := by omega
    have hr : r + j + 1 = r + (j + 1) := by omega
    rw [hm, hr] at h2
    exact h2

private lemma isBihomog_oppPolar_iter {K : Type*} [CommRing K] :
    ∀ (j m r : ℕ) {F : MvPolynomial (Fin 6) K},
      IsBihomog m r F → j ≤ r → IsBihomog (m + j) (r - j) (oppPolar^[j] F)
  | 0, m, r, F, hF, _ => by simpa using hF
  | j + 1, m, r, F, hF, hj => by
    rw [Function.iterate_succ_apply']
    have h1 := isBihomog_oppPolar_iter j m r hF (by omega)
    have h2 := isBihomog_oppPolar h1 (by omega)
    have hm : m + j + 1 = m + (j + 1) := by omega
    have hr : r - j - 1 = r - (j + 1) := by omega
    rw [hm, hr] at h2
    exact h2

private lemma eulerPolar_iter_zero {K : Type*} [CommRing K] {m r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) :
    eulerPolar^[m + 1] F = 0 := by
  rw [Function.iterate_succ_apply']
  have h1 := isBihomog_eulerPolar_iter m m r hF le_rfl
  rw [Nat.sub_self] at h1
  exact eulerPolar_eq_zero_of_zero h1

private lemma oppPolar_iter_zero {K : Type*} [CommRing K] {m r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) :
    oppPolar^[r + 1] F = 0 := by
  rw [Function.iterate_succ_apply']
  have h1 := isBihomog_oppPolar_iter r m r hF le_rfl
  rw [Nat.sub_self] at h1
  exact oppPolar_eq_zero_of_zero h1

private lemma x_euler_fin6 {K : Type*} [CommRing K] {m r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) :
    MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.pderiv ⟨0, by omega⟩ F +
    MvPolynomial.X ⟨1, by omega⟩ * MvPolynomial.pderiv ⟨1, by omega⟩ F +
    MvPolynomial.X ⟨2, by omega⟩ * MvPolynomial.pderiv ⟨2, by omega⟩ F =
      MvPolynomial.C (m : K) * F := by
  have hmon : ∀ (e : Fin 6 →₀ ℕ) (a : K) (i : Fin 6),
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial e a) =
        MvPolynomial.monomial e ((e i : K) * a) := by
    intro e a i
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    by_cases h0 : e i = 0
    · simp [h0]
    · have hadd : Finsupp.single i 1 + (e - Finsupp.single i 1) = e := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hji]
      rw [hadd]
      congr 1
      ring
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [hmon, hmon, hmon, ← map_add (MvPolynomial.monomial e), ← map_add (MvPolynomial.monomial e),
    MvPolynomial.C_mul_monomial]
  congr 1
  have hx := (hF e he).1
  have hcast : ((e ⟨0, by omega⟩ : K) + (e ⟨1, by omega⟩ : K) + (e ⟨2, by omega⟩ : K)) = (m : K) := by
    have h := congrArg (Nat.cast (R := K)) hx
    push_cast at h
    exact h
  rw [← hcast]
  ring

private lemma y_euler_fin6 {K : Type*} [CommRing K] {m r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) :
    MvPolynomial.X ⟨3, by omega⟩ * MvPolynomial.pderiv ⟨3, by omega⟩ F +
    MvPolynomial.X ⟨4, by omega⟩ * MvPolynomial.pderiv ⟨4, by omega⟩ F +
    MvPolynomial.X ⟨5, by omega⟩ * MvPolynomial.pderiv ⟨5, by omega⟩ F =
      MvPolynomial.C (r : K) * F := by
  have hmon : ∀ (e : Fin 6 →₀ ℕ) (a : K) (i : Fin 6),
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial e a) =
        MvPolynomial.monomial e ((e i : K) * a) := by
    intro e a i
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    by_cases h0 : e i = 0
    · simp [h0]
    · have hadd : Finsupp.single i 1 + (e - Finsupp.single i 1) = e := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hji]
      rw [hadd]
      congr 1
      ring
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [hmon, hmon, hmon, ← map_add (MvPolynomial.monomial e), ← map_add (MvPolynomial.monomial e),
    MvPolynomial.C_mul_monomial]
  congr 1
  have hy := (hF e he).2
  have hcast : ((e ⟨3, by omega⟩ : K) + (e ⟨4, by omega⟩ : K) + (e ⟨5, by omega⟩ : K)) = (r : K) := by
    have h := congrArg (Nat.cast (R := K)) hy
    push_cast at h
    exact h
  rw [← hcast]
  ring

private lemma sl2_commutator {K : Type*} [CommRing K] {m r : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsBihomog m r F) :
    eulerPolar (oppPolar F) - oppPolar (eulerPolar F) =
      MvPolynomial.C ((r : K) - (m : K)) * F := by
  have hcomm : eulerPolar (oppPolar F) - oppPolar (eulerPolar F) =
      (MvPolynomial.X ⟨3, by omega⟩ * MvPolynomial.pderiv ⟨3, by omega⟩ F +
       MvPolynomial.X ⟨4, by omega⟩ * MvPolynomial.pderiv ⟨4, by omega⟩ F +
       MvPolynomial.X ⟨5, by omega⟩ * MvPolynomial.pderiv ⟨5, by omega⟩ F) -
      (MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.pderiv ⟨0, by omega⟩ F +
       MvPolynomial.X ⟨1, by omega⟩ * MvPolynomial.pderiv ⟨1, by omega⟩ F +
       MvPolynomial.X ⟨2, by omega⟩ * MvPolynomial.pderiv ⟨2, by omega⟩ F) := by
    unfold eulerPolar oppPolar
    simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (⟨0, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨1, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨0, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨2, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨1, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨0, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨1, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨2, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨2, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨0, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨2, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨1, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨3, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨4, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨3, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨5, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨4, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨3, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨4, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨5, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨5, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨3, Nat.lt_of_sub_eq_succ rfl⟩),
      Pi.single_eq_of_ne (by decide : (⟨5, Nat.lt_of_sub_eq_succ rfl⟩ : Fin 6) ≠ ⟨4, Nat.lt_of_sub_eq_succ rfl⟩),
      one_mul, zero_mul, zero_add]
    rw [pderiv_comm_fin6 ⟨0, by omega⟩ ⟨3, by omega⟩,
        pderiv_comm_fin6 ⟨0, by omega⟩ ⟨4, by omega⟩,
        pderiv_comm_fin6 ⟨0, by omega⟩ ⟨5, by omega⟩,
        pderiv_comm_fin6 ⟨1, by omega⟩ ⟨3, by omega⟩,
        pderiv_comm_fin6 ⟨1, by omega⟩ ⟨4, by omega⟩,
        pderiv_comm_fin6 ⟨1, by omega⟩ ⟨5, by omega⟩,
        pderiv_comm_fin6 ⟨2, by omega⟩ ⟨3, by omega⟩,
        pderiv_comm_fin6 ⟨2, by omega⟩ ⟨4, by omega⟩,
        pderiv_comm_fin6 ⟨2, by omega⟩ ⟨5, by omega⟩]
    ring
  rw [hcomm, y_euler_fin6 hF, x_euler_fin6 hF, map_sub, sub_mul]

private lemma sl2_commutator_iter {K : Type*} [CommRing K] :
    ∀ (j m r : ℕ) {U : MvPolynomial (Fin 6) K},
      IsBihomog m r U →
      eulerPolar (oppPolar^[j + 1] U) - oppPolar^[j + 1] (eulerPolar U) =
        MvPolynomial.C (((j + 1 : ℕ) : K) * ((r : K) - (m : K) - (j : K))) * oppPolar^[j] U
  | 0, m, r, U, hU => by
    simp only [Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero,
      Nat.zero_add, Nat.cast_one, one_mul]
    exact sl2_commutator hU
  | j + 1, m, r, U, hU => by
    by_cases hjr : j + 1 ≤ r
    · have hU' : IsBihomog (m + (j + 1)) (r - (j + 1)) (oppPolar^[j + 1] U) :=
        isBihomog_oppPolar_iter (j + 1) m r hU hjr
      have h1 := sl2_commutator hU'
      have h2 := sl2_commutator_iter j m r hU
      have h3 : oppPolar (eulerPolar (oppPolar^[j + 1] U) - oppPolar^[j + 1] (eulerPolar U)) =
          oppPolar (MvPolynomial.C (((j + 1 : ℕ) : K) * ((r : K) - (m : K) - (j : K))) * oppPolar^[j] U) :=
        congrArg oppPolar h2
      have hsub : oppPolar (eulerPolar (oppPolar^[j + 1] U)) - oppPolar (oppPolar^[j + 1] (eulerPolar U)) =
          MvPolynomial.C (((j + 1 : ℕ) : K) * ((r : K) - (m : K) - (j : K))) * oppPolar (oppPolar^[j] U) := by
        rw [← oppPolar_C_mul, ← h3]
        have hlin : ∀ A B : MvPolynomial (Fin 6) K, oppPolar (A - B) = oppPolar A - oppPolar B := by
          intro A B; simp only [oppPolar, map_sub, mul_sub]; ring
        exact (hlin _ _).symm
      rw [Function.iterate_succ_apply' oppPolar (j + 1) U,
          Function.iterate_succ_apply' oppPolar (j + 1) (eulerPolar U)]
      have hcast_sub : ((r - (j + 1) : ℕ) : K) = (r : K) - ((j + 1 : ℕ) : K) := by
        exact_mod_cast Nat.cast_sub hjr
      rw [hcast_sub] at h1
      calc eulerPolar (oppPolar (oppPolar^[j + 1] U)) - oppPolar (oppPolar^[j + 1] (eulerPolar U))
          = (eulerPolar (oppPolar (oppPolar^[j + 1] U)) - oppPolar (eulerPolar (oppPolar^[j + 1] U))) +
            (oppPolar (eulerPolar (oppPolar^[j + 1] U)) - oppPolar (oppPolar^[j + 1] (eulerPolar U))) := by ring
        _ = MvPolynomial.C (((r : K) - ((j + 1 : ℕ) : K)) - ((m + (j + 1) : ℕ) : K)) * oppPolar^[j + 1] U +
            MvPolynomial.C (((j + 1 : ℕ) : K) * ((r : K) - (m : K) - (j : K))) * oppPolar^[j + 1] U := by
              rw [h1, hsub, ← Function.iterate_succ_apply' oppPolar j U]
        _ = MvPolynomial.C (((j + 1 + 1 : ℕ) : K) * ((r : K) - (m : K) - ((j + 1 : ℕ) : K))) * oppPolar^[j + 1] U := by
              rw [← add_mul, ← map_add]
              congr 2
              push_cast
              ring
    · have hzero1 : oppPolar^[j + 1] U = 0 := by
        have hlt : r + 1 ≤ j + 1 := by omega
        have hsplit : j + 1 = (j + 1 - (r + 1)) + (r + 1) := by omega
        rw [hsplit, Function.iterate_add_apply, oppPolar_iter_zero hU]
        clear hsplit hlt hjr hU
        induction (j + 1 - (r + 1)) with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht, oppPolar_zero]
      have hzero2 : oppPolar^[j + 2] U = 0 := by
        rw [Function.iterate_succ_apply', hzero1, oppPolar_zero]
      have hzero3 : oppPolar^[j + 2] (eulerPolar U) = 0 := by
        by_cases hm : 1 ≤ m
        · have heU : IsBihomog (m - 1) (r + 1) (eulerPolar U) := isBihomog_eulerPolar hU hm
          have hlt : (r + 1) + 1 ≤ j + 2 := by omega
          have hsplit : j + 2 = (j + 2 - (r + 2)) + (r + 2) := by omega
          rw [hsplit, Function.iterate_add_apply, oppPolar_iter_zero heU]
          clear hsplit hlt heU hjr hU hm hzero1 hzero2
          induction (j + 2 - (r + 2)) with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, oppPolar_zero]
        · have hm0 : m = 0 := by omega
          subst hm0
          rw [eulerPolar_eq_zero_of_zero hU]
          clear hjr hU hm hzero1 hzero2
          induction (j + 2) with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, oppPolar_zero]
      rw [hzero1, hzero2, hzero3, eulerPolar_zero, sub_self, mul_zero]

private lemma eulerPolar_injective_of_lt {K : Type*} [Field K] [CharZero K]
    {m r : ℕ} (hlt : r < m) {F : MvPolynomial (Fin 6) K}
    (hF : IsBihomog m r F) (hker : eulerPolar F = 0) : F = 0 := by
  have hback : ∀ d : ℕ, d ≤ r + 1 → oppPolar^[r + 1 - d] F = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      exact oppPolar_iter_zero hF
    | succ d ih =>
      intro hd
      have hstep := ih (by omega)
      have hj : r + 1 - d = (r - d) + 1 := by omega
      have hcomm := sl2_commutator_iter (r - d) m r hF
      rw [hker] at hcomm
      have hz : oppPolar^[r - d + 1] (0 : MvPolynomial (Fin 6) K) = 0 := by
        clear hcomm hstep hj ih hd hker hF hlt
        induction (r - d + 1) with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht, oppPolar_zero]
      rw [← hj, hstep, eulerPolar_zero, hj, hz, sub_self] at hcomm
      have hcoeff_ne : (((r - d + 1 : ℕ) : K) * ((r : K) - (m : K) - ((r - d : ℕ) : K))) ≠ 0 := by
        apply mul_ne_zero
        · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        · have hne_int : (r : ℤ) - (m : ℤ) - ((r - d : ℕ) : ℤ) ≠ 0 := by omega
          have hne_K : (((r : ℤ) - (m : ℤ) - ((r - d : ℕ) : ℤ) : ℤ) : K) ≠ 0 :=
            (Int.cast_ne_zero (α := K)).mpr hne_int
          push_cast at hne_K
          exact hne_K
      have hmul0 : MvPolynomial.C ((((r - d + 1 : ℕ) : K) * ((r : K) - (m : K) - ((r - d : ℕ) : K)))⁻¹) *
          (MvPolynomial.C (((r - d + 1 : ℕ) : K) * ((r : K) - (m : K) - ((r - d : ℕ) : K))) *
            oppPolar^[r - d] F) = 0 := by
        rw [← hcomm, mul_zero]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoeff_ne, map_one, one_mul] at hmul0
      have heq : r + 1 - (d + 1) = r - d := by omega
      rw [heq]
      exact hmul0
  have h0 := hback (r + 1) le_rfl
  simpa using h0

private lemma eulerPolar_surjective_of_le {K : Type*} [Field K] [CharZero K]
    {m r : ℕ} (hm : 1 ≤ m) (hle : m ≤ r) {G : MvPolynomial (Fin 6) K}
    (hG : IsBihomog (m - 1) (r + 1) G) :
    ∃ F : MvPolynomial (Fin 6) K, IsBihomog m r F ∧ eulerPolar F = G := by
  let a := m - 1
  let b := r + 1
  have hab : a < b := by omega
  have ha1 : a + 1 = m := by omega
  have hb1 : b - 1 = r := by omega
  have hG' : IsBihomog a b G := hG
  have hback : ∀ d : ℕ, d ≤ a + 1 →
      ∃ F : MvPolynomial (Fin 6) K,
        IsBihomog m r F ∧ eulerPolar F = oppPolar^[a + 1 - d] (eulerPolar^[a + 1 - d] G) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨0, isBihomog_zero m r, ?_⟩
      rw [Nat.sub_zero, eulerPolar_iter_zero hG', eulerPolar_zero]
      clear hG' hG hab ha1 hb1 hle hm
      induction (a + 1) with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply', ← iht, oppPolar_zero]
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨H, hH_bi, hH_eq⟩
      let j := a - d
      have hj1 : a + 1 - d = j + 1 := by omega
      have hj0 : a + 1 - (d + 1) = j := by omega
      rw [hj1] at hH_eq
      have hU_bi : IsBihomog (a - j) (b + j) (eulerPolar^[j] G) :=
        isBihomog_eulerPolar_iter j a b hG' (by omega)
      have hcomm := sl2_commutator_iter j (a - j) (b + j) hU_bi
      rw [← Function.iterate_succ_apply' eulerPolar j G, ← hH_eq] at hcomm
      have hnuU_bi : IsBihomog m r (oppPolar^[j + 1] (eulerPolar^[j] G)) := by
        have h1 := isBihomog_oppPolar_iter (j + 1) (a - j) (b + j) hU_bi (by omega)
        have h1a : a - j + (j + 1) = m := by omega
        have h1b : b + j - (j + 1) = r := by omega
        rw [h1a, h1b] at h1
        exact h1
      let coeff : K := ((j + 1 : ℕ) : K) * (((b + j : ℕ) : K) - ((a - j : ℕ) : K) - (j : K))
      have hcoeff_pos : ((j + 1) * (b - a + j) : ℕ) ≠ 0 := by
        have h1 : 0 < j + 1 := Nat.succ_pos j
        have h2 : 0 < b - a + j := by omega
        exact Nat.ne_of_gt (Nat.mul_pos h1 h2)
      have hcoeff_eq : coeff = (((j + 1) * (b - a + j) : ℕ) : K) := by
        dsimp only [coeff]
        have hba : ((b - a + j : ℕ) : K) = ((b + j : ℕ) : K) - ((a - j : ℕ) : K) - (j : K) := by
          have hnat : (b - a + j) + (a - j) + j = b + j := by omega
          have hcast : ((b - a + j : ℕ) : K) + ((a - j : ℕ) : K) + (j : K) = ((b + j : ℕ) : K) := by
            exact_mod_cast hnat
          rw [← hcast]
          ring
        rw [Nat.cast_mul, hba]
      have hcoeff_ne : coeff ≠ 0 := by
        rw [hcoeff_eq]
        exact Nat.cast_ne_zero.mpr hcoeff_pos
      refine ⟨MvPolynomial.C coeff⁻¹ * (oppPolar^[j + 1] (eulerPolar^[j] G) - H),
        isBihomog_C_mul coeff⁻¹ (isBihomog_sub hnuU_bi hH_bi), ?_⟩
      rw [eulerPolar_C_mul, eulerPolar_sub, hcomm, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hcoeff_ne, map_one, one_mul, hj0]
  rcases hback (a + 1) le_rfl with ⟨F, hF_bi, hF_eq⟩
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hF_eq
  exact ⟨F, hF_bi, hF_eq⟩

/-! ### Section 3: Part 3 — Weyl Bialternant / Jacobi–Trudi Identity -/

private lemma sub_mul_hom2 {R : Type*} [CommRing R] (k : ℕ) (u v : R) :
    (u - v) * hom2 k u v = u ^ (k + 1) - v ^ (k + 1) := by
  induction k with
  | zero =>
    simp [hom2_zero]
  | succ k ih =>
    rw [hom2_succ_left]
    calc (u - v) * (u * hom2 k u v + v ^ (k + 1))
        = u * ((u - v) * hom2 k u v) + (u - v) * v ^ (k + 1) := by ring
      _ = u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1) := by rw [ih]
      _ = u ^ (k + 2) - v ^ (k + 2) := by ring

private lemma factor_hom3 {R : Type*} [CommRing R] (k : ℕ) (t₁ t₂ t₃ : R) :
    (t₁ - t₂) * (t₁ - t₃) * hom3 k t₁ t₂ t₃ =
      t₁ ^ (k + 2) - t₁ * hom2 (k + 1) t₂ t₃ + t₂ * t₃ * hom2 k t₂ t₃ := by
  induction k with
  | zero =>
    simp only [hom3_zero, hom2_succ_left, hom2_zero, mul_one]
    ring
  | succ k ih =>
    rw [hom3_succ]
    calc (t₁ - t₂) * (t₁ - t₃) * (t₁ * hom3 k t₁ t₂ t₃ + hom2 (k + 1) t₂ t₃)
        = t₁ * ((t₁ - t₂) * (t₁ - t₃) * hom3 k t₁ t₂ t₃) +
            (t₁ - t₂) * (t₁ - t₃) * hom2 (k + 1) t₂ t₃ := by ring
      _ = t₁ * (t₁ ^ (k + 2) - t₁ * hom2 (k + 1) t₂ t₃ + t₂ * t₃ * hom2 k t₂ t₃) +
            (t₁ - t₂) * (t₁ - t₃) * hom2 (k + 1) t₂ t₃ := by rw [ih]
      _ = t₁ ^ (k + 3) - t₁ * ((t₂ + t₃) * hom2 (k + 1) t₂ t₃ - t₂ * t₃ * hom2 k t₂ t₃) +
            t₂ * t₃ * hom2 (k + 1) t₂ t₃ := by ring
      _ = t₁ ^ (k + 3) - t₁ * hom2 (k + 2) t₂ t₃ + t₂ * t₃ * hom2 (k + 1) t₂ t₃ := by
            have hrec : (t₂ + t₃) * hom2 (k + 1) t₂ t₃ - t₂ * t₃ * hom2 k t₂ t₃ =
                hom2 (k + 2) t₂ t₃ := by
              rw [hom2_succ_left (k + 1) t₂ t₃, hom2_succ_left k t₂ t₃]
              ring
            rw [hrec]

private lemma vandermonde_hom3 {R : Type*} [CommRing R] (k : ℕ) (t₁ t₂ t₃ : R) :
    vandermonde3 t₁ t₂ t₃ * hom3 k t₁ t₂ t₃ = weylAlt3 k 0 0 t₁ t₂ t₃ := by
  unfold vandermonde3 weylAlt3
  calc (t₁ - t₂) * (t₁ - t₃) * (t₂ - t₃) * hom3 k t₁ t₂ t₃
      = (t₂ - t₃) * ((t₁ - t₂) * (t₁ - t₃) * hom3 k t₁ t₂ t₃) := by ring
    _ = (t₂ - t₃) * (t₁ ^ (k + 2) - t₁ * hom2 (k + 1) t₂ t₃ + t₂ * t₃ * hom2 k t₂ t₃) := by
          rw [factor_hom3]
    _ = t₁ ^ (k + 2) * (t₂ - t₃) - t₁ * ((t₂ - t₃) * hom2 (k + 1) t₂ t₃) +
          t₂ * t₃ * ((t₂ - t₃) * hom2 k t₂ t₃) := by ring
    _ = t₁ ^ (k + 2) * (t₂ - t₃) - t₁ * (t₂ ^ (k + 2) - t₃ ^ (k + 2)) +
          t₂ * t₃ * (t₂ ^ (k + 1) - t₃ ^ (k + 1)) := by
          rw [sub_mul_hom2 (k + 1), sub_mul_hom2 k]
    _ = t₁ ^ (k + 2) * (t₂ ^ 1 * t₃ ^ 0 - t₃ ^ 1 * t₂ ^ 0) -
          t₂ ^ (k + 2) * (t₁ ^ 1 * t₃ ^ 0 - t₃ ^ 1 * t₁ ^ 0) +
          t₃ ^ (k + 2) * (t₁ ^ 1 * t₂ ^ 0 - t₂ ^ 1 * t₁ ^ 0) := by ring

private lemma part3_weyl_bialternant {R : Type*} [CommRing R]
    (m r : ℕ) (hmr : m ≤ r) (t₁ t₂ t₃ : R) :
    vandermonde3 t₁ t₂ t₃ * eulerKerChar m r t₁ t₂ t₃ = weylAlt3 r m 0 t₁ t₂ t₃ := by
  unfold eulerKerChar
  have hnot : ¬ (r < m) := by omega
  simp only [hnot, ↓reduceIte]
  cases m with
  | zero =>
    exact vandermonde_hom3 r t₁ t₂ t₃
  | succ m' =>
    dsimp only
    have hdiff : hom3 r t₁ t₂ t₃ * hom3 (m' + 1) t₁ t₂ t₃ -
        hom3 (r + 1) t₁ t₂ t₃ * hom3 m' t₁ t₂ t₃ =
        hom3 r t₁ t₂ t₃ * hom2 (m' + 1) t₂ t₃ - hom3 m' t₁ t₂ t₃ * hom2 (r + 1) t₂ t₃ := by
      rw [hom3_succ m', hom3_succ r]
      ring
    rw [hdiff]
    unfold vandermonde3 weylAlt3
    have h1 := factor_hom3 r t₁ t₂ t₃
    have h2 := factor_hom3 m' t₁ t₂ t₃
    have h3 : hom2 r t₂ t₃ * hom2 (m' + 1) t₂ t₃ - hom2 m' t₂ t₃ * hom2 (r + 1) t₂ t₃ =
        hom2 r t₂ t₃ * t₃ ^ (m' + 1) - hom2 m' t₂ t₃ * t₃ ^ (r + 1) := by
      rw [hom2_succ_left m', hom2_succ_left r]
      ring
    calc (t₁ - t₂) * (t₁ - t₃) * (t₂ - t₃) *
          (hom3 r t₁ t₂ t₃ * hom2 (m' + 1) t₂ t₃ - hom3 m' t₁ t₂ t₃ * hom2 (r + 1) t₂ t₃)
        = (t₂ - t₃) * (((t₁ - t₂) * (t₁ - t₃) * hom3 r t₁ t₂ t₃) * hom2 (m' + 1) t₂ t₃ -
            ((t₁ - t₂) * (t₁ - t₃) * hom3 m' t₁ t₂ t₃) * hom2 (r + 1) t₂ t₃) := by ring
      _ = (t₂ - t₃) * ((t₁ ^ (r + 2) - t₁ * hom2 (r + 1) t₂ t₃ + t₂ * t₃ * hom2 r t₂ t₃) *
            hom2 (m' + 1) t₂ t₃ -
            (t₁ ^ (m' + 2) - t₁ * hom2 (m' + 1) t₂ t₃ + t₂ * t₃ * hom2 m' t₂ t₃) *
            hom2 (r + 1) t₂ t₃) := by rw [h1, h2]
      _ = t₁ ^ (r + 2) * ((t₂ - t₃) * hom2 (m' + 1) t₂ t₃) -
          t₁ ^ (m' + 2) * ((t₂ - t₃) * hom2 (r + 1) t₂ t₃) +
          t₂ * t₃ * ((t₂ - t₃) * (hom2 r t₂ t₃ * hom2 (m' + 1) t₂ t₃ -
            hom2 m' t₂ t₃ * hom2 (r + 1) t₂ t₃)) := by ring
      _ = t₁ ^ (r + 2) * (t₂ ^ (m' + 2) - t₃ ^ (m' + 2)) -
          t₁ ^ (m' + 2) * (t₂ ^ (r + 2) - t₃ ^ (r + 2)) +
          t₂ * t₃ * (((t₂ - t₃) * hom2 r t₂ t₃) * t₃ ^ (m' + 1) -
            ((t₂ - t₃) * hom2 m' t₂ t₃) * t₃ ^ (r + 1)) := by
            rw [sub_mul_hom2 (m' + 1), sub_mul_hom2 (r + 1), h3]
            ring
      _ = t₁ ^ (r + 2) * (t₂ ^ (m' + 2) - t₃ ^ (m' + 2)) -
          t₁ ^ (m' + 2) * (t₂ ^ (r + 2) - t₃ ^ (r + 2)) +
          t₂ * t₃ * ((t₂ ^ (r + 1) - t₃ ^ (r + 1)) * t₃ ^ (m' + 1) -
            (t₂ ^ (m' + 1) - t₃ ^ (m' + 1)) * t₃ ^ (r + 1)) := by
            rw [sub_mul_hom2 r, sub_mul_hom2 m']
      _ = t₁ ^ (r + 2) * (t₂ ^ (m' + 1 + 1) * t₃ ^ 0 - t₃ ^ (m' + 1 + 1) * t₂ ^ 0) -
          t₂ ^ (r + 2) * (t₁ ^ (m' + 1 + 1) * t₃ ^ 0 - t₃ ^ (m' + 1 + 1) * t₁ ^ 0) +
          t₃ ^ (r + 2) * (t₁ ^ (m' + 1 + 1) * t₂ ^ 0 - t₂ ^ (m' + 1 + 1) * t₁ ^ 0) := by
            ring

/-! ### Section 4: Part 4 — Master Character Decomposition, Weyl Dimension & Benchmark -/

private lemma weylAlt3_shift {R : Type*} [CommRing R]
    (p₁ p₂ p₃ c : ℕ) (t₁ t₂ t₃ : R) :
    (t₁ * t₂ * t₃) ^ c * weylAlt3 p₁ p₂ p₃ t₁ t₂ t₃ =
      weylAlt3 (p₁ + c) (p₂ + c) (p₃ + c) t₁ t₂ t₃ := by
  unfold weylAlt3
  simp only [mul_pow]
  have h1 : p₁ + c + 2 = (p₁ + 2) + c := by omega
  have h2 : p₂ + c + 1 = (p₂ + 1) + c := by omega
  rw [h1, h2, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

private lemma part4_master_char {R : Type*} [CommRing R] (a d : ℕ) (t₁ t₂ t₃ : R) :
    vandermonde3 t₁ t₂ t₃ * h0PlethysmChar a d t₁ t₂ t₃ =
      ∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
        weylAlt3 d (2 * a - 2 * k) (2 * k) t₁ t₂ t₃ := by
  unfold h0PlethysmChar
  rw [Finset.mul_sum]
  have hsub : (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d) ⊆
      (Finset.range (a / 2 + 1)).filter (fun k => 2 * k ≤ d) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1, by omega⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hle : 2 * a - 4 * k ≤ d - 2 * k := by omega
    calc vandermonde3 t₁ t₂ t₃ * ((t₁ * t₂ * t₃) ^ (2 * k) *
            eulerKerChar (2 * a - 4 * k) (d - 2 * k) t₁ t₂ t₃)
        = (t₁ * t₂ * t₃) ^ (2 * k) *
            (vandermonde3 t₁ t₂ t₃ * eulerKerChar (2 * a - 4 * k) (d - 2 * k) t₁ t₂ t₃) := by ring
      _ = (t₁ * t₂ * t₃) ^ (2 * k) * weylAlt3 (d - 2 * k) (2 * a - 4 * k) 0 t₁ t₂ t₃ := by
            rw [part3_weyl_bialternant (2 * a - 4 * k) (d - 2 * k) hle]
      _ = weylAlt3 (d - 2 * k + 2 * k) (2 * a - 4 * k + 2 * k) (0 + 2 * k) t₁ t₂ t₃ := by
            rw [weylAlt3_shift]
      _ = weylAlt3 d (2 * a - 2 * k) (2 * k) t₁ t₂ t₃ := by
            have hd1 : d - 2 * k + 2 * k = d := by omega
            have hd2 : 2 * a - 4 * k + 2 * k = 2 * a - 2 * k := by omega
            rw [hd1, hd2, zero_add]
  · intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have hlt : d - 2 * k < 2 * a - 4 * k := by omega
    unfold eulerKerChar
    simp [hlt]

private lemma hom2_ones (m : ℕ) : hom2 m (1 : ℤ) 1 = (m : ℤ) + 1 := by
  induction m with
  | zero => simp [hom2_zero]
  | succ m ih =>
    rw [hom2_succ_left, ih]
    push_cast
    ring

private lemma two_mul_hom3_ones (m : ℕ) :
    2 * hom3 m (1 : ℤ) 1 1 = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  induction m with
  | zero => simp [hom3_zero]
  | succ m ih =>
    rw [hom3_succ, one_mul, mul_add, ih, hom2_ones]
    push_cast
    ring

private lemma eulerKerChar_ones {m r : ℕ} (hmr : m ≤ r) :
    eulerKerChar m r (1 : ℤ) 1 1 = (weylDim3 r m 0 : ℤ) := by
  have heven : 2 ∣ (r - m + 1) * (m + 1) * (r + 2) := by
    have hpar : (r - m + 1) % 2 = 0 ∨ (m + 1) % 2 = 0 ∨ (r + 2) % 2 = 0 := by omega
    rcases hpar with h1 | h2 | h3
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  have h2dim : 2 * (weylDim3 r m 0 : ℤ) =
      (((r - m + 1) * (m + 1) * (r + 2) : ℕ) : ℤ) := by
    unfold weylDim3
    simp only [Nat.sub_zero]
    exact_mod_cast Nat.mul_div_cancel' heven
  have h2lhs : 2 * eulerKerChar m r (1 : ℤ) 1 1 =
      (((r - m + 1) * (m + 1) * (r + 2) : ℕ) : ℤ) := by
    unfold eulerKerChar
    have hnot : ¬ (r < m) := by omega
    simp only [hnot, ↓reduceIte]
    cases m with
    | zero =>
      dsimp only
      simp only [Nat.sub_zero]
      rw [two_mul_hom3_ones]
      push_cast
      ring
    | succ m' =>
      dsimp only
      have h4 : 4 * (hom3 r (1 : ℤ) 1 1 * hom3 (m' + 1) (1 : ℤ) 1 1 -
            hom3 (r + 1) (1 : ℤ) 1 1 * hom3 m' (1 : ℤ) 1 1) =
          (2 * hom3 r (1 : ℤ) 1 1) * (2 * hom3 (m' + 1) (1 : ℤ) 1 1) -
          (2 * hom3 (r + 1) (1 : ℤ) 1 1) * (2 * hom3 m' (1 : ℤ) 1 1) := by ring
      rw [two_mul_hom3_ones r, two_mul_hom3_ones (m' + 1),
          two_mul_hom3_ones (r + 1), two_mul_hom3_ones m'] at h4
      have hsub : ((r - (m' + 1) : ℕ) : ℤ) = (r : ℤ) - ((m' + 1 : ℕ) : ℤ) :=
        Nat.cast_sub hmr
      have h4' : 4 * (hom3 r (1 : ℤ) 1 1 * hom3 (m' + 1) (1 : ℤ) 1 1 -
            hom3 (r + 1) (1 : ℤ) 1 1 * hom3 m' (1 : ℤ) 1 1) =
          2 * (((r - (m' + 1) + 1) * (m' + 1 + 1) * (r + 2) : ℕ) : ℤ) := by
        rw [h4]
        push_cast
        rw [hsub]
        push_cast
        ring
      omega
  omega

private lemma part4_master_dim (a d : ℕ) :
    h0PlethysmChar a d (1 : ℤ) 1 1 =
      ↑(∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
          weylDim3 d (2 * a - 2 * k) (2 * k)) := by
  unfold h0PlethysmChar
  push_cast
  have hsub : (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d) ⊆
      (Finset.range (a / 2 + 1)).filter (fun k => 2 * k ≤ d) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1, by omega⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hle : 2 * a - 4 * k ≤ d - 2 * k := by omega
    simp only [one_pow, one_mul]
    rw [eulerKerChar_ones hle]
    unfold weylDim3
    have h1 : d - 2 * k - (2 * a - 4 * k) = d - (2 * a - 2 * k) := by omega
    have h2 : 2 * a - 4 * k - 0 = 2 * a - 2 * k - 2 * k := by omega
    have h3 : d - 2 * k - 0 = d - 2 * k := by omega
    rw [h1, h2, h3]
  · intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have hlt : d - 2 * k < 2 * a - 4 * k := by omega
    unfold eulerKerChar
    simp [hlt]

private lemma part4_benchmark_char {R : Type*} [CommRing R] (t₁ t₂ t₃ : R) :
    vandermonde3 t₁ t₂ t₃ * h0PlethysmChar 1 4 t₁ t₂ t₃ = weylAlt3 4 2 0 t₁ t₂ t₃ := by
  rw [part4_master_char 1 4 t₁ t₂ t₃]
  have hfilt : (Finset.range (1 / 2 + 1)).filter (fun k => 2 * 1 - 2 * k ≤ 4) = {0} := by
    decide
  rw [hfilt, Finset.sum_singleton]

private lemma part4_benchmark_dim : h0PlethysmChar 1 4 (1 : ℤ) 1 1 = 27 := by
  rw [part4_master_dim 1 4]
  decide

end OMA.P_mo_226691

theorem OMA.solution : type_of% @OMA.S_mo_226691.main :=
  ⟨fun a u v => OMA.P_mo_226691.part1_plethysm a u v,
   fun _ _ =>
     ⟨fun _ hF hm => OMA.P_mo_226691.isBihomog_eulerPolar hF hm,
      fun hlt _ hF hker => OMA.P_mo_226691.eulerPolar_injective_of_lt hlt hF hker,
      fun hm hle _ hG => OMA.P_mo_226691.eulerPolar_surjective_of_le hm hle hG⟩,
   fun m r hmr t₁ t₂ t₃ => OMA.P_mo_226691.part3_weyl_bialternant m r hmr t₁ t₂ t₃,
   fun a d t₁ t₂ t₃ => OMA.P_mo_226691.part4_master_char a d t₁ t₂ t₃,
   fun a d => OMA.P_mo_226691.part4_master_dim a d,
   fun t₁ t₂ t₃ => OMA.P_mo_226691.part4_benchmark_char t₁ t₂ t₃,
   OMA.P_mo_226691.part4_benchmark_dim⟩
