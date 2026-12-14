import OMAStatements.S_mo_272457

open OMA.S_mo_272457
open scoped BigOperators

lemma mo272457_interp
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hc : L (fun _ => 1) = 0) (hi : L (fun x => x) = 0)
    (hh : ∀ t, 0 ≤ L (fun x => max (x - t) 0))
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f)
    (b : ℝ) (hb : 0 < b) (s : Finset ℝ) :
    (∀ x ∈ s, b < x) →
    ∃ (g : ℝ → ℝ) (m d : ℝ),
      0 ≤ L g ∧ 0 < m ∧ (m = b ∨ m ∈ s) ∧ (∀ x ∈ s, x ≤ m) ∧
      g 0 = f 0 ∧ g b = f b ∧ (∀ x ∈ s, g x = f x) ∧
      (∀ x, m ≤ x → g x = f m + d * (x - m)) ∧
      (∀ x, m < x → d ≤ (f x - f m) / (x - m)) := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
    intro _
    let d := (f b - f 0) / b
    let g : ℝ → ℝ := fun x => f 0 + d * x
    have hg : L g = 0 := by
      have h : g = f 0 • (fun _ : ℝ => (1 : ℝ)) + d • (fun x : ℝ => x) := by
        funext x
        simp [g]
      rw [h, map_add, map_smul, map_smul, hc, hi]
      simp
    have hdb : d * b = f b - f 0 := div_mul_cancel₀ _ hb.ne'
    refine ⟨g, b, d, hg.ge, hb, Or.inl rfl, by simp, by simp [g], ?_, by simp, ?_, ?_⟩
    · dsimp [g]
      linarith
    · intro x _
      dsimp [g]
      linarith
    · intro x hx
      simpa only [d, sub_zero] using (hf.secant_mono_aux2 (show (0 : ℝ) ∈ Set.Ici 0 by simp)
        (show x ∈ Set.Ici 0 from (hb.trans hx).le) hb hx).trans
        (hf.secant_mono_aux3 (show (0 : ℝ) ∈ Set.Ici 0 by simp)
        (show x ∈ Set.Ici 0 from (hb.trans hx).le) hb hx)
  | insert y s hy ih =>
    intro hs
    have hby := hs y (Finset.mem_insert_self _ _)
    obtain ⟨g, m, d, hL, hm, hms, hmax, hg0, hgb, hgs, htail, hd⟩ :=
      ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    have hmy : m < y := hms.elim (fun h => h ▸ hby) (hy m)
    have hbm : b ≤ m := hms.elim (fun h => h.ge) (fun h => (hs m (Finset.mem_insert_of_mem h)).le)
    let e := (f y - f m) / (y - m)
    have he : 0 ≤ e - d := sub_nonneg.mpr (hd y hmy)
    have hem : e * (y - m) = f y - f m := div_mul_cancel₀ _ (sub_ne_zero.mpr hmy.ne')
    let k : ℝ → ℝ := g + (e - d) • (fun x => max (x - m) 0)
    have hk : ∀ x, x ≤ m → k x = g x := by
      intro x hx
      change g x + (e - d) * max (x - m) 0 = g x
      simp [max_eq_right (sub_nonpos.mpr hx)]
    have hky : ∀ x, m ≤ x → k x = f y + e * (x - y) := by
      intro x hx
      change g x + (e - d) * max (x - m) 0 = _
      rw [htail x hx, max_eq_left (sub_nonneg.mpr hx)]
      nlinarith only [hem]
    refine ⟨k, y, e, ?_, hb.trans hby, Or.inr (Finset.mem_insert_self _ _), ?_,
      (hk 0 hm.le).trans hg0, (hk b hbm).trans hgb, ?_,
      fun x hx => hky x (hmy.le.trans hx), ?_⟩
    · change 0 ≤ L (g + (e - d) • (fun x => max (x - m) 0))
      rw [map_add, map_smul]
      exact add_nonneg hL (mul_nonneg he (hh m))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hy x hx).le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simpa using hky x hmy.le
      · exact (hk x (hmax x hx)).trans (hgs x hx)
    · intro x hx
      have h₁ := hf.secant_mono_aux2 hm.le (hb.trans (hby.trans hx)).le hmy hx
      exact h₁.trans (hf.secant_mono_aux3 hm.le (hb.trans (hby.trans hx)).le hmy hx)

lemma mo272457_mix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → ℝ) (u v : ι → ℝ) (a : ℝ)
    (hK : ∀ i z, 0 ≤ K i z) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : ∀ i j, a ≤ ∑ z, min (K i z) (K j z)) :
    a * min (∑ i, u i) (∑ i, v i) ≤
      ∑ z, min (∑ i, u i * K i z) (∑ i, v i * K i z) := by
  let U := ∑ i, u i
  let V := ∑ i, v i
  let P := fun z => ∑ i, u i * K i z
  let N := fun z => ∑ i, v i * K i z
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => hu i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => hv i
  have hP (z) : 0 ≤ P z := Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hK i z)
  have hN (z) : 0 ≤ N z := Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hK i z)
  change a * min U V ≤ ∑ z, min (P z) (N z)
  by_cases h : 0 < max U V
  · have hprod : max U V * min U V = U * V := by
      rcases le_total U V with huv | hvu
      · rw [max_eq_right huv, min_eq_left huv, mul_comm]
      · rw [max_eq_left hvu, min_eq_right hvu]
    apply (mul_le_mul_iff_left₀ h).mp
    calc
      a * min U V * max U V = a * (U * V) := by
        rw [mul_assoc, mul_comm (min U V), hprod]
      _ = ∑ i, ∑ j, (u i * v j) * a := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, U, V]
        ring
      _ ≤ ∑ i, ∑ j, ∑ z, (u i * v j) * min (K i z) (K j z) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ha i j) (mul_nonneg (hu i) (hv j))
      _ = ∑ z, ∑ i, ∑ j, (u i * v j) * min (K i z) (K j z) := by
        calc
          _ = ∑ i, ∑ z, ∑ j, (u i * v j) * min (K i z) (K j z) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ z, min (P z) (N z) * max U V := by
        apply Finset.sum_le_sum
        intro z _
        rw [min_mul_of_nonneg _ _ h.le]
        apply le_min
        · calc
            _ ≤ ∑ i, ∑ j, (u i * v j) * K i z := by
              exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hu i) (hv j))
            _ = P z * V := by
              dsimp only [P, V]
              rw [Finset.sum_mul]
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            _ ≤ P z * max U V := mul_le_mul_of_nonneg_left (le_max_right _ _) (hP z)
        · calc
            _ ≤ ∑ i, ∑ j, (u i * v j) * K j z := by
              exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (hu i) (hv j))
            _ = N z * U := by
              rw [Finset.sum_comm]
              dsimp only [N, U]
              rw [Finset.sum_mul]
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
            _ ≤ N z * max U V := mul_le_mul_of_nonneg_left (le_max_left _ _) (hN z)
      _ = (∑ z, min (P z) (N z)) * max U V := by rw [Finset.sum_mul]
  · have hz : min U V = 0 := le_antisymm
          ((min_le_left _ _).trans ((le_max_left _ _).trans (le_of_not_gt h)))
          (le_min hU hV)
    rw [hz, mul_zero]
    exact Finset.sum_nonneg fun z _ => le_min (hP z) (hN z)

lemma mo272457_sum_conv {G : Type*} [Fintype G] [AddCommGroup G]
    (p r : G → ℝ) : ∑ z, convolution p r z = (∑ x, p x) * ∑ x, r x := by
  unfold convolution
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  exact congrArg (p x * ·) ((Equiv.subRight x).sum_comp r)

lemma mo272457_max_sub (x y : ℝ) : max (x - y) 0 = x - min x y := by
  simpa [min_comm] using max_sub_sub_left x y x

lemma mo272457_hinge {G : Type*} [Fintype G] [AddCommGroup G]
    (p q r : G → ℝ) (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r)
    (a : ℝ) (ha : ∀ g, a ≤ overlap r g) (t : ℝ) :
    (∑ z, max (convolution p r z - t * convolution q r z) 0) ≤
      (1 - a) * (∑ x, max (p x - t * q x) 0) + a * max (1 - t) 0 := by
  let u := fun x => max (p x - t * q x) 0
  let v := fun x => max (t * q x - p x) 0
  have huv (x) : u x - v x = p x - t * q x := by
    dsimp [u, v]
    rcases le_total (p x) (t * q x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have ht : (∑ x, u x) - (∑ x, v x) = 1 - t := by
    rw [← Finset.sum_sub_distrib]
    simp only [huv, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2, mul_one]
  have hconv (z) : convolution p r z - t * convolution q r z =
      convolution u r z - convolution v r z := by
    simp only [convolution, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← sub_mul, huv]
    ring
  have hrows (x y : G) : a ≤ ∑ z, min (r (z - x)) (r (z - y)) := by
    have e := (Equiv.subRight x).sum_comp (fun z => min (r z) (r (z + (x - y))))
    have he (z : G) : z - x + (x - y) = z - y := by abel
    simpa only [Equiv.subRight_apply, he, overlap] using (show a ≤ _ from (ha (x - y)).trans_eq e.symm)
  have hmix : a * min (∑ x, u x) (∑ x, v x) ≤
      ∑ z, min (convolution u r z) (convolution v r z) :=
    mo272457_mix (fun x z => r (z - x)) u v a (fun _ _ => hr.1 _)
      (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hrows
  change _ ≤ (1 - a) * (∑ x, u x) + a * max (1 - t) 0
  rw [show max (1 - t) 0 = (∑ x, u x) - min (∑ x, u x) (∑ x, v x) by
    rw [← ht, mo272457_max_sub]]
  simp only [hconv, mo272457_max_sub, Finset.sum_sub_distrib, mo272457_sum_conv u r,
    hr.2, mul_one]
  change (∑ x, u x) - _ ≤ (1 - a) * (∑ x, u x) + _
  linarith only [hmix]

lemma mo272457_weighted_hinge (p q t : ℝ) (hq : 0 < q) :
    q * max (p / q - t) 0 = max (p - t * q) 0 := by
  rw [mul_max_of_nonneg _ _ hq.le, mul_zero, mul_sub, show q * (p / q) = p by field_simp, mul_comm q t]

noncomputable def mo272457_functional {G : Type*} [Fintype G]
    (p q P Q : G → ℝ) (a : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (1 - a) • (∑ x, q x • LinearMap.proj (p x / q x)) +
    a • LinearMap.proj 1 - ∑ z, Q z • LinearMap.proj (P z / Q z)

lemma mo272457_functional_apply {G : Type*} [Fintype G]
    (p q P Q : G → ℝ) (a : ℝ) (f : ℝ → ℝ) :
    mo272457_functional p q P Q a f =
      (1 - a) * (∑ x, q x * f (p x / q x)) + a * f 1 -
        ∑ z, Q z * f (P z / Q z) := by
  simp [mo272457_functional, smul_eq_mul]

lemma mo272457_contract {G : Type*} [Fintype G] [AddCommGroup G]
    (p q r : G → ℝ) (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r)
    (hqpos : ∀ x, 0 < q x) (a : ℝ) (ha : ∀ g, a ≤ overlap r g) :
    kl (convolution p r) (convolution q r) ≤ (1 - a) * kl p q := by
  classical
  let P := convolution p r
  let Q := convolution q r
  have hp0 (z) : 0 ≤ P z := Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hr.1 _)
  have hrpos : ∃ x, 0 < r x := by
    by_contra! h
    have hz (x) : r x = 0 := le_antisymm (h x) (hr.1 x)
    simpa [hz] using hr.2
  obtain ⟨w, hw⟩ := hrpos
  have hQ (z) : 0 < Q z := by
    apply Finset.sum_pos' (fun x _ => mul_nonneg (hq.1 x) (hr.1 _))
    refine ⟨z - w, Finset.mem_univ _, mul_pos (hqpos _) ?_⟩
    rwa [sub_sub_cancel]
  have hPs : ∑ z, P z = 1 := by
    change (∑ z, convolution p r z) = 1
    rw [mo272457_sum_conv, hp.2, hr.2, mul_one]
  have hQs : ∑ z, Q z = 1 := by
    change (∑ z, convolution q r z) = 1
    rw [mo272457_sum_conv, hq.2, hr.2, mul_one]
  let L := mo272457_functional p q P Q a
  have hc : L (fun _ => 1) = 0 := by
    simp [L, mo272457_functional_apply, hq.2, hQs]
  have hi : L (fun x => x) = 0 := by
    have h1 (x) : q x * (p x / q x) = p x := by field_simp [(hqpos x).ne']
    have h2 (z) : Q z * (P z / Q z) = P z := by field_simp [(hQ z).ne']
    simp [L, mo272457_functional_apply, h1, h2, hp.2, hPs]
  have hh (t) : 0 ≤ L (fun x => max (x - t) 0) := by
    simp only [L, mo272457_functional_apply, mo272457_weighted_hinge _ _ _ (hqpos _),
      mo272457_weighted_hinge _ _ _ (hQ _), sub_nonneg]
    exact mo272457_hinge p q r hp hq hr a ha t
  let S : Finset ℝ := insert 1
    ((Finset.univ.image fun x => p x / q x) ∪ (Finset.univ.image fun z => P z / Q z))
  have hS1 : (1 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hSp (x) : p x / q x ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have hSP (z) : P z / Q z ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
  have hS0 (x) (hx : x ∈ S) : 0 ≤ x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact div_nonneg (hp.1 y) (hq.1 y)
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact div_nonneg (hp0 y) (hQ y).le
  let T := S.filter (fun x => 0 < x)
  have hT : T.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨hS1, by norm_num⟩⟩
  let b := T.min' hT
  have hb : 0 < b := (Finset.mem_filter.mp (T.min'_mem hT)).2
  let f : ℝ → ℝ := fun x => x * Real.log x
  obtain ⟨g, m, d, hg, _, _, _, hg0, hgb, hgs, _, _⟩ :=
    mo272457_interp L hc hi hh f Real.convexOn_mul_log b
      hb (S.filter fun x => b < x) (fun x hx => (Finset.mem_filter.mp hx).2)
  have hgf (x) (hx : x ∈ S) : g x = f x := by
    rcases (hS0 x hx).eq_or_lt with h | h
    · rw [← h]
      exact hg0
    have hbx : b ≤ x := T.min'_le x (Finset.mem_filter.mpr ⟨hx, h⟩)
    rcases hbx.eq_or_lt with h' | h'
    · rwa [← h']
    · exact hgs x (Finset.mem_filter.mpr ⟨hx, h'⟩)
  have hLf : 0 ≤ L f := by
    simpa only [L, mo272457_functional_apply, hgf _ hS1, hgf _ (hSp _), hgf _ (hSP _)] using hg
  have hmul (x y : ℝ) (hy : y ≠ 0) : y * f (x / y) = x * Real.log (x / y) := by
    dsimp [f]
    rw [← mul_assoc, show y * (x / y) = x by field_simp]
  simp only [L, mo272457_functional_apply, hmul _ _ (hqpos _).ne', hmul _ _ (hQ _).ne',
    f, Real.log_one, mul_zero, add_zero, sub_nonneg] at hLf
  exact hLf

lemma mo272457_sum_two (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]
  simp

def mo272457_binary (s : ℝ) (x : ZMod 2) : ℝ :=
  if x = 0 then s else 1 - s

lemma mo272457_binary_pos (s : ℝ) (h₀ : 0 < s) (h₁ : s < 1) (x : ZMod 2) :
    0 < mo272457_binary s x := by
  unfold mo272457_binary
  split_ifs <;> linarith

lemma mo272457_binary_pmf (s : ℝ) (h₀ : 0 < s) (h₁ : s < 1) :
    IsPMF (mo272457_binary s) := by
  refine ⟨fun x => (mo272457_binary_pos s h₀ h₁ x).le, ?_⟩
  rw [mo272457_sum_two]
  have h : (1 : ZMod 2) ≠ 0 := one_ne_zero
  simp [mo272457_binary, h]

lemma mo272457_binary_conv (s t : ℝ) :
    convolution (mo272457_binary s) (mo272457_binary (1 - t)) =
      mo272457_binary (s * (1 - t) + (1 - s) * t) := by
  have h : (1 : ZMod 2) ≠ 0 := one_ne_zero
  funext z
  have hz : z = 0 ∨ z = 1 := by
    fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hz with rfl | rfl
  · simp [convolution, mo272457_sum_two, mo272457_binary, h]
  · simp [convolution, mo272457_sum_two, mo272457_binary, h]
    ring

lemma mo272457_binary_kl (s : ℝ) :
    kl (mo272457_binary s) (mo272457_binary (1 / 2)) =
      s * Real.log (s / (1 / 2)) + (1 - s) * Real.log ((1 - s) / (1 / 2)) := by
  have h : (1 : ZMod 2) ≠ 0 := one_ne_zero
  simp only [kl, mo272457_sum_two, mo272457_binary, if_true, if_neg h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

lemma mo272457_binary_kl_pos :
    0 < kl (mo272457_binary (3 / 4)) (mo272457_binary (1 / 2)) := by
  have h := Real.strictConvexOn_mul_log.2
    (show (3 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (3 / 2 : ℝ) ≠ 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  rw [mo272457_binary_kl]
  norm_num [smul_eq_mul] at h ⊢
  linarith

lemma mo272457_binary_example (c : ℝ) (hc : c < 1) :
    ∃ p q r : ZMod 2 → ℝ, IsPMF p ∧ IsPMF q ∧ IsPMF r ∧
        (∀ x, 0 < p x ∧ 0 < q x ∧ 0 < r x) ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        c * kl p q < kl (convolution p r) (convolution q r) := by
  let p := mo272457_binary (3 / 4)
  let q := mo272457_binary (1 / 2)
  let s : ℝ → ℝ := fun t => (3 / 4) * (1 - t) + (1 - 3 / 4) * t
  let F : ℝ → ℝ := fun t => kl (mo272457_binary (s t)) q
  have hs : ContinuousAt s 0 := by
    dsimp [s]
    fun_prop
  have hs0 : s 0 = 3 / 4 := by norm_num [s]
  have hF : ContinuousAt F 0 := by
    have h₁ : ContinuousAt (fun t => s t / (1 / 2)) 0 := hs.div_const _
    have h₂ : ContinuousAt (fun t => 1 - s t) 0 := continuousAt_const.sub hs
    have h₃ : ContinuousAt (fun t => (1 - s t) / (1 / 2)) 0 := h₂.div_const _
    have h₄ := h₁.log (by norm_num [hs0])
    have h₅ := h₃.log (by norm_num [hs0])
    simp only [F, q, mo272457_binary_kl]
    exact (hs.mul h₄).add (h₂.mul h₅)
  have hsmall : c * kl p q < F 0 := by
    change c * kl p q < kl (mo272457_binary (s 0)) q
    rw [hs0]
    exact mul_lt_of_lt_one_left mo272457_binary_kl_pos hc
  have hev : ∀ᶠ t in nhds (0 : ℝ), c * kl p q < F t :=
    hF (eventually_gt_nhds hsmall)
  obtain ⟨ε, hε, hclose⟩ := Metric.eventually_nhds_iff.mp hev
  let t := min (ε / 2) (1 / 8)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht₁ : t ≤ 1 / 8 := min_le_right _ _
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  have hdist : dist t 0 < ε := by
    simpa [Real.dist_eq, abs_of_pos ht] using htε
  have hfinal := hclose hdist
  let r := mo272457_binary (1 - t)
  refine ⟨p, q, r, mo272457_binary_pmf _ (by norm_num) (by norm_num),
    mo272457_binary_pmf _ (by norm_num) (by norm_num),
    mo272457_binary_pmf _ (by linarith) (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mo272457_binary_pos _ (by norm_num) (by norm_num) x,
      mo272457_binary_pos _ (by norm_num) (by norm_num) x,
      mo272457_binary_pos _ (by linarith) (by linarith) x⟩
  · intro h
    have h₀ := congrFun h 0
    norm_num [p, q, mo272457_binary] at h₀
  · intro h
    have h₀ := congrFun h 0
    simp [p, r, mo272457_binary] at h₀
    linarith
  · intro h
    have h₀ := congrFun h 0
    simp [q, r, mo272457_binary] at h₀
    linarith
  · change c * kl p q < kl (convolution (mo272457_binary (3 / 4)) (mo272457_binary (1 - t)))
      (convolution (mo272457_binary (1 / 2)) (mo272457_binary (1 - t)))
    rw [mo272457_binary_conv, mo272457_binary_conv,
      show (1 / 2 : ℝ) * (1 - t) + (1 - 1 / 2) * t = 1 / 2 by ring]
    exact hfinal

theorem OMA.solution : type_of% @OMA.S_mo_272457.main := by
  constructor
  · intro G _ _ p q r hp hq hr hqpos a _ ha
    exact mo272457_contract p q r hp hq hr hqpos a ha
  · exact mo272457_binary_example
