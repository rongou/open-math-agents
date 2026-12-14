import OMAStatements.S_mo_362145
import Mathlib

open OMA.S_mo_362145 Filter Polynomial Finset
open scoped Topology Matrix Classical

private noncomputable def interval (X : ℕ) : Finset ℤ := Icc (-(X : ℤ)) (X : ℤ)

private def width (X : ℕ) : ℝ := 2 * (X : ℝ) + 1

private lemma width_pos (X : ℕ) : 0 < width X := by unfold width; positivity

private lemma card_interval (X : ℕ) : ((interval X).card : ℝ) = width X := by
  unfold interval width
  rw [Int.card_Icc, show ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 by omega]
  push_cast
  ring

private lemma inv_width : Tendsto (fun X => (width X)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono (fun X => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold width
  have h : (0 : ℝ) ≤ X := by positivity
  linarith

/- Each residue class differs from its expected interval count by at most one. -/
private lemma residue_bound (q : ℕ) [NeZero q] (a : ZMod q) (X : ℕ) :
    |(((interval X).filter (fun x : ℤ => (x : ZMod q) = a)).card : ℝ) - width X / q| ≤ 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hi : interval X = Ico (-(X : ℤ)) ((X : ℤ) + 1) := by
    ext x
    simp only [interval, mem_Icc, mem_Ico]
    omega
  let v : ℤ := a.val
  have hr : ∀ x : ℤ, (x : ZMod q) = a ↔ x ≡ v [ZMOD (q : ℤ)] := by
    intro x
    have hv : (v : ZMod q) = a := by
      simp [v]
    rw [← ZMod.intCast_eq_intCast_iff, hv]
  rw [hi]
  simp_rw [hr]
  rw [← Int.cast_natCast, Int.Ico_filter_modEq_card _ _ (r := (q : ℤ)) (by exact_mod_cast hq) v]
  let lo : ℚ := (-(X : ℚ) - (v : ℚ)) / (q : ℚ)
  let up : ℚ := ((X : ℚ) + 1 - (v : ℚ)) / (q : ℚ)
  have hle : lo ≤ up := by
    dsimp [lo, up]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn : (0 : ℚ) ≤ X := by positivity
    linarith
  have hd : ((up - lo : ℚ) : ℝ) = width X / q := by
    push_cast [lo, up, width]
    rw [← sub_div]
    congr 1
    ring
  push_cast
  change |max (((⌈up⌉ : ℤ) : ℝ) - ((⌈lo⌉ : ℤ) : ℝ)) 0 - width X / q| ≤ 1
  have hceil : ((⌈lo⌉ : ℤ) : ℝ) ≤ ((⌈up⌉ : ℤ) : ℝ) := by exact_mod_cast Int.ceil_mono hle
  rw [max_eq_left (sub_nonneg.mpr hceil), ← hd, Rat.cast_sub]
  have h₁ : (lo : ℝ) ≤ (⌈lo⌉ : ℤ) := by exact_mod_cast Int.le_ceil lo
  have h₂ : (up : ℝ) ≤ (⌈up⌉ : ℤ) := by exact_mod_cast Int.le_ceil up
  have h₃ : ((⌈lo⌉ : ℤ) : ℝ) < (lo : ℝ) + 1 := by exact_mod_cast Int.ceil_lt_add_one lo
  have h₄ : ((⌈up⌉ : ℤ) : ℝ) < (up : ℝ) + 1 := by exact_mod_cast Int.ceil_lt_add_one up
  apply abs_le.mpr
  constructor <;> linarith

private lemma normalized_residue (q : ℕ) [NeZero q] (a : ZMod q) :
    Tendsto (fun X => ((interval X).filter (fun x : ℤ => (x : ZMod q) = a)).card / width X)
      atTop (𝓝 (1 / (q : ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp inv_width).2 ε hε] with X hX
  rw [Real.dist_eq]
  have hw := width_pos X
  rw [show (1 : ℝ) / q = (width X / q) / width X by field_simp]
  rw [← sub_div, abs_div, abs_of_pos hw]
  exact ((div_le_div_of_nonneg_right (residue_bound q a X) hw.le).trans_lt (by simpa [one_div] using hX))

private def residues (q : ℕ) (z : ℤ × ℤ) : ZMod q × ZMod q := (z.1, z.2)

private noncomputable def residueMass (q : ℕ) [NeZero q]
    (P : ZMod q × ZMod q → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / (q : ℝ) ^ 2

private lemma frequency_residues (q : ℕ) [NeZero q] (P : ZMod q × ZMod q → Prop) :
    Tendsto (fun X => frequency X (fun z => P (residues q z))) atTop (𝓝 (residueMass q P)) := by
  classical
  let S : Finset (ZMod q × ZMod q) := univ.filter P
  have he (X : ℕ) : frequency X (fun z => P (residues q z)) =
      ∑ a ∈ S, (((interval X).filter (fun x : ℤ => (x : ZMod q) = a.1)).card : ℝ) / width X *
        ((((interval X).filter (fun y : ℤ => (y : ZMod q) = a.2)).card : ℝ) / width X) := by
    unfold frequency
    rw [show 2 * (X : ℝ) + 1 = width X by rfl]
    rw [card_eq_sum_card_fiberwise (f := residues q) (t := S) (by
      intro z hz
      simp only [S, SetLike.mem_coe, mem_filter, mem_univ, true_and] at *
      exact hz.2)]
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro a ha
    have hp : P a := (mem_filter.mp ha).2
    have hf :
        (((box X).filter (fun z => P (residues q z))).filter (fun z => residues q z = a)) =
          ((interval X).filter (fun x : ℤ => (x : ZMod q) = a.1)) ×ˢ
            ((interval X).filter (fun y : ℤ => (y : ZMod q) = a.2)) := by
      apply Finset.ext
      intro z
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      change ((z ∈ interval X ×ˢ interval X ∧ P (residues q z)) ∧ residues q z = a) ↔ _
      rw [Finset.mem_product]
      simp only [residues, Prod.ext_iff]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, _⟩, ha, hb⟩
        exact ⟨⟨hx, ha⟩, hy, hb⟩
      · rintro ⟨⟨hx, ha⟩, hy, hb⟩
        exact ⟨⟨⟨hx, hy⟩, by simpa [ha, hb] using hp⟩, ha, hb⟩
    rw [hf, card_product, Nat.cast_mul, div_mul_div_comm, pow_two]
  simp_rw [he]
  convert tendsto_finsetSum S (fun a _ => (normalized_residue q a.1).mul
    (normalized_residue q a.2)) using 1
  simp [S, residueMass, pow_two, div_eq_mul_inv]

private lemma eval_cast (q : ℕ) (f : ℤ[X]) (x : ℤ) :
    (f.map (Int.castRingHom (ZMod q))).eval (x : ZMod q) = 0 ↔ (q : ℤ) ∣ f.eval x := by
  rw [show (x : ZMod q) = Int.castRingHom (ZMod q) x by rfl, Polynomial.eval_map_apply]
  change ((f.eval x : ℤ) : ZMod q) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private noncomputable def modRoots (q : ℕ) [NeZero q] (f : ℤ[X]) : Finset (ZMod q) :=
  univ.filter (fun x => (f.map (Int.castRingHom (ZMod q))).eval x = 0)

private lemma card_modRoots {p : ℕ} (hp : p.Prime) {f : ℤ[X]} (h : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (modRoots p f).card ≤ f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let F := f.map (Int.castRingHom (ZMod p))
  have hF : F ≠ 0 := by
    intro hh
    apply h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff f.natDegree) hh
    simpa [F, coeff_map, coeff_natDegree] using hc
  apply le_trans _ (natDegree_map_le (p := f) (f := Int.castRingHom (ZMod p)))
  apply card_le_degree_of_subset_roots
  intro z hz
  exact (mem_roots hF).2 ((mem_filter.mp (show z ∈ modRoots p f from hz)).2)

private lemma card_intRoots (X : ℕ) {f : ℤ[X]} (hf : f ≠ 0) :
    ((interval X).filter (fun x => f.eval x = 0)).card ≤ f.natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  exact (mem_roots hf).2 ((mem_filter.mp (show x ∈ (interval X).filter _ from hx)).2)

private lemma prime_root_bound (X : ℕ) {p : ℕ} (hp : p.Prime) (f : ℤ[X])
    (hf : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    (((interval X).filter (fun x => (p : ℤ) ∣ f.eval x)).card : ℝ) ≤
      f.natDegree * (width X / p + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let S := (interval X).filter (fun x => (p : ℤ) ∣ f.eval x)
  change (S.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise (f := fun x : ℤ => (x : ZMod p))
    (t := modRoots p f) (by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (eval_cast p f x).2 (mem_filter.mp hx).2⟩)]
  push_cast
  calc
    _ ≤ ∑ a ∈ modRoots p f, (width X / p + 1) := by
      apply sum_le_sum
      intro a _
      have h := (abs_le.mp (residue_bound p a X)).2
      have hh : ((S.filter (fun x : ℤ => (x : ZMod p) = a)).card : ℝ) ≤
          (((interval X).filter (fun x : ℤ => (x : ZMod p) = a)).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
      linarith
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_modRoots hp hf) (by have := width_pos X; positivity)

private lemma large_prime_root_bound (X : ℕ) {p : ℕ} (hp : p.Prime)
    (hX : width X < p) (f : ℤ[X]) (hf : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    ((interval X).filter (fun x => (p : ℤ) ∣ f.eval x)).card ≤ f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  refine (card_le_card_of_injOn (fun x : ℤ => (x : ZMod p)) ?_ ?_ :
    _ ≤ (modRoots p f).card).trans (card_modRoots hp hf)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (eval_cast p f x).2 (mem_filter.mp hx).2⟩
  · intro x hx y hy he
    have hx' := mem_Icc.mp (mem_filter.mp hx).1
    have hy' := mem_Icc.mp (mem_filter.mp hy).1
    have hb : (2 * X + 1 : ℤ) < (p : ℤ) := by
      unfold width at hX
      exact_mod_cast hX
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
    obtain ⟨k, hk⟩ := hdiv
    by_contra hn
    have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
    rcases lt_or_gt_of_ne hk0 with h | h
    · have h' := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
        (Int.natCast_nonneg p)
      linarith
    · have h' := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
        (Int.natCast_nonneg p)
      linarith

private lemma frequency_nonneg (X : ℕ) (P : ℤ × ℤ → Prop) : 0 ≤ frequency X P := by
  unfold frequency
  positivity

private lemma frequency_le_one (X : ℕ) (P : ℤ × ℤ → Prop) : frequency X P ≤ 1 := by
  unfold frequency
  change _ / (width X)^2 ≤ 1
  apply (div_le_iff₀ (by positivity [width_pos X])).2
  rw [one_mul, pow_two, ← card_interval X, ← Nat.cast_mul, ← card_product]
  exact_mod_cast card_le_card (filter_subset _ _)

private lemma frequency_mono (X : ℕ) {P Q : ℤ × ℤ → Prop}
    (h : ∀ z, P z → Q z) : frequency X P ≤ frequency X Q := by
  unfold frequency
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : ((OMA.S_mo_362145.box X).filter P).card ≤ ((OMA.S_mo_362145.box X).filter Q).card :=
    card_le_card (by intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp hz).1, h z (mem_filter.mp hz).2⟩)
  exact_mod_cast hh

private lemma frequency_union (X : ℕ) {ι : Type*} (S : Finset ι) (P : ι → ℤ × ℤ → Prop) :
    frequency X (fun z => ∃ i ∈ S, P i z) ≤ ∑ i ∈ S, frequency X (P i) := by
  unfold frequency
  rw [← sum_div, ← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card (t := S.biUnion fun i => (OMA.S_mo_362145.box X).filter (P i))
    (by intro z hz; simp only [mem_filter, mem_biUnion] at *; aesop)).trans card_biUnion_le

private lemma frequency_diff (X : ℕ) {P Q : ℤ × ℤ → Prop} (h : ∀ z, Q z → P z) :
    frequency X (fun z => P z ∧ ¬ Q z) = frequency X P - frequency X Q := by
  unfold frequency
  rw [← sub_div]
  have heq : ((OMA.S_mo_362145.box X).filter (fun z => P z ∧ ¬ Q z)) =
      ((OMA.S_mo_362145.box X).filter P).filter (fun z => ¬ Q z) := by
    apply Finset.ext
    intro z
    simp only [Finset.mem_filter]
    tauto
  have hc : ((OMA.S_mo_362145.box X).filter P).filter Q =
      (OMA.S_mo_362145.box X).filter Q := by
    ext z
    simp only [mem_filter]
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, h z hz.2⟩, hz.2⟩⟩
  have he := card_filter_add_card_filter_not (s := (OMA.S_mo_362145.box X).filter P) Q
  rw [hc] at he
  have hcast : (((OMA.S_mo_362145.box X).filter P).card : ℝ) =
      (((OMA.S_mo_362145.box X).filter Q).card : ℝ) +
        ((((OMA.S_mo_362145.box X).filter P).filter (fun z => ¬ Q z)).card : ℝ) := by
    exact_mod_cast he.symm
  calc
    _ = (((((OMA.S_mo_362145.box X).filter P).filter (fun z => ¬ Q z)).card : ℝ)) /
        (2 * (X : ℝ) + 1)^2 := by
      apply congrArg (fun s : Finset (ℤ × ℤ) => (s.card : ℝ) / (2 * (X : ℝ) + 1)^2)
      exact (filter_congr_decidable _ _ _).trans heq
    _ = _ := by rw [hcast]; ring

private lemma frequency_product (X : ℕ) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] :
    frequency X (fun z => P z.1 ∧ Q z.2) =
      (((interval X).filter P).card : ℝ) * (((interval X).filter Q).card : ℝ) /
        (width X)^2 := by
  have he : (OMA.S_mo_362145.box X).filter (fun z => P z.1 ∧ Q z.2) =
      ((interval X).filter P) ×ˢ ((interval X).filter Q) := by
    apply Finset.ext
    intro z
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    change (z ∈ interval X ×ˢ interval X ∧ _) ↔ _
    rw [Finset.mem_product]
    tauto
  unfold frequency
  change _ / (width X)^2 = _
  rw [← Nat.cast_mul, ← card_product]
  apply congrArg (fun s : Finset (ℤ × ℤ) => (s.card : ℝ) / (width X)^2)
  exact (filter_congr_decidable _ _ _).trans he

private lemma gcd_dvd_iff (q : ℕ) (f g : ℤ[X]) (z : ℤ × ℤ) :
    q ∣ valueGcd f g z ↔ (q : ℤ) ∣ f.eval z.1 ∧ (q : ℤ) ∣ g.eval z.2 := by
  exact Int.dvd_gcd_iff

private lemma rootDensity (q : ℕ) [NeZero q] (f : ℤ[X]) :
    rootFrequency f q = ((modRoots q f).card : ℝ) / q := by
  unfold rootFrequency
  congr 2
  let e : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv
  have e_app (a : Fin q) : e a = (a.val : ZMod q) := by
    change (ZMod.finEquiv q) a = _
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => exact (ZMod.natCast_zmod_val (show ZMod (k+1) from a)).symm
  apply card_bij (fun a _ => e a)
  · intro a ha
    have he := e_app a
    exact mem_filter.mpr ⟨mem_univ _, by rw [he]; simpa using (eval_cast q f a.val).2 (mem_filter.mp ha).2⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro b hb
    let a := e.symm b
    have he := e_app a
    have hb' : (a.val : ZMod q) = b := he.symm.trans (e.apply_symm_apply b)
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, (eval_cast q f a.val).mp ?_⟩, e.apply_symm_apply b⟩
    simpa only [Int.cast_natCast, hb'] using (mem_filter.mp hb).2

private def rootPair (q : ℕ) (f g : ℤ[X]) (z : ZMod q × ZMod q) : Prop :=
  (f.map (Int.castRingHom (ZMod q))).eval z.1 = 0 ∧
  (g.map (Int.castRingHom (ZMod q))).eval z.2 = 0

private lemma tendsto_dvd (q : ℕ) [NeZero q] (f g : ℤ[X]) :
    Tendsto (fun X => frequency X (fun z => q ∣ valueGcd f g z)) atTop
      (𝓝 (rootFrequency f q * rootFrequency g q)) := by
  convert frequency_residues q (rootPair q f g) using 1
  · ext X
    congr 1
    ext z
    exact (gcd_dvd_iff q f g z).trans (and_congr (eval_cast q f z.1).symm
      (eval_cast q g z.2).symm)
  · rw [rootDensity, rootDensity, div_mul_div_comm, ← pow_two, residueMass]
    congr 2
    rw [← Nat.cast_mul, ← card_product]
    have h : modRoots q f ×ˢ modRoots q g = univ.filter (rootPair q f g) := by
      ext z
      simp [modRoots, rootPair]
    exact congrArg (fun S : Finset (ZMod q × ZMod q) => (S.card : ℝ)) h

/- At $r+1$ distinct roots modulo $q$, the adjugate identity forces $q$ to divide
the leading coefficient times the Vandermonde determinant. In an interval of fixed
length the determinant depends only on the offsets from the left endpoint. -/
private lemma block_roots (r L : ℕ) (c : ℤ) (hc : c ≠ 0) :
    ∃ B : ℕ, ∀ {q : ℕ}, B < q → ∀ {f : ℤ[X]}, f.natDegree = r →
      f.leadingCoeff = c → ∀ a : ℤ,
        ((Ico a (a + (L : ℤ))).filter (fun x => (q : ℤ) ∣ f.eval x)).card ≤ r := by
  let D (t : Fin (r + 1) → Fin L) :=
    ((Matrix.vandermonde (fun i => ((t i).val : ℤ))).det * c).natAbs
  refine ⟨univ.sup D, ?_⟩
  intro q hq f hf hfc a
  let S := (Ico a (a + (L : ℤ))).filter (fun x => (q : ℤ) ∣ f.eval x)
  by_contra! hS
  have hcard : r + 1 ≤ Fintype.card S := by simpa [S] using hS
  let e : Fin (r + 1) ↪ S :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
  let v (i : Fin (r + 1)) : ℤ := (e i).val
  have hv : Function.Injective v := fun i j h => e.injective (Subtype.ext h)
  have he (i : Fin (r + 1)) := mem_filter.mp (e i).property
  have hmem (i : Fin (r + 1)) := mem_Ico.mp (he i).1
  let t (i : Fin (r + 1)) : Fin L := ⟨(v i - a).toNat, by
    have := hmem i
    change a ≤ v i ∧ v i < a + L at this
    omega⟩
  have ht (i : Fin (r + 1)) : ((t i).val : ℤ) = v i - a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmem i).1)
  have hd : (Matrix.vandermonde (fun i => ((t i).val : ℤ))).det =
      (Matrix.vandermonde v).det := by
    simp_rw [ht, Matrix.det_vandermonde_sub]
  let V := Matrix.vandermonde v
  let C (i : Fin (r + 1)) := f.coeff i.val
  have hV : V *ᵥ C = fun i => f.eval (v i) := by
    funext i
    simp only [V, C, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => v i ^ j * f.coeff j) (r+1), Polynomial.eval_eq_sum_range, hf]
    apply sum_congr rfl
    intro j _
    ring
  have hm : V.adjugate *ᵥ (fun i => f.eval (v i)) = V.det • C := by
    rw [← hV, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp
  have hdvd : (q : ℤ) ∣ V.det * c := by
    have hsum : (q : ℤ) ∣ (V.adjugate *ᵥ (fun i => f.eval (v i))) (Fin.last r) := by
      simp only [Matrix.mulVec, dotProduct]
      exact dvd_sum (fun i _ => dvd_mul_of_dvd_right (he i).2 _)
    rw [hm] at hsum
    simpa [C, ← hf, coeff_natDegree, hfc] using hsum
  have hne : V.det * c ≠ 0 := mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv) hc
  have hq' := Int.natAbs_le_of_dvd_ne_zero hdvd hne
  have hle : (V.det * c).natAbs ≤ univ.sup D := by
    simpa only [D, hd, V] using (le_sup (f := D) (mem_univ t))
  simp only [Int.natAbs_natCast] at hq'
  omega

private lemma block_root_bound {r L q : ℕ} (hL : 0 < L)
    {f : ℤ[X]} (hb : ∀ a : ℤ,
      ((Ico a (a + (L : ℤ))).filter (fun x => (q : ℤ) ∣ f.eval x)).card ≤ r)
    (X : ℕ) :
    (((interval X).filter (fun x => (q : ℤ) ∣ f.eval x)).card : ℝ) ≤
      r * (width X / L + 1) := by
  let S := (interval X).filter (fun x => (q : ℤ) ∣ f.eval x)
  let k (x : ℤ) := (x + (X : ℤ)) / (L : ℤ)
  let U := Icc (0 : ℤ) ((2 * (X : ℤ)) / (L : ℤ))
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hm : (S : Set ℤ).MapsTo k U := by
    intro x hx
    have h := mem_Icc.mp (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hL'.le,
      Int.ediv_le_ediv hL' (by omega)⟩
  have hf (j : ℤ) : (S.filter (fun x => k x = j)).card ≤ r := by
    refine (card_le_card (t := (Ico (j * L - X) (j * L - X + L)).filter
      (fun x => (q : ℤ) ∣ f.eval x)) ?_).trans (hb _)
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    have hl := (Int.le_ediv_iff_mul_le hL').mp (show j ≤ k x by omega)
    have hu := (Int.ediv_lt_iff_lt_mul hL').mp (show k x < j + 1 by omega)
    change j * L ≤ x + X at hl
    change x + X < (j + 1) * L at hu
    rw [add_mul, one_mul] at hu
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by linarith, by linarith⟩, (mem_filter.mp hx).2⟩
  have hu : (U.card : ℝ) ≤ width X / L + 1 := by
    have ha : 0 ≤ (2 * (X : ℤ)) / (L : ℤ) := Int.ediv_nonneg (by positivity) hL'.le
    have hh := Int.ediv_mul_le (2 * (X : ℤ)) (show (L : ℤ) ≠ 0 by omega)
    have hhr : (((2 * (X : ℤ)) / (L : ℤ) : ℤ) : ℝ) * (L : ℝ) ≤ 2 * (X : ℝ) := by
      exact_mod_cast hh
    have hp : (0 : ℝ) < L := by positivity
    have hh' := (le_div_iff₀ hp).2 hhr
    dsimp [U]
    rw [Int.card_Icc, sub_zero, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    unfold width
    rw [add_div]
    linarith [show (0 : ℝ) ≤ 1 / L by positivity]
  change (S.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hm]
  push_cast
  calc
    _ ≤ ∑ j ∈ U, (r : ℝ) := sum_le_sum fun j _ => by exact_mod_cast hf j
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hu (by positivity)

/- Coprime congruence conditions have multiplicative densities by the Chinese
remainder theorem, applied in both coordinates. -/
private lemma residueMass_crt {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (hmn : m.Coprime n) (P : ZMod m × ZMod m → Prop) (Q : ZMod n × ZMod n → Prop) :
    ∃ R : ZMod (m * n) × ZMod (m * n) → Prop,
      (∀ z : ℤ × ℤ, R (residues (m * n) z) ↔ P (residues m z) ∧ Q (residues n z)) ∧
      residueMass (m * n) R = residueMass m P * residueMass n Q := by
  let e := (ZMod.chineseRemainder hmn).toEquiv
  let E : ZMod (m*n) × ZMod (m*n) ≃
      (ZMod m × ZMod m) × (ZMod n × ZMod n) :=
    (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)
  let R (z : ZMod (m*n) × ZMod (m*n)) := P (E z).1 ∧ Q (E z).2
  have he (x : ℤ) : e (x : ZMod (m*n)) = ((x : ZMod m), (x : ZMod n)) := by
    exact map_intCast (ZMod.chineseRemainder hmn) x
  refine ⟨R, fun z => ?_, ?_⟩
  · change P ((e (z.1 : ZMod (m*n))).1, (e (z.2 : ZMod (m*n))).1) ∧
        Q ((e (z.1 : ZMod (m*n))).2, (e (z.2 : ZMod (m*n))).2) ↔ _
    rw [he, he]
    rfl
  · have hcard : (univ.filter R).card = ((univ.filter P) ×ˢ (univ.filter Q)).card := by
      apply card_bij (fun z _ => E z)
      · intro z hz
        simpa [R] using (mem_filter.mp hz).2
      · intro x _ y _ hxy
        exact E.injective hxy
      · intro y hy
        refine ⟨E.symm y, mem_filter.mpr ⟨mem_univ _, ?_⟩, E.apply_symm_apply y⟩
        simpa [R] using hy
    unfold residueMass
    rw [Nat.cast_mul, mul_pow, div_mul_div_comm]
    refine congrArg (fun a : ℝ => a / ((m : ℝ)^2 * (n : ℝ)^2)) ?_
    rw [← Nat.cast_mul, ← card_product]
    norm_cast
    exact (congrArg Finset.card (filter_congr_decidable _ _ _)).trans hcard

private def exactAt (f g : ℤ[X]) (d p : ℕ) (z : ℤ × ℤ) : Prop :=
  p ^ d.factorization p ∣ valueGcd f g z ∧ ¬ p ^ (d.factorization p + 1) ∣ valueGcd f g z

private lemma exactAt_periodic (f g : ℤ[X]) (d : ℕ) (p : {p : ℕ // p.Prime}) :
    let q := p.val ^ (d.factorization p.val + 1)
    letI : NeZero q := ⟨pow_ne_zero _ p.property.ne_zero⟩
    ∃ P : ZMod q × ZMod q → Prop,
      (∀ z, exactAt f g d p.val z ↔ P (residues q z)) ∧
      residueMass q P = localMass f g d p.val := by
  dsimp only
  let p₀ := p.val ^ d.factorization p.val
  let q := p.val ^ (d.factorization p.val + 1)
  let : NeZero p₀ := ⟨pow_ne_zero _ p.property.ne_zero⟩
  let : NeZero q := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have hdiv : p₀ ∣ q := by exact pow_dvd_pow _ (Nat.le_succ _)
  let P (z : ZMod q × ZMod q) :=
    rootPair p₀ f g (ZMod.cast z.1, ZMod.cast z.2) ∧ ¬ rootPair q f g z
  have hP (z : ℤ × ℤ) : exactAt f g d p.val z ↔ P (residues q z) := by
    have hg (k : ℕ) : k ∣ valueGcd f g z ↔ rootPair k f g (residues k z) :=
      (gcd_dvd_iff k f g z).trans (and_congr (eval_cast k f z.1).symm (eval_cast k g z.2).symm)
    change (p₀ ∣ valueGcd f g z ∧ ¬ q ∣ valueGcd f g z) ↔
      rootPair p₀ f g (ZMod.cast (z.1 : ZMod q), ZMod.cast (z.2 : ZMod q)) ∧
        ¬ rootPair q f g (residues q z)
    rw [ZMod.cast_intCast hdiv z.1, ZMod.cast_intCast hdiv z.2, hg p₀, hg q]
    rfl
  refine ⟨P, hP, ?_⟩
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := fun X => frequency X (exactAt f g d p.val))
  · exact (frequency_residues q P).congr (fun X => congrArg (frequency X) (funext fun z =>
      propext (hP z).symm))
  · have hh (X : ℕ) := frequency_diff X (P := fun z => p₀ ∣ valueGcd f g z)
        (Q := fun z => q ∣ valueGcd f g z) (fun z => dvd_trans hdiv)
    exact ((tendsto_dvd p₀ f g).sub (tendsto_dvd q f g)).congr (fun X => (hh X).symm)

private lemma finite_events (f g : ℤ[X]) (d : ℕ) (S : Finset {p : ℕ // p.Prime}) :
    let q := ∏ p ∈ S, p.val ^ (d.factorization p.val + 1)
    ∃ (hq : NeZero q), ∃ P : ZMod q × ZMod q → Prop,
      (∀ z, (∀ p ∈ S, exactAt f g d p.val z) ↔ P (residues q z)) ∧
      @residueMass q hq P = ∏ p ∈ S, localMass f g d p.val := by
  classical
  dsimp only
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, false_implies, implies_true]
    refine ⟨inferInstance, fun _ => True, fun _ => Iff.rfl, ?_⟩
    norm_num [residueMass]
  | @insert p S hp ih =>
    let m := p.val ^ (d.factorization p.val + 1)
    let n := ∏ p ∈ S, p.val ^ (d.factorization p.val + 1)
    rw [show (∏ x ∈ insert p S, x.val ^ (d.factorization x.val + 1)) = m*n from prod_insert hp]
    obtain ⟨hmP, hmP₁, hmP₂⟩ := exactAt_periodic f g d p
    obtain ⟨hn, hnP, hnP₁, hnP₂⟩ := ih
    let : NeZero m := ⟨pow_ne_zero _ p.property.ne_zero⟩
    let : NeZero n := hn
    let hmn : NeZero (m*n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    let : NeZero (m*n) := hmn
    have hc : m.Coprime n := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p' hp'
      exact Nat.coprime_pow_primes _ _ p.property p'.property
        (fun h => hp (Subtype.ext h ▸ hp'))
    obtain ⟨R, hR, hR'⟩ := residueMass_crt hc hmP hnP
    refine ⟨hmn, R, fun z => ?_, ?_⟩
    · rw [hR, ← hmP₁, ← hnP₁, Finset.forall_mem_insert]
    · rw [hR', hmP₂, hnP₂, prod_insert hp]

private lemma tendsto_finite_events (f g : ℤ[X]) (d : ℕ) (S : Finset {p : ℕ // p.Prime}) :
    Tendsto (fun X => frequency X (fun z => ∀ p ∈ S, exactAt f g d p.val z)) atTop
      (𝓝 (∏ p ∈ S, localMass f g d p.val)) := by
  obtain ⟨hq, P, hP, hm⟩ := finite_events f g d S
  let : NeZero _ := hq
  rw [← hm]
  exact (frequency_residues _ P).congr (fun X => congrArg (frequency X)
    (funext fun z => propext (hP z).symm))

private lemma width_eq (X : ℕ) : width X = ((2 * X + 1 : ℕ) : ℝ) := by
  simp [width]

private lemma nondiv_lead {p : ℕ} {f : ℤ[X]} (hf : f ≠ 0)
    (hp : f.leadingCoeff.natAbs < p) : ¬ (p : ℤ) ∣ f.leadingCoeff := by
  intro h
  have hh := Int.natAbs_le_of_dvd_ne_zero h (leadingCoeff_ne_zero.mpr hf)
  simp at hh
  omega

private lemma card_large_factors {N k n : ℕ} (hN : 1 < N) (hn : 0 < n) (hb : n ≤ N ^ k) :
    (n.primeFactors.filter (N < ·)).card ≤ k := by
  let S := n.primeFactors.filter (N < ·)
  have hdiv : ∏ p ∈ S, p ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have hl : N ^ S.card ≤ ∏ p ∈ S, p := by
    simpa only [prod_const] using
      (prod_le_prod' (fun p hp => (mem_filter.mp hp).2.le) :
        (∏ _ ∈ S, N) ≤ ∏ p ∈ S, p)
  exact (Nat.pow_le_pow_iff_right hN).mp (hl.trans ((Nat.le_of_dvd hn hdiv).trans hb))

private lemma frequency_rows (X : ℕ) (P : ℤ × ℤ → Prop) (R : ℕ)
    (h : ∀ x ∈ interval X, ((interval X).filter (fun y => P (x,y))).card ≤ R) :
    frequency X P ≤ (R : ℝ) / width X := by
  unfold frequency
  change _ / (width X)^2 ≤ _
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := interval X) (by
    intro z hz
    exact (mem_product.mp (mem_filter.mp hz).1).1)]
  have hs (x : ℤ) (hx : x ∈ interval X) :
      (((OMA.S_mo_362145.box X).filter P).filter (fun z => z.1 = x)).card ≤ R := by
    apply (card_le_card_of_injOn Prod.snd
      (t := (interval X).filter (fun y => P (x,y))) ?_ ?_).trans (h x hx)
    · intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).2,
        by simpa [← he] using (mem_filter.mp hz).2⟩
    · intro y hy z hz hyz
      exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) hyz
  rw [Nat.cast_sum]
  calc
    _ ≤ (∑ _ ∈ interval X, (R : ℝ)) / (width X)^2 := by
      exact div_le_div_of_nonneg_right (sum_le_sum (fun x hx => by exact_mod_cast hs x hx)) (by positivity)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_interval]
      field_simp [ne_of_gt (width_pos X)]

private def largePrime (M : ℕ) (f g : ℤ[X]) (z : ℤ × ℤ) : Prop :=
  ∃ p : ℕ, M < p ∧ p.Prime ∧ p ∣ valueGcd f g z

/- For a nonzero value bounded by $N^k$, there are at most $k$ distinct prime
divisors greater than $N$. With $N=2X+1$, reduction at any such prime is
injective on the interval. -/
private lemma large_prime_frequency (X M r k : ℕ) {f g : ℤ[X]}
    (hX : 0 < X) (hg : g ≠ 0) (hgc : g.leadingCoeff.natAbs ≤ M) (hgr : g.natDegree ≤ r)
    (he : ∀ x ∈ interval X, (f.eval x).natAbs ≤ (2 * X + 1)^k) :
    frequency X (fun z => f.eval z.1 ≠ 0 ∧ largePrime (max M (2 * X + 1)) f g z) ≤
      ((k * r : ℕ) : ℝ) / width X := by
  apply frequency_rows
  intro x hx
  let S := (f.eval x).natAbs.primeFactors.filter (max M (2 * X + 1) < ·)
  by_cases hfx : f.eval x = 0
  · simp [hfx]
  have hS : S.card ≤ k := by
    apply (card_le_card (t := (f.eval x).natAbs.primeFactors.filter (2 * X + 1 < ·)) ?_).trans
      (card_large_factors (by omega) (by simpa using hfx) (he x hx))
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (le_max_right _ _).trans_lt (mem_filter.mp hp).2⟩
  let A (p : ℕ) := (interval X).filter (fun y => (p : ℤ) ∣ g.eval y)
  have hA (p : ℕ) (hp : p ∈ S) : (A p).card ≤ r := by
    obtain ⟨hp', hpN⟩ := mem_filter.mp hp
    have hpp := (Nat.mem_primeFactors.mp hp').1
    apply (large_prime_root_bound X hpp ?_ g (nondiv_lead hg (hgc.trans_lt
      ((le_max_left _ _).trans_lt hpN)))).trans hgr
    rw [width_eq]
    exact_mod_cast (le_max_right _ _).trans_lt hpN
  let Q (y : ℤ) := f.eval (x,y).1 ≠ 0 ∧ largePrime (max M (2 * X + 1)) f g (x,y)
  have hs : (@Finset.filter ℤ Q (fun y => Classical.propDecidable (Q y)) (interval X)) ⊆
        S.biUnion A := by
    intro y hy
    obtain ⟨hy, _, p, hpM, hpp, hd⟩ :=
      (@Finset.mem_filter ℤ Q (fun y => Classical.propDecidable (Q y)) (interval X) y).mp hy
    obtain ⟨hf', hg'⟩ := (gcd_dvd_iff p f g (x,y)).mp hd
    have hpdiv : p ∣ (f.eval x).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hf'
    apply mem_biUnion.mpr
    exact ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpdiv, by simpa using hfx⟩,
      hpM⟩, mem_filter.mpr ⟨hy, hg'⟩⟩
  calc
    _ ≤ (S.biUnion A).card := card_le_card hs
    _ ≤ ∑ p ∈ S, (A p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, r := sum_le_sum hA
    _ ≤ k * r := by simpa using Nat.mul_le_mul_right r hS

/- For primes at most the interval width, both root counts give a factor
bounded by a constant times the reciprocal of the prime. -/
private lemma medium_prime_frequency (X r M : ℕ) {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfc : f.leadingCoeff.natAbs ≤ M) (hgc : g.leadingCoeff.natAbs ≤ M)
    (hfr : f.natDegree ≤ r) (hgr : g.natDegree ≤ r) :
    let S := (Ioc M (2 * X + 1)).filter Nat.Prime
    frequency X (fun z => ∃ p ∈ S, p ∣ valueGcd f g z) ≤
      ∑ p ∈ S, (4 * (r : ℝ)^2) * (1 / (p : ℝ)^2) := by
  intro S
  refine (frequency_union X S _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hp', hpp⟩ := mem_filter.mp hp
  obtain ⟨hpM, hpN⟩ := mem_Ioc.mp hp'
  have he : (fun z => p ∣ valueGcd f g z) =
      fun z => (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2 :=
    funext fun z => propext (gcd_dvd_iff p f g z)
  rw [he, frequency_product X (fun x => (p : ℤ) ∣ f.eval x) (fun y => (p : ℤ) ∣ g.eval y)]
  have hw := width_pos X
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
  have hpw : (p : ℝ) ≤ width X := by rw [width_eq]; exact_mod_cast hpN
  have hratio : 1 ≤ width X / (p : ℝ) := (le_div_iff₀ hp0).2 (by simpa using hpw)
  have hc (F : ℤ[X]) (hF : F ≠ 0) (hF' : F.leadingCoeff.natAbs ≤ M) (hFr : F.natDegree ≤ r) :
      (((interval X).filter (fun x => (p : ℤ) ∣ F.eval x)).card : ℝ) ≤
        2 * r * (width X / p) := by
    refine (prime_root_bound X hpp F (nondiv_lead hF (hF'.trans_lt hpM))).trans ?_
    have hr : (F.natDegree : ℝ) ≤ r := by exact_mod_cast hFr
    have hr0 : (0 : ℝ) ≤ r := by positivity
    calc
      _ ≤ (r : ℝ) * (width X / p + 1) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ _ := by nlinarith
  calc
    _ ≤ (2 * r * (width X / p)) * (2 * r * (width X / p)) / (width X)^2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul (hc f hf hfc hfr) (hc g hg hgc hgr)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

private lemma eventually_largePrime_small (r k M₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M ≥ M₀, ∀ᶠ X : ℕ in atTop, ∀ (f g : ℤ[X]), f ≠ 0 → g ≠ 0 →
      f.natDegree ≤ r → g.natDegree ≤ r →
      f.leadingCoeff.natAbs ≤ M → g.leadingCoeff.natAbs ≤ M →
      (∀ x ∈ interval X, (f.eval x).natAbs ≤ (2 * X + 1)^k) →
      frequency X (largePrime M f g) < ε := by
  have hs : Summable (fun p : ℕ => (4 * (r : ℝ)^2) * (1 / (p : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  obtain ⟨T, hT⟩ := summable_iff_vanishing_norm.mp hs (ε / 2) (by linarith)
  let M := max M₀ (T.sup id)
  refine ⟨M, le_max_left _ _, ?_⟩
  have hz : Tendsto (fun X => ((r : ℝ) + (k : ℝ) * r) / width X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using inv_width.const_mul ((r : ℝ) + (k : ℝ) * r)
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_order.mp hz).2 _ (show 0 < ε/2 by linarith)]
    with X hX hsmall f g hf hg hfr hgr hfc hgc he
  let S := (Ioc M (2 * X + 1)).filter Nat.Prime
  let A (z : ℤ × ℤ) := f.eval z.1 = 0
  let B (z : ℤ × ℤ) := ∃ p ∈ S, p ∣ valueGcd f g z
  let C (z : ℤ × ℤ) := f.eval z.1 ≠ 0 ∧ largePrime (max M (2 * X + 1)) f g z
  have hAB : frequency X (fun z => A z ∨ B z ∨ C z) ≤
      frequency X A + frequency X B + frequency X C := by
    let P (i : ℕ) := if i = 0 then A else if i = 1 then B else C
    have h := frequency_union X ({0, 1, 2} : Finset ℕ) P
    simpa [P, or_assoc, add_assoc] using h
  have hsub : frequency X (largePrime M f g) ≤ frequency X (fun z => A z ∨ B z ∨ C z) := by
    apply frequency_mono
    intro z hz
    obtain ⟨p,hp,hpp,hd⟩ := hz
    by_cases h : f.eval z.1 = 0
    · exact Or.inl h
    · by_cases hp' : p ≤ 2 * X + 1
      · exact Or.inr (Or.inl ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hp'⟩, hpp⟩, hd⟩)
      · exact Or.inr (Or.inr ⟨h, p, max_lt hp (lt_of_not_ge hp'), hpp, hd⟩)
  have hA : frequency X A ≤ r / width X := by
    have hEq : A = fun z => f.eval z.1 = 0 ∧ True := by
      funext z; simp [A]
    rw [hEq, frequency_product X (fun x => f.eval x = 0) (fun _ => True)]
    simp only [filter_true, card_interval]
    have hr : (((interval X).filter (fun x => f.eval x = 0)).card : ℝ) ≤ r := by
      exact_mod_cast (card_intRoots X hf).trans hfr
    calc
      _ ≤ (r : ℝ) * width X / width X ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (width_pos X).le) (by positivity)
      _ = _ := by field_simp [ne_of_gt (width_pos X)]
  have hB : frequency X B < ε/2 := by
    refine (medium_prime_frequency X r M hf hg hfc hgc hfr hgr).trans_lt ?_
    refine (le_abs_self _).trans_lt ?_
    rw [← Real.norm_eq_abs]
    apply hT S
    apply disjoint_left.mpr
    intro p hpS hpT
    have hu : p ≤ M := (le_sup (f := id) hpT).trans (le_max_right _ _)
    have hl : M < p := (mem_Ioc.mp (mem_filter.mp hpS).1).1
    omega
  have hC : frequency X C ≤ ((k * r : ℕ) : ℝ) / width X :=
    large_prime_frequency X M r k hX hg hgc hgr he
  push_cast at hC
  rw [add_div] at hsmall
  linarith [hsub.trans hAB]

private lemma frequency_snd_bound (X : ℕ) (Q : ℤ → Prop) [DecidablePred Q] (b : ℝ)
    (h : (((interval X).filter Q).card : ℝ) ≤ b * width X) :
    frequency X (fun z => Q z.2) ≤ b := by
  have he : (fun z : ℤ × ℤ => Q z.2) = fun z => True ∧ Q z.2 := by simp
  rw [he, frequency_product X (fun _ => True) Q]
  simp only [filter_true, card_interval]
  apply (div_le_iff₀ (by have := width_pos X; positivity)).2
  calc
    _ ≤ width X * (b * width X) := mul_le_mul_of_nonneg_left h (width_pos X).le
    _ = _ := by ring

/- After bounding the contribution of large primes, a large gcd must be divisible
by a high power of one of finitely many small primes. -/
private lemma eventually_gcd_tail (r k M₀ : ℕ) (c : ℤ) (hc : c ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (f g : ℤ[X]), f ≠ 0 → f.natDegree ≤ r →
      f.leadingCoeff.natAbs ≤ M₀ → g.natDegree = r → g.leadingCoeff = c →
      (∀ x ∈ interval X, (f.eval x).natAbs ≤ (2 * X + 1)^k) →
      frequency X (fun z => X ^ 2 < valueGcd f g z) < ε := by
  obtain ⟨M, hM, hlarge⟩ := eventually_largePrime_small r k (max M₀ c.natAbs)
    (ε/2) (by linarith)
  let S := (range (M+1)).filter Nat.Prime
  let R : ℝ := S.card * (r : ℝ)
  obtain ⟨L, hL⟩ := exists_nat_gt (R / (ε/4) + 1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hL₀ : 0 < L := by
    have hh : 0 ≤ R / (ε / 4) := by positivity
    exact_mod_cast (show (0 : ℝ) < L by linarith)
  have hL₁ : R / (L : ℝ) < ε/4 := by
    have hp : (0 : ℝ) < L := by exact_mod_cast hL₀
    apply (div_lt_iff₀ hp).2
    have hh := (div_lt_iff₀ (show 0 < ε/4 by linarith)).mp
      (show R / (ε/4) < (L : ℝ) by linarith)
    linarith
  obtain ⟨B, hb⟩ := block_roots r L c hc
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B (show 1 < (2 : ℕ) by decide)
  let T := ∏ p ∈ S, p ^ e
  have hsmall : Tendsto (fun X => R / width X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using inv_width.const_mul R
  filter_upwards [eventually_ge_atTop T, hlarge,
    (tendsto_order.mp hsmall).2 _ (show 0 < ε/4 by linarith)]
    with X hXT hlargeX hsmallX f g hf hfr hfc hgr hgc hsize
  have hg : g ≠ 0 := by
    intro heq
    simp [heq] at hgc
    exact hc hgc.symm
  have hlarge' := hlargeX f g hf hg hfr hgr.le
    (hfc.trans ((le_max_left _ _).trans hM)) (by rw [hgc]; exact (le_max_right _ _).trans hM) hsize
  let P (p : ℕ) (z : ℤ × ℤ) := p^e ∣ valueGcd f g z
  have hS : frequency X (fun z => ∃ p ∈ S, P p z) ≤ R / L + R / width X := by
    refine (frequency_union X S P).trans ?_
    have hbound (p : ℕ) (hp : p ∈ S) :
        frequency X (P p) ≤ (r : ℝ) / L + (r : ℝ) / width X := by
      have hprime := (mem_filter.mp hp).2
      have hq : B < p^e := he.trans_le (Nat.pow_le_pow_left hprime.two_le _)
      let Q (y : ℤ) := ((p^e : ℕ) : ℤ) ∣ g.eval y
      have hmono : frequency X (P p) ≤ frequency X (fun z => Q z.2) := by
        apply frequency_mono
        intro z hz
        exact ((gcd_dvd_iff (p^e) f g z).mp hz).2
      refine hmono.trans (frequency_snd_bound X (fun y : ℤ => ((p^e : ℕ) : ℤ) ∣ g.eval y)
        ((r : ℝ) / L + (r : ℝ) / width X) ?_)
      have hscale : (r : ℝ) * (width X / L + 1) =
          ((r : ℝ) / L + (r : ℝ) / width X) * width X := by
        rw [add_mul, div_mul_cancel₀ _ (width_pos X).ne']
        ring
      exact (block_root_bound (q := p^e) hL₀ (hb hq hgr hgc) X).trans_eq hscale
    calc
      _ ≤ ∑ _ ∈ S, ((r : ℝ) / L + (r : ℝ) / width X) := sum_le_sum hbound
      _ = _ := by simp [R, mul_div_assoc]
  have hsub : frequency X (fun z => X ^ 2 < valueGcd f g z) ≤
      frequency X (fun z => largePrime M f g z ∨ ∃ p ∈ S, P p z) := by
    apply frequency_mono
    intro z hz
    by_cases h : largePrime M f g z
    · exact Or.inl h
    · right
      by_contra! hpow
      let n := valueGcd f g z
      have hn : n ≠ 0 := by dsimp [n]; omega
      have hs : n.primeFactors ⊆ S := by
        intro p hp
        obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        have hpM : p ≤ M := le_of_not_gt fun h' => h ⟨p,h',hpp,hpd⟩
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩
      have hle : n ≤ T := by
        rw [Nat.prod_primeFactors_pow_factorization hn]
        refine (prod_le_prod' (fun p hp => ?_)).trans
          (prod_le_prod_of_subset_of_one_le' hs (fun p hp _ =>
            Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos))
        exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
          (le_of_lt (by
            have hh := hpow p (hs hp)
            exact lt_of_not_ge (fun hh' => hh
              (((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hn).2 hh'))))
      have hh : X ≤ X^2 := by cases X <;> simp [pow_two]
      exact (not_lt_of_ge (hle.trans (hXT.trans hh))) hz
  have hunion : frequency X (fun z => largePrime M f g z ∨ ∃ p ∈ S, P p z) ≤
      frequency X (largePrime M f g) + frequency X (fun z => ∃ p ∈ S, P p z) := by
    let A (i : ℕ) (z : ℤ × ℤ) := if i = 0 then largePrime M f g z else ∃ p ∈ S, P p z
    simpa [A] using frequency_union X ({0,1} : Finset ℕ) A
  linarith [hsub.trans hunion]

private lemma abs_of_mem_interval {X : ℕ} {x : ℤ} (hx : x ∈ interval X) : x.natAbs ≤ X := by
  have hh := abs_le.mpr (mem_Icc.mp hx)
  rw [Int.abs_eq_natAbs] at hh
  exact_mod_cast hh

private lemma eventually_fixed_eval (f : ℤ[X]) :
    ∀ᶠ X : ℕ in atTop, ∀ x ∈ interval X, (f.eval x).natAbs ≤ (2 * X + 1)^(f.natDegree + 1) := by
  let S := range (f.natDegree + 1)
  let A := ∑ i ∈ S, (f.coeff i).natAbs
  filter_upwards [eventually_ge_atTop A] with X hX x hx
  let N := 2 * X + 1
  have hn : 0 < N := by dsimp [N]; omega
  have hx' : x.natAbs ≤ N := (abs_of_mem_interval hx).trans (by dsimp [N]; omega)
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ S, (f.coeff i * x ^ i).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ i ∈ S, (f.coeff i).natAbs * N ^ f.natDegree := by
      apply sum_le_sum
      intro i hi
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hx' _).trans
        (Nat.pow_le_pow_right hn (by have := mem_range.mp hi; omega)))
    _ = A * N^f.natDegree := by rw [sum_mul]
    _ ≤ N^(f.natDegree+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (hX.trans (by dsimp [N]; omega))

private lemma specialize_degree {r : ℕ} (c : Fin (r+1) → ℤ)
    (hc : c (Fin.last r) ≠ 0) (a : ℤ) :
    (specialize c a).natDegree = r ∧ (specialize c a).leadingCoeff = c (Fin.last r) := by
  have hdeg : (specialize c a).natDegree ≤ r := by
    unfold specialize
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.isLt; omega)
  have hcoeff : (specialize c a).coeff r = c (Fin.last r) := by
    unfold specialize
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_eq_single (Fin.last r)]
    · simp
    · intro i _ hi
      have hh : i.val ≠ r := fun hv => hi (Fin.ext hv)
      simp [Ne.symm hh]
    · simp
  have h := natDegree_eq_of_le_of_coeff_ne_zero hdeg (hcoeff ▸ hc)
  exact ⟨h, by rw [leadingCoeff, h, hcoeff]⟩

private lemma eventually_specialize_eval {r : ℕ} (c : Fin (r+1) → ℤ) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℤ, |a| ≤ (X : ℤ) →
      ∀ x ∈ interval X, ((specialize c a).eval x).natAbs ≤ (2 * X+1)^(r+1) := by
  let A := ∑ i : Fin (r+1), (c i).natAbs
  filter_upwards [eventually_ge_atTop A] with X hX a ha x hx
  let N := 2 * X + 1
  have hle : X ≤ N := by dsimp [N]; omega
  have ha' : a.natAbs ≤ N := by
    apply le_trans _ hle
    rw [Int.abs_eq_natAbs] at ha
    exact_mod_cast ha
  have hx' : x.natAbs ≤ N := (abs_of_mem_interval hx).trans hle
  unfold specialize
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  calc
    _ ≤ ∑ i : Fin (r+1), (c i * a ^ (r-i.val) * x ^ i.val).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ i : Fin (r+1), (c i).natAbs * N^r := by
      apply sum_le_sum
      intro i _
      simp only [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
      have h := Nat.mul_le_mul (Nat.pow_le_pow_left ha' (r-i.val))
        (Nat.pow_le_pow_left hx' i.val)
      rw [← pow_add, Nat.sub_add_cancel (by have := i.isLt; omega)] at h
      exact Nat.mul_le_mul_left _ h
    _ = A * N^r := by rw [sum_mul]
    _ ≤ N^(r+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (hX.trans hle)

private lemma exactAt_eq {f g : ℤ[X]} {d : ℕ} (hd : d ≠ 0) (z : ℤ × ℤ) (p : ℕ)
    (hp : p.Prime) (hz : valueGcd f g z = d) : exactAt f g d p z := by
  unfold exactAt
  rw [hz, hp.pow_dvd_iff_le_factorization hd, hp.pow_dvd_iff_le_factorization hd]
  omega

private lemma eq_of_exactAt {f g : ℤ[X]} {d M : ℕ} (hd : d ≠ 0) (hM : d ≤ M)
    (z : ℤ × ℤ) (h : ∀ p : {p : ℕ // p.Prime}, p.val ≤ M → exactAt f g d p.val z)
    (hlarge : ¬ largePrime M f g z) : valueGcd f g z = d := by
  let n := valueGcd f g z
  have hn : n ≠ 0 := by
    intro hz
    obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (M+1)
    exact hlarge ⟨p, by omega, hpp, by change p ∣ n; simp [hz]⟩
  apply Nat.factorization_inj (x₁ := n) (x₂ := d) hn hd
  ext p
  by_cases hp : p.Prime
  · by_cases hpM : p ≤ M
    · have h' := h ⟨p,hp⟩ hpM
      unfold exactAt at h'
      change p ^ d.factorization p ∣ n ∧ ¬ p ^ (d.factorization p + 1) ∣ n at h'
      rw [hp.pow_dvd_iff_le_factorization hn, hp.pow_dvd_iff_le_factorization hn] at h'
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hlarge ⟨p, by omega, hp, h⟩),
        Nat.factorization_eq_zero_of_not_dvd (fun h => hpM ((Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h).trans hM))]
  · rw [Nat.factorization_eq_zero_of_not_prime n hp, Nat.factorization_eq_zero_of_not_prime d hp]

private lemma tendsto_gcd (f g : ℤ[X]) (r : ℕ) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfr : f.natDegree ≤ r) (hgr : g.natDegree ≤ r) (d : ℕ) (hd : d ≠ 0) :
    Tendsto (fun X => frequency X (fun z => valueGcd f g z = d)) atTop
      (𝓝 (∏' p : {p : ℕ // p.Prime}, localMass f g d p.val)) := by
  let mass (p : {p : ℕ // p.Prime}) := localMass f g d p.val
  have hm (p : {p : ℕ // p.Prime}) : 0 ≤ mass p ∧ mass p ≤ 1 := by
    have h := tendsto_finite_events f g d {p}
    simp only [prod_singleton] at h
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall fun X =>
      frequency_nonneg X _),
      le_of_tendsto_of_tendsto h tendsto_const_nhds (Eventually.of_forall fun X => frequency_le_one X _)⟩
  let products (S : Finset {p : ℕ // p.Prime}) := ∏ p ∈ S, mass p
  have hanti : Antitone products := by
    intro s t hst
    exact prod_le_prod_of_subset_of_le_one hst
      (fun p _ => (hm p).1) (fun p _ _ => (hm p).2)
  have hbelow : BddBelow (Set.range products) := ⟨0, by
    rintro _ ⟨s,rfl⟩
    exact prod_nonneg (fun p _ => (hm p).1)⟩
  have hprod : HasProd mass (sInf (Set.range products)) :=
    tendsto_atTop_isGLB hanti (isGLB_csInf (Set.range_nonempty _) hbelow)
  have hprod' : Tendsto products atTop (𝓝 (∏' p, mass p)) := hprod.tprod_eq ▸ hprod
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hprod' (ε/3) (by linarith))
  obtain ⟨M, hM, hsmall⟩ := eventually_largePrime_small r (f.natDegree+1)
    (max d (max f.leadingCoeff.natAbs g.leadingCoeff.natAbs)) (ε/3) (by linarith)
  let small := (range (M+1)).filter Nat.Prime
  let e : (↥small) ↪ {p : ℕ // p.Prime} :=
    ⟨fun p => ⟨p.val, (mem_filter.mp p.property).2⟩,
      fun p q hpq => Subtype.ext (congrArg (fun q : {p : ℕ // p.Prime} => q.val) hpq)⟩
  let S := S₀ ∪ small.attach.map e
  have hmem (p : {p : ℕ // p.Prime}) (hp : p.val ≤ M) : p ∈ S := by
    apply mem_union_right
    apply Finset.mem_map.mpr
    refine ⟨⟨p.val, mem_filter.mpr ⟨mem_range.mpr (by omega), p.property⟩⟩, mem_attach _ _, ?_⟩
    exact Subtype.ext rfl
  have hprodS := hS₀ S (show S₀ ≤ S from subset_union_left)
  have hfinite := Metric.tendsto_nhds.mp (tendsto_finite_events f g d S) (ε/3) (by linarith)
  filter_upwards [hfinite, hsmall, eventually_fixed_eval f] with X hX hprime hsize
  have herror := hprime f g hf hg hfr hgr
    ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) hsize
  let P (z : ℤ × ℤ) := valueGcd f g z = d
  let Q (z : ℤ × ℤ) := ∀ p ∈ S, exactAt f g d p.val z
  have hPQ : ∀ z, P z → Q z := fun z hz p _ => exactAt_eq hd z p.val p.property hz
  have hgap : frequency X Q - frequency X P ≤ frequency X (largePrime M f g) := by
    rw [← frequency_diff X hPQ]
    apply frequency_mono
    intro z hz
    by_contra hl
    exact hz.2 (eq_of_exactAt hd ((le_max_left _ _).trans hM) z
      (fun p hp => hz.1 p (hmem p hp)) hl)
  have hmon := frequency_mono X hPQ
  rw [Real.dist_eq] at hprodS hX ⊢
  apply abs_lt.mpr
  constructor <;> linarith [(abs_lt.mp hprodS).1, (abs_lt.mp hprodS).2,
    (abs_lt.mp hX).1, (abs_lt.mp hX).2]

theorem OMA.solution : type_of% @OMA.S_mo_362145.main := by
  constructor
  · intro f g r hr hf hg _
    have hf' : f ≠ 0 := by
      intro h
      simp [h] at hf
      omega
    have hg' : g ≠ 0 := by
      intro h
      simp [h] at hg
      omega
    constructor
    · intro d hd
      exact tendsto_gcd f g r hf' hg' hf.le hg.le d (Nat.ne_of_gt hd)
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_fixed_eval f,
        eventually_gcd_tail r (f.natDegree+1) f.leadingCoeff.natAbs g.leadingCoeff
          (leadingCoeff_ne_zero.mpr hg') ε hε] with X he htail
      simpa [Real.dist_eq, abs_of_nonneg (frequency_nonneg X _)] using
        htail f g hf' hf.le le_rfl hg rfl he
  · intro r c _ hc ε hε
    filter_upwards [eventually_specialize_eval c,
      eventually_gcd_tail r (r+1) (c (Fin.last r)).natAbs (c (Fin.last r)) hc ε hε]
      with X he htail a b _ ha _
    obtain ⟨hfa, hca⟩ := specialize_degree c hc a
    obtain ⟨hgb, hcb⟩ := specialize_degree c hc b
    have hf : specialize c a ≠ 0 := leadingCoeff_ne_zero.mp (hca ▸ hc)
    exact htail _ _ hf hfa.le (by rw [hca]) hgb hcb (he a ha)
