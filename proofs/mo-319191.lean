import OMAStatements.S_mo_319191
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace OMA.S_mo_319191_sol

open OMA.S_mo_319191

private lemma matrix_ext {g h : SL2Z} (ha : g.a = h.a) (hb : g.b = h.b)
    (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g
  cases h
  congr

local instance : Group SL2Z where
  mul := SL2Z.mul
  one := SL2Z.one
  inv := SL2Z.inv
  mul_assoc g h i := by
    change SL2Z.mul (SL2Z.mul g h) i = SL2Z.mul g (SL2Z.mul h i)
    apply matrix_ext <;> simp [SL2Z.mul] <;> ring
  one_mul g := by
    change SL2Z.mul SL2Z.one g = g
    apply matrix_ext <;> simp [SL2Z.mul, SL2Z.one]
  mul_one g := by
    change SL2Z.mul g SL2Z.one = g
    apply matrix_ext <;> simp [SL2Z.mul, SL2Z.one]
  inv_mul_cancel g := by
    change SL2Z.mul (SL2Z.inv g) g = SL2Z.one
    have h := g.det_eq
    apply matrix_ext <;> simp [SL2Z.mul, SL2Z.one, SL2Z.inv] <;> linarith

private def gamma (M : ℕ) : Subgroup SL2Z where
  carrier := {g | InGamma0 M g}
  one_mem' := by change (M : ℤ) ∣ 0; exact dvd_zero _
  mul_mem' {g h} hg hh := by
    change (M : ℤ) ∣ g.c at hg
    change (M : ℤ) ∣ h.c at hh
    change (M : ℤ) ∣ g.c * h.a + g.d * h.c
    exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _)
  inv_mem' {g} hg := by
    change (M : ℤ) ∣ -g.c
    exact dvd_neg.mpr hg

private lemma gamma_le {M N : ℕ} (h : N ∣ M) : gamma M ≤ gamma N :=
  fun _ hg => dvd_trans (Int.natCast_dvd_natCast.mpr h) hg

private lemma factor_ne (g : SL2Z) {z : ℂ} (hz : 0 < z.im) : jFactor g z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [jFactor, Complex.mul_im] at hi
  have hc : g.c = 0 := hi.resolve_right hz.ne'
  have hr := congrArg Complex.re h
  simp [jFactor, hc] at hr
  have hd : g.d = 0 := by exact_mod_cast hr
  have hd' := g.det_eq
  simp [hc, hd] at hd'

private lemma mobius_pos (g : SL2Z) {z : ℂ} (hz : 0 < z.im) : 0 < (mobius g z).im := by
  rw [mobius, Complex.div_im]
  have hdet : (g.a : ℝ) * (g.d : ℝ) - (g.b : ℝ) * (g.c : ℝ) = 1 := by
    exact_mod_cast g.det_eq
  have he :
      ((g.a : ℂ) * z + (g.b : ℂ)).im * (jFactor g z).re -
        ((g.a : ℂ) * z + (g.b : ℂ)).re * (jFactor g z).im = z.im := by
    simp [jFactor, Complex.mul_im, Complex.mul_re]
    linear_combination z.im * hdet
  rw [← sub_div, he]
  exact div_pos hz (Complex.normSq_pos.mpr (factor_ne g hz))

private def row (a b : ℤ) (z : ℂ) : ℂ := (a : ℂ) * z + (b : ℂ)

private lemma row_mul (a b : ℤ) (g : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    row a b (mobius g z) * jFactor g z =
      row (a * g.a + b * g.c) (a * g.b + b * g.d) z := by
  have h := factor_ne g hz
  simp only [row, mobius, Int.cast_add, Int.cast_mul]
  field_simp [h]
  unfold jFactor
  ring

private lemma factor_mul (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    jFactor (g * h) z = jFactor g (mobius h z) * jFactor h z :=
  (row_mul g.c g.d h hz).symm

private lemma mobius_mul (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    mobius (g * h) z = mobius g (mobius h z) := by
  change mobius (g * h) z = row g.a g.b (mobius h z) / jFactor g (mobius h z)
  apply (eq_div_iff (factor_ne g (mobius_pos h hz))).2
  apply mul_right_cancel₀ (factor_ne h hz)
  rw [mul_assoc, ← factor_mul g h hz, row_mul g.a g.b h hz]
  exact div_mul_cancel₀ _ (factor_ne (g * h) hz)

private lemma slash_mul (k : ℤ) (f : ℂ → ℂ) (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    slash k (fun w => slash k f g w) h z = slash k f (g * h) z := by
  simp only [slash, mobius_mul g h hz, factor_mul g h hz, mul_zpow]
  ring

private lemma slash_one (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : slash k f 1 z = f z := by
  change slash k f SL2Z.one z = f z
  simp [slash, mobius, jFactor, SL2Z.one]

private def rel (M : ℕ) (g h : SL2Z) : Prop := g * h⁻¹ ∈ gamma M

private lemma rel_refl (M : ℕ) (g : SL2Z) : rel M g g := by
  simp [rel]

private lemma rel_symm {M : ℕ} {g h : SL2Z} (hr : rel M g h) : rel M h g := by
  have hh := (gamma M).inv_mem hr
  simpa [rel, mul_inv_rev] using hh

private lemma rel_trans {M : ℕ} {g h i : SL2Z} (h₁ : rel M g h) (h₂ : rel M h i) :
    rel M g i := by
  have hh := (gamma M).mul_mem h₁ h₂
  simpa [rel, mul_assoc] using hh

private lemma rel_shift (M : ℕ) (g h t : SL2Z) : rel M (g * t) (h * t) ↔ rel M g h := by
  simp [rel, mul_inv_rev, mul_assoc]

private lemma unique_rep {M N : ℕ} {R : List SL2Z} (hR : IsRightTransversal M N R)
    {g r s : SL2Z} (hg : g ∈ gamma N) (hr : r ∈ R) (hs : s ∈ R)
    (hgr : rel M g r) (hgs : rel M g s) : r = s :=
  (hR.2.2 g hg).unique ⟨hr, hgr⟩ ⟨hs, hgs⟩

private lemma same_rep {M N : ℕ} {R : List SL2Z} (hR : IsRightTransversal M N R)
    {r s : SL2Z} (hr : r ∈ R) (hs : s ∈ R) (h : rel M r s) : r = s :=
  unique_rep hR (hR.1 r hr) hr hs (rel_refl M r) h

private noncomputable def pick {M N : ℕ} {R : List SL2Z} (hR : IsRightTransversal M N R)
    (g : SL2Z) (hg : g ∈ gamma N) : SL2Z :=
  Classical.choose (hR.2.2 g hg).exists

private lemma pick_spec {M N : ℕ} {R : List SL2Z} (hR : IsRightTransversal M N R)
    (g : SL2Z) (hg : g ∈ gamma N) : pick hR g hg ∈ R ∧ rel M g (pick hR g hg) :=
  Classical.choose_spec (hR.2.2 g hg).exists

private lemma slash_rel {k : ℤ} {M : ℕ} {f : ℂ → ℂ} (hf : IsWeightKInvariant k M f)
    {g r : SL2Z} (h : rel M g r) {z : ℂ} (hz : 0 < z.im) :
    slash k f g z = slash k f r z := by
  calc
    slash k f g z = slash k f ((g * r⁻¹) * r) z := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = slash k (fun w => slash k f (g * r⁻¹) w) r z := (slash_mul k f _ _ hz).symm
    _ = slash k f r z := by
      unfold slash
      congr 1
      exact hf _ h _ (mobius_pos r hz)

private lemma compare_sums {A : Type*} [AddCommMonoid A] {M N : ℕ} {R S : List SL2Z}
    (hR : IsRightTransversal M N R) (hS : IsRightTransversal M N S)
    (t : SL2Z) (ht : t ∈ gamma N) (F G : SL2Z → A)
    (he : ∀ r ∈ R, ∀ s ∈ S, rel M (r * t) s → F r = G s) :
    (R.map F).sum = (S.map G).sum := by
  classical
  rw [← List.sum_toFinset _ hR.2.1, ← List.sum_toFinset _ hS.2.1]
  have hg (r : SL2Z) (hr : r ∈ R.toFinset) : r * t ∈ gamma N :=
    (gamma N).mul_mem (hR.1 r (List.mem_toFinset.mp hr)) ht
  refine Finset.sum_bij (fun r hr => pick hS (r * t) (hg r hr)) ?_ ?_ ?_ ?_
  · intro r hr
    exact List.mem_toFinset.mpr (pick_spec hS _ (hg r hr)).1
  · intro r hr s hs hrs
    have h₁ := (pick_spec hS _ (hg r hr)).2
    have h₂ := (pick_spec hS _ (hg s hs)).2
    rw [hrs] at h₁
    exact same_rep hR (List.mem_toFinset.mp hr) (List.mem_toFinset.mp hs)
      ((rel_shift M r s t).mp (rel_trans h₁ (rel_symm h₂)))
  · intro s hs
    have hst := (gamma N).mul_mem (hS.1 s (List.mem_toFinset.mp hs)) ((gamma N).inv_mem ht)
    obtain ⟨r, hr, hsr⟩ := (hR.2.2 (s * t⁻¹) hst).exists
    have hr' := List.mem_toFinset.mpr hr
    refine ⟨r, hr', ?_⟩
    have h : rel M s (r * t) := by
      simpa [mul_assoc] using (rel_shift M (s * t⁻¹) r t).mpr hsr
    exact unique_rep hS (hg r hr') (pick_spec hS _ (hg r hr')).1
      (List.mem_toFinset.mp hs) (pick_spec hS _ (hg r hr')).2 (rel_symm h)
  · intro r hr
    exact he _ (List.mem_toFinset.mp hr) _ (pick_spec hS _ (hg r hr)).1
      (pick_spec hS _ (hg r hr)).2

private lemma slash_sum (k : ℤ) (R : List SL2Z) (F : SL2Z → ℂ → ℂ) (g : SL2Z) (z : ℂ) :
    slash k (fun w => (R.map (fun r => F r w)).sum) g z =
      (R.map (fun r => slash k (F r) g z)).sum := by
  unfold slash
  induction R with
  | nil => simp
  | cons r R ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma trace_invariant {N M : ℕ} {R : List SL2Z} (hR : IsRightTransversal M N R)
    (k : ℤ) (f : ℂ → ℂ) (hf : IsWeightKInvariant k M f) :
    IsWeightKInvariant k N (traceOp k R f) := by
  intro t ht z hz
  change slash k (fun w => (R.map (fun r => slash k f r w)).sum) t z = _
  rw [slash_sum k R (fun r w => slash k f r w)]
  exact compare_sums hR hR t ht _ _ fun r _ s _ h =>
    (slash_mul k f r t hz).trans (slash_rel hf h hz)

private lemma sum_const {A B : Type*} [AddCommMonoid B] (R : List A) (c : B) :
    (R.map (fun _ => c)).sum = R.length • c := by
  induction R <;> simp [*, succ_nsmul, add_comm]

private lemma trace_scaling {N M : ℕ} {R : List SL2Z} (hR : IsRightTransversal M N R)
    (k : ℤ) (g : ℂ → ℂ) (hg : IsWeightKInvariant k N g) (z : ℂ) (hz : 0 < z.im) :
    traceOp k R g z = (R.length : ℂ) * g z := by
  unfold traceOp
  rw [List.map_congr_left (fun r hr => hg r (hR.1 r hr) z hz), sum_const, nsmul_eq_mul]

private lemma trace_projection {N M : ℕ} {R : List SL2Z} (hR : IsRightTransversal M N R)
    (k₁ k₂ : ℤ) (f g : ℂ → ℂ) (hg : IsWeightKInvariant k₂ N g)
    (z : ℂ) (hz : 0 < z.im) :
    traceOp (k₁ + k₂) R (fun w => f w * g w) z = traceOp k₁ R f z * g z := by
  have he (r : SL2Z) (hr : r ∈ R) :
      slash (k₁ + k₂) (fun w => f w * g w) r z = slash k₁ f r z * g z := by
    rw [← hg r (hR.1 r hr) z hz]
    simp only [slash, neg_add, zpow_add₀ (factor_ne r hz)]
    ring
  unfold traceOp
  rw [List.map_congr_left he]
  clear he hR
  induction R <;> simp [add_mul, *]

private lemma trace_independent {N M : ℕ} {R S : List SL2Z}
    (hR : IsRightTransversal M N R) (hS : IsRightTransversal M N S) :
    R.length = S.length ∧
    ∀ (k : ℤ) (f : ℂ → ℂ), IsWeightKInvariant k M f →
      ∀ z : ℂ, 0 < z.im → traceOp k R f z = traceOp k S f z := by
  constructor
  · simpa [sum_const, nsmul_eq_mul] using
      compare_sums hR hS 1 ((gamma N).one_mem) (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ))
        (fun _ _ _ _ _ => rfl)
  · intro k f hf z hz
    exact compare_sums hR hS 1 ((gamma N).one_mem) _ _ fun r _ s _ h =>
      slash_rel hf (show rel M r s by simpa only [mul_one] using h) hz

private lemma trace_nonmultiplicative {N M : ℕ} {R : List SL2Z}
    (hR : IsRightTransversal M N R) (h : 2 ≤ R.length) :
    ∃ (f g : ℂ → ℂ), IsWeightKInvariant 0 M f ∧ IsWeightKInvariant 0 M g ∧
      ∀ z : ℂ, 0 < z.im →
        traceOp 0 R (fun w => f w * g w) z ≠ traceOp 0 R f z * traceOp 0 R g z := by
  have hi (d : ℕ) : IsWeightKInvariant 0 d (fun _ => 1) := by
    intro g _ z _
    simp [slash]
  refine ⟨fun _ => 1, fun _ => 1, hi M, hi M, ?_⟩
  intro z hz
  simp only [mul_one, trace_scaling hR 0 _ (hi N) z hz]
  intro he
  have he' : R.length = R.length * R.length := by exact_mod_cast he
  nlinarith

private lemma peel {K : ℕ} {u r : SL2Z} (hu : u ∈ gamma K) : rel K (u * r) r := by
  have h : rel K u 1 := by simpa [rel] using hu
  simpa only [one_mul] using (rel_shift K u 1 r).mpr h

private lemma product_transversal {N K M : ℕ} (hNK : N ∣ K) (hKM : K ∣ M)
    {R S : List SL2Z} (hR : IsRightTransversal M K R) (hS : IsRightTransversal K N S) :
    IsRightTransversal M N (R.flatMap (fun u => S.map (fun r => u * r))) := by
  have pair_eq {u v r s : SL2Z} (hu : u ∈ R) (hv : v ∈ R) (hr : r ∈ S) (hs : s ∈ S)
      (he : u * r = v * s) : u = v := by
    have h₁ : rel K (u * r) r := peel (hR.1 u hu)
    have h₂ : rel K (v * s) s := peel (hR.1 v hv)
    rw [he] at h₁
    have hrs := same_rep hS hr hs (rel_trans (rel_symm h₁) h₂)
    exact mul_right_cancel (by simpa only [hrs] using he)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, hu, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    exact (gamma N).mul_mem (gamma_le hNK (hR.1 u hu)) (hS.1 r hr)
  · rw [List.nodup_flatMap]
    refine ⟨?_, hR.2.1.pairwise_of_forall_ne ?_⟩
    · intro u _
      exact hS.2.1.map (fun _ _ h => mul_left_cancel h)
    · intro u hu v hv hne
      change List.Disjoint (S.map (fun r => u * r)) (S.map (fun r => v * r))
      rw [List.disjoint_iff_ne]
      intro x hx y hy he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      exact hne (pair_eq hu hv hr hs he)
  · intro g hg
    obtain ⟨r, ⟨hr, hgr⟩, _⟩ := hS.2.2 g hg
    obtain ⟨u, ⟨hu, hgu⟩, _⟩ := hR.2.2 (g * r⁻¹) hgr
    have hgur : rel M g (u * r) := by
      simpa [mul_assoc] using (rel_shift M (g * r⁻¹) u r).mpr hgu
    refine ⟨u * r, ⟨List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨r, hr, rfl⟩⟩, hgur⟩, ?_⟩
    rintro x ⟨hx, hgx⟩
    obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hgs : rel K g s := rel_trans (gamma_le hKM hgx) (peel (hR.1 v hv))
    have hsr := unique_rep hS hg hs hr hgs hgr
    subst s
    have hgv : rel M (g * r⁻¹) v := by
      simpa [mul_assoc] using (rel_shift M g (v * r) r⁻¹).mpr hgx
    rw [unique_rep hR hgr hv hu hgv hgu]

private lemma sum_products (R S : List SL2Z) (F : SL2Z → ℂ) :
    ((R.flatMap (fun u => S.map (fun r => u * r))).map F).sum =
      (R.map (fun u => (S.map (fun r => F (u * r))).sum)).sum := by
  induction R with
  | nil => rfl
  | cons u R ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, Function.comp_def, ih]

private lemma trace_tower {N K M : ℕ} (hNK : N ∣ K) (hKM : K ∣ M)
    {R S : List SL2Z} (hR : IsRightTransversal M K R) (hS : IsRightTransversal K N S) :
    let T := R.flatMap (fun u => S.map (fun r => SL2Z.mul u r))
    IsRightTransversal M N T ∧
      ∀ (k : ℤ) (f : ℂ → ℂ) (z : ℂ), 0 < z.im →
        traceOp k S (traceOp k R f) z = traceOp k T f z := by
  refine ⟨product_transversal hNK hKM hR hS, ?_⟩
  intro k f z hz
  change (S.map (fun r => slash k (fun w => (R.map (fun u => slash k f u w)).sum) r z)).sum =
    ((R.flatMap (fun u => S.map (fun r => u * r))).map (fun r => slash k f r z)).sum
  rw [sum_products]
  simp_rw [slash_sum k R (fun u w => slash k f u w), slash_mul k f _ _ hz]
  classical
  simp_rw [← List.sum_toFinset _ hR.2.1, ← List.sum_toFinset _ hS.2.1]
  exact Finset.sum_comm

private def ST (j : ℕ) : SL2Z := SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ))

private lemma canonical_eq (p : ℕ) :
    canonicalPrimeTransversal p = SL2Z.one :: (List.range p).map ST := by
  have h (l : List ℕ) :
      l.flatMap (fun n : ℕ => [(n : ℤ)]) = l.map (fun n : ℕ => (n : ℤ)) := by
    induction l <;> simp [*]
  simp [canonicalPrimeTransversal, List.bind_eq_flatMap, h, List.map_map, ST, Function.comp_def]

private lemma prime_trace (p : ℕ) (hp : p ≠ 0) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    traceOp k (canonicalPrimeTransversal p) f z =
      f z + ∑ j ∈ Finset.range p, frickeAlg k p f ((z + (j : ℂ)) / (p : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [traceOp, canonical_eq, List.map_cons, List.sum_cons, List.map_map]
  have h₁ : slash k f SL2Z.one z = f z := by
    simp [slash, mobius, jFactor, SL2Z.one]
  rw [h₁, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h₂ : (p : ℂ) * ((z + (j : ℂ)) / (p : ℂ)) = z + (j : ℂ) := by
    rw [mul_comm, div_mul_cancel₀ _ hp0]
  simp [ST, frickeAlg, h₂, slash, mobius, jFactor, SL2Z.mul, SL2Z.S, SL2Z.Tpow]

private lemma shift_im {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) (j : ℕ) :
    0 < ((z + (j : ℂ)) / (p : ℂ)).im := by
  have h := Complex.div_ofReal_im (z + (j : ℂ)) (p : ℝ)
  simp only [Complex.ofReal_natCast, Complex.add_im, Complex.natCast_im, add_zero] at h
  rw [h]
  exact div_pos hz (Nat.cast_pos.mpr hp)

private lemma fourier_trace (p : ℕ) (hp : Nat.Prime p) (k : ℤ) (L : ℕ)
    (a b : ℕ → ℂ) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im → f z = ∑ n ∈ Finset.range (L + 1), a n * fourierMode n z)
    (hW : ∀ z : ℂ, 0 < z.im →
      frickeAlg k p f z = ∑ n ∈ Finset.range (p * L + 1), b n * fourierMode n z)
    (z : ℂ) (hz : 0 < z.im) :
    traceOp k (canonicalPrimeTransversal p) f z =
      ∑ m ∈ Finset.range (L + 1), (a m + (p : ℂ) * b (p * m)) * fourierMode m z := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let t : ℂ := 2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)
  let ξ := Complex.exp t
  have hξ : IsPrimitiveRoot ξ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hgeom (n : ℕ) :
      ∑ j ∈ Finset.range p, (ξ ^ n) ^ j = if p ∣ n then (p : ℂ) else 0 := by
    by_cases hn : p ∣ n
    · simp [hn, (hξ.pow_eq_one_iff_dvd n).2 hn]
    · have hne : ξ ^ n - 1 ≠ 0 := sub_ne_zero.mpr ((hξ.pow_eq_one_iff_dvd n).not.mpr hn)
      have hpow : (ξ ^ n) ^ p = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
      have hmul := geom_sum_mul (ξ ^ n) p
      rw [hpow, sub_self] at hmul
      rw [if_neg hn]
      exact (mul_eq_zero.mp hmul).resolve_right hne
  have hshift (n j : ℕ) :
      fourierMode n ((z + (j : ℂ)) / (p : ℂ)) =
        Complex.exp (t * n * z) * (ξ ^ n) ^ j := by
    rw [show (ξ ^ n) ^ j = Complex.exp ((j : ℂ) * ((n : ℂ) * t)) by
      simp only [ξ, Complex.exp_nat_mul]]
    rw [← Complex.exp_add]
    unfold fourierMode t
    congr 1
    ring
  have hsum (n : ℕ) :
      ∑ j ∈ Finset.range p, b n * fourierMode n ((z + (j : ℂ)) / (p : ℂ)) =
        b n * Complex.exp (t * n * z) * (if p ∣ n then (p : ℂ) else 0) := by
    simp only [hshift, ← mul_assoc, Finset.mul_sum, ← hgeom]
  rw [prime_trace p hp.ne_zero, hf z hz]
  simp_rw [hW _ (shift_im hp.pos hz _)]
  rw [Finset.sum_comm]
  simp_rw [hsum]
  have hfilter :
      (∑ n ∈ Finset.range (p * L + 1), b n * Complex.exp (t * n * z) *
        (if p ∣ n then (p : ℂ) else 0)) =
      ∑ n ∈ (Finset.range (p * L + 1)).filter (fun n => p ∣ n),
        b n * Complex.exp (t * n * z) * (p : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [hfilter]
  have hreindex :
      (∑ m ∈ Finset.range (L + 1), (p : ℂ) * b (p * m) * fourierMode m z) =
      ∑ n ∈ (Finset.range (p * L + 1)).filter (fun n => p ∣ n),
        b n * Complex.exp (t * n * z) * (p : ℂ) := by
    refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p hm')), ⟨m, rfl⟩⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hp.pos hij
    · intro n hn
      obtain ⟨hn, m, rfl⟩ := Finset.mem_filter.mp hn
      have hm : p * m ≤ p * L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left hm hp.pos)), rfl⟩
    · intro m _
      have ht : t * ((p * m : ℕ) : ℂ) * z = 2 * (Real.pi : ℂ) * Complex.I * m * z := by
        dsimp [t]
        push_cast
        field_simp [hp0]
      rw [ht, fourierMode]
      ring
  rw [← hreindex, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

private lemma prime_transversal (p : ℕ) (hp : Nat.Prime p) :
    IsRightTransversal p 1 (canonicalPrimeTransversal p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [canonical_eq]
  have hrel (δ : SL2Z) (j : ℕ) :
      rel p δ (ST j) ↔ (δ.c : ZMod p) * (j : ZMod p) = (δ.d : ZMod p) := by
    change InGamma0 p (SL2Z.mul δ (SL2Z.inv (ST j))) ↔ _
    have h : (SL2Z.mul δ (SL2Z.inv (ST j))).c = δ.c * (j : ℤ) - δ.d := by
      simp [ST, SL2Z.mul, SL2Z.inv, SL2Z.S, SL2Z.Tpow, sub_eq_add_neg]
    unfold InGamma0
    rw [h, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  have hinj : Function.Injective ST := by
    intro i j h
    have hd := congrArg SL2Z.d h
    simp [ST, SL2Z.mul, SL2Z.S, SL2Z.Tpow] at hd
    exact_mod_cast hd
  refine ⟨fun _ _ => one_dvd _, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_range.map hinj⟩
    intro h
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h
    have hc := congrArg SL2Z.c hj
    simp [ST, SL2Z.mul, SL2Z.S, SL2Z.Tpow, SL2Z.one] at hc
  · intro δ _
    change ∃! r, r ∈ SL2Z.one :: (List.range p).map ST ∧ rel p δ r
    have h₁ : rel p δ SL2Z.one ↔ (δ.c : ZMod p) = 0 := by
      change δ * (1 : SL2Z)⁻¹ ∈ gamma p ↔ _
      rw [inv_one, mul_one]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd δ.c p).symm
    by_cases hc : (δ.c : ZMod p) = 0
    · refine ⟨SL2Z.one, ⟨List.mem_cons_self, h₁.mpr hc⟩, ?_⟩
      rintro r ⟨hr, hδr⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      have hd : (δ.d : ZMod p) = 0 := by
        simpa [hc] using ((hrel δ j).mp hδr).symm
      have hdet := congrArg (fun x : ℤ => (x : ZMod p)) δ.det_eq
      push_cast at hdet
      simp [hc, hd] at hdet
    · let u : ZMod p := (δ.c : ZMod p)⁻¹ * (δ.d : ZMod p)
      let j : ℕ := u.val
      have hj : j < p := ZMod.val_lt _
      have hju : (j : ZMod p) = u := ZMod.natCast_zmod_val u
      refine ⟨ST j, ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
        (hrel δ j).mpr ?_⟩, ?_⟩
      · rw [hju]
        simp [u, ← mul_assoc, mul_inv_cancel₀ hc]
      · rintro r ⟨hr, hδr⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hc (h₁.mp hδr)).elim
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        have h := congrArg (fun x : ZMod p => (δ.c : ZMod p)⁻¹ * x) ((hrel δ i).mp hδr)
        have hiu : (i : ZMod p) = u := by simpa [u, ← mul_assoc, inv_mul_cancel₀ hc] using h
        have hiv := congrArg ZMod.val hiu
        rw [ZMod.val_natCast_of_lt (List.mem_range.mp hi)] at hiv
        exact congrArg ST hiv

end OMA.S_mo_319191_sol

open OMA.S_mo_319191_sol in
theorem OMA.solution : type_of% @OMA.S_mo_319191.main := by
  refine ⟨?_, ?_, ?_, ?_, fourier_trace⟩
  · intro N M _ R hR
    refine ⟨trace_invariant hR, trace_scaling hR, ?_, ?_⟩
    · intro k₁ k₂ f g _ hg z hz
      exact trace_projection hR k₁ k₂ f g hg z hz
    · intro K hNK hKM R₁ R₂ hR₁ hR₂
      exact trace_tower hNK hKM hR₁ hR₂
  · intro N M _ R S hR hS
    exact trace_independent hR hS
  · intro N M _ R hR h
    exact trace_nonmultiplicative hR h
  · intro p hp
    refine ⟨prime_transversal p hp, ?_, ?_⟩
    · simp [canonical_eq]
    · intro k f z _
      exact prime_trace p hp.ne_zero k f z
