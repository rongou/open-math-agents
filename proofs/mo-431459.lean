import OMAStatements.S_mo_431459
/- References:
Peter Kropholler, comment on Special groups, special resolutions and group cohomology, 2022, https://mathoverflow.net/questions/431459
Kenneth S. Brown, Cohomology of Groups, 1982, https://doi.org/10.1007/978-1-4684-9327-6
Mathlib contributors, GroupTheory.Transfer, accessed 2026, https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Transfer.html
-/

-- Problem: mo-431459 (statement written in this run, statements/mo-431459.lean)
-- Credit: @julianibarz

open MonoidAlgebra
open scoped BigOperators

namespace OMA.MO431459

variable {G : Type*} [Group G]

private abbrev R (G : Type*) [Group G] := MonoidAlgebra ℤ G

/- Central group-ring elements are supported on finite conjugacy classes. -/
private def conjRange (x : G) : Set G := Set.range fun g : G => g * x * g⁻¹

private def fc (G : Type*) [Group G] : Subgroup G where
  carrier := {x | (conjRange x).Finite}
  one_mem' := by
    change (conjRange (1 : G)).Finite
    exact (Set.finite_singleton (1 : G)).subset (by rintro _ ⟨g, rfl⟩; simp)
  mul_mem' := by
    intro a b ha hb
    change (conjRange a).Finite at ha
    change (conjRange b).Finite at hb
    change (conjRange (a * b)).Finite
    refine (Set.Finite.image (fun p : G × G => p.1 * p.2) (ha.prod hb)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨(g * a * g⁻¹, g * b * g⁻¹), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, by group⟩
  inv_mem' := by
    intro a ha
    change (conjRange a).Finite at ha
    change (conjRange a⁻¹).Finite
    refine (ha.image Inv.inv).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, by group⟩

private theorem support_fc (c : R G) (hc : ∀ r, r * c = c * r) {a : G}
    (ha : a ∈ c.coeff.support) : a ∈ fc G := by
  classical
  change (conjRange a).Finite
  refine c.coeff.support.finite_toSet.subset ?_
  rintro _ ⟨g, rfl⟩
  have h := congrArg (fun x : R G => x.coeff (g * a)) (hc (of ℤ G g))
  simp only [of_apply, coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
    inv_mul_cancel_left] at h
  simpa [Finsupp.mem_support_iff, ← h] using ha

private theorem matrix_formula {m n : ℕ}
    (d : (Fin m → R G) →+ (Fin n → R G))
    (hd : ∀ r x, d (fun j => r * x j) = fun j => r * d x j)
    (x : Fin m → R G) (j : Fin n) :
    d x j = ∑ i, x i * d (Pi.single (M := fun _ => R G) i 1) j := by
  classical
  have h : (∑ i, Pi.single (M := fun _ => R G) i (x i)) = x := by
    ext i
    simp
  conv_lhs => rw [← h]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Pi.single (M := fun _ => R G) i (x i) = fun j => x i * Pi.single (M := fun _ => R G) i (1 : R G) j := by
    ext j
    by_cases hji : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hi, hd]


private noncomputable def cut (P : G → Prop) : R G →+ R G := by
  classical
  exact {
    toFun := fun x => ofCoeff (x.coeff.filter P)
    map_zero' := by apply MonoidAlgebra.ext; ext g; simp [Finsupp.filter_apply]
    map_add' := fun x y => by
      apply MonoidAlgebra.ext
      ext g
      simp only [coeff_add, Finsupp.filter_apply, Finsupp.add_apply]
      split <;> simp_all }

private theorem coeff_cut (P : G → Prop) (x : R G) (g : G) [Decidable (P g)] :
    (cut P x).coeff g = if P g then x.coeff g else 0 := by
  classical
  change (ofCoeff (x.coeff.filter P)).coeff g = _
  simp [Finsupp.filter_apply]

private theorem cut_mul (H : Subgroup G) (x c : R G)
    (hc : ∀ a ∈ c.coeff.support, a ∈ H) :
    cut (· ∈ H) (x * c) = cut (· ∈ H) x * c := by
  classical
  apply MonoidAlgebra.ext
  ext g
  rw [coeff_cut, coeff_mul_apply_right, coeff_mul_apply_right]
  by_cases hg : g ∈ H
  · rw [if_pos hg]
    refine Finsupp.sum_congr fun h hh => ?_
    rw [coeff_cut, if_pos (H.mul_mem hg (H.inv_mem (hc h hh)))]
  · rw [if_neg hg]
    symm
    apply Finset.sum_eq_zero
    intro h hh
    change (cut (· ∈ H) x).coeff (g * h⁻¹) * c.coeff h = 0
    rw [coeff_cut, if_neg, zero_mul]
    intro hx
    exact hg (by simpa using H.mul_mem hx (hc h hh))

private theorem zero_of_single {n : ℕ} (ε : (Fin n → R G) →+ ℤ)
    (hε : ∀ (g : G) x, ε (fun j => of ℤ G g * x j) = ε x)
    (hz : ∀ j, ε (Pi.single (M := fun _ => R G) j 1) = 0) (x : Fin n → R G) : ε x = 0 := by
  classical
  have h : (∑ j, Pi.single (M := fun _ => R G) j (x j)) = x := by
    ext i
    simp
  rw [← h, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  generalize x j = r
  induction r using MonoidAlgebra.induction_on with
  | of g =>
      have he : Pi.single (M := fun _ => R G) j (of ℤ G g) =
          fun i => of ℤ G g * Pi.single (M := fun _ => R G) j (1 : R G) i := by
        ext i
        by_cases hi : i = j
        · subst i; simp
        · simp [Pi.single_eq_of_ne hi]
      rw [he, hε, hz]
  | add a b ha hb => rw [Pi.single_add, map_add, ha, hb, add_zero]
  | smul z a ha => rw [Pi.single_smul, ε.map_zsmul, ha, smul_zero]

private theorem fc_of_differential {m n : ℕ}
    (d : (Fin m → R G) →+ (Fin n → R G))
    (ε : (Fin n → R G) →+ ℤ)
    (hd : ∀ r x, d (fun j => r * x j) = fun j => r * d x j)
    (hd' : ∀ r x, d (fun j => x j * r) = fun j => d x j * r)
    (hε : ∀ (g : G) x, ε (fun j => of ℤ G g * x j) = ε x)
    (hs : Function.Surjective ε)
    (he : ∀ x, ε x = 0 ↔ ∃ y, d y = x) :
    ∀ g : G, g ∈ fc G := by
  classical
  let H := fc G
  have hm (i : Fin m) (j : Fin n) (r : R G) :
      r * d (Pi.single (M := fun _ => R G) i 1) j = d (Pi.single (M := fun _ => R G) i 1) j * r := by
    have e : (fun l => r * Pi.single (M := fun _ => R G) i (1 : R G) l) =
        (fun l => Pi.single (M := fun _ => R G) i (1 : R G) l * r) := by
      ext l
      by_cases hl : l = i
      · subst l; simp
      · simp [Pi.single_eq_of_ne hl]
    exact (congrFun (hd r _) j).symm.trans ((congrArg (fun x => d x j) e).trans
      (congrFun (hd' r _) j))
  have hcomm (y : Fin m → R G) :
      (fun j => cut (· ∈ H) (d y j)) = d (fun i => cut (· ∈ H) (y i)) := by
    funext j
    rw [matrix_formula d hd, matrix_formula d hd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact cut_mul H _ _ (fun h hh => support_fc _ (hm i j) hh)
  obtain ⟨v, hv⟩ := hs 1
  obtain ⟨j, hj⟩ : ∃ j, ε (Pi.single (M := fun _ => R G) j 1) ≠ 0 := by
    by_contra! hz
    have h := zero_of_single ε hε hz v
    omega
  intro g
  by_contra hg
  let e := Pi.single (M := fun _ => R G) j (1 : R G)
  let eg := fun i => of ℤ G g * e i
  have hker : ε (e - eg) = 0 := by
    rw [map_sub, show ε eg = ε e from hε g e, sub_self]
  obtain ⟨y, hy⟩ := (he _).mp hker
  have hz : (fun i => cut (· ∈ H) ((e - eg) i)) = e := by
    funext i
    apply MonoidAlgebra.ext
    ext a
    by_cases hi : i = j
    · subst i
      change (cut (· ∈ H) (e j - of ℤ G g * e j)).coeff a = (e j).coeff a
      simp only [e, Pi.single_eq_same, mul_one]
      rw [coeff_cut]
      by_cases ha : a ∈ H
      · have hga : g ≠ a := fun h => hg (h.symm ▸ ha)
        simp [ha, of_apply, hga]
      · have h1a : (1 : G) ≠ a := fun h => ha (h ▸ H.one_mem)
        simp [ha, MonoidAlgebra.one_def, h1a]
    · simp [e, eg, Pi.single_eq_of_ne hi]
  apply hj
  exact (he e).mpr ⟨_, (hcomm y).symm.trans (by rw [hy, hz])⟩

/- Choose one representative of each orbit for left multiplication by the cyclic subgroup. -/
private def selected (H : Subgroup G) (x : G) : Prop :=
  (QuotientGroup.mk (s := H) x⁻¹).out = x⁻¹

private theorem selected_unique (H : Subgroup G) (k : G) :
    ∃! h : H, selected H ((h : G)⁻¹ * k) := by
  let q := QuotientGroup.mk (s := H) k⁻¹
  have hmk (l : H) : QuotientGroup.mk (s := H) ((l : G)⁻¹ * k)⁻¹ = q := by
    apply QuotientGroup.eq.mpr
    simp
  let h : H := ⟨k * q.out, by
    have hh := QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
    change (k⁻¹)⁻¹ * q.out ∈ H at hh
    simpa only [inv_inv] using hh⟩
  refine ⟨h, ?_, ?_⟩
  · change (QuotientGroup.mk (s := H) ((h : G)⁻¹ * k)⁻¹).out = _
    rw [hmk h]
    simp [h, mul_assoc]
  · intro l hl
    change (QuotientGroup.mk (s := H) ((l : G)⁻¹ * k)⁻¹).out = _ at hl
    rw [hmk l] at hl
    apply Subtype.ext
    change (l : G) = k * q.out
    rw [hl]
    group

private theorem cyclic_factor (g : G) (h : Subgroup.zpowers g) :
    ∃ b : R G, of ℤ G (h : G) - 1 = (of ℤ G g - 1) * b := by
  suffices aux : ∀ a ∈ Subgroup.closure ({g} : Set G),
      ∃ b : R G, of ℤ G a - 1 = (of ℤ G g - 1) * b from
    aux h (Subgroup.zpowers_eq_closure g ▸ h.property)
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    have e : x = g := by simpa using hx
    subst x
    exact ⟨1, (mul_one _).symm⟩
  | one => exact ⟨0, by rw [map_one, sub_self, mul_zero]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u * of ℤ G y + v, ?_⟩
    rw [map_mul, mul_add, ← mul_assoc, ← hu, ← hv]
    noncomm_ring
  | inv x _ hx =>
    obtain ⟨u, hu⟩ := hx
    refine ⟨-(u * of ℤ G x⁻¹), ?_⟩
    rw [mul_neg, ← mul_assoc, ← hu, sub_mul, one_mul, ← map_mul]
    rw [mul_inv_cancel, map_one, neg_sub]

private theorem cyclic_fixed (g : G) (x : R G) (hx : of ℤ G g * x = x)
    (h : Subgroup.zpowers g) : of ℤ G (h : G) * x = x := by
  suffices aux : ∀ a ∈ Subgroup.closure ({g} : Set G), of ℤ G a * x = x from
    aux h (Subgroup.zpowers_eq_closure g ▸ h.property)
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    have e : a = g := by simpa using ha
    simpa [e] using hx
  | one => rw [map_one, one_mul]
  | mul a b _ _ ha hb => rw [map_mul, mul_assoc, hb, ha]
  | inv a _ ha =>
    calc
      of ℤ G a⁻¹ * x = of ℤ G a⁻¹ * (of ℤ G a * x) := by rw [ha]
      _ = x := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem cyclic_exact (g : G) [Fintype (Subgroup.zpowers g)] :
    let H := Subgroup.zpowers g
    let T := of ℤ G g - 1
    let N : R G := ∑ h : H, of ℤ G (h : G)
    T * N = 0 ∧ N * T = 0 ∧
    (∀ x : R G, T * x = 0 → ∃ y, N * y = x) ∧
    (∀ x : R G, N * x = 0 → ∃ y, T * y = x) := by
  classical
  dsimp only
  let H := Subgroup.zpowers g
  let T := of ℤ G g - 1
  let N : R G := ∑ h : H, of ℤ G (h : G)
  let t : H := ⟨g, ⟨1, zpow_one g⟩⟩
  let P := cut (selected H)
  change T * N = 0 ∧ N * T = 0 ∧
    (∀ x : R G, T * x = 0 → ∃ y, N * y = x) ∧
    (∀ x : R G, N * x = 0 → ∃ y, T * y = x)
  have hleft : of ℤ G g * N = N := by
    unfold N
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ (by intro h; simp [t])
  have hright : N * of ℤ G g = N := by
    unfold N
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight t) _ _ (by intro h; simp [t])
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (of ℤ G g - 1) * N = 0
    rw [sub_mul, hleft, one_mul, sub_self]
  · change N * (of ℤ G g - 1) = 0
    rw [mul_sub, hright, mul_one, sub_self]
  · intro x hx
    have hf : of ℤ G g * x = x := sub_eq_zero.mp (by simpa [T, sub_mul] using hx)
    refine ⟨P x, ?_⟩
    apply MonoidAlgebra.ext
    ext k
    obtain ⟨h, hh, hu⟩ := selected_unique H k
    change (N * cut (selected H) x).coeff k = x.coeff k
    simp only [N, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply, of_apply,
      coeff_single_mul_apply, one_mul, coeff_cut]
    rw [Finset.sum_eq_single h (fun j _ hj => if_neg (fun e => hj (hu j e)))
      (fun hh => (hh (Finset.mem_univ h)).elim), if_pos hh]
    simpa [of_apply, coeff_single_mul_apply] using
      congrArg (fun r : R G => r.coeff k) (cyclic_fixed g x hf h)
  · intro x hx
    let u (h : H) := P (of ℤ G (h : G)⁻¹ * x)
    have hzero : ∑ h, u h = 0 := by
      have hi : ∑ h : H, of ℤ G (h : G)⁻¹ = N :=
        Fintype.sum_equiv (Equiv.inv H) _ _ (by intro h; rfl)
      simp only [u, ← map_sum, ← Finset.sum_mul, hi, hx, map_zero]
    have hsum : ∑ h : H, of ℤ G (h : G) * u h = x := by
      apply MonoidAlgebra.ext
      ext k
      obtain ⟨h, hh, hu⟩ := selected_unique H k
      simp only [u, P, coeff_sum, Finsupp.finsetSum_apply, of_apply,
        coeff_single_mul_apply, one_mul, coeff_cut, inv_inv, mul_inv_cancel_left]
      rw [Finset.sum_eq_single h (fun j _ hj => if_neg (fun e => hj (hu j e)))
        (fun hh => (hh (Finset.mem_univ h)).elim), if_pos hh]
    choose b hb using cyclic_factor g
    refine ⟨∑ h : H, b h * u h, ?_⟩
    simp only [T, Finset.mul_sum, ← mul_assoc, ← hb, sub_mul, one_mul,
      Finset.sum_sub_distrib, hsum, hzero, sub_zero]

private noncomputable abbrev scale {m : ℕ} (r : R G) (x : Fin m → R G) : Fin m → R G :=
  fun j => r * x j

/- Descend through the resolution to propagate periodic exactness to its boundaries. -/
private theorem shift_exact
    (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, k < i → n i = 0)
    (d : ∀ i, (Fin (n (i + 1)) → R G) →+ (Fin (n i) → R G))
    (hd : ∀ i r x, d i (scale r x) = scale r (d i x))
    (he : ∀ i x, d i x = 0 ↔ ∃ y, d (i + 1) y = x)
    (A B : R G) (hAB : A * B = 0) (hBA : B * A = 0)
    (hA : ∀ x, A * x = 0 → ∃ y, B * y = x)
    (hB : ∀ x, B * x = 0 → ∃ y, A * y = x) :
    ∀ i,
      (∀ x, scale A (d i x) = 0 → ∃ y, scale B (d i y) = d i x) ∧
      (∀ x, scale B (d i x) = 0 → ∃ y, scale A (d i y) = d i x) := by
  intro i
  suffices H : ∀ l j, k + 1 ≤ j + l →
      (∀ x, scale A (d j x) = 0 → ∃ y, scale B (d j y) = d j x) ∧
      (∀ x, scale B (d j x) = 0 → ∃ y, scale A (d j y) = d j x) from
    H (k + 1) i (by omega)
  have step (a b : R G) (hab : b * a = 0)
      (ha : ∀ x, a * x = 0 → ∃ y, b * y = x)
      (j : ℕ)
      (ih : ∀ x, scale b (d (j + 1) x) = 0 →
        ∃ y, scale a (d (j + 1) y) = d (j + 1) x)
      (x : Fin (n (j + 1)) → R G) (hx : scale a (d j x) = 0) :
      ∃ y, scale b (d j y) = d j x := by
    obtain ⟨u, hu⟩ := (he j (scale a x)).mp (by rw [hd, hx])
    have huz : scale b (d (j + 1) u) = 0 := by
      rw [hu]
      funext l
      simp [← mul_assoc, hab]
    obtain ⟨v, hv⟩ := ih u huz
    have hz : scale a (x - d (j + 1) v) = 0 := by
      funext l
      simp only [scale, Pi.sub_apply, mul_sub, Pi.zero_apply]
      exact sub_eq_zero.mpr (congrFun (hu.symm.trans hv.symm) l)
    choose y hy using fun l => ha _ (congrFun hz l)
    refine ⟨y, ?_⟩
    rw [← hd, show scale b y = x - d (j + 1) v from funext hy, map_sub,
      (he j _).mpr ⟨v, rfl⟩, sub_zero]
  intro l
  induction l with
  | zero =>
    intro j hj
    have hn' := hn (j + 1) (by omega)
    have hzero (x : Fin (n (j + 1)) → R G) : x = 0 := by
      funext a
      have ha := a.isLt
      omega
    constructor <;> intro x _ <;> refine ⟨0, ?_⟩ <;> rw [hzero x, map_zero] <;>
      funext j <;> exact mul_zero _
  | succ l ih =>
    intro j hj
    obtain ⟨ihA, ihB⟩ := ih (j + 1) (by omega)
    exact ⟨step A B hBA hA j ihB, step B A hAB hB j ihA⟩

private theorem order_one
    (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, k < i → n i = 0)
    (d : ∀ i, (Fin (n (i + 1)) → R G) →+ (Fin (n i) → R G))
    (ε : (Fin (n 0) → R G) →+ ℤ)
    (hd : ∀ i r x, d i (scale r x) = scale r (d i x))
    (hε : ∀ (g : G) x, ε (scale (of ℤ G g) x) = ε x)
    (hs : Function.Surjective ε)
    (he₀ : ∀ x, ε x = 0 ↔ ∃ y, d 0 y = x)
    (he : ∀ i x, d i x = 0 ↔ ∃ y, d (i + 1) y = x)
    (g : G) (hg : IsOfFinOrder g) : g = 1 := by
  classical
  let H := Subgroup.zpowers g
  have : Finite H := hg.finite_zpowers.to_subtype
  let : Fintype H := Fintype.ofFinite H
  let T := of ℤ G g - 1
  let N : R G := ∑ h : H, of ℤ G (h : G)
  obtain ⟨hTN, hNT, hT, hN⟩ := cyclic_exact g
  change T * N = 0 at hTN
  change N * T = 0 at hNT
  obtain ⟨x, hx⟩ := hs 1
  have hTx : ε (scale T x) = 0 := by
    have ht : scale T x = scale (of ℤ G g) x - x := by
      ext j
      simp [T, sub_mul]
    rw [ht, map_sub, hε, sub_self]
  obtain ⟨u, hu⟩ := (he₀ _).mp hTx
  have huN : scale N (d 0 u) = 0 := by
    rw [hu]
    funext j
    simp [← mul_assoc, hNT]
  obtain ⟨v, hv⟩ := (shift_exact n k hn d hd he T N hTN hNT hT hN 0).2 u huN
  have hTv : scale T (x - d 0 v) = 0 := by
    funext j
    simp only [scale, Pi.sub_apply, mul_sub, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun (hu.symm.trans hv.symm) j)
  choose y hy using fun j => hT _ (congrFun hTv j)
  have hNy : scale N y = x - d 0 v := funext hy
  have hz : ε (scale N y) = 1 := by
    rw [hNy, map_sub, hx, (he₀ _).mpr ⟨v, rfl⟩, sub_zero]
  have hsum : scale N y = ∑ h : H, scale (of ℤ G (h : G)) y := by
    ext j
    simp [N, Finset.sum_mul, Finset.sum_apply]
  rw [hsum, map_sum] at hz
  simp only [hε, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
  have hc : Fintype.card H = 1 := by
    have hdvd : (Fintype.card H : ℤ) ∣ 1 := ⟨_, hz.symm⟩
    exact Nat.dvd_one.mp (by exact_mod_cast hdvd)
  apply orderOf_eq_one_iff.mp
  rw [← Nat.card_zpowers, Nat.card_eq_fintype_card]
  exact hc

/- Transfer on a two-generator subgroup detects commutators when there is no torsion. -/
private theorem centralizer_finite_index (x : G) (hx : (conjRange x).Finite) :
    (Subgroup.centralizer ({x} : Set G)).FiniteIndex := by
  have horbit : MulAction.orbit (ConjAct G) x = conjRange x := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨ConjAct.ofConjAct g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨ConjAct.toConjAct g, rfl⟩
  have : Finite ↑(MulAction.orbit (ConjAct G) x) := by rw [horbit]; exact hx.to_subtype
  have : Finite ((ConjAct G) ⧸ MulAction.stabilizer (ConjAct G) x) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x)
  have : (MulAction.stabilizer (ConjAct G) x).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  constructor
  rw [Subgroup.centralizer_eq_comap_stabilizer]
  have h := Subgroup.index_comap_of_surjective
    (MulAction.stabilizer (ConjAct G) x)
    (f := (ConjAct.toConjAct (G := G)).toMonoidHom) ConjAct.toConjAct.surjective
  exact fun he => Subgroup.FiniteIndex.index_ne_zero (h.symm.trans he)

private theorem commute_of_finite_conj
    (hf : ∀ x : G, (conjRange x).Finite) (ht : ∀ x : G, IsOfFinOrder x → x = 1)
    (a b : G) : a * b = b * a := by
  let H := Subgroup.closure ({a, b} : Set G)
  let a' : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let b' : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  have finH (x : H) : (conjRange x).Finite := by
    apply Set.Finite.of_finite_image (f := (Subtype.val : H → G)) _ Subtype.val_injective.injOn
    refine (hf x).subset ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨(g : G), rfl⟩
  have : (Subgroup.centralizer ({a'} : Set H)).FiniteIndex :=
    centralizer_finite_index a' (finH a')
  have : (Subgroup.centralizer ({b'} : Set H)).FiniteIndex :=
    centralizer_finite_index b' (finH b')
  have hle : Subgroup.centralizer ({a'} : Set H) ⊓
      Subgroup.centralizer ({b'} : Set H) ≤ Subgroup.center H := by
    intro z hz
    have hza : (z : G) * a = a * (z : G) :=
      congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hz.1)
    have hzb : (z : G) * b = b * (z : G) :=
      congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hz.2)
    have hh : H ≤ Subgroup.centralizer ({(z : G)} : Set G) := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Subgroup.mem_centralizer_singleton_iff.mpr hza.symm
      · exact Subgroup.mem_centralizer_singleton_iff.mpr hzb.symm
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (hh y.property))
  have : (Subgroup.center H).FiniteIndex := Subgroup.finiteIndex_of_le hle
  let f := MonoidHom.transferCenterPow H
  have hf1 (x : H) (hx : f x = 1) : x = 1 := by
    have hpow : (x : G) ^ (Subgroup.center H).index = 1 := by
      have h := congrArg (fun z : Subgroup.center H => ((z : H) : G)) hx
      simpa [f, MonoidHom.transferCenterPow_apply] using h
    have hindex : 0 < (Subgroup.center H).index :=
      Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    exact Subtype.ext (ht x (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hindex, hpow⟩))
  have hcomm : f (a' * b' * (b' * a')⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    have hc : f b' * f a' = f a' * f b' :=
      Subtype.ext (Subgroup.mem_center_iff.mp (f a').property (f b' : H))
    rw [hc, mul_inv_cancel]
  have heq : a' * b' = b' * a' := by
    have h := hf1 _ hcomm
    exact mul_inv_eq_one.mp h
  exact congrArg Subtype.val heq

end OMA.MO431459

theorem OMA.solution : type_of% @OMA.S_mo_431459.main := by
  intro G _ h a b
  obtain ⟨n, k, hn, d, ε, hd, hd', hε, _, hs, he₀, he⟩ := h
  apply OMA.MO431459.commute_of_finite_conj _ _ a b
  · exact OMA.MO431459.fc_of_differential (d 0) ε (hd 0) (hd' 0) hε hs he₀
  · exact OMA.MO431459.order_one n k hn d ε hd hε hs he₀ he
