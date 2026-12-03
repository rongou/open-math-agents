import OMAStatements.S_oeis_a285521
import Mathlib

namespace OMA.R_oeis_a285521_R1

open OMA.S_oeis_a285521

-- A point lies below every spanning chord or above every spanning chord.
-- Strict inequalities exclude collinear interior points.
private def tests (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (s : ℤ) : Prop :=
  ∀ j ∈ Finset.Icc 1 n, j < i → ∀ k ∈ Finset.Icc 1 n, i < k →
    s * ((f i : ℤ) - f j) * ((k : ℤ) - i) <
    s * ((f k : ℤ) - f i) * ((i : ℤ) - j)

private def corners (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 n, 1 ≤ f i) ∧
  ∀ i ∈ Finset.Icc 1 n, tests n f i 1 ∨ tests n f i (-1)

private def form (a b : ℝ) (p : ℝ × ℝ) := a * p.1 + b * p.2

private theorem separating {n i : ℕ} {f : ℕ → ℕ} :
    pt f i ∉ convexHull ℝ (pt f '' {j | j ∈ Finset.Icc 1 n ∧ j ≠ i}) ↔
      ∃ a b : ℝ, ∀ j ∈ Finset.Icc 1 n, j ≠ i →
        form a b (pt f i) < form a b (pt f j) := by
  let E := pt f '' {j | j ∈ Finset.Icc 1 n ∧ j ≠ i}
  constructor
  · intro h
    have hf : E.Finite := ((Finset.Icc 1 n).finite_toSet.subset (fun j hj => hj.1)).image _
    obtain ⟨L, u, hi, hall⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ E) (hf.isClosed_convexHull ℝ) h
    have val (p : ℝ × ℝ) : L p = form (L (1,0)) (L (0,1)) p := by
      have he : p = p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ) := by
        ext <;> simp
      calc
        L p = L (p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ)) := congrArg L he
        _ = _ := by rw [map_add, map_smul, map_smul]; simp [form, mul_comm]
    refine ⟨L (1,0), L (0,1), fun j hj hji => ?_⟩
    have := hi.trans (hall _ (subset_convexHull ℝ E ⟨j, ⟨hj,hji⟩,rfl⟩))
    exact (val _).symm.trans_lt (this.trans_eq (val _))
  · rintro ⟨a,b,h⟩ hi
    let H := {p : ℝ × ℝ | form a b (pt f i) < form a b p}
    have hH : Convex ℝ H := by
      intro x hx y hy r t hr ht hrt
      change form a b (pt f i) < form a b x at hx
      change form a b (pt f i) < form a b y at hy
      change form a b (pt f i) < form a b (r • x + t • y)
      have e : form a b (r • x + t • y) = r * form a b x + t * form a b y := by
        simp [form]; ring
      rw [e]
      have v : 0 < r ∨ 0 < t := by grind
      rcases v with hr' | ht'
      · nlinarith only [mul_lt_mul_of_pos_left hx hr', mul_le_mul_of_nonneg_left hy.le ht,
          congrArg (fun z => z * form a b (pt f i)) hrt]
      · nlinarith only [mul_le_mul_of_nonneg_left hx.le hr, mul_lt_mul_of_pos_left hy ht',
          congrArg (fun z => z * form a b (pt f i)) hrt]
    exact (lt_irrefl (form a b (pt f i))) ((convexHull_min (by rintro _ ⟨j,⟨hj,hn⟩,rfl⟩; exact h j hj hn) hH) hi)


private theorem from_form {n i : ℕ} {f : ℕ → ℕ} {a b : ℝ}
    (h : ∀ j ∈ Finset.Icc 1 n, j ≠ i → form a b (pt f i) < form a b (pt f j)) :
    tests n f i 1 ∨ tests n f i (-1) := by
  have cmp (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (hji : j < i)
      (k : ℕ) (hk : k ∈ Finset.Icc 1 n) (hik : i < k) :
      b * (((f i : ℝ) - f j) * ((k : ℝ) - i) - ((f k : ℝ) - f i) * ((i : ℝ) - j)) < 0 := by
    have hl := h j hj hji.ne
    have hr := h k hk hik.ne'
    simp only [form, pt] at hl hr
    have pl : (0 : ℝ) < (i : ℝ) - j := sub_pos.mpr (by exact_mod_cast hji)
    have pr : (0 : ℝ) < (k : ℝ) - i := sub_pos.mpr (by exact_mod_cast hik)
    nlinarith only [mul_lt_mul_of_pos_right hl pr, mul_lt_mul_of_pos_right hr pl]
  by_cases hb : 0 < b
  · left
    intro j hj hji k hk hik
    have hc := (mul_neg_iff.mp (cmp j hj hji k hk hik)).resolve_right (by grind)
    have hh := sub_neg.mp hc.2
    simpa using (show ((f i : ℤ) - f j) * ((k : ℤ) - i) <
        ((f k : ℤ) - f i) * ((i : ℤ) - j) by exact_mod_cast hh)
  · right
    intro j hj hji k hk hik
    have hc := (mul_neg_iff.mp (cmp j hj hji k hk hik)).resolve_left (by grind)
    have hh := sub_pos.mp hc.2
    have hz : ((f k : ℤ) - f i) * ((i : ℤ) - j) <
        ((f i : ℤ) - f j) * ((k : ℤ) - i) := by exact_mod_cast hh
    nlinarith only [hz]

private theorem to_form {n i : ℕ} {f : ℕ → ℕ} {s : ℤ} (h : tests n f i s) :
    ∃ a b : ℝ, ∀ j ∈ Finset.Icc 1 n, j ≠ i → form a b (pt f i) < form a b (pt f j) := by
  classical
  let L := (Finset.Icc 1 n).filter (· < i)
  let R := (Finset.Icc 1 n).filter (i < ·)
  by_cases hl : L.Nonempty
  · by_cases hr : R.Nonempty
    · let U (j : ℕ) := (s : ℝ) * ((f i : ℝ) - f j) / ((i : ℝ) - j)
      let V (k : ℕ) := (s : ℝ) * ((f k : ℝ) - f i) / ((k : ℝ) - i)
      obtain ⟨j, hj, hmax⟩ := L.exists_max_image U hl
      obtain ⟨k, hk, hmin⟩ := R.exists_min_image V hr
      obtain ⟨hj',hji⟩ := Finset.mem_filter.mp hj
      obtain ⟨hk',hik⟩ := Finset.mem_filter.mp hk
      have gap : U j < V k := by
        apply (div_lt_div_iff₀ (sub_pos.mpr (show (j : ℝ) < i by exact_mod_cast hji))
          (sub_pos.mpr (show (i : ℝ) < k by exact_mod_cast hik))).2
        exact_mod_cast h j hj' hji k hk' hik
      let q := (U j + V k)/2
      refine ⟨-q,s,?_⟩
      intro m hm hmi
      rcases lt_or_gt_of_ne hmi with hm' | hm'
      · have hu : U m < q := lt_of_le_of_lt (hmax _ (Finset.mem_filter.mpr ⟨hm,hm'⟩))
            (by dsimp [q]; linarith only [gap])
        have h' := (div_lt_iff₀ (sub_pos.mpr (show (m : ℝ) < i by exact_mod_cast hm'))).mp hu
        simp only [form, pt]
        nlinarith only [h']
      · have hv : q < V m := lt_of_lt_of_le (show q < V k by dsimp [q]; linarith only [gap])
            (hmin _ (Finset.mem_filter.mpr ⟨hm,hm'⟩))
        have h' := (lt_div_iff₀ (sub_pos.mpr (show (i : ℝ) < m by exact_mod_cast hm'))).mp hv
        simp only [form, pt]
        nlinarith only [h']
    · refine ⟨-1,0,?_⟩
      intro j hj hn
      have hji : j < i := by
        by_contra! hji
        exact hr ⟨j, Finset.mem_filter.mpr ⟨hj,lt_of_le_of_ne hji hn.symm⟩⟩
      simp [form, pt, hji]
  · refine ⟨1,0,?_⟩
    intro j hj hn
    have hij : i < j := by
      by_contra! hij
      exact hl ⟨j, Finset.mem_filter.mpr ⟨hj,lt_of_le_of_ne hij hn⟩⟩
    simp [form, pt, hij]

private theorem valid_iff (n : ℕ) (f : ℕ → ℕ) : Valid n f ↔ corners n f := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun i hi => ?_⟩
    obtain ⟨a,b,hab⟩ := separating.mp (h i hi)
    exact from_form hab
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun i hi => separating.mpr ?_⟩
    rcases h i hi with h | h <;> exact to_form h

private lemma parabola (n : ℕ) : Valid n (fun i => i^2) := by
  apply (valid_iff ..).mpr
  refine ⟨fun i hi => by have hh := (Finset.mem_Icc.mp hi).1; exact Nat.one_le_pow _ _ hh, fun i hi => Or.inl ?_⟩
  intro j hj hji k hk hik
  push_cast
  have a : 0 < (i : ℤ) - j := sub_pos.mpr (by exact_mod_cast hji)
  have b : 0 < (k : ℤ) - i := sub_pos.mpr (by exact_mod_cast hik)
  nlinarith only [mul_pos (mul_pos a b) (add_pos a b)]

private lemma parabola_height (n : ℕ) : height n (fun i => i^2) ≤ n^2 := by
  apply Finset.sup_le
  intro p hp
  have hj := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).2
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hj _)

private def before (n : ℕ) (g f : ℕ → ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 n, (∀ i ∈ Finset.Ico 1 k, g i = f i) ∧ g k < f k

private lemma has_one {n : ℕ} {f : ℕ → ℕ} (hn : 0 < n) (hf : IsRow n f) :
    ∃ i ∈ Finset.Icc 1 n, f i = 1 := by
  by_contra! hc
  have hpos (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : 1 < f i := by
    have := hf.1.1 i hi
    exact lt_of_le_of_ne this (hc i hi).symm
  let g (i : ℕ) := f i - 1
  have hcast (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : (g i : ℤ) = (f i : ℤ)-1 :=
    Int.ofNat_sub (by have := hpos i hi; omega)
  have hg : Valid n g := by
    apply (valid_iff ..).mpr
    have hfc := (valid_iff ..).mp hf.1
    refine ⟨fun i hi => by have := hpos i hi; dsimp [g]; omega, fun i hi => ?_⟩
    have transfer (s : ℤ) (ht : tests n f i s) : tests n g i s := by
      intro j hj hji k hk hik
      rw [hcast i hi,hcast j hj,hcast k hk]
      simpa using ht j hj hji k hk hik
    exact (hfc.2 i hi).imp (transfer 1) (transfer (-1))
  have he : height n g = height n f := by
    apply Finset.sup_congr rfl
    intro p hp
    have hh := Finset.mem_product.mp hp
    have := hpos p.1 hh.1
    have := hpos p.2 hh.2
    dsimp [g]
    omega
  have hone : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
  exact hf.2.2 ⟨g,hg,he,1,hone,by omega, by have := hpos 1 hone; dsimp [g]; omega⟩

private lemma bounded {n : ℕ} {f : ℕ → ℕ} (hf : IsRow n f) {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    f i ≤ n^2 + 1 := by
  obtain ⟨j,hj,hfj⟩ := has_one ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2) hf
  have h : f i - f j ≤ height n f := Finset.le_sup (b := (i,j)) (f := fun p : ℕ × ℕ => f p.1 - f p.2)
    (Finset.mem_product.mpr ⟨hi,hj⟩)
  have h' := (hf.2.1 _ (parabola n)).trans (parabola_height n)
  omega

private abbrev Profile (n : ℕ) := Fin n → Fin (n^2 + 2)

private def lift {n : ℕ} (u : Profile n) (i : ℕ) : ℕ :=
  if h : i - 1 < n then (u ⟨i-1,h⟩).val else 0

private def winner {n : ℕ} (u : Profile n) : Prop :=
  corners n (lift u) ∧
  (∀ v : Profile n, corners n (lift v) → height n (lift u) ≤ height n (lift v)) ∧
  ¬ ∃ v : Profile n, corners n (lift v) ∧ height n (lift v) = height n (lift u) ∧
    before n (lift v) (lift u)

private lemma height_agrees {n : ℕ} {f g : ℕ → ℕ}
    (eqv : ∀ i ∈ Finset.Icc 1 n, f i = g i) : height n f = height n g := by
  apply Finset.sup_congr rfl
  intro p hp
  rw [eqv _ (Finset.mem_product.mp hp).1, eqv _ (Finset.mem_product.mp hp).2]

private lemma of_row {n : ℕ} {f : ℕ → ℕ} (hf : IsRow n f) :
    ∃ u : Profile n, winner u ∧ ∀ i ∈ Finset.Icc 1 n, lift u i = f i := by
  let u : Profile n := fun j => ⟨f (j.val+1), by
    have h := bounded hf (Finset.mem_Icc.mpr (show 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n by omega))
    omega⟩
  have eqv (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : lift u i = f i := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi
    simp [lift, u, show i - 1 < n by omega, Nat.sub_add_cancel ha]
  have he := height_agrees eqv
  have hcf := (valid_iff ..).mp hf.1
  refine ⟨u,⟨⟨fun i hi => (eqv i hi).trans_ge (hcf.1 i hi), fun i hi => ?_⟩,?_,?_⟩,eqv⟩
  · have ht (s : ℤ) (h : tests n f i s) : tests n (lift u) i s := by
      intro j hj hji k hk hik
      rw [eqv i hi,eqv j hj,eqv k hk]
      exact h j hj hji k hk hik
    exact (hcf.2 i hi).imp (ht _) (ht _)
  · intro v hv
    rw [he]
    exact hf.2.1 _ ((valid_iff ..).mpr hv)
  · rintro ⟨v,hv,hh,k,hk,heq,hlt⟩
    refine hf.2.2 ⟨_,(valid_iff ..).mpr hv,hh.trans he,k,hk,?_,hlt.trans_eq (eqv k hk)⟩
    intro i ha hb
    exact (heq i (Finset.mem_Ico.mpr ⟨ha,hb⟩)).trans (eqv i (Finset.mem_Icc.mpr ⟨ha,hb.le.trans (Finset.mem_Icc.mp hk).2⟩))

private def row (i : ℕ) := row24.getD (i-1) 0

private lemma proposal_valid : Valid 24 row := by
  apply (valid_iff ..).mpr
  unfold corners tests
  decide

set_option maxRecDepth 12000 in
private lemma proposal_height : height 24 row = 23 := by decide

private theorem at_most {n : ℕ} {f : ℕ → ℕ} (hf : IsRow n f) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) : f i ≤ height n f + 1 := by
  obtain ⟨j,hj,hfj⟩ := has_one ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2) hf
  have h : f i - f j ≤ height n f := Finset.le_sup (b := (i,j))
    (f := fun p : ℕ × ℕ => f p.1 - f p.2) (Finset.mem_product.mpr ⟨hi,hj⟩)
  omega

private def small (v : Fin 24 → Fin 25) (i : ℕ) : ℕ :=
  if h : i-1 < 24 then (v ⟨i-1,h⟩).val else 0

-- The first two residuals concern finite profiles with integer determinant tests.
-- The parabola bounds every coordinate of a minimizing row by n squared plus one.
def H1 : Prop := ∀ n, Even n → ∀ u : Profile n, winner u →
  ∃ c, ∀ i ∈ Finset.Icc 1 n, lift u i + lift u (n + 1 - i) = c

def H2 : Prop := ∀ n, Even n → 2 ≤ n → ∀ (u : Profile n) (v : Profile (n-1)),
  winner u → winner v →
  (Finset.Icc 1 n).sup (lift u) = (Finset.Icc 1 (n-1)).sup (lift v)

-- The proposed 24th row has verified height 23 and every point is exposed.
-- Only the finite lower bound and the tie-breaking comparison remain.
def H3 : Prop := ∀ v : Fin 24 → Fin 25, corners 24 (small v) → height 24 (small v) ≤ 23 →
  height 24 (small v) = 23 ∧ ¬ before 24 (small v) row

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a285521.main := by
  intro h1 h2 h3
  refine ⟨?_,?_,?_⟩
  · intro n f hn hf
    obtain ⟨u,hu,he⟩ := of_row hf
    obtain ⟨c,hc⟩ := h1 n hn u hu
    refine ⟨c, fun i hi => ?_⟩
    have hij := Finset.mem_Icc.mp hi
    simpa only [he i hi, he _ (Finset.mem_Icc.mpr
      (show 1 ≤ n + 1 - i ∧ n + 1 - i ≤ n by omega))] using hc i hi
  · intro n f g hn ht hf hg
    obtain ⟨u,hu,he⟩ := of_row hf
    obtain ⟨v,hv,he'⟩ := of_row hg
    exact (Finset.sup_congr rfl he).symm.trans ((h2 n hn ht u v hu hv).trans (Finset.sup_congr rfl he'))
  · intro f hf i ha hb
    let I := Finset.Icc 1 24
    have hfheight : height 24 f ≤ 23 := (hf.2.1 _ proposal_valid).trans_eq proposal_height
    let v : Fin 24 → Fin 25 := fun j => ⟨f (j.val+1), by
      have h := at_most hf (Finset.mem_Icc.mpr (show 1 ≤ j.val+1 ∧ j.val+1 ≤ 24 by omega))
      omega⟩
    have eqv (j : ℕ) (hj : j ∈ I) : small v j = f j := by
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      simp [small, v, show j-1 < 24 by omega, Nat.sub_add_cancel hl]
    have hcf := (valid_iff ..).mp hf.1
    have hcv : corners 24 (small v) := by
      refine ⟨fun j hj => (eqv j hj).trans_ge (hcf.1 j hj), fun j hj => ?_⟩
      have tr (s : ℤ) (h : tests 24 f j s) : tests 24 (small v) j s := by
        intro a ha haj b hb hjb
        rw [eqv j hj,eqv a ha,eqv b hb]
        exact h a ha haj b hb hjb
      exact (hcf.2 j hj).imp (tr _) (tr _)
    have he := height_agrees eqv
    obtain ⟨h23,notBefore⟩ := h3 v hcv (he.trans_le hfheight)
    change f i = row i
    by_contra hne
    let D := I.filter (fun j => f j ≠ row j)
    have dh : D.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha,hb⟩,hne⟩⟩
    let k := D.min' dh
    obtain ⟨hk,hneq⟩ := Finset.mem_filter.mp (D.min'_mem dh)
    have agreeEarlier (j : ℕ) (hl : 1 ≤ j) (hu : j < k) : f j = row j := by
      by_contra hnj
      have hj : j ∈ I := Finset.mem_Icc.mpr ⟨hl,hu.le.trans (Finset.mem_Icc.mp hk).2⟩
      have := D.min'_le j (Finset.mem_filter.mpr ⟨hj,hnj⟩)
      exact (not_lt_of_ge this) hu
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · apply notBefore
      refine ⟨k,hk,fun j hj => ?_,(eqv k hk).trans_lt hlt⟩
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
      exact (eqv j (Finset.mem_Icc.mpr ⟨hl,hu.le.trans (Finset.mem_Icc.mp hk).2⟩)).trans (agreeEarlier j hl hu)
    · exact hf.2.2 ⟨row,proposal_valid,proposal_height.trans (h23.symm.trans he),k,hk,
        fun j hl hu => (agreeEarlier j hl hu).symm,hgt⟩

end OMA.R_oeis_a285521_R1
