import OMAStatements.S_mo_333668

-- Credit: @bigdegenenergy
namespace OMA.R_mo_333668_R1

open S_mo_333668
open scoped BigOperators

-- The scalar correction for concatenating two strings of powers, including a carry.
def H1 : Prop :=
  ∀ (p n m : ℕ),
    (∑ i ∈ Finset.range (n + m), (i : ZMod p)) =
      (∑ i ∈ Finset.range n, (i : ZMod p)) + (∑ i ∈ Finset.range m, (i : ZMod p)) +
        (n : ZMod p) * (m : ZMod p)

-- Translation of the first moment in the free module on the cyclic index set.
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p),
    (∑ i : ZMod p, Finsupp.single (i - a) i) =
      (∑ i : ZMod p, Finsupp.single i i) + ∑ i : ZMod p, Finsupp.single i a

theorem correction_weights : H1 := by
  intro p n m
  rw [Finset.sum_range_add]
  simp_rw [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem cyclic_weights : H2 := by
  intro p _ a
  have h : (∑ i : ZMod p, Finsupp.single (i - a) i) =
      ∑ i : ZMod p, Finsupp.single i (i + a) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ (fun i => ?_)
    simp
  rw [h]
  simp only [Finsupp.single_add, Finset.sum_add_distrib]

section Algebra

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]

private theorem char_one {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f) :
    f 1 = 0 := by
  have h := hf.2 (1 : G) 1
  rw [one_mul, left_eq_add] at h
  exact h

private theorem char_inv {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f)
    (g : G) : f g⁻¹ = -f g := by
  have h := hf.2 g g⁻¹
  rw [mul_inv_cancel, char_one hf] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem char_pow {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f)
    (t : G) (n : ℕ) : f (t ^ n) = n • f t := by
  induction n with
  | zero => simp [char_one hf]
  | succ n ih => rw [pow_succ, hf.2, ih, succ_nsmul, add_comm]

private theorem pow_coord {u : G → ZMod p} (hu : CharMap u) {t : G} (ht : u t = 1)
    (n : ℕ) : u (t ^ n) = (n : ZMod p) := by
  rw [char_pow hu, ht, nsmul_one]

private theorem conjugate_char {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f)
    (g h : G) : f (g * h * g⁻¹) = f h := by
  rw [hf.2, hf.2, char_inv hf]
  abel

private theorem correction_succ (v : G → A) (t : G) (n : ℕ) :
    correction v t (n + 1) = correction v t n - v (t ^ n) := by
  unfold correction
  rw [Finset.sum_range_succ]
  abel

private theorem correction_scalar {v : G → A} (hv : CharMap v) (t : G) (n : ℕ) :
    correction v t n = -(∑ i ∈ Finset.range n, (i : ZMod p)) • v t := by
  unfold correction
  rw [neg_smul, Finset.sum_smul]
  simp_rw [char_pow hv, Nat.cast_smul_eq_nsmul]

private theorem correction_add (weights : H1) {v : G → A} (hv : CharMap v) (t : G) (n m : ℕ) :
    correction v t (n + m) =
      correction v t n + correction v t m - (n : ZMod p) • v (t ^ m) := by
  simp only [correction_scalar (p := p) hv, weights p n m, char_pow hv,
    ← Nat.cast_smul_eq_nsmul (ZMod p) m, neg_smul, add_smul, mul_smul]
  abel

private theorem conjugate_iterate {u : G → ZMod p} {v L : G → A} {t : G}
    (hu : CharMap u) (hv : CharMap v) (hL : Test u v t L) (n : ℕ) (h : G)
    (hh : u h = 0) : L (t ^ n * h * (t ^ n)⁻¹) = L h - (n : ZMod p) • v h := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hconj : t ^ (n + 1) * h * (t ^ (n + 1))⁻¹ =
          t * (t ^ n * h * (t ^ n)⁻¹) * t⁻¹ := by rw [pow_succ']; group
      rw [hconj, hL.2.2.2.1 _ ((conjugate_char hu _ _).trans hh), ih,
        conjugate_char hv, Nat.cast_succ, add_smul, one_smul]
      abel

private theorem fiber_formula (weights : H1) {u : G → ZMod p} {v L : G → A} {t : G}
    (hu : CharMap u) (hv : CharMap v) (ht : u t = 1) (hL : Test u v t L)
    (h : G) (hh : u h = 0) (n : ℕ) (hn : n < p + p) :
    formula u v t L (h * t ^ n) = L h + correction v t n := by
  have hcoord : u (h * t ^ n) = (n : ZMod p) := by rw [hu.2, hh, zero_add, pow_coord hu ht]
  unfold formula
  rw [hcoord]
  by_cases hlt : n < p
  · rw [ZMod.val_natCast_of_lt hlt]
    simp [mul_assoc]
  · let m := n - p
    have heq : n = p + m := by dsimp [m]; omega
    have hmp : m < p := by omega
    have hval : ((n : ℕ) : ZMod p).val = m := by
      rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.val_natCast_of_lt hmp]
    rw [hval]
    have hcarry : h * t ^ n * (t ^ m)⁻¹ = h * t ^ p := by
      rw [heq, pow_add]; group
    rw [hcarry, hL.2.2.1 h _ hh (by rw [pow_coord hu ht, ZMod.natCast_self]), hL.2.2.2.2]
    have hc : correction v t n = correction v t p + correction v t m := by
      rw [heq, correction_add (p := p) weights hv, ZMod.natCast_self, zero_smul, sub_zero]
    rw [hc]
    abel

private theorem reconstruction (weights : H1) {u : G → ZMod p} {v L : G → A} {t : G}
    (hu : CharMap u) (hv : CharMap v) (ht : u t = 1) (hL : Test u v t L) (x y : G) :
    formula u v t L y - formula u v t L (x * y) + formula u v t L x = u x • v y := by
  let n := (u x).val
  let m := (u y).val
  let a := x * (t ^ n)⁻¹
  let b := y * (t ^ m)⁻¹
  let c := t ^ n * b * (t ^ n)⁻¹
  have hnx : (n : ZMod p) = u x := ZMod.natCast_zmod_val _
  have hmy : (m : ZMod p) = u y := ZMod.natCast_zmod_val _
  have ha : u a = 0 := by dsimp [a]; rw [hu.2, char_inv hu, pow_coord hu ht, hnx, add_neg_cancel]
  have hb : u b = 0 := by dsimp [b]; rw [hu.2, char_inv hu, pow_coord hu ht, hmy, add_neg_cancel]
  have hc : u c = 0 := (conjugate_char hu _ _).trans hb
  have hx : a * t ^ n = x := by dsimp [a]; group
  have hy : b * t ^ m = y := by dsimp [b]; group
  have hxy : x * y = (a * c) * t ^ (n + m) := by
    rw [pow_add]
    dsimp [a, b, c]
    group
  have hlt : n + m < p + p := Nat.add_lt_add (ZMod.val_lt (u x)) (ZMod.val_lt (u y))
  have hF : formula u v t L (x * y) = L a + L c + correction v t (n + m) := by
    rw [hxy, fiber_formula weights hu hv ht hL _ (by rw [hu.2, ha, hc, add_zero]) _ hlt,
      hL.2.2.1 _ _ ha hc]
  have hxF : formula u v t L x = L a + correction v t n := rfl
  have hyF : formula u v t L y = L b + correction v t m := rfl
  have hvy : v y = v b + v (t ^ m) := hy ▸ hv.2 b (t ^ m)
  rw [hF, hxF, hyF, show L c = _ from conjugate_iterate hu hv hL n b hb,
    correction_add (p := p) weights hv, hnx, hvy, smul_add]
  abel

private theorem formula_locallyConstant [IsTopologicalGroup G] {u : G → ZMod p} {v L : G → A}
    {t : G} (hu : CharMap u) (hL : Test u v t L) : IsLocallyConstant (formula u v t L) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h := (hL.1.comp_continuous (continuous_mul_const (t ^ (u x).val)⁻¹)).eventually_eq x
  filter_upwards [hu.1.eventually_eq x, h] with y hy hLy
  simpa only [formula, hy, Function.comp_apply] using
    congrArg (fun a => a + correction v t (u x).val) hLy

private theorem primitive_mul {u : G → ZMod p} {v b : G → A} (h : Primitive u v b)
    (x y : G) : b (x * y) = b x + b y - u x • v y := by
  have e := h.2 x y
  calc
    b (x * y) = b x + b y - (b y - b (x * y) + b x) := by abel
    _ = _ := by rw [e]

private theorem primitive_test {u : G → ZMod p} {v b : G → A} {t : G}
    (hu : CharMap u) (ht : u t = 1) (h : Primitive u v b) :
    Test u v t (fun g => if u g = 0 then b g else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hu.1.comp₂ h.1 (fun a b => if a = 0 then b else 0)
  · intro x hx
    simp [hx]
  · intro x y hx hy
    simp [hu.2, hx, hy, primitive_mul h]
  · intro x hx
    let k := t * x * t⁻¹
    have hk : u k = 0 := (conjugate_char hu _ _).trans hx
    have he : k * t = t * x := by dsimp [k]; group
    have hkt := primitive_mul h k t
    rw [hk, zero_smul, sub_zero, he, primitive_mul h t x, ht, one_smul] at hkt
    change (if u k = 0 then b k else 0) = (if u x = 0 then b x else 0) - v x
    rw [if_pos hk, if_pos hx]
    calc
      b k = (b k + b t) - b t := by abel
      _ = b x - v x := by rw [← hkt]; abel
  · have hzero : b 1 = 0 := by
      simpa [char_one hu] using h.2 1 1
    have hp : ∀ n : ℕ, b (t ^ n) = n • b t + correction v t n := by
      intro n
      induction n with
      | zero => simp [hzero, correction]
      | succ n ih =>
          rw [pow_succ' t n, primitive_mul h, ih, ht, one_smul, correction_succ, succ_nsmul]
          abel
    have hk : u (t ^ p) = 0 := by rw [pow_coord hu ht, ZMod.natCast_self]
    change (if u (t ^ p) = 0 then b (t ^ p) else 0) = correction v t p
    rw [if_pos hk, hp, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, zero_add]

private theorem lc_sum {I : Type*} (s : Finset I) (f : I → G → A)
    (hf : ∀ i, IsLocallyConstant (f i)) : IsLocallyConstant (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Filter.Eventually.of_forall (fun _ => by simp)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).comp₂ ih (· + ·)

private theorem cyclic_moment (weights : H2) {u : G → ZMod p} {v : G → A}
    {k : G → ZMod p → A} (hloc : ∀ i, IsLocallyConstant (fun g => k g i))
    (hshift : ∀ x y i, k (x * y) i = k x i + k y (i - u x))
    (hsum : ∀ g, ∑ i : ZMod p, k g i = v g) :
    Primitive u v (fun g => -∑ i : ZMod p, i • k g i) := by
  refine ⟨?_, ?_⟩
  · exact (lc_sum Finset.univ (fun i g => i • k g i) (fun i => (hloc i).comp (i • ·))).comp (- ·)
  · intro x y
    have hreindex : (∑ i : ZMod p, i • k y (i - u x)) =
        (∑ i : ZMod p, i • k y i) + u x • v y := by
      have h := congrArg (Finsupp.linearCombination (ZMod p) (k y)) (weights p (u x))
      simpa only [map_sum, map_add, Finsupp.linearCombination_single, ← Finset.smul_sum, hsum] using h
    dsimp only
    simp_rw [hshift x y, smul_add, Finset.sum_add_distrib, hreindex]
    abel

variable {B : Type*} [AddCommGroup B] [DistribMulAction G B]

private theorem torsion_A (a : A) : p • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

private theorem norm_ratios {u : G → ZMod p} {v : G → A} {t : G}
    (j : A →+ B) (readRoot : B → A) {r z s : B}
    (hu : CharMap u) (ht : u t = 1) (hz : NormFiber u t (p • r) z) (hs : p • s = z)
    (hread : ∀ b, p • b = (0 : B) → j (readRoot b) = b)
    (hfixed : ∀ (g : G) a, g • j a = j a) (hr : ∀ g, j (v g) = g • r - r) :
    (∀ g i, j (readRoot (ratio u t s g i)) = ratio u t s g i) ∧
    (∀ g, ∑ i : ZMod p, ratio u t s g i = j (v g)) := by
  refine ⟨?_, ?_⟩
  · intro g i
    apply hread
    let a := t ^ i.val
    let b := t ^ (i - u g).val
    have ha : u a = i := (pow_coord hu ht _).trans (ZMod.natCast_zmod_val _)
    have hb : u b = i - u g := (pow_coord hu ht _).trans (ZMod.natCast_zmod_val _)
    have hk : u (a⁻¹ * g * b) = 0 := by
      rw [hu.2, hu.2, char_inv hu, ha, hb]
      abel
    have h := congrArg (fun c : B => a • c) (hz.1 _ hk)
    have he : a * (a⁻¹ * g * b) = g * b := by group
    simp only [← mul_smul, he] at h
    change p • (g • (b • s) - a • s) = 0
    rw [nsmul_sub, ← smul_comm g p, ← smul_comm b p, ← smul_comm a p, hs, ← mul_smul, h, sub_self]
  · intro g
    let w := ∑ i : ZMod p, (t ^ i.val) • s
    have hw : p • w = p • r := by
      dsimp [w]
      rw [Finset.smul_sum]
      simp_rw [← smul_comm _ p, hs]
      exact hz.2
    have hwr : p • (w - r) = 0 := by rw [nsmul_sub, hw, sub_self]
    have hf : g • (w - r) = w - r := by rw [← hread _ hwr, hfixed]
    rw [smul_sub] at hf
    have reindex : (∑ i : ZMod p, (t ^ (i - u g).val) • s) = w :=
      Fintype.sum_equiv (Equiv.subRight (u g)) _ _ (fun _ => rfl)
    calc
      ∑ i : ZMod p, ratio u t s g i = g • w - w := by
        simp only [ratio, Finset.sum_sub_distrib, ← Finset.smul_sum, reindex, w]
      _ = g • r - r := by
        calc
          g • w - w = (g • w - g • r) + (g • r - w) := by abel
          _ = _ := by rw [hf]; abel
      _ = j (v g) := (hr g).symm

private theorem ratios_locallyConstant {u : G → ZMod p} {t : G} (hu : CharMap u)
    (horbit : ∀ x : B, IsLocallyConstant (fun g : G => g • x)) (s : B) (i : ZMod p) :
    IsLocallyConstant (fun g => ratio u t s g i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [hu.1.eventually_eq x, (horbit ((t ^ (i - u x).val) • s)).eventually_eq x] with y hy hact
  simpa only [ratio, hy] using congrArg (fun b => b - (t ^ i.val) • s) hact

private theorem ratio_cocycle {u : G → ZMod p} {t : G} (hu : CharMap u) (s : B)
    (x y : G) (i : ZMod p) :
    ratio u t s (x * y) i = ratio u t s x i + x • ratio u t s y (i - u x) := by
  have he : i - (u x + u y) = i - u x - u y := by abel
  simp only [ratio, hu.2, he, mul_smul, smul_sub]
  abel

end Algebra

theorem main : H1 → H2 → type_of% @OMA.S_mo_333668.main := by
  intro carry momentWeights G A _ _ _ p _ _ _ u v hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨IsLocallyConstant.const 0, fun x y => by simp [h x]⟩
  · intro h
    exact ⟨IsLocallyConstant.const 0, fun x y => by simp [h y]⟩
  · intro h
    obtain ⟨g, hg⟩ := not_forall.mp h
    refine ⟨g ^ ((u g)⁻¹).val, ?_⟩
    rw [char_pow hu, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hg]
  · intro t ht
    have build : ∀ L, Test u v t L → Primitive u v (formula u v t L) :=
      fun L hL => ⟨formula_locallyConstant hu hL, reconstruction carry hu hv ht hL⟩
    refine ⟨⟨?_, ?_⟩, build, ?_⟩
    · rintro ⟨b, hb⟩
      exact ⟨_, primitive_test hu ht hb⟩
    · rintro ⟨L, hL⟩
      exact ⟨_, build L hL⟩
    · intro B _ _ j readRoot hread hinj hfixed horbit hdiv eval heval r hr hzero
      have hinv : ∀ g : G, g • (p • r) = p • r := by
        intro g
        have h := congrArg (fun b : B => p • b) (hr g)
        rw [← map_nsmul, torsion_A, map_zero, nsmul_sub, ← smul_comm g p] at h
        exact sub_eq_zero.mp h.symm
      obtain ⟨z, hz⟩ := (heval _ hinv).mp hzero
      obtain ⟨s, hs⟩ := hdiv z
      refine ⟨⟨z, s, hz, hs⟩, ?_⟩
      intro z s hz hs
      obtain ⟨hroot, hrat⟩ := norm_ratios j readRoot hu ht hz hs hread hfixed hr
      have hsum (g : G) : ∑ i : ZMod p, readRoot (ratio u t s g i) = v g := by
        apply hinj
        rw [map_sum]
        simp_rw [hroot]
        exact hrat g
      have hprim : Primitive u v (moment u t readRoot s) := by
        apply cyclic_moment momentWeights (k := fun g i => readRoot (ratio u t s g i))
        · intro i
          exact (ratios_locallyConstant hu horbit s i).comp readRoot
        · intro x y i
          apply hinj
          rw [map_add, hroot, hroot, hroot, ratio_cocycle hu, ← hroot y (i - u x), hfixed]
        · exact hsum
      exact ⟨hroot, hsum, hprim, primitive_test hu ht hprim⟩

end OMA.R_mo_333668_R1
