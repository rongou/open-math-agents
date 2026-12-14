import OMAStatements.S_mo_333668

open scoped BigOperators Topology
open OMA.S_mo_333668

namespace OMA.Mo333668

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]

private lemma c_one {D : Type*} [AddCommGroup D] {f : G → D}
    (hf : CharMap f) : f 1 = 0 := by
  have h := hf.2 1 1
  simp only [one_mul] at h
  exact add_eq_left.mp h.symm

private lemma c_inv {D : Type*} [AddCommGroup D] {f : G → D}
    (hf : CharMap f) (x : G) : f x⁻¹ = -f x := by
  have h := hf.2 x⁻¹ x
  rw [inv_mul_cancel, c_one hf] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma c_pow {D : Type*} [AddCommGroup D] {f : G → D}
    (hf : CharMap f) (x : G) (n : ℕ) : f (x ^ n) = n • f x := by
  induction n with
  | zero => simp [c_one hf]
  | succ n ih => rw [pow_succ, hf.2, ih, succ_nsmul]

private lemma u_pow {u : G → ZMod p} {t : G} (hu : CharMap u) (ht : u t = 1)
    (n : ℕ) : u (t ^ n) = n := by
  simp [c_pow hu, ht, nsmul_eq_mul]

private lemma p_zero (a : A) : p • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

omit [TopologicalSpace G] in
private lemma corr_succ (v : G → A) (t : G) (n : ℕ) :
    correction v t (n + 1) = correction v t n - v (t ^ n) := by
  simp only [correction, Finset.sum_range_succ]
  abel

private lemma prim_iff {u : G → ZMod p} {v b : G → A} :
    Primitive u v b ↔ IsLocallyConstant b ∧
      ∀ x y, b (x * y) = b x + b y - u x • v y := by
  unfold Primitive
  constructor <;> rintro ⟨hl, h⟩ <;> refine ⟨hl, fun x y => ?_⟩
  · have e := h x y
    rw [← e]
    abel
  · rw [h]
    abel

private lemma extract_test {u : G → ZMod p} {v b : G → A} {t : G}
    (hu : CharMap u) (ht : u t = 1)
    (hb : Primitive u v b) :
    Test u v t (fun g => if u g = 0 then b g else 0) := by
  obtain ⟨hl, hb⟩ := prim_iff.mp hb
  have h1 : b 1 = 0 := by
    have e := hb 1 1
    simp only [one_mul, c_one hu, zero_smul, sub_zero] at e
    exact add_eq_left.mp e.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    filter_upwards [hu.1.eventually_eq x, hl.eventually_eq x] with y hy hyb
    rw [hy, hyb]
  · intro x hx
    simp [hx]
  · intro x y hx hy
    simp [hu.2, hx, hy, hb]
  · intro h hh
    have hc : u (t * h * t⁻¹) = 0 := by
      simp [hu.2, hh, c_inv hu]
    have hi := hb t t⁻¹
    rw [mul_inv_cancel, h1, ht, one_smul] at hi
    simp only [hc, hh, if_pos, hb, ht, one_smul, hu.2, add_zero]
    calc
      _ = b h - v h + (b t + b t⁻¹ - v t⁻¹) := by abel
      _ = _ := by rw [← hi, add_zero]
  · have hpow (n : ℕ) : b (t ^ n) = n • b t + correction v t n := by
      induction n with
      | zero => simp [h1, correction]
      | succ n ih =>
        rw [pow_succ', hb, ih, ht, one_smul, succ_nsmul, corr_succ]
        abel
    simp [u_pow hu ht, hpow, p_zero]

private lemma construct_prim [IsTopologicalGroup G] {u : G → ZMod p} {v L : G → A}
    {t : G} (hu : CharMap u) (hv : CharMap v) (ht : u t = 1)
    (hL : Test u v t L) : Primitive u v (formula u v t L) := by
  obtain ⟨hl, _, hadd, hconj, hp⟩ := hL
  let b := formula u v t L
  have hL1 : L 1 = 0 := by
    have e := hadd 1 1 (c_one hu) (c_one hu)
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have coord (g : G) : u (g * (t ^ (u g).val)⁻¹) = 0 := by
    simp [hu.2, c_inv hu, u_pow hu ht]
  have step (k : G) (n : ℕ) (hk : u k = 0) (hn : n < p) :
      b (k * t ^ n) = L k + correction v t n := by
    have e : (u (k * t ^ n)).val = n := by
      rw [hu.2, hk, zero_add, u_pow hu ht, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
    simp [b, formula, e, mul_assoc]
  have bp (k : G) (hk : u k = 0) : b k = L k := by
    simp [b, formula, hk, correction]
  have up : u (t ^ p) = 0 := by rw [u_pow hu ht, ZMod.natCast_self]
  have step_le (k : G) (n : ℕ) (hk : u k = 0) (hn : n ≤ p) :
      b (k * t ^ n) = L k + correction v t n := by
    rcases lt_or_eq_of_le hn with h | rfl
    · exact step k n hk h
    · rw [bp _ (by simp [hu.2, hk, up]), hadd _ _ hk up, hp]
  let P (x : G) := ∀ y, b (x * y) = b x + b y - u x • v y
  have pk (k : G) (hk : u k = 0) : P k := by
    intro y
    let n := (u y).val
    let h := y * (t ^ n)⁻¹
    have hh : u h = 0 := coord y
    have ey : y = h * t ^ n := by simp [h, mul_assoc]
    have hn : n < p := ZMod.val_lt _
    calc
      b (k * y) = b ((k * h) * t ^ n) :=
        (congrArg (fun q => b (k * q)) ey).trans (congrArg b (mul_assoc _ _ _).symm)
      _ = L k + b y := by
        rw [step _ _ (by simp [hu.2, hk, hh]) hn, hadd _ _ hk hh,
          show b y = L h + correction v t n from (congrArg b ey).trans (step h n hh hn), add_assoc]
      _ = _ := by rw [bp k hk, hk, zero_smul, sub_zero]
  have pt : P t := by
    intro y
    let n := (u y).val
    let h := y * (t ^ n)⁻¹
    have hh : u h = 0 := coord y
    have ey : y = h * t ^ n := by simp [h, mul_assoc]
    have hn : n < p := ZMod.val_lt _
    have hc : u (t * h * t⁻¹) = 0 := by simp [hu.2, hh, c_inv hu]
    have et : b t = 0 := by
      simpa [hL1, corr_succ, correction, c_one hv] using
        (step 1 1 (c_one hu) (Fact.out : p.Prime).one_lt)
    have eb : b y = L h + correction v t n := (congrArg b ey).trans (step h n hh hn)
    calc
      b (t * y) = b ((t * h * t⁻¹) * t ^ (n + 1)) := by
        refine (congrArg (fun q => b (t * q)) ey).trans (congrArg b ?_)
        rw [pow_succ']
        group
      _ = _ := by
        rw [step_le _ _ hc (by omega), hconj h hh, corr_succ, et, zero_add, ht, one_smul,
          eb, show v y = v h + v (t ^ n) from (congrArg v ey).trans (hv.2 _ _)]
        abel
  have pm (x y : G) (hx : P x) (hy : P y) : P (x * y) := by
    intro z
    rw [mul_assoc, hx, hy, hx, hu.2, hv.2, smul_add, add_smul]
    abel
  have pn (n : ℕ) : P (t ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using pk 1 (c_one hu)
    | succ n ih => rw [pow_succ]; exact pm _ _ ih pt
  apply prim_iff.mpr
  refine ⟨?_, fun x => ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    have he := (continuous_mul_const ((t ^ (u x).val)⁻¹)).continuousAt.tendsto.eventually
      (hl.eventually_eq (x * (t ^ (u x).val)⁻¹))
    filter_upwards [hu.1.eventually_eq x, he] with y hy hyl
    simpa [b, formula, hy] using congrArg (fun a => a + correction v t (u x).val) hyl
  · have e := pm _ _ (pk _ (coord x)) (pn (u x).val)
    simpa [mul_assoc] using e

private lemma shift_sum {D : Type*} [AddCommMonoid D] (a : ZMod p) (f : ZMod p → D) :
    (∑ i : ZMod p, f (i - a)) = ∑ i : ZMod p, f i := by
  simp only [sub_eq_add_neg]
  exact Equiv.sum_comp (Equiv.addRight (-a)) f

omit [TopologicalSpace G] in
private lemma action_nsmul {B : Type*} [AddCommGroup B] [DistribMulAction G B]
    (g : G) (n : ℕ) (b : B) : g • (n • b) = n • (g • b) :=
  map_nsmul (DistribSMul.toAddMonoidHom B g) n b

private lemma norm_prim {u : G → ZMod p} {v : G → A} {t : G}
    (hu : CharMap u) (ht : u t = 1)
    {B : Type*} [AddCommGroup B] [DistribMulAction G B]
    (j : A →+ B) (readRoot : B → A)
    (hread : ∀ x, p • x = (0 : B) → j (readRoot x) = x)
    (hinj : Function.Injective j) (hfix : ∀ (g : G) x, g • j x = j x)
    (horb : ∀ x : B, IsLocallyConstant (fun g : G => g • x))
    (hdiv : ∀ z : B, ∃ s : B, p • s = z)
    (eval : B → ZMod p)
    (hnorm : ∀ a : B, (∀ g : G, g • a = a) →
      (eval a = 0 ↔ ∃ z, NormFiber u t a z))
    (r : B) (hr : ∀ g : G, j (v g) = g • r - r)
    (he : eval (p • r) = 0) :
    (∃ z s : B, NormFiber u t (p • r) z ∧ p • s = z) ∧
    ∀ z s : B, NormFiber u t (p • r) z → p • s = z →
      (∀ g i, j (readRoot (ratio u t s g i)) = ratio u t s g i) ∧
      (∀ g, ∑ i : ZMod p, readRoot (ratio u t s g i) = v g) ∧
      Primitive u v (moment u t readRoot s) ∧
      Test u v t (fun g => if u g = 0 then moment u t readRoot s g else 0) := by
  have invariant (g : G) : g • (p • r) = p • r := by
    have e := congrArg (fun b : B => p • b) (hr g)
    rw [← map_nsmul, p_zero, map_zero, nsmul_sub] at e
    rw [action_nsmul]
    exact sub_eq_zero.mp e.symm
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := (hnorm _ invariant).mp he
    obtain ⟨s, hs⟩ := hdiv z
    exact ⟨z, s, hz, hs⟩
  intro z s hz hs
  obtain ⟨hk, hsum⟩ := hz
  let R (g : G) (i : ZMod p) := readRoot (ratio u t s g i)
  have read (g : G) (i : ZMod p) : j (R g i) = ratio u t s g i := by
    apply hread
    have h : u ((t ^ i.val)⁻¹ * (g * t ^ (i - u g).val)) = 0 := by
      simp only [hu.2, c_inv hu, u_pow hu ht, ZMod.natCast_zmod_val]
      abel
    have eq := congrArg (fun b : B => (t ^ i.val) • b) (hk _ h)
    simp only [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul] at eq
    simp only [ratio, nsmul_sub, ← action_nsmul, hs, ← mul_smul, eq, sub_self]
  have sumR (g : G) : ∑ i : ZMod p, R g i = v g := by
    let S : B := ∑ i : ZMod p, (t ^ i.val) • s
    have hS : p • S = p • r := by
      simpa only [S, Finset.smul_sum, ← action_nsmul, hs] using hsum
    have hfixS : g • (S - r) = S - r := by
      have e : j (readRoot (S - r)) = S - r := hread _ (by rw [nsmul_sub, hS, sub_self])
      rw [← e, hfix]
    apply hinj
    rw [map_sum, hr]
    simp only [read, ratio, Finset.sum_sub_distrib]
    rw [shift_sum (u g) (fun i => g • ((t ^ i.val) • s))]
    have hSmul : (∑ i : ZMod p, g • ((t ^ i.val) • s)) = g • S :=
      (map_sum (DistribSMul.toAddMonoidHom B g) _ _).symm
    rw [hSmul]
    rw [smul_sub] at hfixS
    exact sub_eq_sub_iff_add_eq_add.mpr
      ((sub_eq_sub_iff_add_eq_add.mp hfixS).trans (add_comm _ _))
  have addR (x y : G) (i : ZMod p) : R (x * y) i = R x i + R y (i - u x) := by
    apply hinj
    rw [map_add, read, read, read]
    have e := hfix x (R y (i - u x))
    rw [read] at e
    have hi : i - u (x * y) = i - u x - u y := by rw [hu.2, sub_sub]
    simp only [ratio, hi, smul_sub, mul_smul] at e ⊢
    rw [← e]
    abel
  have locR (i : ZMod p) : IsLocallyConstant (fun g => i • R g i) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    filter_upwards [hu.1.eventually_eq x, (horb ((t ^ (i - u x).val) • s)).eventually_eq x]
      with y hy hs'
    simp only [R, ratio, hy, hs']
  have locM : IsLocallyConstant (moment u t readRoot s) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    have e : ∀ᶠ y in 𝓝 x, ∀ i : ZMod p, i • R y i = i • R x i :=
      Filter.eventually_all.mpr (fun i => (locR i).eventually_eq x)
    filter_upwards [e] with y hy
    simp only [moment]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hy i)
  have prim : Primitive u v (moment u t readRoot s) := by
    apply prim_iff.mpr
    refine ⟨locM, fun x y => ?_⟩
    change -(∑ i : ZMod p, i • R (x * y) i) =
      -(∑ i : ZMod p, i • R x i) + -(∑ i : ZMod p, i • R y i) - u x • v y
    have e : (∑ i : ZMod p, i • R y (i - u x)) =
        ∑ i : ZMod p, (i + u x) • R y i := by
      rw [← shift_sum (u x) (fun i => (i + u x) • R y i)]
      simp
    simp only [addR, smul_add, Finset.sum_add_distrib, e, add_smul]
    rw [← Finset.smul_sum, sumR]
    abel
  exact ⟨read, sumR, prim, extract_test hu ht prim⟩

end OMA.Mo333668

open OMA.Mo333668 in
theorem OMA.solution : type_of% @OMA.S_mo_333668.main := by
  intro G A _ _ _ p _ _ _ u v hu hv
  refine ⟨?_, ?_, ?_, fun t ht => ⟨?_, fun _ => construct_prim hu hv ht, ?_⟩⟩
  · intro h
    exact ⟨IsLocallyConstant.const 0, by simp [h]⟩
  · intro h
    exact ⟨IsLocallyConstant.const 0, by simp [h]⟩
  · intro h
    push Not at h
    obtain ⟨g, hg⟩ := h
    refine ⟨g ^ (u g)⁻¹.val, ?_⟩
    rw [c_pow hu, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hg]
  · exact ⟨fun ⟨b, hb⟩ => ⟨_, extract_test hu ht hb⟩,
      fun ⟨L, hL⟩ => ⟨_, construct_prim hu hv ht hL⟩⟩
  · intro B _ _ j readRoot hread hinj hfix horb hdiv eval hnorm r hr he
    exact norm_prim hu ht j readRoot hread hinj hfix horb hdiv eval hnorm r hr he
