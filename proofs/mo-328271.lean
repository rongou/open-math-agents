import OMAStatements.S_mo_328271
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_328271

namespace OMA.X328271

universe u

variable {K : Type u} [Field K]

lemma js_sub {d : ℕ} (x y : Fin d → K) : jordanShift (x - y) = jordanShift x - jordanShift y := by
  funext r; simp only [jordanShift, Pi.sub_apply]; split_ifs <;> simp

lemma js_zero {d : ℕ} : jordanShift (0 : Fin d → K) = 0 := by
  funext r; simp only [jordanShift, Pi.zero_apply]; split_ifs <;> rfl

lemma js_iter {d : ℕ} (k : ℕ) (w : Fin d → K) (r : Fin d) :
    (jordanShift^[k] w) r = if h : r.val + k < d then w ⟨r.val + k, h⟩ else 0 := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show (if h : r.val + 1 < d then (jordanShift^[k] w) ⟨r.val + 1, h⟩ else 0) = _
    by_cases h1 : r.val + 1 < d
    · rw [dif_pos h1, ih ⟨r.val + 1, h1⟩]
      by_cases h2 : r.val + 1 + k < d
      · rw [dif_pos h2, dif_pos (by omega)]; congr 2; simp only; omega
      · rw [dif_neg h2, dif_neg (by omega)]
    · rw [dif_neg h1, dif_neg (by omega)]

lemma js_nil {d : ℕ} (w : Fin d → K) : jordanShift^[d] w = 0 := by
  funext r; rw [js_iter]; rw [dif_neg (by omega)]; rfl

lemma js_ker {d : ℕ} (hd : 0 < d) (w : Fin d → K) (h : jordanShift w = 0) :
    w = w ⟨0, hd⟩ • Pi.single (⟨0, hd⟩ : Fin d) (1 : K) := by
  funext r
  by_cases hr : r.val = 0
  · have : r = ⟨0, hd⟩ := Fin.ext hr
    subst this; simp
  · have h1 := congrFun h ⟨r.val - 1, by omega⟩
    simp only [jordanShift, Pi.zero_apply] at h1
    rw [dif_pos (by omega)] at h1
    have : (⟨r.val - 1 + 1, by omega⟩ : Fin d) = r := Fin.ext (by simp; omega)
    rw [this] at h1
    rw [h1]
    have hne : r ≠ ⟨0, hd⟩ := fun e => hr (by rw [e])
    simp [Pi.single_apply, hne]

lemma jl_aux {d : ℕ} (hd : 0 < d) (a : (Fin d → K) → (Fin d → K))
    (hsmul : ∀ (c : K) v, a (c • v) = c • a v)
    (hJ : ∀ v, a (jordanShift v) = jordanShift (a v)) :
    ∀ k (w : Fin d → K), jordanShift^[k] w = 0 → a w = w → w ≠ 0 →
      a (Pi.single (⟨0, hd⟩ : Fin d) (1 : K)) = Pi.single (⟨0, hd⟩ : Fin d) (1 : K) := by
  intro k
  induction k with
  | zero => intro w h1 _ h3; exact absurd h1 h3
  | succ k ih =>
    intro w h1 h2 h3
    rw [Function.iterate_succ_apply] at h1
    by_cases hw : jordanShift w = 0
    · have e := js_ker hd w hw
      have hc : w ⟨0, hd⟩ ≠ 0 := by
        intro hc; apply h3; rw [e, hc, zero_smul]
      rw [e, hsmul] at h2
      exact smul_right_injective _ hc h2
    · exact ih _ h1 (by rw [hJ, h2]) hw

lemma jl {d : ℕ} (hd : 0 < d) (a : (Fin d → K) → (Fin d → K))
    (hadd : ∀ x y, a (x + y) = a x + a y)
    (hsmul : ∀ (c : K) v, a (c • v) = c • a v)
    (hJ : ∀ v, a (jordanShift v) = jordanShift (a v))
    (hid : ∀ v, a (a v) = a v) : (∀ v, a v = 0) ∨ (∀ v, a v = v) := by
  have ha0 : a 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  have hsub : ∀ x y, a (x - y) = a x - a y := by
    intro x y; have := hadd (x - y) y; simp at this; rw [this]; abel
  by_contra hc
  push Not at hc
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hc
  have e1 := jl_aux hd a hsmul hJ d (a v) (js_nil _) (hid v) hv
  set b : (Fin d → K) → (Fin d → K) := fun x => x - a x with hb
  have e2 := jl_aux hd b (fun c x => by simp [hb, hsmul, smul_sub])
    (fun x => by simp only [hb]; rw [js_sub, hJ]) d (b v') (js_nil _)
    (by simp only [hb]; rw [hsub, hid]; abel_nf) (by simp only [hb]; intro h; apply hv'; rw [sub_eq_zero] at h; exact h.symm)
  simp only [hb] at e2
  rw [e1, sub_self] at e2
  have := congrFun e2 ⟨0, hd⟩
  simp at this


section blocks
variable {d : ℕ}

lemma tb2_sub (x y : Fin 2 → Fin d → K) : tBlock2 (x - y) = tBlock2 x - tBlock2 y := by
  funext b; fin_cases b <;> simp [tBlock2]

lemma tb6_sub (x y : Fin 6 → Fin d → K) : tBlock6 (x - y) = tBlock6 x - tBlock6 y := by
  funext b; fin_cases b <;> simp [tBlock6]

lemma dg_sub (x y : Fin 6 → Fin d → K) : diffGBlock (x - y) = diffGBlock x - diffGBlock y := by
  funext b; fin_cases b <;> simp [diffGBlock, js_sub] <;> abel

lemma df_sub (x y : Fin 2 → Fin d → K) : diffFBlock (x - y) = diffFBlock x - diffFBlock y := by
  funext b; fin_cases b <;> simp [diffFBlock]

/-- decomposition of a 2-block vector -/
lemma dec2 (x : Fin 2 → Fin d → K) :
    x = Pi.single 0 (x 0) + tBlock2 (Pi.single 0 (x 1)) := by
  funext b; fin_cases b <;> simp [tBlock2]

/-- decomposition of a 6-block vector -/
lemma dec6 (x : Fin 6 → Fin d → K) :
    x = Pi.single 0 (x 0) + Pi.single 2 (x 2) + tBlock6 ![x 1, x 3, x 4, x 5, 0, 0] := by
  funext b; fin_cases b <;> simp [tBlock6]

lemma tt2 (v : Fin d → K) : tBlock6 (tBlock6 (Pi.single 2 v)) = 0 := by
  funext b; fin_cases b <;> simp [tBlock6]

lemma tt_kill (y : Fin 6 → Fin d → K) (h : tBlock6 (tBlock6 y) = 0) : y 0 = 0 ∧ y 1 = 0 := by
  have h3 := congrFun h 3
  have h5 := congrFun h 5
  simp [tBlock6] at h3 h5
  exact ⟨h3, h5⟩


structure Hyp (Φ0 Φ2 : (Fin 2 → Fin d → K) → (Fin 2 → Fin d → K))
    (Φ1 : (Fin 6 → Fin d → K) → (Fin 6 → Fin d → K)) : Prop where
  add0 : ∀ x y, Φ0 (x + y) = Φ0 x + Φ0 y
  add1 : ∀ x y, Φ1 (x + y) = Φ1 x + Φ1 y
  add2 : ∀ x y, Φ2 (x + y) = Φ2 x + Φ2 y
  t0 : ∀ x, Φ0 (tBlock2 x) = tBlock2 (Φ0 x)
  t1 : ∀ x, Φ1 (tBlock6 x) = tBlock6 (Φ1 x)
  t2 : ∀ x, Φ2 (tBlock2 x) = tBlock2 (Φ2 x)
  g : ∀ x, Φ0 (diffGBlock x) = diffGBlock (Φ1 x)
  f : ∀ u, Φ1 (diffFBlock u) = diffFBlock (Φ2 u)
  i0 : ∀ x, Φ0 (Φ0 x) = Φ0 x
  i1 : ∀ x, Φ1 (Φ1 x) = Φ1 x
  i2 : ∀ x, Φ2 (Φ2 x) = Φ2 x

lemma zero_of_add {α β : Type*} [AddGroup α] [AddGroup β] (Φ : α → β)
    (h : ∀ x y, Φ (x + y) = Φ x + Φ y) : Φ 0 = 0 := by
  have := h 0 0; simp at this; exact this

lemma neg_of_add {α β : Type*} [AddGroup α] [AddGroup β] (Φ : α → β)
    (h : ∀ x y, Φ (x + y) = Φ x + Φ y) (x : α) : Φ (-x) = -Φ x := by
  have := h (-x) x; rw [neg_add_cancel, zero_of_add Φ h] at this
  exact (neg_eq_of_add_eq_zero_left this.symm).symm

/-- two-block maps commuting with `t`: components -/
lemma two_comp (Ψ : (Fin 2 → Fin d → K) → (Fin 2 → Fin d → K))
    (hadd : ∀ x y, Ψ (x + y) = Ψ x + Ψ y) (ht : ∀ x, Ψ (tBlock2 x) = tBlock2 (Ψ x))
    (x : Fin 2 → Fin d → K) :
    Ψ x 0 = Ψ (Pi.single 0 (x 0)) 0 ∧
    Ψ x 1 = Ψ (Pi.single 0 (x 0)) 1 + Ψ (Pi.single 0 (x 1)) 0 := by
  conv_lhs => rw [dec2 x]
  conv => enter [2, 1]; rw [dec2 x]
  rw [hadd, ht]
  simp [tBlock2]

lemma two_zero (Ψ : (Fin 2 → Fin d → K) → (Fin 2 → Fin d → K))
    (hadd : ∀ x y, Ψ (x + y) = Ψ x + Ψ y) (ht : ∀ x, Ψ (tBlock2 x) = tBlock2 (Ψ x))
    (hi : ∀ x, Ψ (Ψ x) = Ψ x) (ha : ∀ v, Ψ (Pi.single 0 v) 0 = 0) (x : Fin 2 → Fin d → K) :
    Ψ x = 0 := by
  have hy0 : Ψ x 0 = 0 := by rw [(two_comp Ψ hadd ht x).1, ha]
  rw [← hi x]
  funext b; fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
    rw [(two_comp Ψ hadd ht _).1, ha]
  · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
    rw [(two_comp Ψ hadd ht _).2, ha, hy0]
    simp [zero_of_add Ψ hadd]


section hyp
variable {Φ0 Φ2 : (Fin 2 → Fin d → K) → (Fin 2 → Fin d → K)}
  {Φ1 : (Fin 6 → Fin d → K) → (Fin 6 → Fin d → K)}

lemma F1 (h : Hyp Φ0 Φ2 Φ1) (v : Fin d → K) :
    Φ1 (Pi.single 2 v) 0 = 0 ∧ Φ1 (Pi.single 2 v) 1 = 0 := by
  apply tt_kill
  rw [← h.t1, ← h.t1, tt2, zero_of_add Φ1 h.add1]

lemma F2 (h : Hyp Φ0 Φ2 Φ1) (v : Fin d → K) :
    Φ1 (Pi.single 2 v) 2 = Φ0 (Pi.single 0 v) 0 := by
  have e : diffGBlock (Pi.single (2 : Fin 6) v) = tBlock2 (Pi.single 0 (-v)) := by
    funext b; fin_cases b <;> simp [diffGBlock, tBlock2, js_zero]
  have := congrFun (h.g (Pi.single 2 v)) 1
  rw [e, h.t0, Pi.single_neg, neg_of_add Φ0 h.add0] at this
  simp only [diffGBlock, tBlock2] at this
  rw [(F1 h v).2, js_zero] at this
  simp only [Fin.isValue, Pi.neg_apply, zero_sub, neg_inj] at this
  exact this.symm

lemma F3 (h : Hyp Φ0 Φ2 Φ1) (v : Fin d → K) :
    Φ1 (Pi.single 0 v) 0 = Φ2 (Pi.single 0 v) 0 ∧
    Φ1 (Pi.single 2 v) 2 = Φ2 (Pi.single 0 v) 0 := by
  have e : diffFBlock (Pi.single (0 : Fin 2) v) =
      tBlock6 (tBlock6 (Pi.single 0 v)) + tBlock6 (Pi.single 2 v) := by
    funext b; fin_cases b <;> simp [diffFBlock, tBlock6]
  have h3 := congrFun (h.f (Pi.single 0 v)) 3
  have h4 := congrFun (h.f (Pi.single 0 v)) 4
  rw [e, h.add1, h.t1, h.t1, h.t1] at h3 h4
  simp only [diffFBlock, tBlock6, Pi.add_apply] at h3 h4
  rw [(F1 h v).2] at h3
  simp only [add_zero, zero_add] at h3 h4
  exact ⟨h3, h4⟩

lemma zeroCase (h : Hyp Φ0 Φ2 Φ1) (ha : ∀ v, Φ0 (Pi.single 0 v) 0 = 0) :
    (∀ x, Φ0 x = 0) ∧ (∀ x, Φ1 x = 0) ∧ (∀ x, Φ2 x = 0) := by
  have hp : ∀ v, Φ2 (Pi.single 0 v) 0 = 0 := fun v => by rw [← (F3 h v).2, F2 h, ha]
  have hα : ∀ v, Φ1 (Pi.single 0 v) 0 = 0 := fun v => by rw [(F3 h v).1, hp]
  have hg2 : ∀ v, Φ1 (Pi.single 2 v) 2 = 0 := fun v => by rw [F2 h, ha]
  have dec : ∀ x : Fin 6 → Fin d → K, Φ1 x = Φ1 (Pi.single 0 (x 0)) + Φ1 (Pi.single 2 (x 2)) +
      tBlock6 (Φ1 ![x 1, x 3, x 4, x 5, 0, 0]) := by
    intro x; conv_lhs => rw [dec6 x]
    rw [h.add1, h.add1, h.t1]
  have s1 : ∀ x, Φ1 x 0 = 0 := by
    intro x; rw [dec x]; simp [tBlock6, hα, (F1 h _).1]
  have s2 : ∀ x : Fin 6 → Fin d → K, x 0 = 0 → Φ1 x 1 = 0 ∧ Φ1 x 2 = 0 := by
    intro x hx; rw [dec x, hx, Pi.single_zero, zero_of_add Φ1 h.add1]
    simp [tBlock6, (F1 h _).2, hg2, s1]
  have s3 : ∀ x : Fin 6 → Fin d → K, x 0 = 0 → x 1 = 0 → x 2 = 0 →
      Φ1 x 3 = 0 ∧ Φ1 x 4 = 0 := by
    intro x h0 h1 h2; rw [dec x, h0, h2, Pi.single_zero, zero_of_add Φ1 h.add1]
    have := s2 ![x 1, x 3, x 4, x 5, 0, 0] (by simp [h1])
    simp [tBlock6, this.1, this.2, zero_of_add Φ1 h.add1]
  have s4 : ∀ x : Fin 6 → Fin d → K, x 0 = 0 → x 1 = 0 → x 2 = 0 → x 3 = 0 → x 4 = 0 →
      Φ1 x 5 = 0 := by
    intro x h0 h1 h2 h3 h4; rw [dec x, h0, h2, Pi.single_zero, zero_of_add Φ1 h.add1]
    have := s3 ![x 1, x 3, x 4, x 5, 0, 0] (by simp [h1]) (by simp [h3]) (by simp [h4])
    simp [tBlock6, this.1, zero_of_add Φ1 h.add1]
  refine ⟨two_zero Φ0 h.add0 h.t0 h.i0 ha, fun x => ?_, two_zero Φ2 h.add2 h.t2 h.i2 hp⟩
  set y := Φ1 x with hy
  have hyy : Φ1 y = y := h.i1 x
  have y0 : y 0 = 0 := by rw [← hyy]; exact s1 y
  have y12 := s2 y y0
  rw [hyy] at y12
  have y34 := s3 y y0 y12.1 y12.2
  rw [hyy] at y34
  have y5 := s4 y y0 y12.1 y12.2 y34.1 y34.2
  rw [hyy] at y5
  funext b; fin_cases b
  · exact y0
  · exact y12.1
  · exact y12.2
  · exact y34.1
  · exact y34.2
  · exact y5


lemma hyp_sub (h : Hyp Φ0 Φ2 Φ1) :
    Hyp (fun x => x - Φ0 x) (fun x => x - Φ2 x) (fun x => x - Φ1 x) := by
  have s0 : ∀ x y, Φ0 (x - y) = Φ0 x - Φ0 y := fun x y => by
    have := h.add0 (x - y) y; rw [sub_add_cancel] at this; rw [this]; abel
  have s1 : ∀ x y, Φ1 (x - y) = Φ1 x - Φ1 y := fun x y => by
    have := h.add1 (x - y) y; rw [sub_add_cancel] at this; rw [this]; abel
  have s2 : ∀ x y, Φ2 (x - y) = Φ2 x - Φ2 y := fun x y => by
    have := h.add2 (x - y) y; rw [sub_add_cancel] at this; rw [this]; abel
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [h.add0]; abel
  · rw [h.add1]; abel
  · rw [h.add2]; abel
  · rw [h.t0, tb2_sub]
  · rw [h.t1, tb6_sub]
  · rw [h.t2, tb2_sub]
  · rw [h.g, dg_sub]
  · rw [h.f, df_sub]
  · rw [s0, h.i0]; abel
  · rw [s1, h.i1]; abel
  · rw [s2, h.i2]; abel

lemma bandCore (hd : 0 < d) (h : Hyp Φ0 Φ2 Φ1)
    (hs : ∀ (c : K) x, Φ0 (c • x) = c • Φ0 x) :
    ((∀ x, Φ0 x = 0) ∧ (∀ x, Φ1 x = 0) ∧ (∀ x, Φ2 x = 0)) ∨
    ((∀ x, Φ0 x = x) ∧ (∀ x, Φ1 x = x) ∧ (∀ x, Φ2 x = x)) := by
  have hJ : ∀ v, Φ0 (Pi.single 0 (jordanShift v)) 0 = jordanShift (Φ0 (Pi.single 0 v) 0) := by
    intro v
    have e : diffGBlock (Pi.single (0 : Fin 6) v) = Pi.single 0 (jordanShift v) := by
      funext b; fin_cases b <;> simp [diffGBlock, js_zero]
    have := congrFun (h.g (Pi.single 0 v)) 0
    rw [e] at this
    rw [this]
    simp only [diffGBlock]
    rw [(F3 h v).1, ← (F3 h v).2, F2 h]
  rcases jl hd (fun v => Φ0 (Pi.single 0 v) 0)
    (fun x y => by rw [Pi.single_add, h.add0]; rfl)
    (fun c v => by
      have : (Pi.single (0 : Fin 2) (c • v) : Fin 2 → Fin d → K) = c • Pi.single 0 v := by
        funext b; fin_cases b <;> simp
      rw [this, hs]; rfl)
    hJ
    (fun v => by rw [← (two_comp Φ0 h.add0 h.t0 _).1, h.i0]) with ha | ha
  · exact Or.inl (zeroCase h ha)
  · right
    obtain ⟨z0, z1, z2⟩ := zeroCase (hyp_sub h) (fun v => by rw [Pi.sub_apply, ha]; simp)
    exact ⟨fun x => (sub_eq_zero.mp (z0 x)).symm, fun x => (sub_eq_zero.mp (z1 x)).symm,
      fun x => (sub_eq_zero.mp (z2 x)).symm⟩

end hyp

end blocks

lemma pack_unpack {d k : ℕ} (hd : 0 < d) (v : Fin (k * d) → K) :
    packBlock hd (unpackBlock (k := k) v) = v := by
  funext idx
  simp only [packBlock, unpackBlock]
  congr 1
  exact Fin.ext (Nat.div_add_mod' idx.val d)

lemma unpack_pack {d k : ℕ} (hd : 0 < d) (f : Fin k → Fin d → K) :
    unpackBlock (packBlock hd f) = f := by
  funext b r
  simp only [unpackBlock, packBlock]
  have hdiv : (b.val * d + r.val) / d = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (b.val * d + r.val) % d = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

section band
variable {m n : ℕ} {hm : 4 ≤ m} {hn : 3 ≤ n} {d : ℕ} {hd : 0 < d}

def ix (n k : ℕ) (h : k < n) : Fin n := ⟨k, h⟩

lemma l0 (h : 3 ≤ n) : 0 < n := by omega
lemma l1 (h : 3 ≤ n) : 1 < n := by omega
lemma l2 (h : 3 ≤ n) : 2 < n := by omega
lemma m0 (h : 3 ≤ n) : 0 < n - 1 := by omega
lemma m1 (h : 3 ≤ n) : 1 < n - 1 := by omega

def P0 (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd)) :
    (Fin 2 → Fin d → K) → (Fin 2 → Fin d → K) :=
  fun u => unpackBlock (k := 2) (φ.map (ix n 0 (l0 hn)) (packBlock hd u))

def P1 (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd)) :
    (Fin 6 → Fin d → K) → (Fin 6 → Fin d → K) :=
  fun u => unpackBlock (k := 6) (φ.map (ix n 1 (l1 hn)) (packBlock hd u))

def P2 (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd)) :
    (Fin 2 → Fin d → K) → (Fin 2 → Fin d → K) :=
  fun u => unpackBlock (k := 2) (φ.map (ix n 2 (l2 hn)) (packBlock hd u))

lemma band_hyp (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd))
    (hφ : ∀ i x, φ.map i (φ.map i x) = φ.map i x) : Hyp (P0 φ) (P2 φ) (P1 φ) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact congrArg unpackBlock (φ.map_add (ix n 0 (l0 hn)) (packBlock hd x) (packBlock hd y))
  · exact congrArg unpackBlock (φ.map_add (ix n 1 (l1 hn)) (packBlock hd x) (packBlock hd y))
  · exact congrArg unpackBlock (φ.map_add (ix n 2 (l2 hn)) (packBlock hd x) (packBlock hd y))
  · have := φ.map_comm_t (ix n 0 (l0 hn)) (packBlock hd x)
    have e : (bandComplex K m n hm hn d hd).tOp (ix n 0 (l0 hn)) (packBlock hd x) =
      packBlock hd (tBlock2 x) := by
      show packBlock hd (tBlock2 (unpackBlock (packBlock hd x))) = _
      rw [unpack_pack]
    rw [e] at this
    simp only [P0]; rw [this]
    show unpackBlock (packBlock hd (tBlock2 (unpackBlock _))) = _
    rw [unpack_pack]
  · have := φ.map_comm_t (ix n 1 (l1 hn)) (packBlock hd x)
    have e : (bandComplex K m n hm hn d hd).tOp (ix n 1 (l1 hn)) (packBlock hd x) =
      packBlock hd (tBlock6 x) := by
      show packBlock hd (tBlock6 (unpackBlock (packBlock hd x))) = _
      rw [unpack_pack]
    rw [e] at this
    simp only [P1]; rw [this]
    show unpackBlock (packBlock hd (tBlock6 (unpackBlock _))) = _
    rw [unpack_pack]
  · have := φ.map_comm_t (ix n 2 (l2 hn)) (packBlock hd x)
    have e : (bandComplex K m n hm hn d hd).tOp (ix n 2 (l2 hn)) (packBlock hd x) =
      packBlock hd (tBlock2 x) := by
      show packBlock hd (tBlock2 (unpackBlock (packBlock hd x))) = _
      rw [unpack_pack]
    rw [e] at this
    simp only [P2]; rw [this]
    show unpackBlock (packBlock hd (tBlock2 (unpackBlock _))) = _
    rw [unpack_pack]
  · have := φ.map_comm_d (ix (n-1) 0 (m0 hn)) (packBlock hd x)
    have e : (bandComplex K m n hm hn d hd).diff (ix (n-1) 0 (m0 hn)) (packBlock hd x) =
      packBlock hd (diffGBlock x) := by
      show packBlock hd (diffGBlock (unpackBlock (packBlock hd x))) = _
      rw [unpack_pack]
    rw [e] at this
    simp only [P0, P1]
    refine (congrArg (unpackBlock (k := 2)) this).trans ?_
    show unpackBlock (packBlock hd (diffGBlock (unpackBlock _))) = _
    rw [unpack_pack]
    rfl
  · have := φ.map_comm_d (ix (n-1) 1 (m1 hn)) (packBlock hd x)
    have e : (bandComplex K m n hm hn d hd).diff (ix (n-1) 1 (m1 hn)) (packBlock hd x) =
      packBlock hd (diffFBlock x) := by
      show packBlock hd (diffFBlock (unpackBlock (packBlock hd x))) = _
      rw [unpack_pack]
    rw [e] at this
    simp only [P1, P2]
    refine (congrArg (unpackBlock (k := 6)) this).trans ?_
    show unpackBlock (packBlock hd (diffFBlock (unpackBlock _))) = _
    rw [unpack_pack]
    rfl
  · exact congrArg unpackBlock ((congrArg (φ.map (ix n 0 (l0 hn))) (pack_unpack (k := 2) hd _)).trans (hφ _ _))
  · exact congrArg unpackBlock ((congrArg (φ.map (ix n 1 (l1 hn))) (pack_unpack (k := 6) hd _)).trans (hφ _ _))
  · exact congrArg unpackBlock ((congrArg (φ.map (ix n 2 (l2 hn))) (pack_unpack (k := 2) hd _)).trans (hφ _ _))


lemma rep0 (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd))
    (x : Fin (2 * d) → K) :
    φ.map (ix n 0 (l0 hn)) x = packBlock hd (P0 φ (unpackBlock x)) :=
  ((congrArg (φ.map (ix n 0 (l0 hn))) (pack_unpack (k := 2) hd x)).symm).trans
    (pack_unpack (k := 2) hd _).symm

lemma rep1 (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd))
    (x : Fin (6 * d) → K) :
    φ.map (ix n 1 (l1 hn)) x = packBlock hd (P1 φ (unpackBlock x)) :=
  ((congrArg (φ.map (ix n 1 (l1 hn))) (pack_unpack (k := 6) hd x)).symm).trans
    (pack_unpack (k := 6) hd _).symm

lemma rep2 (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd))
    (x : Fin (2 * d) → K) :
    φ.map (ix n 2 (l2 hn)) x = packBlock hd (P2 φ (unpackBlock x)) :=
  ((congrArg (φ.map (ix n 2 (l2 hn))) (pack_unpack (k := 2) hd x)).symm).trans
    (pack_unpack (k := 2) hd _).symm

lemma band_indec : IsIndecomposable (bandComplex K m n hm hn d hd) := by
  refine ⟨⟨ix n 0 (l0 hn), ?_⟩, fun φ hφ => ?_⟩
  · show 0 < 2 * d; omega
  have hs : ∀ (c : K) x, P0 φ (c • x) = c • P0 φ x := fun c x =>
    congrArg unpackBlock (φ.map_smul (ix n 0 (l0 hn)) c (packBlock hd x))
  rcases bandCore hd (band_hyp φ hφ) hs with ⟨z0, z1, z2⟩ | ⟨z0, z1, z2⟩
  · left
    intro i x
    rcases i with ⟨_ | _ | _ | k, hi⟩
    · exact (rep0 φ x).trans (by rw [z0]; rfl)
    · exact (rep1 φ x).trans (by rw [z1]; rfl)
    · exact (rep2 φ x).trans (by rw [z2]; rfl)
    · funext j; exact (Nat.not_lt_zero _ j.isLt).elim
  · right
    intro i x
    rcases i with ⟨_ | _ | _ | k, hi⟩
    · exact (rep0 φ x).trans (by rw [z0]; exact pack_unpack hd x)
    · exact (rep1 φ x).trans (by rw [z1]; exact pack_unpack hd x)
    · exact (rep2 φ x).trans (by rw [z2]; exact pack_unpack hd x)
    · funext j; exact (Nat.not_lt_zero _ j.isLt).elim

end band

lemma isoDim {m n : ℕ} {C D : TruncComplex K m n} (i : Fin n) (f : ComplexHom C D)
    (g : ComplexHom D C) (h : IsComplexIso f g) : C.dim i = D.dim i := by
  let e : (Fin (C.dim i) → K) ≃ₗ[K] (Fin (D.dim i) → K) :=
    { toFun := f.map i
      map_add' := f.map_add i
      map_smul' := f.map_smul i
      invFun := g.map i
      left_inv := h.1 i
      right_inv := h.2 i }
  have := e.finrank_eq
  simpa using this

lemma oneDim {N : ℕ} (hN : N = 1) (ψ : (Fin N → K) → (Fin N → K))
    (hadd : ∀ x y, ψ (x + y) = ψ x + ψ y) (hs : ∀ (c : K) x, ψ (c • x) = c • ψ x)
    (hi : ∀ x, ψ (ψ x) = ψ x) : (∀ x, ψ x = 0) ∨ (∀ x, ψ x = x) := by
  subst hN
  set o : Fin 1 → K := fun _ => 1 with ho
  have hx : ∀ x : Fin 1 → K, x = x 0 • o := fun x => by
    funext j; rw [Fin.fin_one_eq_zero j]; simp [ho]
  set l := ψ o 0 with hl
  have hψo : ψ o = l • o := hx (ψ o)
  have hl2 : l * l = l := by
    have := congrFun (hi o) 0
    rw [hψo, hs, hψo] at this
    simpa [ho] using this
  have hl' : l = 0 ∨ l = 1 := by
    rcases mul_eq_zero.mp (by linear_combination hl2 : l * (l - 1) = 0) with h | h
    · left; simpa using h
    · right; linear_combination h
  rcases hl' with h0 | h1
  · left; intro x; rw [hx x, hs, hψo, h0]; simp
  · right; intro x; rw [hx x, hs, hψo, h1, one_smul]

lemma stalk_indec (n : ℕ) (k : Fin n) : IsIndecomposable (stalkComplex K n k) := by
  refine ⟨⟨k, by simp [stalkComplex]⟩, fun φ hφ => ?_⟩
  have triv : ∀ i, i ≠ k → ∀ x y : Fin ((stalkComplex K n k).dim i) → K, x = y := by
    intro i hik x y; funext j
    have := j.isLt
    simp [stalkComplex, hik] at this
  rcases oneDim (by simp [stalkComplex]) (φ.map k) (φ.map_add k) (φ.map_smul k) (hφ k) with h | h
  · left; intro i x
    by_cases hik : i = k
    · subst hik; exact h x
    · exact triv i hik _ _
  · right; intro i x
    by_cases hik : i = k
    · subst hik; exact h x
    · exact triv i hik _ _

lemma pde (n : ℕ) (j : Fin (n - 1))
    (x : Fin ((pairComplex K n j).dim ⟨j.val + 1, by omega⟩) → K) :
    (pairComplex K n j).diff j x = fun r => x ⟨r.val, by
      have := r.isLt; simp [pairComplex] at this ⊢; omega⟩ := by
  dsimp only [pairComplex]
  rw [dif_pos rfl]

lemma pair_indec (n : ℕ) (j : Fin (n - 1)) : IsIndecomposable (pairComplex K n j) := by
  have ha : j.val < n := by omega
  have hb : j.val + 1 < n := by omega
  refine ⟨⟨⟨j.val, ha⟩, by simp [pairComplex]⟩, fun φ hφ => ?_⟩
  have triv : ∀ i : Fin n, i.val ≠ j.val → i.val ≠ j.val + 1 →
      ∀ x y : Fin ((pairComplex K n j).dim i) → K, x = y := by
    intro i h1 h2 x y; funext r
    have := r.isLt
    simp [pairComplex, h1, h2] at this
  have da : (pairComplex K n j).dim ⟨j.val, ha⟩ = 1 := by simp [pairComplex]
  have db : (pairComplex K n j).dim ⟨j.val + 1, hb⟩ = 1 := by simp [pairComplex]
  have inj : ∀ x : Fin ((pairComplex K n j).dim ⟨j.val + 1, hb⟩) → K,
      (pairComplex K n j).diff j x = 0 → x = 0 := by
    intro x hx; funext r'
    have hr' : r'.val < 1 := by have := r'.isLt; omega
    have h := congrFun hx ⟨r'.val, by omega⟩
    rw [pde] at h
    simpa using h
  set o : Fin ((pairComplex K n j).dim ⟨j.val + 1, hb⟩) → K := fun _ => 1 with ho
  have ho0 : o ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [ho] at this
  have d0 : (pairComplex K n j).diff j 0 = 0 := by
    rw [pde]; rfl
  have fin : ∀ (P : ∀ i : Fin n, (Fin ((pairComplex K n j).dim i) → K) → Prop),
      (∀ i, i.val ≠ j.val → i.val ≠ j.val + 1 → ∀ x, P i x) →
      (∀ x, P ⟨j.val, ha⟩ x) → (∀ x, P ⟨j.val + 1, hb⟩ x) → (∀ i x, P i x) := by
    intro P hT hA hB i x
    by_cases h1 : i.val = j.val
    · have : i = ⟨j.val, ha⟩ := Fin.ext h1
      subst this; exact hA x
    by_cases h2 : i.val = j.val + 1
    · have : i = ⟨j.val + 1, hb⟩ := Fin.ext h2
      subst this; exact hB x
    exact hT i h1 h2 x
  rcases oneDim da (φ.map ⟨j.val, ha⟩) (φ.map_add _) (φ.map_smul _) (hφ _) with A | A <;>
    rcases oneDim db (φ.map ⟨j.val + 1, hb⟩) (φ.map_add _) (φ.map_smul _) (hφ _) with B | B
  · left
    exact fin (fun i x => φ.map i x = 0) (fun i h1 h2 x => triv i h1 h2 _ _) A B
  · exfalso
    have := φ.map_comm_d j o
    rw [A, B] at this
    exact ho0 (inj o this.symm)
  · exfalso
    have := φ.map_comm_d j o
    rw [A, B, d0] at this
    exact ho0 (inj o this)
  · right
    exact fin (fun i x => φ.map i x = x) (fun i h1 h2 x => triv i h1 h2 _ _) A B

lemma part1 (n : ℕ) (hn : 2 ≤ n) :
      (∀ k : Fin n, IsIndecomposable (stalkComplex K n k)) ∧
      (∀ j : Fin (n - 1), IsIndecomposable (pairComplex K n j)) ∧
      (∀ k₁ k₂ : Fin n, k₁ ≠ k₂ →
        ¬ ∃ (f : ComplexHom (stalkComplex K n k₁) (stalkComplex K n k₂))
            (g : ComplexHom (stalkComplex K n k₂) (stalkComplex K n k₁)),
          IsComplexIso f g) ∧
      (∀ j₁ j₂ : Fin (n - 1), j₁ ≠ j₂ →
        ¬ ∃ (f : ComplexHom (pairComplex K n j₁) (pairComplex K n j₂))
            (g : ComplexHom (pairComplex K n j₂) (pairComplex K n j₁)),
          IsComplexIso f g) ∧
      (∀ (k : Fin n) (j : Fin (n - 1)),
        ¬ ∃ (f : ComplexHom (stalkComplex K n k) (pairComplex K n j))
            (g : ComplexHom (pairComplex K n j) (stalkComplex K n k)),
          IsComplexIso f g) := by
  refine ⟨stalk_indec n, pair_indec n, ?_, ?_, ?_⟩
  · rintro k₁ k₂ hk ⟨f, g, h⟩
    have := isoDim k₁ f g h
    simp [stalkComplex, hk] at this
  · rintro j₁ j₂ hj ⟨f, g, h⟩
    have hj' : j₁.val ≠ j₂.val := fun e => hj (Fin.ext e)
    by_cases hc : j₁.val = j₂.val + 1
    · have := isoDim ⟨j₁.val + 1, by omega⟩ f g h
      simp [pairComplex] at this
      omega
    · have := isoDim ⟨j₁.val, by omega⟩ f g h
      simp [pairComplex] at this
      omega
  · rintro k j ⟨f, g, h⟩
    by_cases hc : k.val = j.val
    · have := isoDim ⟨j.val + 1, by omega⟩ f g h
      simp [stalkComplex, pairComplex, Fin.ext_iff] at this
      omega
    · have := isoDim ⟨j.val, by omega⟩ f g h
      simp [stalkComplex, pairComplex, Fin.ext_iff] at this
      omega

lemma part2 (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) :
      (∀ (d : ℕ) (hd : 0 < d),
        IsIndecomposable (bandComplex K m n hm hn d hd)) ∧
      (∀ (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂), d₁ ≠ d₂ →
        ¬ ∃ (f : ComplexHom (bandComplex K m n hm hn d₁ hd₁) (bandComplex K m n hm hn d₂ hd₂))
            (g : ComplexHom (bandComplex K m n hm hn d₂ hd₂) (bandComplex K m n hm hn d₁ hd₁)),
          IsComplexIso f g) := by
  refine ⟨fun d hd => band_indec, ?_⟩
  rintro d₁ d₂ hd₁ hd₂ hne ⟨f, g, h⟩
  have : 2 * d₁ = 2 * d₂ := isoDim (ix n 0 (l0 hn)) f g h
  omega


end OMA.X328271

theorem OMA.solution : type_of% @OMA.S_mo_328271.main :=
  ⟨fun _ _ n hn => OMA.X328271.part1 n hn, fun _ _ m n hm hn => OMA.X328271.part2 m n hm hn⟩
