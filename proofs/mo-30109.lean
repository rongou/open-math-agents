import OMAStatements.S_mo_30109

namespace OmaM
open Polynomial Filter Topology OMA.S_mo_30109

abbrev Terms (α : Type*) := List (Bool × α)
def sign {R : Type*} [Neg R] (b : Bool) (r : R) : R := if b then -r else r
def ev {α R : Type*} [AddMonoid R] [Neg R] (m : α → R) (l : Terms α) : R := (l.map fun t => sign t.1 (m t.2)).sum
@[simp] lemma ev_nil {α R : Type*} [AddMonoid R] [Neg R] (m : α → R) : ev m [] = 0 := rfl
@[simp] lemma ev_cons {α R : Type*} [AddMonoid R] [Neg R] (m : α → R) (t : Bool × α) (l : Terms α) : ev m (t :: l) = sign t.1 (m t.2) + ev m l := rfl
@[simp] lemma ev_append {α R : Type*} [AddMonoid R] [Neg R] (m : α → R) (l k : Terms α) : ev m (l ++ k) = ev m l + ev m k := by simp [ev]
lemma ev_flat {α β R : Type*} [AddMonoid R] [Neg R] (m : α → R) (l : List β) (k : β → Terms α) : ev m (l.flatMap k) = (l.map (fun x => ev m (k x))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [ih]
lemma sign_add {R : Type*} [AddCommGroup R] (b : Bool) (x y : R) : sign b (x + y) = sign b x + sign b y := by cases b <;> simp [sign, add_comm]
lemma sign_mul {R : Type*} [Ring R] (b : Bool) (x y : R) : sign b (x * y) = x * sign b y := by cases b <;> simp [sign]
lemma sign_sign {R : Type*} [AddGroup R] (a b : Bool) (x : R) : sign a (sign b x) = sign (xor a b) x := by cases a <;> cases b <;> simp [sign]
lemma ev_sign {α R : Type*} [AddCommGroup R] (b : Bool) (m : α → R) (l : Terms α) : ev m (l.map fun t => (xor b t.1, t.2)) = sign b (ev m l) := by
  induction l with
  | nil => cases b <;> simp [sign]
  | cons t l ih => simp [ih, sign_add, sign_sign]
lemma ev_map_mul {α R : Type*} [Ring R] (m : α → R) (c : R) (l : Terms α) : ev (fun t => c * m t) l = c * ev m l := by
  induction l <;> simp_all [mul_add, sign_mul]
def mul {α : Type*} (op : α → α → α) (l k : Terms α) : Terms α := l.flatMap fun t => k.map fun u => (xor t.1 u.1, op t.2 u.2)
lemma ev_mul {α R : Type*} [Ring R] (m : α → R) (op : α → α → α)
    (hm : ∀ a b, m (op a b) = m a * m b) (l k : Terms α) : ev m (mul op l k) = ev m l * ev m k := by
  have h (t : Bool × α) : ev m (k.map fun u => (xor t.1 u.1, op t.2 u.2)) = sign t.1 (m t.2) * ev m k := by
    induction k with
    | nil => simp
    | cons u v ih =>
      simp only [List.map_cons, ev_cons, ih, mul_add, hm]
      cases t.1 <;> cases u.1 <;> simp [sign]
  induction l with
  | nil => simp [mul]
  | cons t l ih =>
    change ev m ((k.map fun u => (xor t.1 u.1, op t.2 u.2)) ++ mul op l k) = _
    simp [h, ih, add_mul]
lemma length_mul {α : Type*} (op : α → α → α) (l k : Terms α) : (mul op l k).length = l.length * k.length := by
  induction l with
  | nil => simp [mul]
  | cons t l ih =>
    change ((k.map _) ++ mul op l k).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]
lemma flat_bound {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (h _ (by simp)) (ih fun a ha => h _ (by simp [ha]))).trans_eq (Nat.add_comm _ _)

section
variable {ι : Type*} [Fintype ι]
def deg (d : ι → ℕ) := ∑ i, d i
def mon {R : Type*} [CommMonoid R] (x : ι → R) (d : ι → ℕ) : R := ∏ i, x i ^ d i
lemma mon_add {R : Type*} [CommMonoid R] (x : ι → R) (d e : ι → ℕ) : mon x (d + e) = mon x d * mon x e := by simp [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
lemma deg_add (d e : ι → ℕ) : deg (d + e) = deg d + deg e := by simp [deg, Finset.sum_add_distrib]
lemma deg_le (d : ι → ℕ) (i : ι) : d i ≤ deg d := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
end
section
variable {ι : Type*} [DecidableEq ι]
def xp (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0
lemma sub_add_xp (d : ι → ℕ) (i : ι) (k : ℕ) (h : k ≤ d i) : (d - xp i k) + xp i k = d := by
  funext j
  by_cases hj : j = i
  · subst j; simpa [xp] using Nat.sub_add_cancel h
  · simp [xp, hj]
variable [Fintype ι]
lemma mon_xp {R : Type*} [CommMonoid R] (x : ι → R) (i : ι) (k : ℕ) : mon x (xp i k) = x i ^ k := by simp [mon, xp]
lemma deg_xp (i : ι) (k : ℕ) : deg (xp i k) = k := by simp [deg, xp]
end

abbrev Base (ι : Type*) := ι → Fin 7
def liftBase {ι : Type*} (a : Base ι) : ι → ℕ := fun i => a i
def crit {ι : Type*} [Fintype ι] (F : ι → Terms (ι → ℕ)) (s : ℝ) (x : ι → ℝ) : Prop := ∀ i, s * x i ^ 7 = ev (mon x) (F i)

lemma reduce {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Terms (ι → ℕ)) (B : ℕ) (hB : 1 ≤ B)
    (hlen : ∀ i, (F i).length ≤ B) (hdeg : ∀ i t, t ∈ F i → deg t.2 ≤ 6)
    (k : ℕ) (d : ι → ℕ) (hd : deg d ≤ k) :
    ∃ l : Terms (Base ι × ℕ), l.length ≤ B ^ k ∧
      ∀ (s : ℝ) (x : ι → ℝ), crit F s x →
        s ^ k * mon x d = ev (fun p => s ^ p.2 * mon x (liftBase p.1)) l := by
  classical
  induction k generalizing d with
  | zero =>
    let a : Base ι := fun i => ⟨d i, by have := deg_le d i; omega⟩
    have ha : liftBase a = d := rfl
    exact ⟨[(false, a, 0)], by simp, fun s x _ => by simp [ha, sign]⟩
  | succ k ih =>
    by_cases h : ∀ i, d i < 7
    · let a : Base ι := fun i => ⟨d i, h i⟩
      have ha : liftBase a = d := rfl
      exact ⟨[(false, a, k + 1)], by simpa using (one_le_pow₀ hB), fun s x _ => by simp [ha, sign]⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    let D := d - xp i 7
    have hD : D + xp i 7 = d := sub_add_xp _ _ _ hi
    have hd' : deg D + 7 = deg d := by rw [← hD, deg_add, deg_xp]
    have hex (t : { t // t ∈ F i }) := ih (D + t.val.2) (by rw [deg_add]; have := hdeg i _ t.property; omega)
    choose L hL hEval using hex
    let ls := (F i).attach.flatMap fun t => (L t).map fun u => (xor t.val.1 u.1, u.2)
    refine ⟨ls, ?_, ?_⟩
    · apply (flat_bound _ _ _ (fun t _ => by simpa using hL t)).trans
      simp only [List.length_attach, pow_succ']
      exact Nat.mul_le_mul_right _ (hlen i)
    · intro s x hx
      let m : Base ι × ℕ → ℝ := fun p => s ^ p.2 * mon x (liftBase p.1)
      change _ = ev m ls
      have he (t : { t // t ∈ F i }) : ev m ((L t).map fun u => (xor t.val.1 u.1, u.2)) =
          sign t.val.1 ((s ^ k * mon x D) * mon x t.val.2) := by
        rw [ev_sign, ← hEval t s x hx, mon_add, mul_assoc]
      have hl : ev m ls = ev (fun t => (s ^ k * mon x D) * mon x t) (F i) := by
        dsimp only [ls]
        rw [ev_flat]
        simp_rw [he]
        exact congrArg List.sum (List.attach_map_val (l := F i)
          (f := fun t => sign t.1 ((s ^ k * mon x D) * mon x t.2)))
      rw [hl, ev_map_mul, ← hx i, ← hD, mon_add, mon_xp, pow_succ]
      ring

abbrev Bi := Polynomial (Polynomial ℤ)
noncomputable def bim (p : ℕ × ℕ) : Bi := monomial p.1 (monomial p.2 1)
noncomputable def evalBi (s t : ℝ) : Bi →+* ℝ := eval₂RingHom (eval₂RingHom (Int.castRingHom ℝ) t) s

def small (p : Bi) (B : ℕ) : Prop := ∃ l : Terms (ℕ × ℕ), ev bim l = p ∧ l.length ≤ B
lemma small_le {p : Bi} {B C : ℕ} (h : small p B) (hBC : B ≤ C) : small p C := by
  obtain ⟨l, h₁, h₂⟩ := h
  exact ⟨l, h₁, h₂.trans hBC⟩
lemma small_monom (e : ℕ × ℕ) : small (bim e) 1 := ⟨[(false, e)], by simp [sign], le_rfl⟩
lemma small_zero (B : ℕ) : small 0 B := ⟨[], rfl, Nat.zero_le _⟩
lemma small_neg {p : Bi} {B : ℕ} (h : small p B) : small (-p) B := by
  obtain ⟨l, rfl, hl⟩ := h
  exact ⟨l.map (fun t => (xor true t.1, t.2)), by rw [ev_sign]; rfl, by simpa using hl⟩
lemma small_add {p q : Bi} {B C : ℕ} (h : small p B) (h' : small q C) : small (p + q) (B + C) := by
  obtain ⟨l, rfl, hl⟩ := h
  obtain ⟨k, rfl, hk⟩ := h'
  exact ⟨l ++ k, ev_append _ _ _, by simpa using Nat.add_le_add hl hk⟩
lemma small_mul {p q : Bi} {B C : ℕ} (h : small p B) (h' : small q C) : small (p * q) (B * C) := by
  obtain ⟨l, rfl, hl⟩ := h
  obtain ⟨k, rfl, hk⟩ := h'
  refine ⟨mul (· + ·) l k, ev_mul _ _ (fun a b => ?_) _ _, ?_⟩
  · simp [bim, monomial_mul_monomial]
  · rw [length_mul]
    exact Nat.mul_le_mul hl hk
lemma small_prod {α : Type*} (s : Finset α) (f : α → Bi) (B : ℕ)
    (h : ∀ i ∈ s, small (f i) B) : small (∏ i ∈ s, f i) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [bim] using small_monom (0, 0)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact small_mul (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))
lemma small_sum {α : Type*} (s : Finset α) (f : α → Bi) (B : ℕ)
    (h : ∀ i ∈ s, small (f i) B) : small (∑ i ∈ s, f i) (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [small_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact small_add (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))
lemma small_det {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α Bi) (B : ℕ)
    (h : ∀ a b, small (M a b) B) : small M.det ((Fintype.card α).factorial * B ^ Fintype.card α) := by
  rw [Matrix.det_apply]
  have hh (σ : Equiv.Perm α) : small (∏ i, M (σ i) i) (B ^ Fintype.card α) := by
    simpa using small_prod Finset.univ (fun i => M (σ i) i) B (fun i _ => h _ _)
  have hhh (σ : Equiv.Perm α) : small (σ.sign • ∏ i, M (σ i) i) (B ^ Fintype.card α) := by
    change small ((σ.sign : ℤ) • ∏ i, M (σ i) i) _
    rcases Int.isUnit_eq_one_or σ.sign.isUnit with hs | hs
    · simpa [hs] using hh σ
    · simpa [hs] using small_neg (hh σ)
  simpa [Fintype.card_perm] using small_sum Finset.univ _ _ (fun σ _ => hhh σ)
lemma small_coeff {p : Bi} {B : ℕ} (h : small p B) (i j : ℕ) : |(p.coeff i).coeff j| ≤ (B : ℤ) := by
  obtain ⟨l, rfl, hl⟩ := h
  apply le_trans _ (Int.ofNat_le.mpr hl)
  clear B hl
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [ev_cons, Polynomial.coeff_add]
    rw [List.length_cons, Nat.cast_succ]
    apply (abs_add_le _ _).trans
    rw [add_comm (l.length : ℤ) 1]
    apply add_le_add _ ih
    rcases a with ⟨b, x, y⟩
    by_cases hx : x = i <;> by_cases hy : y = j <;> cases b <;> simp [sign, bim, coeff_monomial, hx, hy]

lemma char_elim {α : Type*} [Fintype α] [DecidableEq α] (L : α → Terms (α × ℕ)) (k D : ℕ)
    (hL : ∀ a, (L a).length ≤ D) :
    ∃ p : Bi, p ≠ 0 ∧ small p ((Fintype.card α).factorial * (1 + D) ^ Fintype.card α) ∧
      ∀ (s t : ℝ) (v : α → ℝ), v ≠ 0 →
        (∀ a, s ^ k * t * v a = ev (fun b => s ^ b.2 * v b.1) (L a)) → evalBi s t p = 0 := by
  classical
  let filt (b : α) (l : Terms (α × ℕ)) : Terms (ℕ × ℕ) :=
    (l.filter (fun z => decide (z.2.1 = b))).map fun z => (z.1, z.2.2, 0)
  let C : Matrix α α Bi := fun a b => ev bim (filt b (L a))
  have hC (a b) : small (C a b) D := ⟨_, rfl, by simpa [filt] using (List.length_filter_le _ (L a)).trans (hL a)⟩
  let M : Matrix α α Bi := fun a b => if a = b then bim (k,1) - C a b else -C a b
  have hM (a b) : small (M a b) (1 + D) := by
    by_cases h : a = b
    · simpa [M, h, sub_eq_add_neg] using small_add (small_monom (k,1)) (small_neg (hC a b))
    · simpa [M, h] using small_le (small_neg (hC a b)) (Nat.le_add_left D 1)
  refine ⟨M.det, ?_, small_det M _ hM, ?_⟩
  · let C0 : Matrix α α ℤ := fun a b => ev (fun _ : ℕ × ℕ => 1) (filt b (L a))
    have h1 (b : α) (l : Terms (α × ℕ)) :
        (ev bim (filt b l)).eval 1 = Polynomial.C (ev (fun _ : ℕ × ℕ => (1 : ℤ)) (filt b l)) := by
      induction l with
      | nil => simp [filt]
      | cons z l ih =>
        by_cases hz : z.2.1 = b <;> cases hb : z.1 <;> simp [filt, hz, hb, sign, bim, eval_monomial, ih]
    have hm : M.map (evalRingHom (1 : Polynomial ℤ)) = C0.charmatrix := by
      apply Matrix.ext
      intro a b
      change (M a b).eval 1 = _
      by_cases h : a = b
      · subst b
        rw [Matrix.charmatrix_apply_eq]
        simp [M, C, C0, bim, eval_monomial, h1, monomial_one_one_eq_X]
      · rw [Matrix.charmatrix_apply_ne _ _ _ h]
        simp [M, C, C0, h, h1]
    intro hz
    have hh := RingHom.map_det (evalRingHom (1 : Polynomial ℤ)) M
    rw [hz, map_zero] at hh
    change 0 = (M.map (evalRingHom (1 : Polynomial ℤ))).det at hh
    rw [hm] at hh
    exact C0.charpoly_monic.ne_zero hh.symm
  · intro s t v hv hEq
    have hb (i j : ℕ) : evalBi s t (bim (i,j)) = s ^ i * t ^ j := by
      change eval₂ (eval₂RingHom (Int.castRingHom ℝ) t) s (monomial i (monomial j 1)) = _
      rw [eval₂_monomial]
      change eval₂ (Int.castRingHom ℝ) t (monomial j 1) * s ^ i = _
      simp [eval₂_monomial, mul_comm]
    have h1 (l : Terms (α × ℕ)) :
        ∑ b, evalBi s t (ev bim (filt b l)) * v b = ev (fun b => s ^ b.2 * v b.1) l := by
      induction l with
      | nil => simp [filt]
      | cons z l ih =>
        have hz (b : α) :
            evalBi s t (ev bim (filt b (z :: l))) * v b = (if z.2.1 = b then sign z.1 (s ^ z.2.2 * v b) else 0) + evalBi s t (ev bim (filt b l)) * v b := by
          by_cases hb' : z.2.1 = b
          · cases hz' : z.1 <;> simp [filt, hb', sign, hb, hz', add_mul]
          · simp [filt, hb']
        simp_rw [hz]
        rw [Finset.sum_add_distrib, ih, ev_cons]
        simp [Finset.sum_ite_eq]
    let M' : Matrix α α ℝ := M.map (evalBi s t)
    have hm : M'.mulVec v = 0 := by
      funext a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hm' (b : α) : M' a b * v b = (if a = b then s ^ k * t * v b else 0) - evalBi s t (C a b) * v b := by
        change evalBi s t (M a b) * v b = _
        by_cases h : a = b <;> simp [M, h, hb, sub_mul]
      simp_rw [hm']
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
      change s ^ k * t * v a - (∑ b, evalBi s t (ev bim (filt b (L a))) * v b) = 0
      rw [h1, hEq a, sub_self]
    have hz : M'.det = 0 := by
      by_contra hn
      have hu : IsUnit M' := (Matrix.isUnit_iff_isUnit_det M').mpr (isUnit_iff_ne_zero.mpr hn)
      exact hv (Matrix.mulVec_injective_of_isUnit hu (by simpa using hm))
    rw [RingHom.map_det]
    exact hz

lemma convergesBi (p : Bi) {s t : ℕ → ℝ} {a b : ℝ}
    (hs : Tendsto s atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 b)) :
    Tendsto (fun k => evalBi (s k) (t k) p) atTop (𝓝 (evalBi a b p)) := by
  have hh (e : ℝ) (z : ℝ) : evalBi e z p = ∑ i ∈ p.support, ((p.coeff i).map (Int.castRingHom ℝ)).eval z * e ^ i := by
    change eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) e p = _
    rw [eval₂_eq_sum, Polynomial.sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [eval_map]
    rfl
  simp only [hh]
  exact tendsto_finsetSum _ (fun i _ => (Polynomial.continuous _ |>.continuousAt.tendsto.comp ht).mul (hs.pow i))
lemma limit_root (p : Bi) {s t : ℕ → ℝ} {b : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 b)) (hn : ∀ k, s k ≠ 0)
    (hroot : ∀ k, evalBi (s k) (t k) p = 0) :
    (p.coeff p.natTrailingDegree).eval₂ (Int.castRingHom ℝ) b = 0 := by
  let j := p.natTrailingDegree
  obtain ⟨q, hq⟩ := (X_pow_dvd_iff.mpr (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi) : X ^ j ∣ p)
  have hh : ∀ k, evalBi (s k) (t k) q = 0 := by
    intro k
    have h := hroot k
    rw [hq, map_mul, map_pow] at h
    have hX : evalBi (s k) (t k) X = s k := by simp [evalBi]
    rwa [hX, mul_eq_zero, or_iff_right (pow_ne_zero _ (hn k))] at h
  have hh2 := convergesBi q hs ht
  simp_rw [hh] at hh2
  have h0 := tendsto_nhds_unique hh2 tendsto_const_nhds
  have hq0 : q.coeff 0 = p.coeff j := by
    have h' := congrArg (fun u : Bi => u.coeff j) hq
    rw [h']
    simpa using (coeff_X_pow_mul q j 0).symm
  simpa [evalBi, hq0] using h0
lemma root_bound (p : Polynomial ℤ) (hp : p ≠ 0) (B : ℕ)
    (hc : ∀ j, |p.coeff j| ≤ (B : ℤ)) (b : ℝ)
    (hb : p.eval₂ (Int.castRingHom ℝ) b = 0) : |b| ≤ 1 + (B : ℝ) := by
  let q := p.map (Int.castRingHom ℝ)
  have hq : q ≠ 0 := fun h => hp ((Polynomial.map_eq_zero_iff (Int.cast_injective : Function.Injective (Int.castRingHom ℝ))).mp h)
  have hbq : q.IsRoot b := by simpa [q, Polynomial.IsRoot, eval_map] using hb
  have hcq (j) : ‖q.coeff j‖ ≤ (B : ℝ) := by
    simpa [q, Real.norm_eq_abs, ← Int.cast_abs] using (show ((|p.coeff j| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) by exact_mod_cast hc j)
  have hl : 1 ≤ ‖q.leadingCoeff‖ := by
    change 1 ≤ ‖q.coeff q.natDegree‖
    have hh : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have he : q.coeff q.natDegree = (↑(p.coeff q.natDegree) : ℝ) := coeff_map (Int.castRingHom ℝ) _
    have hn : p.coeff q.natDegree ≠ 0 := by
      intro h
      apply hh
      rw [he, h, Int.cast_zero]
    rw [he, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  let m : NNReal := (Finset.range q.natDegree).sup fun j => ‖q.coeff j‖₊
  have hsup : m ≤ B := by
    apply Finset.sup_le
    intro j hj
    exact_mod_cast hcq j
  have hm : (m : ℝ) ≤ B := by exact_mod_cast hsup
  have hcb : (q.cauchyBound : ℝ) ≤ 1 + (B : ℝ) := by
    change ((m / ‖q.leadingCoeff‖₊ + 1 : NNReal) : ℝ) ≤ _
    push_cast
    have hd : (m : ℝ) / ‖q.leadingCoeff‖ ≤ m := div_le_self (by positivity) hl
    linarith
  exact le_trans (by simpa [Real.norm_eq_abs] using (show (‖b‖₊ : ℝ) ≤ q.cauchyBound from (NNReal.coe_le_coe.mpr (hbq.norm_lt_cauchyBound hq).le))) hcb

def radius (N B : ℕ) : ℕ := 1 + (7^N).factorial * (2 * B^(6*N+1))^(7^N)
lemma crit_limit {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Terms (ι → ℕ)) (B : ℕ) (hB : 1 ≤ B)
    (hlen : ∀ i, (F i).length ≤ B) (hdeg : ∀ i t, t ∈ F i → deg t.2 ≤ 6)
    (s : ℕ → ℝ) (x : ℕ → ι → ℝ) (y : ι → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hn : ∀ k, s k ≠ 0) (hcrit : ∀ k, crit F (s k) (x k)) (hx : Tendsto x atTop (𝓝 y)) (j : ι) :
    |y j| ≤ (radius (Fintype.card ι) B : ℝ) := by
  classical
  let k := 6 * Fintype.card ι + 1
  have hD (a : Base ι) : deg (liftBase a + xp j 1) ≤ k := by
    rw [deg_add, deg_xp]
    have hh : deg (liftBase a) ≤ Fintype.card ι * 6 := by
      unfold deg
      calc
        _ ≤ ∑ _i : ι, 6 := Finset.sum_le_sum (fun i _ => by have := (a i).isLt; change (a i).val ≤ 6; omega)
        _ = _ := by simp
    omega
  choose L hL hEL using fun a : Base ι => reduce F B hB hlen hdeg k _ (hD a)
  obtain ⟨p, hp, hsmall, hpEval⟩ := char_elim L k (B^k) hL
  have heval (i : ℕ) : evalBi (s i) (x i j) p = 0 := by
    let v : Base ι → ℝ := fun a => mon (x i) (liftBase a)
    have hv : v ≠ 0 := by
      intro hz
      have hh := congrFun hz (0 : Base ι)
      have hz' : liftBase (0 : Base ι) = 0 := rfl
      simp [v, hz', mon] at hh
    apply hpEval _ _ v hv
    intro a
    have he := hEL a (s i) (x i) (hcrit i)
    rw [mon_add, mon_xp, pow_one] at he
    simpa [v, mul_left_comm, mul_comm, mul_assoc] using he
  have ht : Tendsto (fun i => x i j) atTop (𝓝 (y j)) := (continuous_apply j).continuousAt.tendsto.comp hx
  have hroot := limit_root p hs ht hn heval
  have hcoef := small_coeff hsmall p.natTrailingDegree
  have hcoeff : p.coeff p.natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp
  have hbound := root_bound _ hcoeff _ hcoef _ hroot
  have hc : Fintype.card (Base ι) = 7 ^ Fintype.card ι := by simp
  rw [hc] at hbound
  have h1 : 1 + B^k ≤ 2 * B^k := by have hh : 1 ≤ B^k := one_le_pow₀ hB; omega
  have h2 := Nat.mul_le_mul_left (7 ^ Fintype.card ι).factorial (Nat.pow_le_pow_left h1 (7 ^ Fintype.card ι))
  apply hbound.trans
  unfold radius
  exact_mod_cast Nat.add_le_add_left h2 1

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def dif (i : ι) (l : Terms (ι → ℕ)) : Terms (ι → ℕ) := l.flatMap fun t => List.replicate (t.2 i) (t.1, t.2 - xp i 1)
lemma dif_len (i : ι) (l : Terms (ι → ℕ)) (k : ℕ) (h : ∀ t ∈ l, deg t.2 ≤ k) : (dif i l).length ≤ l.length * k := by
  induction l with
  | nil => simp [dif]
  | cons a l ih =>
    have hx : a.2 i ≤ k := (deg_le _ _).trans (h _ (by simp))
    have hl := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))
    simp [dif, Nat.add_mul] at hl ⊢
    omega
lemma dif_degree (i : ι) (l : Terms (ι → ℕ)) (h : ∀ t ∈ l, deg t.2 ≤ 6) : ∀ t ∈ dif i l, deg t.2 ≤ 6 := by
  intro t ht
  simp only [dif, List.mem_flatMap, List.mem_replicate] at ht
  obtain ⟨a, ha, _, rfl⟩ := ht
  apply le_trans _ (h _ ha)
  exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
lemma ev_replicate {α : Type*} (m : α → ℝ) (k : ℕ) (a : Bool × α) : ev m (List.replicate k a) = (k : ℝ) * sign a.1 (m a.2) := by
  induction k <;> simp [List.replicate_succ, *, add_mul, add_comm]
lemma split_mon (x : ι → ℝ) (i : ι) (a : ι → ℕ) (r : ℝ) :
    mon (Function.update x i r) a = r ^ a i * ∏ j ∈ Finset.univ.erase i, x j ^ a j := by
  unfold mon
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
lemma dif_eval (i : ι) (l : Terms (ι → ℕ)) (x : ι → ℝ) :
    HasDerivAt (fun r => ev (mon (Function.update x i r)) l) (ev (mon x) (dif i l)) (x i) := by
  induction l with
  | nil => simpa [dif] using hasDerivAt_const (x i) (0 : ℝ)
  | cons a l ih =>
    have hA : HasDerivAt (fun r => mon (Function.update x i r) a.2) ((a.2 i : ℝ) * mon x (a.2 - xp i 1)) (x i) := by
      have h := ((hasDerivAt_id (x i)).pow (a.2 i)).mul_const (∏ j ∈ Finset.univ.erase i, x j ^ a.2 j)
      have he : mon x (a.2 - xp i 1) = x i ^ (a.2 i - 1) * ∏ j ∈ Finset.univ.erase i, x j ^ a.2 j := by
        have hs := split_mon x i (a.2 - xp i 1) (x i)
        rw [Function.update_eq_self] at hs
        rw [hs]
        simp only [xp, Pi.sub_apply]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      simpa [split_mon, he, id, mul_assoc] using h
    have hh : HasDerivAt (fun r => sign a.1 (mon (Function.update x i r) a.2))
        ((a.2 i : ℝ) * sign a.1 (mon x (a.2 - xp i 1))) (x i) := by
      cases hb : a.1
      · simpa [sign, hb] using hA
      · simpa [sign, hb, Pi.neg_def] using hA.neg
    simpa [dif, ev_replicate, Pi.add_def] using hh.add ih
end

lemma cont_ev {ι : Type*} [Fintype ι] (l : Terms (ι → ℕ)) : Continuous (fun x : ι → ℝ => ev (mon x) l) := by
  induction l with
  | nil => simpa using (continuous_const : Continuous (fun _ : ι → ℝ => (0 : ℝ)))
  | cons a l ih =>
    have h : Continuous (fun x : ι → ℝ => mon x a.2) := continuous_finsetProd _ fun j _ => (continuous_apply j).pow _
    cases hb : a.1
    · simpa [sign, hb, Pi.add_def] using h.add ih
    · simpa [sign, hb, Pi.add_def, Pi.neg_def] using h.neg.add ih
lemma minimize {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : (ι → ℝ) → ℝ)
    (hcont : Continuous Q) (hpos : ∀ x, 0 ≤ Q x) (x0 : ι → ℝ) (hx0 : Q x0 = 0)
    (D : (ι → ℝ) → ι → ℝ)
    (hD : ∀ x i, HasDerivAt (fun r => Q (Function.update x i r)) (D x i) (x i))
    (e : ℝ) (he : 0 < e) : ∃ x, (∀ i, e * x i ^ 7 = -D x i) ∧
      (∀ i, |x i| ≤ 1 + ∑ j, x0 j ^ 8) ∧ Q x ≤ e / 8 * ∑ j, x0 j ^ 8 := by
  classical
  let S : (ι → ℝ) → ℝ := fun x => ∑ j, x j ^ 8
  have hS (x) : 0 ≤ S x := Finset.sum_nonneg (fun i _ => by positivity)
  have hSi (x) (i : ι) : x i ^ 8 ≤ S x := Finset.single_le_sum (f := fun j => x j ^ 8) (fun j _ => by positivity) (Finset.mem_univ i)
  have hScont : Continuous S := continuous_finsetSum _ fun i _ => (continuous_apply i).pow _
  let f : (ι → ℝ) → ℝ := fun x => Q x + e / 8 * S x
  have hf : Continuous f := hcont.add (continuous_const.mul hScont)
  have h8 : 0 < e / 8 := by positivity
  have hR (x) (hx : f x ≤ f x0) (i : ι) : |x i| ≤ 1 + S x0 := by
    have hss : S x ≤ S x0 := by
      apply le_of_mul_le_mul_left _ h8
      have := hpos x
      change Q x + e / 8 * S x ≤ Q x0 + e / 8 * S x0 at hx
      rw [hx0, zero_add] at hx
      linarith
    have hxi : |x i| ^ 8 ≤ S x0 := by
      rw [Even.pow_abs (by decide : Even (8 : ℕ))]
      exact (hSi x i).trans hss
    by_contra! hh
    have h1 : 1 ≤ |x i| := by linarith [hS x0]
    have hle : |x i| ≤ |x i| ^ 8 := by simpa using (pow_le_pow_right₀ h1 (by decide : 1 ≤ 8))
    linarith
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-(1 + S x0)) (1 + S x0))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have memK (x) : x ∈ K ↔ ∀ i, |x i| ≤ 1 + S x0 := by
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
  have hxK := (memK x0).2 (hR x0 le_rfl)
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨x0, hxK⟩ hf.continuousOn
  have hxle := hmin hxK
  have hmin' : IsMinOn f Set.univ x := by
    intro y hy
    by_cases h : f y ≤ f x0
    · exact hmin ((memK y).2 (hR y h))
    · exact hxle.trans (le_of_not_ge h)
  refine ⟨x, ?_, (memK x).1 hx, ?_⟩
  · intro i
    have dS : HasDerivAt (fun r => S (Function.update x i r)) (8 * x i ^ 7) (x i) := by
      have hsplit (r : ℝ) : S (Function.update x i r) = r ^ 8 + ∑ j ∈ Finset.univ.erase i, x j ^ 8 := by
        unfold S
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hs : ∑ j ∈ Finset.univ.erase i, Function.update x i r j ^ 8 = ∑ j ∈ Finset.univ.erase i, x j ^ 8 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hs, Function.update_self]
      simp only [hsplit]
      simpa using ((hasDerivAt_id (x i)).pow 8).add_const (∑ j ∈ Finset.univ.erase i, x j ^ 8)
    have hdf : HasDerivAt (fun r => f (Function.update x i r)) (D x i + e / 8 * (8 * x i ^ 7)) (x i) :=
      (hD x i).add (dS.const_mul (e / 8))
    have hm : IsMinOn (fun r => f (Function.update x i r)) Set.univ (x i) := by
      intro r hr
      change f (Function.update x i (x i)) ≤ f (Function.update x i r)
      rw [Function.update_eq_self]
      exact hmin' (Set.mem_univ _)
    have hz := hm.isLocalMin (by simp : Set.univ ∈ 𝓝 (x i)) |>.hasDerivAt_eq_zero hdf
    linarith
  · change Q x + e / 8 * S x ≤ Q x0 + e / 8 * S x0 at hxle
    rw [hx0, zero_add] at hxle
    exact le_trans (le_add_of_nonneg_right (mul_nonneg h8.le (hS x))) hxle
lemma limit_solution {ι : Type*} [Fintype ι] (Q : (ι → ℝ) → ℝ)
    (hcont : Continuous Q) (hpos : ∀ x, 0 ≤ Q x) (R C : ℝ)
    (F : ℝ → (ι → ℝ) → Prop)
    (hsolve : ∀ e : ℝ, 0 < e → ∃ x, F e x ∧ (∀ i, |x i| ≤ C) ∧ Q x ≤ e * C)
    (hlim : ∀ (e : ℕ → ℝ) (x : ℕ → ι → ℝ) (y : ι → ℝ),
      Tendsto e atTop (𝓝 0) → (∀ k, e k ≠ 0) → (∀ k, F (e k) (x k)) →
        Tendsto x atTop (𝓝 y) → ∀ i, |y i| ≤ R) :
    ∃ y, Q y = 0 ∧ ∀ i, |y i| ≤ R := by
  classical
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he (k) : 0 < e k := by dsimp [e]; positivity
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hF hC hQ using fun k => hsolve (e k) (he k)
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-C) C)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem (k : ℕ) : x k ∈ K := by
    intro i hi
    exact abs_le.mp (hC k i)
  obtain ⟨y, _, φ, hφ, hxy⟩ := hK.isSeqCompact (x := x) hmem
  have heφ := helim.comp hφ.tendsto_atTop
  refine ⟨y, ?_, hlim _ _ y heφ (fun k => (he (φ k)).ne') (fun k => hF (φ k)) hxy⟩
  have hle : Q y ≤ 0 := by
    apply le_of_tendsto_of_tendsto' (hcont.continuousAt.tendsto.comp hxy) (show Tendsto (fun k => e (φ k) * C) atTop (𝓝 0) by simpa using heφ.mul_const C)
    exact fun k => hQ (φ k)
  exact le_antisymm hle (hpos _)
lemma bounded_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (l : Terms (ι → ℕ)) (B : ℕ) (hB : 1 ≤ B)
    (hlen : l.length * 6 ≤ B) (hdeg : ∀ t ∈ l, deg t.2 ≤ 6)
    (hpos : ∀ x : ι → ℝ, 0 ≤ ev (mon x) l) (x0 : ι → ℝ) (hx0 : ev (mon x0) l = 0) :
    ∃ x : ι → ℝ, ev (mon x) l = 0 ∧ ∀ i, |x i| ≤ (radius (Fintype.card ι) B : ℝ) := by
  let F (i : ι) := (dif i l).map (fun t => (xor true t.1, t.2))
  have hlen' (i) : (F i).length ≤ B := by simpa [F] using (dif_len i l 6 hdeg).trans hlen
  have hdeg' (i t) (ht : t ∈ F i) : deg t.2 ≤ 6 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact dif_degree i l hdeg a ha
  let C : ℝ := 1 + ∑ j, x0 j ^ 8
  apply limit_solution (fun x => ev (mon x) l) (cont_ev l) hpos _ C (crit F)
  · intro e he
    obtain ⟨x, hd, hx, hq⟩ := minimize _ (cont_ev l) hpos x0 hx0 (fun x i => ev (mon x) (dif i l)) (fun x i => dif_eval i l x) e he
    refine ⟨x, ?_, hx, hq.trans ?_⟩
    · intro i
      change e * x i ^ 7 = ev (mon x) ((dif i l).map (fun t => (xor true t.1, t.2)))
      rw [ev_sign]
      exact hd i
    · have hz : 0 ≤ ∑ j, x0 j ^ 8 := Finset.sum_nonneg fun _ _ => by positivity
      dsimp [C]
      nlinarith [mul_nonneg he.le hz]
  · exact crit_limit F B hB hlen' hdeg'

abbrev Tr (n : ℕ) := Fin 3 → Fin n
abbrev Vars (n : ℕ) := (Fin 3 × Fin n) ⊕ (Tr n ⊕ Unit)
lemma vars_card (n : ℕ) : Fintype.card (Vars n) = 3 * n + n^3 + 1 := by simp [Nat.add_assoc]
def d {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin 3) (Fin n) R) (t : Tr n) := (A.submatrix id t).det
lemma d_repeat {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin 3) (Fin n) R) (t : Tr n) (ht : ¬ Function.Injective t) : d A t = 0 := by
  classical
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨i,j,hij,hn⟩ := ht
  unfold d
  apply Matrix.det_zero_of_column_eq hn
  intro k
  simp [hij]
lemma inj_nonzero {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (hA : noZeroCoordinates A) (t : Tr n) (ht : Function.Injective t) : d A t ≠ 0 := by
  classical
  let s := Finset.univ.image t
  have hc : s.card = 3 := by simp [s, Finset.card_image_of_injective _ ht]
  let u := s.orderEmbOfFin hc
  have hu : Function.Injective u := u.injective
  have h0 : u 0 < u 1 := u.strictMono (by decide)
  have h1 : u 1 < u 2 := u.strictMono (by decide)
  have hNZ : d A u ≠ 0 := by
    intro h
    apply hA u h0 h1
    unfold signedDet
    change (if d A u = 0 then 0 else if 0 < d A u then 1 else -1) = (0 : ZMod 3)
    simp [h]
  have hr : ∀ i, ∃ j, t j = u i := by
    intro i
    have hi : u i ∈ s := Finset.orderEmbOfFin_mem _ _ _
    simpa [s] using hi
  choose j hj using hr
  have hji : Function.Injective j := fun a b h => hu (by rw [← hj, ← hj, h])
  let P : Equiv.Perm (Fin 3) := Equiv.ofBijective j ⟨hji, Finite.surjective_of_injective hji⟩
  have hP : (A.submatrix id u).det = ((P.sign : ℤ) : ℝ) * (A.submatrix id t).det := by
    have HH : (A.submatrix id u) = (A.submatrix id t).submatrix id P := by
      ext i k
      change A i (u k) = A i (t (j k))
      rw [hj]
    rw [HH, Matrix.det_permute']
  intro hz
  apply hNZ
  change (A.submatrix id t).det = 0 at hz
  simpa [d, hz] using hP
lemma expand {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin 3) (Fin n) R) (t : Tr n) :
  d A t = A 0 (t 0) * A 1 (t 1) * A 2 (t 2) + A 0 (t 1) * A 1 (t 2) * A 2 (t 0) + A 0 (t 2) * A 1 (t 0) * A 2 (t 1) - A 0 (t 2) * A 1 (t 1) * A 2 (t 0) - A 0 (t 1) * A 1 (t 0) * A 2 (t 2) - A 0 (t 0) * A 1 (t 2) * A 2 (t 1) := by
  rw [d, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq]
  ring
lemma scale_d {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (s : ℝ) (t : Tr n) : d (fun i j => s * A i j) t = s ^ 3 * d A t := by
  rw [expand (fun i j => s * A i j) t, expand A t]
  ring

noncomputable def bits {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (t : Tr n) : Bool := by
  classical
  exact decide (d A t < 0)
def mat {n : ℕ} (x : Vars n → ℝ) : Matrix (Fin 3) (Fin n) ℝ := fun i j => x (.inl (i,j))
def entries {n : ℕ} (t : Tr n) (i j k : Fin 3) : Vars n → ℕ :=
  xp (Sum.inl (0,t i)) 1 + xp (Sum.inl (1,t j)) 1 + xp (Sum.inl (2,t k)) 1
def determinantTerms {n : ℕ} (t : Tr n) : Terms (Vars n → ℕ) :=
  [(false, entries t 0 1 2), (false, entries t 1 2 0), (false, entries t 2 0 1),
   (true, entries t 2 1 0), (true, entries t 1 0 2), (true, entries t 0 2 1)]
noncomputable def problemTerms {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (t : Tr n) : Terms (Vars n → ℕ) :=
  ((determinantTerms t).map fun z => (xor (bits A t) z.1, z.2)) ++ [(true, xp (.inr (.inl t)) 2), (true, 0)]
lemma problem_deg {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (t : Tr n) : ∀ z ∈ problemTerms A t, deg z.2 ≤ 3 := by
  intro z hz
  simp only [problemTerms, List.mem_append, List.mem_map, determinantTerms, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with ⟨a, ha, rfl⟩ | (rfl | rfl)
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [entries, deg_add, deg_xp]
  · simp [deg_xp]
  · simp [deg]
lemma problem_len {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (t : Tr n) : (problemTerms A t).length = 8 := by simp [problemTerms, determinantTerms]
lemma problem_eval {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (t : Tr n) (x : Vars n → ℝ) :
    ev (mon x) (problemTerms A t) = sign (bits A t) (d (mat x) t) - x (.inr (.inl t)) ^ 2 - 1 := by
  have h : ev (mon x) (determinantTerms t) = d (mat x) t := by
    simp [determinantTerms, entries, mon_add, mon_xp, sign, d, Matrix.det_fin_three, mat]
    ring
  have hz : mon x 0 = 1 := by simp [mon]
  rw [problemTerms, ev_append, ev_sign, h]
  simp only [ev_cons, ev_nil, mon_xp, hz]
  simp [sign]; ring
noncomputable def ts (n : ℕ) : Finset (Tr n) := by
  classical
  exact Finset.univ.filter Function.Injective
lemma mem_ts {n : ℕ} (t : Tr n) : t ∈ ts n ↔ Function.Injective t := by
  classical
  simp [ts]
lemma ts_card (n : ℕ) : (ts n).card ≤ n ^ 3 := by simpa [Fintype.card_fun] using (Finset.card_le_univ (ts n))
noncomputable def systemTerms {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) : Terms (Vars n → ℕ) :=
  (ts n).toList.flatMap fun t => mul (· + ·) (problemTerms A t) (problemTerms A t)
lemma system_deg {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) : ∀ z ∈ systemTerms A, deg z.2 ≤ 6 := by
  intro z hz
  simp only [systemTerms, mul, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨t, _, a, ha, b, hb, rfl⟩ := hz
  rw [deg_add]
  have := problem_deg A t a ha
  have := problem_deg A t b hb
  omega
lemma system_len {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) : (systemTerms A).length ≤ n^3 * 64 := by
  unfold systemTerms
  refine (flat_bound _ _ 64 (fun t _ => ?_)).trans ?_
  · rw [length_mul, problem_len]
  · simpa using Nat.mul_le_mul_right 64 (ts_card n)
lemma system_eval {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (x : Vars n → ℝ) :
    ev (mon x) (systemTerms A) = ∑ t ∈ ts n, (sign (bits A t) (d (mat x) t) - x (.inr (.inl t)) ^ 2 - 1)^2 := by
  rw [systemTerms, ev_flat]
  simp_rw [ev_mul (mon x) (· + ·) (mon_add x), problem_eval, ← pow_two]
  exact Finset.sum_map_toList _ _
lemma sign_eval (x : ℝ) : sign (decide (x < 0)) x = |x| := by
  classical
  by_cases h : x < 0 <;> simp [sign, h, abs_of_neg, abs_of_nonneg, le_of_not_gt]
lemma system_nonempty {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ)
    (hinj : ∀ t : Tr n, Function.Injective t → d A t ≠ 0) :
    ∃ x : Vars n → ℝ, ∀ t ∈ ts n, sign (bits A t) (d (mat x) t) - x (.inr (.inl t)) ^ 2 - 1 = 0 := by
  classical
  let c : ℝ := 1 + ∑ t ∈ ts n, 1 / |d A t|
  have hc : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  let A' : Matrix (Fin 3) (Fin n) ℝ := fun i j => c * A i j
  have hpos (t) (ht : t ∈ ts n) : 1 ≤ sign (bits A t) (d A' t) := by
    have ht0 := abs_pos.mpr (hinj t ((mem_ts t).mp ht))
    have h := (Finset.single_le_sum (f := fun t => 1 / |d A t|) (fun _ _ => by positivity) ht).trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
    have hd : 1 ≤ c * |d A t| := (div_le_iff₀ ht0).mp h
    have he : c ≤ c ^ 3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
    change 1 ≤ sign (bits A t) (d (fun i j => c * A i j) t)
    rw [scale_d, sign_mul]
    have hh : sign (bits A t) (d A t) = |d A t| := sign_eval _
    rw [hh]
    exact hd.trans (mul_le_mul_of_nonneg_right he ht0.le)
  let x : Vars n → ℝ := Sum.elim (fun ij => A' ij.1 ij.2)
    (Sum.elim (fun t => √(sign (bits A t) (d A' t) - 1)) (fun _ => 0))
  refine ⟨x, fun t ht => ?_⟩
  change sign (bits A t) (d A' t) - (√(sign (bits A t) (d A' t) - 1))^2 - 1 = 0
  rw [Real.sq_sqrt (sub_nonneg.mpr (hpos t ht))]
  ring

lemma diff_mul3 (a b c u v w M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M)
    (h1 : |a - u| ≤ δ) (h2 : |b - v| ≤ δ) (h3 : |c - w| ≤ δ) :
    |a*b*c-u*v*w| ≤ 3*M^2*δ := by
  rw [show a*b*c-u*v*w = a*b*(c-w)+a*(b-v)*w+(a-u)*v*w by ring]
  have B1 : |a*b*(c-w)| ≤ M*M*δ := by simp only [abs_mul]; gcongr
  have B2 : |a*(b-v)*w| ≤ M*δ*M := by simp only [abs_mul]; gcongr
  have B3 : |(a-u)*v*w| ≤ δ*M*M := by simp only [abs_mul]; gcongr
  have h := (abs_add_le (a*b*(c-w)+a*(b-v)*w) ((a-u)*v*w)).trans (add_le_add (abs_add_le (a*b*(c-w)) (a*(b-v)*w)) le_rfl)
  linarith
lemma diff_d {n : ℕ} (A B : Matrix (Fin 3) (Fin n) ℝ) (t : Tr n) (M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (hAB : ∀ i j, |A i j - B i j| ≤ δ) : |d A t - d B t| ≤ 18*M^2*δ := by
  let m (C : Matrix (Fin 3) (Fin n) ℝ) (i j k : Fin 3) := C 0 (t i) * C 1 (t j) * C 2 (t k)
  have h (i j k) : |m A i j k - m B i j k| ≤ 3*M^2*δ :=
    diff_mul3 _ _ _ _ _ _ _ _ hM hδ (hA _ _) (hA _ _) (hB _ _) (hB _ _) (hAB _ _) (hAB _ _) (hAB _ _)
  have hh (C : Matrix (Fin 3) (Fin n) ℝ) : d C t = m C 0 1 2 + m C 1 2 0 + m C 2 0 1 - m C 2 1 0 - m C 1 0 2 - m C 0 2 1 := expand C t
  rw [hh A, hh B]
  rw [show _ - _ = (m A 0 1 2 - m B 0 1 2) + (m A 1 2 0 - m B 1 2 0) + (m A 2 0 1 - m B 2 0 1) - (m A 2 1 0 - m B 2 1 0) - (m A 1 0 2 - m B 1 0 2) - (m A 0 2 1 - m B 0 2 1) by ring]
  apply abs_le.mpr
  have h1 := abs_le.mp (h 0 1 2)
  have h2 := abs_le.mp (h 1 2 0)
  have h3 := abs_le.mp (h 2 0 1)
  have h4 := abs_le.mp (h 2 1 0)
  have h5 := abs_le.mp (h 1 0 2)
  have h6 := abs_le.mp (h 0 2 1)
  constructor <;> linarith
lemma round_grid {n R : ℕ} (U : Matrix (Fin 3) (Fin n) ℝ) (hU : ∀ i j, |U i j| ≤ (R : ℝ)) :
    ∃ V : Matrix (Fin 3) (Fin n) ℤ, (∀ i j, |V i j| ≤ (36 * (R + 1)^3 : ℕ)) ∧
      ∀ t, (1 ≤ d U t → 0 < d V t) ∧ (d U t ≤ -1 → d V t < 0) := by
  let K : ℝ := 36 * ((R : ℝ) + 1)^2
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [sq_nonneg (R : ℝ), Nat.cast_nonneg (α := ℝ) R]
  have hK0 : 0 < K := by linarith
  let V : Matrix (Fin 3) (Fin n) ℤ := fun i j => ⌊K * U i j⌋
  let W : Matrix (Fin 3) (Fin n) ℝ := fun i j => (V i j : ℝ) / K
  have hVW (i j) : |U i j - W i j| ≤ 1/K := by
    have h1 : (V i j : ℝ) ≤ K * U i j := Int.floor_le _
    have h2 : K * U i j - 1 < (V i j : ℝ) := Int.sub_one_lt_floor _
    have h1' : W i j ≤ U i j := (div_le_iff₀ hK0).mpr (by simpa [mul_comm] using h1)
    have h2' : U i j - 1/K < W i j := by
      apply (lt_div_iff₀ hK0).mpr
      rw [sub_mul, show 1 / K * K = 1 by field_simp, mul_comm (U i j)]
      exact h2
    exact abs_le.mpr ⟨by linarith [show 0 ≤ 1 / K by positivity], by linarith⟩
  have hW (i j) : |W i j| ≤ (R : ℝ) + 1 := by
    have hD := hVW i j
    have hh : 1 / K ≤ 1 := (div_le_iff₀ hK0).2 (by simpa using hK)
    have ht := abs_sub_le (W i j) (U i j) 0
    rw [sub_zero, sub_zero, abs_sub_comm (W i j)] at ht
    linarith [hU i j]
  refine ⟨V, ?_, ?_⟩
  · intro i j
    have hh : (V i j : ℝ) = K * W i j := by dsimp [W]; field_simp
    have h := mul_le_mul_of_nonneg_left (hW i j) hK0.le
    rw [← abs_of_pos hK0, ← abs_mul, ← hh] at h
    rw [abs_of_pos hK0] at h
    have H : |(V i j : ℝ)| ≤ ((36 * (R + 1)^3 : ℕ) : ℝ) := by
      push_cast
      calc
        _ ≤ K * ((R : ℝ) + 1) := h
        _ = _ := by dsimp [K]; ring
    exact_mod_cast H
  · intro t
    have hD := diff_d U W t ((R : ℝ) + 1) (1/K) (by positivity) (by positivity)
      (fun i j => (hU i j).trans (by linarith)) hW hVW
    have hh : 18 * ((R : ℝ) + 1)^2 * (1/K) = 1/2 := by
      dsimp [K]
      have hr : (R : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [hh] at hD
    have hdet : (↑(d V t : ℤ) : ℝ) = K^3 * d W t := by
      rw [← scale_d W K t]
      have he : V.map (Int.castRingHom ℝ) = (fun i j => K * W i j : Matrix (Fin 3) (Fin n) ℝ) := by
        ext i j
        change (V i j : ℝ) = K * ((V i j : ℝ) / K)
        field_simp
      rw [← he]
      exact RingHom.map_det (Int.castRingHom ℝ) (V.submatrix id t)
    have hp : 0 < K^3 := by positivity
    constructor
    · intro h
      have H : 0 < d W t := by linarith [ (abs_le.mp hD).2 ]
      have hh : 0 < (↑(d V t : ℤ) : ℝ) := by rw [hdet]; exact mul_pos hp H
      exact_mod_cast hh
    · intro h
      have H : d W t < 0 := by linarith [ (abs_le.mp hD).1 ]
      have hh : (↑(d V t : ℤ) : ℝ) < 0 := by rw [hdet]; exact mul_neg_of_pos_of_neg hp H
      exact_mod_cast hh
lemma encode {n : ℕ} (V : Matrix (Fin 3) (Fin n) ℤ) (hV : ∀ i j, |V i j| ≤ (gridBound n : ℤ)) : ∃ B, gridMatrix (n := n) B = V := by
  have hpos (i j) : 0 ≤ V i j + (gridBound n : ℤ) := by have := (abs_le.mp (hV i j)).1; omega
  let B (i : Fin 3) (j : Fin n) : Fin (2 * gridBound n + 1) := ⟨(V i j + (gridBound n : ℤ)).toNat, by
    have h := (abs_le.mp (hV i j)).2
    have hp := hpos i j
    omega⟩
  refine ⟨B, ?_⟩
  ext i j
  change ((V i j + (gridBound n : ℤ)).toNat : ℤ) - (gridBound n : ℤ) = _
  rw [Int.toNat_of_nonneg (hpos i j)]
  ring
lemma grid_realizes {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℝ) (hA : noZeroCoordinates A) :
    ∃ B : Fin 3 → Fin n → Fin (2 * gridBound n + 1), signedDet (gridMatrix B) = signedDet A := by
  classical
  let m := 8 + 384 * n^3
  have hinj := inj_nonzero A hA
  have hpos (x : Vars n → ℝ) : 0 ≤ ev (mon x) (systemTerms A) := by
    rw [system_eval]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨x0, hx0⟩ := system_nonempty A hinj
  have hzero : ev (mon x0) (systemTerms A) = 0 := by
    rw [system_eval]
    exact Finset.sum_eq_zero fun t ht => by rw [hx0 t ht, zero_pow (by decide : 2 ≠ 0)]
  have hlen : (systemTerms A).length * 6 ≤ m := by dsimp [m]; linarith [system_len A]
  obtain ⟨x, hx, hR⟩ := bounded_zero (systemTerms A) m (by dsimp [m]; omega) hlen (system_deg A) hpos x0 hzero
  obtain ⟨V, hV, hsign⟩ := round_grid (mat x) (fun i j => hR (.inl (i,j)))
  have hbound : 36 * (radius (Fintype.card (Vars n)) m + 1)^3 = gridBound n := by rw [vars_card]; rfl
  obtain ⟨B, hB⟩ := encode V (fun i j => by simpa only [hbound] using hV i j)
  refine ⟨B, ?_⟩
  rw [hB]
  funext t
  unfold signedDet
  change (if d V t = 0 then 0 else if 0 < d V t then 1 else -1) =
    (if d A t = 0 then 0 else if 0 < d A t then 1 else -1 : ZMod 3)
  by_cases ht : Function.Injective t
  · rw [system_eval] at hx
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hx t ((mem_ts t).mpr ht)
    rw [pow_two, mul_eq_zero, or_self] at hz
    have hp : 1 ≤ sign (bits A t) (d (mat x) t) := by linarith [sq_nonneg (x (.inr (.inl t)))]
    by_cases hneg : d A t < 0
    · have hb : bits A t = true := by simp [bits, hneg]
      have hneg' : d (mat x) t ≤ -1 := by simp [hb, sign] at hp; linarith
      have hv := (hsign t).2 hneg'
      simp [ne_of_lt hv, not_lt_of_ge hv.le, ne_of_lt hneg, not_lt_of_ge hneg.le]
    · have hposA : 0 < d A t := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm (hinj t ht))
      have hb : bits A t = false := by simp [bits, hneg]
      have hv := (hsign t).1 (by simpa [sign, hb] using hp)
      simp [ne_of_gt hv, hv, ne_of_gt hposA, hposA]
  · simp [d_repeat V t ht, d_repeat A t ht]
lemma sign_cast {n : ℕ} (B : Matrix (Fin 3) (Fin n) ℤ) : signedDet (B.map (Int.castRingHom ℝ)) = signedDet B := by
  classical
  funext t
  have hh : ((B.map (Int.castRingHom ℝ)).submatrix id t).det = (Int.castRingHom ℝ) ((B.submatrix id t).det) := by
    exact (RingHom.map_det (Int.castRingHom ℝ) (B.submatrix id t)).symm
  unfold signedDet
  rw [hh]
  simp
lemma mem_stab {n : ℕ} (χ : (Fin 3 → Fin n) → ZMod 3) (σ : Equiv.Perm (Fin n)) :
    σ ∈ signStabilizer χ ↔ ∀ t : Fin 3 → Fin n, χ (fun j => σ (t j)) = χ t := by
  change ((fun t => χ (fun j => σ.symm (t j))) = χ) ↔ _
  constructor
  · intro h t
    simpa using (congrFun h (fun j => σ (t j))).symm
  · intro h
    funext t
    simpa using (h (fun j => σ.symm (t j))).symm
end OmaM

open OMA.S_mo_30109

theorem OMA.solution : type_of% @OMA.S_mo_30109.main := by
  classical
  intro n G _
  constructor
  · rintro ⟨A, hA, hG⟩
    obtain ⟨B, hB⟩ := OmaM.grid_realizes A hA
    let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ t : Fin 3 → Fin n,
      signedDet (gridMatrix B) (fun j => σ (t j)) = signedDet (gridMatrix B) t)
    refine ⟨signStabilizer (signedDet A), S, ?_, ?_, hG⟩
    · unfold gridStabilizers
      apply Finset.mem_image.mpr
      refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      unfold noZeroCoordinates at *
      rwa [hB]
    · intro σ
      rw [OmaM.mem_stab]
      simp [S, hB]
  · rintro ⟨H, S, hS, hHS, hG⟩
    unfold gridStabilizers at hS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
    have hB := (Finset.mem_filter.mp hB).2
    refine ⟨(gridMatrix B).map (Int.castRingHom ℝ), ?_, ?_⟩
    · unfold noZeroCoordinates at *
      rw [OmaM.sign_cast]
      exact hB
    · rw [OmaM.sign_cast]
      have he : H = signStabilizer (signedDet (gridMatrix B)) := by
        ext σ
        rw [hHS, OmaM.mem_stab]
        simp
      rwa [← he]
