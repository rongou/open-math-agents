import OMAStatements.S_mo_452139
import Mathlib
open Finset
namespace OMA.Aux452

abbrev V (n : ℕ) := Fin n → Bool

def w {n : ℕ} (p : ℝ) (x : V n) : ℝ := ∏ i, if x i then p else 1 - p

def E {n : ℕ} (p : ℝ) (g : V n → ℝ) : ℝ := ∑ x, w p x * g x

def Lip {n : ℕ} (g : V n → ℝ) : Prop := ∀ x y, |g x - g y| ≤ hammingDist x y

def wt {n : ℕ} (x : V n) : ℕ := (univ.filter fun i => x i = true).card

lemma sum_cons {n : ℕ} (F : V (n+1) → ℝ) :
    ∑ x, F x = ∑ y : V n, F (Fin.cons true y) + ∑ y : V n, F (Fin.cons false y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp [Fin.consEquiv, add_comm]

lemma w_cons {n : ℕ} (p : ℝ) (b : Bool) (y : V n) :
    w p (Fin.cons b y : V (n+1)) = (if b then p else 1 - p) * w p y := by
  simp [w, Fin.prod_univ_succ]

lemma w_nonneg {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : V n) : 0 ≤ w p x := by
  unfold w; apply prod_nonneg; intro i _; split_ifs <;> linarith

lemma sum_w {n : ℕ} (p : ℝ) : ∑ x : V n, w p x = 1 := by
  induction n with
  | zero => simp [w]
  | succ n ih => rw [sum_cons]; simp only [w_cons, if_true, Bool.false_eq_true, if_false, ← mul_sum, ih]; ring

lemma hd_cons {n : ℕ} (b c : Bool) (x y : V n) :
    hammingDist (Fin.cons b x : V (n+1)) (Fin.cons c y) = (if b = c then 0 else 1) + hammingDist x y := by
  unfold hammingDist
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

lemma wt_cons {n : ℕ} (b : Bool) (y : V n) :
    wt (Fin.cons b y : V (n+1)) = (if b then 1 else 0) + wt y := by
  unfold wt
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

lemma var_shift {n : ℕ} (p : ℝ) (h : V n → ℝ) (c : ℝ) :
    ∑ x, w p x * (h x - c)^2 = ∑ x, w p x * (h x - E p h)^2 + (E p h - c)^2 := by
  have hs := sum_w (n := n) p
  have e1 : ∑ x, w p x * (h x - c)^2 = ∑ x, (w p x * (h x - E p h)^2
      + 2 * (E p h - c) * (w p x * h x) - 2 * (E p h - c) * E p h * w p x + (E p h - c)^2 * w p x) := by
    apply sum_congr rfl; intro x _; ring
  rw [e1, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hs]
  unfold E; ring

lemma E_cons {n : ℕ} (p : ℝ) (g : V (n+1) → ℝ) :
    E p g = p * E p (fun y : V n => g (Fin.cons true y)) + (1 - p) * E p (fun y : V n => g (Fin.cons false y)) := by
  unfold E; rw [sum_cons]; simp only [w_cons, if_true, Bool.false_eq_true, if_false, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro x _ <;> ring

lemma poincare {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : V n → ℝ) (hg : Lip g) :
    ∑ x, w p x * (g x - E p g)^2 ≤ n * (p * (1 - p)) := by
  induction n with
  | zero =>
    have : ∀ x : V 0, g x - E p g = 0 := by
      intro x; unfold E; simp [w]
      rw [sub_eq_zero]; congr 1; exact Subsingleton.elim _ _
    simp [this]
  | succ n ih =>
    set g1 : V n → ℝ := fun y => g (Fin.cons true y)
    set g0 : V n → ℝ := fun y => g (Fin.cons false y)
    have L1 : Lip g1 := fun x y => by
      have := hg (Fin.cons true x) (Fin.cons true y); rw [hd_cons] at this; simpa using this
    have L0 : Lip g0 := fun x y => by
      have := hg (Fin.cons false x) (Fin.cons false y); rw [hd_cons] at this; simpa using this
    have hd : |E p g1 - E p g0| ≤ 1 := by
      have : E p g1 - E p g0 = ∑ y, w p y * (g1 y - g0 y) := by
        unfold E; rw [← sum_sub_distrib]; apply sum_congr rfl; intro y _; ring
      rw [this]
      calc |∑ y, w p y * (g1 y - g0 y)| ≤ ∑ y, |w p y * (g1 y - g0 y)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : V n, w p y * 1 := by
          apply sum_le_sum; intro y _
          rw [abs_mul, abs_of_nonneg (w_nonneg h0 h1 y)]
          apply mul_le_mul_of_nonneg_left _ (w_nonneg h0 h1 y)
          have := hg (Fin.cons true y) (Fin.cons false y); rw [hd_cons] at this; simpa using this
        _ = 1 := by simp [sum_w]
    have eg := E_cons p g
    rw [sum_cons]
    simp only [w_cons, if_true, Bool.false_eq_true, if_false]
    have s1 : ∑ y : V n, p * w p y * (g (Fin.cons true y) - E p g)^2
        = p * (∑ y, w p y * (g1 y - E p g1)^2 + (E p g1 - E p g)^2) := by
      rw [← var_shift]; rw [mul_sum]; apply sum_congr rfl; intro y _; ring
    have s0 : ∑ y : V n, (1 - p) * w p y * (g (Fin.cons false y) - E p g)^2
        = (1 - p) * (∑ y, w p y * (g0 y - E p g0)^2 + (E p g0 - E p g)^2) := by
      rw [← var_shift]; rw [mul_sum]; apply sum_congr rfl; intro y _; ring
    rw [s1, s0]
    have i1 := ih g1 L1
    have i0 := ih g0 L0
    have hsq : (E p g1 - E p g0)^2 ≤ 1 := by
      have := abs_le.mp hd; nlinarith
    rw [eg]
    have hpq : 0 ≤ p * (1 - p) := by nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left i1 h0, mul_le_mul_of_nonneg_left i0 (by linarith : (0:ℝ) ≤ 1 - p),
      mul_le_mul_of_nonneg_left hsq hpq]

lemma E_wt {n : ℕ} (p : ℝ) : E p (fun x : V n => (wt x : ℝ)) = n * p := by
  induction n with
  | zero => simp [E, wt]
  | succ n ih =>
    rw [E_cons]; simp only [wt_cons, if_true, Bool.false_eq_true, if_false]; push_cast
    have : ∀ c : ℝ, E p (fun y : V n => c + (wt y : ℝ)) = c + n * p := by
      intro c; rw [← ih]; unfold E; simp only [mul_add, sum_add_distrib, ← sum_mul, sum_w]; ring
    rw [this, this]; ring

lemma lip_wt {n : ℕ} : Lip (fun x : V n => (wt x : ℝ)) := by
  intro x y
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]; beta_reduce; rw [wt_cons, wt_cons, hd_cons]
    have := ih (Fin.tail x) (Fin.tail y)
    cases x 0 <;> cases y 0 <;> push_cast <;> simp <;>
      [skip; skip; skip; skip] <;> (rw [abs_le] at *; constructor <;> linarith [this.1, this.2])

lemma cheb {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : V n → ℝ) (c t : ℝ) (ht : 0 < t) :
    (∑ x ∈ univ.filter (fun x => t < |g x - c|), w p x) * t^2 ≤ ∑ x, w p x * (g x - c)^2 := by
  rw [sum_mul]
  calc ∑ x ∈ univ.filter (fun x => t < |g x - c|), w p x * t^2
      ≤ ∑ x ∈ univ.filter (fun x => t < |g x - c|), w p x * (g x - c)^2 := by
        apply sum_le_sum; intro x hx; simp at hx
        apply mul_le_mul_of_nonneg_left _ (w_nonneg h0 h1 x)
        rw [← sq_abs (g x - c)]; nlinarith
    _ ≤ ∑ x, w p x * (g x - c)^2 := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro x _ _; exact mul_nonneg (w_nonneg h0 h1 x) (sq_nonneg _)


def S (n k : ℕ) : Finset (V n) := univ.filter fun x => wt x = k

lemma wt_le {n : ℕ} (x : V n) : wt x ≤ n := by
  unfold wt; exact (card_filter_le _ _).trans (by simp)

lemma card_false {n : ℕ} (x : V n) : (univ.filter fun i => x i = false).card = n - wt x := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at this
  unfold wt; omega

lemma wt_up {n : ℕ} (x : V n) (i : Fin n) (h : x i = false) : wt (Function.update x i true) = wt x + 1 := by
  unfold wt
  have : (univ.filter fun j => Function.update x i true j = true) = insert i (univ.filter fun j => x j = true) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, card_insert_of_notMem (by simp [h])]

lemma wt_down {n : ℕ} (x : V n) (i : Fin n) (h : x i = true) : wt (Function.update x i false) + 1 = wt x := by
  have h2 := wt_up (Function.update x i false) i (by simp)
  rw [Function.update_idem, Function.update_eq_self_iff.mpr h.symm] at h2; omega

lemma hd_update {n : ℕ} (x : V n) (i : Fin n) (b : Bool) : hammingDist (Function.update x i b) x ≤ 1 := by
  unfold hammingDist
  calc (univ.filter fun j => Function.update x i b j ≠ x j).card ≤ ({i} : Finset (Fin n)).card := by
        apply card_le_card; intro j hj; simp at hj ⊢; by_contra hne
        exact hj (Function.update_of_ne hne _ _)
    _ = 1 := by simp

lemma pair_card {n : ℕ} (A : Finset (V n)) (b : Bool) :
    ((A ×ˢ (univ : Finset (Fin n))).filter fun z => z.1 z.2 = b).card
      = ∑ x ∈ A, (univ.filter fun i => x i = b).card := by
  rw [card_filter, sum_product]; apply sum_congr rfl; intro x _; rw [card_filter]

lemma up_count {n k : ℕ} (P Q : V n → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x i, x i = false → P x → Q (Function.update x i true)) :
    ((S n k).filter P).card * (n - k) ≤ ((S n (k+1)).filter Q).card * (k+1) := by
  have e1 : ((S n k).filter P).card * (n - k) =
      (((((S n k).filter P) ×ˢ (univ : Finset (Fin n))).filter fun z => z.1 z.2 = false)).card := by
    rw [pair_card, card_eq_sum_ones, sum_mul]; apply sum_congr rfl; intro x hx
    simp [S] at hx; rw [card_false, hx.1]; simp
  have e2 : ((S n (k+1)).filter Q).card * (k+1) =
      (((((S n (k+1)).filter Q) ×ˢ (univ : Finset (Fin n))).filter fun z => z.1 z.2 = true)).card := by
    rw [pair_card, card_eq_sum_ones, sum_mul]; apply sum_congr rfl; intro x hx
    simp [S] at hx; unfold wt at hx; rw [hx.1]; simp
  rw [e1, e2]
  apply card_le_card_of_injOn (fun z => (Function.update z.1 z.2 true, z.2))
  · intro z hz; simp [S] at hz ⊢
    exact ⟨by rw [wt_up _ _ hz.2, hz.1.1], hPQ _ _ hz.2 hz.1.2⟩
  · rintro ⟨x, i⟩ hz ⟨x', i'⟩ hz' heq
    simp [S] at hz hz'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    subst h2
    simp only [Prod.mk.injEq, and_true]
    funext j
    by_cases hj : j = i
    · subst hj; rw [hz.2, hz'.2]
    · have := congrFun h1 j; rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this

lemma down_count {n k : ℕ} (P Q : V n → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x i, x i = true → P x → Q (Function.update x i false)) :
    ((S n (k+1)).filter P).card * (k + 1) ≤ ((S n k).filter Q).card * (n - k) := by
  have e1 : ((S n k).filter Q).card * (n - k) =
      (((((S n k).filter Q) ×ˢ (univ : Finset (Fin n))).filter fun z => z.1 z.2 = false)).card := by
    rw [pair_card, card_eq_sum_ones, sum_mul]; apply sum_congr rfl; intro x hx
    simp [S] at hx; rw [card_false, hx.1]; simp
  have e2 : ((S n (k+1)).filter P).card * (k+1) =
      (((((S n (k+1)).filter P) ×ˢ (univ : Finset (Fin n))).filter fun z => z.1 z.2 = true)).card := by
    rw [pair_card, card_eq_sum_ones, sum_mul]; apply sum_congr rfl; intro x hx
    simp [S] at hx; unfold wt at hx; rw [hx.1]; simp
  rw [e1, e2]
  apply card_le_card_of_injOn (fun z => (Function.update z.1 z.2 false, z.2))
  · intro z hz; simp [S] at hz ⊢
    refine ⟨?_, hPQ _ _ hz.2 hz.1.2⟩
    have := wt_down _ _ hz.2; omega
  · rintro ⟨x, i⟩ hz ⟨x', i'⟩ hz' heq
    simp [S] at hz hz'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    subst h2
    simp only [Prod.mk.injEq, and_true]
    funext j
    by_cases hj : j = i
    · subst hj; rw [hz.2, hz'.2]
    · have := congrFun h1 j; rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this


section frac
variable {n : ℕ} (F : V n → ℝ) (m : ℝ)

noncomputable def a (t : ℝ) (k : ℕ) : ℕ := ((S n k).filter fun x => t < |F x - m|).card

noncomputable def phi (t : ℝ) (k : ℕ) : ℝ := (a F m t k : ℝ) / (S n k).card

lemma sizes (k : ℕ) : (S n k).card * (n - k) = (S n (k+1)).card * (k+1) := by
  apply le_antisymm
  · have := up_count (n := n) (k := k) (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial)
    simpa using this
  · have := down_count (n := n) (k := k) (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial)
    simpa using this

lemma S_pos : ∀ k, k ≤ n → 0 < (S n k).card := by
  intro k
  induction k with
  | zero => intro _; apply card_pos.mpr; refine ⟨fun _ => false, ?_⟩; simp [S, wt]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := sizes (n := n) k
    have : 0 < (S n k).card * (n - k) := Nat.mul_pos h1 (by omega)
    rw [h2] at this; exact Nat.pos_of_mul_pos_right this

lemma a_anti {t t' : ℝ} (h : t ≤ t') (k : ℕ) : a F m t' k ≤ a F m t k := by
  unfold a; apply card_le_card; intro x hx; simp at hx ⊢; exact ⟨hx.1, by linarith⟩

lemma phi_anti {t t' : ℝ} (h : t ≤ t') (k : ℕ) : phi F m t' k ≤ phi F m t k := by
  unfold phi; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast a_anti F m h k

variable {F}

lemma lip1 (hF : Lip F) (x : V n) (i : Fin n) (b : Bool) (t : ℝ) (h : t + 1 < |F x - m|) :
    t < |F (Function.update x i b) - m| := by
  have h1 := hF (Function.update x i b) x
  have h2 : (hammingDist (Function.update x i b) x : ℝ) ≤ 1 := by exact_mod_cast hd_update x i b
  have := abs_sub_abs_le_abs_sub (F x - m) (F (Function.update x i b) - m)
  rw [abs_sub_comm] at h1
  have e : F x - m - (F (Function.update x i b) - m) = F x - F (Function.update x i b) := by ring
  rw [e] at this; linarith

lemma phi_up (hF : Lip F) (t : ℝ) (k : ℕ) (hk : k + 1 ≤ n) :
    phi F m (t+1) k ≤ phi F m t (k+1) := by
  have u := up_count (n := n) (k := k) (fun x => t + 1 < |F x - m|) (fun x => t < |F x - m|)
    (fun x i _ h => lip1 m hF x i true t h)
  have sz := sizes (n := n) k
  have p0 := S_pos (n := n) k (by omega)
  have p1 := S_pos (n := n) (k+1) hk
  unfold phi; unfold a
  rw [div_le_div_iff₀ (by exact_mod_cast p0) (by exact_mod_cast p1)]
  have hnk : (0:ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have u' : (((S n k).filter fun x => t + 1 < |F x - m|).card : ℝ) * (n - k : ℕ)
      ≤ (((S n (k+1)).filter fun x => t < |F x - m|).card : ℝ) * (k + 1 : ℕ) := by exact_mod_cast u
  have sz' : ((S n k).card : ℝ) * (n - k : ℕ) = ((S n (k+1)).card : ℝ) * (k+1 : ℕ) := by exact_mod_cast sz
  have hk1 : (0:ℝ) < (k + 1 : ℕ) := by positivity
  apply le_of_mul_le_mul_right _ (mul_pos hnk hk1)
  calc (((S n k).filter fun x => t + 1 < |F x - m|).card : ℝ) * (S n (k+1)).card * ((n-k:ℕ) * (k+1:ℕ))
      = ((((S n k).filter fun x => t + 1 < |F x - m|).card : ℝ) * (n - k : ℕ)) * ((S n (k+1)).card * (k+1:ℕ)) := by ring
    _ ≤ ((((S n (k+1)).filter fun x => t < |F x - m|).card : ℝ) * (k + 1 : ℕ)) * ((S n (k+1)).card * (k+1:ℕ)) := by
        apply mul_le_mul_of_nonneg_right u' (by positivity)
    _ = (((S n (k+1)).filter fun x => t < |F x - m|).card : ℝ) * (S n k).card * ((n-k:ℕ) * (k+1:ℕ)) := by
        rw [← sz']; ring

lemma phi_down (hF : Lip F) (t : ℝ) (k : ℕ) (hk : k + 1 ≤ n) :
    phi F m (t+1) (k+1) ≤ phi F m t k := by
  have u := down_count (n := n) (k := k) (fun x => t + 1 < |F x - m|) (fun x => t < |F x - m|)
    (fun x i _ h => lip1 m hF x i false t h)
  have sz := sizes (n := n) k
  have p0 := S_pos (n := n) k (by omega)
  have p1 := S_pos (n := n) (k+1) hk
  unfold phi; unfold a
  rw [div_le_div_iff₀ (by exact_mod_cast p1) (by exact_mod_cast p0)]
  have hnk : (0:ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have u' : (((S n (k+1)).filter fun x => t + 1 < |F x - m|).card : ℝ) * (k + 1 : ℕ)
      ≤ (((S n k).filter fun x => t < |F x - m|).card : ℝ) * (n - k : ℕ) := by exact_mod_cast u
  have sz' : ((S n k).card : ℝ) * (n - k : ℕ) = ((S n (k+1)).card : ℝ) * (k+1 : ℕ) := by exact_mod_cast sz
  have hk1 : (0:ℝ) < (k + 1 : ℕ) := by positivity
  apply le_of_mul_le_mul_right _ (mul_pos hnk hk1)
  calc (((S n (k+1)).filter fun x => t + 1 < |F x - m|).card : ℝ) * (S n k).card * ((n-k:ℕ) * (k+1:ℕ))
      = ((((S n (k+1)).filter fun x => t + 1 < |F x - m|).card : ℝ) * (k + 1 : ℕ)) * ((S n k).card * (n-k:ℕ)) := by ring
    _ ≤ ((((S n k).filter fun x => t < |F x - m|).card : ℝ) * (n - k : ℕ)) * ((S n k).card * (n-k:ℕ)) := by
        apply mul_le_mul_of_nonneg_right u' (by positivity)
    _ = (((S n k).filter fun x => t < |F x - m|).card : ℝ) * (S n (k+1)).card * ((n-k:ℕ) * (k+1:ℕ)) := by
        rw [sz']; ring

lemma phi_chain (hF : Lip F) (d : ℕ) : ∀ (t : ℝ) (k : ℕ), k + d ≤ n →
    phi F m (t + d) k ≤ phi F m t (k + d) ∧ phi F m (t + d) (k + d) ≤ phi F m t k := by
  induction d with
  | zero => intro t k _; simp
  | succ d ih =>
    intro t k hk
    obtain ⟨i1, i2⟩ := ih (t+1) k (by omega)
    have e : t + ((d+1 : ℕ) : ℝ) = t + 1 + d := by push_cast; ring
    rw [e]
    constructor
    · exact i1.trans (by have := phi_up m hF t (k+d) (by omega); simpa [add_assoc] using this)
    · have h1 := phi_down m hF (t + d) (k + d) (by omega)
      have h2 := (ih t k (by omega)).2
      have e2 : t + d + 1 = t + 1 + d := by ring
      rw [e2] at h1; rw [show k + (d+1) = k + d + 1 by omega]; exact h1.trans h2

lemma phi_far (hF : Lip F) (t : ℝ) (D j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) (hD1 : j ≤ k + D) (hD2 : k ≤ j + D) :
    phi F m (t + D) k ≤ phi F m t j := by
  rcases le_total k j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (phi_anti F m (by have : (d:ℝ) ≤ D := (by exact_mod_cast (by omega : d ≤ D)); linarith : t + (d:ℕ) ≤ t + D) k).trans ((phi_chain m hF d t k hj).1)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (phi_anti F m (by have : (d:ℝ) ≤ D := (by exact_mod_cast (by omega : d ≤ D)); linarith : t + (d:ℕ) ≤ t + D) _).trans ((phi_chain m hF d t j hk).2)

end frac


lemma w_eq {n : ℕ} (p : ℝ) (x : V n) : w p x = p ^ (wt x) * (1 - p) ^ (n - wt x) := by
  unfold w
  rw [prod_ite, prod_const, prod_const, ← card_false x]
  simp [wt]

lemma sum_fiber {n : ℕ} (A : Finset (V n)) (c : ℕ → ℝ) :
    ∑ x ∈ A, c (wt x) = ∑ j ∈ range (n+1), c j * (A.filter fun x => wt x = j).card := by
  rw [← sum_fiberwise_of_maps_to (g := wt) (t := range (n+1)) (fun x _ => by simp; have := wt_le x; omega)]
  apply sum_congr rfl; intro j _
  rw [sum_congr rfl (fun x hx => by simp at hx; rw [hx.2]), sum_const, nsmul_eq_mul, mul_comm]

lemma muD {n : ℕ} {F : V n → ℝ} (m : ℝ) (hF : Lip F) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (t : ℝ) (D k : ℕ) (hk : k ≤ n) :
    phi F m (t + D) k * ∑ x ∈ univ.filter (fun x : V n => wt x ≤ k + D ∧ k ≤ wt x + D), w p x
      ≤ ∑ x ∈ univ.filter (fun x => t < |F x - m|), w p x := by
  set c : ℕ → ℝ := fun j => p ^ j * (1 - p) ^ (n - j)
  have hc : ∀ j, 0 ≤ c j := fun j => by simp only [c]; have : 0 ≤ 1 - p := by linarith
                                        positivity
  set Win := univ.filter (fun x : V n => wt x ≤ k + D ∧ k ≤ wt x + D)
  have e1 : ∑ x ∈ Win, w p x = ∑ j ∈ range (n+1), c j * (Win.filter fun x => wt x = j).card := by
    rw [← sum_fiber]; apply sum_congr rfl; intro x _; rw [w_eq]
  have e2 : ∑ x ∈ Win.filter (fun x => t < |F x - m|), w p x
      = ∑ j ∈ range (n+1), c j * ((Win.filter (fun x => t < |F x - m|)).filter fun x => wt x = j).card := by
    rw [← sum_fiber]; apply sum_congr rfl; intro x _; rw [w_eq]
  have le1 : ∑ x ∈ Win.filter (fun x => t < |F x - m|), w p x ≤ ∑ x ∈ univ.filter (fun x => t < |F x - m|), w p x := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp at hx ⊢; exact hx.2
    · intro x _ _; exact w_nonneg h0 h1 x
  refine le_trans ?_ le1
  rw [e1, e2, mul_sum]
  apply sum_le_sum; intro j hj
  simp at hj
  by_cases hw : j ≤ k + D ∧ k ≤ j + D
  · have s1 : (Win.filter fun x => wt x = j) = S n j := by
      ext x; simp [Win, S]; intro h; subst h; exact hw
    have s2 : ((Win.filter (fun x => t < |F x - m|)).filter fun x => wt x = j)
        = (S n j).filter (fun x => t < |F x - m|) := by
      ext x; simp [Win, S]; constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; subst h'; exact ⟨⟨hw, h⟩, rfl⟩
    rw [s1, s2]
    have pf := phi_far m hF t D j k (by omega) hk hw.1 hw.2
    have sp : (0:ℝ) < (S n j).card := by exact_mod_cast S_pos (n := n) j (by omega)
    unfold phi at pf
    rw [le_div_iff₀ sp] at pf
    unfold a at pf
    calc phi F m (t + D) k * (c j * (S n j).card) = c j * (phi F m (t + D) k * (S n j).card) := by ring
      _ ≤ c j * (((S n j).filter fun x => t < |F x - m|).card) := mul_le_mul_of_nonneg_left pf (hc j)
  · have s1 : (Win.filter fun x => wt x = j) = ∅ := by
      ext x; simp [Win]; intro h1 h2 h3; subst h3; exact hw ⟨h1, h2⟩
    rw [s1]; simp only [card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg (hc j) (Nat.cast_nonneg _)


lemma hd0 {n : ℕ} (x : V n) : hammingDist x (fun _ => false) = wt x := by
  unfold hammingDist wt; congr 1; ext i; simp

lemma extend {n : ℕ} (B : Finset (V n)) (hB : B.Nonempty) (f : V n → ℝ)
    (hf : ∀ x ∈ B, ∀ y ∈ B, |f x - f y| ≤ hammingDist x y) :
    ∃ F : V n → ℝ, Lip F ∧ ∀ x ∈ B, F x = f x := by
  refine ⟨fun x => B.inf' hB (fun y => f y + hammingDist x y), ?_, ?_⟩
  · have key : ∀ x z, B.inf' hB (fun y => f y + hammingDist x y)
        ≤ B.inf' hB (fun y => f y + hammingDist z y) + hammingDist x z := by
      intro x z
      obtain ⟨y, hy, hyz⟩ := B.exists_mem_eq_inf' hB (fun y => f y + (hammingDist z y : ℝ))
      rw [hyz]
      calc B.inf' hB (fun y => f y + (hammingDist x y : ℝ)) ≤ f y + hammingDist x y := inf'_le _ hy
        _ ≤ f y + hammingDist z y + hammingDist x z := by
          have := hammingDist_triangle x z y
          have : (hammingDist x y : ℝ) ≤ hammingDist x z + hammingDist z y := by exact_mod_cast this
          linarith
    intro x z
    rw [abs_le]; constructor
    · have := key z x; rw [hammingDist_comm] at this; linarith
    · have := key x z; linarith
  · intro x hx
    apply le_antisymm
    · calc B.inf' hB (fun y => f y + (hammingDist x y : ℝ)) ≤ f x + hammingDist x x := inf'_le _ hx
        _ = f x := by simp
    · apply le_inf'; intro y hy
      have := hf x hx y hy; rw [abs_le] at this; linarith

lemma core {n : ℕ} (hn : 1 ≤ n) {F : V n → ℝ} (hF : Lip F) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (k : ℕ) (hk : k ≤ n) (R : ℝ) (hR : |(k:ℝ) - n * p| ≤ R) (T : ℝ) (hT : 0 < T) :
    phi F (E p F) (T * Real.sqrt n + ⌈R + Real.sqrt n⌉₊) k ≤ 1 / (3 * T^2) := by
  set D : ℕ := ⌈R + Real.sqrt n⌉₊
  have sq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have sqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have pq : p * (1 - p) ≤ 1/4 := by nlinarith [sq_nonneg (p - 1/2)]
  have md := muD (E p F) hF h0 h1 (T * Real.sqrt n) D k hk
  -- mu(bad) <= 1/(4T^2)
  have cb := cheb h0 h1 F (E p F) (T * Real.sqrt n) (by positivity)
  have pc := poincare h0 h1 F hF
  have bad : ∑ x ∈ univ.filter (fun x => T * Real.sqrt n < |F x - E p F|), w p x ≤ 1 / (4 * T^2) := by
    have : (∑ x ∈ univ.filter (fun x => T * Real.sqrt n < |F x - E p F|), w p x) * (T^2 * n) ≤ n / 4 := by
      rw [mul_pow, sqn] at cb; nlinarith
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by nlinarith : _ * (4 * T^2) * (n:ℝ) ≤ 1 * n) hnpos
  -- mu(window) >= 3/4
  set Win := univ.filter (fun x : V n => wt x ≤ k + D ∧ k ≤ wt x + D)
  have hD : R + Real.sqrt n ≤ D := Nat.le_ceil _
  have cw := cheb h0 h1 (fun x : V n => (wt x : ℝ)) (n * p) (Real.sqrt n) sq
  have pw := poincare h0 h1 (fun x : V n => (wt x : ℝ)) lip_wt
  rw [E_wt] at pw
  have out : ∑ x ∈ univ.filter (fun x : V n => Real.sqrt n < |(wt x : ℝ) - n * p|), w p x ≤ 1/4 := by
    rw [sqn] at cw
    have : (∑ x ∈ univ.filter (fun x : V n => Real.sqrt n < |(wt x : ℝ) - n * p|), w p x) * n ≤ 1/4 * n := by nlinarith
    exact le_of_mul_le_mul_right this (by exact_mod_cast hn)
  have split := sum_filter_add_sum_filter_not (univ : Finset (V n))
    (fun x : V n => wt x ≤ k + D ∧ k ≤ wt x + D) (w p)
  rw [sum_w] at split
  have notwin : ∑ x ∈ univ.filter (fun x : V n => ¬ (wt x ≤ k + D ∧ k ≤ wt x + D)), w p x
      ≤ ∑ x ∈ univ.filter (fun x : V n => Real.sqrt n < |(wt x : ℝ) - n * p|), w p x := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [abs_le] at hR
      rcases not_and_or.mp hx with h | h
      · push Not at h
        have : (k:ℝ) + D + 1 ≤ wt x := by exact_mod_cast h
        rw [lt_abs]; left; linarith
      · push Not at h
        have : (wt x : ℝ) + D + 1 ≤ k := by exact_mod_cast h
        rw [lt_abs]; right; linarith
    · intro x _ _; exact w_nonneg h0 h1 x
  have win : 3/4 ≤ ∑ x ∈ Win, w p x := by linarith
  have phin : 0 ≤ phi F (E p F) (T * Real.sqrt n + D) k := by unfold phi; positivity
  have : phi F (E p F) (T * Real.sqrt n + D) k * (3/4) ≤ 1 / (4 * T^2) :=
    (mul_le_mul_of_nonneg_left win phin).trans (md.trans bad)
  have e : 1 / (3 * T^2) = (1 / (4 * T^2)) / (3/4) := by field_simp
  rw [e, le_div_iff₀ (by norm_num)]; exact this


lemma assemble {n : ℕ} (F : V n → ℝ) (m t ε : ℝ) (hε : 0 ≤ ε) (kt : ℕ) (G : ℕ → Prop) [DecidablePred G]
    (hG : ∀ k, G k → k ≤ kt → k ≤ n → (a F m t k : ℝ) ≤ ε * (S n k).card) :
    ((((univ : Finset (V n)).filter fun x => wt x ≤ kt).filter fun x => t < |F x - m|).card : ℝ)
      ≤ ((univ.filter fun x : V n => wt x ≤ kt ∧ ¬ G (wt x)).card : ℝ)
        + ε * ((univ : Finset (V n)).filter fun x => wt x ≤ kt).card := by
  set Ball := (univ : Finset (V n)).filter fun x => wt x ≤ kt
  set A := (Ball.filter fun x => t < |F x - m|).filter fun x => G (wt x)
  have h1 : ((Ball.filter fun x => t < |F x - m|).card : ℝ)
      ≤ ((univ.filter fun x : V n => wt x ≤ kt ∧ ¬ G (wt x)).card : ℝ) + A.card := by
    have := card_filter_add_card_filter_not (s := Ball.filter fun x => t < |F x - m|) (fun x => G (wt x))
    have h2 : ((Ball.filter fun x => t < |F x - m|).filter fun x => ¬ G (wt x)).card
        ≤ (univ.filter fun x : V n => wt x ≤ kt ∧ ¬ G (wt x)).card := by
      apply card_le_card; intro x hx; simp [Ball] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
    have : (Ball.filter fun x => t < |F x - m|).card ≤ (univ.filter fun x : V n => wt x ≤ kt ∧ ¬ G (wt x)).card + A.card := by
      rw [← this, add_comm]; exact Nat.add_le_add h2 le_rfl
    exact_mod_cast this
  have h3 : (A.card : ℝ) ≤ ε * (Ball.filter fun x => G (wt x)).card := by
    have e1 : (A.card : ℝ) = ∑ x ∈ A, (fun _ => (1:ℝ)) (wt x) := by simp
    have e2 : ((Ball.filter fun x => G (wt x)).card : ℝ) = ∑ x ∈ Ball.filter (fun x => G (wt x)), (fun _ => (1:ℝ)) (wt x) := by simp
    rw [e1, e2, sum_fiber A (fun _ => (1:ℝ)), sum_fiber _ (fun _ => (1:ℝ)), mul_sum]
    apply sum_le_sum; intro j hj; simp only [one_mul]; simp at hj
    by_cases hc : G j ∧ j ≤ kt
    · have s1 : A.filter (fun x => wt x = j) = (S n j).filter (fun x => t < |F x - m|) := by
        ext x; simp [A, Ball, S]; constructor
        · rintro ⟨⟨⟨_, h⟩, _⟩, h'⟩; exact ⟨h', h⟩
        · rintro ⟨h', h⟩; subst h'; exact ⟨⟨⟨hc.2, h⟩, hc.1⟩, rfl⟩
      have s2 : (Ball.filter fun x => G (wt x)).filter (fun x => wt x = j) = S n j := by
        ext x; simp [Ball, S]; intro h; subst h; exact ⟨hc.2, hc.1⟩
      rw [s1, s2]; exact hG j hc.1 hc.2 (by omega)
    · have s1 : A.filter (fun x => wt x = j) = ∅ := by
        ext x; simp [A, Ball]; intro h1 _ h2 h3; subst h3; exact hc ⟨h2, h1⟩
      rw [s1]; simp; positivity
  have h4 : ((Ball.filter fun x => G (wt x)).card : ℝ) ≤ Ball.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

noncomputable def Gc (n j : ℕ) : ℕ := ((univ : Finset (V n)).filter fun x => wt x ≤ j).card

lemma Gc_succ (n j : ℕ) : Gc n (j+1) = Gc n j + (S n (j+1)).card := by
  unfold Gc
  have := card_filter_add_card_filter_not (s := (univ : Finset (V n)).filter fun x => wt x ≤ j + 1)
    (fun x => wt x ≤ j)
  rw [← this, filter_filter, filter_filter]
  congr 2
  · ext x; simp; omega
  · ext x; simp [S]; omega

lemma geom {n kt : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : ∀ j, j + 1 ≤ kt → ((S n j).card : ℝ) ≤ ρ * (S n (j+1)).card) :
    ∀ j, j + 1 ≤ kt → (Gc n j : ℝ) ≤ ρ * Gc n (j+1) := by
  intro j
  induction j with
  | zero => intro h; rw [Gc_succ]; have := hs 0 h
            have e : Gc n 0 = (S n 0).card := by unfold Gc S; congr 1; ext x; simp
            rw [e]; push_cast; nlinarith [(Nat.cast_nonneg (S n 1).card : (0:ℝ) ≤ _)]
  | succ j ih =>
    intro h
    rw [Gc_succ n (j+1), Gc_succ n j]
    have := ih (by omega); have h2 := hs (j+1) h
    rw [Gc_succ] at this
    push_cast at this ⊢; nlinarith

lemma geomL {n kt : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : ∀ j, j + 1 ≤ kt → ((S n j).card : ℝ) ≤ ρ * (S n (j+1)).card)
    (L : ℕ) : ∀ j, j + L ≤ kt → (Gc n j : ℝ) ≤ ρ ^ L * Gc n (j + L) := by
  induction L with
  | zero => intro j _; simp
  | succ L ih =>
    intro j h
    have a1 := geom hρ hs j (by omega)
    have a2 := ih (j+1) (by omega)
    rw [show j + 1 + L = j + (L+1) by omega] at a2
    calc (Gc n j : ℝ) ≤ ρ * Gc n (j+1) := a1
      _ ≤ ρ * (ρ ^ L * Gc n (j + (L+1))) := mul_le_mul_of_nonneg_left a2 hρ
      _ = ρ ^ (L+1) * Gc n (j + (L+1)) := by ring

lemma slice_ratio {n kt : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hkt : (kt : ℝ) ≤ α * n) :
    ∀ j, j + 1 ≤ kt → ((S n j).card : ℝ) ≤ α / (1 - α) * (S n (j+1)).card := by
  intro j hj
  have sz := sizes (n := n) j
  have hjn : j + 1 ≤ n := by
    have : (kt:ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have : kt ≤ n := by exact_mod_cast this
    omega
  have sz' : ((S n j).card : ℝ) * ((n:ℝ) - j) = (S n (j+1)).card * ((j:ℝ)+1) := by
    have : ((S n j).card : ℝ) * ((n - j : ℕ) : ℝ) = (S n (j+1)).card * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast sz
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
  have hj' : (j:ℝ) + 1 ≤ kt := by exact_mod_cast hj
  have h1a : 0 < 1 - α := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
  have hnj : (0:ℝ) < n - j := by have : (j:ℝ) + 1 ≤ n := by exact_mod_cast hjn
                                 linarith
  have key : (j:ℝ) + 1 ≤ α * (n - j) / (1 - α) := by
    rw [le_div_iff₀ h1a]; nlinarith
  have s1 : (0:ℝ) ≤ (S n (j+1)).card := Nat.cast_nonneg _
  have : ((S n j).card : ℝ) * (n - j) * (1 - α) ≤ α * (S n (j+1)).card * (n - j) := by
    rw [sz']; rw [le_div_iff₀ h1a] at key; nlinarith
  nlinarith

lemma half_ball (n : ℕ) : (2:ℝ) ^ n ≤ 2 * ((univ : Finset (V n)).filter fun x => 2 * wt x ≤ n).card := by
  have tot := card_filter_add_card_filter_not (s := (univ : Finset (V n))) (fun x => 2 * wt x ≤ n)
  have inj : ((univ : Finset (V n)).filter fun x => ¬ 2 * wt x ≤ n).card
      ≤ ((univ : Finset (V n)).filter fun x => 2 * wt x ≤ n).card := by
    apply card_le_card_of_injOn (fun x i => !x i)
    · intro x hx; simp at hx ⊢
      have e : wt (fun i => !x i) = n - wt x := by
        rw [← card_false]; unfold wt; congr 1; ext i; simp
      rw [e]; have := wt_le x; omega
    · intro x _ y _ h; funext i; have := congrFun h i; simpa using this
  have : (univ : Finset (V n)).card = 2 ^ n := by simp
  have h : 2 ^ n ≤ 2 * ((univ : Finset (V n)).filter fun x => 2 * wt x ≤ n).card := by omega
  exact_mod_cast h


lemma final_bound {n : ℕ} (hn : 1 ≤ n) (kt : ℕ) (f : V n → ℝ)
    (hf : ∀ x ∈ (univ : Finset (V n)).filter (fun x => wt x ≤ kt), ∀ y ∈ (univ : Finset (V n)).filter (fun x => wt x ≤ kt),
      |f x - f y| ≤ hammingDist x y)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (G : ℕ → Prop) [DecidablePred G] (R T C δ : ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (hC : T * Real.sqrt n + ⌈R + Real.sqrt n⌉₊ ≤ C * Real.sqrt n)
    (hGR : ∀ k, G k → k ≤ n → |(k:ℝ) - n * p| ≤ R)
    (hout : ((univ.filter fun x : V n => wt x ≤ kt ∧ ¬ G (wt x)).card : ℝ)
      ≤ δ / 2 * ((univ : Finset (V n)).filter fun x => wt x ≤ kt).card)
    (hTδ : 1 / (3 * T^2) ≤ δ / 2) :
    ∃ m : ℝ, ((((univ : Finset (V n)).filter fun x => wt x ≤ kt).filter fun x => C * Real.sqrt n < |f x - m|).card : ℝ)
      ≤ δ * ((univ : Finset (V n)).filter fun x => wt x ≤ kt).card := by
  set Ball := (univ : Finset (V n)).filter fun x => wt x ≤ kt
  have hB : Ball.Nonempty := ⟨fun _ => false, by simp only [Ball, mem_filter, mem_univ, true_and]; simp [wt]⟩
  obtain ⟨F, hF, hFf⟩ := extend Ball hB f hf
  refine ⟨E p F, ?_⟩
  have e : (Ball.filter fun x => C * Real.sqrt n < |f x - E p F|) = (Ball.filter fun x => C * Real.sqrt n < |F x - E p F|) := by
    apply filter_congr; intro x hx; rw [hFf x hx]
  rw [e]
  have as := assemble F (E p F) (C * Real.sqrt n) (δ/2) (by linarith) kt G (by
    intro k hk hkt hkn
    have c := core hn hF h0 h1 k hkn R (hGR k hk hkn) T hT
    have an := a_anti F (E p F) hC k
    have sp : (0:ℝ) < (S n k).card := by exact_mod_cast S_pos (n := n) k hkn
    unfold phi at c
    rw [div_le_iff₀ sp] at c
    calc (a F (E p F) (C * Real.sqrt n) k : ℝ) ≤ a F (E p F) (T * Real.sqrt n + ⌈R + Real.sqrt n⌉₊) k := by exact_mod_cast an
      _ ≤ 1 / (3 * T^2) * (S n k).card := c
      _ ≤ δ / 2 * (S n k).card := mul_le_mul_of_nonneg_right hTδ (Nat.cast_nonneg _))
  linarith

end OMA.Aux452

open OMA.Aux452 in
theorem OMA.solution : type_of% @OMA.S_mo_452139.main := by
  intro α hα hα1 δ hδ
  have ballEq : ∀ n : ℕ, OMA.S_mo_452139.hammingBall n (α * n)
      = (Finset.univ : Finset (V n)).filter (fun x => wt x ≤ ⌊α * n⌋₊) := by
    intro n; unfold OMA.S_mo_452139.hammingBall; apply Finset.filter_congr; intro x _
    rw [hd0, Nat.le_floor_iff (by positivity)]
  set T : ℝ := 1 / δ + 1 with hTdef
  have hT : 0 < T := by positivity
  have hT1 : 1 ≤ T := by have : 0 < 1/δ := by positivity
                         linarith
  have hTδ : 1 / (3 * T^2) ≤ δ / 2 := by
    have : 1 / δ ≤ T := by linarith
    have h2 : T ≤ T^2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ δ * T := by rw [div_le_iff₀ hδ] at this; linarith
    nlinarith
  have hTT : 1 ≤ δ * T^2 := by
    have : 1 / δ ≤ T := by linarith
    rw [div_le_iff₀ hδ] at this; nlinarith
  have n0 : ∀ C : ℝ, ∀ f : (Fin 0 → Bool) → ℝ, ∃ m : ℝ,
      (((OMA.S_mo_452139.hammingBall 0 (α * (0:ℕ))).filter fun x => C * Real.sqrt (0:ℕ) < |f x - m|).card : ℝ) ≤
        δ * (OMA.S_mo_452139.hammingBall 0 (α * (0:ℕ))).card := by
    intro C f
    refine ⟨f default, ?_⟩
    have : ((OMA.S_mo_452139.hammingBall 0 (α * (0:ℕ))).filter fun x => C * Real.sqrt (0:ℕ) < |f x - f default|) = ∅ := by
      apply Finset.filter_false_of_mem; intro x _; rw [Subsingleton.elim x default]; simp
    rw [this]; simp; positivity
  by_cases hαh : α < 1/2
  · set ρ := α / (1 - α)
    have hρ0 : 0 ≤ ρ := div_nonneg hα.le (by linarith)
    have hρ1 : ρ < 1 := by rw [div_lt_one (by linarith)]; linarith
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < δ / 2) hρ1
    refine ⟨T + L + 2, ?_⟩
    intro n f hf
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact n0 _ f
    rw [ballEq] at hf ⊢
    set kt := ⌊α * n⌋₊
    have hkt : (kt : ℝ) ≤ α * n := Nat.floor_le (by positivity)
    have hktn : kt ≤ n := by
      have : (kt:ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact_mod_cast this
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have sq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
    exact final_bound hn kt f hf (p := kt / n) (by positivity) (by rw [div_le_one hnr]; exact_mod_cast hktn)
      (fun k => kt - L ≤ k ∧ k ≤ kt) L T (T + L + 2) δ hT hδ
      (by
        have hD : (⌈(L:ℝ) + Real.sqrt n⌉₊ : ℝ) ≤ L + Real.sqrt n + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith)
      (by
        intro k hk _
        rw [mul_div_cancel₀ _ hnr.ne', abs_le]
        have h1 : (kt:ℝ) ≤ k + L := by exact_mod_cast (by omega : kt ≤ k + L)
        have h2 : (k:ℝ) ≤ kt := by exact_mod_cast hk.2
        constructor <;> linarith)
      (by
        have hs := slice_ratio (n := n) hα hα1 hkt
        have hB : (((univ : Finset (V n)).filter fun x => wt x ≤ kt).card : ℝ) = Gc n kt := rfl
        rw [hB]
        by_cases hLk : L ≤ kt
        · have g := geomL hρ0 hs L (kt - L) (by omega)
          rw [show kt - L + L = kt by omega] at g
          have sub : (univ.filter fun x : V n => wt x ≤ kt ∧ ¬ (kt - L ≤ wt x ∧ wt x ≤ kt)).card ≤ Gc n (kt - L) := by
            unfold Gc; apply card_le_card; intro x hx; simp at hx ⊢; omega
          have sub' : ((univ.filter fun x : V n => wt x ≤ kt ∧ ¬ (kt - L ≤ wt x ∧ wt x ≤ kt)).card : ℝ) ≤ Gc n (kt - L) := by
            exact_mod_cast sub
          have gp : (0:ℝ) ≤ Gc n kt := Nat.cast_nonneg _
          nlinarith
        · have : (univ.filter fun x : V n => wt x ≤ kt ∧ ¬ (kt - L ≤ wt x ∧ wt x ≤ kt)) = ∅ := by
            apply filter_false_of_mem; intro x _; omega
          rw [this]; simp; positivity)
      hTδ
  · push Not at hαh
    refine ⟨T + T + 2, ?_⟩
    intro n f hf
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact n0 _ f
    rw [ballEq] at hf ⊢
    set kt := ⌊α * n⌋₊
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have sq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
    have sqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnr.le
    exact final_bound hn kt f hf (p := 1/2) (by norm_num) (by norm_num)
      (fun k => |(k:ℝ) - n / 2| ≤ T * Real.sqrt n) (T * Real.sqrt n) T (T + T + 2) δ hT hδ
      (by
        have hD : (⌈T * Real.sqrt n + Real.sqrt n⌉₊ : ℝ) ≤ T * Real.sqrt n + Real.sqrt n + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        nlinarith)
      (by
        intro k hk _
        have : (n:ℝ) * (1/2) = n / 2 := by ring
        rw [this]; exact hk)
      (by
        set O := (univ : Finset (V n)).filter (fun x => T * Real.sqrt n < |(wt x : ℝ) - n * (1/2)|)
        have sub : (univ.filter fun x : V n => wt x ≤ kt ∧ ¬ |(wt x : ℝ) - n / 2| ≤ T * Real.sqrt n).card ≤ O.card := by
          apply card_le_card; intro x hx; simp only [O, mem_filter, mem_univ, true_and] at hx ⊢
          have : (n:ℝ) * (1/2) = n / 2 := by ring
          rw [this]; push Not at hx; exact hx.2
        have cw := cheb (p := 1/2) (by norm_num) (by norm_num) (fun x : V n => (wt x : ℝ)) (n * (1/2)) (T * Real.sqrt n) (by positivity)
        have pw := poincare (p := 1/2) (by norm_num) (by norm_num) (fun x : V n => (wt x : ℝ)) lip_wt
        rw [E_wt] at pw
        have wc : ∀ x : V n, w (1/2) x = (1/2:ℝ)^n := by
          intro x; rw [w_eq, show (1:ℝ) - 1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_cancel' (wt_le x)]
        have so : ∑ x ∈ O, w (1/2) x = O.card * (1/2:ℝ)^n := by
          rw [sum_congr rfl (fun x _ => wc x), sum_const, nsmul_eq_mul]
        change (∑ x ∈ O, w (1/2) x) * _ ≤ _ at cw
        rw [so, mul_pow, sqn] at cw
        have hb := half_ball n
        have bsub : ((univ : Finset (V n)).filter fun x => 2 * wt x ≤ n).card ≤ ((univ : Finset (V n)).filter fun x => wt x ≤ kt).card := by
          apply card_le_card; intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
          apply Nat.le_floor
          have : (2:ℝ) * wt x ≤ n := by exact_mod_cast hx
          nlinarith
        have bsub' : (((univ : Finset (V n)).filter fun x => 2 * wt x ≤ n).card : ℝ) ≤ ((univ : Finset (V n)).filter fun x => wt x ≤ kt).card := by
          exact_mod_cast bsub
        have sub' : ((univ.filter fun x : V n => wt x ≤ kt ∧ ¬ |(wt x : ℝ) - n / 2| ≤ T * Real.sqrt n).card : ℝ) ≤ O.card := by
          exact_mod_cast sub
        have h2n : (0:ℝ) < 2^n := by positivity
        have hh : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
        -- O.card * (1/2)^n * T^2 * n <= n/4
        have k1 : (O.card : ℝ) * (1/2:ℝ)^n * T^2 ≤ 1/4 := by
          have : (O.card : ℝ) * (1/2:ℝ)^n * (T^2 * n) ≤ n * (1/2 * (1 - 1/2)) := cw.trans pw
          have : ((O.card : ℝ) * (1/2:ℝ)^n * T^2) * n ≤ (1/4) * n := by nlinarith
          exact le_of_mul_le_mul_right this hnr
        have k2 : (O.card : ℝ) * T^2 ≤ 2^n / 4 := by
          have := mul_le_mul_of_nonneg_right k1 h2n.le
          have e : (O.card : ℝ) * (1/2:ℝ)^n * T^2 * 2^n = O.card * T^2 * ((1/2:ℝ)^n * 2^n) := by ring
          calc (O.card : ℝ) * T^2 = (O.card : ℝ) * (1/2:ℝ)^n * T^2 * 2^n := by rw [e, hh, mul_one]
            _ ≤ 1/4 * 2^n := this
            _ = 2^n / 4 := by ring
        have Tp : 0 < T^2 := by positivity
        have oc : (O.card : ℝ) ≤ δ / 2 * ((univ : Finset (V n)).filter fun x => wt x ≤ kt).card := by
          have : (O.card : ℝ) * T^2 ≤ (δ / 2 * ((univ : Finset (V n)).filter fun x => wt x ≤ kt).card) * T^2 := by
            nlinarith
          exact le_of_mul_le_mul_right this Tp
        linarith)
      hTδ
