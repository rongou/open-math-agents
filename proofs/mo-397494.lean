import OMAStatements.S_mo_397494
import Mathlib
-- Credit: @pankajarm

namespace OMA.X188w1B

def stp (t : ℕ) (b : ℕ → Bool) : ℕ → Bool := fun y =>
  if (y + t) % 2 = 0 then (b y && b (y + 1)) else if y = 0 then b y else (b (y - 1) || b y)

def zc (b : ℕ → Bool) (x : ℕ) : ℕ := ((Finset.range x).filter (fun y => b y = false)).card

theorem zc_succ (b : ℕ → Bool) (x : ℕ) :
    zc b (x + 1) = zc b x + if b x = false then 1 else 0 := by
  unfold zc
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem zc_le (b : ℕ → Bool) (x : ℕ) : zc b x ≤ x := by
  unfold zc
  calc _ ≤ (Finset.range x).card := Finset.card_filter_le _ _
    _ = x := Finset.card_range x

theorem zc_eq_all (b : ℕ → Bool) (x : ℕ) (h : zc b x = x) : ∀ y < x, b y = false := by
  intro y hy
  unfold zc at h
  have h2 : (Finset.range x).filter (fun y => b y = false) = Finset.range x := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [h, Finset.card_range]
  have : y ∈ (Finset.range x).filter (fun y => b y = false) := by
    rw [h2]; exact Finset.mem_range.2 hy
  exact (Finset.mem_filter.1 this).2

theorem zc_stp (t : ℕ) (b : ℕ → Bool) (x : ℕ) :
    zc (stp t b) x = zc b x +
      if 1 ≤ x ∧ (x - 1 + t) % 2 = 0 ∧ b (x - 1) = true ∧ b x = false then 1 else 0 := by
  induction x with
  | zero => simp [zc]
  | succ x ih =>
    rw [zc_succ, zc_succ, ih]
    simp only [Nat.add_sub_cancel]
    unfold stp
    by_cases hp : (x + t) % 2 = 0
    · have hq : ¬ (x - 1 + t) % 2 = 0 ∨ x = 0 := by omega
      rcases hq with hq | hq
      · simp only [hp, hq, if_true, and_false, false_and, if_false]
        cases b x <;> cases b (x + 1) <;> simp
      · subst hq
        simp only [hp, if_true]
        cases b 0 <;> cases b 1 <;> simp
    · by_cases hx : x = 0
      · subst hx
        have hp' : t % 2 ≠ 0 := by omega
        simp [hp']
      · have hq : (x - 1 + t) % 2 = 0 := by omega
        simp only [hp, hq, hx, if_false, if_true]
        have h1 : 1 ≤ x := by omega
        have h3 : ¬ (x + t) % 2 = 0 := hp
        simp only [h1, true_and, h3, false_and, if_false]
        cases b x <;> cases b (x - 1) <;> simp

def QI (n t : ℕ) (b : ℕ → Bool) : Prop :=
  (∀ y, n ≤ y → b y = true) ∧
  ∀ x, b x = false → (x = zc b x ∨ x + t ≤ n + zc b x) ∧
     (zc b x + 1 ≤ t → zc b x < x → (x - 1 + t) % 2 = 0 ∧ b (x - 1) = true)

theorem origin (t : ℕ) (b : ℕ → Bool) (x' : ℕ) (h : stp t b x' = false) :
    (b x' = false ∧ zc b x' = zc (stp t b) x' ∧
        ¬ (1 ≤ x' ∧ (x' - 1 + t) % 2 = 0 ∧ b (x' - 1) = true)) ∨
    (b (x' + 1) = false ∧ zc b (x' + 1) = zc (stp t b) x' ∧ (x' + t) % 2 = 0 ∧
        b x' = true) := by
  rw [zc_stp]
  unfold stp at h
  by_cases hp : (x' + t) % 2 = 0
  · have hq : ¬ (1 ≤ x' ∧ (x' - 1 + t) % 2 = 0) := by omega
    simp only [hp, if_true] at h
    have e : (if 1 ≤ x' ∧ (x' - 1 + t) % 2 = 0 ∧ b (x' - 1) = true ∧ b x' = false then 1 else 0)
        = 0 := by
      rw [if_neg]; intro hh; exact hq ⟨hh.1, hh.2.1⟩
    rw [e, Nat.add_zero]
    cases hb : b x'
    · left; exact ⟨rfl, rfl, fun hh => hq ⟨hh.1, hh.2.1⟩⟩
    · right
      rw [hb] at h
      simp at h
      refine ⟨h, ?_, hp, rfl⟩
      rw [zc_succ, hb]; simp
  · simp only [hp, if_false] at h
    by_cases hx : x' = 0
    · subst hx
      simp only [if_true] at h
      left
      refine ⟨h, by simp, by omega⟩
    · simp only [hx, if_false] at h
      simp only [Bool.or_eq_false_iff] at h
      left
      refine ⟨h.2, ?_, ?_⟩
      · rw [if_neg]; · simp
        intro hh; rw [h.1] at hh; simp at hh
      · intro hh; rw [h.1] at hh; simp at hh

theorem QI_step (n t : ℕ) (b : ℕ → Bool) (hQ : QI n t b) : QI n (t + 1) (stp t b) := by
  obtain ⟨h0, hQ⟩ := hQ
  refine ⟨?_, ?_⟩
  · intro y hy
    unfold stp
    have a1 := h0 y hy
    have a2 := h0 (y + 1) (by omega)
    split_ifs with hp hx
    · simp [a1, a2]
    · simp [a1]
    · simp [a1]
  intro x' hx'
  set r := zc (stp t b) x' with hr
  have hrx : r ≤ x' := zc_le _ _
  have hxn : x' < n := by
    by_contra hc
    have := h0 x' (by omega)
    unfold stp at hx'
    have a2 := h0 (x' + 1) (by omega)
    split_ifs at hx' <;> simp_all
  refine ⟨?_, ?_⟩
  · rcases origin t b x' hx' with ⟨hb, hz, hnm⟩ | ⟨hb, hz, hp, hbx⟩
    · rcases (hQ x' hb).1 with h1 | h1
      · left; omega
      · by_cases hlt : x' + t < n + r
        · right; omega
        · by_cases hxr : x' = r
          · left; exact hxr
          · exfalso
            have hlt2 : zc b x' + 1 ≤ t := by omega
            have := (hQ x' hb).2 hlt2 (by omega)
            exact hnm ⟨by omega, this⟩
    · rcases (hQ (x' + 1) hb).1 with h1 | h1
      · left; omega
      · right; omega
  · intro hrt hrx'
    have hx1 : 1 ≤ x' := by omega
    -- zero-or-one at x' - 1
    have key : ∀ (hb1 : b (x' - 1) = false), zc b x' = r → x' - 1 - 1 + t = x' - 2 + t →
        (x' - 2 + t) % 2 = 0 ∧ b (x' - 2) = true ∧ 2 ≤ x' := by
      intro hb1 hzr _
      have hz1 : zc b x' = zc b (x' - 1) + 1 := by
        have := zc_succ b (x' - 1)
        rw [Nat.sub_add_cancel hx1, hb1] at this
        simpa using this
      have hlt : zc b (x' - 1) < x' - 1 := by omega
      have hle : zc b (x' - 1) + 1 ≤ t := by omega
      have := (hQ (x' - 1) hb1).2 hle hlt
      refine ⟨by
        have e : x' - 1 - 1 = x' - 2 := by omega
        rw [e] at this; exact this.1, by
        have e : x' - 1 - 1 = x' - 2 := by omega
        rw [e] at this; exact this.2, ?_⟩
      have := zc_le b (x' - 1)
      omega
    rcases origin t b x' hx' with ⟨hb, hz, hnm⟩ | ⟨hb, hz, hp, hbx⟩
    · unfold stp at hx'
      by_cases hp : (x' + t) % 2 = 0
      · refine ⟨by omega, ?_⟩
        unfold stp
        have hq : ¬ (x' - 1 + t) % 2 = 0 := by omega
        rw [if_neg hq]
        cases hb1 : b (x' - 1)
        · obtain ⟨k1, k2, k3⟩ := key hb1 hz (by omega)
          rw [if_neg (by omega)]
          have e : x' - 1 - 1 = x' - 2 := by omega
          rw [e, k2]; simp
        · split_ifs <;> simp [hb1]
      · have hx0 : x' ≠ 0 := by omega
        simp only [hp, hx0, if_false, Bool.or_eq_false_iff] at hx'
        obtain ⟨k1, k2, k3⟩ := key hx'.1 hz (by omega)
        omega
    · refine ⟨by omega, ?_⟩
      unfold stp
      have hq : ¬ (x' - 1 + t) % 2 = 0 := by omega
      rw [if_neg hq]
      have hz' : zc b x' = r := by
        have := zc_succ b x'
        rw [hbx] at this
        simp at this
        omega
      cases hb1 : b (x' - 1)
      · obtain ⟨k1, k2, k3⟩ := key hb1 hz' (by omega)
        rw [if_neg (by omega)]
        have e : x' - 1 - 1 = x' - 2 := by omega
        rw [e, k2]; simp
      · split_ifs <;> simp [hb1]

def itr (b : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => b
  | t + 1 => stp t (itr b t)

theorem QI_itr (n : ℕ) (b : ℕ → Bool) (hb : ∀ y, n ≤ y → b y = true) :
    ∀ t, QI n t (itr b t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨hb, ?_⟩
    intro x hx
    have : x < n := by
      by_contra hc; have := hb x (by omega); simp only [itr] at hx; simp_all
    refine ⟨Or.inr (by simp [itr]; omega), ?_⟩
    intro h; omega
  | succ t ih => exact QI_step n t _ ih

theorem sorted01 (n : ℕ) (b : ℕ → Bool) (hb : ∀ y, n ≤ y → b y = true) :
    ∀ x, itr b n x = false → ∀ y < x, itr b n y = false := by
  intro x hx
  obtain ⟨-, hQ⟩ := QI_itr n b hb n
  have h1 := (hQ x hx).1
  have h2 := zc_le (itr b n) x
  apply zc_eq_all
  omega

end OMA.X188w1B

namespace OMA.X188w1B

def AN {n : ℕ} (a : Equiv.Perm (Fin n)) : ℕ → ℕ := fun y => if h : y < n then (a ⟨y, h⟩).1 else y

def gN (A : ℕ → ℕ) (n t : ℕ) (y : ℕ) : ℕ :=
  if (y + t) % 2 = 0 ∧ y + 1 < n ∧ A (y + 1) < A y then y + 1
  else if (y + t) % 2 = 1 ∧ 1 ≤ y ∧ A y < A (y - 1) then y - 1 else y

theorem gN_lt (A : ℕ → ℕ) (n t y : ℕ) (hy : y < n) : gN A n t y < n := by
  unfold gN; split_ifs <;> omega

theorem gN_near (A : ℕ → ℕ) (n t y : ℕ) : y ≤ gN A n t y + 1 ∧ gN A n t y ≤ y + 1 := by
  unfold gN; split_ifs <;> omega

theorem gN_gN (A : ℕ → ℕ) (n t y : ℕ) (hy : y < n) : gN A n t (gN A n t y) = y := by
  by_cases h1 : (y + t) % 2 = 0 ∧ y + 1 < n ∧ A (y + 1) < A y
  · have e : gN A n t y = y + 1 := by unfold gN; rw [if_pos h1]
    rw [e]
    unfold gN
    rw [if_neg (by omega), if_pos ⟨by omega, by omega, by simpa using h1.2.2⟩]
    omega
  · by_cases h2 : (y + t) % 2 = 1 ∧ 1 ≤ y ∧ A y < A (y - 1)
    · have e : gN A n t y = y - 1 := by unfold gN; rw [if_neg h1, if_pos h2]
      rw [e]
      unfold gN
      have e2 : y - 1 + 1 = y := by omega
      rw [if_pos ⟨by omega, by omega, by rw [e2]; exact h2.2.2⟩]
      omega
    · have e : gN A n t y = y := by unfold gN; rw [if_neg h1, if_neg h2]
      rw [e, e]

def gF (A : ℕ → ℕ) (n t : ℕ) : Fin n → Fin n := fun i => ⟨gN A n t i.1, gN_lt A n t i.1 i.2⟩

theorem gF_inv (A : ℕ → ℕ) (n t : ℕ) : Function.Involutive (gF A n t) := by
  intro i
  apply Fin.ext
  simp only [gF]
  exact gN_gN A n t i.1 i.2

def gP (A : ℕ → ℕ) (n t : ℕ) : Equiv.Perm (Fin n) := Function.Involutive.toPerm _ (gF_inv A n t)

theorem gP_apply (A : ℕ → ℕ) (n t : ℕ) (i : Fin n) : (gP A n t i).1 = gN A n t i.1 := rfl

theorem gP_adj (A : ℕ → ℕ) (n t : ℕ) : OMA.S_mo_397494.IsAdjSwapProd (gP A n t) := by
  refine ⟨fun i => gF_inv A n t i, fun i => ?_⟩
  rw [gP_apply]
  exact gN_near A n t i.1

def seqP {n : ℕ} (a : Equiv.Perm (Fin n)) : ℕ → Equiv.Perm (Fin n)
  | 0 => a
  | t + 1 => seqP a t * gP (AN (seqP a t)) n t

theorem AN_lt {n : ℕ} (a : Equiv.Perm (Fin n)) (y : ℕ) (hy : y < n) : AN a y < n := by
  unfold AN; rw [dif_pos hy]; exact (a _).2

theorem AN_ge {n : ℕ} (a : Equiv.Perm (Fin n)) (y : ℕ) (hy : n ≤ y) : AN a y = y := by
  unfold AN; rw [dif_neg (by omega)]

theorem AN_mul {n : ℕ} (a : Equiv.Perm (Fin n)) (t y : ℕ) (hy : y < n) :
    AN (a * gP (AN a) n t) y = AN a (gN (AN a) n t y) := by
  unfold AN
  rw [dif_pos hy, dif_pos (gN_lt _ n t y hy)]
  rfl

theorem thr {n : ℕ} (a : Equiv.Perm (Fin n)) (t v : ℕ) (hv : v ≤ n) (y : ℕ) :
    decide (v ≤ AN (a * gP (AN a) n t) y) = stp t (fun z => decide (v ≤ AN a z)) y := by
  by_cases hy : y < n
  · rw [AN_mul a t y hy]
    have e1 := AN_lt a y hy
    unfold gN stp
    by_cases hp : (y + t) % 2 = 0
    · rw [if_pos hp]
      by_cases hn : y + 1 < n
      · have e2 := AN_lt a (y + 1) hn
        by_cases hc : AN a (y + 1) < AN a y
        · rw [if_pos ⟨hp, hn, hc⟩]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]; omega
        · rw [if_neg (by tauto), if_neg (by omega)]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]; omega
      · have e2 := AN_ge a (y + 1) (by omega)
        rw [if_neg (by tauto), if_neg (by omega)]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]; omega
    · rw [if_neg hp]
      by_cases hy0 : y = 0
      · subst hy0
        rw [if_neg (by tauto), if_neg (by omega), if_pos rfl]
      · rw [if_neg hy0, if_neg (by tauto)]
        have e2 := AN_lt a (y - 1) (by omega)
        by_cases hc : AN a y < AN a (y - 1)
        · rw [if_pos ⟨by omega, by omega, hc⟩]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]; omega
        · rw [if_neg (by tauto)]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]; omega
  · rw [AN_ge _ y (by omega)]
    have e1 := AN_ge a y (by omega)
    have e2 := AN_ge a (y + 1) (by omega)
    unfold stp
    split_ifs
    · beta_reduce; rw [e1, e2, Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true]; omega
    · beta_reduce; rw [e1]
    · beta_reduce; rw [e1, Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true]; omega

theorem seq_thr {n : ℕ} (a : Equiv.Perm (Fin n)) (v : ℕ) (hv : v ≤ n) :
    ∀ t y, decide (v ≤ AN (seqP a t) y) = itr (fun z => decide (v ≤ AN a z)) t y := by
  intro t
  induction t with
  | zero => intro y; rfl
  | succ t ih =>
    intro y
    refine (thr (seqP a t) t v hv y).trans ?_
    show _ = stp t (itr _ t) y
    congr 1
    funext z
    exact ih z

theorem seq_mono {n : ℕ} (a : Equiv.Perm (Fin n)) (i j : Fin n) (hij : i < j) :
    seqP a n i ≤ seqP a n j := by
  by_contra hc
  push Not at hc
  set v := (seqP a n i).1 with hv
  have hvn : v ≤ n := by have := (seqP a n i).2; omega
  have hs := sorted01 n (fun z => decide (v ≤ AN a z)) (by
    intro y hy; simp [AN_ge a y hy]; omega) j.1
  have hj := seq_thr a v hvn n j.1
  have hi := seq_thr a v hvn n i.1
  rw [← hj] at hs
  have hjv : AN (seqP a n) j.1 < v := by
    unfold AN; rw [dif_pos j.2]; exact hc
  have := hs (by simpa using hjv) i.1 hij
  rw [← hi] at this
  unfold AN at this
  rw [dif_pos i.2] at this
  simp at this
  omega

theorem perm_mono_one {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : ∀ i j : Fin n, i < j → p i ≤ p j) :
    p = 1 := by
  have hs : StrictMono p := by
    intro i j hij
    exact lt_of_le_of_ne (hp i j hij) (fun h => (ne_of_lt hij) (p.injective h))
  have hs' : StrictMono p.symm := by
    intro i j hij
    by_contra hc
    push Not at hc
    have := hs.monotone hc
    simp at this
    exact absurd hij (not_lt.2 this)
  ext i
  have h1 : i ≤ p i := hs.le_apply
  have h2 : p i ≤ p.symm (p i) := hs'.le_apply
  simp at h2
  simp
  exact congrArg Fin.val (le_antisymm h2 h1)

theorem seq_prod {n : ℕ} (a : Equiv.Perm (Fin n)) (t : ℕ) :
    seqP a t = a * ((List.range t).map (fun s => gP (AN (seqP a s)) n s)).prod := by
  induction t with
  | zero => simp [seqP]
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ← mul_assoc, ← ih]
    simp [seqP]

theorem part2 (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : OMA.S_mo_397494.ReachableIn n σ τ := by
  set a := τ⁻¹ * σ
  refine ⟨(List.range n).map (fun s => gP (AN (seqP a s)) n s), by simp, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨s, -, rfl⟩ := hg
    exact gP_adj _ _ _
  · have h1 := seq_prod a n
    rw [perm_mono_one _ (seq_mono a)] at h1
    have h2 : ((List.range n).map (fun s => gP (AN (seqP a s)) n s)).prod = a⁻¹ := by
      exact eq_inv_of_mul_eq_one_right h1.symm
    rw [h2]
    simp [a]

end OMA.X188w1B

namespace OMA.X188w1B

open OMA.S_mo_397494

theorem step1 {n : ℕ} (hn : 0 < n) (σ g : Equiv.Perm (Fin n)) (hg : IsAdjSwapProd g) :
    posZero hn σ ≤ posZero hn (σ * g) + 1 ∧ posZero hn (σ * g) ≤ posZero hn σ + 1 := by
  have hinv : g⁻¹ = g := by
    rw [inv_eq_iff_mul_eq_one]; ext i; simp [hg.1 i]
  unfold posZero
  rw [mul_inv_rev, hinv, Equiv.Perm.mul_apply]
  exact (hg.2 _)

theorem part1 (n : ℕ) (hn : 0 < n) (k : ℕ) (σ τ : Equiv.Perm (Fin n))
    (h : ReachableIn k σ τ) :
    posZero hn σ ≤ posZero hn τ + k ∧ posZero hn τ ≤ posZero hn σ + k := by
  obtain ⟨w, hw, hg, hp⟩ := h
  subst hp
  induction w generalizing σ k with
  | nil => simp
  | cons g w ih =>
    simp only [List.length_cons] at hw
    have h1 := step1 hn σ g (hg g (by simp))
    have h2 := ih (k - 1) (σ * g) (by omega) (fun x hx => hg x (by simp [hx]))
    rw [List.prod_cons, ← mul_assoc]
    omega

theorem part3 (n : ℕ) (hn : 0 < n) :
    ∃ σ τ : Equiv.Perm (Fin n), ∀ k : ℕ, ReachableIn k σ τ → n - 1 ≤ k := by
  refine ⟨1, Equiv.swap ⟨0, hn⟩ ⟨n - 1, by omega⟩, fun k hk => ?_⟩
  have := (part1 n hn k _ _ hk).2
  unfold posZero at this
  simp at this
  omega

theorem fiber_card (n : ℕ) (hn : 0 < n) (j : Fin n) :
    n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  have hall : ∀ j' : Fin n,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j'.1)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1)).card := by
    intro j'
    apply Finset.card_bij (fun σ _ => σ * Equiv.swap j' j)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢; simp only [Finset.mem_univ, true_and] at hσ ⊢; unfold posZero at hσ ⊢
      rw [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
      have : σ⁻¹ ⟨0, hn⟩ = j' := Fin.ext hσ
      rw [this, Equiv.swap_apply_left]
    · intro a _ b _ h
      exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Equiv.swap j' j, ?_, ?_⟩
      · rw [Finset.mem_filter] at hτ ⊢; simp only [Finset.mem_univ, true_and] at hτ ⊢; unfold posZero at hτ ⊢
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
        have : τ⁻¹ ⟨0, hn⟩ = j := Fin.ext hτ
        rw [this, Equiv.swap_apply_right]
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have htot := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at htot
  rw [htot]
  have : ∀ j' ∈ (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩ = j')).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1)).card := by
    intro j' _
    rw [← hall j']
    congr 1
    apply Finset.filter_congr
    intro σ _
    simp only [posZero]
    exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  rw [Finset.sum_congr rfl this]
  simp

end OMA.X188w1B

namespace OMA.X188w1B

open OMA.S_mo_397494

theorem part4b (n : ℕ) (hn : 4 ≤ n) (m : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) ≤
        4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          m + n / 4 < posZero (Nat.lt_of_lt_of_le (by decide) hn) σ ∨
          posZero (Nat.lt_of_lt_of_le (by decide) hn) σ + n / 4 < m)).card := by
  have h0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  set S := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          m + n / 4 < posZero (Nat.lt_of_lt_of_le (by decide) hn) σ ∨
          posZero (Nat.lt_of_lt_of_le (by decide) hn) σ + n / 4 < m)) with hS
  set G := (Finset.univ.filter (fun j : Fin n => m + n / 4 < j.1 ∨ j.1 + n / 4 < m)) with hG
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, h0⟩) (s := S) (t := G) (by
      intro σ hσ
      simp only [hS, hG, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
      exact hσ)
  have hfib : ∀ j ∈ G, n * (S.filter (fun σ => σ⁻¹ ⟨0, h0⟩ = j)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    intro j hj
    rw [← fiber_card n h0 j]
    congr 2
    ext σ
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    unfold posZero
    constructor
    · rintro ⟨-, h⟩; rw [h]
    · intro h
      have h' : σ⁻¹ ⟨0, h0⟩ = j := Fin.ext h
      refine ⟨?_, h'⟩
      rw [h']; exact hj
  have hnS : n * S.card = G.card * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [hsum, Finset.mul_sum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hGc : n ≤ 4 * G.card := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n => m + n / 4 < j.1 ∨ j.1 + n / 4 < m)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hle : (Finset.univ.filter (fun j : Fin n => ¬ (m + n / 4 < j.1 ∨ j.1 + n / 4 < m))).card
        ≤ 2 * (n / 4) + 1 := by
      calc _ ≤ (Finset.Icc (m - n / 4) (m + n / 4)).card := by
            apply Finset.card_le_card_of_injOn (fun j => j.1)
            · intro j hj
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
              simp only [Finset.coe_Icc, Set.mem_Icc]
              omega
            · intro a _ b _ h; exact Fin.ext h
        _ ≤ 2 * (n / 4) + 1 := by rw [Nat.card_Icc]; omega
    rw [← hG] at hc
    omega
  have : n * Fintype.card (Equiv.Perm (Fin n)) ≤ n * (4 * S.card) := by
    rw [show n * (4 * S.card) = 4 * (n * S.card) by ring, hnS]
    calc n * Fintype.card (Equiv.Perm (Fin n)) ≤ (4 * G.card) * Fintype.card (Equiv.Perm (Fin n)) :=
          Nat.mul_le_mul_right _ hGc
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this h0

theorem part5a (n : ℕ) (g : Equiv.Perm (Fin n)) (hg : IsAdjSwapProd g) : g * g = 1 := by
  ext i; simp [hg.1 i]

theorem sw_val {n : ℕ} (i : ℕ) (h : i + 1 < n) (x : Fin n) :
    ((adjSwap i h) x).1 = if x.1 = i then i + 1 else if x.1 = i + 1 then i else x.1 := by
  unfold adjSwap
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff] <;> omega

theorem part5b (n i : ℕ) (h1 : i + 1 < n) (h2 : i + 2 < n) :
    IsAdjSwapProd (adjSwap i h1) ∧ (adjSwap i h1 * adjSwap (i + 1) h2) ^ 3 = 1 := by
  refine ⟨⟨fun x => Equiv.swap_apply_self _ _ _, fun x => ?_⟩, ?_⟩
  · unfold adjSwap
    rw [Equiv.swap_apply_def]
    split_ifs with ha hb
    · subst ha; simp <;> omega
    · subst hb; simp <;> omega
    · omega
  · ext x
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rcases (show x.1 = i ∨ x.1 = i + 1 ∨ x.1 = i + 2 ∨ (x.1 ≠ i ∧ x.1 ≠ i + 1 ∧ x.1 ≠ i + 2) by omega)
      with h | h | h | h
    all_goals
      have b1 : i ≠ i + 1 := by omega
      have b2 : i ≠ i + 1 + 1 := by omega
      have b3 : i + 1 ≠ i + 1 + 1 := by omega
      simp [sw_val, h, b1, b2, b3, b1.symm, b2.symm, b3.symm]

theorem part5c (n i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 2 ≤ j) :
    (adjSwap i hi * adjSwap j hj) ^ 2 = 1 := by
  ext x
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  have a1 : j ≠ i := by omega
  have a2 : j ≠ i + 1 := by omega
  have a3 : j + 1 ≠ i := by omega
  have a4 : j + 1 ≠ i + 1 := by omega
  rcases (show x.1 = i ∨ x.1 = i + 1 ∨ x.1 = j ∨ x.1 = j + 1 ∨
      (x.1 ≠ i ∧ x.1 ≠ i + 1 ∧ x.1 ≠ j ∧ x.1 ≠ j + 1) by omega)
    with h | h | h | h | h <;> simp [sw_val, h, a1, a2, a3, a4, a1.symm, a2.symm, a3.symm, a4.symm]

end OMA.X188w1B

theorem OMA.solution : type_of% @OMA.S_mo_397494.main :=
  ⟨OMA.X188w1B.part1, OMA.X188w1B.part2, OMA.X188w1B.part3,
    ⟨OMA.X188w1B.fiber_card, OMA.X188w1B.part4b⟩,
    ⟨OMA.X188w1B.part5a, OMA.X188w1B.part5b, OMA.X188w1B.part5c⟩⟩
