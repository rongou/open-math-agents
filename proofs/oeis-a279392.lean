import OMAStatements.S_oeis_a279392
import Mathlib

namespace A279392
open Finset

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem L1 (hF : ringChar F ≠ 2) (d : F) (hd : d ≠ 0) :
    ∑ a : F, quadraticChar F (a * (a + d)) = -1 := by
  have h1 : ∀ a : F, quadraticChar F (a * (a + d)) =
      quadraticChar F (1 + d * a⁻¹) - (if a = 0 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have : a * (a + d) = a ^ 2 * (1 + d * a⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' ha]; simp [ha]
  have hb : Function.Bijective (fun a : F => 1 + d * a⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have hab' : 1 + d * a⁻¹ = 1 + d * b⁻¹ := hab
    exact inv_injective (mul_left_cancel₀ hd (add_left_cancel hab'))
  have h2 : ∑ a : F, quadraticChar F (1 + d * a⁻¹) = 0 := by
    have := hb.sum_comp (fun u => quadraticChar F u)
    rw [quadraticChar_sum_zero hF] at this
    exact this
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_sub_distrib, h2]
  simp

theorem L2 (hF : ringChar F ≠ 2) (b c : F) :
    ∑ a : F, quadraticChar F ((a + b) * (a + c)) =
      (if b = c then (Fintype.card F : ℤ) else 0) - 1 := by
  have hs : ∑ a : F, quadraticChar F ((a + b) * (a + c)) =
      ∑ a : F, quadraticChar F (a * (a + (c - b))) := by
    have := Equiv.sum_comp (Equiv.addRight b) (fun a => quadraticChar F (a * (a + (c - b))))
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = quadraticChar F ((a + b) * ((a + b) + (c - b)))
    have e : a + b + (c - b) = a + c := by ring
    rw [e]
  rw [hs]
  by_cases h : b = c
  · subst h
    simp only [sub_self, add_zero, if_true]
    have : ∀ a : F, quadraticChar F (a * a) = 1 - (if a = 0 then 1 else 0) := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · rw [← sq, quadraticChar_sq_one' ha]; simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_sub_distrib]
    simp
  · rw [L1 hF _ (sub_ne_zero.mpr (Ne.symm h))]; simp [h]

/-- Jacobsthal sum. -/
def phi (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) : ℤ :=
  ∑ x : F, quadraticChar F (x * (x ^ 2 + a))

theorem card_sq (hF : ringChar F ≠ 2) (x : F) (hx : x ≠ 0) :
    ((univ.filter (fun y : F => x ^ 2 = y ^ 2)).card : ℤ) = 2 := by
  have e : (univ.filter (fun y : F => x ^ 2 = y ^ 2)) = {y : F | y ^ 2 = x ^ 2}.toFinset := by
    ext y; simp [eq_comm]
  rw [e, quadraticChar_card_sqrts hF, quadraticChar_sq_one' hx]; rfl

theorem L3 (hF : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1) :
    ∑ a : F, phi F a ^ 2 = 2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have h1 : ∀ a : F, phi F a ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (x * y) * quadraticChar F ((a + x ^ 2) * (a + y ^ 2)) := by
    intro a
    rw [sq, phi, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← map_mul, ← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_comm]
  have h2 : ∀ x : F, ∑ a : F, ∑ y : F,
      quadraticChar F (x * y) * quadraticChar F ((a + x ^ 2) * (a + y ^ 2)) =
      ∑ y : F, quadraticChar F (x * y) *
        ((if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) else 0) - 1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, L2 hF]
  rw [Finset.sum_congr rfl (fun x _ => h2 x)]
  have h3 : ∀ x : F, ∑ y : F, quadraticChar F (x * y) *
        ((if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) else 0) - 1) =
      2 * (Fintype.card F : ℤ) - (if x = 0 then 2 * (Fintype.card F : ℤ) else 0) := by
    intro x
    have hz : ∑ y : F, quadraticChar F (x * y) = 0 := by
      have : ∀ y : F, quadraticChar F (x * y) = quadraticChar F x * quadraticChar F y :=
        fun y => map_mul _ _ _
      rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum,
        quadraticChar_sum_zero hF, mul_zero]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hz, sub_zero]
    by_cases hx : x = 0
    · simp [hx]
    · have : ∀ y : F, quadraticChar F (x * y) *
          (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) else 0) =
          (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) else 0) := by
        intro y
        by_cases hxy : x ^ 2 = y ^ 2
        · have : quadraticChar F (x * y) = 1 := by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h | h
            · subst h; rw [← sq, quadraticChar_sq_one' hx]
            · have hy : y ≠ 0 := by
                rintro rfl; simp at h; exact hx h
              have e : x * y = -1 * y ^ 2 := by rw [h]; ring
              rw [e, map_mul, hm, quadraticChar_sq_one' hy, mul_one]
          rw [this, one_mul]
        · simp [hxy]
      rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, card_sq hF x hx]
      simp [hx]
  rw [Finset.sum_congr rfl (fun x _ => h3 x), Finset.sum_sub_distrib]
  simp
  ring

theorem L4 (a t : F) (ht : t ≠ 0) : phi F (a * t ^ 2) = quadraticChar F t * phi F a := by
  unfold phi
  have := Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + a * t ^ 2)))
  rw [Finset.mul_sum, ← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (t * x) * ((t * x) ^ 2 + a * t ^ 2) = t ^ 2 * (t * (x * (x ^ 2 + a))) := by ring
  show quadraticChar F ((t * x) * ((t * x) ^ 2 + a * t ^ 2)) = _
  rw [e, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

theorem L5 (hF : ringChar F ≠ 2) : phi F 0 = 0 := by
  unfold phi
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  · rw [add_zero, map_mul, quadraticChar_sq_one' hx, mul_one]

theorem L6 (hF : ringChar F ≠ 2) (g : F → ℤ) (m : F) (hm0 : m ≠ 0) :
    ∑ t : F, g (m * t ^ 2) = ∑ a : F, (quadraticChar F (m⁻¹ * a) + 1) * g a := by
  rw [← Finset.sum_fiberwise univ (fun t : F => m * t ^ 2) (fun t => g (m * t ^ 2))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← quadraticChar_card_sqrts hF (m⁻¹ * a)]
  have e : (univ.filter (fun t : F => m * t ^ 2 = a)) = {x : F | x ^ 2 = m⁻¹ * a}.toFinset := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  have e2 : ∀ t ∈ univ.filter (fun t : F => m * t ^ 2 = a), g (m * t ^ 2) = g a := by
    intro t ht; rw [(Finset.mem_filter.mp ht).2]
  rw [← e, Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul]

theorem L7 (hF : ringChar F ≠ 2) (g : F → ℤ) (n : F) (hn : quadraticChar F n = -1) :
    ∑ t : F, g (t ^ 2) + ∑ t : F, g (n * t ^ 2) = 2 * ∑ a : F, g a := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hinv : quadraticChar F n⁻¹ = -1 := by
    have : quadraticChar F n⁻¹ * quadraticChar F n = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hn0, map_one]
    rw [hn] at this; linarith
  have h1 := L6 hF g 1 one_ne_zero
  have h2 := L6 hF g n hn0
  simp only [one_mul, inv_one] at h1
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hinv]; ring

theorem L8 (hF : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1) (n : F)
    (hn : quadraticChar F n = -1) :
    phi F 1 ^ 2 + phi F n ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have h := L7 hF (fun a => phi F a ^ 2) n hn
  rw [L3 hF hm] at h
  have e1 : ∀ b : F, ∑ t : F, phi F (b * t ^ 2) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * phi F b ^ 2 := by
    intro b
    have : ∀ t : F, phi F (b * t ^ 2) ^ 2 =
        phi F b ^ 2 - (if t = 0 then phi F b ^ 2 else 0) := by
      intro t
      by_cases ht : t = 0
      · simp [ht, L5 hF]
      · rw [L4 b t ht, mul_pow, quadraticChar_sq_one ht]; simp [ht]
    rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_sub_distrib]
    simp
    ring
  have e1' := e1 1
  simp only [one_mul] at e1'
  rw [e1', e1 n] at h
  have hq : (1 : ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h0 : ((Fintype.card F : ℤ) - 1) *
      (phi F 1 ^ 2 + phi F n ^ 2 - 4 * Fintype.card F) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h0 | h0 <;> linarith

omit [DecidableEq F] in
theorem even_sum (hF : ringChar F ≠ 2) (h : F → ℤ) (h0 : h 0 = 0)
    (hneg : ∀ x, h (-x) = h x) : (2 : ℤ) ∣ ∑ x : F, h x := by
  have key : ((∑ x : F, h x : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sum]
    refine Finset.sum_involution (fun x _ => -x) ?_ ?_ ?_ ?_
    · intro x _; rw [hneg]; exact CharTwo.add_self_eq_zero _
    · intro x _ hx hxx
      rw [Ring.eq_self_iff_eq_zero_of_char_ne_two hF] at hxx
      rw [hxx, h0] at hx; simp at hx
    · intro x _; exact mem_univ _
    · intro x _; simp
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ x : F, h x) 2).mp key
  exact_mod_cast this

theorem even_phi (hF : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1) (a : F) :
    (2 : ℤ) ∣ phi F a := by
  unfold phi
  refine even_sum hF _ (by simp) ?_
  intro x
  have e : -x * ((-x) ^ 2 + a) = -1 * (x * (x ^ 2 + a)) := by ring
  rw [e, map_mul, hm, one_mul]

/-- The summand of `phi F 4`. -/
def hh (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) : ℤ :=
  quadraticChar F (x * (x ^ 2 + 4))

theorem hh_inv (hF : ringChar F ≠ 2) (x : F) (hx : x ≠ 0) : hh F (4 * x⁻¹) = hh F x := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have e : (4 * x⁻¹) * ((4 * x⁻¹) ^ 2 + 4) = (4 * x⁻¹ ^ 2) ^ 2 * (x * (x ^ 2 + 4)) := by
    field_simp; ring
  unfold hh
  rw [e, map_mul, quadraticChar_sq_one' (mul_ne_zero h4 (pow_ne_zero 2 (inv_ne_zero hx))),
    one_mul]

theorem L10 (hF : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1) :
    ∃ k : ℤ, phi F 4 = (Fintype.card F : ℤ) - 3 - 8 * k := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hneg : ∀ x : F, hh F (-x) = hh F x := by
    intro x
    unfold hh
    have e : -x * ((-x) ^ 2 + 4) = -1 * (x * (x ^ 2 + 4)) := by ring
    rw [e, map_mul, hm, one_mul]
  have hnz : ∀ x : F, hh F x = -1 → x ≠ 0 := by
    rintro x hx rfl; simp [hh] at hx
  have hnz2 : ∀ x : F, hh F x = -1 → x ^ 2 + 4 ≠ 0 := by
    intro x hx h0; simp [hh, h0] at hx
  have h2v : hh F 2 = 1 := by
    unfold hh
    rw [show (2 : F) * (2 ^ 2 + 4) = 4 ^ 2 by norm_num, quadraticChar_sq_one' h4]
  have hne2 : ∀ x : F, hh F x = -1 → x ^ 2 ≠ 4 := by
    intro x hx h0
    have e : (x - 2) * (x + 2) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp e with e | e
    · rw [sub_eq_zero.mp e, h2v] at hx; omega
    · rw [eq_neg_of_add_eq_zero_left e, hneg, h2v] at hx; omega
  let N : Finset F := univ.filter (fun x => hh F x = -1)
  let q : F → F := fun x => x + 4 * x⁻¹
  let M : Finset F := N.image q
  have hN : ∀ x, x ∈ N ↔ hh F x = -1 := fun x => by simp [N]
  have hNM : N.card = 2 * M.card := by
    rw [Finset.card_eq_sum_card_image q N, mul_comm]
    refine Finset.sum_const_nat ?_
    intro b hb
    obtain ⟨x0, hx0N, rfl⟩ := Finset.mem_image.mp hb
    have hx0 := (hN x0).mp hx0N
    have x0ne := hnz x0 hx0
    have e2 : x0 * x0⁻¹ = 1 := mul_inv_cancel₀ x0ne
    have hset : N.filter (fun x => q x = q x0) = {x0, 4 * x0⁻¹} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hxN, hq⟩
        have hx := (hN x).mp hxN
        have e1 : x * x⁻¹ = 1 := mul_inv_cancel₀ (hnz x hx)
        have hq' : x + 4 * x⁻¹ = x0 + 4 * x0⁻¹ := hq
        have e : (x - x0) * (x * x0 - 4) = 0 := by
          linear_combination (x * x0) * hq' - 4 * x0 * e1 + 4 * x * e2
        rcases mul_eq_zero.mp e with e | e
        · left; exact sub_eq_zero.mp e
        · right; rw [eq_mul_inv_iff_mul_eq₀ x0ne]; exact sub_eq_zero.mp e
      · rintro (rfl | rfl)
        · exact ⟨hx0N, rfl⟩
        · refine ⟨(hN _).mpr (by rw [hh_inv hF x0 x0ne]; exact hx0), ?_⟩
          show 4 * x0⁻¹ + 4 * (4 * x0⁻¹)⁻¹ = x0 + 4 * x0⁻¹
          field_simp
          ring
    rw [hset, Finset.card_pair]
    intro hc
    apply hne2 x0 hx0
    calc x0 ^ 2 = x0 * x0 := sq x0
      _ = 4 * x0⁻¹ * x0 := by rw [← hc]
      _ = 4 := by rw [mul_assoc, inv_mul_cancel₀ x0ne, mul_one]
  have hMneg : ∀ w, w ∈ M → -w ∈ M := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_image.mpr ⟨-x, (hN _).mpr (by rw [hneg]; exact (hN x).mp hx), ?_⟩
    show -x + 4 * (-x)⁻¹ = -(x + 4 * x⁻¹)
    rw [inv_neg]; ring
  have hM0 : (0 : F) ∉ M := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0
    have hx' := (hN x).mp hx
    have e1 : x * x⁻¹ = 1 := mul_inv_cancel₀ (hnz x hx')
    have hq' : x + 4 * x⁻¹ = 0 := hx0
    apply hnz2 x hx'
    linear_combination x * hq' - 4 * e1
  have hM : (2 : ℤ) ∣ (M.card : ℤ) := by
    have := even_sum hF (fun w : F => if w ∈ M then (1 : ℤ) else 0) (by simp [hM0]) (by
      intro w
      by_cases hw : w ∈ M
      · simp [hw, hMneg w hw]
      · have : -w ∉ M := fun hc => hw (by simpa using hMneg _ hc)
        simp [hw, this])
    simpa using this
  have hpt : ∀ x : F, quadraticChar F (x * (x ^ 2 + 4)) =
      (1 - (if x * (x ^ 2 + 4) = 0 then 1 else 0)) - 2 * (if hh F x = -1 then 1 else 0) := by
    intro x
    by_cases hz : x * (x ^ 2 + 4) = 0
    · simp [hh, hz]
    · rcases quadraticChar_dichotomy hz with h1 | h1
      · simp [hh, hz, h1]
      · simp [hh, hz, h1]
  have hzero : ((univ.filter (fun x : F => x * (x ^ 2 + 4) = 0)).card : ℤ) = 3 := by
    have e : univ.filter (fun x : F => x * (x ^ 2 + 4) = 0) =
        insert 0 {x : F | x ^ 2 = -4}.toFinset := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, Set.mem_toFinset, Set.mem_ofPred_eq,
        mul_eq_zero, add_eq_zero_iff_eq_neg]
    have hnot : (0 : F) ∉ {x : F | x ^ 2 = -4}.toFinset := by
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      intro h
      apply h4
      linear_combination h
    have hc : quadraticChar F (-4) = 1 := by
      rw [show (-4 : F) = -1 * 2 ^ 2 by norm_num, map_mul, hm, quadraticChar_sq_one' h2, mul_one]
    rw [e, Finset.card_insert_of_notMem hnot]
    push_cast
    rw [quadraticChar_card_sqrts hF, hc]; rfl
  obtain ⟨k, hk⟩ := hM
  refine ⟨k, ?_⟩
  unfold phi
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have s1 : ∑ x : F, (if x * (x ^ 2 + 4) = 0 then (1 : ℤ) else 0) = 3 := by
    rw [← hzero]; simp
  have s2 : ∑ x : F, (if hh F x = -1 then (1 : ℤ) else 0) = (N.card : ℤ) := by
    simp [N]
  rw [s1, s2, hNM]
  push_cast
  rw [hk]
  simp
  ring

end

theorem uniq_aux (p A B u v : ℤ) (h1 : p = A ^ 2 + B ^ 2) (h2 : p = u ^ 2 + v ^ 2)
    (hp0 : p ≠ 0)
    (hA : A % 2 = 1) (hB : B % 2 = 0) (hu : u % 2 = 1) (hdiv : p ∣ A * v - B * u) :
    u = A ∨ u = -A := by
  obtain ⟨k, hk⟩ := hdiv
  have e : (A * u + B * v) ^ 2 + (A * v - B * u) ^ 2 = p * p := by
    calc (A * u + B * v) ^ 2 + (A * v - B * u) ^ 2
        = (A ^ 2 + B ^ 2) * (u ^ 2 + v ^ 2) := by ring
      _ = p * p := by rw [← h1, ← h2]
  rw [hk] at e
  have hpp : 0 < p * p := mul_self_pos.mpr hp0
  have hpar : (A * u + B * v) % 2 = 1 := by
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod B, hA, hu, hB]; norm_num
  have hk2 : k ^ 2 ≤ 1 := by
    by_contra hc
    have h2k : 2 ≤ k ^ 2 := by omega
    nlinarith [sq_nonneg (A * u + B * v), mul_le_mul_of_nonneg_left h2k (le_of_lt hpp)]
  have hkb : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hk1, hk3⟩ := hkb
  have hcase : k = 0 ∨ k ^ 2 = 1 := by
    interval_cases k <;> simp
  rcases hcase with rfl | hk1'
  · have hAv : A * v - B * u = 0 := by rw [hk]; ring
    have e' : (A * u + B * v) ^ 2 = p ^ 2 := by linear_combination e
    have e3 : A * p = u * (A * u + B * v) := by linear_combination A * h2 + v * hAv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e' with h | h
    · rw [h] at e3; left; exact (mul_right_cancel₀ hp0 e3).symm
    · rw [h] at e3; right
      have : (-u) * p = A * p := by linear_combination -e3
      linear_combination -(mul_right_cancel₀ hp0 this)
  · exfalso
    have : (A * u + B * v) ^ 2 = 0 := by linear_combination e - p * p * hk1'
    have h0 : A * u + B * v = 0 := by simpa using this
    rw [h0] at hpar; norm_num at hpar

theorem uniq (p A B u v : ℤ) (hp : Prime p) (h1 : p = A ^ 2 + B ^ 2) (h2 : p = u ^ 2 + v ^ 2)
    (hA : A % 2 = 1) (hB : B % 2 = 0) (hu : u % 2 = 1) : u = A ∨ u = -A := by
  have hd : p ∣ (A * v - B * u) * (A * v + B * u) :=
    ⟨A ^ 2 - u ^ 2, by linear_combination u ^ 2 * h1 - A ^ 2 * h2⟩
  rcases hp.dvd_or_dvd hd with h | h
  · exact uniq_aux p A B u v h1 h2 hp.ne_zero hA hB hu h
  · refine uniq_aux p A B u (-v) h1 (by rw [h2]; ring) hp.ne_zero hA hB hu ?_
    have e : A * -v - B * u = -(A * v + B * u) := by ring
    rw [e]; exact (dvd_neg).mpr h

theorem numSol_eq (p : ℕ) [Fact p.Prime] (hF : ringChar (ZMod p) ≠ 2) :
    (OMA.S_oeis_a279392.numSol p : ℤ) = p + phi (ZMod p) 4 := by
  have h1 : OMA.S_oeis_a279392.numSol p =
      ((univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 4 * xy.1)).card := by
    unfold OMA.S_oeis_a279392.numSol
    symm
    refine Finset.card_bij (fun xy _ => (xy.1.val, xy.2.val)) ?_ ?_ ?_
    · intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy
      simp only [mem_filter, mem_product, mem_range]
      refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      simp [hxy]
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ZMod.val_injective p h.1) (ZMod.val_injective p h.2)
    · intro ab hab
      simp only [mem_filter, mem_product, mem_range] at hab
      refine ⟨((ab.1 : ZMod p), (ab.2 : ZMod p)), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hab.2
        push_cast at this
        exact this
      · ext
        · simp [ZMod.val_cast_of_lt hab.1.1]
        · simp [ZMod.val_cast_of_lt hab.1.2]
  have h3 : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x)).card : ℤ) =
      quadraticChar (ZMod p) (x * (x ^ 2 + 4)) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF]
    have e : univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x) =
        {y : ZMod p | y ^ 2 = x * (x ^ 2 + 4)}.toFinset := by
      ext y
      simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
      rw [show x * (x ^ 2 + 4) = x ^ 3 + 4 * x by ring]
    rw [e]
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  have h4 : ∀ x : ZMod p, ∑ y : ZMod p, (if y ^ 2 = x ^ 3 + 4 * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x * (x ^ 2 + 4)) + 1 := by
    intro x
    rw [← h3 x]; simp
  rw [Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_add_distrib]
  simp [phi, ZMod.card]
  ring

end A279392

theorem OMA.solution : type_of% @OMA.S_oeis_a279392.main := by
  intro p hp hp4 A B hAB hA hB hABm _
  have : Fact p.Prime := ⟨hp⟩
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hm : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_one_mod_four hp4]
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  have hnum := A279392.numSol_eq p hF
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
  have h8 := A279392.L8 hF hm n hn
  rw [ZMod.card] at h8
  have hS : A279392.phi (ZMod p) 4 = quadraticChar (ZMod p) 2 * A279392.phi (ZMod p) 1 := by
    have := A279392.L4 (1 : ZMod p) 2 h2
    rwa [show (1 : ZMod p) * 2 ^ 2 = 4 by norm_num] at this
  have hS2 : A279392.phi (ZMod p) 4 ^ 2 = A279392.phi (ZMod p) 1 ^ 2 := by
    rw [hS, mul_pow, quadraticChar_sq_one h2, one_mul]
  obtain ⟨u, hu⟩ := A279392.even_phi hF hm (4 : ZMod p)
  obtain ⟨v, hv⟩ := A279392.even_phi hF hm n
  obtain ⟨k, hk⟩ := A279392.L10 hF hm
  rw [ZMod.card] at hk
  rw [← hS2, hu, hv] at h8
  have huv : (p : ℤ) = u ^ 2 + v ^ 2 := by
    have : 4 * (u ^ 2 + v ^ 2) = 4 * (p : ℤ) := by linear_combination h8
    linarith
  have huodd : u % 2 = 1 := by omega
  have hpA : (p : ℤ) = (A : ℤ) ^ 2 + (B : ℤ) ^ 2 := by exact_mod_cast hAB
  have hA2 : A ^ 2 % 8 = 1 := by
    have : A % 8 = 1 ∨ A % 8 = 3 ∨ A % 8 = 5 ∨ A % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hB2 : (A % 4 = 1 ∧ B ^ 2 % 8 = 0) ∨ (A % 4 = 3 ∧ B ^ 2 % 8 = 4) := by
    have : (A % 4 = 1 ∧ (B % 8 = 0 ∨ B % 8 = 4)) ∨ (A % 4 = 3 ∧ (B % 8 = 2 ∨ B % 8 = 6)) := by
      omega
    rcases this with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> simp [Nat.pow_mod, h, h']
  rcases A279392.uniq (p : ℤ) A B u v (Nat.prime_iff_prime_int.mp hp) hpA huv
    (by omega) (by omega) huodd with h | h
  · exfalso
    omega
  · rw [hnum]
    omega
