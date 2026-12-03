import OMAStatements.S_arxiv_2106_12953
import Mathlib

/-!
At a primitive odd prime-power root, reduce the defining finite sums to
the residue field of the cyclotomic prime above p. The denominator factors
become 2, and the first numerator factor kills the positive-index terms.
-/

open scoped BigOperators
open Polynomial

namespace OMA.ArXiv2106PrimePower

set_option maxHeartbeats 1100000 in
theorem all_values {p a : ℕ} [Fact p.Prime] {q : ℂ}
    (hn : Odd (p^(a+1))) (hq : IsPrimitiveRoot q (p^(a+1))) :
  let n := p^(a+1)
  let Poch := fun (c b : ℂ) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  ∀ z ∈ [
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k /
      Poch (-q) q (2*k + 1),
      ∑ k ∈ short, (-q) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-q) ^ ((k + 1).choose 2) * Poch q (-q) k /
      Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ long, (-q) ^ ((k + 2).choose 2) * Poch q (-q) k /
      Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ (k * (k + 2)) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 4) k,
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k /
      (Poch (-(q ^ 2)) (q ^ 2) k) ^ 2,
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k + 1),
      ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 4) k
    ], z ≠ 0
    := by
  let n := p^(a+1)
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  have hnpos : 0 < n := pow_pos (Fact.out : Nat.Prime p).pos _
  have hshort : 0 < (n+1)/2 := by omega
  have hp : p ≠ 2 := by
    intro he
    obtain ⟨k,hk⟩ := hn
    rw [he,pow_succ] at hk
    omega
  let Good (z : ℂ) (r : ZMod p) : Prop :=
    ∃ P Q : ℤ[X],
      (eval₂RingHom (Int.castRingHom (ZMod p)) 1) Q ≠ 0 ∧
      (aeval q) P = z * (aeval q) Q ∧
      (eval₂RingHom (Int.castRingHom (ZMod p)) 1) P =
        r * (eval₂RingHom (Int.castRingHom (ZMod p)) 1) Q


  have residue_zero (hq : IsPrimitiveRoot q (p^(a+1))) {P : ℤ[X]} (hz : aeval q P = 0) :
      eval₂RingHom (Int.castRingHom (ZMod p)) 1 P = 0 := by
    have hM : cyclotomic (p^(a+1)) ℤ = minpoly ℤ q :=
      cyclotomic_eq_minpoly hq (pow_pos (Fact.out : Nat.Prime p).pos _)
    have hi : IsIntegral ℤ q := ⟨cyclotomic _ _, cyclotomic.monic _ _, by rw [hM]; exact minpoly.aeval ℤ q⟩
    have hd := minpoly.isIntegrallyClosed_dvd hi hz
    rw [←hM] at hd
    obtain ⟨Q,rfl⟩ := hd
    rw [map_mul]
    have he : (eval₂RingHom (Int.castRingHom (ZMod p)) 1) (cyclotomic (p^(a+1)) ℤ) = 0 := by
      change eval₂ (Int.castRingHom (ZMod p)) 1 (cyclotomic (p^(a+1)) ℤ) = 0
      rw [← eval_map, map_cyclotomic_int, eval_one_cyclotomic_prime_pow]
      exact ZMod.natCast_self p
    rw [he,zero_mul]

  have good_ne (hq : IsPrimitiveRoot q (p^(a+1))) {z : ℂ} {r : ZMod p}
      (h : Good z r) (hr : r ≠ 0) : z ≠ 0 := by
    obtain ⟨P,Q,hQ,hz,hr'⟩ := h
    intro h0
    rw [h0,zero_mul] at hz
    exact mul_ne_zero hr hQ (hr' ▸ residue_zero hq hz)

  have good_C (z : ℤ) : Good z z := by
    refine ⟨C z, 1, ?_, ?_, ?_⟩ <;> simp [eval₂RingHom]

  have good_q : Good q 1 := by
    exact ⟨X,1,by simp,by simp,by simp⟩

  have good_add {z w : ℂ} {r s : ZMod p}
      (hz : Good z r) (hw : Good w s) : Good (z+w) (r+s) := by
    obtain ⟨P,Q,hQ,hz,hr⟩ := hz
    obtain ⟨R,S,hS,hw,hs⟩ := hw
    refine ⟨P*S+R*Q,Q*S,?_ ,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ hS
    · simp only [map_add,map_mul,hz,hw]; ring
    · simp only [map_add,map_mul,hr,hs]; ring

  have good_mul {z w : ℂ} {r s : ZMod p}
      (hz : Good z r) (hw : Good w s) : Good (z*w) (r*s) := by
    obtain ⟨P,Q,hQ,hz,hr⟩ := hz
    obtain ⟨R,S,hS,hw,hs⟩ := hw
    refine ⟨P*R,Q*S,?_ ,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ hS
    · simp only [map_mul,hz,hw]; ring
    · simp only [map_mul,hr,hs]; ring

  have good_zero : Good 0 0 := by simpa using good_C 0
  have good_one : Good 1 1 := by simpa using good_C 1
  have good_negOne : Good (-1) (-1) := by simpa using good_C (-1)

  have good_neg {z : ℂ} {r : ZMod p} (hz : Good z r) :
      Good (-z) (-r) := by simpa using good_mul (good_negOne) hz

  have good_sub {z w : ℂ} {r s : ZMod p}
      (hz : Good z r) (hw : Good w s) : Good (z-w) (r-s) := by
    simpa [sub_eq_add_neg] using good_add hz (good_neg hw)

  have good_pow {z : ℂ} {r : ZMod p} (hz : Good z r) (n : ℕ) :
      Good (z^n) (r^n) := by
    induction n with
    | zero => simpa using good_one
    | succ n ih => simpa only [pow_succ] using good_mul ih hz

  have good_inv (hq : IsPrimitiveRoot q (p^(a+1))) {z : ℂ} {r : ZMod p}
      (hz : Good z r) (hr : r ≠ 0) : Good z⁻¹ r⁻¹ := by
    have hzz := good_ne hq hz hr
    obtain ⟨P,Q,hQ,hz,hr'⟩ := hz
    refine ⟨Q,P,by rw [hr']; exact mul_ne_zero hr hQ, ?_, ?_⟩
    · rw [hz, inv_mul_cancel_left₀ hzz]
    · rw [hr', inv_mul_cancel_left₀ hr]

  have good_div (hq : IsPrimitiveRoot q (p^(a+1))) {z w : ℂ} {r s : ZMod p}
      (hz : Good z r) (hw : Good w s) (hs : s≠0) :
      Good (z/w) (r/s) := by
    simpa only [div_eq_mul_inv] using good_mul hz (good_inv hq hw hs)

  have good_zpow (hq : IsPrimitiveRoot q (p^(a+1))) {z : ℂ} {r : ZMod p}
      (hz : Good z r) (hr : r≠0) (n : ℤ) : Good (z^n) (r^n) := by
    cases n with
    | ofNat n => simpa using good_pow hz n
    | negSucc n => simpa [zpow_negSucc] using good_inv hq (good_pow hz (n+1)) (pow_ne_zero _ hr)

  have good_sum {ι : Type} (s : Finset ι) {f : ι → ℂ} {g : ι → ZMod p}
      (h : ∀ i ∈ s, Good (f i) (g i)) : Good (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using good_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact good_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

  have good_prod {ι : Type} (s : Finset ι) {f : ι → ℂ} {g : ι → ZMod p}
      (h : ∀ i ∈ s, Good (f i) (g i)) : Good (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using good_one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact good_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))




  let Poch {R : Type} [CommRing R] (c b : R) (k : ℕ) : R :=
    ∏ j ∈ Finset.range k, (1 - c*b^j)

  have good_poch {c b : ℂ} {s t : ZMod p} (hc : Good c s) (hb : Good b t) (k : ℕ) :
      Good (Poch c b k) (Poch s t k) := by
    apply good_prod
    intro j _
    exact good_sub good_one (good_mul hc (good_pow hb j))

  have poch_plus_eval (k : ℕ) : Poch (-1 : ZMod p) 1 k = 2^k := by
    simp [Poch, one_add_one_eq_two]

  have poch_minus_eval {b : ZMod p} {k : ℕ} (hk : 0 < k) :
      Poch 1 b k = 0 := by
    apply Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hk)
    simp

  have nonzero_sum (hq : IsPrimitiveRoot q (p^(a+1))) {n : ℕ} (hn : 0 < n)
      {b : ℂ} {t : ZMod p} (hb : Good b t)
      {u d : ℕ → ℂ} {v e : ℕ → ZMod p}
      (hu : ∀ k, Good (u k) (v k)) (hd : ∀ k, Good (d k) (e k))
      (hv : v 0 ≠ 0) (he : ∀ k, e k ≠ 0) :
      (∑ k ∈ Finset.range n, u k * Poch q b k / d k) ≠ 0 := by
    have hg : Good (∑ k ∈ Finset.range n, u k * Poch q b k / d k)
        (∑ k ∈ Finset.range n, v k * Poch 1 t k / e k) := by
      apply good_sum
      intro k _
      exact good_div hq (good_mul (hu k) (good_poch (good_q) hb k)) (hd k) (he k)
    have hc : (∑ k ∈ Finset.range n, v k * Poch 1 t k / e k) = v 0 / e 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [Poch]
      · intro k _ hk
        rw [poch_minus_eval (Nat.pos_of_ne_zero hk),mul_zero,zero_div]
      · exact fun h => (h (Finset.mem_range.mpr hn)).elim
    exact good_ne hq hg (hc ▸ div_ne_zero hv (he 0))



  let Safe (z : ℂ) : Prop := ∃ r : ZMod p, r ≠ 0 ∧ Good z r

  have safe_q : Safe q := ⟨1,one_ne_zero,good_q⟩
  have safe_one : Safe 1 := ⟨1,one_ne_zero,good_one⟩
  have safe_negOne : Safe (-1) := ⟨-1,neg_ne_zero.mpr one_ne_zero,good_negOne⟩

  have safe_pow {z : ℂ} (h : Safe z) (n : ℕ) : Safe (z^n) := by
    obtain ⟨r,hr,hg⟩ := h
    exact ⟨r^n,pow_ne_zero n hr,good_pow hg n⟩

  have safe_zpow (hq : IsPrimitiveRoot q (p^(a+1))) {z : ℂ} (h : Safe z) (n : ℤ) :
      Safe (z^n) := by
    obtain ⟨r,hr,hg⟩ := h
    exact ⟨r^n,zpow_ne_zero n hr,good_zpow hq hg hr n⟩

  have safe_mul {z w : ℂ} (hz : Safe z) (hw : Safe w) : Safe (z*w) := by
    obtain ⟨r,hr,hg⟩ := hz
    obtain ⟨s,hs,hd⟩ := hw
    exact ⟨r*s,mul_ne_zero hr hs,good_mul hg hd⟩

  have safe_neg {z : ℂ} (hz : Safe z) : Safe (-z) := by
    simpa using safe_mul (safe_negOne) hz

  have safe_plus_poch (hp : p ≠ 2) (u v k : ℕ) :
      Safe (Poch (-(q^u)) (q^v) k) := by
    have ht : (2 : ZMod p) ≠ 0 := by
      intro he
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp he
      exact hp ((Fact.out : Nat.Prime p).eq_two_or_odd.resolve_right (by
        intro ho
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        have := (Fact.out : Nat.Prime p).two_le
        omega))
    refine ⟨2^k,pow_ne_zero _ ht,?_⟩
    rw [←poch_plus_eval]
    exact good_poch (by simpa using good_neg (good_pow (good_q) u))
      (by simpa using good_pow (good_q) v) k

  have safe_sum (hq : IsPrimitiveRoot q (p^(a+1))) {n : ℕ} (hn : 0 < n)
      {b : ℂ} {t : ZMod p} (hb : Good b t)
      {u d : ℕ → ℂ} (hu : ∀ k, Safe (u k)) (hd : ∀ k, Safe (d k)) :
      (∑ k ∈ Finset.range n, u k * Poch q b k / d k) ≠ 0 := by
    choose v hv gu using hu
    choose e he gd using hd
    exact nonzero_sum hq hn hb gu gd (hv 0) he

  have safe_sum_noDiv (hq : IsPrimitiveRoot q (p^(a+1))) {n : ℕ} (hn : 0 < n)
      {b : ℂ} {t : ZMod p} (hb : Good b t) {u : ℕ → ℂ}
      (hu : ∀ k, Safe (u k)) :
      (∑ k ∈ Finset.range n, u k * Poch q b k) ≠ 0 := by
    simpa only [div_one] using safe_sum hq hn hb hu (d := fun _ => 1) (fun _ => safe_one)
  dsimp only
  intro z hz
  change z ∈ [
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-q) q (2*k),
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k /
    Poch (-q) q (2*k + 1),
    ∑ k ∈ short, (-q) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
    ∑ k ∈ long, (-q) ^ ((k + 1).choose 2) * Poch q (-q) k /
    Poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ long, (-q) ^ ((k + 2).choose 2) * Poch q (-q) k /
    Poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k * (k + 2)) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k /
    (Poch (-(q ^ 2)) (q ^ 2) k) ^ 2,
    ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k),
    ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
    ∑ k ∈ long, (-1 : ℂ) ^ k * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k + 1),
    ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
    ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * Poch q (q ^ 2) k /
    Poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * Poch q (q ^ 2) k /
    Poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * Poch q (q ^ 2) k /
    Poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * Poch q (q ^ 2) k /
    Poch (-(q ^ 2)) (q ^ 4) k
  ] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow safe_q _)
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow safe_q _)
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow (safe_neg safe_q) _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow safe_negOne _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hnpos (good_neg (good_q))
    · intro k
      exact safe_pow (safe_neg safe_q) _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 2 _
  · apply safe_sum hq hnpos (good_neg (good_q))
    · intro k
      exact safe_pow (safe_neg safe_q) _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 2 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow (safe_neg safe_q) _
    · intro k
      exact safe_plus_poch hp 2 2 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow (safe_neg safe_q) _
    · intro k
      exact safe_plus_poch hp 2 2 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow (safe_neg safe_q) _
    · intro k
      exact safe_plus_poch hp 4 4 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow (safe_neg safe_q) _
    · intro k
      exact safe_plus_poch hp 2 4 _
  · apply safe_sum_noDiv hq hshort (good_pow (good_q) 2)
    intro k
    exact safe_pow (safe_neg safe_q) _
  · apply safe_sum_noDiv hq hshort (good_pow (good_q) 2)
    intro k
    exact safe_pow (safe_neg safe_q) _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow safe_q _)
    · intro k
      exact safe_pow (safe_plus_poch hp 2 2 _) 2
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow safe_q _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_zpow hq safe_q _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hnpos (good_q)
    · intro k
      exact safe_pow safe_negOne _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 2 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_pow safe_q _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_zpow hq safe_q _
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 1 _
  · apply safe_sum hq hnpos (good_q)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow safe_q _)
    · intro k
      exact by simpa only [pow_one] using safe_plus_poch hp 1 2 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow (safe_neg safe_q) _)
    · intro k
      exact safe_plus_poch hp 2 2 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow (safe_neg safe_q) _)
    · intro k
      exact safe_plus_poch hp 2 2 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow (safe_neg safe_q) _)
    · intro k
      exact safe_plus_poch hp 4 4 _
  · apply safe_sum hq hshort (good_pow (good_q) 2)
    · intro k
      exact safe_mul (safe_pow safe_negOne _) (safe_pow (safe_neg safe_q) _)
    · intro k
      exact safe_plus_poch hp 2 4 _



theorem order_one :
  let n : ℕ := 1
  let q : ℂ := 1
  let Poch := fun (c b : ℂ) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  ∀ z ∈ [
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k /
      Poch (-q) q (2*k + 1),
      ∑ k ∈ short, (-q) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-q) ^ ((k + 1).choose 2) * Poch q (-q) k /
      Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ long, (-q) ^ ((k + 2).choose 2) * Poch q (-q) k /
      Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ (k * (k + 2)) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 4) k,
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k /
      (Poch (-(q ^ 2)) (q ^ 2) k) ^ 2,
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k + 1),
      ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 4) k
    ], z ≠ 0

    := by
  dsimp only
  intro z hz
  norm_num [Finset.range_one, Finset.sum_singleton, Finset.prod_singleton,
    List.mem_cons, List.not_mem_nil] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ArXiv2106PrimePower

namespace OMA.R_arxiv_2106_12953_R1

/-- The thirteen sums for the original functions at odd orders that are not prime powers. -/
def H1 : Prop := ∀ (n : ℕ) (q : ℂ), Odd n → IsPrimitiveRoot q n → 1 < n →
  (¬ ∃ p a : ℕ, p.Prime ∧ n = p^(a+1)) →
  let Poch := fun (c b : ℂ) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  ∀ z ∈ [
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k /
      Poch (-q) q (2*k + 1),
      ∑ k ∈ short, (-q) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-q) ^ ((k + 1).choose 2) * Poch q (-q) k /
      Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ long, (-q) ^ ((k + 2).choose 2) * Poch q (-q) k /
      Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ (k * (k + 2)) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k / Poch (-(q ^ 2)) (q ^ 4) k,
      ∑ k ∈ short, (-q) ^ (k ^ 2) * Poch q (q ^ 2) k,
      ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * Poch q (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * Poch q (q ^ 2) k /
      (Poch (-(q ^ 2)) (q ^ 2) k) ^ 2
    ], z ≠ 0

/-- The ten sums for the primed functions at odd orders that are not prime powers. -/
def H2 : Prop := ∀ (n : ℕ) (q : ℂ), Odd n → IsPrimitiveRoot q n → 1 < n →
  (¬ ∃ p a : ℕ, p.Prime ∧ n = p^(a+1)) →
  let Poch := fun (c b : ℂ) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  ∀ z ∈ [
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k + 1),
      ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 4) k
    ], z ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_12953.main := by
  intro hOriginal hPrimed n hn q hq z hz
  by_cases h : ∃ p a : ℕ, p.Prime ∧ n = p^(a+1)
  · obtain ⟨p,a,hp,rfl⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    exact OMA.ArXiv2106PrimePower.all_values hn hq z hz
  · by_cases hOne : n = 1
    · subst n
      have hqOne : q = 1 := by simpa only [pow_one] using hq.pow_eq_one
      subst q
      exact OMA.ArXiv2106PrimePower.order_one z hz
    · have hnpos : 1 < n := by obtain ⟨k,hk⟩ := hn; omega
      rcases List.mem_append.mp hz with hzO | hzP
      · exact hOriginal n q hn hq hnpos h z hzO
      · exact hPrimed n q hn hq hnpos h z hzP

end OMA.R_arxiv_2106_12953_R1
